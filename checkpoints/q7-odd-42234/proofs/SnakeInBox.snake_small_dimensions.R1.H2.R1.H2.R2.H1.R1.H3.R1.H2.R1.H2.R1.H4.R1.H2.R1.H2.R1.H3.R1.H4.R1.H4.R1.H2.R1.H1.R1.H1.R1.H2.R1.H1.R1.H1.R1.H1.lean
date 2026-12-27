import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2112789 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3506535) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11879686315) (lf 138555109113976) (lf 11879686315) (lf 11879686315)) (lf 13893198019) (lf 136904835915977)) (node (node (lf 1543675923) (lf 11274616839) (lf 1543675923) (lf 1543675923)) (lf 846776247694688404) (lf 8043744303020015894674) (lf 140203907735759)) (node (node (lf 7969822186296669536392) (lf 100065759117336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723839311931) (lf 104576584825608357357961290) (lf 14020088513050138345532)) (node (node (lf 29140078370853) (lf 138550948364346) (lf 29140078370853) (lf 29140078370853)) (lf 112713432342723) (lf 6913024067) (lf 3490073))) (node (node (node (lf 1122437) (lf 3187075) (lf 1122437) (lf 1122437)) (lf 11879702695) (lf 15906611405) (lf 16040960171)) (node (node (lf 29139004497941) (lf 14630469639) (lf 29139004497941) (lf 29139004497941)) (lf 855784546461073558) (lf 1761367) (lf 132507057856721)) (node (node (lf 1286173) (lf 102265856147496) (lf 1286173) (lf 1286173)) (lf 1135011022429913260) (lf 53332555817045) (lf 140203706269886)) (node (node (lf 1368103) (lf 13422559304) (lf 1368103) (lf 1368103)) (lf 47833655337027) (lf 130307766132963) (lf 3359031))) (node (node (node (lf 79791760605864921497911300) (lf 11275378728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1080961229026328720) (lf 16040714439) (lf 68726792429613)) (node (node (lf 7822230220957885309060) (lf 10201735192) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 66524816023593) (lf 972895731106496662) (lf 679987)) (node (node (lf 6375858207) (lf 116560312827956) (lf 6375858207) (lf 6375858207)) (lf 105015911309471) (lf 1135028616763703500) (lf 8389402689)) (node (node (lf 6715398561535624495238) (lf 14362083414) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7896134315035445444742) (lf 108203214782563297027211302) (lf 3490121))) (node (node (node (lf 1302673) (lf 786437) (lf 1302673) (lf 1302673)) (lf 12282388627) (lf 6107603027) (lf 139104127590605)) (node (node (lf 6715326495144419672198) (lf 786449) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 94905178124558541550665754) (lf 66526426865737) (lf 2039929)) (node (node (lf 2617548835) (lf 12214599734) (lf 2617548835) (lf 2617548835)) (lf 13624713411) (lf 122610245099679) (lf 3178761)) (node (node (lf 8560118005452542083208) (lf 16107044960) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 119310502125705) (lf 62129454243881) (lf 3359067)))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 1679437) (lf 132506789388489)) (node (node (lf 10134659219) (lf 12214255623) (lf 10134659219) (lf 10134659219)) (lf 93696104730989123407855638) (lf 12544200349672429731860) (lf 16040911023)) (node (node (lf 50031738740763) (lf 116558433779736) (lf 50031738740763) (lf 50031738740763)) (lf 35738221977645) (lf 122610379350219) (lf 16980345020)) (node (node (lf 99517145063587) (lf 14362001472) (lf 99517145063587) (lf 99517145063587)) (lf 125907840311491) (lf 15369789635) (lf 3408159))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (lf 12819226795) (lf 5436465223) (lf 16040681643)) (node (node (lf 83417800140907063963435012) (lf 15301640199) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 31339772813337) (lf 103367511432038939215151126) (lf 1085498367919390896)) (node (node (lf 10537361557) (lf 117659019165736) (lf 10537361557) (lf 10537361557)) (lf 1564735) (lf 51133398294557) (lf 8523849793)) (node (node (lf 56628540153895) (lf 138551887888456) (lf 56628540153895) (lf 56628540153895)) (lf 56630687899719) (lf 130307766132933) (lf 3506487))) (node (node (node (lf 9887797121271134814212) (lf 12482723845) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3959857203) (lf 53331750412361) (lf 16175177933)) (node (node (lf 30238650343447) (lf 12482723857) (lf 30238650343447) (lf 30238650343447)) (lf 136901614297269) (lf 53332287348821) (lf 1728691)) (node (node (lf 14966595743) (lf 125356405981236) (lf 14966595743) (lf 14966595743)) (lf 140200551833775) (lf 1135028616360984732) (lf 7584096321)) (node (node (lf 22542605918217) (lf 136353804124246) (lf 22542605918217) (lf 22542605918217)) (lf 1646665) (lf 1071984270166999206) (lf 3375445))) (node (node (node (lf 1433735) (lf 15435874309) (lf 1433735) (lf 1433735)) (lf 1482805) (lf 5839151123) (lf 69826572574823)) (node (node (lf 1253401) (lf 15435874321) (lf 1253401) (lf 1253401)) (lf 103916399648939) (lf 119311441764553) (lf 16712007864)) (node (node (lf 11208532131) (lf 136351656640566) (lf 11208532131) (lf 11208532131)) (lf 14161600707) (lf 140202699579551) (lf 3195149)) (node (node (lf 11745468587) (lf 126459138850916) (lf 11745468587) (lf 11745468587)) (lf 128106595131529) (lf 66528037642341) (lf 3440993)))) (node (node (node (node (lf 1597587) (lf 3473779) (lf 1597587) (lf 1597587)) (lf 15906218149) (lf 13758980293) (lf 128108474212521)) (node (node (lf 10403111059) (lf 524295) (lf 10403111059) (lf 10403111059)) (lf 101717107957911) (lf 121510599237829) (lf 140203773452463)) (node (node (lf 102814874558611) (lf 125354526933016) (lf 102814874558611) (lf 102814874558611)) (lf 103916399665325) (lf 122610245001371) (lf 2089087)) (node (node (lf 125905692598437) (lf 15435874368) (lf 125905692598437) (lf 125905692598437)) (lf 125908377215173) (lf 15504007331) (lf 3457321))) (node (node (node (lf 581639) (lf 3441023) (lf 581639) (lf 581639)) (lf 16040583343) (lf 14027448523) (lf 130857723052202)) (node (node (lf 117108525670547) (lf 16107044871) (lf 117108525670547) (lf 117108525670547)) (lf 66524816023607) (lf 122610110882003) (lf 974947)) (node (node (lf 12684894365) (lf 126455112319016) (lf 12684894365) (lf 12684894365)) (lf 35738356211759) (lf 105181121531399715726917660) (lf 8523751521)) (node (node (lf 100616656707747) (lf 14227865684) (lf 100616656707747) (lf 100616656707747)) (lf 118210990497987) (lf 1044961022799544484) (lf 3178813))) (node (node (node (lf 1286277) (lf 13422362629) (lf 1286277) (lf 1286277)) (lf 3691405347) (lf 114912858317001) (lf 15906676909)) (node (node (lf 47832447049751) (lf 13422362641) (lf 47832447049751) (lf 47832447049751)) (lf 136901614280873) (lf 53332287348809) (lf 8121147479)) (node (node (lf 12819095703) (lf 138550545711156) (lf 12819095703) (lf 12819095703)) (lf 1144019320927797406) (lf 69825498701911) (lf 3219847)) (node (node (lf 89464347826477860678565896) (lf 125358956118106) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 99135164195684672269221896) (lf 1071983720075411622) (lf 3490133))) (node (node (node (lf 1695919) (lf 16644087928) (lf 1695919) (lf 1695919)) (lf 11363464594523139899412) (lf 14698586323) (lf 13503584177088541343790)) (node (node (lf 84628054252200188107194376) (lf 16643981329) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 105015911211163) (lf 136903762043033) (lf 8523849851)) (node (node (lf 11476983971) (lf 109963645616186) (lf 11476983971) (lf 11476983971)) (lf 1613893) (lf 6510338141) (lf 3211535)) (node (node (lf 102816082649251) (lf 139653278580836) (lf 102816082649251) (lf 102816082649251)) (lf 8560262138234951729288) (lf 62129453998121) (lf 3391845)))) (node (node (node (node (lf 73733) (lf 3375481) (lf 73733) (lf 73733)) (lf 4228243495) (lf 14832771277) (lf 136904835670185)) (node (node (lf 1220629) (lf 14227767303) (lf 1220629) (lf 1220629)) (lf 855785096552530086) (lf 990910679573217476) (lf 62129856946225)) (node (node (lf 120409073901723) (lf 138548666662936) (lf 120409073901723) (lf 120409073901723)) (lf 139100906021021) (lf 999920078253801626) (lf 17114710238)) (node (node (lf 8412490009117514285188) (lf 17046683712) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8412670170696942895236) (lf 13134568226422340206660) (lf 3391797))) (node (node (node (lf 1630343) (lf 1089553) (lf 1630343) (lf 1630343)) (lf 62126769446953) (lf 13893198023) (lf 68727060930661)) (node (node (lf 117110136348821) (lf 16912449543) (lf 117110136348821) (lf 117110136348821)) (lf 66524816023605) (lf 122609976631447) (lf 1007699)) (node (node (lf 14832607389) (lf 100067638165556) (lf 14832607389) (lf 14832607389)) (lf 69823216672815) (lf 139103053766861) (lf 8389599329)) (node (node (lf 127005875314855) (lf 136353669906516) (lf 127005875314855) (lf 127005875314855)) (lf 127008023060679) (lf 108203214782563847118798918) (lf 3547567))) (node (node (node (lf 1679517) (lf 14362001413) (lf 1679517) (lf 1679517)) (lf 12148170915) (lf 1080978823360118928) (lf 132507057823949)) (node (node (lf 118209782161559) (lf 14362001425) (lf 118209782161559) (lf 118209782161559)) (lf 1116994424628641944) (lf 48934106505241) (lf 8523800631)) (node (node (lf 35736342749209) (lf 109963377180726) (lf 35736342749209) (lf 35736342749209)) (lf 1597507) (lf 69825364451407) (lf 3482023)) (node (node (lf 101716168319113) (lf 138553095848026) (lf 101716168319113) (lf 101716168319113)) (lf 119310502125765) (lf 57731273498697) (lf 3424599))) (node (node (node (lf 1187977) (lf 1105937) (lf 1187977) (lf 1187977)) (lf 101716973625493) (lf 14430134467) (lf 16175194287)) (node (node (lf 101715094446217) (lf 17046683665) (lf 101715094446217) (lf 101715094446217)) (lf 846779546229620890) (lf 136903761928345) (lf 8523833403)) (node (node (lf 1351717) (lf 12483035194) (lf 1351717) (lf 1351717)) (lf 46734412161093) (lf 1859683) (lf 3178773)) (node (node (lf 837765199746654370) (lf 139653412798566) (lf 837765199746654370) (lf 837765199746654370)) (lf 1486230763086635074) (lf 128108608659657) (lf 3359079))))) (node (node (node (node (node (lf 1204357) (lf 3539303) (lf 1204357) (lf 1204357)) (node (lf 11611234469) (lf 139654620758136) (lf 11611234469) (lf 11611234469)) (lf 14698537163) (lf 136904835915945)) (node (node (lf 1812111379) (lf 11275395112) (lf 1812111379) (lf 1812111379)) (lf 846777897163456660) (lf 1744981) (lf 140203907735727)) (node (node (lf 7969822190145161576584) (lf 102264782405656) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 33539064504365) (lf 104575551798932480008470554) (lf 139104127525053)) (node (node (lf 55528357437477) (lf 139650460008506) (lf 55528357437477) (lf 55528357437477)) (lf 117111478853827) (lf 6913024035) (lf 3522841))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (lf 12819243183) (lf 8707854109071898132676) (lf 15906660523)) (node (node (lf 46731190542357) (lf 14630838362) (lf 46731190542357) (lf 46731190542357)) (lf 1515577) (lf 52232641470535) (lf 1085498367919587536)) (node (node (lf 1946378261) (lf 11274813480) (lf 1946378261) (lf 1946378261)) (lf 1135011022429913244) (lf 68725987057755) (lf 8523849849)) (node (node (lf 56627600613411) (lf 125357748158536) (lf 56627600613411) (lf 56627600613411)) (lf 56629748359235) (lf 128108474425541) (lf 3408183))) (node (node (node (lf 6198790635083801870468) (lf 12080021509) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1080961229026295952) (lf 16040845519) (lf 13429788193594314162220)) (node (node (lf 1237015) (lf 11275477032) (lf 1237015) (lf 1237015)) (lf 66524279021593) (lf 999917878962077846) (lf 13651140118577370775602)) (node (node (lf 86441664369572614550798358) (lf 117659824472116) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 140200551866551) (lf 995415378645057692) (lf 8121098337)) (node (node (lf 8486285992611741450374) (lf 125358687682646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8486430125394151096454) (lf 131407277777063) (lf 3539273))) (node (node (node (lf 1433745) (lf 1089632) (lf 1433745) (lf 1433745)) (lf 12550824099) (lf 5704933395) (lf 139104127590573)) (node (node (lf 7895918115861830975622) (lf 1187936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105016045559987) (lf 48933972287513) (lf 13872496543862660726840)) (node (node (lf 3422855203) (lf 125356540198966) (lf 3422855203) (lf 3422855203)) (lf 14161584323) (lf 140202699612367) (lf 3211529)) (node (node (lf 8560118009301034123400) (lf 16643981408) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 119311039013061) (lf 66527500755017) (lf 3391835)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (lf 12685025453) (lf 5436448837) (lf 132506789388457)) (node (node (lf 10403094675) (lf 12214919222) (lf 10403094675) (lf 10403094675)) (lf 93696104703966975552176150) (lf 12544182333624451366932) (lf 17114718415)) (node (node (lf 50031738707987) (lf 117657945423896) (lf 50031738707987) (lf 50031738707987)) (lf 35738221977629) (lf 122610379350171) (lf 139104060407996)) (node (node (lf 125905424130211) (lf 14630469696) (lf 125905424130211) (lf 125905424130211)) (lf 125908377182403) (lf 15369789603) (lf 3211559))) (node (node (node (lf 73735) (lf 3441021) (lf 73735) (lf 73735)) (lf 16040452267) (lf 7449731147) (lf 15235375275)) (node (node (lf 99516071190675) (lf 15301927012) (lf 99516071190675) (lf 99516071190675)) (lf 66524279136309) (lf 103367511405016791359471638) (lf 1085498367650955440)) (node (node (lf 12684861595) (lf 119858042454056) (lf 12684861595) (lf 12684861595)) (lf 35738356244535) (lf 53332555767885) (lf 8523817073)) (node (node (lf 56628540137507) (lf 139651399532616) (lf 56628540137507) (lf 56628540137507)) (lf 56630687883331) (lf 128108474179749) (lf 3522871))) (node (node (node (lf 1286289) (lf 12483338298) (lf 1286289) (lf 1286289)) (lf 3557187619) (lf 53331750395977) (lf 16175177901)) (node (node (lf 47830836387863) (lf 12483436602) (lf 47830836387863) (lf 47830836387863)) (lf 136901614297257) (lf 48934106603593) (lf 15168323762)) (node (node (lf 10671579287) (lf 126455917625396) (lf 10671579287) (lf 10671579287)) (lf 140200551833759) (lf 1826911) (lf 3162371)) (node (node (lf 89464347826477860678582308) (lf 138552827412566) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 40136939708425) (lf 8781695141208057757862) (lf 3391829))) (node (node (node (lf 1695879) (lf 15436128358) (lf 1695879) (lf 1695879)) (lf 11363464596172608782372) (lf 6107586627) (lf 62129856897103)) (node (node (lf 84628054252200188107210772) (lf 15436226662) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103916399583387) (lf 136903762043093) (lf 16711876792)) (node (node (lf 11476967587) (lf 138550679928886) (lf 11476967587) (lf 11476967587)) (lf 15235342531) (lf 1004422578034032798) (lf 3244301)) (node (node (lf 102815948431523) (lf 131956697071716) (lf 102815948431523) (lf 102815948431523)) (lf 119311039013001) (lf 62129454227529) (lf 3490145)))) (node (node (node (node (lf 1597603) (lf 3506547) (lf 1597603) (lf 1597603)) (lf 15906349229) (lf 14832738507) (lf 136905372803273)) (node (node (lf 12013723795) (lf 1105984) (lf 12013723795) (lf 12013723795)) (lf 105015777091751) (lf 121510599237781) (lf 9372026984762097385646)) (node (node (lf 120409073885339) (lf 126454038577176) (lf 120409073885339) (lf 120409073885339)) (lf 103916399665309) (lf 120410684874907) (lf 8523735135)) (node (node (lf 125906229469349) (lf 16107044928) (lf 125906229469349) (lf 125906229469349)) (lf 125908377247941) (lf 1859779) (lf 3506473))) (node (node (node (lf 1122439) (lf 1105925) (lf 1122439) (lf 1122439)) (lf 1450033) (lf 14027448519) (lf 129757540335786)) (node (node (lf 117110136283283) (lf 16107233392) (lf 117110136283283) (lf 117110136283283)) (lf 31339772715033) (lf 119311441748167) (lf 974931)) (node (node (lf 14832378013) (lf 131952670539816) (lf 14832378013) (lf 14832378013)) (lf 35738356211743) (lf 121510733455565) (lf 8523751489)) (node (node (lf 127004935774371) (lf 125358553464916) (lf 127004935774371) (lf 127004935774371)) (lf 127007083520195) (lf 1062975421309026468) (lf 3277119))) (node (node (node (lf 1417349) (lf 13422862408) (lf 1417349) (lf 1417349)) (lf 3691405331) (lf 132505178595529) (lf 16980484301)) (node (node (lf 100615582834835) (lf 13422960712) (lf 100615582834835) (lf 100615582834835)) (lf 136901614280857) (lf 66526963769431) (lf 8121147447)) (node (node (lf 14966579351) (lf 139650057355316) (lf 14966579351) (lf 14966579351)) (lf 35738356260913) (lf 53332690001951) (lf 3227907)) (node (node (lf 101716168335525) (lf 126458467762266) (lf 101716168335525) (lf 101716168335525)) (lf 99135754527523827993837576) (lf 1908841) (lf 3539285))) (node (node (node (lf 927837191354318982) (lf 16912449541) (lf 927837191354318982) (lf 927837191354318982)) (lf 11363464596172608667668) (lf 14295916739) (lf 16175194343)) (node (node (lf 101715094462613) (lf 16644186232) (lf 101715094462613) (lf 101715094462613)) (lf 855787295844221098) (lf 136903762026697) (lf 8389615707)) (node (node (lf 12013854883) (lf 116560715481146) (lf 12013854883) (lf 12013854883)) (lf 46734143692867) (lf 6510338129) (lf 3244303)) (node (node (lf 11745452195) (lf 131956831289446) (lf 11745452195) (lf 11745452195)) (lf 8560262142083443769480) (lf 66527500509225) (lf 3457381)))) (node (node (node (node (lf 172037) (lf 3408249) (lf 172037) (lf 172037)) (lf 7449468967) (lf 15906513101) (lf 8855486620552901755048)) (node (node (lf 29138736029715) (lf 14228185172) (lf 29138736029715) (lf 29138736029715)) (lf 855785096552530070) (lf 990910679573217428) (lf 7584211025)) (node (node (lf 120409073868947) (lf 139648178307096) (lf 120409073868947) (lf 120409073868947)) (lf 139100905971885) (lf 990912328639266970) (lf 17114710206)) (node (node (lf 8412526037914533249156) (lf 116561655005256) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8412670172895966150788) (lf 13134568226422340206628) (lf 3473717))) (node (node (node (lf 1122313) (lf 1187973) (lf 1122313) (lf 1122313)) (lf 132503030849705) (lf 14966972619) (lf 62129722662989)) (node (node (lf 6641530511650192507012) (lf 16912539772) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 31339638497305) (lf 122609976533143) (lf 1007667)) (node (node (lf 1302559) (lf 102266661453876) (lf 1302559) (lf 1302559)) (lf 69823216672799) (lf 139103053766813) (lf 8389599297)) (node (node (lf 100617059360931) (lf 138552693194836) (lf 100617059360931) (lf 100617059360931)) (lf 127007486173379) (lf 108203214782563847118798886) (lf 3375433))) (node (node (node (lf 1679533) (lf 14362386518) (lf 1679533) (lf 1679533)) (lf 12148170899) (lf 1080978823225868432) (lf 132507057823917)) (node (node (lf 118208171532435) (lf 14362484822) (lf 118208171532435) (lf 118208171532435)) (lf 1531963) (lf 53332287332425) (lf 7986798679)) (node (node (lf 35736342732825) (lf 116560447045686) (lf 35736342732825) (lf 35736342732825)) (lf 5033730115) (lf 69825364451359) (lf 3514795)) (node (node (lf 128105521160357) (lf 139652607492186) (lf 128105521160357) (lf 128105521160357)) (lf 128106595147973) (lf 57731273498665) (lf 3473751))) (node (node (node (lf 1319057) (lf 1187975) (lf 1319057) (lf 1319057)) (lf 846777897163571364) (lf 14430134419) (lf 140203907735783)) (node (node (lf 119307280490633) (lf 17046839422) (lf 119307280490633) (lf 119307280490633)) (lf 855786745484361882) (lf 1117012018962530504) (lf 8255135803)) (node (node (lf 29139809902627) (lf 125356808634426) (lf 29139809902627) (lf 29139809902627)) (lf 55530505183301) (lf 6913040483) (lf 3375385)) (node (node (lf 1417261) (lf 136355548954736) (lf 1417261) (lf 1417261)) (lf 13893214411) (lf 128108608659625) (lf 3408231))))) (node (node (node (node (node (lf 1335429) (lf 3342701) (lf 1335429) (lf 1335429)) (node (lf 12684992683) (lf 139654889193596) (lf 12684992683) (lf 12684992683)) (lf 14698504387) (lf 128108608430249)) (node (node (lf 3422724115) (lf 12080021511) (lf 3422724115) (lf 3422724115)) (lf 1499191) (lf 46734814781461) (lf 17114718439)) (node (node (lf 7969822190145161560200) (lf 10201071640) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33539064504349) (lf 104576584825608357357961242) (lf 16980476124)) (node (node (lf 55528894308389) (lf 13422362688) (lf 55528894308389) (lf 55528894308389)) (lf 125907571876035) (lf 15504023779) (lf 3162395))) (node (node (node (lf 1351813) (lf 3375485) (lf 1351813) (lf 1351813)) (lf 16040468655) (lf 1695823) (lf 16040878283)) (node (node (lf 46732801155093) (lf 786439) (lf 46732801155093) (lf 46732801155093)) (lf 35737953558581) (lf 103367511432038939215151174) (lf 1085498367919587504)) (node (node (lf 4093878293) (lf 109962437656616) (lf 4093878293) (lf 4093878293)) (lf 1135011022429847708) (lf 53332555816989) (lf 8523849841)) (node (node (lf 30239724216359) (lf 126457259802696) (lf 30239724216359) (lf 30239724216359)) (lf 47834058006599) (lf 128108474425509) (lf 3424567))) (node (node (node (lf 7379382255801213173892) (lf 12080685108) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1466419) (lf 8781650092566125297862) (lf 16175177957)) (node (node (lf 30238247673875) (lf 12080783412) (lf 30238247673875) (lf 30238247673875)) (lf 101717107974313) (lf 999917328870719638) (lf 1859795)) (node (node (lf 10805829783) (lf 119858847760436) (lf 10805829783) (lf 10805829783)) (lf 140200551866543) (lf 1135028616763703452) (lf 8121098305)) (node (node (lf 8486322024707295297670) (lf 126458199326806) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8486466154191170060422) (lf 131407143297191) (lf 3244363))) (node (node (node (lf 1695889) (lf 15301640197) (lf 1695889) (lf 1695889)) (lf 12550824083) (lf 6107619411) (lf 9298240007367613317292)) (node (node (lf 7896026205551489900678) (lf 15301640209) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105016045559979) (lf 53332287234073) (lf 136904835801273)) (node (node (lf 3422871587) (lf 126456051843126) (lf 3422871587) (lf 3422871587)) (lf 15235326147) (lf 140202699612319) (lf 3227913)) (node (node (lf 8560118009301034107016) (lf 16912449632) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 128107132035269) (lf 66527500754985) (lf 3342685)))) (node (node (node (node (lf 1597575) (lf 3359091) (lf 1597575) (lf 1597575)) (lf 15906250925) (lf 6241787981) (lf 136904835899593)) (node (node (lf 12013707411) (lf 12482723847) (lf 12013707411) (lf 12013707411)) (lf 93696104730989123407757334) (lf 12544200349672429617172) (lf 17114718383)) (node (node (lf 10404224882845128286226) (lf 119856968712216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 68723839311925) (lf 121510733373595) (lf 139104060407996)) (node (node (lf 99517413499043) (lf 786496) (lf 99517413499043) (lf 99517413499043)) (lf 117111747322053) (lf 1892579) (lf 3375401))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (lf 12819226791) (lf 6375989319) (lf 130857723248842)) (node (node (lf 117108257235091) (lf 15435874311) (lf 117108257235091) (lf 117108257235091)) (lf 35737953558569) (lf 103367511432038939215052822) (lf 1085497268139327664)) (node (node (lf 14832345243) (lf 11275075624) (lf 14832345243) (lf 14832345243)) (lf 35738356244511) (lf 68725987057749) (lf 8523817057)) (node (node (lf 56628540203047) (lf 117661971955796) (lf 56628540203047) (lf 56628540203047)) (lf 56630687948871) (lf 1062977070778040516) (lf 3359035))) (node (node (node (lf 1417361) (lf 524293) (lf 1417361) (lf 1417361)) (lf 3557187603) (lf 62128917192777) (lf 16980484325)) (node (node (lf 47832447000599) (lf 524305) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297241) (lf 66526426882133) (lf 8523817079)) (node (node (lf 12819095707) (lf 131953475846196) (lf 12819095707) (lf 12819095707)) (lf 860289795624386718) (lf 53332690034775) (lf 3187075)) (node (node (lf 89464347826474012186542088) (lf 139652339056726) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 48933166948361) (lf 1044962122311188646) (lf 3424597))) (node (node (node (lf 1433759) (lf 16107044869) (lf 1433759) (lf 1433759)) (lf 11363464596172608782356) (lf 6107586579) (lf 62129856897071)) (node (node (lf 84628054252196339615170568) (lf 16107044881) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 105015911276715) (lf 119311441764505) (lf 136904768684216)) (node (node (lf 12013838499) (lf 139650191573046) (lf 12013838499) (lf 12013838499)) (lf 14161633475) (lf 1144036915530023070) (lf 3326221)) (node (node (lf 11611234467) (lf 136354743648356) (lf 11611234467) (lf 11611234467)) (lf 7969930299079227113608) (lf 62129454227497) (lf 3514795)))) (node (node (node (node (lf 873787397950718084) (lf 3539315) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707709976289488486564) (lf 15906480331) (lf 136905372803241)) (node (node (lf 14161207443) (lf 13422362631) (lf 14161207443) (lf 14161207443)) (lf 105015777091735) (lf 119311307415701) (lf 1974385)) (node (node (lf 102815008776339) (lf 131951596797976) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021045) (lf 999920078253867210) (lf 115457101795695841518534718)) (node (node (lf 125906229502117) (lf 16643981376) (lf 125906229502117) (lf 125906229502117)) (lf 7822338331541218279556) (lf 1859747) (lf 3522857))) (node (node (node (lf 1237127) (lf 1089543) (lf 1237127) (lf 1237127)) (lf 35737416622121) (lf 14966989007) (lf 130857051963562)) (node (node (lf 99516339658901) (lf 16643981319) (lf 99516339658901) (lf 99516339658901)) (lf 35737953542185) (lf 119311441748119) (lf 974899)) (node (node (lf 12684861589) (lf 138549740404776) (lf 12684861589) (lf 12684861589)) (lf 69823350956087) (lf 139103053766869) (lf 8523620417)) (node (node (lf 100617059377319) (lf 126458065109076) (lf 100617059377319) (lf 100617059377319)) (lf 118211393167559) (lf 1062977070777794724) (lf 3350935))) (node (node (node (lf 1679493) (lf 14227767301) (lf 1679493) (lf 1679493)) (lf 12282405043) (lf 132505178579145) (lf 16980484269)) (node (node (lf 100615985504407) (lf 14227767313) (lf 100615985504407) (lf 100615985504407)) (lf 136901614182553) (lf 53332287348761) (lf 8523800679)) (node (node (lf 14966841503) (lf 102266795671606) (lf 14966841503) (lf 14966841503)) (lf 35738356162593) (lf 69825364451415) (lf 3260675)) (node (node (lf 101716705222823) (lf 131956025983066) (lf 101716705222823) (lf 101716705222823)) (lf 99135754527527676485877768) (lf 62129454243941) (lf 3359063))) (node (node (node (lf 139273) (lf 16912523388) (lf 139273) (lf 139273)) (lf 103916265447603) (lf 14295916691) (lf 17114734831)) (node (node (lf 101715094462601) (lf 16912449553) (lf 101715094462601) (lf 101715094462601)) (lf 855787295844221082) (lf 119311307448473) (lf 8389615675)) (node (node (lf 12013887651) (lf 117660227125306) (lf 12013887651) (lf 12013887651)) (lf 55530236715075) (lf 53332555735073) (lf 3260687)) (node (node (lf 12550791339) (lf 136354877866086) (lf 12550791339) (lf 12550791339)) (lf 8560262142083443753096) (lf 132506789404901) (lf 3506533)))) (node (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (lf 7449600047) (lf 14832738501) (lf 9150666052579047833768)) (node (node (lf 46730922074131) (lf 14362001415) (lf 46730922074131) (lf 46730922074131)) (lf 828762948696850582) (lf 972894631594852500) (lf 7584210993)) (node (node (lf 837756402579759250) (lf 98967321215016) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100905971869) (lf 999919527894007962) (lf 17114579134)) (node (node (lf 8412526040113556504708) (lf 117661166649416) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8412670172896167501956) (lf 13134550210374361710628) (lf 3506485))) (node (node (node (lf 40134926082057) (lf 10201636888) (lf 40134926082057) (lf 40134926082057)) (lf 132503030833321) (lf 16040714443) (lf 62129722662957)) (node (node (lf 7822122132367603810436) (lf 17046683655) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 66524279119913) (lf 999917878962176198) (lf 811091)) (node (node (lf 4228112411) (lf 12080119860) (lf 4228112411) (lf 4228112411)) (lf 96114251527134608856825886) (lf 139103053717709) (lf 8389533793)) (node (node (lf 127005338427555) (lf 139652204838996) (lf 127005338427555) (lf 127005338427555)) (lf 127008023044291) (lf 108203214755541699262988326) (lf 3408201))) (node (node (node (lf 918828892453732484) (lf 14630469637) (lf 918828892453732484) (lf 918828892453732484)) (lf 12550856883) (lf 1728595) (lf 139104396091597)) (node (node (lf 118209782145171) (lf 14630469649) (lf 118209782145171) (lf 118209782145171)) (lf 33539064487963) (lf 66526963769429) (lf 7986798647)) (node (node (lf 53330676293657) (lf 117659958689846) (lf 53330676293657) (lf 53330676293657)) (lf 6644392003) (lf 122610245099727) (lf 3547567)) (node (node (lf 6789194545579406164104) (lf 15301640288) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 119311039013063) (lf 66528037642343) (lf 3490135))) (node (node (node (lf 1450129) (lf 10200743943) (lf 1450129) (lf 1450129)) (lf 846777897163571348) (lf 14698569923) (lf 132507192058063)) (node (node (lf 6789122479188201341064) (lf 92369177608216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1548349) (lf 977398781112287384) (lf 2072701)) (node (node (lf 55528088969251) (lf 126456320278586) (lf 55528088969251) (lf 55528088969251)) (lf 55531042054213) (lf 6778806339) (lf 3408153)) (node (node (lf 4094042157) (lf 138554572243056) (lf 4094042157) (lf 4094042157)) (lf 13758980291) (lf 136905372803303) (lf 3424615))))) (node (node (node (node (node (lf 1597573) (lf 3162479) (lf 1597573) (lf 1597573)) (lf 15906218155) (lf 981897982156300482) (lf 136905372803301)) (node (node (lf 82814444134824463330082835) (lf 12080701492) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 93696104730989123407855654) (lf 12544200349672429731908) (lf 16040911055)) (node (node (lf 50031738724379) (lf 109961363914776) (lf 50031738724379) (lf 50031738724379)) (lf 68723570860085) (lf 122610379350227) (lf 16980476092)) (node (node (lf 55528894341157) (lf 14227767360) (lf 55528894341157) (lf 55528894341157)) (lf 117111747289283) (lf 1876195) (lf 3277083))) (node (node (node (lf 1613957) (lf 3391869) (lf 1613957) (lf 1613957)) (lf 11745452199) (lf 5436465227) (lf 16040878251)) (node (node (lf 46732801187861) (lf 1106016) (lf 46732801187861) (lf 46732801187861)) (lf 31339772813353) (lf 103366625961301253300994070) (lf 8892402629997261095088)) (node (node (lf 6241361941) (lf 116559507521576) (lf 6241361941) (lf 6241361941)) (lf 1135011022027194524) (lf 68725718605909) (lf 8523849825)) (node (node (lf 56628003282983) (lf 131954818023496) (lf 56628003282983) (lf 56628003282983)) (lf 56630151028807) (lf 130307497681093) (lf 3473719))) (node (node (node (lf 7379454313395251101828) (lf 12214902838) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3691421747) (lf 1712209) (lf 16980517101)) (node (node (lf 47830433718291) (lf 12215001142) (lf 47830433718291) (lf 47830433718291)) (lf 101717107974297) (lf 1777753) (lf 1859763)) (node (node (lf 12819112095) (lf 12080382004) (lf 12819112095) (lf 12819112095)) (lf 140200551866527) (lf 1135028616763637916) (lf 8120967233)) (node (node (lf 1384489) (lf 131955757547606) (lf 1384489) (lf 1384489)) (lf 8486466157489704943750) (lf 1071984270166999238) (lf 3342673))) (node (node (node (lf 1302663) (lf 15301910628) (lf 1302663) (lf 1302663)) (lf 6863008549520194945170) (lf 5839151171) (lf 1957999)) (node (node (lf 7896026205551422750854) (lf 15302008932) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 105016045559963) (lf 66526426767385) (lf 16712007896)) (node (node (lf 6644097059) (lf 131953610063926) (lf 6644097059) (lf 6644097059)) (lf 13624729795) (lf 140202699579599) (lf 3178765)) (node (node (lf 1400875) (lf 17046683744) (lf 1400875) (lf 1400875)) (lf 128107668906181) (lf 57731273269289) (lf 3408225)))) (node (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (lf 12684992677) (lf 14027432139) (lf 136904835899561)) (node (node (lf 14161191059) (lf 12483354682) (lf 14161191059) (lf 14161191059)) (lf 101717107957927) (lf 121510330785941) (lf 140203773452495)) (node (node (lf 87421711769747) (lf 10201333784) (lf 87421711769747) (lf 87421711769747)) (lf 95509714830349899919622172) (lf 122610245066955) (lf 139104060407996)) (node (node (lf 125906229436579) (lf 15301640256) (lf 125906229436579) (lf 125906229436579)) (lf 125907840344261) (lf 15504007363) (lf 3408169))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (lf 16040452263) (lf 7449731143) (lf 130857723248810)) (node (node (lf 99516339626131) (lf 15436144742) (lf 99516339626131) (lf 99516339626131)) (lf 35737953558553) (lf 103367511432038389123694614) (lf 1007735)) (node (node (lf 10805813397) (lf 125355600674856) (lf 10805813397) (lf 10805813397)) (lf 69823350956091) (lf 53332555767837) (lf 8523817025)) (node (node (lf 88859811120685952352403462) (lf 119860995244116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 113812943986883) (lf 1062977070778040484) (lf 3391803))) (node (node (node (lf 1679505) (lf 1089600) (lf 1679505) (lf 1679505)) (lf 3959873587) (lf 101553901350691461298487312) (lf 15906676941)) (node (node (lf 47832446984211) (lf 1187904) (lf 47832446984211) (lf 47832446984211)) (lf 101716973658265) (lf 48934106603545) (lf 8121147495)) (node (node (lf 14966579355) (lf 136351522422836) (lf 14966579355) (lf 14966579355)) (lf 1144019321196232862) (lf 69825498701915) (lf 3195139)) (node (node (lf 89464347826477860678582280) (lf 14630518874) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 99135754527527676485877828) (lf 1071984270166769830) (lf 3473749))) (node (node (node (lf 1695903) (lf 16107217008) (lf 1695903) (lf 1695903)) (lf 11363446580124630417428) (lf 14430150867) (lf 69826438291535)) (node (node (lf 84628054252200188107210760) (lf 16107315312) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 105015911276699) (lf 136903762043081) (lf 136904768684216)) (node (node (lf 15235063971) (lf 12482773050) (lf 15235063971) (lf 15235063971)) (lf 8338874188302428700867) (lf 1144036915261587614) (lf 3162383)) (node (node (lf 12550774955) (lf 138553766936676) (lf 12550774955) (lf 12550774955)) (lf 8560226109437932765320) (lf 57731139051561) (lf 3375461)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 7449485359) (lf 14027432133) (lf 132506789159081)) (node (node (lf 7748434236364146507923) (lf 13422878792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105015642742935) (lf 121510330671253) (lf 7584211053)) (node (node (lf 120407194820755) (lf 136349643374616) (lf 120407194820755) (lf 120407194820755)) (lf 139100906021037) (lf 999920078253867162) (lf 140203773386943)) (node (node (lf 6641602578041397330052) (lf 16912449600) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8412634141899923931268) (lf 1876069) (lf 3375413))) (node (node (node (lf 1368199) (lf 1106053) (lf 1368199) (lf 1368199)) (lf 35737416605737) (lf 16040730831) (lf 1941613)) (node (node (lf 117110136316053) (lf 16644104312) (lf 117110136316053) (lf 117110136316053)) (lf 35737953542169) (lf 122610110881991) (lf 1007715)) (node (node (lf 14832345237) (lf 139649252048936) (lf 14832345237) (lf 14832345237)) (lf 69823216705591) (lf 121510733455517) (lf 8389599345)) (node (node (lf 127005338443943) (lf 131955623329876) (lf 127005338443943) (lf 127005338443943)) (lf 127007486189767) (lf 1892455) (lf 3522881))) (node (node (node (lf 1417373) (lf 14228168788) (lf 1417373) (lf 1417373)) (lf 12550840499) (lf 941365585509941392) (lf 139104396091621)) (node (node (lf 118208171548823) (lf 14228267092) (lf 118208171548823) (lf 118208171548823)) (lf 833265998702641304) (lf 66526426882121) (lf 8523800663)) (node (node (lf 1318945) (lf 12214337590) (lf 1318945) (lf 1318945)) (lf 96716463925156082222497824) (lf 52232909938719) (lf 3416479)) (node (node (lf 101716705222821) (lf 136354072559706) (lf 101716705222821) (lf 101716705222821)) (lf 99135754527527676485861384) (lf 66527500755045) (lf 3408215))) (node (node (node (lf 663569) (lf 17046741118) (lf 663569) (lf 663569)) (lf 103916265447589) (lf 14698602707) (lf 16175194319)) (node (node (lf 119309428007063) (lf 16912621692) (lf 119309428007063) (lf 119309428007063)) (lf 855787295844155546) (lf 136903762026649) (lf 8523833435)) (node (node (lf 8338730055520019054755) (lf 119859250413626) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 55531042021443) (lf 106389051217826615441096736) (lf 3490067)) (node (node (lf 12550758563) (lf 138553901154406) (lf 12550758563) (lf 12550758563)) (lf 1663051) (lf 136904835916005) (lf 3539301)))) (node (node (node (node (lf 565253) (lf 3473785) (lf 565253) (lf 565253)) (lf 11879702699) (lf 15906480325) (lf 16040960203)) (node (node (lf 46732801122323) (lf 14362402902) (lf 46732801122323) (lf 46732801122323)) (lf 855785096552431766) (lf 990909030104334484) (lf 132507192107185)) (node (node (lf 981871590655615122) (lf 100066832859176) (lf 981871590655615122) (lf 981871590655615122)) (lf 851282596235411612) (lf 1810525) (lf 140203706269886)) (node (node (lf 8412526040113757855876) (lf 119860189937736) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1630279) (lf 13134568226422339960868) (lf 3522869))) (node (node (node (lf 79791760533807327459983364) (lf 11274616837) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 797232803100295312) (lf 14966972615) (lf 68726792429645)) (node (node (lf 7822230220957683957892) (lf 17046757502) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737953443865) (lf 999917878962176150) (lf 811059)) (node (node (lf 4228112407) (lf 109963242962996) (lf 4228112407) (lf 4228112407)) (lf 105015911309487) (lf 139103053717661) (lf 8389533761)) (node (node (lf 127005875298467) (lf 119861129461846) (lf 127005875298467) (lf 127005875298467)) (lf 127008023109831) (lf 108203214782563847118569510) (lf 3457353))) (node (node (node (lf 9961593105864873607174) (lf 14630821978) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282388643) (lf 5839167571) (lf 139104396091565)) (node (node (lf 118209782210711) (lf 14630920282) (lf 118209782210711) (lf 118209782210711)) (lf 94905178124558541550665770) (lf 53332287332377) (lf 7986667575)) (node (node (lf 88521290514576) (lf 119858981978166) (lf 88521290514576) (lf 88521290514576)) (lf 13356277955) (lf 140202699612375) (lf 3383707)) (node (node (lf 8560081976655523119240) (lf 15435874400) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128107668906183) (lf 62129454243913) (lf 3539287))) (node (node (node (lf 1712273) (lf 10201653272) (lf 1712273) (lf 1712273)) (lf 828761849185206420) (lf 14698569875) (lf 132507192058031)) (node (node (lf 7969714099905612644488) (lf 98966247473176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738222026805) (lf 1794139) (lf 8389501021)) (node (node (lf 55528894275619) (lf 131953878499386) (lf 55528894275619) (lf 55528894275619)) (lf 55531042086981) (lf 6778806307) (lf 3473689)) (node (node (lf 7315267629) (lf 139654083887216) (lf 7315267629) (lf 7315267629)) (lf 14698520779) (lf 132506789404873) (lf 3457383))))))
set_option maxRecDepth 524288 in
private def p2112789 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x279c0b082b18a3e1c220b0c637136210944ee89c10d6e1abc38c854b087e17a452289e31372058415886e306ee207c2cc8a4f8eb21fca522c9dd0d6e218c5228a4f0c32166c4968199030a0a044a34359884a0ca44e086c90d8a1adc1ac847306d226c438487190a3e04dc2a581610bd2291452785990b360df40bc89a1050218644a381851259293e35d86af0fde1fcc3af87590f421f3c52889a10c32293c496890f055a294e066828894a31ae41be84cb090d293e35d86af09f2180430c86eb13be24b41518a4d83520a1a522c6bb0d721abc2e386e70dd2277c26382a3148a1fbc3af87a10faa0a2425280cd0752243c27c89a0948b131c35c86b70d5e16642cd837d02f2268414084f9128e243c06680a5148712a42448a37949a1f522f4c5d30baa171c4ef416193821aec35b86af11c2229443089e3137217a415886e31032206c3af87570f421fc414482870b36033c06881a102c200042e8874f1486277a519c863114e0fec0fb870b07fa273c51686f713ce0bc438d4a2d90c6229c1fd81f70e160ff44e786f313ca04ec528470b87f607d40f788e3114e218c519870b13ce1bc437b89e5139e046408d811300e628b4511805d0c5a14e422185148e1728cc1fd81f503de238c45388630e16279437989cf0232046c0898751146e28b402e8515084218b2385c3fb14660bc438d8a4507f604ec310870a948b28cc4718863025a288c09d870694672914519851d139e1bdc38c89e6948b0fec09d8a330a3a273c3798a5113c928ce09d83fb03ea07dc0f78a33139e1bdc37989e713ca293c5228a518c421c1a527c6230e0d291638d8a3985da1b2a519c8e3114e218c28d875113ce1bc44f28a330a76017209dc3fb03ea07dc47188a710c60bac51c89e70276279437989cf07fa14743a8c5650ac601ca09dca3913ce0fec17282e905fa07dc0f788e310c60c6418a8a4700ba263409d87508ee31d5c3cc826c8ea31b2c313871a8e97163436541ab8cea1c6a09dc409128e238c45388630d8a284431689c10cce28dc33a8685027627844ef87050e3a147c29e841d0a96054c4d88a5103561d144f141ad8eae1f2c24441ab948a251c35c86b70d5e218c45288611496277452789a10ee21e5c3ce875f0eb61fe43a887d10b760eac0d082a112c206ac0d681a90e9624b40008619013e1b9c263848894a30a8c152829b12c1293e35c83a906fa132c3a88487149b1d7c3e44a4b8b6616b43078196948b174c2ea85ad13b91dc635d826b04da05e405285b3121e277427c81850dd60b5449647518d721adc3578a4a8e971aec35c86b70d5e2384452874b0e9e1d343a887670ee2017c1d68a4504d61e5c3af8a4b8faa1fe425285b91493131c2e986e6948b1aec35b86af11c221840bc85b313ba17540c385b900921fe4053875f0f2e09b2521c751035a2852514c001030e28a251cc3fb05d607dc0f788e3114e218c37886f713ca273c18c805d146714e428d83fd88fe11f400a43fb91c6218c51983fd0d8a1b1c17c83fb1472279c37886f713ca273c18c83170a3628f629c805c94730fec51983fd0d8e0be417d86c511c6229c4318347068a28dc0398631148e279437989cf0ac614721fdca3307fa1b1c17c82fb11c6229c4318a3b13ce0d1c1a2807307f6100c52243fd9466238c45388631472279c5248a370c6a0ff417c82f704c60994521801487fb229c4718a3913ce292451b86350c5e28cc4318a4707fa279437989cf080601cc1a28a3d05f5292651c89e71466238c4538863068e0bdc17d86c904c6099400a83fd0c66291c4f286f3139e159428e4a478632288a1fec8e310c610141fe8a45939e1bcc4f28319062e017251cca3311c6229c43186f10dee27944e78a39080a28ec17c8a3d84c6099400a4a3b8de2279418c8a3c947318cc51183190a760be4364851a9467238c4538863147204ac5198119023628b451f8a3713ce1bc451e89e5144628ea51fc62f0c6a084c20a805c946728e409588e310c6273c51f86f3146528e647188631472046c08889cf0de62794520ca230e0d28e643188a7145a290413182ef002a28e44e78a450dee053c38e89e69473238c45388630232044c5178405144618d44f286f11471290643188a7145a238c179814d148218bc31a8415148600545228113080601740398211045a05da522c9cf023e1bcc096870913c9290e47188a7080a10044e780730dee0d144f34a41829a238c4538863046201cc345843d13ce28ec37886f713ca273c0898a22947f273c37989e51476238c431812b062e017420989cf0de61c144f24a3d91c6218c37886f713ca273c18b83ff00b928ee47188a710c618cc31885930b2a005408d8115139e1bdc51cc9e7146f1a343458072946b1dc43b4c0490ea21da2519ca2313c928c63a58000945f164c2028632945b164c2ca801494570004514c0490e9620843b34a27905e1e82512c7f90b71288e32a865300b9288620185630a29287e3638a0c943b0ee425e4a1b86fa268250cc1ab035a285e000805f0e9e208c3b84a158ee2017a509c36506c218b2508c47908f60052507c0d9098128360dc85cc941702dc24e4a09941227b44fa85d513f5282650489e90bba27aa504c5d70bd227ca4dcc9b9141226b426989b09413137426689c0937326e44e484c913c5281e08e800300b9) (q (ReplayFast.packedGroup 6 0x23cc16186eb118a206415188c1014a2d2c46787cb02ba1d5c3be80ea94871d1c4674819918a01ec03c804b1076206406982cd017e041240cc0c311ae236c22f807f00f601e4030887b009e20ec46380e70dbe091c0088089020a0a8c16a88c3119e20643d4875b0fba12a425784cb073e234c1f9860d07360fb240cc28b051206a4194833511d623ec2f9c6850e350b0e03d807900c221ec52182c311e62aa407282d302090b0e06188db08be01fc03d807900c221ec36884cd09521f543af87c91032121c1b882c301ca041415182cf0be50b0e1b888db099a1b445b5825b0022034c4608b6d166a234c1be88e704fe064c46182c316c92cd646d86d100fe01e4032887b07ea0fb42e983c7166a1b8a5b6c07f00f20a8c16285f38dc6230c2e985f307ea234a5b5c07b00f2018443d80e301ce0b1c0824a438186236c030887b013202240738aa911e6133422f86d114852da6027804b0a0e150a5b3caeb10312d962f986e296c7233c17f88ca96c31b4436f88f30592231a5afc0cd09512d763e486df019a1d7c3ea84a8969f2d3c1364b5b80fe01f433a8b598c8e1aa25abc37d090d2d5617e826a96a7117c2434b5185962c7a5a7caeb0f2d2d3633387189697117c2444b49837e17423dbc1bf0b991d763ae87b6968f0b2412a827a87430dd41d083d2968b091412a88c7019a0cac1444b43835216f25a0c5fd0dd12cfe3d0882f0ef5208e0ad80a101d51d3e411874e946b28d402f47f98ff20f3a59ec24705111d9e3b380489677131c27784f911b6230459cc45f166f02942444b358c0a0b0c4614b3386fa1662518ca8f0b311d363a68a3096630ea42524b2f814a09b2596c37d165716645468486956711dc5594b2994fe166a593c6b5014a061415d826e86470d84208839a86430c8c02b8320964b11c428b4b238e121c1c29f8ac29643024c0704b1f8372078a58ec41b082e16b258dca11080d2bfe1df8afe963310741ca4b17934213bc4e04b15883a0e6a583cb07162a24942f689a2962b17c42f5892e962719fc3554b11806a00e4262889e961f26ac2f789f0960f2c1c4f54b0d8ba6009401388530bce17bc4358867161716142d84b09857600f40784b07934e17bc4994b05960a26942f78930960b17642ed8924947b14ec51e4b038d02114c3554af1876e171a3cccaf10f312a8e2768aa2960319cc2e3480b83620a723dfc80b0f7d2bfe33e85c695fb06fc14e4afb8cf6172240dca8310352be6107805c95ef0b4c3744af58ebe1f542524af385461ba2578c8290f1d2bbe41787ee8fb320743ec4aed946e1292575c82f0fa92ba616986ea95cf08e40e84ae585a613c437547b394ca1fba00fc5d30bfa181c434801f10c91dd63ba88090f652b8e0d085be95c3191c382465f8cbe0c6c3834adf875216e256ec5870d952b6e32285ae8ff31fe441787ba95b30a8c3754ad786be0f0a32cc65900b91e563ae879495ab131c373401f803e007453d4ad3872216b2561c65d15852b462bd85bc959f1fc43c74acd8ace2b2e347871895930ee42e34ac7958a1df2549c71b15261c723d8c22d00e50c3e3d8830e958b20a43cc47f190521fc2561c65f00b92b06513878c8f031fb43c04abf8c261b9a3c2c8210f092af630c8a8095771a2c38c4ab98726017255bc25505920a6a3c8c7590f212ad63618797105e2032559c55d08061472558c66300b92abe33d871a904f20a44134aad89d61bb2555c4eb0dd52aa616486ea954f13ac3734aa589d62a8e23784c09543180c54e4a9f944e1e5a54ec2d10dd12a6e3ab87fa95330b2c3744a978cea1c623cfc75d0f3d2a5633d8718952715a4341807295231d6c3e84a8f89162a363f9880b0f9d2a2e1378a898fa22a1e3f6879c950b1ef4541c8290f952a0616886ec94ff293c3cd482d905e20b253ec55f098929ee2bd859c8f5b1d7c3d647938f821e4a53cc5f70dcd1f063ad87c094ef19343834a7589e61b9a539c4ef0dcd29c61dc85cc89d311bc27484c094df0954164829c94db17f43734a6b84920c1c1354a69848e0a9c0d4826f0b7a299e3cb8a65905e1fe2531c41d00b929861be859c94bf15ec2cd4a118826284252ec46f09d612fa52dc5b10b5e107c32d805c94b316c42d7841f072929462208a5094af07dc31a4a558366180c2e64a51846201ca522c2a50baa1adc3578239035206142dd8a3b839628ce3fc8a2d905e1e32508c4150e091d461a3834500e51c2e34087188bd303440678a1887fb243c052894687f71e9c0b0c80b0ffd04ee09d816113cd0d661a385690e4104ee1ac89e502760fec0fa81f703de238c45388630dee28ec4e7840508060ffc1fe801500e6017408d82650a7617a20b0c3fb027618a40fa88e3114e05841fd813b0c521c6a1acc13b07f607d40fb81ef11c6229c43186f10de6279c4e7840508060ffc1fe801500e601741ac811b04ca0d1c09c82f482c31c641a381608bd30bd40aa851686b304ec1fd81f503ee238c45388630de21bcc4f389cf080a1d4400a82b18236145a0b0c43b00e504ee1fd81f503ee07bc35b88e3114e218c09d870b0d8a1b2450883fd1382273c37b86f313ce2794516862d0c6e288c326864713ba278451982f5068e0d0c0398961131a0d6400a808f08ea26c40b089a106fa17ac2cc87f30eb21f3c1588a5082c30ca437989e50dee) (ReplayFast.packedGroup 6 0x9c2d84b278836115a3a8c57b16591a863a886a1006a00dc0338069110e29bc0d58b2700c52c46156824f06560a1a549c61515391a865c48b5b15262c44111868316b62e245c28b7f0d422d62595c46109b62caa407c80f0d852c465ad8b8900e615a454b4aa5890e2a141e94751971a2e245c28b5b094209a4552855f08ee1c7438c8b110ea21a0c039834b02a22cd25c6cb8916b619ec54a8a6d0bfa1c6c2b484b70b9e1ec601b87b0954b2e245ad86470cea1c1c38d8aa505ca1d44318800d16352e2e34183450e352e262b3870a970f008c013849c96af136c2308b56970b13bc55f4ac78c0e16d2552c2fd16b61c6438d85670ad22a9437486e7098e13ac27884ef158e0b2c1a6822316ff1a94355865d08ad2b1e151826905ae0a141a48b7f00e609244498897114e220c44d887f007a057405280f1158e09b2552cb5b0e361c642b3856905fa174c2fe86070c2618543508b85050a0d245bf8073049200d401c88af1126225c45588830af60ad40698aa511352e161a6822316b12e0e124824712a92e0623784eb09351a86350845708321c125bfc88f12aa01cc5bec34b0ad21c725bdc18516ea234a5bcc8b700e52dde0a884c4966b2cd42624acf8256146a410cacf03991d6636187590b711dbe410876e96eb29fc13547b38b721ecc2cc40f78d8603dc2524b738046009c24f48079042201a5b8c24904d52a362438a8d0b392dbe1a182a0968b1b6c5a24b6d8baa0df41e78a85090d2dae1238a52944b17542cc481d905e28923e6c81d0f992da6546859896c7097436548c38af6176c46147ab8f721eaa5b0c62b05f52d7612a86ca966715ec31c8b32968b12942dc8b3b82c21f6a59ac3c30022004c1b582670d952c9e18a834c95eb11341e74aef88de12f2543c585032617ec2d847d18fa22a1c1364aed819a0abc5af83350eae0a22516c00f0026120247dc2fd0e0d17a614485e9050d1dce3b9805e919719d438f47eb8d0a1c623eac8e300961f5446588fa8fab1c6433a87d480cb199c35440618fda1faa026c1f705f5012e02588f311ed012e025804d00ca018429a856a91e7238c3a088ce91d71b0c0e68a2d1019012e02588fb11d623cc47b4a9b84ae0bd2521c0b7020923ce39388e291df0b3408148eb809a019403085350ad9012e025875e91cf091c13548db85fa18dc38348d786521c6a3afc8ef0ebe238a027c09911ad012e025804f0abe2d6c2a348d786e21272469c18514bd1e8657787a0809b013c025804d11a6157c2a148d391f6238c465c735119d230e0c2859c903317dc34947ff8c6e16623feca650f911fce052826e8f4b06a42dd475b83521b0c2dd87599536203a1b7c81d0f490b0e40e87fc81a706141358a7f14c1018e3238706809b0194030856f009e012c2a4806100ca15ac28488e305862da42a580d3009a23cc3a187f2809b235c46d88e30992117c28f807b00f2018443d804b10761d6c026800f04b2097c05f88c5118e039c07e88c10eb213f2026c6e90d8e236c264851f10f620ec40c88e7009a1a144758a7b11a60f7c27c83e706de23043ff8014809b1b1c031804d0e3618d417681f89033181c3eac8ef0ebf1d24467475b8d8e235c46d88e30992018c43d86e50eb613e457b82cd05aa233c46988c70dbe1d7c3ea81c11032239c2d7865715d9206622f8a7b06fa23ac24385cd0f920e7c57a47d591a61b1c46d88d700ca21ec41d801302e60f0452c85cd11ce29ec475475f809a20ec0b681968eb70a8c46b88db11c6132422f88c109fa1d6c4628b6104aa095c46388cb119e2d7c3ab8b448eb70a8c122845f167602943e487d10ebe1d6c3ea879d16be09b4463825d16c51ffe22f825b04c22314463875996ba2cea3abc7dd0fda1ea2069cb6900c201942b5850b0586152c28f80d281ef1f5c414880e81a71b2c467875711e61d2c2bc88d711b6238c264845f00ca21ec41d88eb0db620642c4858b078e005452188d309fa0ea425287d50fb61d7c3ac87c90ffe2d2c04c809701ee034c37488c70ba6183c2de81a91185290e03f807d00f218341f785a70d5a2bb240cc8eb11ae236c26488e714f6234c40c8a4295db1d244774a7b8db6117c1d4837d094a28dc2434a4380fe01e4521836b06ca0fba521c07f00f2019443d804f10760f1c1cd83ee8fe72d6c47742c3858623cc3abca4311c50b0e37582c311b6235c2a5851f00f601e4025883b05462cd44628757118203fc16682d5013202fc46388c300221b7c12386e711ae236c03f807900ca21ec027883b0fe6239c1cd818504de1e743ad87d11696132c4698601078e0fb23f9c45f0c1a17dc46988eb09960ea43e5caed16951d5e59a88c50546117c26780a516961f243e587cf0fa21d7c3ab87590eb61f543c787f30f3a2d7c46382cb119e230c3738a7b094a1b6c59388eb0bee239a53dc5d314f623ac30085f70bfa234c47388ef007a06145734a7b8ba60e7c03f80790752234c30683ed11ce0dc40c28a7a96bf1b7c5af4b358546117c5548b6105a60b4446388c11186233c06684cf09521f543ed875f0eb21e343e487ff0dce2cd4469803d16d62d5c4734b6b8ba617dc30388eb11de06a45b2c239039d2cd62e9807f00f2183430088e711d615ec0d484870b7a0dc41cf83ec90331d2430988ee8587236c46b854b0a3e030c47184c91486))) (q (q (ReplayFast.packedGroup 6 0x36425f4c3d88d61f8261dc1a70346285a61cc4470d5930de22386a8986b16c42d68211032d30ce32b86a298632c7422b4c2f81b20a6a616c18104d530ae3268c2b171a1c12615c6630b0e1c1c10782050b6618bc319838b087a2c6a614c37102f22c2a613c5870c9a1c1438385ad083a309609c85429847004c0b48a58984330844d884cb1341308626484d11335307e1d48b44983b0cdc1444c1b88820f0260cc5850bee171a60bc5850b59305637582cd1209304e27b8c11859a1baa607c44d07a9303630086e6981727744e1854d13a1237e46f800d0012002c4044c0984921f82603c2cd0dd1301637c86fb13b51f1628f86370e090fe61fc87530f890b064a2854d12850ae660282c105722472602c923057a24f244fc2ff113d300e37c86f712ed30066008c03139e15544e04c038a9e15444df4c0193ce27342a689da97ff093c14341e983d218c25fec5670ad200325fdc435087e0fca32dc1f70cb52fe606684ac97ef053c08f4bf5872616ca5f9c22b045e05da5f8c1bd0ba12fbe5dd862c97db01c421d8beb8c6a224c0fc4be98bfe171a5f3c039006a13025f2c4d916bd2f8e21f83c6865f0cbc19b895697c3053c08e4b2d804a2cb25efc44d007a0f525eec025004609fa5edc59517b309643654bd780d6019c2b74bd58dea1bc44c14bd388e6164c3654bd182a6038a35cc6b90d7612a43ab828a979f054c07340798b1e171a023c079008d2f365ca891f055e23f25cac2bf055a24025c7c003000a099a0bac01302ea101c31a4b7b893a04dc24c48af84b611d4365404b809614cc4574b3381ba0a6a593c6f30dea25da45bc83709a621fa1c3c361070e22da455c00f04b622aa53dc059023922fe0128023050522ee01c80370ba122de31688930cc9223e0b5888e9167175449848af8a1214dc449805c915702cc453c27f04fa083c0cc48a38c021bb244fc249056a226e0c2826a912f183437648938c5a081c31a488f8406065a445c18314bd221e2ed8b7a9107132c53d401590de005243fc85b111521ee42b888690f3213c4414875908e21fa42fc87510f520de4318878906721c4419482f90ee20ba414c8531051205e4228816902b20f440a481390d6204a408c8671021203e420880e901b212c406480990be2022039c83b00e51fb641d87ec8fc720e43f14033804200ca014c83500511ed600b87b4808f008402340438042010a022c021008900fe03a803e808301d4020403f805600fa020c02b008101ce41b8072801b0034039400b801601ca004c00900e5005645980149117227c00a488791360052441c893002921fe445801490f722ec00a4879914e0052419c8b7002920be45f80149053225c00a4817910e005240ac87f0029204e4578014902322ac00a480f91060052406c88f0029202645180148fdb21ec00a47e390f20052034c0690029019e0338014807300e400a4037806e0052019c033002900a601480148f6b20cc00a406b80d6005201ac035002901263da8048800320240004753902e1d4a3b2c8170ec91f86414880e8fbb20a43f147af90521eba3b6c82f0ed91ee641787e08f071ee43c140878fda021a3c4c7ed0fb91b0e40a86c28eef204c361476d901a1b0a3b5c8110d85050e3c48142810f1ddc04340498eda01223aac76b009100063aa80008ea71d4c0004a578b2a295a2f4c6dd0bd129a636e8a68867b19a419e4aed8dbe2bb2069c5ef01a51ece2bd87b28ea317643a84a19805e2862590c5df16652c6636f8b8e90470adc411477585aa1dd252ac25f1729234e2ed88d2835f00bc0d7444f8b22295201fc019007d02a603b844e80830064020401b803602a203fc07f164d2b5e01c8ad6962b009c58c4a51804e2c5222dc03516410f1e01c83c6878300e41e043c580720f121e1c03907850e660138398808f00cc023445980fe116a22bc07f08ad08fe03f84588177008c05d40bd804602f205fc023017d01f603e823e848701f412140438066010a022c03300890e5601c8a5081c300d407040e3806a038a072c03501c9070601b81c081cf00d40734241804e0e52060c0230181067e03e824082bf00940cf407b80f6057a0e2c0370389070e01b81c28737009c1cd4397804e0e5a1cec02707390676012819c833300940cc419b804a066a0cbc025032d0c8e01383229797183c3764bc980b60c9a5e3c4030a292f16201863297870efc2e844378d4a10dc356468788061634343862c888b100c2224bc183420e7c2e64bbf8c8a1a925dec12d05e92eee324864b00b91dbe0f782f280bf1dbc02f421d843a086c1434bb983de08525dbc523135d2ed612386df019a0aa4145875709591d8e3b1874f8e9e00025d9c6190dd11dd630c87749763161c2d74baf819a24223bac4f90dd919b610182f28cd71a14390433d8cd619b402f877506792eb60fb82f297570ec42604ba98abe1c825d3c4770d952e9630786e89747186427786ee974318643774b9f88ca26ba5cec38f0b59196e17d82f3025628fa32cc65b0cb12e6e0dc829897332e6436c86df13992e664ae86d712d92e5e4fc86d713892e560df82a0972711c429a8709164a2e4628a82130256284402e47b78b221eda5c7c0cd09b212aa5c6c53f0a7a01725bfc1db03b20fd25adc05900b60c7a5acc4c916a52cd613f827b026a02f252cca59165b) (ReplayFast.packedGroup 6 0x167c0018005000e34a442f8d0910c620ec12280530652055450380730ad60d2429a8847171e09d442b8d011662132440a82a31a21281e38b86c7000a2fb241dc6c9000e0014001854b0aa2153443b88090e321c74118883b068e0bbc69c807290771c6438e82310d9220ec029805100aa34dc1a58073140e34e621e851c9a6f1c7438c82310d920d3413a814d0e0e187c28e4d3591ae0a22699c5bd019630ea698c6071a3d34be3a088789a5b185468f459f80060014003859f1a57217c694c8630e82213a693c007000a000c2fe86150c26204c4078c7b10a534961bf83771455348e2e986df08be001c00280030f9a1f64161848706fa219c2fb860f1026203c1d486510352152c5a685be9a43184c68fc73d0029347634680729a37132422f8b5f146e233a68cc8771a2f345c431459f90c6167c43b8d178e6a213a5b9c43b0a35167e02980510e12167c12a825d063d167e38482fd0e0a18dc42d88630d922dcc42b84c908be014400380050006211c36f884f1a3209d412b82e3102e1c741528bcf0292167c40a80cd02ba2d7c68b87de8b3f091436380230042001c002800301fe03f437284f905aa2cb4429880f10ce0614586837d04d629fc2cf427580a2001c0028003171e09d467e8d0f1029346638486c9000e0014001854b0a9a1c6438e880905c608c428b814d0699345e1578245000e001400187830f5603ac14480a50656211412b880c9a2b1a3438d4d138d9213ac5c34d0f9096211c1228007000a000c37584c7109e0cac1578d090a96344443f8d0f10c5344641d8007000a000c36f80cd05121ea43c48b5f18aa119443d8acf1011343e0038005000634363508d0b8e920052684c84f10c6341e3a48a9710dd3416342886a9a07051c38e4cfd8dd6008c010800319fa13c45e780fd0293052403d4d0185a62cc418e83150a721f5402e80030042008c5ee884f10c6095437584f10e6a21dc67e8bcf0aca33fe03d80fc99fb1c6438e8231069a05440a380fc966322fc38487d51479194636d8b308c9f1944327805c99f706a42c0828b019e1d4a67cc6db09562cee59d85bc86ab06a406686db0752179c01e8b190fb61f7c3c887830f56073c0778355051933de1b48433078d33d618d831d00b9298e383870506360c745314af98e0e1c142d7813915f133be18b831919dd33ce1448cf18f561b0a677cb8d00ba107c3824ced88c214844674ceb88be133c6584ce9825a0be2673c4cf16711dc63b887a299cb0bd410282fa867b091c2ea857b11a6221c0d487ef061a299451385bb05160a1c09f833c99c71cfc4cc4ce1832616ba664c5790d8a33242cc4cdf86860bca66ec13b0df625e265dc37d08c232ec2cc4cdb8dea04ec4bc48e391c6002c0048836945305fc5144cd989421b6c2de81a105320a741a580e2960316345804cd785920a620a0c0310ed2050266ac6dd144e1db414482870b0203140648a1899a70c1c2938a8984da2a24244442d829603820a0c42d0282285210cc28904320a2a668c1b905960782667c09b049a09b255cc49b093a04e455c4beb8d8e2faa666c00b001a00d2665c4c1087e2b5a664c3710931331e2308504998b03bc661c7830fbd209641287b90a0133065488776965f0adc5974cbf87b60d7c1cb4cbd9512122a65dca4f0ed532e6015802f115206140e64ab18cc22ac265bc379079d31262c38025004e312265ac031005a12aa60ec585183932ce44f89d0996302942454caf8b721af42524c8d84be3232656c361195710441cb4ca98eca1d52651cca3079d225e27c8896994f104428d4ca58b5e16cc306824099472bac3dd4ca188be1292451c4f9114523be06c84f111dd327e130825f10f128762778a1c993b2f8428d4c939926145264dc6450b5932662d98c97911e18ca292c47f04c21b2a083c525020e141264ac03d07a5324e0a7851a9923097c647c5950d9532360dd8298981f00c40158c0f112930762fc8ac8874b11241d283d4976f093c60e4a17881e115a462c8c5001200340058816885714b45db435d88560d7450b4c8b8af6176c2ce4c898016203a643c00b106532161c885b499070e4424c417b82f628aa640c38b093131fe23b84f1187d118e231809f091131f60b0876a98f715ec0694c79814603c263bc51f05fa1c2263ac7090e0e198c51e4c7386fa0f4a3a7c57f0afa1d3a2bac55118a9086e3ce878115221e6c3df8a4f014a137c01e837d04362c242ba83d698e3161460c83bd14b131be3b281a3007e0732630c4f918c131b622f89cc98d72664195896c98d31f445a54c678eda1fbc2cd4c6589e2304210dc37d0bde121c35e8a60842f085c10d81ca98c713bc6064c618c1a1b9a62fc90509e2305262ec64d0e09316e27c8c0c98b313bc1fa4c578c0e1ba262ac45f0951314e053826c98a300340048036989b16143228c4c989f161c32885b2989b17d42d74b93830a167a5c8c7090e0a2e4428b4acf8a6a1c1432685350e121c14109847116e62e4c567813500ba284428d808b17c12b3e10984710a6a2dcc24d849f09e6107c1cb805d06c22b3a625c5810b06285a624c64d0b652cde54f889e9517029454588cf89be2cda236c46d0ea5201642788cf0e0e1c2429f8a228c87190c0248804988f23a44568a34988b06146204c4382ba03ba620c7f1158a1674027826e987f)) (q (ReplayFast.packedGroup 6 0xc36f84d5019a050443d8d3f101211942a68aed095221dc3ef87ab05120ca438d86751a15050642380cd09aa1b7c427815d048e0a9441c8017014a117c075877d0ef62a0c5628a2715d62ce4136828904323154255852b0a5e0c240a04d4b8c2a0b5a3e8c0a5099e1f4459c4d498dd61b9c30782d68437029410d4d4789be218a6a2c61315e5350e0768b3f05152ed61d48bb49a83184c3774b21830a17bc590433b83821742064c6d9067603241444d3f804e008c29a8471093d2e1e2378b8686bb03141ae4d3d8af603da69dc7ab0515344626a8d108b9f173c4354d1388c2344a69cc651102534de06884a89a63159438e4d2d8e860052689c0a519a5103600380050006118422f8d128817102c2068b529a0b15ec6824d1390fe157c4044d038d2201ca596c335050d055e00380050006055c586c83315c7213c246c74710c50a3e0a48d0300f509d63a38832839f1a0c340807282af055c147884504ae0954425884704ea073c194833710ee1c6c38e86830d0215a403941cf84ea1234147884504aa211c12b884b02ae344c42b8007000a000c37486eb170a2a4c2e986070bfa131c2788853101e219c40988150566073a13ac007000a000c13a8878917f217c39e886284eb0a3c4228255091a22fc12b805100a60c9413a8877000e00140018ae2891b001c0028003109e218c6858157091a13bc4298d1310ae1b1c3728b2d10ce0df4003800500060a3c42282d1101e0b4c40a803d10c62c342638255108e095c425884f06560a8c029805500ca21ac57f84571a5a1aac2e4822100f934b633d8b749a4f171c68cc5cd0cfe0702246c28f108a095442382571096213c1958007000a000c168880f05a6205415181571a26215c37385d310c6137c246886f170a181c2fe885310ce204c0e7c03d06fa01962bd81a90dba2ffc3d187a70fe21e443df81610b32073c1eb85bb0c6e08cc22380649a1f1d24427421b830a086c1374cbd83c20794110819e851f218c0038003000a213c6858157000e000c002828f10be213c43186a116eb1cd443b4b2186fa298413786bd19792b660038005000617f430a88131186203a031c2fd00c52106278867385aa1baa246c84f0e92218a147c245000e0014001828f0ce61234414860d0c3218043098867101e204c00a86391a1e221a246c48d000e001400186eb1a1e055c68988571082219c1be8673051e174c1228007000a000c69380150c722b64301880f030a2dd45c94ad9800e0014001801502ae344c42b884110ce0df41e4828f1026186c59082d50fea205454880a51a7121064318007000a000c698828e891b19cc14781571a26215c1228007000a000c26384ef09e2214c40a8863014a14b42468d3110cd1236003800500060df424687cf0fa6293c3cf826f030a210430a8603002a2c8440946738ce62b62579c725002919ce1478157000e001400184f1102a218c15d8d2d10810a3e579815714e61b1c596886702ae344c42b885306fa34643cd879d149e2a4469b828f108234e437684c70ce534e60ab8d1310ae001c002800305aa20542718673891a14b4431428f8d8e2cb443381571a26215c429837d000a071c0c28b0d1726322c2ce86370c7221ac35e886f091619cc263862f0b921bb4113828f038134de0ab8d1310ae029441e8d2989e21b9a691c57d0afe28aa68cc6c7165a219c0ab8d1310ae0914003800500063464052883d09e21bb416a884f101e0c3444d4d19848a001c002800304da343e18688789987330c0764d09949e2e4a67fc6071a4e219a5c7c5cd0d1207025a7c71d10ed2cc622f84cf014a2d3c5af4ae38e660052503c6df14a520ee0828101028a01ea0abc1571a31167e1be81851519055e42d8863000600140038d2910be20ec2cf851f0d8e0144011802100aa3424503825704ba205c4238bcf02ae2b8c42b85431a36158c2b2883d00e60d140a4871b01fe1a4437284f910262cb4429888310cd2b8e0ab82a310b6281c12e88470dbe167c0018005000e34a442f8d0910c620ec12286c90d8e14d45c384f309ee202426386e510a620542328b2d019a2d7c43387df0f560a2c14481a106521c6c33384430782173440983a90af617645a2415790b6281c12e88470dbe167c0018005000e34a442f8d09179e095c40b88631076091437486eb0ba6131c0ab881315c614d427984f71012214c40a84650752194415480cd176a1f7c0d487ab10820a245d2832910ce1c6c2bd866716892b8e12e8847000a000c0038257102e147c43180510046008402a88570a86346c2b28cff1079055e0018005000e34a442f86eb098e1ba442d859f1a12281c12e8bcf108e095c40b88631076147c1228023004217f43008603002a214c407844d15c6215c27e8d2301fa1fa40ab857695c70a9c26386df000e0014001853509ee202440a8465019a2d7c3ef87ab05120ca42f94a07940e1c6c3428003000a001c694885f140e1c6c333885b0b3e3424431883b048a1b24028805510261b6c598856502a620242a18465170e13cc26384f710a6205432887df0f562b8c4238b8f1a1e033415182d1051634060d4880e95c7131c42986510fb605841d486db1a021ba414f85d315c5340642983a9098e1b1c003800500060b2c372880f165a2c34433857b16892cc66848a070e36110c68e4a0790b6) (ReplayFast.packedGroup 6 0x215c011842910ce005c0ab8007000a000c42983cf10f634fc4048465109e12344388c13051e218c40b854d0e6a21dc41e88130af60ea42ec8651168a1f5c3ed8667158a058438d8cd906860b2c425889f101d20f642788630e9221bc39a887700aa2a5441e843508ad20f6427848d10e2218c39a88770e9221bc00b80530bfa009433d871b0d560d2403e43cf90a6001c0028003079e2c322b9c74710f10f3e214886706fa215c22f8023002e001c0028003051e205c668883d180e174c4318d0f10de2b642fe87ef0fea204c57587c1075219442b983ce99a300140018007051e205c214886706fa215c22f8023014a122c668880f05760c22668c7cf149e1f2453280170852219c1be8857000e001400180250596204c374857b07521b6c2ec86150b3216e434b8014970f001c00280031a55216e052830890af001c002800310c6215c697885e90af000c003800510fe218c42787351aca21da011c007000a000c5868023107a131c60880168047008c6a388568047131c003800500062e1c45b885b10e2131c00b886309aa20f41668022951f052c07143098bde0df4547857c830f0c240c38272992b11942a684a498930f0c2624c2d846e060c0e54bf78bb60ea41be8c9496430bfc12488868afb061459086bf14c10dd61ba857d0b3901ce039801697bb0574075402380a2008c010883a96eb11942a684a8969f14b45a945758dae15d2012c0170042009459cc60319a12b8e22f84aa917f1cdc00a486b8a2a211e221862c908b1a2c2b187209073171426248358446067a2e7c1c3045e357a214c007000a000c21488331892172e42f873b10f101ce1a4834b00e510a66248007000a000c21488bf002910a60138007000a000c0128ac7109e195c59c440d845a070a1bcc22f03850a3e00b815700460094164827e815310a405441cf8e6a218a0bdc54b152d005e00b8845109e211c0038005000605ec127880d1672055c0118025062a0a020bdc017108a213c42381570046001c0028003004a05ec195880d10c60a0418a8d6082f7213c003800500062ce40038003000a055c0118025002e21140bd827f15c621c416988150502213c423831510c61cd43a4887710de1a8442d8d070a9634420d2c4cf16bd05ee00b884502ae0a8c5ee41498c0e1b9a00bc84f10c6005c5ba41418b1a172a00bc14910b6218c0a0883d109e008c0108007000a000c0bd880d081a0a3c00b87a90f120de442b81a508be13241a2834700e6039c07f80fd09f20b5437288530382073c38c854b087e19442e741cf800e001400181cf1a150de62068141107a13dc5a741a5834a09a40018007000a05ec406815700a6014438d871d17ee053c6a741a5802e1ea43c48003000e0014206828f0292216c0a0883d0046008407380ff098e13dc27c885710a61c6c38e845f1a06152c69c40178006001c002817b101a1034147814910b6050441e8847048e213c1528157004600840c0837901fe03f427b84f90dca0b5442b8853101e33cc435885f061a005c38d871d05ea0bcc221814f1ab1005e36f8247107220d40138017004a0692435c6df00a20154616870906520d141a38543050e01cc2b181a90e321a3c4354cf384d2000c003800502f62034206828f0046050441e802106f203f407f84f905aa203c42984f710ae1b94423884f0292216c0c086df048e0a9441c883500a601440138017004a0bf41938c2d034b0ca41a2834705120a1c03980cf03520694212886b142a2c2c433874f01a530b638d871d088634745fbc15700a201542b2814f0a860bec310870486f3000c0a48378851f01441474bcf861230b20bdc863028220f44278007000a000c0bd887b169e13dc13a4b4f8292050441e805100460084001828f01fe0de60738bcf02a21c720bdc007000a000c0bd886315c621c442782ff108e091c15286e719fe342a0bdc8630292216c264826900a6014416d831f109e0bfc0a0883d108e091c1528007000a000c3a3887109f2214c5a787a315062b146298b7104da027c3a0885f19fa0b54384880f0a3e2d4c1bc837302f52d3e0a0883d0292216c42788630e8e21c427c885305fe211c19582db0dbe091c1528051004e001c0028003004a2ffc0d08cfd0dca0b5440781a910d62c2c43380d31a0a15e42e4440d909e218c0038005000609d20a4c863028220f44278007000a000c5fb8141107a103406b80510046008407f8149028e345c5a7440d90c6213c5ba8141107a000c003800510c6213c2068bf789e209d2206c157028220f4028807b1ac6359c3658847004e008c01080ff093a030c42b840d0dba1d2c435440d8006001c0028d630abe202420685790ace01cc0288bf7108e213c0ab8d57048e0a9419586fb19e5359e0118021096212e407f4d658e921d1c43786a110e1358e431884f0e921c640e7886e9ac31d0442f4d038d1e340a6afc2270c5d357611883509ab71d1400a4d59845601ca6abc80d1aab07d41a282fa83031b7c12382a506660344144417b907220d400b818102f5314e1858c529aa705140734d518c061bb20a0c14110c5353e19382f49a9b07d417d4141800e001400181411a1b20cc3a3884e8283213c0018005000e050459cc85f0e82218a0a0c863109e001c0028003028221fc68b8d0d10ed05064278863108e091c1528007000a)))) (q (q (q (ReplayFast.packedGroup 6 0x1a443904d77829635da6c5c2f10c65362611882290c5d206e40d86e2886310c450b46ff86fa132c22f857b0ca21bfc3eb4d87880a0f0237fc7f11506166437f84869b0b117c26587509b0724ec12789389b0325ec0c289209aff0a9415a891e9afb05441a64d7b9aea12fa6bcc0570a9135de048811c9aeb1d7c38e8d610e312bd62f5837d09b62bd26b9c5d90baa269a6b8c75f0012288a6b7c57b144935b666989de885710ac4d88527139d35ae220862c9ad30c8c28e8515025a10742a441b5836a0a625eec0a5056e2f726b3c2cb05f605c40e145e988be132407b86c3075a0eac3d585e89a2b0d2468a4ca38992117c2ea83a906fa1134651865081d70a942648247019a02940ae8a07167e03aa3b8c771140d35963af800b001a002442f4d6387e20fcc20b839a9577159c55d4d6182a20e52689c22f10cf1d7c4334cd38e82264210bc639042d008e15d802286ab13641aa4c7188c2334a598c24716612dae2fb8c7096670aa45b5457d84c22cca2a2c75f025201722a0c54100b2151210dc5ef0af9008e2f7821a803b00740114355855a0d52669c24919a530ee0178c3a97ef133c5fb4cfd8492344a598c2a9166131c660e8c70870f0d941c346b98dbe1ae20bac6c702e9311e4348c46965b1b645964b6b8dbe2daa590c2b516412f3e15a8bce820f1bec08343a589a20e925f6c44317d92fe636f8bf897e316445f84bd78b2a2f5a013c685004d337e12e8cde995710e467e45a78b4e32aa039c16b00e510b6048842c9abf10ec31a4d598ebe002c004800d102521e63af800b0012003443c4af195e2355a547c091151d355e3af8009001a002c42547b18ebe1ec2433c00b10cd353e3c187d29a8f14b45ac48e7854a239a69fc2630d9534f623786ca896712cc37341d1807a0afc0e84d3b95ee13f269cc36d080d34ce12e8343053132be12a8769195e003c2064d2f945a1b2a136c0a5055209b2695c33514c534760b981c09a2f34ec4014b71854e06145c98a7f16e134460b581989a1f0c543864d0d89ea126a683c1f70c5d29f623b8a7c836306c414c4d05801e05a43b44d0385921ba2680c24705152b061458ac103991e2e2798c0c835f1e2c0d74cff88de13ac62045bb8af616ea66bc25519ad15d6264857499fb0d9c1e14cf788f61b2a529c6d90aa21354529875717f133d612b86ca99e711942aa8650870f0e2c1c34cef8d2618ba66cc2cd0dd933462fb86e8856311fc1584ae78be200f415f8ae6999b101428a4a0d8bf62832657c27f01121da21b5c36b078d307e22f8c1e91ef0d941cd48f38236146a3eac365072d085e36e82168ebf23cc47b87d50e0a191c3af4cab86ca07fa63ac7e10f46294a628c39f160130ae05b849a965317bc0c28b29113d2fbe30a8a9896871adc3578b4297cf284c655440d853a103414d4be3802202f25ebc1f70c652e4613f827b026a2e425e8c25704f60c46188831300b92eee12c858b04fe09ec2d785b1026a107c5c8c21300b92e36131826510e919be5328aeb171a1294256866f0d7a119c2348d32971b29945758cae970f136460f4b7388de13ac24c4b6f88fe11f443a446d884204e402e446b88d611b259ac3170e0d2c8e384870506321232586c28f063a1c220dbc1b70b91231e463800b0012003443a4b0395f2265c3978a0495f31c8c39d899895b302dc13e4ac388e22dcc5924ab9812a2f42460c8c10016003400488149563091c36f8d3c94c7091c152828694b70fd467b83f094972534523c93d0e92251a520c3e7162928c61be8a30947f09fc04787688007000c5314a3d800633ba514c00319e9288e0018ccc942b000c558464f8006193a45dc0031481222e0018af890ef000c55c487180062e42437c00318e9219e0018c5090c7000c615465b8006196a034c00300d1215e0018bd690a7000c5f7404b8006012a033c00300cd00d6001803480d7000c0354037800600da427c00317cd00e600180389097000c45d483d80062e3232cc0030cb11fb60018bba8ed3000c59a457380062c8a246c003158510a60018a3c879f000c52d43778006292a02ec00300b90cf60018a3e851f000c51142718006291a125c2fd04e1091609c812d05ed085e153833c83ff107c1cb41cf89ea03fa0c1c411080d05f6105819e82af08143194073840607e202ac12d023d014602888330c8e00543a1883680a3000c3f68a23063a191c00a864d1022194c32a8637006e00d401c8069006601ac537887500a21c2429f8a3d026e21ec1cd823f10122c6c2308053048a095c5f5880d0cce1a1437d88130dba15ec2ea8cbb0fc220a43fd83ef0b761864680405384fa0a04168819880a3191c00a882f0e6220da013c58d0ba1008e1bf8377145100862bd802300420094013402194be222c0104027987628540e581ff0ed100960d382170b75008e0c1802182fa28aa00bc003006e00d41228247049221d45b7880c800f05fc125826e800b03340754003800e00140018879002e073c43b4017800e00140018863002e15cc419401790c6008400b802300a60094300884f0e9221bc33d871b00e60d2403e8b028043001c002800310c634344318007000a000c01086751a1e0052010cb87051e005c01188570942014c02880270042001c02a87190e362f8c0398343086a158c18f83ed0e1213cc2a14023970e) (ReplayFast.packedGroup 6 0x2e5a708c40317ad383e39f873d131938367068e0f121213544d84e0f8992133c4874e0d938226b426f890a9c17382c36f86dd1389382e4ae86db12c9382600982411c0f10445eb4e0586462f5a187c30f13fa28043a189e499ab14b44c649698d9a25a436f89c898970f8c20b8240867333543b683391895286650c828690a701741ff88529c07052c04880e69c03061415a81cc9bff18245694ccd88fa33326f1c00b1bc537f629a8c5c9bf71aa4351821f0402182c03e4af995f226543948a029bf32d4c2438461137d37c6363827e9ab711ec06d84c497fb16343428ac8978716146f84a8786e22a1a369c0b709d91b3e2c285fb0b911b3636986cd12ae1b4c36686ce944708b40e046d18ad2159c43346cf8e8e2582366c6d1142a1b3436886cf1786159c2b48a2301ba098400483491411288e5e185670ad21a1438d834914462ff25e1cacd0e3a1c643028349069619ec5e180091ab537de12f8066943f1a0c38d460586920d2c00640bb893a2dec05d43b38c0a0ecc50f4df58e8e238a1dbc68f076d356e6ad887898e302944b78c71132d37ce1de80389bcb31e46f24a0d8b0a28326ecc0dd1bb137c62fd8def831629626f6c73713fd37ae11186a89bd304ac3844de787ee14026f2c155088608c46f1c009001a20ba63cc44302aa08c4005415b82b631e2366c6cd1b99378623d8479105d377e35586a3041a01f2353c6590d4d37261de83bf001200e25e1c1bf0b22002c3478bc29a5b0034004800b10fd0b1612a82c51b912ff650a8d2d0e32159c5fe88e31b9f1d1c43c4d2d872a1a3c33d8dcf11c600240058d2c9bb7159c6ed4ddd8e8e2642054c3d301520f5a0cfc1e303c208240cf4ddb8d161c826ecc5910b1e00d23b4c769017a375e02b81989bab10cc1e04dd3887e1c626e8c18f04fd373e5fe847909891b3e36789910e8e277a6e6c9990e8e279a65bc45f0dae03da205c40b196d372e5c5871b0d0235c2381c70304fa02d42464dc983720a72089c471164a145408983ff00b9371e23e847f1025371657b8ae909f2186a6e1c2cd0596010a6e0c4eb15dd36f630c84f305961bb232ec5730cba36f26dfc4f3157d36f638387051b7714f45144db983ce18ba6dbc4110c6536d638487050cbb19745144c1b913e15ec55a4bf58b92306c2e641f383e6002a50ac9890e8e2702247c56b0e410c76348871a8637123c18d831d17e9123e36482811b6a123c50a870c9b6b1b2405c82809b671c346d8c319062e01726d5c7090e0a0c6450a4bf58d8a017450a8bf49b4307dc0bb4d99851e1c32686cd0d0b2616544074d0d8c5a18cc11586770d5d1d7e0568d0c88db1d7c2364b918ebe2e425e8c75f17a12c8e3af8b2297771d7c5dd40038ebe000a51ec75f147928a63af8a2894471d7c5114a158ebe2852327c75f0c9d22ee3af88ba91171d7c44548778ebe21da438c75f10e121be3af886e959f1d7c56748638ebe218a32dc75f0cb5214e3af885280171d7c00540098ebe0022006c75f00192ff63af8bfc907b1d7c41e46598ebe19623f6c75f0fd915ce3af8572891b1d7c24644298ebe10a21e7c75f079d010e3af8042808b1d7c02243958ebe0e5202ec75f00b90cf63af833c851f1d7c14742718ebe09c202ac2f905e6053402a43b7876e05026bbc75f10ce0024006800b007205026b0c6470c6114ce3af85370a660172644c4650a9a1942276c46f09da1272099c0b7026204cc56c86c90935321e15b8cce96f31d7c0068c8694fb1d7c2b1856516f1282638d8d130541107e362841f0842127a4f6c75f032633842d8841f1721245e4b081a913bd1fde23d80e086231d7c18842118426084414146bb8ebe0a3c31746b78ebe0c6418b82e700ba10a41ff85188d5f1d7c0068c8888931d7c14e85cd1ac21722217c43d08ee147453e851506a704b46bb430f83fa278c39e89fa83fb1cdc39d8992827f02240704125874e11241ea4025854e06a436e85db0af606142ce87ef0fee299451387950f3e16ec2de8287051600940e5826b04de10bc09f81fd06a6049402f830e8a7f134432842cf8a66146a028c75f161a366c6d5864d0c8e1c0c1478655025a04dc29f8da104ae366454d82f902760a0415186230c4208a40fb81790332014c16282cf03a6076c02886af0e8627fc37b89d48d5f275c37b8a0280a30ca409d86470c9a18dc1a380510d5e172450446af8d6e2aec357859b13da1d1c4c740518ebe002400680508d5f293c40f87ef144e1aec35789b90dc625a44e48a07122d36866d08b0d1b5625e46cd86471b3a36be3a4896e9b5b18cc316822b03f136ae3af8da10e0e0c545868d9b1806260c18d89791452104c4b781391b4e1d246ce4da98ebe002c004800d101936863af8b0d1b360b6c60286fb1b420c6c51481390e06262c2098da9139d36963168da50c61369e3af8da69b531d7c3a489d51b4f19d442986310e3636962ca8da3845207e26d0c6fb161a366c16d87070c8e36746cfc9cf0e92262a6cec97f0df627526cdc75f0a7214ec51488ba961b1d7c58687049b331d7c18a88bb0e1204dc13e4b03960628025cec75f0cae2e744454c838ebe0e4464185ad0b622dec210821100b910e60d485e70b790d9e21c8367080d365e30185c894e318145384d9581ba0a826c9c18b17e536461328263102d363e00880e29b1b)) (q (ReplayFast.packedGroup 6 0x66c51c8383092e0fa41f38a97178d2b0e6b2800915852f1e29a8471178e329c30c871904620d346be86eb028e053407f82d70a3a2f6c31288af00cd329e29a830e993b0c1c180893c97cf025c0334bc786960d2438c868b164b38ec6b24a3986462944008847d03f920661a583491aca0024471873916f1066e20e839d195a0e5c23885370a3a00440cd4737846237aa392c50f0de3279439a89968a1f1ca4393898c8587097c130806a83fb1474096819b829a0472081c10303360b0c2d18d890a1e07f41c58471193a1cdc3928e5300d62be430385f70d261bc4317473788e21c9438b8a390c5d1c962388b2505de2b72287c709062e0c641728db700b907f616181fd0a1e183457c450f8a1e066c16185a31b1207f47288be70886206457c450f83fa0b0c2d185ab0336333439b83ff1ca23294304872a83fb0b0c2d1819b03fa1c5c5f3862f0a1e1bc61768adc83fb066c1a382c30b4636242d58103199a0ac439b806b10be0ffc7288ca50c1207f45bc432186220a02161c19b19c611c4161870d062e0c641738ca700b90b0e5e38ce3193a066c19087251ca6040c2e982c3070620bc42f8d4515f10b0e64e8e530a9611c41948cad17ce146c33384431bca0bc40068d650de218cc4148af90af216346ac86d50e2a20c41618adf1c9234b25e3cce3193a0c8439287170ac621e4509870511c61d7e3a08d648e4b0c846718c9d08e2066c081807104620d1419f8bc717ce32b41f383db0ebe126c09f84e90add0c866718c9d08e2066c0818ccd05622c9428a806900d60b9c656870d1aca34844178725002a184c1904d218206066c1588ccd00d201ac64e8b2505ce1c346b2811303de11c428a8d210c4a1c62690c62f0cea38ea671c19b02060c8c71188f30e6e2f1c5f38717088600346718e1f0c660b943864ce3873201ac57c86130c021a4a5f3c62d0c621b14178851a978f08c450980688e6f145428c86c51b15066e382819b0e6e0e2c0818c9d0b4636245e38bed0012217c5f38af90c0e338a5f3c737193a066c2d18d8902060e2c5e38bed00121c5c3178e3711c607e410086a91a3d2f1e2388d89164a14545e3811d0806015c0958da30e1a18bc42f8be7105e1c8c41988198c0e20625f3cbc70a2a100c33a8ac3802a1cf447147378336168c6c48103158605545f6800d001229ec3068609002a1cdc3828d648e6f0554004873716f12b0e0cd85a31b12040c6668a7b0c1a18245618bc70e0a22fa5e3c47f178e0022561c14d00ce11fc28b48bf917e217a53dce511cae090245fc8bf1065066e382819a86431c8c5bc419b8336040c53d8c9d08e2396c690801100122b0c221812906422f9a690c19b020629ec64e8d2108e239641f383831c86215a72cccad0a36047402c80570faa36b2690c19b020629ec64e8471144235940818a7b193a066c2388a21001a002472d871711c62f9c72c8d2110653966006873911c52f9e5f38e59072d396e23885150a2e32b4094832187ce126a0cdc10314f611c41188e5514262f9c1ff806907ce0f9424d80b3044608a411887050d520c840cd8619061d29ee1918e231caa29ec717851517da110c47b8e5980b6369253dc32314f6003428d839b0d8a395e02d8dac9cab08c40f48da49ca7002421d88f388fe23ca727c4c5097a13c42164ded9c9e26f2395cded140a280439589fc9ca310441b08240864302cc0588321042a0172727c9ab09962732726c0af012d0b8612482ff05c1392e038834c9c9313ac4274e4784aa09fa6c0cd81127539161d487b29c8715740068009109d39061ed8e3f86be0f0271ece370d5138ee7078e3993261d044f04e3787ca105c22b433b8c060cea71ac009002938ce26d89c09c63158c28a8e2f88fa11fc0354a7b801a002453d839a9c570ea465b4ded9bda38ac5014129811604a2716c9fd132e1d244f241f199c607c2715c72513f5389602c805b064938161ed835f073107c650289fd0e66265a0bbce2512da1b744fc4103820605dc64e81f1001537b63918dec993b05540a68b2483e316546c441778206004c64e8e050b1616ac7138177001604640aa851907fe07dc120862f0bf21824349417784c608b40f881769c4f0d141a3800a9c0b381464e4e1f8d8a1c34173851a993b004c0078e1f0d8a168c1cd832300b2327428a4e1f8206387c713860d0c1238a6382830e9c4f040c1918e23001608c43164e258daa1b644b24e1f80260e64120858b0b5601642088e1f1c4705540a685189c3f003c00587b1023a08a428d86c902ed384e1a583490015040e08184710b2a100c3168c790a2904a6094811c908f10ec4234b978ba205cc365410388062e5a05fc101020604bc05f49c98d9a384c4e44e1d936e117c4e34917922e24b2708c47709792e5e5cb85ab0b1638440378013001e38746528059023a211c28c4e1d9c222e5c2c58e1d108e387a710c97508be25ca70fc06f001e146408e812b0e1a0c3a70ec06f1c222e5c2c58013001e1824120805900b6047428c844310a5384e36686db13e92e5e708806f0646003c009839b00b2047402d851908863692581ce13172e273257ccaf91605386e4f788b911ea27dc49a896b12a2009612380249c3327fc4e3855113c1385e2c886ca9c2b27cc1d489a6972f1b545cb4ce39c2a1c946714e1593fe1ca44c94e138db6) (ReplayFast.packedGroup 6 0x204400a885f106e21fc2bd863909922da45a74be18206343c07f854511e62f5c2e5c5cb10652a6e5eb883310be1c8c41748ab8206214c3038d0f0501111655b82c918da1112429c1031a1e0b6233bc67510a517e63168d530d2507e62d58257071e0c440fc454584ae104419183110b5607e61798a9b064207bc2a2410383e6360c081419b911a23244bd892112fa00944aa4103833617e423881f3020622ac30983e9195a016402d841d1c3e13ac28a851b19262f842b7800f00e219dc0fc86309c3f11c4094849a95e701a4035806715e5386e6c5840c8bf307cc081819b0732184c0f841f38bf237f40f948ab820607c20f9c19b0c1a17dc30385a302062c540f941038206066c56787050e0e10745288429041e168c6524103833603fc45585f9020538464bc874112dd36be4f489311322227c4a54103850211c430983e90e3a32b402c82cf0e3615942b186830205308612a82c91c8e1b2c0b788a69443264419589649157066c45583991393184c14048ab833603fc2d1860d0e3a15942b18dae8bf3066c15cc607050338ec716427b9842267471989ac817b0a0413d82d30179066e4558a2105b214d458a86091a8a22ac51082d90a6a2c5430486110bf2147c2e9819b13920ae2701ca8316a52c460d48b10975318745d4844107852ed664e8bb5127528863828a20853f219c6b8829e9bef10fc1e14091812200d2635cc6b130531b60a9814b0a3129ee63689bc9443288457c486b880621aa0f9ce51048229ec31686331aa6016400781f300de1a4a510c705144106ee36482a110ce06ec01b47f98ff216fa510ca210aca03fc38e4bb5861a25ba510c30f176a11c45108e371156168c33a8df59bf618ba6f5c3a9087137964ac865112c92ed645580ff108a2ed20ddc6c903760a826dbc9b5135a26c429f899a976b2ed41874daf9ca229ec6a9800a976b168c3048675176a29ea6d1c9930656259a455cd831155362e04480349b07073c38241f3823a07cc22185189aa718b41158632915722ac1874af3801235940058af31bc5332631c8cc89a9301b43494117822e019a64fc2611bed22ae45581cf15c12f9e4b7833512a92ee633a8af8915722ac57c4bb58b2a07cc31741ed8b2a07b43194a4189821b2c06e8595006904a628a81290a3522ae33a80ff0e3520664e589f70ca226a239dcb831b05111614d8299006a06ec6b843e5866e256a094c14f02510f6e1d584a4878b04144558d53020108566568397083a14520e7c53514a1040e004811c81ff03fc1e281cf01fe040c20e83e907ca168c2d585f70c1e32942388533042a0f6a1f2c103083a073c1f480ff197e0e6c1cb85350a660f940f88345068e11145e28617801214de47184599a1621e210ac34504290fa63038613072d073e07f81cf078b0d941b0847d0c66362450982f10a3a055440c42c383de18ca0e7c103058614d40e78af884871b1c2ca8be6839f040c1618533092203fc20e8345068e073c1c883e90bf6182c22c8537078a2f1422282428a6f157c30e83950e310fa616181cf0b56168c07f8345020614cc238821502060b0c07f81cf0b461cec29942d98d6e27945008747132d09d64e5895112d62ccc48c41cf82060b0c07f8537068e01ec1a185330a6a125c248841d06e232fc1cb83e90c3a29041078203061e185c13a825704fa0be416c8e03039d29061a1832104ea0c3a222c5630d16111213ac2db0bfe185c35b8e1a8487002443c827511c5085612182150d951cee0f786750c5d1ade35b89950e82278a35bc7390e76263230ec55f1c210c8612b83208587040c5288b150c120b0c6a243db9b1207bc317863308061a4a171c1511ae10b0e0818a51162a182430885ab0b4603fc1a282430d0e0c3c21486b71771085617682e30429066e2af83da81ff040c20e819b0b4616ac6c480ff0c3a0b0c3038ca50a6a07c238bc97912aa24844c1893b12e225f44ba8903035215442688bb48c3b004c0fe8bed02aa0032248c49114810b0e07f819b02060b0c29a8af883bb00cc0ee42c3962a18246a240ff8336168c6c485ab0206107434381fd0c3a181c307860d194a011c2388497092214d436582c30e2e0d346be814701fe3522592c9791b5e25fa38bcda306990b0e1a582c316491a1e28487170c59187608181fd1b16066c2d18d891b6e11c41c885350a66327c343861d0c160c3a30ec19b0b46187433a862d0c5e100c1008e3c8d0f168c34385fb0e961a147208d1d0ba1327e6c4834b0d960b0c1308c9f1bea2de20fec47d03f936de6c5819b0206174c58a85f90c22182428f89c905720c3a6d1c6cb17b6096c0334d8b8336168c6c4810308ee1b2c0fe83db092214cc25f815101262f1401a41fd802210140fe43db962a29041ed8e109a8b329c69089e10e662632690c73119c71cd44c94ca793ce27fc3a48998978f04dc09c8280958708c438c42b993720dc40018a39057228564f189fb0e92265215cca1505720e0a51cc9b7103726c43a489868707206c5a9419b8206066c0aa85091caa0e0c5098819888600321c1c1030336142472a8155070614cc5e28535083a0e5c40c81f10a6a05542b18ac29033184c57c81550ac620641a64383883a294447b801317da00320cdc103033628e429a8383178e07c25e2c1ed001616545e24bc78a6a184c57c43838206))) (q (q (ReplayFast.packedGroup 6 0x742cc470f8d821fca357c11b00d514c637c8c088a1b101403442119b362c32089c893022500562388211016e143400a8532826301243f28530825f04bc098827c89eb1aa450b8630842313d461540158422005233cc26305f119de11482f48cdb1eac146465b8a6a2b82314c00d11c507a63f6867903d10b0e18b81ef05861b1c17c41b192f209244a3407784be06c203ac07700ea23641d483d48bf30df44c345cb8b2a098c32d42b184ca0ac2089c533022516ae00486ae843f087c31845a9806200bc2de4203840634422a4c0dd076200e2286c4f50a19144e12a85b304fe16242c58e1a8a1b11c450543df898a0f7c25f432f88e202e4197450b860e092416f45078b52005227dc2bb01d9135e123893f1bd62472248c5630e1511f64d483a913950e76340871e87370c5c214438386820cfc005432f8a66127a158c11b0562339417a851d0a6604e42098548864700245bc42e9801600340048d2d09ae20a20f9ccab098906660068d711891047611b8c468207016c6bc40ff88fa003408c851c802b040c07f871d05d20cbc0818383002a10740cc839b08fa0e74191851d0a76004447b81f302390cbe08180ff0e3a11120f9c38303320c8c00a841d05d207cc21442e9802a10741c18199073611f40818d6883e723dc1614199820603fc38e8015083a040c1c1819903e611f41b082e9073a00442d1851d025a0472174c01505d206640f98429145e0814383430f865e31aa174c30f033207cc1748af88333040c07f871d0b56168c1c18103002a10740cc860d194a394423e851d025a1242167ca7b059d066627d85a30706005407f850b08520664283450b89f61caa0ccc3850331141e72882c289f70e0c00a841d0c123944081824108fa147409685a309230b0c02e442d924e06a44ad4383820603fc38e8382823b047403785f887d315ec56f42e98cea284a0ccc2c303de1434201819919ca0ba417b4103802a10741f480ff085a158c2b2871b020612441cd4103885a158c2b280ff002a040c38d841d07d2168c2d58ca509231a34006442d802a107408183e91a8a0e76303861307390fa600a85350206107407f83830502144c1f44383802a14d428842ab92e224944d2895916222612113c22b044e17420f5c7431325040e0818365002a14244238d53001a1594222419984c607ac17d4103802a03fc081849103321424283851f06e2174c21684fb0d8e099412e8d91171a18cc419884f12d20aac0f7887f0a6621ec4dc838289f7142c28382fb09f607bc2998a508a8b277439e89ea8a3726dc4e3896716622452289c5630aca1c6c341800c8a231c9450289e70e8226620f8c4cb099e241a00ac01506ca0d840f84445888a280c4ca873513c511166e6872f0e5a26321f3c941030a249a190c45f0ca10ae621a84430d5107c623e8c9310d6354c006401581fe005419087050572145438e841107d207c215cc70501fe040c21683e705721c6c41b885f0cea347a1f3c0ff020610b4190851307ce111428845138c0e184c65688f310be20bc393883687cf03fc081842d07ce14464798af287cf144407f8103085a0c8400a843b07ce32b430082e90d95144607f8103085a0c8400a85a30bee21ac1748adc888b144417a826515e50c8671480ff0206005422283210a26146c17586310e0a2ee2289c323147a0b62190c70506422be2222c3990e1e1114158883310be1c8c465882e888b0e6422288f30b95111628882f70c521c6c57c442d97ae144402643e78d8e14445b0439984c62eb2174c26505d201a46774321802a168c43586751c6e37d2026c26300990ae62b2826502363554729421782320bea0fcc43f0886174200ac10305b6066407f83710d8a1b24238847f03f20ae419083990646184c30c8bd71aa6205c01b8035102200a43f1806b00ce371c00a880f0542231c10b8024871b23e445e89f1126e254c012896c864311c40fc82b908fe11dc36486c5020603fc1b885d30c0e183c3068e5117ae18b443d8037105200d46e3887f002a203c33384cb05420ea436d883716de11340d487f8859f27e449b89ab139a25b44cc835512350ae62fb8601073107e6382847103f20c8c23f8103061e2a6c238839b00b60164362867683f31c1423f85cb08e2040c0fc8e08842b37944ae41f982060e3c6d9860908fe22fc08180ff17ae1b24289804c8333040c07f825703f2066420e84970a660c443368320833307e4238810304ae03fc1b885d31a1e214c2a282b907ce125427586e5195a0e5c10a827f0d9623cc649805b02de066441480691022217c035887f10ae180c30a8d590db61c6c00a83a90cce18e43d942b9820607e423882570e9607e4238849b016630ac08188530a8a095c07f838d195a0e5c10a82cf0ede10b415c8856885b15741e18445085a13023b7c54b08e2324c24d80b31856343c12b85d31752158c36584450af2382c5eb88291022217c41b8813102a21fc43a84e507522fe43eb87db0fe205846648439002a1854686438d8172095c1c6454584ae13ee2d186ca8573040c0fc847101fe126c05c8e0704ae0ae21c6c38d05730c443b7805c83f3040c07f82b914a207e458a42b98206095c2a283e70732168c5d38d0f057213ea2a2c10301fe15144798d0f06e2174c45583991c0a2f84309860117ae2bcc30e887b1026) (ReplayFast.packedGroup 6 0x261a42bc24f055e215a522c9c503e227144a589311226269422f885b8576216a449c2a50552241240ec17914c11ff61278cf1162107ce23b84ef033205340a881f30a391fe6107805c8e8b01cc31943df8af60df45d643d792e626cc4d6857b1125077627e86e6839f179c49740238e8a28245678a09004631740118a0910de141c40e40fd93821d244c4402395f228243a280230e321c7411883290cce1bf42e984ff039e186430a87f904f6077439d834d1afa051c0a685190a3e14ec45d82fd07be1ff44f989b513d225944ef89c5134a264407582a518d20df4226891301322d6416a80fd0f9e00ec3df83d68ffb382c13d87fd147221ae4358a33931e1d244ee486b824e1d241a9c98506a626223fec9e1138e269c4db89eb06fa0fa43fe8b5887bf09ec4a5894d128225244a1893f128e0d4e22f83a9089a2db20eeca090e3221ac3a282cb14121c741a586150e3210a429d82310d1607f414788bb178a219c004817d041e07720e7caf914121d1401187190e3a08c41a9861b07be2e5439d8e0b069a053443f85190a3e14ec45d82fd039e292c27c83c7179a1d2451c861f93821f4448743c7931e26244ab898712462634482818508be0a9c54541cf94121d140118353172a1c7438c8231069a053428c81fd039e186c1ef8875078e14e411f8af91c1621fc39d86670ba61bac1518a39148e2dbc1f6803b14661d244ee8979125a27044b0857b148a227c22f8ab48a331c64382861f0a31299e53388e6822f045c36286329467263c4ab89230af606a40c281cd14661e9243fc93312fe27cc4f5894d13262cdc43f4b9580461c641a9860496df277c438c7491321185e499897f129a264c0f682b504921692302c71d069608c434586051c26185a1a9ca97004503f637580fd09f9008e3a2835300452076214820f189d145606e840c86a7181c6a240238e8a2f843a288710e8a2dbc40e8af90e76282430d851506a614ec2788b69091a1c1c17e8023136a27e45fc89de80472da439d857b16c22e545fc8953135624dc011891a972b24b44d08947131a2e540694bf98e6a2614491893d004624125b7c74516de2f8630a8d4496df1d144388b6f17512f6639a8990824f218447089a1024e270240ec81d0d2a35125dcc4f9182120763a2881d0c2a27fc67189e0903b20745d4c9f9174f264447bc73513bd20763a28ba7103a21c63098d44903b1d1463f847715f2282430d835310e214ec246870705fa2da42bd8b61171a20744a989ab126e246c12488f6903b12845d48bb9103a2c5a5dccbb9125a251c4c6890f057e034a5dcc735124624f40118c5e975b33042434ba98362092439a893c974f2be43a28b0316de184c4bf89ff13d625344998e1d0df215ec124876d0f2e227c4c94b6f9412186c5818af90ba62dba5c6c98312f21cd44b74b79924a24fc590898496df2da43238ae10e0e147c17e859e96d327c4389c98f0e6a27722cfc27b0af62d842cf87131c4225c46c08b688b3f254c4d5893714f6167a5b4c37d15191c4e38989a1103b1cd44c247138af60df447c8b5311060ea43e4871310392d864de8b4f93621cd44c34af984222822579c65f085236d256fcc7d15bd26e64dc8e3a8ff311dc3fc45178e82277228ac4770a2e14546558e4e953701bc6a44a3d8fca2462517c4210cc9285e4de89cd0fa2246a2d2c9c7136e1f4448a45a18b162f62289c5a50b42144a509c00b1c691fe638e87190ff22aec11881988c7b362c453463b86fa26aa093c45f0db60df426583e91c8a1fec31e863b024d282e1a58d131ae229ba409c009102528264dc8280940f05e404c8e4693732a5c28843c5816e0b4c27b83c492d331043fd466d96320334159866d0fbd23e6494898912860ad412480d291ef0aec06948f386fa0cda474c169006d0d4e23b8353097d238e1648bdb04aa3084365840d0b26362a19bc03d066e0acc03248cb85fe034a093ca83024e2d4a45fc01101c10f961f28972824f049c2454353897a32ac1a9447f930226a449a899708fe25aa455c7411309224e4c3899b12b611fc4934745888a198654b8a15152e07ae0f587450e8e27820f5c1eb131904c633085390e09049e093813086a714541a9851c8e5b029c396487f9326259c588893290eb01bc725486b8e0a0a3c30f8de90a31215e1958a0690a725242bd894a83db264c17f894c822f14740f68116885f15ec3b643df8e3a08c423b87f907be0e542178d70908f0cf410283248fcb26ec4e58ce712a11ece214853904161eca23fc3a907f72c441fd843885630d1c033847f05610ffe2c386750c8a0ffc3f28df48a171bd428548378b0e362431780730b65044e2018112906708a46b0850915c120be12e882e80eb23a403a88d0905f0d0c6e58a089027002c006881085c7157c1718812902f205c4d1480f932e27944b589cb101e2462171c4770ede0f7c248871d0d060b8a40bc9e913660c844e148158cce1a0c6ac800b00120034696882907d22042409c4770abe1dbc248871d0d0606643fcc55f02a205343fc851c901f057400247f987be07ca2e5c3450b9601a23f2ca970ac6115a1ffc05900b60ffa3d9c4570d510cbe02b832e8edf157c38c43ff87fe01723a1c3471c4e0034004887a87ff0ffc6d3472d813e007238fc57b0e3d1cae147853b0e4b09c4384471f94be)) (q (ReplayFast.packedGroup 6 0x1bba34cc98f194617544c284f917721dd4375895712460a8c0c281a90d1a1c6c1948bff0f461e9c3f8879102c2234c0e586990b7520de70a8b450cce1c6c32688369053259c49989a71c2a0fea403c009001a002c41441a793d6269c1be83211106069c3eb43c784d20f1c30b47ff931a241443c87b31a2a255a3d9cb3118ee346a377c26913d624cc30b87c51641167e17f8b310b331d244b044a985aa2e921ebc00b10f50f1e28f8c5c83370b2c03084fd0dd5018630c8a98803b21ac38f801d12ea26044b9897912de187c030819a834f1fc43e2859883371bbc4bc406192f6158c2b28da9143e0ca41a4895501d6240c1f58adf12e20df40cd401d90d6152c1248061034e144430f824b003a0f1c13d83d7130a26641d486f9196d0f5e30f8af905fe09a45b48ae1160a147c2cf43c78c3e184c5dc83c6803b092c706801c84970f5c4e6401d8a22092422f87b31332263444888cd120a263c37c8531014a1b0c3b687d70f3e1f24254852f19d6339c063851f003a092c38447b384920bfc11982b70ce31d8c3e84233921e072639a891a834f21ac030871f0a9609a42b185650ffe187c11983eb15be30ac2b285630a96215422f827b0c3e1c44124869505fe30844ee886511ca205c4d1892f0fae1f6c1d485e7056a2a0c56287bf02c22d1420585bd14122f3c1358767034e072440383a50ce108ce435854b0e3e01842b185650ffe08cc4198d2c846715942b1854b10aa383430f824905fe08cc30a861318421eca119c2ff049209a437482a304660b5c5708d150a3e1f4446047ff93ca265c4e58d650d061c6c194834912d603ac48c83eb0ffe30e62c38c378c8a3622615c989138623e64ce82ff11f130865828ae10a3e14e429d84291106115c24689250e0e227c105879b0d52058440a47ff939635944f789a90d060df42ec83210e361f5c11182290fe21ffc27a485590f220ce3418833143d1ece40b89110fae2b1459747638a3e2b82302c2ff04922cbc44f88fc84672b843238675085208f435240618e3e152c4c389bb0c3e26cc5b085630aca01841f58adf1336249c582889f16521e6c31b81610e0a1c1c40a87b280c3187c4d989b1135a261c1348e0d1212018427e899b0dce0ea42ec8615124e0f9c44f8b29007a1e6c31b87910f7e05840e883d5102a05fe1198c3680c3261c484815d056e187c4d982ff113221544d682490792184c030892717de256c3028baf0f461ea456287810f12333c13580ef16be05fc02084670ec5018644f8b210f3a18dc03087050e0e147c2148577041630e230fc6070c3e1b9a57cc61517de0f1a56fc61515f11c7e56f8e3a88c7118c38f441b883608fa56fce110dea09242a58ab51432117c3b687e10f921e5c3eb832118422b7c61383eb8c260faa613c8ab134130861348c9d04922cbc66a8ce6973b31841ff4adf921e1d0448243ab88ce0eac07b4a199382218e3a089888a5f029c29784888dff160c56f44d78dbe135a2d1c5d90dfd145600785148a27168c28946098c122e72161c65505850fa62ec83e88487164c121476f84c23652144cdfd10c50346342876f0b1a17cc56687190ad21ec42e88d57045218d46c4841506cd033e36d828901a2033c50c40218bb6008219cc6dd067117a636f85e880cb1764032466f8db619ba56fc6df19f51afe36d8ade88ff1b6c23f466d8dbe19b226bc6bf09ad102e265840a94131324504451584c214521fdc6dd07f5144e2c28512972f16445cb4a0b8462282a1f4c6db07d11e9636e87a484871b14121485b89c6216a5e1c013178510e636e843897bb137c5ee4bb790c6309a0f4c05703d10c8626583208b971a342e541fd83fa3332588c6dd16212d262c88b489763162c6c94b8d89a2322259bc6d9176d1b8e36686e2861f0b6c1874ab984b2374225cc4b91571060e1b0818288db084c2364ac78c9a2ec2435c86b0046285250bc74913f52826053852f18d121ae0118a970889045e194871c8047045c0118d448c4b161c32685ad166e16ba302c9ad130e242442b895a8a9313bc25f85490979169627886ec8047045c504802315e6191c57087070a3e169417e8b850c4a0f1c60386e9054618145c6477192de1bbe39a89828c0b07cc12486048c4b161c61043c795c216941e383eb89f21b9a1e3cae10c8e1c1c2148af30e7616945c2820b041e0bf428f83eb03e618146bf83c687d71ab41f582a30c090fae37783eb03c9187e437865718421c142c48429041e082c5638c4b0d5918165b081f3142e187c39a89890fa224122d2c5390a7610a4246870704161466356843708ad0f5e4c48735138107ce4a3893d0e6a254a08bca0904222a5c3028a0900461b9c54b81f3098e1ba415187190e3a08c419486670dfa13fc705834d029a146428f85390a7610a40fe88bb051e0bf410281170c4a222c2d282d509f221fc1eb8b0710d62dba1a9c98f06a626322d2c73b1472292c2d280fd0ee21f44480477194721dc448285a50ee21d244874c218262195c44543d79c160f5c4da4baf975e26b20f9c7190e3a2aec34681f298131c6438e84910d0607ca5fccbf90bce177c4994bf9934e17844924bbb831e2eea3b8c0a505521dc25f0c2d50ddd2f1644982af11fd2e5669d86e6966f39443a2cd530e892be616a86e88c0b181438c472190ea1c8255ac9b10e82) (ReplayFast.packedGroup 6 0x186c3734377983e0ac652289e884db1e5c47341e980b610541bb4199848e09b2098c3a9035219b208cc9cb13ee26a448c893506aa25aa011c2d51795007600e847703d2157c01184ef1af61872081c619082d008e00e81e90abe008c1718c090dcd008e00e81e90abe008c098839b020600740f4855f00460e6c08c84770b96066208cc06f023104c600e81e90abe008c23b81311892172c42282b10331211623b8add108a0bbc559466580b2015c3324a3590ca22a44728a34898b00e401a84c48ac30aa43f9455d81b20b345928c2e853f0d3c14f450992f226344b08b11125910a64c08997126a2c444b541e98a22007461b80230ac215746a28ae1085214240f48c4b90f218a439a8de29893162c69f46778cee0be2623c6ad0d46089403e4c378736144206fc0df1ae12eae42780e1175530ae1318c8e8b4b16944cd84df120d169626d84e51211105e16a85a487e70fcc1f88417047d30864c78963162224ba5efc2d30b492eee4bc89b1131a243c4a382ff165d084630782d104212e861658ba0976704dc0604b9d85962e925cac2cb17450d961f883651ac506d612e833f03692cfe15282ad12392cf61528b3c966702946a14327841e057a109c213064d202e06c880a964b1ec414e4af9806a00dc14e4a9f9982233a54cc7410c511f2e22f87ca879f015c0ca83ce94fb0ea421c4a1f8c1e0b444f6461f9716124430f8d3110f1286612e829894030ea45ef49e38dfa1442093c607024d21be1a3871c8e57249c15a895b085a091c596413190de04c46d84539956a26ea00ec5390dc200741cdc72b07351d0e018802d005e33e21cdc70507361c1a29cc539050104661a381188b97172c132811b1aa9046608c804d056301b42b280ff0561187e1a2834710f103fe20280fe8b971a340fa85cb0b26101431a41038ac62114201868b14ae38bc718851d020628bc17886308a770d143a145398dc2007430f8b230a7214ec6d8848d0e0d187e30f851090ab097414d8d6705411cb6396826a90a71cd4314461f8dc200745c58491152e15943af45e98c1e33822d1c6f50df22812223c4470aed08460c98bbb038b07940f08221038903ae0ae82af10ae2cfc002401d81d600744a785a3042228022d1c0eb0d6d049e2c38c9a81d700742f4801d024e168c00e80eb1496084414040eb81d6187c343caf30a21187e288861f10a503ae011854b0ac61594343885513c615e428b8a1901d634b228bc57b0a2e27ba50cc5790c0e1b9c57b84c7143203ac43c4a198d7a15e407588c710d6230242ac57910a603ac46245a3803a168c2f4c699129626444ef8af30e8227da2d1c01d0b46049e49d897912de049c4bc896f15e61d044c045a3803a21542d185e90422292a50bc2d117652826488896310d72d7c3ab88568bd30a042d1c5a30a222bcc0f945a38046158c2b285a315e620cc46245a3804615942b1854b10d62a4c4f18e0b0b4617a45498b950c0e263c4e1892f12c6268c1d483fa93c726546b8886714dd26561a48a1e8b47382c2f4847f1432168c61345e987d6184c70686e9054617a44e589e510e623d445c8997126a25ac48c824f065626522f4c6f51432117c33a871b065217a44c6892d0ffa25822f4c6f50e82213444888cd12ae093c2f4447f88fe272a4cac1a9019a1ae42f4486b928e24f43a0895090ab00744a08ab5042226ea00ec01d13c6265443584450e82280450b883314f920a630a8be08ddf186437343d7931e2cbc488401d90d600741eb89df1052264437786870d3120a61eb87ff9ada27da355c75716650f5e1eb8d4507ae15ec288861f16d10f5e2b2856307ae1aac2bc857b0ffe215431447ff8af615e450488290ffe15ec512c74913d5282643c8009001a002c68548558ffe2772414c98f0fff19343468d890e351aae14083d787ae15942b1854b0d0e1aac70889808d5715ec2bc87ff10521a0c50f82230d5627bc41b89dc8d57181c630807f8d5601fc35248378af61d044c74829801200340058b9d10211a1e2bc867515c2191c343871a8fff1d7c50f834910521ffc4e5482981d6145e28b898e8fff265c48c896b05fe2cc23afc8790e3f1d7c31443d78aca158c2bd857913660f5c51c80eb986e287a00ec86b003a277c4c880eb0ddf1cd44fc40eb938a15942b18d5912fa264417f824913be1d04075869996de27ca075c9f7136a287c194834912ca03ac15289130c3e2b7c1f589e91262034c4d2469789f235022cfcce71235141e48d8b5f12d90f5e004800d07ad0076435801d1606382c36d85630aca34b41a48a1f034f27040cdc98901fb1d244e3401d803a03f459241278e9225fa07ec01d10d61c7c2a5826909fe28e41408d450ac615940cd81a701fa3514124845f024e3184254827b17f2141c43c898512460ea41908b4501ee1f6c33381610e362d0c1a489568a0f1d2431489a1125a0ea41fd8d1512c1049e2cf87490a0e27745dc81268b3f263434c88788a0f1d244ee8961024e1dd449683c7913e2a7c58841278baa2684093832106fa1a5c3eb87f11449069e4e3899313c2387426481a718c212a45fc8829106e141c60341a7834e1dd45dc887e834f27ac6b981a683370074140886b0a96066c07e886b0a96007451c82811a8a066c2b285630ffe1d2448786291a2a167a0cdc269132607b428d819b078e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x307c58943cf8b0a3464299410f8a6619f420240db8bfa161401b8aff0cb2036c0048d13183e2efa06dc47b0bfa161457f825b143e0f3c03680db00fa17140878c1d18621a9a32cc5fd0b0a00dc23d85c90b9a19fc6e480db021e19643e8410f84b6043c72647d18b0a17f41dc8aff04b6287c1e78c31188d171606d85c50382356c0aa8ab68ebf25842a7895e8e5b062c56347218d1e04fa38fc9610e6a255a335c4eb017619ac34846cf928e26344b0833516791a46275846f0d211abe275846f0dde2a9c3758c7f0c1e180c16882cb017619ac348cccb14b919ae275846f0cd61a3e037815315ae3702335c13f01c2126c008853d072d02ee237849d017602240088a5d1bee1302330c0cd0dbe13545ba42e389ee11d4171464f8e0e1c2432a883c8c7713dc375461f81b202fa27fc9b313a214844ee4481885627644f2852113750db62d289a109c6243a05ac6030dd102ae23f8ae90c3e0954166854d094213fc2cb84f909ee269c4db8521110627cc2c686cb145a229c05580b509020a3c1b6862d0d0a351230fc2550a9a1dd44d38ae909ee26dc290888313e616342b7c60308910f8e27f84c709f213dc4d389b706fa14846fc43af940e122a1c0c381001a0ebc1f1456b8ad6009c2b7448f8e0e10842a14451804e1112099c3ef026612221f7c46108be26fa1f1c45107dd04ce215852113b10416013848e817302e416984f702660412112c4370b5a01c411283e30d4510de2d684370d5a0f8e1f18c308beb0ab40d48a3b0f49172e23089da861306145468309013e029c69145658c061b9a0bac6c91901024e15b830d0a4e1f4201ac4bd0982159c2b48093006a35c434681748ac7161c32785b3032a063c6d6841300b9157e4de863b13e1154e0068a12813317ec670404b86861c72013c04b0aa600742f986850b1a1c6401380988aa7154c33085630aca14d22a9c2d90cc220cc07f43ab8756271a29ac3231b9e18a205ecbc7017912ae3c484aa85c31ebc17045338b0a17d42e345098a12277a292ca83158a1cb424340d584aa0352089c1b90d9d035606a81128a3b00c40168ae31139145e4d88a1b13b914360b08ad0893325e44b0832b131912462a98d36880b17dc2c28a7c836f163430181b6804f012c00e858d0d1a15942b1855f045a08a455980270c6a18046c343b791f2250a1d5c6df12cd0d364ef89b113420c844e0433b93622d2c4e042c783720eda113c67b0bfe0502002c15d055e00120fec57b0f4907ae4e083e913b904a62c083aa8097012c16c853515c203fa089c2c7053503fe0f58a148133158c2b28d568097012c2798c0d0131012e025855f14ba35d46e0404b813211c4202858d0d0a03fc08985630aca012c6ab8e3f044e30642d3862e82271a142c6866b092207f41e080270b8e2e5c116833a809703fc04c84710e961a142c685630aca012c3488d57093e04a4046850c81ff0264238874b0d0a163461585cb04ca044c425834d01fd1246347872088ff38e44fe4405813211c4201858d0d0a1d2c2928b631096101468a8bea8807097c70b43ff8372067a1cdc2b511f90d362b185650019008e27b8022822711c42b1868b0806044c28e85930d5d0cbe2bd8247087206144b442678022004c1338bd285c702b424e423b89e62af204cc23b0736026211dcacf0133026414040eb995a169c31840998cb612446df8675152e159404c861500fe08ec3af4099952e1594248865b01322e2c38f861e813319d438d8a970aca124432d809906921d7a04ccdbf07fe19d438d82e30922196c238834d0452088c27a86370c961fb429985a7065e126424f84c7013213dc39d851718ee03ac594857b08fd145e4c8851718d92ca663b80eb0af632245948b78991325d44aa892112e231f448145a7995a169c31a4c7f89ee19ca171c2e3154d31f656586c106a90d3638c871b0aca0d32594c74113ba24b44bc8b29128d03ae4ee891112c625ec07589c298ef244c4ef89c512fa03ac4b24c6d932224144c4898512462b2c4ab447f88fe27da62fcdaf12f91bbe27986ee94eb183453a4bf195960ea435e8b18940313542f08a0095970ea436d81a90566033468b84388d1317f456541b78d1206da120ca59186a065c02d8240889306e4165844917351da63b488a682e3007461b81710aca0d1c3354acb8cf635da0b8cc37003a2b2c2af856302e218043488c6d18bd1a46009800b07821a445f84c5f986e2b2c00e85630b9600344338039004d05c661b8acb0ac600740b88c5f18db172c0044c6985a6228a0b8c59104c6002c713869102e1317e61b8acb0ac600742e5800d025f163401b407b825e01ea565c01d0b1a007461b8c5f15961a146ab4acb986e2b2c00e4c5f868a36321b2c419047d03d62c286c5077213bc1b284c10dda03d40214c5d84060be2627c7d70949307e11282210b9130260f88b528b3f26f42cf89cc964b2c944dd4bc980b22f22592c9e50992272a582c98d12c2298c4a34ab394fa1ec41ca85c8806f00dc01c85cc898b163c2c884c4842f25241238962837b26f44d58953126e246c42d89f082e317240de8171042e35da1f0c6ed07c2078a53ec5cd1a26171a220c5c908821732522c3a9156106d616581b491cf117c0d241cf960a073c4d148459386268c4f4896314fa24ba0e7c1cf13d119b60098c348c3b) (ReplayFast.packedGroup 6 0x1cd46f180270d12237c6ac866103521f7c3d581170519051e0148abf100d00e60148807025e34b401c8775118104be01483228073002c0068009007221ec3148879002e231c39a8de3004e2a4c46f82e9118900e60148dbf100d00ce63e86bd06a900a66258029079221e400b88c7001a002c00480270d12237c0978d591a5a382c23283a9079a217c2b9865d05fa23141528247006620442ec857b0072230463f85ab08720614533403987922c6406687db0fbe05843d588151a6900ce32e86070cae1b9c374870509ee20f429e82d7047a1462014c017118e00cc006800b00121ed4014887b08b220441be80390ba617f430a8d59003a16ac36e857b11be118462581470de6149c3a88a8d090e0f7c31f81630f92094c53287b9152e10e42a583a707460fe4280414798960034005800908b2204401c85fd1ab215ec30a85ab10f60df443c8017118e1f8c014885f0d4234b41d483fb101a009432c88c48073002c006800910f61164408837d002e231c019814709ba237c23080391ab21b742bd84e11bc62a4c462824709ce34b43508d650de6149c5d644e78792128456f81dc89c3051c2708a93118913860a384dd11be1bdc006800b00121164408887b06fa00e46ac857b002e231c36e84610066091c5d685210c5100e62308017118e00cc005800d001200e443386890b9a378c54985790db21bdc46286e9048e0b543b688c10f9232c226ec00b001a002401c81fd960200720a3c00d0016002422c881110f621e400b88c7007216ac15681fd1012009c00e8c37028e349c40688c50e7615e446541fd801a002c0048459102216ac2f7887b06fa0f2443c8017118e00cc23086290892148433384870f92299439a8de30d1207f46ac44598792002c0068009079a217c32b8705162a049a1e6ca9910f10ba6290854d1a350a7e0d482a7048e03345f887571a0108e63038ada802f0024005800d002e04bc2b58a97189504be27582e8802f002c006800910f6312c6b8886714de231443c812f11820adc019800d00160024013882f002e237c4068cfd05fe217c35086711a5904be006800b00120b3414f80270d120fac46f8d590dd2304c63288070c52181c43d8d2d0a4215344418810806704bc22c84dd1182304c26e88c10472154c004800b001a131c097845905d234b401988c70dbe21e42708de30d1236fc373867315d2356440386070b5623140d483a910222b440c2857b0ff6200c3f887950b3a0f3470044e190a621e226ec00900160034263845905d234b426a8628853f0034005800915f2097414f42398472201c22c84c7001a002c00482e91a5a1344314423989c2131c0978459181a3564006800b0012137453a88110af61bbc2d58d71007213a469680330c5215ac26a87191182199c5dc82d310f2231c4628239030a17d2270cde30e6218a226ec12f098e1baa22cc00b001a002443d84591a5a13243144459801a002c004862908b204bc31484db06472e1440342e988de213a097c3230016003400480391ae204bc40382e909c2139c43d8aa3118104be191800b001a002401c8d710c5222dc26e84e910f500ce263800b001a002401c80330ba604bc6ac8a490646175c2f18812825f174c0068009001604ba409c813100e0fc41c8887b09ba18a22fdc49d083a2e0222bc25513d9112603f84571bbd072625d815314f9051e5a085330592072203dc2d304aa23bc617814700f50b163018255058a376422440df8b0a2e3c60c4037941a0ef40dc85fb0b0a1104089876f006e097c52a8bb101bd23e6267886a82af11b409c85930b6610741b0815700b91686239838b093e11b42d9417588de22bc2d086cb19ea213c1c5856302e9215e60c83bd183a16142fb8b6b02d2074c120445788ae016c03e483380ae151a3e3c98d12c2243c42b89788a6714cc2fe8d028113229c04487688de31bc450245339526147c2fe87c71b6a14cc0138b410dce19ec6df82a305a62a9c263883311f226344b0890f139e270423289690fbe1eac42b897917162abc38c8ddf068e10d42b5496996be152c54a48f9804e148c425c741131520ce48c893513ca265c4b589d91352272c0ae8661007a033466247d193b61cd44c547c78a3e14cc0138ae1090114ce28f8ae10a2102a63e380a8839314cc2888a6d09de131c06d8af30bfa2f7c2508833039224b448789b113ba273c58b851708c200f42f787d10ee120ce482898f1246261c419898a839307245b08735126e276c58789ab0abe118401e84870fa31f3c3df87d090671184580839f0772261401e85ef06fa2a923e8cc5107a51dc64d8851706da121a299c0db0a66144432cc25716460c54383848d178e04b462e45338bfa19642998c691c1a14445798b4118020a8c3438771138226344b0886b12f11dc6343830f0ee238343e88957133226241278b01073e294a3e8cc01049621ac353c73512d91a1e48d890f0e6a241232cc687079d17164e0845f136114ce2fe8af70bfa07721f7ca7b004e0f3e1e783ef13590c3e635830f17cd10164d4837d13dd036e06d818f18990f3e1f78b9e81b7036c2fe8a9d1a060f3c1af812687b30c3c5ff40db8b0a17f401b825b143e036c68186e7079e101427983d8880b37541e08405038211021ecc5fd0b0a00dc12d8a1f1a060f3c3738af701b613f41ec8126880b)) (q (ReplayFast.packedGroup 6 0x1e0c3826f000e09cc126830b1a4912262ed875518de3492231c9e7090600744ed8521133227e44e68c0108c627c44418bb91355118e166874918ae27fa05ec06f017911561538415848e234c3d08a4c874f095c17c435d8cea191c288421d849e33c45ff421988ca11844e58aa71375077e362862f087a18ca0e5c6c508f211dc0dbc62f0c6a105420341b588f611e4033418186da2e147064167867e3532080cdb10a7a2c8a064c4f705a602dc08040c5936225e44ef896100ef093c1ef406384ca33da02fcba3008900160b8854100aa147c062807717de185403183cf000a017c4b089c1034a0b543ba80b51342277c441825313b9017e00281710a3e150402a80c500ee018c30a8bef00be147c0b8854100aa026c0b8854100aa059c39a80c912a5059e0b885411c1a147c39a83a701931b9c27e86470cea1c1c35184551b61026e4c4893d12ae346c482405f95be01da002c1710a3e150402a80c500ee018c1e7861517de071c16d8941130e26bc4ad8adf135a1b7c15282471362235444c8e0d12122ebc5af815d0fae1f7c3ec86e70fba1e0c3d587e909fa00140778823030208642bb83c9013601043b0878500be0434213850280c71a845b086150dce131c37482a30d42210426e8bef00c6229443088e1139e263466e894712c2243c4f38461048e1b6419a84890f9220b451387b90eda1c543678b2d019214040b3821d06b9018e0da893d1316255c0318904836b1a9c0f982330e6a276c031cced0fa61e7c031819880ef06dc03b81b50596077a0dac077039606dc6a281df036a012c3688d3280ef072c0db896105961bac03b83431a89072e0db8a39018a147c0e58961138201841658b9d134202d44ee888313bd072e0db84630396180c05a86e705aa13f2231c06103bf259c3a4895683971a640b881b7147203142a0851f098a066c44181cb07b62e744b341cb994612341ed41b7947203140b885410a3e06dc0e58775108209ec1e787751082077c23184c5934e1d244c2433995060c7419c8b4a88c712341ed837d1bf21f24575819b0ca221c44f943db944a263a0efc9df13822684441846313b9072e0db8a3902e2150402a851f03be137429381cb139e33744a389df1342118412386dd07be12344ee41cb87b6072c525448d8c1e094a0e5c285048e072c230898b0e9227520e5c8cf0fa61e7c0e582fd0e0e18dc24689a713e61d4453b89ea891b2dbc3a489850ea229dc4c743db87b6243a231c60f176d077e51c80c502e2150402a851f079e06940ef83db922a1d2448243398c6e23ec29240cf8f461f5c1ed80ce863b1fc4541846283bf066c3d98a4a836f180c05a86e705aa077c27e81b71a8908c65168e16836f180c34287eb036e16342f9815515e106964a389c1121e339c51b81a483bf35140eacacd03aa0d1c1a2808683ab2b3438e831d0ad2021a03bc25d00ee0a6c2be84b500ce164c5b140c582e2152c06289b1135e153c2a689bd135a1c7455d853a818b152c06287190e3a08c41a3868b010d03162a581710a8201546008527018a276c4f3895308c2210448d8ced0fa61e7c3c189e71332137428f891b008a2f740618d4517de25b4267819902f20bf4383848d026e04b431b84dd1356185432b86e913e21d444fc833915fe077c0ea81b300fe378441c41df83be1a7c2e443398d8a1b1c04b84c4818b05c42a08c010a4e137402a851f09ce11842a7855b0ab21bdc452886111c226344a385070ebe1b6419a82a5048e12243e487d3144e1db4399879f167a298c2bc89e103422b7c30a890f008a133c0cc80c502f20bf419c81df0e0e277c34f8d968913122424380a50a2e12a4487452789ba131c339836c8a0f2fbc6a244e79316138639a89ce89bb18645394321927e0c844a140b18162019a267c2470ac112fe2678cc318a911664fc899912da24dc588898288430954164840d00da05440e18cd687f307dc33c43ef8b0230f20e4c4c1039212f20fcc087038207e21ebc6c9147d01ae4f889dd0a9e2742034cdf30ba21ec40aa8b7680cf019c0358069010d0f364de89371236254c0de82bb0e1d086e05284e3030a0a9c12387f314fe086a1d3c3ef139a167c51b8506874719fc33e808686ab1be437d89cd004e26fa1a8c90b125226744d6885b13850b1e37c86fb03732664013898a82270d241a582c7010d00de0898037037228341ca8151053a0ef464f432d898612fc1cf845d0eb10c8e2b48567010d0c5636d8c9485d300b40178d0111110b8623286be84d717c43c887bf16ca2f041e942538b0e193438285ad047b10744454207934e24543ba893283972cbc0cc895682c70d2c043414784d20bfc13581470c0a0f9a0acc98b196624aa0a3c3d71365050e4e1898f141225ea097c8750e36110c38e40bd80e20d4202ac0bd00aa009c61b40bd862a1c240858257001e22ec02b813700a5015618a87070e121084085825700aa081c41e805d017a04dc0b58052822f2fec1f9410b862a29da084c971133a241c4cd88f912b1031e32685871931021e0048534807314842308a8a80531e3c3fd81cb0d3a16ea00bc6fb02120564196855701960b840a1400d8492119408580c70136333c043879c8017092460d4009801600340048537025e005c4638d2d0dbe00a4403856b10f200e42d582ad0c52051c27c88c1019a) (ReplayFast.packedGroup 6 0x24ac486895f1596274a19cc9cd0b9a27e2190c3e5137900ce49289290ca224c200fc437003e1a845b481fd0bfa007c3508033061326444fc81fd0bfa23da019c43703fa18542fe8613003e1a8401981770dfa0c240f9832111222334491895703520a9c1ec896f004a04042fc4321803e1a8418481f30ab207f430a8d7f0bfa007c35081770c2610dc37e8321126e116458881010abe0e32190c247066a29340fe861505bd0c2600f86a103e61e8c3f8857b086e07f42e986150bfa184c00f86a10066085c1848321123e1cec0c2810114c2256a10bc7a702c21e443d187f10af6248c4ab81a908720614153821703990c863d18ac50fe210dc0fe86150bfa184c00f86a1006635fc184891f091e236c46943098d4207f430a85d3055624dc16fc73512590aae3d381610f221e8c3f8857b035210e40c28e01042f0f2c645403382ee268c49f8925130a25644d289ab048e061415381a9066a2cb420a87a30c6e2b145aa8706803f092c0fe86130bfa185421b8e0b003e040439d8033134626744b8899f134a0aac23286fb0af633c2019c01f0202092c0fe85fd0c2a10dc019897b138627444f48c210f521e245c689dc8067007c08081fd0bfa18540198975128626244ae8929078e2712019c01f02021cec0fe85fd1c16092c30a84370066252c4be89d31322317c51084650df60bfc3cb87ad0f721db416f857903ce2b8432386330a3e379a019c01f020207f42fe8e0b0496185401989571272247c4aa895f08ca1bec0054033886e07f430a85fd0496007c0808033075215ec21c892b1242247423286fb148a134449640338ff62b14019846501a725140ac89768067200c3d588010f1214fc284401f83fa17f4705824b0c2618542e98437079e007c4d689b31336249c4da895b1b6e06a41d4850d0fb5007e0698b230a3e07f4309827b05b6092c1e7803301d217f430a85d3086e1a5437e801f112a21444d1893f133a2494468898512b226944d08247054e06a4012821586fe08543cd879d149e1e4454888d3185a14bc321421586fe06145e78c5304de0ce404f878f0911007e0698b230a3e07f4309827b0bfa382c30a85d3086e007c43288a911ca252410b892f1386258c4c789e9102e0a9c1d487d70fb61f7c3e58a83158a1efc0b087ab014e102c5e788450dfe1d5200fc0d31646147c0fe861304f60b6c12583cf0bfa382c30a85d30dfa0df46fc87c90f9e1f4c5758a4f0f7e1e7c28e821500ea007c3288321004a24a200fc1fd003e0df412585fd0c2a174c4a589911262091c5c98bcf167e18dc18484090775034e12583cf03fa17f430986150ba610dc2ad85bb01a625cc4ba89710b9a25f2069c3cf1c160edc069899f0ba31bec2cf43b7935e1bec2c140d3879e16ec069857b0b9a0edc4c440d386fa1cec4a589d312ca26444988c5f14421bec59f82ff0f2e034c5b887ad0af218dc16f86751b7117363b188828b7726cc4bd89c3134627a42658c210eae19422adc24b079e07f42fe8e0b0c26185421b85cb1806160c2cf85ab099616ec21b81fd0c2a17f41258e0b079e172c60186130b3e382c1e785cb1806160c2d584cb0ab615645228ba68b97254c4f88983133224dc4fc8c05001516ee497897b12c6263c40b89e90eae2c422d5c9c312ea250c4c48929001627122cfc9a3127e25c44928985001626922c1c9b312e6249c4da89410016261a125c1fd0bfa196c00e403383fa185416b86eb03fa184c01984fc8437086c4af403383fa184c2fe8615020200cc119c12f0aa6083633a85568067131c0198582820304042b940338e2e15640198999124608344c440338ab208cc4d589cd123624dc01989f88467156439d824b08ca2bb4119420d88ca083434345838fa2273a2c0c03d00c9073e0e789db13a2267c495890d12ee26bc4af88f313a511ae2358754843727444cf892b128a243410d89ae8ac72514230894086a30d444a141fd8c8e07f22b0c905127a216c4c3455b8e2207ca04bc09700cd156638f896c8583250c4a382c1127a21ac47f45578e36055438c4553810e15ac34187188a83250c4948b21131114ee0aa871a8a33172c4de44ab938a15544e9448f9272258c44d891e83fb1c1438381390dce123c02e820b0d5a146427983dd03fa0eea247c13900b614f420c8c47000a2a4c18f423d847a1c1221bc60704a5089621b82250b5d072627786010772287422181c882cb160c3f081650b790fce247870884632aec68a8b7d010d083606682b316be1d5c59b41578956055a0b9c173046102662c282d1032602640f2820d032632f208bc11707e612f4261806f0fed14de0aa856a8a6b183c54e45138a262d721ddc705184a1c1a0cbc58b032d0896112820900f9042e12c825b00cd00ee01d83ec8007042c3268b0d14ee000c09c8562815f02bc03342418b0a30d437482d718b6037c12083bb1c7d149e5168c488a0f110c2b545038c0e340a11cc5870471083e2a6886a82af161c3268a770e0a04e402e820f02ae3292273c5870c661d144478db1000a1c22267c58d0bee1894563864d00aa36c42d6870d1ca2001464b44ab8ca61c14508841d018d12365c689b084cb0994033444189561dda185c5870b5a16bc3a2888f030610f43174273888217345fa8e3f0cd9061e2ce8a4f103e120c54686e3140600744ed852113cd))) (q (q (ReplayFast.packedGroup 6 0x1e543614033800e07f430985fd0c2a10dc4a4892f134627a44d98963122219ac36e829f1385001e01986a1018a08cc0198995000e1c743858162800f00cc062806b000e1a84241804f03fa184c2fe8615086e152c27e8aa9042e0d42062c06b000e00cc3508483009e07f430985fd0c2a174c21b8659030213f40de83510dd60b5c02583430a961c6c333837680d700cc35081fd0c2a10dc062865900d6007c2a5821b8e3a1c2c1a38552818b120c0628647049607c63838b5b077506f6125857915c2191c33a862d08260eea0bbc17b003d031601986a109060354119400780661a84241804f049607f430985fd0c2a10dc4d18925130a267c4d2899d0af61b6c00380c512e21bec2cf80d50ffa2562084c32b0439035632f8db505a61a8412581fd0c2a09544ca870300fa0eec20c86a90d02154c50580d4818b07f430986a1133a092c4cf8615086e19644d0854d003e01ae02582cd04ba0d0c14d81531b95001e0fe8613086e268c2fe89a50af600cc350899d0496267c4c288d10c2a249442888950906013c2e9890703e20afc03586591646268449f851f030a33b40528a8d0fa61e7c003406b83fa17f430989a5133a1b6c125899f130a013c30a843712e21bec2cf89a109fa15345548108806707f43098033130a26ac39a89a08067092c019898b049613844ed4033890600cc0fe85fd0c2a10dc10d81bd00d60b245548255195e14543b4816f02d229bc25a86ca80d700cc02a830f0436120c035837d03fa17f430a8181018a266449b89f91306246c4b68bcd0b010316241821b030200cc035837d00aa07f42fe86150ba603144918957132225bc19b8904818b00cc02a824b1806120c10d818103fa17f40bb806b009e2c3428f8735018906f610d803300d6015412581fd0c2617f430a85d3059e0b7c1588c0103790b7e24181fd0c2613f455442cf8906273449b89f912360b3c5fb857b05921ef465787f11039086e019806b00aa092c0fe85fd15ca086c1588c01067206f639a81bc8563255c4c88999131225bc127857b180615542658e2a843707f42fe803315ca01ac1258c0108c606f42908735056226220dec9df1382220c0c3c51f161901ae21b8b688067120c02781fd0c26185421b806b006631940de871300d600cc632804f049607f42fe86150436061c495894510b6243210dc94b1262216c4894187886e07f4309804f0c2a120c035803318ca06f40c382df1245061e21b81fd0c26013c30a848300d600cc63281bd0daa1bdc2b081f306fa216c0c2800b1916240c3fa8b231522243c28f8b568067120c027824b03fa184c2fe86150ba610dc10d803312a627c44cc893713f237b42af8185056a15ec0c3421b93a226fc49589d3128a0df40c28c8b0fde273c6008aeb0a7d00ce0fe85fd009e092c3098615086e086c5918c010a3e1c4c241827b06fa121c3e487cf15d6293c1a680330562271446189428563220c5ec421b8dee07f42fe8b03009e185421b85ab0aaa2da42e68ba6842f0ac426584830ca21f5c56285cd129225ec488898f04920adc0a3406b83fa17f418481fd0bfa05dc30a85d3086e1bf4035898f112223344918957127a0df40d482a7042e0f64012406b886e07f42e986150bfa092c0e7801f00d6092c10d875f12d9086e10d89530a9e251a10dc1fd0c2a0df42e984370dfa086c49b854f1259086e1238b3f03520aac5888b2d0719073e4e8892b12be274c4ed898b128a091c0d4821a809f092c0fe86130bfa18542e984370d82013c1e786a10a320cbc1f28409082a11a4233846112be06a40e78ae51316158c10dc2ad05562cb20e7c46708c211a40fe86130496013c20483cf0d4217f430a843704360a4402a84e3039d11a60fe85fd0496013c21b8615079e117463284690ac60b2412a8caf0a2a1da40b786ca88d3092c02783cf18ca0a440fe8613081210dc1f28615065e1b0435e85d3057606142338a6114fe1fca233c24b009e0f3c3508b4f0a311166323862e882b274c23089b48813267c230899a87cb274423089b2865f24ac230892685232424230890c809f0cbc02784eb08ba10dc0fe85fd0c26304c55480bb02021bac092c691052215cc3658b5b0fa9013e32e832f1826040435e824b03fa184c2fe86150ba610dc02784c7024a262442c89c3137e236444e899d125227144ba890b1286270415a803d030a227c0ae879b0f3a293c3c887810b3a38040e880f106f6068c11b80a108d50496232846708d227444cf892b10ba251448688dd12ee262c4e989cf056a227c01e815d0f361e743c887bf0f0204921e3c0cb01dd013e1978c1302021b0435e845d049607f430985fd0c2a174c21b86eb0546013c232846708d227444cf892b10ba251448688dd1316274c26c8185007a31044e7877d0f1e1ef40ae812581de380409280cb819630ea027c6c10d7a11744c489c3133a24a44ba890b1286061444f89c118821e6c272815d0efa293c584804f0b390cbe080845d049607f43098615008e17f42e98437078e13dc07983cb078a119400f89d1133e24ac4a2895f13a6128c153832e81e713dc0fe843715ca1bac00f854b14ba2bbc079849b093a14f465f43c783fa184c2fe84370ba61854080824b078e0f2c32e866a879726244e1899d12ba24a44e2897516220aac32e8942878f1b0435e8465133e) (ReplayFast.packedGroup 6 0x6ea062c68b0d1a021a050c1b50c0612cc2274081803e0a24031c00302ad007e357860f082e005c00f858901020114031864d158e16b41c4836109cd020623c801300222e8c27783b1059612f426081531755018e307821105a2115a00fc01f0c1e1abc2c38ac703a623a45d180630c49013e2c58dee803f183c00f8417000e0b2c5d1804503c6067c1118c8d0ede019a00fc60f003e1abc027862480f3241449e898b132233b423086dd198101d65e288931279017e4ea891500722532027c0170d5e001c00e860f082e2e8c27785870c9a2b1c2d681d90e8a0e3c1b381168067183c20b821105a2017a00fc5870c1e018c3968066802f1abc2c2801700c6007c0338bc3036629c200fc01700aa1abc30780050b0a004c23c83bd00f207242c284cf0c9a0e2458e81e90845005e2c2860f0d5e005c60c844f036a072431240178c1e0ee43578624801b16342f986850fd605542b5812f17da10fc5a44007803e001c00686a1002e2aa42758b60802f003435081fd0bfa2ea400b801f001a31943508007009e092c0fe86130bfa185421b803309d611bc3758125017500ce4b989bd0daa0eda00bc00d0d42001c0808b60801b001c027824b03fa184c2fe86150ba610dc0068b23020226c413d89b3133626bc4da89ad0a9a15ec1d48b450cce191c1dd805b14221064354821f00f9003600f8007009e092c0fe85fd0c2a174c21b8033001a25bc4bd88c9109224844bb897d12e625d42bd8c130db6240c26c803d057e005c49d8d8100ea172c10685730aa60bf44bc84250a9a05745c6806b0fae1f7c3f88ac50f060dd464383c680eb00f426c83a9109222344648555170e19bc333878d0f76191c0e8817f07a9005e003865d12e5003600f8007009e092c0fe86130bfa185421b800d135e26d44d686fb0db6160c55484fd01aa2d82006c033003e013c12581fd0bfa185421b8c130cba00344e8892b13a6262c4a289bf121a056436d84d90f2e002c5758c0502f61942006c0330cba007c609804f03fa17f430a85d3086e003403a801713d21b6c4e1407592961b6c4a140178d62005c36d898910b2236444e8929121615044e082bf007a227c0c2863709ca05743cd879d0e0a293c3c88781107a16741ba8e01161203bc0fd837b034602040508a2a802f24c44898991138a36bc4ef803d030a005c3cd87970a9a293c3c887bf0f7216740e883a5020e0dec11a811c801b1bec019865d003e304c142804f03fa17f430a85d3086e16ac03a886913d222b44988913132236bc4a5803d030a0aec3cd879f05fe09243c886c3001a38040e8857f0e9e08d40d74075886e07f430a85fd009e1bec019865d0b56007c60986130ba60ea4062857305fa08342a984250d021c2c38d854b0652034c32887d70fb61f7c3c48ac50fba1efc0b087830eba01d407980cb129224bc4c789dd007a0aec00b815d020e0f541ab844b046a08dc51a40cb875215ec5688177123a210c49e8947007a0afc0ae83a101e203bc04080ca82ef09243bb40f3922223f4482889f11fd034e26384d901a5031621b81fd0c2a17f402786fb006619742d5801f1826092c06285ca81a7244447e8c15001623fa062c0c509a2136448740c599e61f5c389857b0a6207ca035c3a916761942019c007009e092c0fe86130bfa185421b899f134a266c4b8899d0df61b6c32e859e803f013c12581fd0c26185402385fd086e00cc062810101e6382c1e2801f133e17444b8401f818a07f430a84370c26011c01980f3078a007c1258c0b018a07f430a84370c26011c01980f3078a007c2a585fd1c160404035804f0496174c1e580d307d2199c38c85cb0aaa073a069c0c503fa185421b8613008e00cc07983c50202092c3fd8803158a1eac06980c503fa185421b8613008e00cc07983c5003e17f4080854d0a1103160358033000e092c0fe86130c2a174c21b89b3133626bc493895b130e15ec06289ad0d422b944de894105561caa062c3a9087220043c4848c80d7001c0fe85fd136a184c21b80330c2a011c07983c500d60312079c03308de03ca035c00703fa17f44da80330496184c30a8047086e0f14255801e806701ac0fe85fd0066001c32e89b480d700cc32e803300aa001c027824b03fa184c30a84371366266c4d7892712b624244b9842d0af61b7415986fb049e2b2c10e89ad0d420c82019c007009e092c0fe86130bfa18542e98437006601ac080899b135e249c4da895b121225041f3842d0af61b7415d803d048e0734560878f175e2b143f086a10dee0f32035c007049607f430985fd086e01ac4da866b003e12ac062c17713f101ae39d8033000e013c12581fd0c2618542e9857b00d6266c4d7892712b624244a0897307ce10b436e82bb007a1bec475406b806615ec39d804f049607f430985fd0c2a10dc3358e0b00d6247c4af8955018a24e2035c1fd0bfa184c21b866b1c1600cc2bd873b009e092c30a806b1256249449488fd12420ea426c80cd0df61102035c1fd0bfa184c21b866b1c1600cc2bd873b009e092c0d4806b133e26744b8893f120e033437d82a719e20a2a035c1fd0c2617f421b866b006615ec39d806b11fe2b2c4a1406b83fa17f430984370cd6382c019857b0e76013c12586150ba60614153806b121a240c062c6fb001631b2035c1a9007a2b2c0e6897506aa)) (q (ReplayFast.packedGroup 6 0x30a4573424d8916353c076407b89e201ea11fc1790471065e1c8841b047e2b4c2da805b032d092e2c480668483193c6dd8b0c843f25bc4bc87410e92087c4c0423d89ee1bb2055c9810156009c59342378636063c08f4235849a027c137421f800e25fa10bc11f0d9501ae2bd806a819f1b74067407b80d201ea080c0a3020100d601380348267120c09940298baa00a2035c6db00d502ce0598a40842b17bc155418189060602094c6db025108360d88bba8413042c31e404f8026013a103c6dd08a907fe36e8a4c83fb1b7c24841fb836a15220b3c25d02cd07e61d980b2823f11cc0fc40b384be047a033c0b300cd04460888066822b045403340dd81ba019a056c0ad00cd046e08d8066811b0234033408f811e019a0fcc47500cd022e0458066823f09840334095812a019a008c011023d003e007811e81c3003c07040e3801e038a0f9c747128d07a64ec89e50a9a272a0f1c4f717c1076e00d891483b3262c230898682b716941b689b082af0c8c4378008828b27944cb815d1231046608c899682632f3448289230566255a091c97912c22634487886b1381040e32686450501039e4c88989120a248c4ab8131130903664578bd300cd031e26c886a817f14b446740ab8b462f544c0408384c60992012c4a10a9a039c70c401b820626dc01289a7017e278427889c7015600744ea852113e60ea426383150fae2a0c5ac837306e2153444189eb0fb605843ee86db0f96118407488b110da12a45fc828101b2331c28081650246020c1fb874d0ef2006c13480c681b301440ab40bf88fe040c05580250ce62ba40ad407b81b20b34023851500f602fa081c10309ee1b9a081c0ab004a31fc30d82890501039e01389d4819302dc16984f7008e02e452180c9028a040c57280e7078a096c1c98ad90ff209fa081c0c905a613dc521814505c61b4c073403f995a0e1c0ff862c8077091c2bd82a70bb63112012ce3b0049005600a801c804b07644e3802515ca2532012c1d9138e040c499899304d2017c27c80ab13e603a45dc86e718c2259c2e989eb10fe091c0d481db11da22c416d802506e227f40c2857b056a0f240cf89b706fe00fc0908c53014e22ec147879b14d236c43828791073e106401d8e00807f23b443687550c861d9452f803f1041076e15a8bcf0f3230b20ecc9fd1326017c27c83c9015627cc07488ed116221b425081db03c625340ec89b71c3a00744ea8775040e2ee46bf8967048e06a43738c610ba627ac43f82db13c20094290821483b7076c4a681e389f22ba20edc1d9136e13244f041d998263184134805f01561dd443f819f8c9e0c5c138883d0e0902ae6a2819f02fe076431b80ab03a105de12381850eda09b2055ce3b13fa1c1c0cf81cf13d6009c4ea89c7059a304c6038177077602ac5ad8d330686170c38d41d99c7627f462d817f033e073c58389eb134e24cc01389d5138e07646098c1102ee26dc1f180ab06fa1f3c684894c83b3067c0bf81d083a7091c0c28c6683a3163434285f30fd600342ab834503f215ac21d8a56839f17dc6038a79095217dc2c28c6109ee2bdc1208c2304e5067e0688d4481bf004c1de80de80d30b3406c80690d922bf40da4069859a13c461f8a0f077e067c0aa80690d8e15720cfc57d033d01a62788a0f077e30fc0aa855d072a097c1308068833f37cc25d8a5482b30554559405f8d9a27ec02f89ff0daa1b5c36c89f3138e259c30084ef0772073c274846f01ba067c0d6405f80be27cc36d81d1138d017e36689fb0c022ff402f86cd13f601841d5405f8d9a27ec02f84f303b1017e49986cd13f6180401389d50d6a26dc0e989c70756264c0ec84f9122a278415f85211a06253402f8617012606144fe815913d507663668c0d13f5074e36681d313f5073e36689fb0db2073c5d0896683a718045fe41d18d9a27ec63189f30dba08c44b341cf8d9a27ec36a86d70db227cc4e389670c0203d61dc80f50f6e06d40d641c98a420df42f78b2a837b02dc41d419d8c060b2c0ce407580ea240449c82b712ad06ee27b81af85aa35420d6c1c91591068e30182cb1746100c022819d96722c7c104819c833f163c2c8806682ff0b5405a417b868e021a0acc1d500aa17dc0ac85850a4e30d4326823c82b336ac41e8663166901e603c81b50d920b340ac880b008d05de00389e082b71b9c0ab861a82b313c4237847b059a187a092c73f14da2782027c60f009d01e609280791a89049603c811d800e1442083c6c90d8a15ba080c15b0a5206b43be40f381e624141cd88fe81e703cc15d82b7124503ce49e82bf1239032e4c38905130a138c0694079846211bc068847701e606d4065811d003e0404083800714721a6439d81f10c6e056426280790e9227544b389eb0dba35cc0924079931e15ec03c4159939e26844b089e113ba177c36e81258af632ea080c0f3023a007c237800714720db406884770d3211740da80cb1576389c6ce81f10c6e040416386fb0e92273a08ec0f3000e034416b86e9022f020430d41079576389a080c97712f225ec4b885210ea101e64c6807912ad03ce0da80cb05022e2470980d509622a5a06ac6e71a961baa065cddb01961c72069c987120a24f4638898a8197032c0da86c90d8a12c42b480870e361b9c3758bf303b60b5a065c47b08f21c742b485670972) (ReplayFast.packedGroup 6 0x52c00a889d005e00ac5538aab0c0e183c15188b111022d94448414b875e22d205fc567073900ce1188032802b0e9445084650db600b4018814b076212bc3eb8a83114a094c00a88a90baa17642ed88b1112a22040038a931b7e1dd445c8885113202fc43e4015874a228423286db005a00c40a583b1095e1f7c3d58783114a094c00a802b0dce131c0c888810bc2179c458889507d621f4195889083231ba41518b9d153a0ba4442414b916a0e8412985d71152179444085e3112a1774458838d117a005436d84a1005e00c432b87050c1215e40c88899099a14743ed81610b82199c38c8c330e361a942ab843502950646642819110790e3612983a3116a17742f185d7116222544548723071a22e2129c3a51142119436d802f005a00c412988b9076212bc3eb87db0fba058456885bd0b7e22a42bc866702061bcc452862d0a46379a1d8c54d1149094e1d788b5074a22842328015005e00b40188253115215ec56a8cf8875f22941d5c74711210e961d288b5004e22f43978890874b009c45e83a3914a1cc445882bd800e1c9c45c40158db600bc01680310ba60af445a83a511522b444008789002a22c430988950746228401388bd114a13442a884ac87470af445a80151162184c44a8031005e174c36d83a511522b444008789171a229200ac8a5006200bc2e986db074a22a456888010f121f041d188850af60af445a85b7005a0eac1d78743095e13542a6887d11420b4c00a43af88ca2284013873111790e9615e88b50ba61b6c01780310c0e18344588895114a13441d587bb14ca2bac2de86bd19690e8e15e88b50ba61b6c017803111522b4440088030f821e541d188b1074a186445283ab912a134460743a59152174c017802b07350e8e45485d3005e00ac30a839b9102380444842bd874a0e8c44286e108a2228423285d30db600bc015802d006232d467c839b0fb615ec15e87bf02c222a444085bf0c16184445888950d360f521d1c3a3074b134c45243a38dc2114445084650ba600bc016803119f215ec4548003074322e439c88a487371b8c5b38cb4872b17fc5898223155d023e16486c90d8a023c044840c871f2c9c37d89d8871b161c304438993aa001c4eb43858b620d7c52c43778c0605662c686850b8e374c0ac40418e3a1c6471d83470d02154a00cc361003232a4020424b849616c21b0c36111e20e14466436186c223d4003837711d90e1e27b8aa901910e163a388e086ef23343a488e0860f159400e423f833e2b3a0f3c6b7047e0e143a0898f1c761bd40f38827070a1d041bb83070e0218dc15d87af0cea0dec27580d1154e08c423789571322185401d8922870b0ddc11f8827060e1bd40f387010c6e0aec3d789dd0c72278433a837b09d60344553823108de277c30a8961007624b20f3c51f06ee0aec11f87af070a38ec6df8a970cea1fb438d832902aa142c0f385a716e615ac21d86350d8a164c2ca80b1093d0e1628f8377057608fc3d783851c750dee1bd8718870b36fc54b86750e360ca40aa850b03ce18c4075843b16e6154a15dc50f05760cba1abc6150dcd0aee1ab823f0f5e209c54186f5060e1bf413484810e0218dc55a82bb152e19d438d832902aa142c0f3862f0c62164c21d8009080e103c39b42bb8a8a18e415d437b8e360ca40aa850b0ad6079c21d863086af143c1ab43778a1e0cba1bac84b139d08fe7078ac51c72181c37482a3047d0dce36d8990820b01c4036810486db0ad44964361919a1d04470423f847e29aa1acc02711410d5e013832e86ab1c9438243518026165418a42bb857627820d6c1ad07721edc0da433d834a26c219cc60d14e501ce3068587158e19343a285ad03060e3c1c2807100e60c5219bc0830d95042e05b810a865f0474653432b82ba0afc07742b188de13ac6e084c102a60ac2190c11d1a890c6e01d87fa862f18dc38041bf815a126a047c2c904aa06fc047400f829a003a06cc25701b207dc19e83f8862b18bc319843d080d07e61688bca81f318341c88aad01f213b2089c113059607e45cd430f9942380c3eb41598e32056438d4283938225844e789470506243a11ec2cd04790c2642b85c8853311bc2758b8105321272171c9b70a42185a16fc7f115060ebc2ce429b83b627544f0829b138d0aa60ed89d513c2271c4a6829b92ce1aac330428388ca0aa4123829a837b11945f240b985a613dc05c81bc81bf17dc06f427d8bee305a0d1c0370345065627585f70c1a02ea085c283032a21dc24e827d0716042a141c27f05be0a0a0dcc54d0aa206e20cbc3910c1a13cc1fa83f10866065a16fc6c70b42042a125c58b04950b3e38c871b068a0c8a0f9c2c5129e07cc49e42c5927a292c00389510e82251a15dc9d503b633b44a642b1827e22fc1cb849c818f26a406389188557119414d429f8af60872047c6cb114e0f5c0478dd717c50a6e36f8c74821306a4084417b82f61c7214cc41d0fa9055e5c58b8902ad09ce27582cd059202ea137c4f714d909b633d83588297088c043414187461ec40a0409193762b944e581e90902220a008c0110296003a008c09102960042135c2cd1145068e16281a2806f0b2c01b400d81a20032132c43b0a6d09861648255053229bc0a88d8e837f0b2412a81bf053229bc0a880e284bf2f6c033425b857e00f42c2879104d6)))) (q (q (q (ReplayFast.packedGroup 6 0x1c51c802d04ee1c243838a510c6e106c0e586670d1a0c8c043871d02a202ac58380df049e08743b681a90fde166c49740df92be258c4b0891f03922562055c4ef18b20fb42e9839f065a16e412787fb12c61fc42cd403182de05ac07f82d900621112050c9df1bba27d2018c67508b100be003883d0e1209dc37486eb09e6186a016c6e90dd613bc30d402b8c6a10ec0db4017871e02aa00ac8a5002a0eac45a4015805a00c400b889d00562bac45280151132117c264814a805700ac4484015802a22b4050878b112900ae3bd80a1112a005c44e8015115a00bc01680ed11121b7c452802b10fa31a44428247054a0a2c3d4878901be13243c5889881bf00b401884ad16ea154406f402b805600b40ae82af09aa03ba076c0ed11321dec00a88ad0142225400b889d005600b445284c903222214634887d06562a84440419181da22643bd80a1112a0054456802d17ba09ac43e40ed8ef6005445680a1112a180400b889d005600b46de823d110221f445284d50655028645280a1117a1cc407640a181da02841e48017113a00ac0168031004e228445284650762134425387db0fbe1efc3c18c0f0bd617c445488810322008c442887d11220adc62140ed8142005c44e8015115a00ac01680311162229426880ed117a009c5a088a104de0a8c23283b110fa129c3ef8783032903b645882bd114902864528899014222a41be8017113a132c22f802d006203b445880071172351c3e48aeb0297129c2ba83b101bd03b61be84cb08be00b40188af50f7a1eec5418aeb090e15c425340a1814221f400b8015039e22b206fc3591179028600a88ad01420a8c66880a11152037c44282b71121037e44c837d01420a8c00b889d0996117c00a88ad005600c406f40a18142224206fcb41116217ac1e987bd0f762bac65a8b190d620b7c44440a1879203a40228017113a22642658015115a00ac01680a1115217dc06f888501b60264458888104b61dfc0d640df88be0054456802b005a0294076824d0efa1dec1b88ac515d62c2c65a81790d6a1fca050c0e9002e227444c84cb08be0f2400a88ad005600b41be824d014a221405088810c0613f454040a191320df400b889d09960f2400a88ad005e00ac01885ef07a61ef43e18a830f2a30245b285331161005e00a88ad005600b401880171152318c44a80df10fa224405088810bde052c44c84e306fa0f4c3e18783035b0cac452414b9122005445684eb14da22c43a488a48143037c43e8015115a318c44a8017115200bc015802d1542180c05081a3110a2a9c44480751132091c271837d014a350c359824c81bf005445684f1035e22445728885002a22b40348889054a318c44a8017115222042f78cb90f1e2b1444f832103aa087a00bc14b002e22441648885002a22b4034887d006e22042fb8585035a22540168a79154e131c44c88a517ba1dfc12d87411162001c45c401782960a8c00a88ad0bee1614017802b03ae22e400380171162220406f88a518c629e45538895098e29642f88179181e1e4c0e641d79112052c1518015115a17dc11c888504a622f436c82e90f521e040eb86e684a708e40a58015115a17dc2c282530cf62a9c1844253914a1cf44584239802a22b406d8e3a83af052c151802b005a131c27888a510fa0656077815d1121064600a88ad005600c406d88b10be211344408a8707a1052e00a8cd1115900560a588a503ae0054374860711621d2444840158296005444e81d7067222540c886dd11122e7444085e70daa22f44528c6510fa139401388a1005600b401882c9110a2244195877d0efe2a0c3df8ced07a622641b88195154d075e0a58015113a064436a88bd0dba2224632887d114a009c45086b50d6222a40eb88810bb608e415182c9110a061465c80390f1e33fc44c423983ae22042ed814b03221b5445e88a5004e228400a889d15561bac44c84ef0a4222545ab8a850669075e0a581910daa22f445280271142005444e86dd11123194359803117de0b2c5ca88b11556056c44a844d113214845b641918296005444e819103ae22a42ec85db112a137444041d7802a22740a581910ba62a9c44c802f005600b419c86e90dce225415184c709e2179c43e8881173a14d44448885048e2cca0c8c015113a052c017803104a615e42bd88a9020606442df8667071a22f433488b10c0e08e435286e90dce075c112438d8e361c646c4832284a700bc01585a910061e540c888a904a60e6c12985a9032222a440187ab10021f040a58015113a0e345d1833511290e3615182cb05d10cd600a889d029600ac018833484a716a40c888a910021f0400a889d029600ac018888504a613741688895066b2aac3758899098e31ca129c14b110a16a40c888a90ff61fc44018015113a16dc440825311120b24554838d155613bc0bc889914c22252129c015113a052c572887d0f561e54017802b005a0acc19a419190061eac3ca8015113a052c2db802f005600b40c888850a6a220412981cd02f20e34444833585160a34127821f11222d9419a88b102ae22f21c6cae505922aac6574253802a22740a58ae510fa14d444082bf1121064640187ab10021e040a581911132094c44482e905460a9c5d2888084a7052c00a889d06722254015802d18ca2e7443e8881014a138c27d41918f2a) (ReplayFast.packedGroup 6 0x340c4a880770dce1ba460384ef09e60a8c48c8997050212043f287d30f3e01f410f8249028e1914185407d829e086a03bc04f00e225ac68181c7002e009c3c58c63090209ac51e8a830fce009c00b8c6303d21e2c592848100ee2792038c1c7002e01c44fb8c5b002e318c4e5802703d21e2c592848113ca03ec48c86610fb21fa403bc281028a111c0e24071804e03ec0278219002e279443986dd03521b9c37484c709de13cc27c82a303d2272c24089bb1232198406687d70fbe1f6435c8a830fba1eac3f48997028a04cc2438cc70a0206241458577010a04f41ad833104a2109c0b4404f9392005a019c6c504aa009c5a3827f026a3894423832517221a2c1028d390c65005e4f289a9009e272c268802701f611940f48281002e01c40198a9313de01dc4fb881908fa17642bd86e917de1f7c5a282d50f56199c46b827480ef0ddc038c01713ca26a402789cb09a2009c07d846503d20a044cb806513ee20643eb87db0f7e05840388119132a19d41264071958a2a0c02789cb0db61b9c4d489350bce11f401380fb08ca07a44398af712a2301c27b896b090226ec26b8b4302ca2f3c1f7807d0816027a032c67b152a01c4126401793ca26a402789cb09a2009c07d846503d20a042e986150c0e17f449a89ef13ee20642bd847d0db601ac3ef8b45034206a43c1866712d61c640a78997043e005c0058951059229bc0618065123218ec0484065807a0caa027c2810cea0a0401f89f7132e26a44f280270e322e2438d82cf0ad20c8c0b18329043e005c111896b00fe1b7430a8607126a10a44f782ad0f5208542bd878112a20fec572839f1232051407084e5007a03c408489bb090a019201fc5fd0cf629b45578719171215a425b814080731b7403b4037806e0a642c98595015900de01b803f027e031201bc02701322dcc02d8413145e18b46a9868b0646021c06b8a5c8067031c019803712a2036c02740378c1e04ac20b8919132e00cc01b896b055e161401380fb018e26ec23089a913ca136c24080a5048e00e4544817905fe38b41c2898104da043a019c60f0256105c48c80c71376009c4cb89e501f600cc4a88ced0fa61e7c7168bef02ae25ac10f82ff033104ae01380fb018e26ec23089a913ca136c240899703d20ddc40c87d715061d244fe8a93095228f2063c02701f604ac4e5846503d2183c0f18997173a25ac0638153130104ae3078aa6804b00944f040a78256004204fc09f014e052a10bc6fd0a9626e20fcc50905aa1f1a0f5c9a103d6277a0f2c3671ad60f0a0f0cb7b0fd907162ff867b072a377a07dc0fb1b3e27520cecbb90c36301a0c9c329041d03ee00380fa83172dcc12c8b8082fb041c201819c81f70dd44ec409988de13ac5b98b7b0a8d013e02782d1032607e404c804501f637c408185e882a7161c30781030b5e16b40c5838b0106085a04cc1930c1e0b440f081e5044202640be8b470389053e1a1871b088626544178153029e21520ebca9703ad099638d82650c59075e68a871903ae1c720c7c289031d01c6038806d0ad509be5168bda84b7104c6d2871a814302845b7800713e50966390869083af075c345816280cf019c2108d8e84a70e441f883f508660dac52d8c82827f1a3c34840e188de13ac15881570982016c71280e1027e116c029424d8e32112421a8dde847b095c52b831100a508e60d481ff165a0ca40d5832e816f13dc16980b6841f199c334871b065d075e54d834e832f08ec0038dc481f31abc003819701f2010a085c05b106502de05b810b1572047a0eac90f120a1d240ed41cd800e0732012c025138d06760ce8dbd008907363a480c90711072e2c28b51183e0ffa0e4c90f1382258406686ce837315ac0438ac30e3906be1608938835b25346d1829a81f303e40cb4195832a17b445941959266176c4f941638692058a01dc03b0f4505be393832e82d305bc0b4400180021e1a0c8c0070dfa27cc2bd818c831f2edc307806282d71ca4197414b82d6052a0c6c9eb000e27ba0c4c0cd05660a3200ac01506c20c72067c361019d06061b080150a4900861b080150041000600a800082df00543a9416b802a1d320b4c01506c21dca024c3610091052e1b08766815726340dc898880fb0ea426587ca808f2f5c209835080631aa439b807c805f05bc0b48031064200bc0a582810156011c6b6414b805e00c4003869904b200c4190816f0d96009c12080d1145903260ed89c7041e278205cc4c5134102ae190828113ee011e2fe8afa805f00c41908169005e011c1648d32808f00c4017805505020964190816f0d9611742db802702d606240098157145a36fc06481190082011c63c802a808f1c6c17d814f0a0d00be12c8031064205bc2db818d02d2063c0c480ab1a7a00bc1408dbf008e02e4071812f0aa606ac1908155152d038e5378cd70696038a055c25900620c840b786cb004e05a40c7816b0312004c51680ab14de12d455440ab8642009c028821f025e052c0ae818106521b74055405180a2005a0c0c57b039619d41ed89dc82bb25844ab87490e82259c003896a82970c8438e871b01db1a3419140ab95ca04c422e8321004e02ac2408539050206045c280ed12c225ac077c74112ad03b62db824f043a2eb448b81a9080a037e3a0892281572b94098804308ba16dc190802702f2)) (q (ReplayFast.packedGroup 6 0x3ec37986eb054605244c78991152e19d42a5871b0652012423782310076255a024c9910af6009c07d8989019611941d484d1156203dc4ab824900d2087a01ac3571c7500861c9838b072211bc01381030b0e1b2c0f28034800338ec0108049152600045c2809d0436024c0aa81aa813b01240008b85014608ca04dc12f0a76154a049cb8b0436184c2a9850708a6377a000c0210906024c00081490c0e34ea000c0930092008454980a90146009c07d84610002120c54b86750e360ca40aa85530876026c32587ed0c92027431a820304de2fb45e882d30e82039a04ec5950b2602bc11e887481372a5c21a843b0cea1c6c54986310572080401840938092008454980a90146009c07d800101b62b9410f8a970cea04c4191871b065230e404e80df19a61bcc23086dd035220dc10e4021813600840518049004e000424186fd1c76052406d8b8509e201d404940c9854e248a04ec0a302b9026e71d8049004202a404d80010a5a009c07d84610192028c069809d0e8203bc36e899081b72e2c5c4832302f5034e0ab8b828193009c07d86f30af22a5c33a854b06460b3c1c6871b04522ed431b86350e020fdc412409d8092009c07d86f308c200042968a9f0eda1f243a0809d16ae263a04ec90507d6261204dc0210152028c024802701f61bcc23080010a5a24e44a589490dba1cf44a68157170a1cec49f84db07bd0086000873d013a262404e809b0036032405180a9042e012401380fb0de6000429680d300422644441898e8043382c4c884c9004e03ec23089850eea248c4c78957109a0a9c01040d3929625241f58883127d03260008863019202a46b640c98002132404d80a30152382c10b852d01920ea418783710e7a049c00d40c98002036c00d83eb1155026e0518217000214b43a0809a8043091c094857b156206143f0876b0d861db45d683ad0f1e1f5c3fd8a4f0f3e1f241bf81fd046a14bc01040a9815217f471d40a981c2120c06980a30092009c342858d019202a42e440e186ee0122069c0d10091032601381050b92070468e8d2e815305cc51140a38092028c0548343001902a602485f30147028c16480a9054601240648483098e009c00086fd1c7601a43a080d28147028c0648483015213f437486131c75036e39e8000819302a427c80c911560002064c0a909f2131c051821700920004296848301b6040439e801b0192205c3eb88270f5e0382080c0db00920004080873d0035040634a8069043e0c04064898e81b7036c05484c70146085c024802701f61bcc23080010a5a165c5ab87c90f9a1eb43dc882b0a0a1cf400d8069043e038418082dd07be2642070c069043e009c07d86f30e0218dc3a08a970cea09941bd86c5127a2fbc47140db814600043a080cb86e62622064c2cd18ae006a054ce3b009201a40248aa9004e000424186fd17de1b9c60880f30c26024a051c231009102763a0800081271d040654069829e012a024c16f000100f6083806903450006054803d170a143c4f384830092007421580fb042e270401e861319b61b9c1f586e9098e243c151898d00020b2403e89470362024a000c90f1382277c36d8483003a03ec2e2886112c2069406688e710d62a4c3eb87df125a245c54187dd0f56062419d8b530a0214141458333013a028c1ad825100020432024c483009210ac2e28217007a184c66d850f13ce29b462d80db07ba07140898a930191036e33d8c5b1682089c5f4871b0af216441948293045a0a0c50b81c080931bf40138510807b120c37e898d007a251c07089e10092243c0ad83fd01b61442078c5170915036e15b830d0906009c07d842b08c233f4544821f048e057406bc04b06862abc0a74049807a03844f08947131a120c4f180db01e2181c02484a906da301c4ef80d7125a25843ef82470f5608e2078c483007a251c07089e113c6036c013842b131a0c344d089dd021e277c2fe8c0702fe27744a3898d125a0ad44d08961048e31ec4ef80658bfa019206dc03f09e220a403d8157043e142415d87a2809303844f086fd0092144401f81ce809303844f0848313c600fc27e8148807b00f402480db0153383c4f04049807a263466d8483003a277c07d842b08c2383c4f0860713c6140c549814912c22bdc496813109fa1b740ab821f0a12042418087a30af2209c18b8224807b263424180f1003a277c07d842b1c1e26844ee810f13c211842ec84830a2e2184549892d15ca243c0ad8771007a0afc3a887cf020218fc32087bf009202a2087c9c1042e220a078c48301e2383c4f08b41007e29b416984fc81e305ac4c640e18e7e263206bc2170699032619e8960818f120c0ad8749055e1d0400b8007049e1bec2908461134e032400f89eb013e27cc550894d03da0294544409f8dba0f7a048c6fb02b60b6c39d8091128e24fc4a08563013e2522048c6fb05b61cec04880c382b6241c48489110522243c04fc52107bd024617f8075012102663a489b681231bec16d873b02b628e423080a5165e2a243cb842f09fd02162bd875a80ff1f84014407784c20822038c57b06361e9201dc247007607fa00bc0170de1013e27c8cd8802f013c0388935153a254400b86ef13762794013848101f608643ba8919119e1f4c3c184df014a1ba426e80610546203a038c04f002e009c0e3807112d6) (ReplayFast.packedGroup 6 0x8c0c5810b0042003c5178137092e151c05d841317b6097c2c98dac804313ac30780210151008e3578023006d0106002846f09d601042c38103004234f45bd849d0b6605b40ba826701190106275861d0063001454b867501362aec073871b08de13ac1918229044603ac0f084f480571424014c94703ce1e8a00ac4f30c1a094a009c217037a2702007c4eb08de020424e839706be0ac2002c005002e00040078ab4800b001419082cf008e03b438e4005800a147c1aa4011930e14844c64005801e05c41e7801300aa001c008815d14723514525818f06aa1c1c00282fd03a2382c0508015004a00a200ac015146500a600d851a802b15ec12380151312263449184c903520a9c0c28a89030200a200ac749027605dc49640138026015400386fd001e05c4008815d0c6e09c4147864d024200ac1aa851f000a04b401886cb00de0be422e81b50652188415483210e3201040e8854b084a00f45238b6f1466081c41f8247040e24b410389271252248c26482a5002a033a018c031051e0d5409682710c420bdc19080478d160102018c28f002609c401583210e361c641768d5f008100ae363807a8027004c138828f07f204b41aa4013801e05c4069400f801e067c28886750501003e059819f0022004c17882ef17a6003c08f811b011604440a6809505021fb4318802b080e060c209849e805702f421d8718801f004c1788c2b08e20bbc5e98595001e016418a814d002202540db802b017a2a5c0cf805680270ca4008815d00da036c0298031185616540fb83f908de011c02e835117ae03846c481df00b6104420786671c4e2f241978b99000e1bdc60082a9106a1a4c38a827d10620dbc0418013009a068402582471a560324143404b8e9224f2009cc2b08de004c22781b30c060f041f0804b09e62dfa041cc2b08de00440e48b0503760684026405d80620fe413881f70b2a004c029806d04261444713868b00562a5c02bc1030cc9011e0fb846d008d00c60cf803117a60bb42c980570c6a18cc1ae828080af00c4200851100830d1c1a280088063047c029806d01060cdc018862b05f2015c0cf80170a222f24203843b0081015e0cf84eb0106047c19b80310c560be4029806d0a222f241a2832306ce12f2018c0af033e0d1c1a28087014e047c19b808300a600441678719086a030417c81ef0c46015c02e809701ca13dc33980310501017605684930189015e08f805701ca025c058805d08461254062c0d505010306057819f068e029c041811f00a600441728631042611b4058805701ca025a057c0a7023e0cdc0418011017a1444161883d015e021c0a8824301620a3c6cc82e50c6102be114867704e218c2053c11f066e16340088095068e047454d408189d617ea029c0550022014c362811f07f20c4c06c8095068e1442029c25717a600446158cf501be097c04b81510102025405381ef05ca014a053c3a70c62107c1884095818a3572040c62b074e0c442098411093d01b6013819f0a210046008832101ae0a02008c19f0021015e08f84f7037d013e0dd817c809b012c193815f00ae3662025c595015d00f600b8007032a06344f485e1125d00460808011010202ca008c171007a012c060806d020a01340e180110102286416681dc802305c4008804d867e029a008c105007a05c402580c10386020412e80110541012e5168c90802305c4053810500da013c02180c1007a001c12e8a8f0022013417a86271b621b2c04a84b90702012c54d40c180da01e60ac832080db01b404085f3064101be5de83f280db02041aa8171020a01bc36285950b2601540368007033a2ecc03c825d0022189c059c71b064101e61aa825d012e04b414788bb0a860b9c1758a11054218c405381c280df04140b8803d04ba1b2c516806f06aa01e4040c343064101e612e82a10b9e070c14781f5048901be0b8803d145a001c03681050c3602541b48363010201e416686e51b86363c1f6835500de0d92040c171007a28b404a806d000e04141a0819d1b1d01e6082817104ba004450c81f5038501b60b8818e807b020403c84ef007a0154003810502e203040838b631856164c0fd80dd01660ed4086806d0682045442a410d801234542b64107836a034e0fb804706a9030632a827102be030436281b508f207dc05783990706337c14b83b50986034c01540c184e20a3c12e8b63185601ee2c9862302220be203cc10700aa01e45b1810500f605c412e874b1856164c06e870707760c6450880c1012e0b9c17582a106f218c2083c05500f22d8c0b8825d06aa11b41f9862319d10416080800506a9040600b80f580022ad201ec601007a03d207dc32f140503be12a829d1a0a1032073c6450b0e18bc6ff862d086237ea070c5951a0d024e33a80930e35037e12b8adc81b7273c07d89d70e8e262a069c443153615b2008c2f305f60c6400840a784ba08ac117816705e6029c15040af84c63682054caad08de13ac05d849d04f2092a051c00112d6001c2cc8966813b0ae43854093868e0d1404386810c8e1c2c21d863105ca1c1a03ec0070ffd01a600089871c7636fc024c6fd0a2200044c3806909d6262410b84f7130a38ec4c8898d04d2009c07d86f3171a01243eb898f03ce181c10f86e900fa054c16b4069930a38ec0008987131a00d449189e3004e))) (q (q (ReplayFast.packedGroup 6 0x131c27584f700622fbc0ae8e0b184e334c01084650752012c0d74031801e000c024806903e5002601a8dbf0dce18540048031001e000c0248046806b001c080402f89ca2672014c4d5120d003e001800f0202001c0148099130d00a6006800f003a036c2308035006e00a4080802f000e1bf4002821f02ba093c37d8003142e00f405086dd0072264c4c78923007e15ec0d4820f0652087201cc6dd000e001401c821e807f1b744c78085124500d601b80350052285c0984037800a087c014815d049e0034007801d01b61bec01a80030b4a00dc290846100ae014402a82af007d015e01a8045001e003401481010422018a01fc00d001e007406d803708c2000c29080350b4a00a40808005043e057412786fb0dc2014402a803f039901564c88985013e263a028c0db12261b74061403f82ba001410f84610006001c37d80c700461b7401cc749032204244994037801e04040038a38805300a4164800f006a0c84019c6eb046213f2014c00d001e007401a8101005200bc030801d04de023c471402f800a01ca014c035001e00341648101000e2e8c01b400f801e09046df8280801f090401a800d000a003c1908281152600c4164850311c600a40178032801f00342758aa9001e0c8201ac2d30c760b4c00680350d2e225c3ba8dc4806b0c84013800d00060404003801b15ca063c586827b0a3e206c015c74906a62dba00fc0d10641004e2fe8078801b00140068320800700144c6801f006a2784001801305921cfc00b8321001a015a009c321131a004c4968035000a087c01380db0df6000c4e08465128e0a04006818f13be277436d800a800700d44f0801f0056263400980e90dc2000c16b8733046203ea001c035000a0c84140802701b601440068005043e007c164815d093200ac4c68013125a0afc4ef89170dba090400189b113ba118414f4035800e005c00089b1006a0c846df803f001100d60038017000226c400f802b01d200144e082170a22009c06d8dbf006a11944d082c909b2048a01ac007002e00044d885111b7e007c009802b01d2263416b806500a5007e00f83208053095445380670819007e01486e90dd6007c27780d11362000400b80070026045a00fc0291362000400b86eb0dd2001410f802701b61bec00f8013125a00ac074898d138213f4306860113ba277c02b86db0016251c657825501de00bc0444029803e004c01580e9131a001455586e90dd627042e984c709e6268401480070bfa181c00b89df13ba085c091806b00a6068453780e300ed00a637584f315561ba40028281001a004c01580e9131a186c02b8053046e144a00fc321004e036c232846100722702009c321004e036c014801f002600ac4c680550d5e00d423089b080ab00a40098017000200e655589b0806b277407486af09ba26c405a86e91342056c4ef85d30af600d45188751030e0ff201ac4dd13421abc4d88005043e009c06d86fb0c6e1c1428f82310072028a014c01f002600ac074800505a200a400b86af136208341fe879d15220c8401380db09ba11840ad80f08053004c00089b109d600d200fc013003e183c00b8001154e26c2009c0130c2a1ba40098007002e01544e08005043e0b2c168802903f1004e4e0805513be1b6c01580e9131a001410f89e100260b2c190802701b61bec232873f002e2e7403086e90dd627744d084fd0ba6131c2bd83a9048206c4170805901ed004e190802b01d200144e087c70f521e243d1815d00aa009c06d801300ae005a009c005043e00040f380131362251c11d89a080af001410f802701b61bec4c6802b02ba0abc127849913be27040c789dd0af60aaa02ac377064100ae487805702fe016c01589df00aa0c8202dc0571082243a02bc02b131a001410f892d00b601740d8894705fe0ad41908027008218dc02b89df110e063c4ee405d86420174036c00500190176015890f13be0c84572805480b700ac487805b070e02dc634819680b7243c27b892d0056001c0ed898d000a1b844a382b500ae277c39980fb00aa304c250846f02ba126401d802114ea277202bc02b000e076c4c680050dc21ccc00680fa8057243c4c6801700ae00ac4ef8001136213dc0924057921e005c0008c7f136100ae48780170b6e00044d884f7000a087c6098ae90055015648785b7000a001c0ed80570f461f5c3fd805b00aa142202dcc7f09521dd41a681eb00b3152c5a6405793821fc45418ac500ae31fc254877504f626c428b89dd1ade1f145a94057800e16dc4c68027000a087c496818f1b8a277444f894680ab001c2db8c1300c60672029c005043e009c06d86fb009227044ef892d1342251c48784650db6002c4ee80530a96075a029c4d907521b6c01380db08ca001410f84a50fae079c026c18f002d012e01380db08ca001410f8007002e085c0f38c4e809301243a4807d13e50126025804901f9012e3a4802701b61b6c2328005043e1bec3a08017000e24cc4a6800b031e0632024c0070e82005a023c02701b626344918991130a24f44c48049171a005c3ed80070f7e264c6098a011209010600281f0806f0b2455586eb1a0600b407784b50a25008e34c8009800e005c0008ab509420c84555802102ba09cc348813f052a02fc68a800880430a140188285034e003e013800508de13ac01880410d5e) (ReplayFast.packedGroup 5 0x1e00080131312000c008890509aa00240ae80cd0dbe02ac003800506420a0411f80db08ca2dd409787db037205842ab866700da264400583e902850046190800d002600443ba89848023009c06d800100262624006800f002a05fc63f84a9008226444c38011131e18dc6c240138dc2005c00980fa802f001c6908002801b0c84006800100120742009c007001e0004002821f0012009c01481ac801b0034003800f0002001410f8009004e2dbc0d6400d8012057436e8005043e009c06d86fb000e003c00081ad0e76000c1408a4b0e92002c4c48923131e11940d482a70af6061403f400b804e063a000c001001600342db801d01ea0132000c00d0b6e00040048007001e004c016861b1a520b5a009c8410025005600382808027001410f800b001a16dc00e80db0df6000400780090e76057400185a50026261c0ec801100a9004e00780050012087c005800d0b6e007406d815d00021b740038090801b000400f802280170c84005800d01a22642006c001094200240ae85b700420c82005c003001a1d24003800b126500360048007001e071c014801b05ae2aaa000c00f0012001c00184dd00021e2c009800d1555004e004815d09ba248c007893d054e001c4c9800108de13bc4c88e3b0bc2005c07c898f0076064c038400189ba001410f8321004e036c37d84ef001205740078013127a261c0ec89230002005c3738c63067201042e98991131e18dc36e857b03a5004e26e84ef0012001c00780030dd6003616b87490035002e357828080130c8411880070016006c004800d003a036c001828114721d242908989177213240c7802a8017001410f8009001a007406d86fb079e002c124800700060a0451c81d5014214840098a9f0db603f40654013801a0c840048013059601840194013800e0a04050857b003a003c02080db00060014171810314650026004800b801e0b12004c0150016004c6de80070006001410f8249050202e463f823f173a036c00486fb004a1d245198989019602ac2bd83a9005d0096002821f0df6001c4e380251c2a064436d802f88ca03da00ac00b0026001c34c40139b7a06ec02282cb000e003c30181cb009d002e609800d001e001410f804301e6004c00582c7132224f449180cb049201a400b8321004e036c0238465002a263c2bd81850d8620143cf8b548017001c0078a4b0006001c190800b0e9224ca005c013001e010c0068007000a087c01380db00a61bec2328015005227cc4f5805f001500a63a480028027001c0cd800280130024017890a80131344014400780260c8401a8007002e003c0018005043e009c06d8dbf0012)) (q (ReplayFast.packedGroup 2 0x191c04986750cbe1c1c586825b1451000e16c8001800a087c001800f00120574000800d038e004c49e89890156004403a8905000e261400586ef130d002e06686df1662346c052852b06060c1400c84be800f004c00889050012003c00080ab131224f4006815d00060f24003898709fa346c290830701b5) (ReplayFast.packedGroup 1 0x28003000203fa002c0010889000e00186470e0e2b840028647012619d40138139063e082c102809d0d76164c58d8d60800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2112789 : (runProg 6 (evenMask 217) (s2112789,get4 s2112789 0) p2112789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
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
  intro h58 h64 h96 h112 h117 h122 h123 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2112789 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3791,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u70 Z1086 70),Z4165,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u117 Z1890 117),Z2681⟩,⟨⟨(R u1 Z370 1),Z3945,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1320 u122 122),Z2112,Z2840⟩,⟨⟨Z577,Z4017,Z577,Z577⟩,Z1485,Z2297,(R Z3183 u58 58)⟩,⟨⟨Z856,Z4088,Z856,Z856⟩,Z1720,(R u57 Z2502 57),Z3437⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3866,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1142 71),(R u70 Z1951 70),(R u117 Z2730 117)⟩,⟨⟨Z433,Z3961,Z433,Z433⟩,(R Z1374 u123 123),Z2170,Z2897⟩,⟨⟨Z633,Z4034,Z633,Z633⟩,(R Z1529 u96 96),Z2330,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z898,(R Z4105 u112 112),Z898,Z898⟩,Z1748,Z2568,Z3572⟩⟩,⟨⟨⟨Z164,Z3906,Z164,Z164⟩,(R Z1213 u96 96),(R u71 Z2003 71),Z2771⟩,⟨⟨Z473,Z3980,Z473,Z473⟩,Z1393,(R Z2220 u123 123),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z706 7),Z4052,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1572,(R Z2376 u112 112),(R u64 Z3280 64)⟩,⟨⟨Z945,(R Z4124 u112 112),Z945,Z945⟩,Z1794,Z2620,Z3658⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3923 u112 112),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1258 121),(R u57 Z2070 57),Z2796⟩,⟨⟨Z521,(R Z3999 u112 112),Z521,Z521⟩,Z1451,Z2237,Z3052⟩,⟨⟨(R u1 Z795 1),(R Z4069 u112 112),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u65 Z1673 65),Z2421,Z3351⟩,⟨⟨Z1001,(R Z4143 u112 112),Z1001,Z1001⟩,Z1834,Z2654,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u70 Z1095 70),Z1905,Z2685⟩,⟨⟨(R u65 Z396 65),Z3949,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1345,(R Z2140 u58 58),(R u117 Z2845 117)⟩,⟨⟨Z596,Z4021,Z596,Z596⟩,Z1492,Z2304,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z873,(R Z4092 u96 96),Z873,Z873⟩,Z1725,(R u121 Z2522 121),Z3462⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,(R u71 Z1150 71),(R u7 Z1965 7),(R u117 Z2742 117)⟩,⟨⟨Z442,Z3965,Z442,Z442⟩,Z1378,Z2193,(R Z2909 u128 128)⟩,⟨⟨(R u70 Z664 70),Z4038,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1534,Z2336,(R u64 Z3268 64)⟩,⟨⟨Z907,Z4111,Z907,Z907⟩,Z1754,Z2579,Z3578⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3911,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 Z1223 57),Z2016,(R u117 Z2782 117)⟩,⟨⟨Z480,Z3987,Z480,Z480⟩,Z1405,Z2224,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z721 71),Z4056,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1578,(R Z2381 u112 112),(R u64 Z3284 64)⟩,⟨⟨Z954,Z4129,Z954,Z954⟩,Z1799,(R Z2642 u123 123),Z3707⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3927,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1269,(R u57 Z2080 57),Z2811⟩,⟨⟨Z527,Z4003,Z527,Z527⟩,Z1459,Z2251,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z821 65),Z4074,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1681 65),Z2427,Z3373⟩,⟨⟨(R u117 Z1034 117),Z4147,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1841,Z2658,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3839,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u70 Z1102 70),(R u70 Z1938 70),Z2689⟩,⟨⟨(R u65 Z405 65),(R Z3953 u96 96),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1351,Z2154,Z2850⟩,⟨⟨Z612,Z4025,Z612,Z612⟩,Z1512,Z2317,Z3211⟩,⟨⟨Z884,(R Z4096 u96 96),Z884,Z884⟩,Z1733,(R u121 Z2529 121),Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3883,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1156 71),(R u71 Z1988 71),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z454,Z3971,Z454,Z454⟩,Z1382,Z2197,(R u57 Z2920 57)⟩,⟨⟨(R u70 Z673 70),Z4042,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1539,Z2353,(R u64 Z3272 64)⟩,⟨⟨Z926,(R Z4115 u112 112),Z926,Z926⟩,Z1774,(R Z2591 u122 122),Z3598⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3915,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u57 Z1231 57),Z2038,(R u117 Z2786 117)⟩,⟨⟨Z493,Z3991,Z493,Z493⟩,Z1416,Z2228,(R u57 Z3002 57)⟩,⟨⟨(R u71 Z729 71),Z4061,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1585 u96 96),Z2388,Z3320⟩,⟨⟨Z977,Z4133,Z977,Z977⟩,Z1821,(R Z2646 u123 123),Z3713⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3934,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1294 u58 58),(R u121 Z2096 121),(R Z2830 u53 53)⟩,⟨⟨Z553,Z4009,Z553,Z553⟩,Z1468,Z2259,(R u57 Z3106 57)⟩,⟨⟨(R u65 Z830 65),Z4078,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1693,(R u64 Z2438 64),Z3384⟩,⟨⟨Z1041,Z4152,Z1041,Z1041⟩,Z1849,Z2666,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3858,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1127 7),(R u70 Z1946 70),Z2693⟩,⟨⟨Z421,Z3957,Z421,Z421⟩,(R Z1370 u123 123),(R Z2164 u122 122),Z2863⟩,⟨⟨Z622,Z4030,Z622,Z622⟩,Z1517,(R Z2326 u125 125),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z894,(R Z4101 u96 96),Z894,Z894⟩,Z1743,(R Z2562 u58 58),Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3901,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1181,(R u71 Z1997 71),Z2764⟩,⟨⟨Z466,Z3975,Z466,Z466⟩,Z1388,Z2209,(R u57 Z2924 57)⟩,⟨⟨(R u70 Z679 70),Z4048,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1552,Z2363,(R u64 Z3276 64)⟩,⟨⟨Z933,Z4120,Z933,Z933⟩,Z1780,Z2615,Z3620⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3919,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1251 121),(R Z2061 u112 112),Z2791⟩,⟨⟨Z510,Z3995,Z510,Z510⟩,(R Z1426 u96 96),Z2232,(R u57 Z3012 57)⟩,⟨⟨Z745,Z4065,Z745,Z745⟩,Z1640,Z2396,Z3335⟩,⟨⟨Z991,Z4138,Z991,Z991⟩,Z1827,Z2650,Z3719⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3941,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1309,(R u121 Z2104 121),(R u117 Z2836 117)⟩,⟨⟨Z567,Z4013,Z567,Z567⟩,(R Z1479 u125 125),Z2269,(R u57 Z3118 57)⟩,⟨⟨Z845,(R Z4082 u112 112),Z845,Z845⟩,Z1704,Z2488,Z3412⟩,⟨⟨(R Z1051 u69 69),Z4157,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1875 u5 5) u53 53),Z2676,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3792,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1089 70),Z4166,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u117 Z1892 117),Z2682⟩,⟨⟨(R u1 Z373 1),Z3946,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1321 u122 122),Z2117,Z2841⟩,⟨⟨Z578,Z4018,Z578,Z578⟩,Z1486,Z2298,Z3204⟩,⟨⟨Z858,Z4089,Z858,Z858⟩,Z1721,(R u57 Z2503 57),Z3439⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3868,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1144 71),Z1952,(R u117 Z2733 117)⟩,⟨⟨Z434,Z3962,Z434,Z434⟩,Z1375,Z2181,(R Z2906 u128 128)⟩,⟨⟨(R u6 Z638 6),(R Z4035 u96 96),(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1530 u96 96),Z2332,(R u64 Z3265 64)⟩,⟨⟨Z902,Z4106,Z902,Z902⟩,Z1749,Z2570,Z3574⟩⟩,⟨⟨⟨Z188,Z3907,Z188,Z188⟩,(R Z1214 u96 96),(R u71 Z2004 71),(R Z2777 u53 53)⟩,⟨⟨Z474,Z3982,Z474,Z474⟩,Z1395,(R Z2221 u123 123),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z709,Z4053,Z709,Z709⟩,Z1573,(R Z2377 u112 112),(R u64 Z3281 64)⟩,⟨⟨Z947,Z4125,Z947,Z947⟩,Z1795,Z2627,Z3660⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3924 u112 112),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 Z1260 121),(R u57 Z2074 57),Z2797⟩,⟨⟨Z522,(R Z4000 u112 112),Z522,Z522⟩,Z1455,Z2238,(R Z3076 u58 58)⟩,⟨⟨(R u1 Z800 1),Z4070,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u65 Z1675 65),Z2422,Z3352⟩,⟨⟨Z1002,(R Z4144 u112 112),Z1002,Z1002⟩,Z1836,Z2655,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u70 Z1097 70),(R u6 Z1918 6),Z2686⟩,⟨⟨(R u65 Z399 65),Z3950,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1346,(R Z2141 u58 58),(R u117 Z2846 117)⟩,⟨⟨Z599,Z4022,Z599,Z599⟩,Z1493,Z2306,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z875,(R Z4093 u96 96),Z875,Z875⟩,Z1727,(R u121 Z2523 121),Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3876,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1152 71),(R u7 Z1974 7),(R u117 Z2745 117)⟩,⟨⟨Z450,Z3966,Z450,Z450⟩,Z1379,Z2194,(R Z2910 u128 128)⟩,⟨⟨(R u70 Z667 70),Z4039,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1535,Z2340,(R u64 Z3269 64)⟩,⟨⟨Z913,Z4112,Z913,Z913⟩,Z1760,Z2583,Z3579⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3912,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 Z1225 57),Z2022,(R u117 Z2783 117)⟩,⟨⟨Z481,Z3988,Z481,Z481⟩,Z1410,Z2225,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4057,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1579,Z2382,Z3317⟩,⟨⟨Z973,Z4130,Z973,Z973⟩,Z1803,Z2643,Z3708⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3928,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1291 u58 58),(R u57 Z2081 57),Z2812⟩,⟨⟨Z550,Z4004,Z550,Z550⟩,Z1462,Z2252,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨(R u65 Z824 65),Z4075,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1682 65),(R Z2430 u112 112),Z3375⟩,⟨⟨Z1035,Z4149,Z1035,Z1035⟩,Z1843,Z2659,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3840,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u70 Z1103 70),(R u70 Z1940 70),Z2690⟩,⟨⟨(R u65 Z408 65),(R Z3954 u96 96),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1353,Z2156,Z2857⟩,⟨⟨Z616,Z4026,Z616,Z616⟩,Z1513,Z2320,(R u64 Z3219 64)⟩,⟨⟨Z886,(R Z4098 u96 96),Z886,Z886⟩,Z1736,(R u121 (R u117 Z2531 117) 121),Z3514⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3896,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1163,(R u71 Z1991 71),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z457,Z3972,Z457,Z457⟩,Z1383,Z2198,(R u57 Z2921 57)⟩,⟨⟨(R u70 Z674 70),Z4044,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1540,Z2360,(R u64 Z3273 64)⟩,⟨⟨Z928,Z4116,Z928,Z928⟩,Z1775,(R Z2592 u122 122),Z3610⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3916,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u57 Z1232 57),Z2043,(R u117 Z2787 117)⟩,⟨⟨Z503,Z3992,Z503,Z503⟩,Z1417,Z2229,(R u57 Z3003 57)⟩,⟨⟨(R u71 Z730 71),Z4062,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1589,Z2389,Z3321⟩,⟨⟨Z979,Z4134,Z979,Z979⟩,Z1823,Z2647,Z3715⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3935,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1295 u58 58),(R u121 Z2098 121),(R u117 Z2833 117)⟩,⟨⟨Z556,Z4010,Z556,Z556⟩,(R Z1476 u125 125),Z2263,(R u57 Z3111 57)⟩,⟨⟨(R u65 Z832 65),Z4079,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1695,(R u64 Z2443 64),Z3385⟩,⟨⟨(R u117 Z1043 117),Z4154,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1850,Z2667,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3859,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1129 7),(R u70 Z1947 70),Z2696⟩,⟨⟨Z424,Z3958,Z424,Z424⟩,(R Z1371 u123 123),(R Z2166 u122 122),(R u64 Z2867 64)⟩,⟨⟨Z625,Z4031,Z625,Z625⟩,Z1525,(R Z2327 u125 125),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z895,Z4102,Z895,Z895⟩,Z1744,(R Z2563 u58 58),Z3568⟩⟩,⟨⟨⟨Z141,Z3902,Z141,Z141⟩,Z1196,(R u71 Z1999 71),Z2765⟩,⟨⟨Z468,Z3976,Z468,Z468⟩,Z1389,Z2214,(R u57 Z2925 57)⟩,⟨⟨Z686,Z4049,Z686,Z686⟩,Z1553,Z2365,(R u64 Z3277 64)⟩,⟨⟨Z935,Z4121,Z935,Z935⟩,Z1784,Z2616,Z3652⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3920,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1252 121),(R Z2063 u112 112),Z2792⟩,⟨⟨Z513,Z3996,Z513,Z513⟩,Z1428,Z2234,(R u57 Z3013 57)⟩,⟨⟨Z751,Z4066,Z751,Z751⟩,(R u1 Z1647 1),Z2398,Z3337⟩,⟨⟨Z992,Z4139,Z992,Z992⟩,Z1828,Z2651,Z3721⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3942,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1317 u122 122),(R u121 Z2106 121),Z2837⟩,⟨⟨Z568,Z4014,Z568,Z568⟩,(R Z1480 u125 125),(R Z2270 u112 112),(R u57 Z3124 57)⟩,⟨⟨Z847,Z4083,Z847,Z847⟩,Z1705,(R u57 Z2490 57),Z3432⟩,⟨⟨Z1057,Z4162,Z1057,Z1057⟩,(R u117 Z1881 117),Z2677,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3817,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1091 70),Z4167,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u117 Z1895 117),Z2683⟩,⟨⟨(R u1 Z376 1),Z3947,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1322,Z2126,(R u117 Z2843 117)⟩,⟨⟨Z579,(R Z4019 u96 96),Z579,Z579⟩,Z1487,Z2299,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z860,(R Z4090 u96 96),Z860,Z860⟩,Z1722,(R u121 Z2516 121),Z3441⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3873,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1146 71),Z1958,(R u117 Z2738 117)⟩,⟨⟨Z437,(R Z3963 u112 112),Z437,Z437⟩,Z1376,Z2191,(R Z2907 u128 128)⟩,⟨⟨(R u6 Z650 6),Z4036,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1531 u96 96),Z2333,(R u64 Z3266 64)⟩,⟨⟨Z903,Z4107,Z903,Z903⟩,Z1751,Z2571,Z3575⟩⟩,⟨⟨⟨Z189,Z3908,Z189,Z189⟩,Z1216,Z2005,(R u117 Z2780 117)⟩,⟨⟨Z477,Z3984,Z477,Z477⟩,Z1403,(R Z2222 u123 123),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z717 71),Z4054,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1575,(R Z2378 u112 112),(R u64 Z3282 64)⟩,⟨⟨Z950,Z4126,Z950,Z950⟩,Z1796,Z2639,Z3665⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3925,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 Z1261 121),(R u57 Z2076 57),Z2805⟩,⟨⟨Z525,Z4001,Z525,Z525⟩,Z1456,Z2241,Z3098⟩,⟨⟨(R u1 Z806 1),Z4071,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u65 Z1676 65),Z2424,Z3353⟩,⟨⟨Z1003,(R Z4145 u112 112),Z1003,Z1003⟩,Z1837,Z2656,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3833,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u70 Z1099 70),(R u6 Z1920 6),Z2687⟩,⟨⟨(R u65 Z402 65),Z3951,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1347,(R Z2143 u58 58),(R u117 Z2847 117)⟩,⟨⟨(R Z601 u5 5),Z4023,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1494,Z2311,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z876,(R (R Z4094 u96 96) u112 112),Z876,Z876⟩,Z1730,(R u121 (R u117 Z2525 117) 121),Z3508⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1153 71),(R u7 Z1976 7),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨Z451,Z3967,Z451,Z451⟩,Z1380,Z2195,(R Z2911 u128 128)⟩,⟨⟨(R u70 Z668 70),(R Z4040 u112 112),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1537,Z2341,(R u64 Z3270 64)⟩,⟨⟨Z916,Z4113,Z916,Z916⟩,Z1763,(R Z2588 u122 122),Z3589⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3913 u96 96),(R u70 Z272 70),(R u70 Z272 70)⟩,(R u57 Z1226 57),Z2028,(R u117 Z2784 117)⟩,⟨⟨Z484,(R Z3989 u96 96),Z484,Z484⟩,Z1411,Z2226,(R u57 Z3000 57)⟩,⟨⟨(R u71 Z726 71),Z4059,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1581 u96 96),Z2383,Z3318⟩,⟨⟨Z975,Z4131,Z975,Z975⟩,Z1814,(R Z2644 u123 123),Z3710⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3931,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1292 u58 58),(R u57 Z2083 57),Z2813⟩,⟨⟨Z551,Z4007,Z551,Z551⟩,Z1465,Z2253,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u65 Z826 65),Z4076,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u65 Z1684 65),(R Z2432 u112 112),Z3380⟩,⟨⟨(R u117 Z1037 117),Z4150,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1847,Z2660,Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3841,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1105,(R u70 Z1941 70),Z2691⟩,⟨⟨(R u65 Z409 65),Z3955,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1354,Z2158,Z2859⟩,⟨⟨Z618,Z4028,Z618,Z618⟩,Z1514,(R Z2323 u125 125),Z3237⟩,⟨⟨Z889,(R Z4099 u96 96),Z889,Z889⟩,Z1741,(R u121 (R u117 Z2532 117) 121),Z3515⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3897,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1168,(R u71 Z1993 71),(R (R u117 Z2752 117) u125 125)⟩,⟨⟨Z459,Z3973,Z459,Z459⟩,Z1386,Z2200,(R u57 Z2922 57)⟩,⟨⟨(R u70 Z676 70),Z4046,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1541,Z2361,(R u64 Z3274 64)⟩,⟨⟨Z929,Z4117,Z929,Z929⟩,Z1777,(R Z2593 u122 122),Z3613⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3917,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u121 Z1246 121),Z2049,(R u117 Z2788 117)⟩,⟨⟨Z506,Z3993,Z506,Z506⟩,Z1421,Z2230,(R u57 Z3010 57)⟩,⟨⟨(R u71 Z732 71),Z4063,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1595,Z2394,Z3323⟩,⟨⟨Z982,Z4136,Z982,Z982⟩,Z1824,Z2648,Z3716⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3936,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1296,(R u121 Z2100 121),(R u117 Z2834 117)⟩,⟨⟨Z561,Z4011,Z561,Z561⟩,(R Z1477 u125 125),Z2264,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z835 65),Z4080,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1696,Z2450,Z3386⟩,⟨⟨(R u117 Z1045 117),Z4155,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1851,Z2674,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3861,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u7 Z1130 7),(R u70 Z1949 70),Z2698⟩,⟨⟨Z425,Z3959,Z425,Z425⟩,(R Z1372 u123 123),(R Z2167 u122 122),(R u64 Z2868 64)⟩,⟨⟨(R Z627 u69 69),Z4032,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1526,(R Z2328 u125 125),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z896,Z4103,Z896,Z896⟩,Z1745,(R Z2565 u58 58),Z3569⟩⟩,⟨⟨⟨Z161,Z3904,Z161,Z161⟩,Z1202,(R u71 Z2000 71),Z2766⟩,⟨⟨Z469,Z3977,Z469,Z469⟩,Z1390,(R Z2217 u123 123),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z700 7),(R Z4050 u96 96),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1558,Z2372,(R u64 Z3278 64)⟩,⟨⟨Z937,Z4122,Z937,Z937⟩,Z1786,Z2618,Z3653⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3921,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u121 Z1255 121),Z2064,Z2793⟩,⟨⟨Z516,Z3997,Z516,Z516⟩,Z1434,Z2235,(R u57 Z3014 57)⟩,⟨⟨Z758,Z4067,Z758,Z758⟩,(R u1 Z1659 1),Z2419,Z3339⟩,⟨⟨Z998,(R Z4140 u112 112),Z998,Z998⟩,Z1830,Z2652,Z3722⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3943,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1318 u122 122),(R u121 Z2107 121),Z2838⟩,⟨⟨Z574,Z4015,Z574,Z574⟩,Z1481,(R Z2271 u112 112),Z3158⟩,⟨⟨Z849,Z4084,Z849,Z849⟩,Z1707,(R u57 Z2496 57),Z3433⟩,⟨⟨(R u6 Z1071 6),Z4163,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u117 Z1884 117),Z2678,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3818,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u70 Z1093 70),(R Z1900 u69 69),Z2684⟩,⟨⟨Z391,Z3948,Z391,Z391⟩,Z1344,(R Z2138 u58 58),(R u117 Z2844 117)⟩,⟨⟨Z590,Z4020,Z590,Z590⟩,Z1488,Z2303,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z863,(R Z4091 u96 96),Z863,Z863⟩,Z1724,(R u121 (R u117 Z2519 117) 121),Z3446⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3874,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1148 71),(R u7 Z1962 7),(R u117 Z2739 117)⟩,⟨⟨Z440,(R Z3964 u112 112),Z440,Z440⟩,Z1377,Z2192,Z2908⟩,⟨⟨(R u6 Z651 6),Z4037,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1533 u96 96),Z2335,(R u64 Z3267 64)⟩,⟨⟨Z905,Z4109,Z905,Z905⟩,Z1752,Z2573,Z3577⟩⟩,⟨⟨⟨Z190,Z3910,Z190,Z190⟩,(R u57 Z1220 57),Z2011,(R u117 Z2781 117)⟩,⟨⟨Z478,Z3986,Z478,Z478⟩,Z1404,Z2223,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z720 71),(R Z4055 u112 112),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1576,(R Z2379 u112 112),(R u64 Z3283 64)⟩,⟨⟨Z951,Z4128,Z951,Z951⟩,Z1798,(R Z2641 u123 123),Z3696⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3926,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1263,(R u57 Z2078 57),Z2806⟩,⟨⟨Z526,Z4002,Z526,Z526⟩,Z1457,Z2243,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R u1 Z808 1),Z4073,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u65 Z1679 65),Z2425,Z3372⟩,⟨⟨Z1004,(R Z4146 u112 112),Z1004,Z1004⟩,Z1839,Z2657,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u70 Z1100 70),(R u70 Z1935 70),Z2688⟩,⟨⟨(R u65 Z403 65),Z3952,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1350,Z2150,Z2849⟩,⟨⟨Z607,(R Z4024 u112 112),Z607,Z607⟩,Z1505,Z2313,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z880,(R Z4095 u96 96),Z880,Z880⟩,Z1731,(R u121 Z2528 121),Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1155 71),(R u7 Z1977 7),(R (R u117 Z2748 117) u125 125)⟩,⟨⟨Z453,Z3968,Z453,Z453⟩,Z1381,Z2196,(R u57 Z2919 57)⟩,⟨⟨(R u70 Z670 70),Z4041,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1538,Z2342,(R u64 Z3271 64)⟩,⟨⟨Z924,Z4114,Z924,Z924⟩,Z1773,(R Z2589 u122 122),Z3591⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3914 u96 96),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u57 Z1229 57),Z2035,(R u117 Z2785 117)⟩,⟨⟨Z490,(R Z3990 u96 96),Z490,Z490⟩,Z1415,Z2227,(R u57 Z3001 57)⟩,⟨⟨(R u71 Z727 71),Z4060,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1584 u96 96),Z2385,Z3319⟩,⟨⟨Z976,(R Z4132 u112 112),Z976,Z976⟩,Z1820,(R Z2645 u123 123),Z3712⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3932,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1293 u58 58),(R u121 Z2093 121),Z2823⟩,⟨⟨Z552,Z4008,Z552,Z552⟩,Z1466,Z2257,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨(R u65 Z828 65),(R Z4077 u96 96),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1687,(R Z2433 u112 112),Z3382⟩,⟨⟨(R u117 Z1039 117),Z4151,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1848,Z2663,Z3775⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,(R u7 Z1120 7),(R u70 Z1944 70),Z2692⟩,⟨⟨Z417,Z3956,Z417,Z417⟩,Z1365,Z2161,(R u64 Z2861 64)⟩,⟨⟨Z619,Z4029,Z619,Z619⟩,Z1516,(R Z2325 u125 125),Z3257⟩,⟨⟨Z892,(R Z4100 u96 96),Z892,Z892⟩,Z1742,Z2541,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3898,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1174,(R u71 Z1994 71),Z2753⟩,⟨⟨Z463,Z3974,Z463,Z463⟩,Z1387,Z2201,(R u57 Z2923 57)⟩,⟨⟨(R u70 Z677 70),Z4047,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1547,Z2362,(R u64 Z3275 64)⟩,⟨⟨Z931,Z4119,Z931,Z931⟩,Z1778,Z2594,Z3619⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3918,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1249 121),(R Z2059 u112 112),Z2790⟩,⟨⟨Z507,Z3994,Z507,Z507⟩,(R Z1422 u96 96),Z2231,(R u57 Z3011 57)⟩,⟨⟨Z739,(R Z4064 u96 96),Z739,Z739⟩,Z1608,Z2395,Z3331⟩,⟨⟨Z988,Z4137,Z988,Z988⟩,Z1825,Z2649,Z3718⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3938,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1306,(R u121 Z2102 121),(R u117 Z2835 117)⟩,⟨⟨Z563,Z4012,Z563,Z563⟩,(R Z1478 u125 125),Z2265,(R u57 Z3117 57)⟩,⟨⟨Z840,Z4081,Z840,Z840⟩,Z1701,Z2457,Z3408⟩,⟨⟨(R u117 Z1048 117),Z4156,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1852,Z2675,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3862,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1139 71),(R u70 Z1950 70),(R u117 Z2729 117)⟩,⟨⟨Z431,Z3960,Z431,Z431⟩,(R Z1373 u123 123),(R Z2168 u122 122),Z2889⟩,⟨⟨(R Z628 u69 69),Z4033,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1528 u96 96),Z2329,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z897,Z4104,Z897,Z897⟩,Z1746,(R Z2567 u58 58),Z3570⟩⟩,⟨⟨⟨Z163,Z3905,Z163,Z163⟩,(R Z1210 u96 96),(R u71 Z2002 71),Z2770⟩,⟨⟨Z472,Z3978,Z472,Z472⟩,Z1392,(R Z2219 u123 123),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z703 7),Z4051,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1571,Z2374,(R u64 Z3279 64)⟩,⟨⟨Z939,Z4123,Z939,Z939⟩,Z1789,Z2619,Z3656⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3922,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1257 121),(R u57 Z2067 57),Z2794⟩,⟨⟨Z519,Z3998,Z519,Z519⟩,Z1450,Z2236,(R u57 Z3015 57)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4068,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u65 Z1670 65),Z2420,Z3341⟩,⟨⟨Z1000,(R Z4141 u112 112),Z1000,Z1000⟩,Z1833,Z2653,Z3724⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3944,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1319 u122 122),(R u121 Z2109 121),Z2839⟩,⟨⟨Z575,Z4016,Z575,Z575⟩,Z1482,Z2276,(R u64 Z3172 64)⟩,⟨⟨Z854,Z4086,Z854,Z854⟩,Z1710,(R u57 Z2497 57),Z3436⟩,⟨⟨(R u6 Z1073 6),Z4164,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u117 Z1886 117),Z2679,Z3789⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2112789 ok2112789)
