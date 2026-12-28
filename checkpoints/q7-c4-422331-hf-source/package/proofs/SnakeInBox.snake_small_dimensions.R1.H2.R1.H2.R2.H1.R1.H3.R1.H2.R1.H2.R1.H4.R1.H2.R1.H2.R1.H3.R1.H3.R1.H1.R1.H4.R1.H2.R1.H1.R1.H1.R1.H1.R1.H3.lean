import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3539303) (lf 548869) (lf 548869)) (lf 6789194545579406164104) (lf 55530505183301) (lf 131407411962027)) (node (node (lf 1695903) (lf 1105937) (lf 1695903) (lf 1695903)) (lf 7084346957107568115856) (lf 1495254455284244548) (lf 111225898279995991730552880)) (node (node (lf 7896026205551422750854) (lf 100065759117336) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953443865) (lf 5973385289) (lf 1157563659344281792)) (node (node (lf 106113677893785) (lf 131954281152576) (lf 106113677893785) (lf 106113677893785)) (lf 9298010295745849426076) (lf 1612345848116068390) (lf 3424565))) (node (node (node (lf 1122437) (lf 3424633) (lf 1122437) (lf 1122437)) (lf 7315267629) (lf 8412634141899923931268) (lf 132507057873069)) (node (node (lf 12013707411) (lf 14227767303) (lf 12013707411) (lf 12013707411)) (lf 1387141674337476628) (lf 16040714443) (lf 15168323762)) (node (node (lf 119307817394325) (lf 109962437656616) (lf 119307817394325) (lf 119307817394325)) (lf 136902151184565) (lf 136903762026697) (lf 3211529)) (node (node (lf 88255274378863047984037892) (lf 136353669906516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 12819325103) (lf 66527500755045) (lf 3326271))) (node (node (node (lf 79791760533807327459983364) (lf 1187973) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719399) (lf 7896134315035445444742) (lf 9298240007368015970476)) (node (node (lf 46732801187861) (lf 10200743953) (lf 46732801187861) (lf 46732801187861)) (lf 1499191) (lf 14295916691) (lf 1153058409375531192)) (node (node (lf 102265051635858) (lf 126455917625396) (lf 102265051635858) (lf 102265051635858)) (lf 103916399583387) (lf 1585337443484827680) (lf 3178773)) (node (node (lf 56628003266595) (lf 16913317990) (lf 56628003266595) (lf 56628003266595)) (lf 96718788228420168508112928) (lf 66528037642281) (lf 3408201))) (node (node (node (lf 1286277) (lf 14228168788) (lf 1286277) (lf 1286277)) (lf 8781505959783715651750) (lf 128107668906181) (lf 131407411994799)) (node (node (lf 30238247673875) (lf 1753105) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558581) (lf 121510599237781) (lf 1949886)) (node (node (lf 8117414157133615939732) (lf 12886425664) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472891) (lf 128108474425509) (lf 3178789)) (node (lf 89464347826477860678582308) (lf 13356277955) (lf 136904835899593) (lf 3440993)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342701) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123400) (lf 97926681079912863791333380) (lf 1071986469458690218)) (node (node (lf 139273) (lf 11274616839) (lf 139273) (lf 139273)) (lf 12282405043) (lf 15906480331) (lf 132507192107217)) (node (node (lf 48932092846103) (lf 116558433779736) (lf 48932092846103) (lf 48932092846103)) (lf 106115288719541) (lf 48933972287513) (lf 3219847)) (node (node (lf 864779649611399312) (lf 14362935368) (lf 864779649611399312) (lf 864779649611399312)) (lf 174826644299822) (lf 131407277777095) (lf 3359031))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (lf 11879686315) (lf 1468213065706651654) (lf 139104127639757)) (node (node (lf 14161207443) (lf 15301640199) (lf 14161207443) (lf 14161207443)) (lf 101716973740181) (lf 5436448841) (lf 1693423836756377656)) (node (node (lf 6789122479188201341064) (lf 126455112319016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288604825) (lf 977398781112287384) (lf 3178765)) (node (node (lf 125906229469349) (lf 1917142) (lf 125906229469349) (lf 125906229469349)) (lf 7084410014100092207262) (lf 62129454243913) (lf 3440961))) (node (node (node (lf 7379382255801213173892) (lf 11275378728) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7449468967) (lf 1646665) (lf 62129856897071)) (node (node (lf 99516339626131) (lf 12080021521) (lf 99516339626131) (lf 99516339626131)) (lf 1396149973103861782) (lf 48933972254741) (lf 139104127525053)) (node (node (lf 4093911069) (lf 16912908340) (lf 4093911069) (lf 4093911069)) (lf 855787295844221082) (lf 15772475619) (lf 3277079)) (node (node (lf 100617059377319) (lf 136355548954736) (lf 100617059377319) (lf 100617059377319)) (lf 106115557171377) (lf 136904835916005) (lf 3539273))) (node (node (node (lf 1679517) (lf 15301910628) (lf 1679517) (lf 1679517)) (lf 35737416605737) (lf 8560262142083443769480) (lf 16040911023)) (node (node (lf 100615582834835) (lf 15435874321) (lf 100615582834835) (lf 100615582834835)) (lf 35737953558569) (lf 990910679573217428) (lf 8658034753)) (node (node (lf 10671579287) (lf 15302344804) (lf 10671579287) (lf 10671579287)) (lf 139100906021037) (lf 130307766132901) (lf 3227943)) (node (lf 97318121824421) (lf 13624729795) (lf 136905372803241) (lf 3539297)))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 1597575) (lf 1597575)) (lf 129204361732267) (lf 117111747289283) (lf 1941613)) (node (node (lf 1187977) (lf 12214255623) (lf 1187977) (lf 1187977)) (lf 12282388627) (lf 14832738501) (lf 9445818464107210014896)) (node (node (lf 84628054252196339615170568) (lf 15704719384) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106115288719529) (lf 8120901657) (lf 3350935)) (node (node (lf 29139809902627) (lf 131954818023496) (lf 29139809902627) (lf 29139809902627)) (lf 12953575611) (lf 131407143297191) (lf 3506487))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (lf 11879686309) (lf 127007083520195) (lf 132507057823917)) (node (node (lf 29138736029715) (lf 1916935) (lf 29138736029715) (lf 29138736029715)) (lf 103916265447573) (lf 114912858317001) (lf 141303956185273)) (node (node (lf 7969822190145161576584) (lf 16912810024) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 7084382990303170461848) (lf 139103053717709) (lf 3293453)) (node (node (lf 1026919682631049348) (lf 126459138850916) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 35738356162593) (lf 57731273269289) (lf 3178821))) (node (node (node (lf 630801) (lf 12214902838) (lf 630801) (lf 630801)) (lf 12819243183) (lf 99135164195684672269221896) (lf 16175194347)) (node (node (lf 117108525703317) (lf 1523729) (lf 117108525703317) (lf 117108525703317)) (lf 105015642841239) (lf 1531272257522401300) (lf 1153060608667254972)) (node (node (lf 12684861595) (lf 116560447045686) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 1876069) (lf 3473689)) (node (lf 819750800968704134) (lf 7121298999747529801888) (lf 132506789404873) (lf 3391829))) (node (node (node (lf 148437156888582) (lf 1917061) (lf 148437156888582) (lf 148437156888582)) (lf 91880723694654925561987088) (lf 129206375243971) (lf 62129856946257)) (node (node (lf 118209782161559) (lf 16107044881) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136297) (lf 119311441748119) (lf 17249050817)) (node (node (lf 1318945) (lf 16644522104) (lf 1318945) (lf 1318945)) (lf 139101174472885) (lf 1062977070778040484) (lf 3457321)) (node (lf 128104984289447) (lf 8338874188302428700867) (lf 9150666052579048063144) (lf 3457381)))) (node (node (node (node (lf 73733) (lf 3506545) (lf 73733) (lf 73733)) (lf 128654538801323) (lf 125907840344261) (lf 1639370194458083372)) (node (node (lf 1204243) (lf 12885426183) (lf 1204243) (lf 1204243)) (lf 31339638464533) (lf 14027448523) (lf 9445818463007429755056)) (node (node (lf 119307280507029) (lf 98967321215016) (lf 119307280507029) (lf 119307280507029)) (lf 136901614297257) (lf 119311441764505) (lf 3514795)) (node (node (lf 55528357437477) (lf 125358553464916) (lf 55528357437477) (lf 55528357437477)) (lf 12953575599) (lf 1071984270166769830) (lf 3277117))) (node (node (node (lf 1630343) (lf 1106053) (lf 1630343) (lf 1630343)) (lf 15906218149) (lf 118211393151171) (lf 139104127590573)) (node (node (lf 46732801122323) (lf 16643981319) (lf 46732801122323) (lf 46732801122323)) (lf 846777897163571348) (lf 1080978823360118928) (lf 140754200363192)) (node (node (lf 102814874558611) (lf 109963242962996) (lf 102814874558611) (lf 102814874558611)) (lf 9150449853405299277976) (lf 138553297895580) (lf 3244303)) (node (node (lf 30239724216359) (lf 16913301604) (lf 30239724216359) (lf 30239724216359)) (lf 96718788228421268288241712) (lf 66527500738633) (lf 3227975))) (node (node (node (lf 9887797121271134814212) (lf 12885991488) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 16040452267) (lf 128106595147973) (lf 16175194319)) (node (node (lf 7822122132367603810436) (lf 13422362641) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 828762948696850582) (lf 121510330785989) (lf 17181819070)) (node (node (lf 14832378013) (lf 15704965174) (lf 14832378013) (lf 14832378013)) (lf 1423171020843745308) (lf 13134568226422339960868) (lf 3244321)) (node (lf 1384489) (lf 9445602264933327044768) (lf 128108608430249) (lf 3539285))) (node (node (node (lf 1302663) (lf 16644087928) (lf 1302663) (lf 1302663)) (lf 106114751766697) (lf 1679437) (lf 111225898279995991999184976)) (node (node (lf 118209782210711) (lf 2064401) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023605) (lf 972895731106496662) (lf 141304224751857)) (node (node (lf 4362346521) (lf 14362869824) (lf 4362346521) (lf 4362346521)) (lf 139100905971869) (lf 1892455) (lf 3211569)) (node (lf 128104984289445) (lf 46734412128323) (lf 131407546245347) (lf 3408231))))) (node (node (node (node (node (lf 286739) (lf 3195245) (lf 286739) (lf 286739)) (lf 8560118009301034123428) (lf 55531042054213) (lf 131407411765419)) (node (node (lf 1695919) (lf 1187975) (lf 1695919) (lf 1695919)) (lf 8855234388183685070992) (lf 14027432139) (lf 111225898279994892218925104)) (node (node (lf 1253401) (lf 12483493912) (lf 1253401) (lf 1253401)) (lf 66524816023593) (lf 8120901717) (lf 3162371)) (node (node (lf 725166411895472272) (lf 136352327729216) (lf 725166411895472272) (lf 725166411895472272)) (lf 9298023808193998979228) (lf 131407277777123) (lf 3473717))) (node (node (node (lf 1220741) (lf 3449251) (lf 1220741) (lf 1220741)) (lf 4094009381) (lf 8412670172895966150788) (lf 139104127639781)) (node (node (lf 14161191059) (lf 14228185172) (lf 14161191059) (lf 14161191059)) (lf 1387139475112755220) (lf 16040714439) (lf 2039929)) (node (node (lf 101715094446217) (lf 116559507521576) (lf 101715094446217) (lf 101715094446217)) (lf 101716973658265) (lf 119311307448473) (lf 3227913)) (node (node (lf 88255274414894044026257412) (lf 16913170516) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 12819325087) (lf 57731273498697) (lf 3350935))) (node (node (node (lf 79791760605864921497911300) (lf 10200743941) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 4228259887) (lf 8486430125394151096454) (lf 9298226494919463764140)) (node (node (lf 83417800140907063963435012) (lf 10201735192) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 34638307581975) (lf 14430134467) (lf 141304224653533)) (node (node (lf 102265185853586) (lf 15704948788) (lf 102265185853586) (lf 102265185853586)) (lf 105015911276715) (lf 15504023779) (lf 3162391)) (node (node (lf 56628540137507) (lf 16108044400) (lf 56628540137507) (lf 56628540137507)) (lf 106115691421881) (lf 62129453998121) (lf 3424585))) (node (node (node (lf 1417349) (lf 1753093) (lf 1417349) (lf 1417349)) (lf 1450033) (lf 7969930299079227113608) (lf 16040943823)) (node (node (lf 1252013892092182534) (lf 1753233) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 31339772813353) (lf 119311307415701) (lf 2105473)) (node (node (lf 10805829787) (lf 13423296584) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 130307497681093) (lf 3195173)) (node (lf 89464347826474012186542088) (lf 13624713411) (lf 136904835899561) (lf 3473761)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 8560118009301034107016) (lf 112713432342723) (lf 1071986469458493610)) (node (node (lf 270353) (lf 11275395112) (lf 270353) (lf 270353)) (lf 12550840499) (lf 14027432133) (lf 132507192107185)) (node (node (lf 31338296188937) (lf 14362542104) (lf 31338296188937) (lf 31338296188937)) (lf 101717107974313) (lf 66526426865689) (lf 3227907)) (node (node (lf 2617548835) (lf 125357748158536) (lf 2617548835) (lf 2617548835)) (lf 174826577117230) (lf 131407277777063) (lf 3408183))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (lf 11611234469) (lf 1468229558381068294) (lf 139104127639725)) (node (node (lf 14161240211) (lf 15301927012) (lf 14161240211) (lf 14161240211)) (lf 103915996995749) (lf 7583965261) (lf 1693419987324829752)) (node (node (lf 7969714099905612644488) (lf 15704850472) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136902151184553) (lf 1117012018962530456) (lf 3195149)) (node (node (lf 125906229502117) (lf 16107880560) (lf 125906229502117) (lf 125906229502117)) (lf 1581121) (lf 62129454243881) (lf 3473729))) (node (node (node (lf 7379454313395251101828) (lf 12080021509) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449600047) (lf 44535120453701) (lf 201218144985134)) (node (node (lf 117108525670547) (lf 12080783412) (lf 117108525670547) (lf 117108525670547)) (lf 1396146674501730326) (lf 186922882998340) (lf 140754468831452)) (node (node (lf 4093878293) (lf 12483739702) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 15504007363) (lf 3375385)) (node (node (lf 127005338443943) (lf 16913399920) (lf 127005338443943) (lf 127005338443943)) (lf 141300197728441) (lf 128108608659657) (lf 3440973))) (node (node (node (lf 1679533) (lf 15435874309) (lf 1679533) (lf 1679533)) (lf 62125695672361) (lf 8560262142083443753096) (lf 8855513644349823500462)) (node (node (lf 118207768879251) (lf 15436226662) (lf 118207768879251) (lf 118207768879251)) (lf 35737953558553) (lf 972894631594852500) (lf 8657969217)) (node (node (lf 12819095707) (lf 15436562534) (lf 12819095707) (lf 12819095707)) (lf 139100906021021) (lf 128108474179749) (lf 3375401)) (node (lf 101716168335525) (lf 14161600707) (lf 132506789159081) (lf 3375461)))) (node (node (node (node (lf 1597587) (lf 3441009) (lf 1597587) (lf 1597587)) (lf 129205167038635) (lf 125907840311491) (lf 62129722662989)) (node (node (lf 1319057) (lf 12214919222) (lf 1319057) (lf 1319057)) (lf 12550824083) (lf 15906480325) (lf 8892402629997261095088)) (node (node (lf 84628054252200188107210760) (lf 131951596797976) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106115288719513) (lf 66526426767385) (lf 3416479)) (node (node (lf 55528088969251) (lf 136352864600136) (lf 55528088969251) (lf 55528088969251)) (lf 106115691372719) (lf 1071984270166999238) (lf 3522871))) (node (node (node (lf 1122439) (lf 57349) (lf 1122439) (lf 1122439)) (lf 12685025453) (lf 118211393167559) (lf 139104396091597)) (node (node (lf 46730922074131) (lf 1917063) (lf 46730922074131) (lf 46730922074131)) (lf 101716973625493) (lf 132505178595529) (lf 141303956054201)) (node (node (lf 7969822190145161560200) (lf 100067638165556) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9150449853405433594024) (lf 139103053717661) (lf 3326221)) (node (node (lf 1368103) (lf 15705342052) (lf 1368103) (lf 1368103)) (lf 35738221944865) (lf 66528037642341) (lf 3342661))) (node (node (node (lf 368645) (lf 1523717) (lf 368645) (lf 368645)) (lf 16040468655) (lf 99135754527523827993837576) (lf 16175194343)) (node (node (lf 117110136316053) (lf 1523857) (lf 117110136316053) (lf 117110136316053)) (lf 105015642742935) (lf 186922681532436) (lf 139104060407996)) (node (node (lf 14832345243) (lf 14362787894) (lf 14832345243) (lf 14832345243)) (lf 35738221977645) (lf 59930162274341) (lf 3490073)) (node (lf 1035923583082487942) (lf 9445602264933595545776) (lf 132506789404841) (lf 3424597))) (node (node (node (lf 1302673) (lf 16107044869) (lf 1302673) (lf 1302673)) (lf 91882494649641645491191824) (lf 129206509461699) (lf 62129856946225)) (node (node (lf 100615985488019) (lf 16107315312) (lf 100615985488019) (lf 100615985488019)) (lf 66524279136281) (lf 119311441649815) (lf 17249018097)) (node (node (lf 35736342732825) (lf 2064570) (lf 35736342732825) (lf 35736342732825)) (lf 139101174472877) (lf 1044961022799544484) (lf 3506473)) (node (lf 128105521160359) (lf 1613893) (lf 8855486620552901755048) (lf 3506533)))) (node (node (node (node (lf 172037) (lf 3252619) (lf 172037) (lf 172037)) (lf 1417261) (lf 125908377215173) (lf 132507057873125)) (node (node (lf 1543675923) (lf 12886007872) (lf 1543675923) (lf 1543675923)) (lf 33538661720085) (lf 14027448519) (lf 1859795)) (node (node (lf 119307817394327) (lf 100066832859176) (lf 119307817394327) (lf 119307817394327)) (lf 136901614297241) (lf 136903762043081) (lf 3547567)) (node (node (lf 55528894308389) (lf 126458065109076) (lf 55528894308389) (lf 55528894308389)) (lf 12953575583) (lf 1071983720075411622) (lf 3211583))) (node (node (node (lf 1122313) (lf 139269) (lf 1122313) (lf 1122313)) (lf 15906349229) (lf 127007486173379) (lf 9298240007368016167116)) (node (node (lf 29139004497941) (lf 16644104312) (lf 29139004497941) (lf 29139004497941)) (lf 828761849185206420) (lf 1080978823360086160) (lf 140754200232120)) (node (node (lf 102815008776339) (lf 116560312827956) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559987) (lf 138553297830044) (lf 3260687)) (node (node (lf 56628003282983) (lf 15705358438) (lf 56628003282983) (lf 56628003282983)) (lf 96718788228421268288241696) (lf 66527500738601) (lf 3260743))) (node (node (node (lf 1286289) (lf 13422362629) (lf 1286289) (lf 1286289)) (lf 12819226791) (lf 119311039013063) (lf 16175194287)) (node (node (lf 7822230218758660702340) (lf 13422960712) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 855785096552431766) (lf 121510330785941) (lf 2097342)) (node (node (lf 12684861589) (lf 131953610063926) (lf 12684861589) (lf 12684861589)) (lf 106115557187765) (lf 1603338648727093284) (lf 3277089)) (node (lf 26940786663461) (lf 9445602263833815416992) (lf 136905372803301) (lf 3318163))) (node (node (node (lf 1433735) (lf 2064389) (lf 1433735) (lf 1433735)) (lf 132503030833321) (lf 5436448837) (lf 111225898279995991999184944)) (node (node (lf 6715326495144419672198) (lf 2064529) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 31339638497305) (lf 118761685827734) (lf 141304224751809)) (node (node (lf 10625612834976674545680) (lf 125357211287616) (lf 10625612834976674545680) (lf 10625612834976674545680)) (lf 7084401006900703232156) (lf 61029808136231) (lf 3309873)) (node (lf 101716168319113) (lf 55530505150531) (lf 131407546245323) (lf 3424615))))) (node (node (node (node (node (lf 548883) (lf 3244397) (lf 548883) (lf 548883)) (lf 8560081976655523119240) (lf 55531042086981) (lf 129207851638955)) (node (node (lf 927837191354318982) (lf 10200743943) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855301943827497320592) (lf 13758980293) (lf 132507192107241)) (node (node (lf 18143619768341) (lf 105563317338136) (lf 18143619768341) (lf 18143619768341)) (lf 66524816023577) (lf 5973385241) (lf 3187075)) (node (node (lf 864779649745649808) (lf 16913006656) (lf 864779649745649808) (lf 864779649745649808)) (lf 1564735) (lf 128108608643271) (lf 3506485))) (node (node (node (lf 1351813) (lf 3473785) (lf 1351813) (lf 1351813)) (lf 7315234853) (lf 1630279) (lf 130307900350669)) (node (node (lf 10403111059) (lf 1753095) (lf 10403111059) (lf 10403111059)) (lf 103916265447603) (lf 1071971074416656582) (lf 1693423836756508760)) (node (node (lf 119307280490633) (lf 14362673192) (lf 119307280490633) (lf 119307280490633)) (lf 136901614280873) (lf 136903762026649) (lf 3260681)) (node (node (lf 99517413531813) (lf 15302574180) (lf 99517413531813) (lf 99517413531813)) (lf 12819292335) (lf 57731273498665) (lf 3375425))) (node (node (node (lf 110512261243017) (lf 10201636888) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 8486466157489772093574) (lf 9298240007367613317292)) (node (node (lf 99516071190675) (lf 11274616849) (lf 99516071190675) (lf 99516071190675)) (lf 11437260579666835849238) (lf 14430134419) (lf 141304224653501)) (node (node (lf 1286173) (lf 131953475846196) (lf 1286173) (lf 1286173)) (lf 105015911211163) (lf 15772459235) (lf 3211543)) (node (node (lf 56628540203047) (lf 16644915320) (lf 56628540203047) (lf 56628540203047)) (lf 141300197744829) (lf 66527500509225) (lf 3457353))) (node (node (node (lf 1679493) (lf 1753221) (lf 1679493) (lf 1679493)) (lf 62125695688745) (lf 8560226109437932765320) (lf 16040943791)) (node (node (lf 1252030384766599174) (lf 15301640209) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 31339772813337) (lf 121510330671253) (lf 8658034801)) (node (node (lf 10805829783) (lf 14228602964) (lf 10805829783) (lf 10805829783)) (lf 103916399665309) (lf 125909316706469) (lf 3227941)) (node (lf 89464347826477860678582280) (lf 14161584323) (lf 128108474212521) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3342703) (lf 1597573) (lf 1597573)) (lf 1400875) (lf 117111478853827) (lf 1062978719843958954)) (node (node (lf 401425) (lf 12080021511) (lf 401425) (lf 401425)) (lf 12148170899) (lf 14832771277) (lf 141303419363561)) (node (node (lf 84628054144109948558278664) (lf 125354526933016) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 101717107974297) (lf 8120901705) (lf 3252619)) (node (node (lf 1306066984232058915) (lf 126457259802696) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115691405495) (lf 128108608413863) (lf 3424567))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (lf 12684992683) (lf 113812943986883) (lf 139104396091621)) (node (node (lf 7748434236364146507923) (lf 15435874311) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 99517816152213) (lf 7583965257) (lf 13872528070709319761976)) (node (node (lf 7969822190145161576596) (lf 131952670539816) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184537) (lf 1117012018962432152) (lf 3244301)) (node (node (lf 810742502202318980) (lf 16644751480) (lf 810742502202318980) (lf 810742502202318980)) (lf 35738356260913) (lf 66527500755017) (lf 3522881))) (node (node (node (lf 237585) (lf 12080685108) (lf 237585) (lf 237585)) (lf 11879702699) (lf 40136939708425) (lf 201218077802542)) (node (node (lf 117110136283283) (lf 12214255633) (lf 117110136283283) (lf 117110136283283)) (lf 11437260579666835849238) (lf 1531272257522401300) (lf 140754468831420)) (node (node (lf 1279055281669775380) (lf 105565330604086) (lf 1279055281669775380) (lf 1279055281669775380)) (lf 846779546229620890) (lf 15772442819) (lf 3408153)) (node (node (lf 127005875314855) (lf 16913465464) (lf 127005875314855) (lf 127005875314855)) (lf 141300197728417) (lf 128108608659625) (lf 3211601))) (node (node (node (lf 918828892453732484) (lf 15436128358) (lf 918828892453732484) (lf 918828892453732484)) (lf 62126769446957) (lf 113813212455107) (lf 1974385)) (node (node (lf 100615985504407) (lf 1916945) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023607) (lf 990909030104334484) (lf 17249050873)) (node (node (lf 12819095703) (lf 1917114) (lf 12819095703) (lf 12819095703)) (lf 106115557138605) (lf 130307497435301) (lf 3408169)) (node (lf 92919941079177) (lf 15235342531) (lf 136904835670185) (lf 3391845)))) (node (node (node (node (lf 106662426886276) (lf 3457393) (lf 106662426886276) (lf 106662426886276)) (lf 129205167055019) (lf 125908377182403) (lf 62129722662957)) (node (node (lf 1450129) (lf 1523719) (lf 1450129) (lf 1450129)) (lf 837769598330101906) (lf 15906611405) (lf 9445818464107209818288)) (node (node (lf 84628054252200188107194376) (lf 136349643374616) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 136902151184567) (lf 119311441764553) (lf 3449251)) (node (node (lf 55528894275619) (lf 16913072200) (lf 55528894275619) (lf 55528894275619)) (lf 106115691372703) (lf 1071984270166999206) (lf 3178813))) (node (node (node (lf 1237127) (lf 1105925) (lf 1237127) (lf 1237127)) (lf 15906250925) (lf 127007486189767) (lf 139104396091565)) (node (node (lf 29139004465171) (lf 16107044871) (lf 29139004465171) (lf 29139004465171)) (lf 103915996881045) (lf 132505178579145) (lf 136904835801273)) (node (node (lf 87421711769747) (lf 12483723316) (lf 87421711769747) (lf 87421711769747)) (lf 9150449853405433594008) (lf 138553297895628) (lf 3162383)) (node (node (lf 30239321546787) (lf 131956697071716) (lf 30239321546787) (lf 30239321546787)) (lf 70922862469153) (lf 62129454227529) (lf 3162439))) (node (node (node (lf 368669) (lf 1523845) (lf 368669) (lf 368669)) (lf 11745452199) (lf 99135754527527676485877768) (lf 132507192058063)) (node (node (lf 117110136348821) (lf 12885426193) (lf 117110136348821) (lf 117110136348821)) (lf 855785096552530086) (lf 121510599237843) (lf 17248936127)) (node (node (lf 10805813397) (lf 125356540198966) (lf 10805813397) (lf 10805813397)) (lf 35738221977629) (lf 1603340847951945796) (lf 3522841)) (node (lf 1035927981128999046) (lf 9445602264933595545760) (lf 136904835915977) (lf 3473749))) (node (node (node (lf 1433745) (lf 16107217008) (lf 1433745) (lf 1433745)) (lf 97318524526761) (lf 113263389532354) (lf 62129856716849)) (node (node (lf 118208171532435) (lf 16643981329) (lf 118208171532435) (lf 118208171532435)) (lf 35737953542185) (lf 118761685926086) (lf 17249018049)) (node (node (lf 2214830105) (lf 109964048269376) (lf 2214830105) (lf 2214830105)) (lf 139101174472861) (lf 1062975421309026468) (lf 3522857)) (node (lf 101716705222821) (lf 46734143692867) (lf 9150666052579047833768) (lf 3539301)))) (node (node (node (node (lf 303109) (lf 3375481) (lf 303109) (lf 303109)) (lf 3288703013) (lf 125908377247941) (lf 139104396091627)) (node (node (lf 10134659219) (lf 13422362631) (lf 10134659219) (lf 10134659219)) (lf 11363464596172608667668) (lf 16040730831) (lf 1859763)) (node (node (lf 101715094462601) (lf 12483625000) (lf 101715094462601) (lf 101715094462601)) (lf 106115288703145) (lf 119311441666201) (lf 3383707)) (node (node (lf 55528894341157) (lf 15705210964) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 1908841) (lf 3244351))) (node (node (node (lf 40134926082057) (lf 1187845) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488486564) (lf 127008023044291) (lf 9298240007368016167084)) (node (node (lf 46731190542357) (lf 2064391) (lf 46731190542357) (lf 46731190542357)) (lf 846776247694688404) (lf 14430150867) (lf 136904768684216)) (node (node (lf 86871888846994) (lf 14362771508) (lf 86871888846994) (lf 86871888846994)) (lf 105016045559979) (lf 729169) (lf 3293455)) (node (node (lf 56628540153895) (lf 131956831289446) (lf 56628540153895) (lf 56628540153895)) (lf 96718788228421268288176160) (lf 57731139051561) (lf 3342663))) (node (node (node (lf 1417361) (lf 13422862408) (lf 1417361) (lf 1417361)) (lf 16040452263) (lf 128107668906183) (lf 16040943847)) (node (node (lf 7822230220957683957892) (lf 14227767313) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 855784546461073558) (lf 117112149942421) (lf 17181819070)) (node (node (lf 14832345237) (lf 136351656640566) (lf 14832345237) (lf 14832345237)) (lf 106115557187757) (lf 130307766132963) (lf 3359011)) (node (lf 22542605918217) (lf 1597507) (lf 132506789388489) (lf 3375457))) (node (node (node (lf 1695879) (lf 2064517) (lf 1695879) (lf 1695879)) (lf 132504104607917) (lf 7315529805) (lf 111225344864161882050265136)) (node (node (lf 7895918115861830975622) (lf 92369177608216) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 66524279119913) (lf 118211594469526) (lf 141304224686273)) (node (node (lf 106113677910173) (lf 126456722931776) (lf 106113677910173) (lf 106113677910173)) (lf 9298023808194401697964) (lf 1612349146718330950) (lf 3375413)) (node (lf 128105521160357) (lf 55531042021443) (lf 131407546245291) (lf 3457383))))) (node (node (node (node (node (lf 548899) (lf 3309933) (lf 548899) (lf 548899)) (lf 8560118005452542083208) (lf 97926090784102505085681668) (lf 1071986469458690250)) (node (node (lf 1187857) (lf 10201653272) (lf 1187857) (lf 1187857)) (lf 8855301943827363070096) (lf 14832738507) (lf 141303419363565)) (node (node (lf 48930482233367) (lf 109961363914776) (lf 48930482233367) (lf 48930482233367)) (lf 66524279021593) (lf 66526426865737) (lf 3195139)) (node (node (lf 864779649745617040) (lf 116561655005256) (lf 864779649745617040) (lf 864779649745617040)) (lf 35738356211759) (lf 128108608643239) (lf 3522869))) (node (node (node (lf 1613957) (lf 3506553) (lf 1613957) (lf 1613957)) (lf 7315365933) (lf 56629748359235) (lf 130307900350637)) (node (node (lf 12013723795) (lf 1753223) (lf 12013723795) (lf 12013723795)) (lf 101716973740197) (lf 1712209) (lf 1693423836756508728)) (node (node (lf 119309428007061) (lf 125355600674856) (lf 119309428007061) (lf 119309428007061)) (lf 136901614280857) (lf 136903761928345) (lf 3326217)) (node (node (lf 125905692598437) (lf 15436791910) (lf 125905692598437) (lf 125905692598437)) (lf 12819292319) (lf 66528037642343) (lf 3408193))) (node (node (node (lf 6198790635083801870468) (lf 11274616837) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4228243495) (lf 8486466157489704943750) (lf 1957999)) (node (node (lf 117108257235091) (lf 11275477032) (lf 117108257235091) (lf 117108257235091)) (lf 1396149973103861798) (lf 1744981) (lf 141304224522429)) (node (node (lf 2214830101) (lf 136351522422836) (lf 2214830101) (lf 2214830101)) (lf 855787295844221098) (lf 15369789635) (lf 3227927)) (node (node (lf 88859811120685952419553286) (lf 2064618) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 106115691323553) (lf 132506789404901) (lf 3490121))) (node (node (node (lf 1417373) (lf 15301640197) (lf 1417373) (lf 1417373)) (lf 62126769446959) (lf 8560262138234951729288) (lf 16040911055)) (node (node (lf 87421443301523) (lf 15302008932) (lf 87421443301523) (lf 87421443301523)) (lf 66524279136309) (lf 990910679573217476) (lf 70926621089857)) (node (node (lf 12819112095) (lf 1753274) (lf 12819112095) (lf 12819112095)) (lf 139100906021045) (lf 130307766132933) (lf 3309861)) (node (lf 89464347826477860678565896) (lf 15235326147) (lf 136905372803273) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 125907571876035) (lf 1071985919098699946)) (node (node (lf 663569) (lf 12080701492) (lf 663569) (lf 663569)) (lf 12550856883) (lf 15906513101) (lf 9445818464107210014928)) (node (node (lf 84628054252200188107210772) (lf 126454038577176) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 136901614297269) (lf 5973286937) (lf 3326211)) (node (node (lf 1351717) (lf 15705112648) (lf 1351717) (lf 1351717)) (lf 106115691405471) (lf 131407143526567) (lf 3473719))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (lf 15906218155) (lf 118210990497987) (lf 132507057823949)) (node (node (lf 1220629) (lf 15436144742) (lf 1220629) (lf 1220629)) (lf 103916265447589) (lf 12396716465226405969936) (lf 141303956185305)) (node (node (lf 7969822186296669536392) (lf 136350717116456) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614182553) (lf 1117012018828214424) (lf 3260685)) (node (node (lf 1026915284316102788) (lf 2064598) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 35738356260897) (lf 66527500754985) (lf 3547567))) (node (node (node (lf 368657) (lf 12214255621) (lf 368657) (lf 368657)) (lf 11879702695) (lf 99135754527527676485877828) (lf 132507192090855)) (node (node (lf 99516339658901) (lf 12215001142) (lf 99516339658901) (lf 99516339658901)) (lf 101717107957911) (lf 186922882998292) (lf 140754468700348)) (node (node (lf 10537361557) (lf 109963377180726) (lf 10537361557) (lf 10537361557)) (lf 855786745484361882) (lf 1053968771944571074) (lf 3424537)) (node (lf 127005875364007) (lf 141300197630113) (lf 136905372803303) (lf 3375445))) (node (node (node (lf 385041) (lf 1916933) (lf 385041) (lf 385041)) (lf 62126769446953) (lf 129206509478091) (lf 70926084202605)) (node (node (lf 118208171548823) (lf 1917073) (lf 118208171548823) (lf 118208171548823)) (lf 31339772715033) (lf 990910679573102740) (lf 17249050865)) (node (node (lf 855771900802187414) (lf 16107651184) (lf 855771900802187414) (lf 855771900802187414)) (lf 106115557138589) (lf 1062977070778040516) (lf 3424553)) (node (lf 128104447402149) (lf 14161633475) (lf 9150666052579048063176) (lf 3424613)))) (node (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (lf 102266259734699) (lf 117111747322053) (lf 1639371844329504812)) (node (node (lf 1712273) (lf 1523847) (lf 1712273) (lf 1712273)) (lf 1482805) (lf 8707854109071898132676) (lf 9445818464106941382832)) (node (node (lf 88520954929301) (lf 16912678936) (lf 88520954929301) (lf 88520954929301)) (lf 101717107875993) (lf 136903762043093) (lf 3482023)) (node (node (lf 29140078370853) (lf 14363033684) (lf 29140078370853) (lf 29140078370853)) (lf 12953575607) (lf 1044962122311188646) (lf 3195197))) (node (node (node (lf 1368199) (lf 1089543) (lf 1368199) (lf 1368199)) (lf 12684992677) (lf 127008023060679) (lf 139104127590605)) (node (node (lf 46731190509587) (lf 16107233392) (lf 46731190509587) (lf 46731190509587)) (lf 846777897163571364) (lf 941365585509941392) (lf 140754200363224)) (node (node (lf 102815008792731) (lf 105565196386356) (lf 102815008792731) (lf 102815008792731)) (lf 9150449853405433495704) (lf 121510263619740) (lf 3211535)) (node (node (lf 56627600613411) (lf 136354743648356) (lf 56627600613411) (lf 56627600613411)) (lf 96716463925156082222497824) (lf 62129454227497) (lf 3211591))) (node (node (node (lf 630829) (lf 12885426181) (lf 630829) (lf 630829)) (lf 12819226795) (lf 99135754527527676485861384) (lf 132507192058031)) (node (node (lf 6641530511650192507012) (lf 12886089792) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 855785096552530070) (lf 119311307530389) (lf 2097390)) (node (node (lf 12684894365) (lf 126456051843126) (lf 12684894365) (lf 12684894365)) (lf 1423172670715166748) (lf 1603340847951945764) (lf 3490077)) (node (lf 1035927981531652230) (lf 9445602264933595480224) (lf 136904835915945) (lf 3490133))) (node (node (node (lf 1695889) (lf 16643981317) (lf 1695889) (lf 1695889)) (lf 106114751783081) (lf 128656686547147) (lf 62129722499121)) (node (node (lf 118209782145171) (lf 16644186232) (lf 118209782145171) (lf 118209782145171)) (lf 35737953542169) (lf 118761685926038) (lf 17248952513)) (node (node (lf 4362346525) (lf 116561118134336) (lf 4362346525) (lf 4362346525)) (lf 139100905971885) (lf 1062977070777794724) (lf 3178801)) (node (lf 97318121808009) (lf 55530236715075) (lf 9150666052578913616040) (lf 3359079)))) (node (node (node (node (lf 565253) (lf 3408249) (lf 565253) (lf 565253)) (lf 4094042157) (lf 7822338331541218279556) (lf 132507057873101)) (node (node (lf 10403094675) (lf 13422878792) (lf 10403094675) (lf 10403094675)) (lf 1387141674337476644) (lf 13893198023) (lf 1728691)) (node (node (lf 101715631349909) (lf 105564391079976) (lf 101715631349909) (lf 101715631349909)) (lf 106115288703129) (lf 136903762043033) (lf 3178761)) (node (node (lf 88253503491431971867082756) (lf 131955623329876) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 12819325111) (lf 62129454243941) (lf 3309887))) (node (node (node (lf 79790579942186610048679940) (lf 1089553) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1433647) (lf 127008023109831) (lf 8855504637150434525356)) (node (node (lf 46732801155093) (lf 2064519) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163456660) (lf 14295916739) (lf 1153058409375531192)) (node (node (lf 102265185861787) (lf 125356405981236) (lf 102265185861787) (lf 102265185861787)) (lf 103916399648939) (lf 663585) (lf 3326223)) (node (node (lf 30239724199971) (lf 136354877866086) (lf 30239724199971) (lf 30239724199971)) (lf 96718788228421268019740704) (lf 66528037642313) (lf 3375433))) (node (node (node (lf 1679505) (lf 14227767301) (lf 1679505) (lf 1679505)) (lf 16040583343) (lf 119310502125705) (lf 131407411994831)) (node (node (lf 1237015) (lf 14228267092) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 121510599237829) (lf 17181819070)) (node (node (lf 14832607389) (lf 16912924726) (lf 14832607389) (lf 14832607389)) (lf 106115557187741) (lf 128108474425541) (lf 3391779)) (node (lf 57727649128487) (lf 4765294659) (lf 132506789388457) (lf 3408225))) (node (node (node (lf 1433759) (lf 1187847) (lf 1433759) (lf 1433759)) (lf 132504104607913) (lf 7315497029) (lf 111225898279995991998988336)) (node (node (lf 7896026202252887867526) (lf 98966247473176) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 66524279119897) (lf 1777753) (lf 141303956250817)) (node (node (lf 106113677910169) (lf 15705047104) (lf 106113677910169) (lf 106113677910169)) (lf 9298023808194401697948) (lf 1612349146718330918) (lf 3391797)) (node (lf 128105521225897) (lf 46734412161093) (lf 130307900334251) (lf 3506535))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c00c85bf15991cfe00f8019084a10dc39f885a95870a2c1ad82b6956306f4558473f8b7e114a388c0710e221cfa55ec69d0c1120ee08480df10c620ec16f8b13109e2b5456d8a51958a215a41dcae3003e006c00c8a510a2e146c42f885b09a21f44389874d022a05e441d885694a32b8c00d801914a204540bc8ac310ad294600f801b0e9a1d4438987170fa2294455e4ae38dea215c00f801b003205e408a874d0e261f442688a4710bd2b6e56d851b10b60b7c00f80190602211c35c859d0bd2178c4398867095a2c44576845695b70b7c35d4ad58dda21ea569cafb09992b263e8882f0fbd20ee55487d10fae1c4c38c87851076213c18a8ac5958a214a41dc83b0f821db400f801d0032167456981e308ae211c2568ac895872bcc425801d0036291c42f82a30f0a1c643eb8aa894a31adc2ce84bd09f2109400f80190ee21f14229885b160a2b0c528884e959f0f842214acd895a115a550c30f0d7904265668863021213fc06f8aa110ae1bd458a8af1109e1dfc56d87130eda2b52550c0df10c62b8c435850f10b6042427f8103003a00641d58acf0d6e2c14550859d0bda1784427884710ce0b0c0f18b0316212a8635d86b7160a17b44278aa106612b3e567887a963718bc0364b1986e21b3a58bc82903c61dd638d8774962b0c5435d476f90461dba589c01f003a006c16f82ef05ca0bac423884b10ae1bd457986b90a2e146c2ce85e310be216c4338a7d14912a865688847003a00640de82c70f121c743b58aa103c52c4600f801d0ab52c3e20d856e961b18cc5754b0b872e2a72562c38d15892c260e68594960f0a3c1cf8348960b007c00e80190d761adc18c83150b3a179c2f0884710ae21cc433826f03ce156c581c7ed0ed92c0633386d695ff10dc2c94afd84b6021257dc7d315f3150438a87e095ef0c3c35d4af595de1e9a3cac79506ad2b5627f8ad50d6e2b0e00e80190b3a17b45614af386421aea578c01d00360a8c35d832110952bbe417877e9077007400d883a95a7007c00c859d15a6115c256887294a3146c5284ae389fe2b8c27f84bd09f210dc56a4aed8f821fb641787ec95d718d40364ae9822a2b9e4138ae58fce1d4a571c85f0a122b7c42d4ae18bce1ada56fc43709f52b763c488310f49294652886b695b713fc35b8a5115ab143c42d4a518366294456a4ad98e2a208256bc82110461ea2569c5cf0bd22b4c4354ad590d617b4569c1bd108d2b462f68a70959f1bb4566c51110ed2b2e147836106912b262f48872958f0d9c1a44ac5851e0b5a561c1e3108d2b064128a2d0afd2afe20e806c957b134442f4abb8e2e1dc255cc6530d212ade1c88852956b18e40364ab38bae0cac35c4ab18b5e2a6a557c5310d952ab628b86bc9557145c35d4aa9803e006c2684aa786421ae2552c517154712f427c4aa18b3a16ac2d8887310b61bcc54fc51b0d6d27fe1c889fe953b0a2418482d69537007400c8a9983c61aac530ca610ee12a5e52b885a94d316845344a9584fe0f6a549c83d106a13f421f8591010a0e6c36f4a918e26207c3544a8f8e361e1a546c6530dad2a2e316869886e70dcc0364a89903e2a1e417877f05452a16144830b05b12a0e38c87d695031bec35d4a7f884a13e253ec4d114f71fc440b87d494f30a8c3eb8a778fce1e1253ac7c114e720bc3e84a71864a1af2537ca210f0529b62be8a6b949a2072534c01f003a156c51986aa94cf2084532c8231025298e3e28a61902e209252fc29100291da640d876890771ae419082a3109520ce37886ca8f7310dc52b470d883611aa029c5c90d6d000641d801f0032000441980710e6a1ce4382870d00a61ee4356842b104e114c3e3c7190f8d297631186cc94b710dc2cb4a5990361ee252bc4bd0a2a13e252ac6530d2d294e518877e876b0dc41ed427385120c3c16c40538eee014c41d83b50dca09ca528c4370baa146c2cb869b09f1293e17181bd054616043be8a4d90621fda525c49100d92926201855a9473121c51c4a47897a145c27b4a458ae615c4249841e9483128c5204a438cd2128c0424a4184be021251fc6f30dad28f6170859f04de06f40cd857f147707843fb88310ed528e624486ca94270e8c5094a378cb228d637786d694671fb4518c82f103d28be3c78a2d902e1ff2515c1c3038a27ee4fd800894530a7c0c78574944f029c3504a2587461b82511c0af0545288638b87f0943f06f41634a1d8a921a8250dc6470dc128662ba856f0bc606b2505c009033a282a50bc36b14012856149801494270e840424a118dda1b6a39bc7370e570164384c7090e551c0e3818008941f153400a4a0d8012282e02c870310561ca2504c2c7140f2074502c8310f11280e2d98556940318ac314806c93ff0a2c1ad834893fb1a744f649fb80e21c1c416873693f31cdc03849f787ce0f8c30349f5862e04c24f9c4c3098a00524f8c5a70d4d27be21b84f493db07342cb49eb887a13d24f4c5b30d4d279e14682ad002a105427549e58b4e1a924f1c9410b4e25124ebc9d713a9276e17c894c93af275c4ed81a913c325344efc303123527764cd85a7133d276e4eb82f105da06a448f49d98a1a26224ebc2df056e27564e9894d05f224ca4e9c2e705da24da4e8c9d1136e26fc2cf89c893a327444d885a7136927462d085b31379273e4d68503132d) (ReplayFast.packedGroup 6 0x2db447385dd15152fee35184ff11b614b45fa8be50d592fe62e286ac97872f0c2ce86a497ef0bfc3544bed97da234a57ccbf50dc61bbc37886ad11e6235c41084ad02f22be25f2cbe517aa233c5f988d697eb16742d685bf11d629544794bf38de21e5a5f6cbed088b111436d4bed91c60e7c467839111ae0e1406f84ff0a32145c46188f705d61ba450ac2c9140e1aa23f2c8270a821e263f387e48e3b233c1768385142a207438e878917a2238c5f884f697a312f44714a158d4e27c42df88eb11c6236c38ac4bd13dd111622287138dda23ea222c4450c031bbc47d444597da01d402e86e1088a0d1c1a48b910c021a82222c8f70516232c14788cf05ce0a4c4418841142a1a7c34e86e10c8e23cc5f686e300ee01d4039805f00ba016c47d86f10d86235c29b813d06960864301865d11d6075c4f8881d103e208438e87130e2a1fdc3bf87e117e610541f885750ade063c0d682a30bca02bc46d844509d61434256851917a215025f9c8f711e623ac2d380950122017442081b10afe15f40de8425118e0fc4102840d0bdd2fc606f82c897df15bc2c483f097db1b1c47d46018c0208625f5c09301220c9c2928be297d31bd404a8093072e0c541ec480f9062203a5f3c28b06912f96049809105be0b9c17988cb118614645f1c0d302652f86049809101e22f7e18d8130969b025404986f116992f7621084ea90af0b7c37683150786233c36681bd0c222f6442b8bcc97b70d4430886cc979f02bc5e74bd7870a2f5c33d4bd98f121fdc163857f070a2f5e32386d897ab024c04882df05da0c1446788c301e214640984bd38666034c19b4bd182f2230a5e7c3f309d52f360cd85569797066c2ad4bc98c020d3a5e3c51f15392f1628186a49787025c04a86970d861a4a5e0c5cf0d2d2efe03a805d0a9a183c350828f042d2ef604b8091086e175428d84689777146c35e4bb98a0627925dbc0bf05452ed62ce85ed118e2ece0de857e8f1b208c3c64bb190461fea5d7c19b053e29bc5244bad81260244078831302612eae28580bf169e1aaa5d4c5490c0d2e9e04a809305be0bb41da88d6974b02bc2694ba380ba21040d64ba187da0f9c2324b9f812e024403b888300be2104223842308c92e765c388ee9737024c04882df060a04c44614b998d2e1a64329862d11d616844734b97969e1aa25cac59d0b92176c47588f3037a2e4e13781e4972301cc02d8b8f815604f25c6c073110602a407e4b8b80b6210405180dc97131aec1e1807500e60d9c57b83a8970f025c04a86510c3a1a525c2c3250642231c46b86eb170709bc33d4b818806132a3bec8310ef92dfe19286b896fb2c4c2ab4b7b9466155a5bcc6ef0d992dde37786ca8f5b153c350471b8e361eb2566c40315992dd61878289056d2dce3758b71895a19e25b7c6eb095a1a0a5b6c5a10d491006200855496d7024c04880731106034c15d8129051a0a240804b69851a00525b3c05b10820adc15f828d01b11d2e3c488310e952d9643f883d010e02cc05e8a0c94cb29943a74b6382e602ec0874707905a1c1a5b0c17907811cde39b807096bf088c10e83c096a7025404982f905ce2d4c46b4b5d90fe20f404380e114552d6e308855694ab025c04a86ef14a91ca6394805896b308144634b5787220f5a5aac0bf099d29f62dc84030aa91c1653e85548e071c143814b53969a233a5a7cb4f104d2d462d988f2969f2a0c2674b4d872e0f625a5c403169315545a3ca7b09952d1635083ef16790dfe1f1848508450df61bf806706f92abe37e8b4306e618cc5574b438d9e1b342998b0c9683029c07d437386ea0dca59fc31105a92cf651c847496771b5c36d839b14812ce6248841e966f170c2da8926966b195c34b4b339666196432980851116229c457851b0b62227a599c8c711c6146c46d85c30b6223cc32988ea9663017402f80970c861a62597c86d10d22cb62a1857296570bec01e811496532ca44c685bd12512ca62d185a512412c9e32c84b30d2d2c961b882b8964710d42c94af195e2212a42dc85b0efd2a8e28c8aa2946328c435547718ba2165238bc7710e2e2c8641286a6963f1a94534881e95d7056424a8aea9523134454887d0963b103c2b94b1394661a92582c3850db52bee13c820a95e72b6435247c5902e1f12578c01d00360a8a571c01d00362a243544adb8c2215ba56aca890d4d2ade0d982c6956329cc40f4a9d864e1aea54dc3270d712a5e06f8a4694d329cc2664a518ca228fa42dc82f0ed9215e41887ea908f09bc0f3483b9622219a3cbc3970db51d4e0d485df0ae11cfe4168796821315143504001907621dc06f800105be0bcc1828a51109d000641d88770212216c42b8ab700021aa438cc6e30db5000606f8109107621dc42d8857156e007400d881f0e261dfc151884b153a213c42d885700021aa43718ab70db50006431885b10ae040c00f801d0036006440f8825104e1c4c38b87190efe1f443e287530546134408a884b10be211c43580010e7e1bdc4394847956229a44238867063a06a4561885290b7216c549c6e90d51216e00d8019104e1c643a981790229000643184bd0f8a05c441e8835002e21ac39f88730f72216c0008049108e0c7413f85d307b208241cc8a9280031dc400e80190b8a2a6c0f381b900011cfe562873f152d2a5618e8a94958b)) (q (ReplayFast.packedGroup 6 0x9c2754ae18a022e023f8c51b15c11f5e3eb815f0de62e7451f86590cb619443f8806b1166021436d816d148e14da552c0350072226c44f8aa511151fc63eb815f0fe228fc14b8b3306f52ebe2ed857696671bcc5ce86590cb60d4436d8bf307860e6c35d86b9010a2ccc28b85db113e224c44588a311560b8c5d747d78de62e7451f8b770c5a1a1435c86b705be147c3eb47f18de62e7451f8659052e17a435c86b705be0cac197851b185e30cc364862d0faf1a8c61084ff0ca2308c4d9865306a2100c3f8890f017e1f5c2654c338d961a640af823306f530be3448c2e954b0bd45d78aa5114530c625e851709d130be25b8c2b891a1b2a5cec6f31739309e50986da97b30e9c36d47f18dde2ddc34286b905be1adc345861106a2308c2d18403175e15543f587f11062205c3c182a1053e02fc0c78887108a23f40248319040a24040d98bd8984713fc1a88907017e1e1e15087870f5e1f642674c218ca6196432d8c21184e2ddc6118c2b0d0a1adc28b8865161a0dac4b34c2d833630945e64c2b917626b404284bd09d213b403c8515159e1b6c614c16d09f9309e328899c9043208427e47fb80261fea581cb0303c51cd64158734984b29bc14f4c238046056c5864c218dde1bcc4e64c1f8ca623ca60ec6e10dae0e443804ba78de20b7c5d38b4d119d306e2658a7b0ab530661cf82dc982f28bc1634c1194ea132a5f2c6ed0dad2f76137868296d3167c2aa4af99082220c5b448238a422be23e9c8230fa52ed632e86d697130a3c35047ef90461fba3a7c8230e9d297e37a86ba8f87208c3e147158a2a1c523c9c7af0f25283e21280df09f91ff646180f1119d1df6420888314bd1c762a184d489b3004c21e80fb09f9135614486a085a302941a4405380b6017c29b88e309aa014c420888300be12f427a84f705a223ac38a843d08421362168c4d500a6239c47d877d11ee215c47984bd09ea109427b8be50b661b94420888313e2209440b87fd0afa191c37086d711de1bc446b871d05a203dc50786a0970b1bbc54648578c022e7447d48218886004c1f687fb852a1a823c0c36707511df647d805311ce135402e805b0e261b6c35d86b70dae0b7c2ce87810ca617a434288eb118e1b341a883c317120dec465839f0336233c0de829f0efa2f623c0c6b70b3a1b5c35d86db11ce23cc60088eb0f021bac46b83b50656232c42b88c68f0301d403b86d70db61aec35b8c010cd623ac479864705be0e1402e805b1082017c5c286110d9a20841a883c317121a6c2a688d706f6232c608839f0f52233c41187810ff60a845da80af17b92e1647588f30d6e167435d88e7182e17b44638c191046204c33d8b8504de232c42b88d6983317b4463859d0fde1fec5e688cb15ee2ed44674c1791e6167446d85f3095a0cac197867911ae230c40a81790a1e205c3f1854098230b7c1dd83b902f209bc461832f118d014e02988fa97eb17242ca4bd58a261ab257cc5e10e19014e5fa80530dde23ca029c05311b6135404b809100b62104441805f0a6e106c23188e3083612f421784f709b313ac04e801480a7136447b8bf50dc6014c26a805b00be1bc429b88d70a1a238c25e8bd50dc213dc57c88c301e21c725fac0530dad1c3604b80910e19136602984d911dd2e8e40b8814968b12b422744d980ea0174420807700be188c2a286090c0e11d41f183ef042e2864085c28b0d41014e26a8c111746042c47b84d900a6208602e805b00ee1bb436686bb0db60f0c5c4837b067a0cec5a2860c80a701d403b866b0dda014a26cc07500ee1b0c31180530cd5042e6088ba311e6191c26a8097012201d402d807700be136430886230cd614dc085882111b6172c23548218dca2fd428684ad0cf2204c41188210d5a2f94471410b8dca024c04883f30836139446d8bf50a1a12b433c8813102a208c40b87c310421f8c22b86ad0a82042c60ac2df0266230a5d1c07500ee15142a1866a956316fc28389e78d4a2ac4265477f86c2234a26cc4d500be016c29b877f11d613642b78589181a238a26cc4d500be016c29b88411106105426c86a111c613dc05380148eff016c02f853700ee30442bc88f30b4e135444189e70efe2b3c26c84f511c51dfe5d188f30dca1a8c2b785750bea063c0d488cb0d4a207c41788e30efe12f45f28a23944613aa4f3c097012201744208883083615bc2ba84630bca06b460a83eb13ce1a8260ac841110601dc2238015097a304e14686a097472104441850d11c6236c25e841b0d4215bc2ba89e70bca2e8a608c65111dd303e3168097012a1be42ed8698981b12f427a4c0b8c4623ba53bc543035217342b947d78fae29dc1504c0986ce234a518c4cb14621f421dac09501260c841da4c07919e1b6c602c39f11a5300e2e6856e974f0b7c5a98ba71195300632e88ee8e731ce40384bff8b8e15ba5fec0af01be04a236fc3970dbd135602d805f0a6e14ec26a8bed8a32238a26acbed09aa23dc5fdc51711c5135626a86e30dd2235c54586da978718b45bc4b99812e02542ce8b9889ab230c26a88f317862fec28a88e2978713fc410882311c61f8428a88db17ca12b457c85410db605e446b8a8b8722234a26ac4d50dde2a2c41288170ffa238c28a88db09fa1b5c5fa84250c8e194c2be88ea95171bbc27f8097012a2fec5e1865311d6) (ReplayFast.packedGroup 6 0x8402440418112010201fc089007d010e0448042808300ac020403f805600fa021c02b0085021641c808480230044042400f801e021200ac8b7002920d645380149063228c00a482f91360052416c893002920ae45f8014903722ec00a480b91660052401c89f00291f9e44780148fb7221c00a47cb915e00523ddc8ab00291ebe44580148f47225c00a47a1910600523b2c881002901ee03d801480f301e400a40398072005201bc037002900ce0198014805300a400a4763906a005203ec07d002900d601a801480b31e8c02c40098f4600223afc7a30f411c9e3d1872680e31f6c038472f90161cba387c80b0e1d1d7640587ba8e4b202c392470b90361c2a3abc81b0ec91d1e40d87468e47206c3914755905a200a3a1c82d0ec51cf64158742831b20bc0c6473390621cca39dc7af0ea905363f3814c89031f2c240418d8ebe0632399c75d031905363ab814c80e31cf4038472f8e7601c202cc73300b11cb639680588e1f1cbc02c40098e1e0022385c70b00112d2e2d18b4a97df152c5f74b9585d22e52515c02f14552bae0498aea97570bfc5d544d98022136259dc039167531162a28c4497731b945dc4b6385ee2d8a598c095166120861898820958f0a2c5634bcd8b4a2f325ccc6ef17312d4e16f8b5295c70b9c5714ac58a1a2b12521c0391485038e01680e282f7022c0bd4271811a09c20d1c01d0345067e00e819e834300740d040e5805a03920e3c02f038d10a60188428885700c42154409803e1022203c01f080d010600c8040807f006401f44af811e12ba021c0190085030e00d80c2836308ac0d84c358df630d21dac6fb07690a9604b82a497c3147c5f04acf80722b3a5c3c6ef170d2ce60138b38968300d45a044bb812e12ea223c039088d110601c8440888700e4221404b8066012a25bc097096d12e604b84b881af008c06b40db8046036a06cc02301b1037601180dc850702541414281812a0a02143c095050d061e0498186808f00cc023418981260622024c0330091060e0498182948300e452040fb806a03ea07ec03501f903fe01a80fe83a300dc0e84101806a040220fc027083d0a1604a8284830b024c0c241d5806e07520ebc03703ad074e01b81d28847009c2114421804e108262fc025036106be01281ae835b00940d6437f804e0dfa62ec5e30d79316e0bc82f707753166035838298af01140984c558962118a629c61d0d993146348849d0d31313e0f68464989b01140994c4b836610942cb4c498656203a623c4190aed31163128607090a15ba621c0b1021d2bae3668aeb0d9d310630f862100d930fe10983468e6b1cd40384c3d845e086261dc24b04920b1a398c0590fb61cc240bc691091e1a5a40ac815102e1f8a3bcc0df05951c1e38380088e1309c402c87090ef12af655e83469873090c12082c6986b0d843664c33808a04a2617c219068d309e26184f49843070c2bf46bf8bda146c35f42d185260b4260bc42f09e92b9e5738112901f178c35c47f7901e1fda5d7c47307e12c6e20c856e8c7b184434146318c622c6a31dc63b00d618f23dac82b0f692e760e682d4971f16dc5c14b4980d2019c31f439d851e1a841a3834d073a2e3a594c6a915db294c14f43cb8a6614c403641fb83fa07ec23543c587960f1416a4aa580d201ac1bd4a758de61ada522c5a10d4e284e535858093e70aec15b815b01b120861ca80ed05ad1fc652287d7804e15ca152c48f096d07d60fa82a5006a00dc03c807b111e09cc3eb878116f21874459478186e21e023ebc2a50de61b6432888b28d0b17a45bf42a58de61b6c37982a50cb61b5a152cb9d146e2e1437987f1010a0e6c1d3816d0dae294461782a50986110c27d851f0d0a1f5c2ed89b28faf1bcc0fa87d7173a294435c8331169229d23ebc5e90d720c9442689f28d0b1bcc52881f50d0a17a435c832512851a1651b8b9d010a2e140b686f30fe20a94261844309f6147c27f8a47074e0e6c5098965173a1bcc3f88b85146e1b5c52887d70d3e30bc410868516f2057c29b806513e5208659486f30d720cc44108a7596f21a641bb828090431b24319853702ba0af40c78c1b0806263a3ebc6f316ee1b3c34286b906620de44388b0c854b1bcc36b864702da291c52883a707362e7451b8a13070a2e143f8882109ee13f427f851f084a2b3c22183ed0d422a945bc82ab054a2ebc35c859d0bd226cc576892b182e308453a89770fae2542610c975129e1f5e18087d6982f240448282e90fad1f4641787d109952bb64cd898d121e24a453ac403007a132c53a8452954b191c308862d0d0a1ae416f832513662ca44958aed0fae266c4c68aa5121d2bb64a8894f12022a96201803d0aaa2bb422947d7837a305c2be41f5852e2e1437987f114a22a946108011107222ac2ed862d0d721adc3658b790a2e057c59c87d706d214dc5d7848d035a07d434c4c218de61b6c5c28a51154a28dc37987f1173a284c3eb8b79169318b44d94afd806e2bf2552ca370de61fc45ce8b490a2e1adc6108c330b3a17a41a88361154a309a5a4ca370de61fc45ce8b490c222de461a87d6969328dc3798b9d186a2d2261bc65b07421b6261ac8b3184d2d2637987f1186613fc4b28b4912c6168c4b54b499692100c4b14c338de61fc43eb8b790d6e308e34286d6984312f45a18b338046))) (q (q (ReplayFast.packedGroup 6 0x368e5bd86a6985b00340058da3105630b436d4dc782da04a2616c6d7146e196c04283a3074e30b26e2cb050775370e0b881289b83196c32c80849b7f165c32b81d09b7b01840118021026604bc6ddc0ef030933c60cd8cf1054536e60318021004a36de103820b049e0a126dac51f1b670cbc35d4db1833629226d7c26f03c136b61378dab837a07826d4cb410102110a6d3c023004234126ccc00d001636644154da5909a368e14588549b43066c2db826f1ae61ea41dc4d999b3221526cfc133025e05940c24d2788ce349c2354d9d905a0a244264d9b8806066c60d4d998dda1b6c5f2825f0746365e042866310e136562f686bc9b2710141fe8a0c9b2309bc3d74d8f8cbe31ca6c6c84d1b170a2c3d14d8980160dc41b082949b0f189c312806c8c8701a403386429b0b0fac24d84469b070ddc1bc806c94971b34365837706f2292a6c0c3e1088d35fe0a9834c9afb0d24116834e9af719e453386a6987b2f9c1a68257187935e60d485709aef09bc2e086809aeb358c39a4d738fde155a6b8c30f061a22da6b7c39f068d282e0ca8a0a9973152465c4d6d861e0b526b5c0310e6d35a633386e09acf05a407d4d658a96202a6b1c2c9048e0b2a058c0b105412afe27484eb02be2afa6b0c5e51abf01142334c738d3a31ca6aec5bb0d4d356e00880349ab3193c2ca4d578046009c2774bff883a2ffa6aac08f0112115c46c4a5394a60a826a9c5b3124d32d61898cb488b311641f084209aa30fa424f84409a9f2e8c33c4d4d805600bc454819b03c5352e047808d0d012ad631b8ab49a9333840cd88e49a8f15143118025004e15d26a2c4bd09d134762a18d1c9a870c040bc83be8eb7152431185cb0eb618226a0c3e3090a1082688c5cb1a2134fe391872c9a7b12ac23f86789a77106c69b4d39815e13b269bc4bd0a2a139a69ac09b01c534ce2a185f49a6314642744d2f84860792447c527111d34b62b885750bc2107a695c41b09d534a60478c78912f149c44b4bdf81e2147c5ef49ef8a3627ba693c49b0971349621283f09a470d441504d218aea220c306475b910615c2397c17b0e5e1d6a68fc14f013e035a647c0310056323c44e4d1d8b962bfa68dc6230da5346621284549a2f188c2ba4d1582f20eea689c8cb001e00443f34d118a862c3a687c4bd09d534360ac81329a1716942ad4ae395c6213a000c01b003200040884d099132228464488849a0f106c2bb4d0581e204ba681c41b09cd340620a84e699ff294c3544cfd8172133a67dc17911fd33e6201845299ef174457f4cf58806279a679c1990a061cd44fc8b97017a02cc3948cd90e0d33c63c28a830a0a2e02677c5450ae133b639a87390e1633643944ceb8eda0782674c0c101721ca439687030e4606dc02081e2999b149c6664ce78a3e3242672c0f10a3a10dc27c4ce3887e3312670c089011a079a66fc2450492078266ec5030d52207c5398cdc899b1cd439484050999337639a87390e5233643858cdb81722e5a66cc3f9099532161648c3b190a038a66bc8cf19ab230c669cbe111c533462018558991b146c6464ccf88061332666c5e10d6d332e2938c8c999319ec33c826518f12bd605f8c5b15ea0a82663c0c105413316008800f006d330e2a286270ae9330601e8456997f150c2e38570997b184c2558678997728043664cb98c9e164a65bc0bf14f232ca65ac0f1025932ce2828b549963185c02c8808995f145c35b4cad91d222b439b4bcf8fda2bbc2ad8bcf054532ae25e8519195303c427b4ca78a32139a652c5730ade08e40d64ca381e20b5a650c26f110d2cf63118b3d07961b2a64fc9c3095a263a59ec6390a8a1b3411b822d0aea1824306841509422cf264ec3f3031e2cb264dc15f0a6d32662a185c90b25325e34e82d6992b173c35c4c938a4a324618d86ba991314946444c8f895a1152646c5d50d6d322e64385330a6228041b986cc99130cb435d4c878d961b3c1ba8a00990b1d1c39c4c8382f61c3c3ad4c81880a132a63fcc7f06060be448c4c7f923e0bf449b4c7d98fa0bc417e893298fb2464173891a98f708443054c7989561cda63bc0d506de0ae263acc7512360c1c4804c7585e60bc447e4c738c1e222c10b4c71807200d427c47d7804a1f5a637c02500460aea636c4bf0a9a1a82635cc6b0a1a14444834c6b922a143c4c94c69881a118a45bc8b71359319e2a5859298cb16dc2e089b698c706bc15f404b8122012a630cc6112360bac47e4c6186020ba44804c2d80160a5256ec4eb02ba139a565c28d09821a8245fc0f705ad22ee1148608916f144448548ab87c6104445548a3851a228a459c02500460afa457c039006e166a455c60711161912453c5c10d4d228e066889f85760ae411b81ae9137108427348978baa1af2449c521111f178435e488b8c0e08bc307488782f20c041e04883845606b2440cadd077121f60cc8556902b205434148398b4a30b226cc4c309b1005643a8014906b219441a483190c220c2417c859105d20b6428882c905721f4415481b90f2206a405c8711015200e42e88028fcf21343f347db908a1f6a3e5c86d0f951eee43487ba8f5f21243d747a390aa1e8a1c6c38d1595021642080848f4321043d04765907e1d92019c021006500a641b80288ec7005c3b141b1804a06c2025c0210095011e01080468093) (ReplayFast.packedGroup 6 0x15f26abc1071bca21140778021004604ac0b38d8d0db61b840b1807f10b2214417082970f522b6442a87498dc61f5c0318061001a002c1a7834904320e0c328865d0dda00543a487ca9a1f363442c885105c21f5c006800b07760d446f74b2f8a32343a3aec5d30b291d264f8881a83bf1bac374887503ea21e2083cd8d10b2041c37186eb0dae370443a41079bca21146e5842b1b1a01840c28065020e0d446f881df10f21bb46f141df9b1a21641aa83531bca2114215886110a20b8414b802300421a8c28186a9103a281416482c701be04ac094851d066621740ec81de8e4b34fc01f41df8a061aa441287c5103e29cc66d81de885714646cb41df907e20dc00b80e30e8a1d2439587250eba12a41ff8cd9007e1c1c22881c30855041e4288dcb1b1a01840c28de5108a21641708837001a005c0058107070a0e1c6f08df10db61b8440d86c70dde191c6d280150f962cbc4f8881f104a2bbc5d18a2d053e30840ef8d5710c2331c3a1867b0d0208946944743907e20dc00b826d19b9077e4f884ff0a3a21742568d9c820f379442288511b1a216417080230042003400581df0592037c09584ff0a3e206c35488290e36041a0efc859001a002c3c687930f5220a41dc81df10361aa427f85031b2e20c20efc859001a002c28f81f51b7a00541978d90820f363442c885105c20eec1dc8de5108a0a5c0118021001a002c06f8107025604a428f851d0a320ccc40d885d10c207643548cdb103e20740718aef140a1d1414f82c70e8608740c581df19ea06826d2c6671b4937c63eb8063001a002c1c287a3068e37c43704df984aa18226fbc2150c1d37d610a83a1069d331e1aa8cc683bf098c0d98021004a16740ef8205109137ce0b8812a9be309640428663043137be1a487a29bdb05940804deb8bae1af26f4c3a30db53796006800b1bca206c42882971b1a040c19a885905c2008401285110dd205e45fb881d1052281438d882b1bd20b1c1df81b304c608043d7826f037a21d45c2886c9bd3002c006882b1bca206c2888d8d10b21ba45fb88270f1205e41c285411bd220c441a84bd16661b6c28a86ef10ba12b400a4de99b1a2164006800b1bca206c374851117ee379e40f8a7319653796006800b105621446c6885905c201840068065001620d46ef88611bc21bb40fa80150dd62bd41a88de38a6e1b3a6f0c3851421377e28b8d9699e302fc678474b82221d2c16547dd859628143ee4ddd86ae376e38787989b2f12f45994d8d9b1a365c36b4dcf940a0b2a6c6c00d001636341cd8dce9ba713f428a8442965f167401380250b66169c5974d97801a002c6cb4dcf8db6365e378882a9b1b365c3328870958306f41788ac1114d30b60138021001a002c2ce85a91ba522ce1b882bc8faf00340058d99103630b400a86e50fad21061c286e08faf002c0068dcf1b960034005869f108222cc6ed881d140a378416480df0fae20bc41a84fd0de22cea0a4c3bf02920ee2621c26718761a023ebcddf0756003400588b31bb620745028de1058e30b400a8837002e1f5c2568803188636346944dd78a3a13da6c6cde1001a002c4598ddb10521c6c0bb83bb06aa3632621c1b300c60084012823f03720714142884910da176410247d7801a002c4598ddb104e1e246ee88611bae377c40e8a051bc20b2406f82c7103e2bbc5398c43185a005441f88370046008400b854102e205e40bb884502521f5c61c826f0766212419187e7053e062c67647d7801a002c4598ddb103a28144128ba30fae30b400a869d107e20dc0138017004a1a043418c3b0c2227e42ba872b0c2621a26efcde1001a002c4598ddb10521c6c616801504da377c1dc4ddd9bae1a7c006800b166615040bc8ddc9bc3003400588b31bb6372c3eb8c2d002a0e1436d86e10de2191c42c8dd71b3a00340058c2d002a1a7c25688031bc220c4599851510c937866e583850db61bc442c8387107e20dc006800b185a00543d1828b0fce375c37086471b32206c4598ddb104a2e8c40f8aef0fae1a740138017004a378433d86110aea21a430a8c7901822e5a6f0c00d001630b400a883f106e005c13683ad198e31e26cec8270f1220945d18681076215026c4c33f042d22ce1608dcb001a002c6cc881b05be3674173882f109a36244594ddf801a002c1a98d8c988700340058c431b9f20b414788549b4b19a40424c43801a002c6cc881b18860b9c6d24c438d3e00340058c4301c220d44228dcf106214645994dcf9886002c006809b185a00546cc881b0dca00340058d991036375c5cb4c43801a002c6cc881b185a00546eb86e51886373c40e8a05160a0b223ebc00d001630b400a8d9910361a742ce85b30fad310e6eb8c4310c21b8c006800b1b32206c66d8da49887003400586e31bb6209c572869f166613fc41586f110b21e8c14587e7106a14643ed81791885377642285191069376e006800b185a00546cc881b0d3a009c01289e910d215cc2ce86a69bb306741a9829e9b3b00340058d9910360be41768d9c9baf00340058d9910361a7c013802309fe140c6eb4c2d985a003400586ef1055375e27588309bab0854304410782e2037c011802109fe041c09588449ba711944014dd182ea15026e7c00d00163664354881a8faf1f5c4344dcd8cb21b5a6e5c00b001a20aa6e4c5bb0336)) (q (ReplayFast.packedGroup 6 0x6ba11fc5490b35077e20283fd1415066637186e710562c6441740218aae21f401040658376337c2bf4023833200860c98a0c802f066c151400d872e0c4416d400b801a002c415800b001a20d400b8dc303be216200bc065001a002c00b84ff00422134011830f061a206c3ed850b1062365c41a4023804231bc4264021802e08fc432802110f2377c43a886080430b7c27f80650046008417f88451a0a369211fc01709fe0194006800b10ba2a1c40d85070a16200c422883501e208fc56f886c847f21c4434800d00162a1c40d801710ba142c422806509fe20d46d383170f5e16ec0cd86a7103e1fb411f84c91a152a1e42e801710eb0194006800b0a0a211441a831b1bdd217600b800d001620c427f8d9710c921562a486611ba9005e005800d00ca1e8c1cf801710da202c424c65d0dc11f5e32e86d881fb05a407e41f18b661ab2030c47f1bb9005e005800d00ca005c030830b0fce0c6440d83170fb61f5c43081f1017e2e5a41fc353033a0a723ebc7d710ba002c006801700ca018418b87db1b1a21640bc887110d20c6440d8b6d104e1e246ff8541095a21d4701882a8faf00340058835097a145459943bd888613f2030c06110c909a6134819903c108fe4388869020f066c543406190aa01941cf800b00c215e411f813d001a21c443487af0b4a005c0f88065077a1f9c083878515de2a0c40f86ad10f20c6c6ef87db16aa21821dec00b001a310a083c00d00161ebc00b81f110e221a403287d7052e066c1de831b1bbe1f6c43080bf020e0a721decd8d0af21f5c6de81d304aa0d3a11fc0650fae01fc07c8dc0810b03e416e4027847e074a012c02503a5005e6c68016804b09746fc40178fae008c012801710ba0ef46f8401790b200340058d991036005c41f80151b721ebc0f8887110d216cc3568825174620a438d8865001a002c00a826f004e0084042846508ce129c28e8d770fb6191c4208d42810b21c443480650fae00340058425086610dc04287cb05aa06cc522483f907e2152042c08500c90ef600b800d0016366440d8dfb10c221640f8887110d2008401285b908061ab440f88290fda1c6c6d88849040e082c1318a4914d202fc14d8845077a378241fc0651b960e7c7014837884a2912031c179021d005e3eb8023004a37c40f8800d0016366440d859d0d5a20943e28abb103e2bbc53987ed10e221a46fd886110b220dc00b806310ea33a442485eb0ba621743e584030aaa2924112819514d202e405f80c1107e11f466c84570e061c7c01f483f907e20dc00b872b0e521c84381803f084e114a674c59d10e221a4006800b033636c440185d10f96342c20283fd10e221a40cd883f106e005c1518197017e33a26d8c8711b6221a2031c1f1001a002c6cc881b0b3a1ab44128abb10e221a442c80650fae018c3d7819b04de07843d181b31bfb0e7c16a40638cda07c4006800b1b32206c2ce86ad104a28b403287d700c61f2c6ff82d50366286c2bf406380ca1f5c0318021004a37f2702c35304ce34a26fdcdfb1bbe21926fdc00d0016206c6fd8dff80ca0034005839f0f4537ee005800d1bf620d425e87db10b205e46ff88270f1220ac599851510ba150425688751c071bbc36d4dff83e221c443480650fae1ab45b685bb10da2e744244dfb9bf614644324dfb80c2008c0108d9e9bdf019428f8da683e3002c00682df1bf621e463787e703e2216417a82f7109221146f0806500c2008c01083a71bde0b4c0c281289bdf018c01080250402081c2f48dee9bc301943eb8dff05ad07c616f8dfb10f201943eb839705ae37fc03282df0fae0e5c16a82d70dea002c0068c6f0fce01843ed82fb109237840f883d902ca060a700c6fb0d71378616f86db0de637826ffc0f110c931be3eb8c6e9bf70b7c3eb8023004a36346fd4dc397e601921dec065004600841c282d31b860ef26fec1cd173a37bc1004dfb90b20be46f8c2bb109937be12882848d1b1b8434686da810b0e941d380849bcb1c6c3ec4de384b6074a6f0c6f51b7137060e982dc9b7b01943eb82d505ba03c419c4da5801a002c41a4d47848e09041dc4871801a002c4158d4710e1345e2a28d169b23281450f4d578b8e2cb2257c4af0a81343e33b83c0988720ac3eb8023004a21461b382bc80cb019442687d7004600340058025057a20ac1b388548e9309bc3a1c4ad0d01065e1a98197053d160e1a9829f085708741dc410786a20d22032c86510aa2144006800b1bca21143a4851f103613fc6c688590dd2041c215886105c21aa440f8a730a3a217403f8081052e018c030802700ca00943a1816b0a6e132c20188690db61b8462183830d8a1bbc2ba85770a8a160c3354c438fae018c1a382191a3630b632887008e87041c1d1810700fe0a5c6c687d700c601841a7834904320d441c186db1b1a3794422810701de10ac430885910a20b84006800b0e92147c40d84ff0dd21aa440f8aef198e20a438d881d140a20945168ba30102019428e84b710ba1b84377816f0c8e197400a81710f96110c61684ad0782308462187428e9336346f28845020e03bc03f885910a20b8414b87d700c601840138023004200340058025025605c40b3816309ee13ec34d84250db61b8437186471aae343c3d1834f06921d2410c85fd07062094328865d0aea378451687cb13a2) (q (ReplayFast.packedGroup 6 0x2fec1fe8b5d01ca388e04c87a099e706cc5c388df078623dc5ab88e71c3a21fc04a8091010e20f40c7818b040a231c1838cf29c3f2d5c47383c311ee16842bc8075036615fc0eb864705a61b8270cc3ed088d348e11083b8973f02bc2674b87878623dc5ab88e711f6014c70e869b00ea01cc03b8b9f07e60f9c5c384e9015e23bc2a488eb0f42168406380cd1186344c17f86a7103e1fb457785550c22348c3694dd385ba07cc16b4b87970e23ba5fdc6a5146728cc2ad4b8791f62d5c02988e7078623dc2a488eb0b422e7c1f98e1d09fe2db440f87ed0aaa184436983510d96156c0c788290e362094516805f15ea148c4618461012a02445c386f111e6235c182817919be0f042bf826f03662d625cfc07700a61a6c27684e711de15343d0809d173e238a1dec69b0a3a03ac1de4b9f8a9a152434d8dd287870f0c5ab88e68bf31c6c65043c38bf22fec1e145f99c3e17e447985510786025c048805f11be386471188db0a36179c5cf4e2391de17e44798e2707861abc04b80951c46389434a4e279c3e23ac2fc88f3078613fc4778651012e025434986111695389630e88fa9c4717e432888f28bf317e447d4b9f973e0fb423245f98cda1544029805d00be1bb4365863f0bf22f92710c8eb1c3f15244774e1987ce108a1e1c7130785308e0eb820496af151447743c38d6e014c1e188f311f6308c36543c3878623ea57ac3e708411e0604a809316ad0f0e33686bb0d6e014c03a807300ba017c36786cb0aba18fc2fc86d907860c3c3c043c380a61b3c35d86cb00ba19b402f86b70aba18fc2fc86d90786235c1c288e70c220d4416f8e1d0d3601d403980771a263684463832f0bda230c70d8af51c31387647786e311f6014c36585f90dad386e1f38a849c33139c46f4e178efe1b3a70acb8711dd289e0548a269c2704cc098809d0201384606984e89c1f11a46c0846a9c1b09fc3484d998b9a3662705c375140138261b3828b068d2e062838b809bc70b646f182d69673057459c8e07802603626fcc2bb056e056c6fc4dff85160adc6fdc36306ca01b26fcc23b00d937c6388880c9bdf0a4c4164de1897a145c2734ddf892a057c0364dd586d21b326e5c6cf0d960dac5764dc394020de43674dc18ba636f60e585949b731bc433483990db12ace37a8ab29b63233c00780111059369e37e827f0d3136961468549115e0a241458c7309120f8c1f485930b36074453b8d998ba619126cbc4710c19363606982b89b17007c00e85589b131a7c37084fd02da03ea6c3c8c30022003c3ed4d8585c20b1a6adc46b1b0a119a5b9c1b30bc6175c47585ed11b617a447986af0b3a014c02e805f0c8a1b3c6ad8b731b071dfc46b4d5b8bd2017402f85e317ca1912682c05d00b60e5c1cf837a96e71844323857f1762204c5b94b99812a024410286b504012d465cc8b5099d309b439b4ce387e612f427680af022a34dc22688da99bf184433986d306a20f02662c4ff0dd20b7c2ce86ad103e29cc65988c314ab14744714a4b8dd2154416f8297012a024402e8a4b14aa23ac52281b318be081252ac2df09fe295447981f1103a281447785490cba165458481b3119e21041634a4b884a292c47588ef0a9219742c94a4b8122025c212846507e6154402986e905be13fc04a805f0b422db440f882510521fb4516871b0aaa156c308818f11de08145c381b311e615fc323867313ee108c369852306a22d84461400b8016292a65dc00b1b05322e0058d5a956b002c55a4c878016361a638c00b197531be0058c8a957f002c55f4c438016338a620c00b19892d560058c86967b002c59e407b801601ea03cc00b00f100d6005803480fb002c03e4037801600da5a1c00b18e100e60058038915f002c4574aeb80162baa1e5c00b079518c600586309667002c62049f3801627ca586c00b16852bb60058b0c955f002c557437380160dca50cc00b143101b6005806c9403002c5004a178016285a56fc6a90d561b945cc88f2950f057c0a9834a950b124c2104a0d8fda1552505c3f30aa921e6005869f006a00e427e883490eb148c095486580161a7c4324871890a11d2436c22d1b1121a6119828490cb145c63848598de22162430c22b042d217613c820090b30dc43668199101521360ac8182908b054c09e44cd85ce2bb435341998016362c31187bb108a206c3d08a0106f2187400a884d03321b3c378882f10b213344f4484d8016362c31187bb0c3a0054422881b0b661e8450083790a66057441882b90a061b9416f86ad099b002c6c586230f76211440d87a114020de4314862b0c3a00e4019807d103e29cc266853302ba20c421184b905720af428181af03fa132c23284031005133600588290e3620945d18d8b0c461eec30e8015108a206c2d987a114020de430881990d9e1bc4417885d105a133433d8267109921760058037006a2a1416e82d90f5e0e14186826f1a861f6a42cc2df060a0ae406787da899b002c6c588451036187400a86230f761e8450086110016066417689e910521c6c40f8a730fda191c1bc85b3028a00dc01c80290eca1d8c11f87cb0aae063c15e80af019e03543ed88310a2205e45af86490999213617689e9104a2e8c2d9814500521d8c6bd867b04da34a2422c00b0f4228041bc86230c561bb4367815d1b16132615c82bd064a) (ReplayFast.packedGroup 6 0x2db44128a2d0afa15fc46f8ba30aae29f42aa867b03160ff410e81db033e1d843da842887ef237c372817511d614445b688290e361a8c2a880530b3e19b40818009012e024402d83f70c02232c3b48a8d0aae15540c783f308ca118c2f8852b11de1a545598b5d16ce1a84185828d1b112ace1a886c506e21b6446b83851a291a56004807500ba1a52546c053151718443becc090da51da6029800900ea017446d8a7d11de184434ac6090da60d9c10b460191be12a6372860087ef237c372817500ea01cc03b88ef11c612a41fb8d130c0305d447585111bce2db2254c00900ee236c7138bd714f90fde004842f15f21a8426287a082eb040c1fb88db02ea18044658695095217643b48a8d0012166c3be8a8a951b0fdc46d84a90b1a3912545c009012e02442cd84630a5623bc03a81d1051228743bfc4c509861e823bec55100ea017c211837f07ca23bc5df81d08ed3162c2c48e3c89531a540ba83f711b6040c2a88c0109511a561fb869511b518061fb88db0c0223dc34acbbd11c51806477865d02ea237c1fb88db0206154435182ff095217642e888c711e6066c71f881f15de2eda254c009012e024402f859315fe10c4295842308d505d6477865d07ee236c0298103001201d402d8175002612fc206843118da13b42c9823f01ae176414481d082eb12a447b83f711b605d43008a1d09821e82300c5110efa233c5598e3905961e4c4148adf11f512a61fb88db0baa148471d43f791f60fdc47b84a90aa2014c02e805f0dda1b2c5da863e87ef12a447984ad07ee1b9447d860111ae2e9c3788bd5104a2e8c34a86790c8e2a2c36c469580a61bc4308877f0da1180625488f30dca12b41fb850f02f20c143f28bd48953180454643f78b7216d447b88f3038f1bcc5e04175801206cc72388db02ea16742da8c1f0b2905d60e388cf1566391c46d850f0366002404b80951802166c2ca84250ed2174c2e788c711ee06d40dc803d0d56209441387c515ca115422984a907ee21f4089817902ea235c30886f70d2921f643f8087107a03844fd41758a1e1aac40f87ed10fe021c41e817513f221f4395476991de06cc0048c010b3601dc02f87690c22181c6bdc3e908e91da672388db11e612b40e388cf15661da447b86e50af235ec1248df08317062c2ab4df190fe021c326cdf10c99390e0bc8540967f014c3788e168ed330043b4479d8d9623ea0e3cc01038e23dc3b4cbe511f5071e12381c711ae06cc469876906c223ea3b4c39705ba01cc02d8e4a838f391c46d81c7007a39242dc850f036605e43748bd5104e2b9408980df048e390a0e3c1c7048f0a3c46941c7918e06cc0e388d7072e2cfa0e3ce491c8e236c2dc82c1036615e43748bd510521c6c60282dd1c9a091c0e387690f3a0e2a726cc0502f201cc02d83bb11a60d44725c34905a204f2724c2df060e0c1417f88c711ae232c1cb82891739391e0d98e459c8238f2721cc0505b938f60048e3c9c8310dc4714e3f8a221b940f84ab385d60bbc17988d7118e2acc47b4e3d9802166a71dc7130d6d1dc632987709c73037c3dc88e29c6f13bc27484bf0841226e00984c1113538d600980d69c670bec66b4e3195de0a72717c47d0a8138b60048b889adb0a246b643c38d4e1a9427f83c29c570c0c6ae4e298c2a1ca2713c3e90885389626286a09c47175c0eb82009c4302bc15080d3119522ae20a88aa9c3f024c048805b026604c404e80dc9c3b0bb41664ce984ce33a2679c1d305b530562b7857503fa17d25ebc6110c0d2f0604b80950ca62f025cdc31117392e1e2e18847807a0c044234adb87e62b6a5aec69f098a036415e49ed8b9a27b25abc26f17ae0ee23fec0bf11850f0e1768b9b060a1ff44714009801238821dec5b908062fea086c2bb013a27ca004cb8711be0f0c47b850311c615e434d80770012064c08684f483270fb4221410d91c615e45c383c300ee23bc297854d077a1e82004cb5d1c3a2d5c47383c311ee16845c388df0d4a20745028825145a207c3f688e30d3602540488009031e04342aa83fd11de30542a6819303161e844638581084a13f470f80f70402233c16f82ca982b20945168449182a2d5c47383c311ee168443f8087107a23bc2a687a101321c1c38587b7085216041248738982b2d5c47383c311ee168443f883d0afa15fc214818b0f6e23bc383854d1c4504360048b5711ce154c70e83c311ee16845c389e711bd00262248e1d16ae239c1e188f70b422e1c46f86a5104e1e244128a2d11c61a6c5fd8b7d080a0ff400485810afe109421484f51c4a1eda004c8fb16ae014c70e83c311ee239c2d08b7d0c221b4c3658b8711be2fec1fe840508922d7435288290e36209c3c48ae5104a28b440f8a7311c61a7434d887f010e20f40d98c150afa109421484f50f7a296428e872711861ce40e281c10376233c0048043078a02cc46b817902193056124864711f6014c30886d306a21b2c5c388df1c3a21fc0498091010e27e47128b770de21b8447988d7070a133c3398cf3077202bc60a4e2591f6014c308851d118633cc5bb88f299e72d5c4738e1d010e20f433886151ba21caa5aece1d16ae239c1e188f70b422e1c46f86a5104a28b440f8a7311c615e434d887f010e01dc06f84f709fa10941f6844308ba15f42c0851d0492230c39c874719e6))))) (q (q (q (ReplayFast.packedGroup 6 0x234c44d8551012a024402e8201151a0e1462f8acd913623ec039805b06ce0a2c56382b9013e04f2559c3670da52a360488095113608040c788d301ca23ec37888d711ee0bb40ba86e307862074502881f15de1fb402980b11186024c16480df025202bc15188cb06ce2d6c369489b91a60b7c47b817501ca23ec37888d70dc60f0c4128abb0dde23cc05888c300ea01cc03b889b119e0c3418b828f073e344c463819b04de07840d982dd149703c4471489b85be23dc0ba80e511f61bc446b86e30786209455d8ba30dde23cc02980b1118621fc043889b11960c8c1b388c70da609bc30886830cf62dbc2558a4b1be21cd40de871f00820792525c0e511f61bc446b86ef11e609bc414871b104a2aec0ba86e3010e20f41c381b90772052413483599bb60d6244dc2df11ee05d407288fb0de2235c37183c3103e2bbc44d88df198e292c55980e511f61bc446b88f702ea1b8c1e1881f15de331c40e8a050dde23cc05888c310fe024c0488087107a184c30a8a8b0e5202bc09580df1ae9292e07288fb0de2235c47b81750dc60f0c40f8aef05be331c28182c1052e0ccc0ec88250f8a1bbc47980b1010e20f45458a8d0c2618543958721007e292c56688da9497039447d86f111ae23dc6628a4a9137039447d86f105820b7c47b817511ae1b8c1e1881f15de014c05888c311360d447108bed0126024403984e915f204aa44dc8fb01ca1bc447b817511ae1b8c1e1881f0fda014c36986111136207c3f6805302ea02c4461812717a2282c276489b80ba039447d86ef00be154402986d30c7e02c4461800911361b545e884e709d21a84063834310f20f8c307489b91f6014c369889b0d3e2e441a4489b8c22014c0ba8a0b09cd1e060788b0a82eb23dc5a888fa81cb23dc0ba859d0b662d44072417582ea23ea0f8c4ff0a06014c46f88e301a635120edc0d3057905d647b807500e601dc70a88f30dca05d446d81db1a2607c4463819b1136237c56f8b31119e13341a8878111a52cc605888c306262d3256fcadf180d2c4e1cf86da913701dc03a807303b6344c0f888c70336385447986e500a602c4461805d00b6148c3678351099a233c47184bd1c5a2eb41bd41f180ee01d403981db1a262d4c70a88f30dca014c05888c3012602440f88329062e233c353881f15de226c56f88df0a4621d42748af9898212f40804adf80ee01d40398d1316a6385447986e50d4e207c57788d700a621fc043883d0a06331c56f86d106a2133415080b903be279a56fc8f30dca1a9c40f8aef198e1844559ca8b151b140c43f8087107a02e43e881df16f9226e03b807500e6344c5a98053015e226a545c503172d07c603b807500e6076c6898b531c2a23cc372805303e202bc03b807500e6344c353881f15de226e15083510d9d07c605888c30126024452a813283b7014c0ed41dd8646148c0698c4c82eb23dc70a88f30dca014c256850d0d9618440ba88c703ba232c1fb88d706062f7453381f083bb1b945a9819b16f607c20bac05311ee1b3c1a88e150d96184428688f30dca02c4461807500e601dc0ba88df03ba344c5a981f1103e1fb4577855507e62f4471084ec83bb05d446f80530d9618442868e1511e61b9405888c30126024419180d3026614645b5818f16f905d670a850d11e61b9458980530d96184453e40e583ba23ca058c8fb01622a3446b86eb1c2a23ca058ca8b02ea23ac0588a21104a226c47b87f50e362a3446b817900a61b2c36780e506a23712546ca8b00a6385a545c0b1144220940ba85510dc623ec37786ed13a223dc28886a4913714445b648578ca21da637b860187221b62058c0b110ae23ca0eec551012e025434b8651166102c647d817511d6167c02980b111ee1bb436581dd0c2205d4475810300ea01cc03b8d13179a155c2aa88c7031e12a43b483190c011da62a880950122016c02f8205173217b446d840311be38dc44d80d68c0305d403a81d68953025404886b90d762dcc10041dd80a61bb40edcc090d9d0396376810300120b7c35c86bb01ca235c17b830105d6232c46388cf16e609cc14486a109e22e32072c07500e601dc5f48371119e0b9468940b181620c145d388d681631b940ba88eb0a222db44138ae5104a28b4029859f03b602c41fb88d703ba15f454580e50aa90fde3788b1883bb076c372817511d614445b688290e36209c5728825145a1a8c2a880530b3e19b404a809102f2337c2ab8555031e0fcc072858117a206cc27684e7015e238c08a851503ba17bc5ac40e582f214441fb40b18dca05d4475851116da20a438d805300ea01cc03b8d130162039430886cb0de2235c0bc8cde81cb01dc03a80731a26076c372817511d614445b6882715ca209451680530b3e19b45e685570aaa231c0c780e50b022cfc46b817907ef338c47140e587e605d4351855100a6025404881b3040a17bc69b88e28163076c26386e502ea23ac2888b6d104a28b45d1859f10fe021c2bf857d197a02c42aa86790cf60f7c2568241080e1cd43d840b18dca05d4475859f0a222db44128ba3197a28b42be857f10521c6c4138ae5103e2bbc029887f010e20f430886150da61b2c1a886f10162235c6a38c5b1ad61ce45b18747058603920edc07500e601dc46f81db0952344a0edc3f70c8e014c14b8a8b02ea23ac2cf86e50a22) (ReplayFast.packedGroup 6 0xeac1998a691c3e1ff234ac18f0d2920fe39d87d88e2723ec1da8712907b0d84367479d91be0ed43ce4839810e239c02f88db0bca025404880750faf075c104479d80be236c04388e700122c3a3bfc41b09d913ce27988d68efb014c02f88db010e34ec47341c780a623ec1da877c81630b8414f405f91c6017c25e877e80bf0ed447781c701621124004807500be107c1f283e30c1a21b435041c7876a014c0e3477f8162021c4738009082a1a843d0829311a51c4e02986ed0d951a561da85708c7b12f435044f3967e23ea26bca670d5902c6058808711ce00242b783b591de021c473862311f509961478dfc8163238c04388e7016223cc2ed85df0b8e23dc463826505be0bf418382f11196230c467833f851203c46f14265816223cc04388e70bb623dc2e388eb0bbe231c2ce8075067e232c0e983b50786233c0de850d04ca037c35583f59b9e2072132c08711ce002413285750efe024c04886a1055a0a9c09443c3851203c418682d8876b021c473800904ca15d43bf818f11ee1434461803d153206f4467800909a90cfe05888f304ca021c47385df052e021c473800900ba0aae0d6857484cb021c473862d11f502c62ce808711ce0aac47b85e301621f844098265010e239c19f8c0b11f50cfe04388e70012017450c4265918e014c6f088df0a0212b413288c307861bac7214265810e239c004809301220c9c28f8a9d02661b8c1da88d717ba18442ba82ad04c902c602982ab11ee378404388e70b92178c463859d01620cfc1fa82e907850fd64638cd706020f0a19fc59d055623dc04388e70bc617240298de101621f0c3c6876f0e9e237c28088eb118e12b419f88cf19ae0a241878be1007a33041ff83f50952063c0f381e31bc609ac0db80df16ca0442254c289021a378a19fc08711ce178c463833f118600f45ca83c391ae0ed61da88fa867f021c47385e3118e172447581bd01260244193851f0ef204c2058c78d0e9e237c47588c70892024c048807500e6016c03b8d13067e0f0c0de80b10596230c06f851f02562e2c06e84f90026110a1e1c8c700ee01d40398d130a02233c66b80bf165605e45f488d6867f0b8c71942ab8b3a1b942868af305550b4628686a485570b4419f86110dca014c2ce808711ce002447d86d30aea1dfc0c78351001201d4039805d00b601dc35082ab1a260dec2668b89119d0cfe168861111f6014c41942d190261b9425680530b3a19e447d864705a223bc04388e7001201d402e86230c12346c1b0821685a3021c473864700a6002402e805b11de188c3048d1b0d2a0dec19f82658efe1a82123c0bf05ca0a820f8c323057505d604e8a4681cb088c10f81e0816306f4256850f007a1dbc3c687c303ca078c1658cc108aa09940c883df10f9021e043871311f6385404380530d9e0d4407280090d4207c405888c300ea01cc03b88f3048e344c1688b8b02ea322435d88d705be0cbc36d86eb118e0e146d042d180ee01d403988f3048e344c04380530d9e0d440f880b111860b44463819b0b6e0f0c16f832d1ae6235c3d488130dd62d5a1e1c8f3048e0b4402e808700a61b2c02f85510c7e039400486a10d9e02c44618093012201cc35d86b90252147c29380a90be6040468287d685a3021c02986cb01ca002435086cf0162230c049809100e60cbc35d86b90252147c5b980a90202341416a424781ca021c0f880b111860c9c5f58a9b153a237c2ce84ff0a4e236c20182470576063c5a38cd0848f021c05888c3153a149c46d84ad17d6237c201805307ee235c37584ff1536167419386cb0d9e07c405782b509a212a43ea88c717462f720f8c0530c221e743898086838f1b4c47d40e581ca0a2c46940e5810e014c47d86ed0d9e360c47d808700a61bb436783510d96184403b807500e6344c12388cf0aa2017402d805f07560b841bd833b18be0394463883911d6071c3eb863e81cb021c05888c3012a024403a832f1c46082a043c087119e226c05888c30126024427980e5010e233c00482470d422f445c5417589ae2e2a072c087119e226c47b817501ca23ec37888d70dc60f0c40f8a730162230c0f8828905a220f415d42d185a2021c46780b11186226c0498091056a13ce525812885a323ec04388cf051202c446188f703e2226c0ba80e50de2235c37183c3103e29cc15c8d8d015e18f2043c89b11f6154402e808711a60b444658367051606bc15b42d181ca23ec37888d7107e234c1c286ef11e6021c463826f11ee0bb4160889b02ea1b8c1e188251576207c57780b111860024049809100e6066c0f084cd054623bc0d981bd06a202bc4758129026619742cd82d109e6040241fc087118e039447d86f111ae23dc176889b02ea1b8c1e1881d140a207c57780b11186024c048807500e601dc41f8d1303360b245fe82a2907f039447d86f111ae23dc17681750dc60f0c414871b0dde23cc04388c704de0ee41a8889b103e29cc2a880b1118601740f88c63107b02bc069863d899e237a043c0e511f61bc446b88f705da05d437183c3103a281454681b3058e234c1c28087159a232a043c0e511f61bc446b8387151a06cc47b82ed113605d437183c3103a28144128ba3103e2bbc37788f300a602c4461887f01260244043883d0596037c09480af107e0a841a88355075a31e431e86d2951b)) (q (ReplayFast.packedGroup 6 0x4f21afc4bd098212fc41a435d86be0d740364c418b9601ca60fc36b181f0da40364c0b8d9e1b2c1b58ab498131bbc6028b0d180f0da41e54c058dde2faa5e9c2b717a60af2215c2271a45088e111842a801300247054c018012377a5ffc0091bf12ff60048dfe97db00246e14beb8012372a005c00900152fa60048cba97c300246454ab580122ad25ebc009190d2f460048c70978300246374abf80122afa5dfc00918852d560048b54967b002459e400f8012003a008c00900210f2e00483ca8c6300243184b3380122cca586c00916192bb60048aec955f00245574b3b80122cea1b9c00906e5290e0048a42808f0024023404980120122520c009148101b6004806c940300245004a178012285a422c34d068e05ac4224bbd8b5e06f450486a6975b0e4436d4ba78b4206742ab8227053d2e6621a8598972b00243be800f002200e42cc4b918b4215525c6c4bf098200d25c5c0d302ae05646c6869f09d12dee37382f913e12dce11b8c5e96d70c5c6514b67801232ec3668b6584720af240dc0090022206a5aec493092a13b25adc009035235e42b984931bf12d6626280fa96af00246fd4b53847608e415f4b51819e0c7c6314b4d801228043044b4789ea13f428e80fa968b002400887ae905f002416c8597105e16523f5c09d01f51e561d0834704b21b82032c2e3037a16940cd855b0fd61fd45268a050eea2a3c163806503c20a7c151821f075a052c39a8794967f1a742cb8c6715e709740e84ac1801229a456086c91402054c579828b069a17f436b4b318dca2c8e2d98da295fb0024007801103312bce57986650dad2bce36b800914d22b04500853312ca2bf430e896f0c4625a442988d102ba18ac36486110c8e198c32e8adf12d62d2c2cf896312ce1b6c1cd83a702da25844a586eb16460b7c5798903166225c4264851b0d3e13da598c6eb0b3e2ee44f38b97104a0ff40598a2d145615fa591c969057e318c0c786bf16fa25c257cc60d0c0e096410b4ac195821b6a579c30d064e0c8c57c894a95830024366836714d20ddc1e589651976121c1b8896106a22b34560825f0cc625bc3758adf074e05b40b58af312952bf627f85030a0a25c454e890295f325c434a891c95e70e14546860d0d361a742a687a3015a02bc06289030a0a0bac0bc84cf1bca0eea56fc009001e00443d14acd951a182a560c6510c161b64546c257042d29a60048dc30d95296e004841b1a0615bc2b98add092a08e40364a55893e35ea525c473043123ee2ec8a5a91ef03dc16e48f385261f9a477c6690dc123ae2e3859491cf172c2ca48e3886613d23e5c5eb0f95237e179893291b703d403c48d781ce01e2469c237068d233e4b4819b1239232e00486db105e1b5a463c5b5080614045a248c38012003c64548bf8afa16942cf892c9157126424184b885ab072416a4063817e0bdc031489b82b60e0a43fc3a510d921f633186d690db199436c486b84be19aa41cc0090022003c415442388ce11a42458422905f05b45204823833632da3fec04504151f2e02282088f4309743be479d81f213da3bec00918811cbe17d8cf08e270a4445f45398012053c03645358a6a01a429c470d8dd63672011c01d0045077e00e81de8d2b16bc56043bd8a0e0ef22b1c2fd1b9113ce045872e888b0f9c45543b590d632b20cbc2f5032d0e763178bfe86671b9c6bb42ab8cae370214ec65d047d071e1478d6e81fb095410b4097893e389a04ac5631c35024e0528d66812315246b2408788ce126c23540778012003c00887ca80eb00240078011105d01ce591805c80bf029407e405d8012003c00888ae80b724bc0e689be80a72bf4004c4f30756071c02f88db010e239c00480530b3a17842f285dd0b9623dc4638c7f11e623ac374826f13e2209455d83b500b6233c0de81e1031e15d41f9841b08c20cca02dc4f3010e239c02f88db00a6178447b86e90bba23cc2e588eb0bca231c13781c7075631fc4f883b510521c6c02d88c3110e30141a888fb11a61114369405b91c613cc04388e700be236c02985e111ee1ba42ee88f30b9623ac2f281c7075631fc4f883b5103e0024049809100ba1df4078851d11be04ac28180af14d20fcc155405389e601dc03a8073038e344c04a805305f20bdc66a88f680a7016c47b88fb0dda13cc04388e711f6016c47b8c0f11e61bac03b807500e6071c689805f11b6208c46f809519a6230c05f8053012e1ae4367831906a2231c14e826f15de1a5202dc79d0a0613cc374807700ea01cc0e38d13012e2ca404a807511a6002447d8351010e239c02e805b00a60e7468d82188d2b1e9c4434097810e239c0048694812b017c46d80950e1a237c52a80968e1b13cc03b807500e6071c68988cf05c21c4c47b86e9012a13fc354881f15de017c46d808711ce002420d80530ae6063c5e88d390545025e27981c70e26230c03b807500e6344c46782e111ee1ba404a84ff0d52207c577808711ce002405f8bb7031e15cc1f98a68812b017c46d8097012211a47208713010e239c02f88db0e1a025c048846b07e60ccc46784f300ee01d403981c71a260b8447b86e911be140c354881f15de103c23483ab012a024c6c08839066a1e8409580af0546063c61147a181d61e82199c4f300ee01d403981c71a26233c17088f70dd2237c28186a9103e) (ReplayFast.packedGroup 6 0xe9436c4f1b874e20e278cc32907b13c5e1d18011001e20c278ac0eb00693c4e02283290a3a398a788ca2d174619242bf82410cf53c3e32489f89e1b02e40ef4f0b8aae077c2aa4f09915612e424e86069e0f144447f4f0584aa075a781c2e712b53c064be82f912813a2e3698e73019e280271ec51d1c3e38f42068e8a9c7b387c77b8e3d1cb93bfe17382c89dfb05540ab82b89df7305c7454ef98dfa1b441ed818115d93bde2918e1084af095c1a4420f841e0d1a718ce31103d3bd618e81a504013bce047808b0a8134561a88d149de300fc22b4eef8a222302776c08b011a0efa5a2c00f16893bae5f486d29dd3209c3c4881f0fda05e42888e2f0a8211ec5c8410f81be043a773c031005e1602772c22b035d3b8e0bb85409dc3144408a4edf81ee10bc01c4edd86060c1447e4edb81d200d2758c2890aea0aec2a38eb097ff15a43128bfe9db3033c15f4ed792720b9c4a74ed592760b9c4a84d2f837634ba769c2fb0221353e2568d4e99ab0c7c66a481b801e206a6f7c28f1bdd234e46981ac9da3139c27680d30a593b3e6e18ecc9d73140c75c4ecd9d9213f2765cbe7069a095c10c4bbd938224c44e6898512be0c0c5de4ec98a8e00d2763c923037a2542762c50d131d3b0e01c803509f53b06375897e9d7f08b43064ebd8dca2602744c2891d113aee4a48995134624c44dc872f122d3ae62868986981f1b4c2088c0e93c3278417682f1123d157e2af86a09d6f1bcc61b4e999d3224c275ac28b06b63972093c2bd024e0ada759c89511a225a448e896b00ca252a758c09d1bc53abe4c48501132d029605280349d5b03442744eab85120c2c15b4ea980920cd410042218d02088433c4e6b9cd6249a529ca530d4d027604e80349d4f0cdc44f4ea5863a0aea751c60704b21832750c2e705fe240263dc66518f53a7e43a812f0652061274ec29100f13a6e0d282b69bdb245428289a0914704cc4518ded025d3a660cd89489d2f272c37389849d2b2554173893e9d27084c3064e918d420a4c5a14e8f939a1ba44c24e79851639e2746c2f117793a2e1468b429d130af415b830d01b13a1e0ae815f057939d61858e749d0b0db47214e5f8512397a741c9c90dd6260a682c3051a093a064c289cd0dce272a73fc30d1ce939f60b6816b00f20a440564e7b86da0ae273ccb57057939de17686a6908712141f1841e821b0a2408682d88003000442143a981060ea273ac2890575233e46789349ce70c8c15c49db801e00524e9c9d312ba0b844c149d393a6276a738c289164939be4e586eb130939b65e289a29cd709bc4bd4e69924a38ac4bc4e6784be095c3044e6593b226b2731c12f0262055406e4e61872e34e272fc36d06120ada72ec31f1b19396e63f86ac9cb326e445e88f9138224c44af80651291395e13c823c9cab272c37289cc9ca70b7c17382d91b6139460b68169069d393e0b480a5020139360998c5d0095392e0cd82f503c539262d0857f14d61a9a723c5dd161d39162818a929c8706a418e82be9c8309fc2e9820890a30a2c4284cff89da139c05784ff19fe0a8266ac06d06da335271ec49106d938ee34e82ba9c73150c2c9859b0b9a074207ac4c501ea13f271bc5490cba2bfa719c5bf060609bc26b4adb97461f1433c8adb089d38b61af85191c21389e28c8e1f01a613a424883cb17d2388e0d282be9c4313d427b843f01de230a392c17702f21c923cfc79f0715387e0698b2e89af1b9c28684d716dd386e2cd85990a8617da70bc5430b9a16520a8c151027d385612d81d086ff0dfc2324e0b8dde18ca620c543188137fe148887897c3150c2e58a5a972b2f845ca8dfe97c3370c5f083a5074e36725f0cdc305221b842c888f6972b2e543708dcb1bb613f4691869f006e0b725cac3a5074e1b546ce8b9500fa152c6f882d30b352e565f08b949bff2c0436d8dfd873e0e941d38ade86eb20cc36783751569238e28a88e281af13ac56e80d69bf7072416d4df98bb210c44fe4df1802210e46914b998cce2e626f3c5d9039a10dc47d85990d3637966e584fc9bbf03b416d475d8ca61d726edc43d0071372e07c8d42810b0e9c04249ed8a8627b26e4cbcf103d371621e859a9acf03dc6b34dc381ee131427e4393872a014c14483090726230c16c4dc18cc2197c4614da381f2164469184fd098a01e26d0c6530dee1b725cec28906162e726cec43d087e003c01c48358022003c41a4d8985120c2c6684b95972a01742c2869b09f9360e37480749af71ba44bc4bbf839e2efc27e4d058a2217046828c789aef057406c4d738412081c11882849adf198c37042d585120c2c16a4d678a9600d26b2c9f301b2019c0d74b17860e00f458b86ac9a8b126c2204d438cce19a44614d398e021b5a691c4c309f9341656b86ac99e30e7c3704ce3892a1bec67183d702b201b4117834b068e058c149813c99c7125411a806d150e0934141861d0431337e19583d307aa09e40ac806c99af17143554cd38d92334a66ac0cf0571334e15c80cf15d933460e682d886db0dbc1b6806c998b2a6c54e85270be532ee28b8c0c987f0da461f4cad99162414176890099170c14179894c961b2444182897e8c672c343198c898d9a1b2c2988be898f31bac63c4c878df62f0263cc26f1a8531c636786cb0c6718cc5f44c6f8cd21b62621c34d02d6))) (q (q (ReplayFast.packedGroup 6 0x2512809c0c51ce940460a48d28843308ac10c5001838a15fa7f9c2891fe5385e0e68e169fe703b47f94d538e4a115a632cc65139240044da4c6598ca354c497500f9fca27247f3c9b50b7226427f2cfe71fca264a806c013201923ae2a188ea9fcf16cc7f3500d885e2d1a4efc2ed13bd0dfe455837ea01711042cd43d98b92150c7dc43d38a92175c6de438187a60f641ae836d0476055c1c05009831e3db2803c351016140164c685bf13793efe03f8083109215247df4b2194422c8208fc3d7023e0f4a43ac04510e92e660e68b989abf148c6af5003808a08126a4c8c91a922312800c5bb12592d864818b6112c13ffe2be89c09ffb0cd410149d393a627544a348df9d42237c47f4c578652315a107c3a1041d2b562ba859d031e2b527fdc5430d413fe633a83c096cb3bac5f48b649fef10c41f84ff58be2011c2324cc38356330a120c4ad04421d0c7248cbd04821cda5e0c6f117813fce18682d69fe306941024fef84f606941054fed8b4216b44c54e838b4e3a0a7f5ca6308ad3a0e2df898c9ce339c47414fe9937225242b189309fcf16fc4c54fe58b6a26da7f1c4890da53f860e58e169fbf38cc4954fdd82ee0eea1b1c28b1cf20d8c115834c9fb705e44864c958de632526c0cd811f41017e02f82dc9fb30e9437048fd85ea23f27ebc54514b50a56009829518d93e1e7cb87a11f0d3f5606384ea9fa7350404a860e9fa314946d94fcf8fee1d227e6c5210bda1ada7e5c011101536f63308dbc883f1fc465281ad00d6107a7e4cfb707d23ee26b2cd65113d3bf677e81849f8f0e844774fc58a861a6c21b851b084613e435e811d008d3f0e03f807905263dfe7bf834e84a7094c12785949f83084c310860898b301a462c4fbf9f72014c52085949f7b00dc01c85969f7700443ed4b3f88622cfa7dcc5970f42164a7dbc4a1093e164a7b1c5950946165a75ecebd1ec53ed62d58b829f6729ec5b44fb18a8e01f27d7c86904153eb611c8c5e9f5715141098bd70c193ea62f986b690df0124105480390de22c447687368fcf219c45488e50e6d1f6e01c803509f91cbe41887af10061eec3ed872f0fcd365628d8d949f4f0724104425784ae0d327d2c4f709ea03ac2178b428d331a64347825305013e8e7d189870a0a241a7d1c5010a1e24227d0c46908ce122c25c4c51864e31427cfc76103413e762f68f9b865e31427b7c5e3064a3dba7ccc9630e9224727cbc77d1ae53e5618c8d94924324844de89290b8626327c9c319101d108e23383e708453e4617082e912313e3e3698497183d3e361c28f8b85c20b227c4c0bf0e953e1e1298208870708ec1c14f85806a00dc16c46c999be1b227c1c6f30d0937be2f1832516b51d0e2d4874298331df400888c31b6237bc60c4f8186a634a27bfcd7d04313df61aa8d289ef70e1c13383be9ef312b467486809dc73b8c3954f7797ba24aa7bac5271e8b17b47a24f1787423c5a7b9cf0d053d3dc62f18d789edf06a47b6c20b040e093c0eb4f6b894e15027b4c7d3099d3d9e19285ed0d712e3e2cf8b8f0fee2eca6fdc3171bf50a9634b82a50d2121b61cc886c9ecb003c00888029ec70bdc4804f61865e203a7afc5450c36399a53ac5e70a4e29d2785ccfd1e153d7600982949eb7123c25c41a784f2069c29f4f53883201b279fc0c1099d3c4630a819d0aad00862d280209dd31ba4774471d808a1c72729c8c31ca51c9604587249a0b1b946824b178b8a2c5a364c6c918692d461b78b509c4f0c8c71348f7852223da74fc5ed0a4e3d4a010cd8b004133266a58cc8843b1bac10e471d8a463a7a2aec71d0ab9220617088809ca71df47294ecb85223cfa726c59f1e21338e1458eca8e4b00643924b178a262c5a26bc5bf09ad223e4478e4c8d931b246714b6780d62d9a5a8c06716a130f61458c3c99af141c66b4e27897a389a031c50500c53bee34f8efa9c7b12f471e4ef584f23bd2767c69b1d9d3b3634d8ecc91c712f447148e78a86239a7a4c5a10d553af61d58f489ce31ba475e49d3852e274a184c3091ce1292e0418a4a9673139459c439d8a860e72479c28b11e521c61f18870980308ec60047fd8e561ca44fc81c10e0514fe19487fc843b08741128b5f0a7e1a0a7acc08b011a0f02677c62319dd070632481c10afd351e3248d470afd3d462a286230ade3d442b84edf8a3613dc76f84f498a3147c35e44b78d32314425b4f419e822512490c9210b6216a44964921932216ac4904f57892215ba7aac6f50d713d4e19786c09e933d2417588fe89e719242794f5190863d3e75188610c193d36193888e9e970c3c35c4f4985c20b944824f47846e01b206cc09f029e03627a2c32f0d793d0e24a848d0d313d0637589369e7f03dc6f14c918a4e32422aec5e3061e157426a488191023612758c25b03ad158624a86448abb15842ae8eb09e3f003c78f48a381a60c9c29288a29e7b004c07d4f3b8dd2258279cc6e912f93cde17189469e1b03047864f3582f2244273ac1a91ce93cce4bf82ed12b10ea604083a89b5725ac4b7891d12c209bc6d54f3192a224cc65989009e5f128c25083f100f936ae48e8dab12953cb60d38cc29e5739843704f1b8db6097c78d4f2982ce05b40984e7b863a39ea793c66b0dc13c964128b7a9e4709e41e84f218a8a399c30488610ae93c7e00887ba9e3b) (ReplayFast.packedGroup 6 0x1ae458483e107d62cb415386a084a7150c2e78fbd051a37bc56186f31e961adc58482530a4214a2129cd450882094c0e88f628a53173c2a18fbd051a37bc3798f4b16121adc54d8ac30a52116c12981d10ee1094e1298b349613150c6df9020959f408432a83d89587173c2a18fbd098a304a41fc83f022923ee5238acf01021faa44dcd7d11360d220abc15702c6061236ecb57082e387a29fcc1f078e0d2225ac517097a2d0a247c6ed01f5122e74d806c81f7145c7e68caf0d763f442f185d7064a0c6406b8a470a2e12f407d846d81022b3c65d40fb8fd603ec274801302eb14c421040d7897a13ac0ba80d688c31b9c4f4445d8a4a13047ea44478c2638a2213c1cd11f5108e3168e46878f0a4c43c40e181c20f1c22a840b884e27ea1e3c6750afd0e5633c857d095a0e4e1ef842886ff3004644425b8bae1ae20eec1a71ea5049e2a18b0913da0e54520411f8862103c232411780da2ad458d40e78652011407383c7024e1764827811f00da045c13f8e4104b61df40bf8129018a0774218803684b712d4826865509261a4a08bc1170a460f1c08f806d024e011419485d9209e096c062903d001e232c258843506fe129402281270bb20ca4827825b018a40f4333800e84b7096c1e3811f00da049c2058393086220aa205c40b10550e4e12d83c7023e01b40938329008a176482780e710560e4c81d811702420f1c08f806d008a049c2ec8465091e148c53b837f0652413c2a583930b2e108c15a81e907360f42211c25b023e0ca45618af9138d096e1e3811f00da049c19480450bb2413c223848b018a2164218840b08c9047e09385d9023d049e1e3811706520114211837104b6118422e8127208201b409081a51dea3c8c7558eb0824f0dc41948127164a0a3442c87d7090e3f8a093c37106520484093827707320f42093c12106e20ca436e80c510b204841b8801108da1f5c29f81268faf1a7434f83f08a7f0dc419481f90de20f6a12dc423078e0ca4022825b04f209dc036848b018a2164223840b174211941f5853f0d411b76378839b07a914fe14482ad1ed9122e0738329008a2c94619828d02fe0e4c42c425b8652011412d8208888f0dc4246848f0da50e4e2058011085a412212dc0e71616096c1c94423a08e045a1e3c0e70652033c0c08c3287270ca402287d683bb0ca40228fef00da0ca4022827f096a1f2c232840b006d045e0738045065204bc0628117135e13ec2178ec2823f069413c853e822f045c0738045065204bc062885918ae05fc21680110732039c62b8045065204bc062885902fe10b4008827706e21bc408f4117808a0ca4073812f018a045c42c837103ba01b40d28ef504f2397c29f85d903ae096e12e825b0dc10776205846708c617ac2588f5b091a1b4a08dc4950a6d045e19480cf03023132073c0e701e203bc075803501d3130c80640e781ce046c194804503ba03a41448423088e033c08b83c706e23a2404e81a503f201b41e8840b072610b462a43c7888e02bc0ee82890846039c2f685eb0b3a0f1a223c1dd061226ba211c11b01a62e342758e7b09223bda0eec11b084607740698b8d02fe13ac77b810109220a3473d442382360ca402284231c26040408b828d164a26ba211c32902da05fc211853506e21bc41ea442387ee26ba1e3c9cf1caa26b4352881f14e6133c4cb40e782360ca41e3817f189a033c07780e701da01140408e0f02d205b47b682ad034a0ad4036848d091e0d243698972878f039c08d8329008a108c6269043088e230c21684a3006a03a40eb8209079e0f1c36e44478236410c0738329008a09dc10481c9207e111a211c0e702360ca402280c5019e045c04e842308ce10b421788c3020209dc7d34423813a102c1b6806d04f24112073c11b065201142ec904f01ce230c21a904308d2119c06980c5013a1274207842316122bfc08040e78bb20ca4022811b01ce05b40bf8079189a10c4067846908ce122c791c36d1e4601b2827c1cb04ee0822826c435209312c423248cb9d0a106453b411b86520464291851d0236412446586f1135d232e15f81a507b60f5413b839b072e04044618e4f051a2c9429a816100da12c44e3866308de232c252504b8dee2a52824c371208f14744d75045a08a08241e882d303ad4116041807f04ee082402983d0a0870ca40228c4d08d2119c0c0848b20830db4711806ca07f03ac2178034888f075c041807f088e004c080503d81ce40ee0bf8c32a073150c2e5856e971703541938525171604ca51dc2e9037a28ec5d944578faa29cc3e287df08ae1c963928540a06f0dc437d86cca06b0d7c7eb4bfd85160ae45fe80d5047201b2819c6d502dd40c6331865d088540be2a28bd70aea06ac57c848700d940b617986a891770bac48a46218c4222ec348502b835615c24edc01113b540a63328fd880bb21241d2805c9af317346bc4ba5974a0aea405c011001e202a813c91f060e2412535c57d14d639da78cc17f1e313c7632d8f1c9b07360c40d502587d21102811cda301093f3e7e78bb2a043150c2e38592a03f25f44c687491251407628885031211375e0778dd6a03729b43524fbb801e3eea7b9ca7315de3dcc2654c2d8dc230b436d50018c92400202ec8490cba15241d3805ca03306f40f24dab919e36aa80bc95305ce24f280ac95b05ce)) (q (ReplayFast.packedGroup 6 0x1ac0d6424b8c4615146904201837a209451685af0afd0666008800f10f20d7c084880a83070b7c1788b2b1059055641c80e11036055403a8011001e1b944ed862d16f20d843d1415581c20eac6c141058b9a0f62006c011001e003441881051069051e11a828482432bf4405410586be1f6a014c0e11b050036070800d1b060044007824b0022003c3d1815501c2206c744800d00ea0bb435488290e3604841dc83bb172e051c0b8881d140a207c5778a73015e004400780390eca00cc3b1802911861df416382c91872202c04d8105053a361c03b812903860c8c689858319d90556070881b1d12003403a82ed0d5220a438d881d140a207c5398b97015e0044007812100721d943b180290efa052c0aa82c70592202c04d829d00ee07140e18cec82ab0d44090800d00ea00441a9821f1a2623cc1df8e7302f2361a090c839106a004400781210e5e20c2090c00d00ea038440d8adf18320bb41c28d831d12048435488290e36209c3c4881f15de004400787630052331c0aa83af075a15047078e0313b50556006807501c2206c56f8c1905da20d41c28d831d120484354881f14e6132c1f984cf15de0044007876500520a7c7b9818f1e3e1d440aa8e130ae9055655a86390c460dac61741219a2600440078121158e066409e815315650486008800f1a2623cc7bf813d00ce0d9461740dd94021b4a006c011001e00cc3be800d0b3a12d44ed827f0412081416f831d0652063c6898d87196e20c45578838801b230c3be800d1b62038440d8e890022003c06e86ab05ce3afa06ec81f15de230c3be800d1b62038440d8011001e00e4019874b1eca295c551815501ce0ca40c087af1a2602bc09080dd05ce0a8c15084dd031e0d442338463040217ac7ad83cf0d9a20aa0aac69f103e29cc008800f1b0e060c034815506be39ec4188cb31a25295e3a58f65103e29cc4618011001e00e45a38d87106a295c4188cb31d7d2d1e4618c570a3a20d2551c74b1eca230c3be800d15451ebe3a587af1ec92a8e008800f00722d1c41a47af9186003c07381810e3a3c4c41a474b903e2bbc5398e890022003c01c8033118620d43a58d8715460ca441884cf099602bc1f9840302523c7c0c08fbb01c2206c34d869f0f5e344c7298bdb053e063c2ba8ab510712f6e008800f06a220ac3788ab50d992d0e34f8e5e8f5f1a7c0d48ea48e9720d4224881f14e603847448011001e040c3a588310a5e32cc5a184cf0996344c34f80af080638a4752474b906a1cbe25e8fba896b038440d8011001e00e43be859d0b66169c78f807707b3150c2cb42e597b60a7a125cc190f45091e0cd8bce83eb1df414e880a81c320d40078011007212d4720851b0a3e35ac76180e107b2175c39787511ac903867208ec30d5e1674172824b1b62003c00881f5002a146c7b284ad0a3e361c25a88311d1201dc07087af0bc61eec2018b4b0996184430a86130fb220ac22b8a8f0d9a01d41a88371048e344a070ce410022003c25a8831049636c403b8ec30b3a0b9428f8d870a363d940fa80151d121d943b18029007a0bbc3e181bd00ea20ac42c8d13017e32cc65b874b0f9e1f540c88a4d140a2aec3e282c703ca34bc0704ec39ad60b941258db11c82147c6c3851b1eca004400781f5002a3a2479180771d9a2d1417787c31d8601d2766c011001e35ac0fa80331d863e5a6b5c2e51c82003c00881f5002a146c7b284ad0a3e361c25a88311d121ad43598d6b00ea05e47918ecd0f5e2dfc2a08d130fc21f4c6594f23801e004401c877d0b3219747e54ecd9ad601d416f82e51c82147c6c3851b1eca004400781f5002a3a243e180769ad7390435a851f0a36003c00884b500720cac190872f1d9a107a172c24b1b62390428f8d870a36004400784b5106207d400a86eb00ea20ac42c8d1305ca32dc0c78d6b06561ad43978cef1f9535ae3718011001e07d400a8e411056147c6c384b51062092c6d886eb00ea21646898cb30fb22a3c12383510d9e1b3424a853700ce1844426851b1eca3a2435c83db0506178c2eb87bb169601da125c00f002207d400a88c30efa092c3758075062a2cae1cb82da84970044007824b1f0a1d4634f8fba8497390428f8d870022003c25a883111861df41398d13017e07d400a851b1eca12b474487650ec60c5418c8075168a05e4137803d0b862cac3a8874f17461f143d487e116de1d2422a888718f238bc113824b06aa35aa761ce01107107d641a81f510713afe689885910713a2627f8011001e3b0c41a4e5f87220d22723c3f30ab53906008800f1d8538a60d48f1e96ef18b45bb4e138a8a202a708c06704262d32629c6fd18a5383e7bd8f81078137be1768e4496b70a245ad4dbf854e132a6ddc0bd099d2b0e28b83271716034c561812f02661bec6dd4bdf864e0a245ef8ca302ce3bf2579caf30b2d23de4f6843d039a17342a188f71f7935161b8862d0dfa1b32644c491057a3a1c272853698ab0d7c2744c3386323172609cc0102be15342ba849107c63afc0364b35897e10542768c010ae92c6e4ef850d0d592c2663087c384de16a4256803d02f215043f087e30ede1f0c5d18b9308aa15ec3a14ac3897a14945c58e1f1c22124429d4a9b80ce14ea3b8cf3512fd14a639d811288831344153c995080626e2129c6f304a6150c2e78f4b16fe) (q (ReplayFast.packedGroup 6 0x130625680108927122c27f8db31f45122e2f68a9e87ef14d437d8c35092a0d841c88cde87a30d7437d86c88197032c03c436f8a3e1ad428b85c9051212a46f1856b09e2157213bc97d109225fa006c39b073200320fccd7300fe3e1a0fbc16502c1055680e8dec81fb152432e80fd0539050e2a4848914aa1982064c59303de166a01bc06900ce0dbc0678e430c89002618e8371019205540048629140218ac0c080cf19aa0afc145828d00f20fdc3618161006e0f440b58142806f09dc0fc81f7006e05a409443f787b60f5413b81f903ee371c01b415586e20c7413f86fd15da2a540ac8ef880fb01f4352400980120dc41fb84950a6e05747218b4881930dc418e86f101921bc41b8831d02aa390c58c84952082056454a8ac11691055637880091aee2c62064c28d164a0adc064823900da125458c407b89fa13dc21b852e806f15240078fc91b1d00260048037092612540aa807a88b31bec5534155819a1304276407b80f2152c25f86a080f301e403d407d9fca3f9a01bc31d18ee0db42454009863a1a7414680091f7a116401b807d082a124c321904101a60ab42c8407d806e002422c828d0d3a3ef434f831d14ee18ec13f807d091212547fb84ed01a60ab4437407d806e002422c8a770c7609fc321828d0d3a3ef434f831d06da410403680d31fde01242188ff70b263f2434387a2806f002422c828d0d3a3ef434f831d155e380401b8a771692055431f90410472034c03e41558d3e1a7424484951fee163203ec63f04f2082c0248ff71f6e11da01bc31d082a124c5a4863f208208e4069859080130c742e985d90b9a00dc249807d00122d2482080d316720fda004c155001101f62ec85cd092610842e9863b1b321114004858b01a6012477a40378bae176401b8489092a163203dc07d00f6003a2c6c28d0d3e1a7443c83f11bb63b4201bc5cd0bb2174c18e80370c762d2431f904101a6012477a858b0de21b5a01bc5d9051a002406a80d300da012477a81cb0b1a00dc3eb8473001e0e6c42447a387b6059c1c0445980120ab434f80d51402034c0668549063a3ef42c8845900da09e4105804908623fdc330c5fb0b251646249840d00da012457d44598a9236f434f806b091236941f88ff70b22012410340098a9211643d18dbd00122d7433047a3898212fc7de4661863a2d4c7428e7b0c8a193c6d2400988b20c745a985490c462804004862907962c9415f8bfd0d3e0a3443c886109da10341f08fd30b2e197c0f487a102fa05840b583d088b32f0422c85cd0ba60c745a985490ac219143d184930cbe13b40078acb097e01e222cc5cd0bb2174c18e8b530a92020c33081cb08b21584322849309da12fc25e900a88b32d4c2a4862907962c9434f859b08b213b23d1c5cd0ba60c745a985490ac2191424984ed098212fc457477d89de13b425e852c8d27193c2a4861f0d26120c30346c18a0e28c232bc32d0a3e1b0232ac6570caa003a3b2c5491ab11d8e4cc85b3133d1d4e8018ffc8ea326f44ad892d037a39223a5cacd0dc11cbe1868ca28ce718b43a9466f874a0e9c5cc800e81fb03f430745839c2e23dc0e689ed148205b416c843d1d3915a62dc82d08a7314e43048607151a01ac52a45398c4a189c52a8a8d0c1d1376016802f09930b2c44844b58bc63d521ecc5e5161d00ce0198aa6879f170c55d87c51726312c22943a98cde19cc1e0436b874e003a117c3a90db507d60a1818702c106661908a8080ef1bb403b419389ee146c0c94183847206ba0aac0d51401048627384e9092614e203bc12106ce1b34367849500720a2c03b8bd100da30f404f8b6680ef019c03b412186ce1b34367849500720a2c422822f00da01de0ae84c880eb0a2c1b38327056e0ae406780c500c208ac03686ed0d9a1254367406185160d9c6218e0880730d9c36686cf14ba2ad431c815319c500ce3768321206e0dc41fb803306e240dc19086ed198a2ad42b48ed880671b6c1cd8399109a0f6c11a8282802305e42878540801f00440078039001a07d403b402985460a7c0a582271bb90056594855717f60a8c0a5822700c100360068b4501c2206c2d78e8900521aac00a881e805300345a280e11036230c008877d001e0c0c0144015802a20e2014c18300e9005657787ed0022003c0aa87bb01c2206c0068b450b5e3a2400a8d1305fa1aac0cd8bcd053e209440e861106a22aec50286cd0f461bc460c8075037a36141d681e0802b1fb40908011001e05543dd800d168a038440d885900ea00a471588290e3615e400a8199051200344618de3061a361c3be82dd070a038440d8b45001e004442c8075060600a401989db1a2a2de20ccc0e1103600345a2800f0022216403a83031d121e8c1b3828b10a22f4c0578b97106100ce0068b4501c2206c461877d05120b746f18385061a34146c340158022003c0aa87bb001a2d14070881b10b201d40148e2b104a2e8c2d78579007200cc0c78ee5035e342c035837707e611d45bc80150be212e440584650c163d94323874882ab00345a280e1103616bc7448011001e05540cc88310d4a207c4128a73157620ac56f8c1905e206f426780af06d621641b3885100ea063c0f0826f1786276a1b5ce890022003c0cc8831001a2d14070881b0b5e05544f383f31056202c1b2c6230a8a092c2ba8475035b) (ReplayFast.packedGroup 6 0x124e292832f1bd50dee0348b491dd50ad621e8c6684bf056c11b82b506f503ee4b689c70dda124c07d425b865e096a07dc96d01e601dc37683d113862c4c4dd895912fe03ec4ce86f904be3b0451e8af91102147c4d44a3d928625644bf82e112220cc428286b90bc22c6a37cc9bb01e625b43768b1312b20f444bf80771286270c4d9883d125626ec4b686ed1626256407d899d07a201dc4d48db50df103ee4b6807712860f444bf80f313861bb45aa89b3107a24ac07d89a8907b09bc0de85ab05c228f21e8c6ed107a30d41c8849507a128f60cd8a3d03c2191c3b586d9140a0e1450f4b5598160f2c31c8dd484bf097c605488181e615e4490804b1f22270c160899d131e24ac4a1826f037a1bb435d83311d8212b42808b530ef222047bb4b4781e6270a440c6470c221b64366838506a222023bcc81317461e343bc8b4696a71bac7e74b478faa1f8c2678541015e37ca5a2c6b70c5217ca59cc6ed176923f6595890511fa23fa595cb2b05f60bdc48f4b2b926e0c0448c4b1b925624443e1898e90d721ac36b4adb92ee32cc4824ac99396261448b84c1132929e63318665001d21be4e58985122e25244d18ebb132a141405f8ac887331b6c1cd8399001e21f45d6896c90cb2a0c3b94835898a13d2322c415148e029c43240f5891e178c7cd80f50c8a151c569804910de29e43118cef0ade104c1f1883495a7130c28d8c1690df123c4ce85e31f3621bc07a86450a8e012453c86f8959305e437584ad09822b4c3f087e30e9e2b6c226811483f325f448789bd1336263451c81f894f3178c7b7832516b529d60578e7494732b2426046458bc6191424787fb1ea225b2321c5e31f363dbc19286428c8b123c43785e31f3619142a2899d00ee1be23fdc6ed09151be607989c30ee224444a18ec10a0a32cc53987df0a821bb42458c9e8c8b191403c41f9921e32cc4a040f581ea07ae376849281eb150c43785e31f3603cc0f58c9913da13144f78049154e13f43fd807901ea350a0f5c0f3091e178c7cd84370a8610f43f8818f035207ac21f8bf5009207e416f89650df2240c5db89348df31e14541869883d710dc24785430bc610f43f881eb0dda096a34cc965120632cc49a468d8a1e240a1e4c0af1ed103ce07983c90d1a28dc1d186988d171b345528a388d0b29444b643c98df21b5c328896c86d702fc53c42a5946e380c78e836a815b02b403c40f38df203cc5f583c90c3a25b2079c3c90df203cc34586d681e70f2431a83cb0c3a03cc12f896c81e71a1437c86b9079228dc0798a75054a1a66007865b147d0a9630e8aed02b2054c60082a506622c1c4b642a587360f5a079c6f9146e0f2430e82a50cb6003c37c86db074625b201ac0f300691a161e4861d00ee25b21e4c6f90d961b340af86b7079201b41198b1a87931be435c815f00d63d0c298848d07921a6412f868506f52c6e25b852114712c4628d85d5086e1af427d8dcb1a8603bc1984b098db60e6c0074afd80f2003c620840f1e5d2bee31188c31a2d2bce579859290ff3a4c70884a110e1046e367811b0d99213637d837116aa40dc5e8862b1099211643e887f17b2003a314c62910892be63768ccc954f150c19281a91af2082c11a8aa695bf033c6864aa7835236da551cfa109ea13ec0408b58950317244b54a5792c2240c48e8b0912c529062f18b7e94731b2c64d86cc94630a3403c49fd870a34124edc03b08c523ce06788f291ef09bc51d48f3861a0ae2461cc890da5002e01c862314d22974005815f205d22be31c902a90f31ba42e28b1a8e93170c3a4486f8df6312242cc28b051a2be41f1807884a30f541ed8251050521360ae83211ece318a422c5450c462974365815f00da08dc6098d2c9073220c30448358a8a18347a78883183e097c68d46298c521b2c51c8491049520c618b8dde8acb1594276482d8a423f5a415c8710942182240dc54502123294149c293082a01e2083c2f5020d202e2628ffa8fb7146c3e7c4c509ed1eee38383fb0e551ebe145834c83271824250860c829f0a2c0c9814f0f47152426286a089131824307848908e9064e145821507420d1a0a7c28b03260adc15c8ee5068e0d340b5814e83270a2c18787a31dca0af426286a10a9a01e404e809f06921ebc007819318511ebe43e86b309ed1e8e1a3834d02d6024c007866310fa1acc27b84fb0d36127c307414f813e053c09e44c5898a130c03c46c984de16dc0f046b58a4a0c9c069812e8d0f0cb4540466193fa3342322c2931c49190e6ca80488c77264457089b484bf14d4376825e8b1b121c52a44f18fda29cc785449396021b6c1fbc3a30742003a12fc25f0db63c5c43e899c84bf0fdc29a80770dae2c4c36d864704be0e141d1800f0cce28dc3318493127a13c42c6890b1d3e3d8475789a50996164620189888b1b1f3c3ea87d9149a28845d18a8f138624441978f610d7225fc4d2859d114a1bac4708cbd12b226ec1708f1116224004663873689e3040c28284f10bda1ae416f8cb312fe1f3c3ec8a7302f2281439d871b0fbe270c26e80010dd6316c2a083bf06aa3812249c48b092636d4278c4f10fb229cc39d871b0fbe15744e1891112fe3af4031817909821bac000802d129e0efc62d85411ef6087c7be44c18dd613022aec94511fe3d0449b84c1127113c64a18cb31221)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d403c413b827601e207bc0f700f1031e0638078818b031403c40a1814201e2055c0ab00f1029e05380788147028c03c409f813e01e2054c0a900f1026604c80788027004c0a0413d802604f207fc01301fd159e494890f131a26f4423897c88f70a24262847b0ace0b5c3898ec909a9189e1808dae8c4b0c043e14567874e014a23dc47b0512131404080830ace10cc7678dc315fa27cc0d481d28acf13142b380f71f6213522b3c47b0092020c0408289098a2c2c27b8bbf1bc606a415b852f101e3e0c3578fae88f70a24262872f01e20f0c1d383a51be22efc0e9901300f1110e219851d09f50a1e1cf896c8487142c05f8b1e819f27c435385af125900de1438623139a090c4d185030c460a1c4e680371382090c4d1861b1d2e272c2d386110d4a20945d180cf08f619e43238d38819f188c30d89cb050e27344e085a7006e3a5c352882517461844221867b019e14d61c28a1a819f188c30d89cb050e27344e085a7104a2e8c30880371d2e19ec32488290e362f5c4c280cf11f222f443d81450772293c4a483530e6d13ce262810a819f0c0c18282ed05f224c448b895f1292033c73a44438c4621ec47c8bd7028a261430d89cb117a33a21cac3ff13cd090e3118037130a186c14389cd1d2e2a044e589c10b4e184412184ff0a32145448b8701132a0c14356882517462dc4135c6470dad090e54084bd17ae2b7420d841509ea07542219031048500de54080370c36188c1438e55139627045eb861104d60e52121c2431add0e5625e89cd0b4e0e5456e841b132a2dc4286881315b227921cac9cd0b4e13fc28a8535132a353c412426b897a186c31185450c8e18f450d8e61183a0e6c1218c0d09fa14645a042438a8a14e201bc61b0c460a1c4e68a811caa272c4e085a70c22268c7368825174628b401b83851436140c2d389e711f222f433d82430e7229641ca40378c46186c4e589cd0b4e395473688270f12207450288251746207c53989a3117a21ec5eb81450c4a184401b8181122e159c49884f304d500de31189cd0c3639544e585a7117a21ec5eb81450c4a184401b85671262189c135c67b04d63322313c61b0c463954279c647139a286c7308e8d12bd00de28184cf015e0eac4e585a7117a05143088917006e26542568b7109e6150201bc51d196a257c01b89491dfe037c7468c57126100de01b8e8d1261159e2858bab099e25240578e8488f711ec4f3453593ca273220fc04513e90df66788972850f188c4d7826181b601942f18a4f17ae0514311861b1f36098443d89cb117a23e44a489a3122e141465987d914e61c6c3ef8291130a0a3456482f70a82146c7ca84ab12be33a470742618dc6312473741f98e160e1c39c41d5878e042206dc0650bc6293c2a280db06be2a047cd851701ae30cc20a81d5148d07d647d8cba83ab18f46d484f481b7178c1af882c80cb228c0ea80db0c461914527861b0c2207d41488e6f0bc216740fc8065009625244e089a312be24c44ca898505c609820fcce6f11fa07e47d189cb126226544c287c3122d07d6311854503ea285a130c1bd04de1404256877916dd07d652781d50c46151434f83c7194a0f8427a89ae83ab036c3118645149e186c2a281f512422a0428f84c50d420754357826112e60f1c1438b411be10a1e2a2829111fa186c3118a250c8e21ba130c5450cca107c6528f5d07c637da0eac6450c36293c540851f0522036c1988627050e188c43e86b914be075416783a10cca085413042cf9bd20382148c6f510da1b5c36d8663073603820fac51b1501036e0fa86230c8a14d45278bd70a8a2a04422851f098a1bd43598b891d960df406d41f5950213140fa428d930a05e448b41f5908a2b0c31186450a6a293c5eb854517121a841be829100f20b3c65285e10d620a3406dc0db03ea01fc1d380f919e50b3e2b383e10d7a0b3c27c4ac38dea2c52560c41b194919165eb8545150218f425e85170c8a2b72513ca2701fd2a0631189ae949f188c527828b12e5297e4e58e6f0bc23e8c52b8a80949f188c2a28a178d42276e26289ae9147188c4b94873959631b403c46b58366166a039cdbd00e51a3634689628cbf1c4c03c4073801e197c039406182ba0f2c066822b00c103f62a4888b01f900261b880090d9918a634e8de288bb033c184416581a60c22032c0650a3e26aa075c0fb158218a2032c9cb02ca03ac03286ed1b662a745a28b46851b03c418d804b1d962f7c731416593960594292806501d625bc3768b551f5105962928aff1b65040606983270a4a012c5c58be30d6a059422e88730202228c146841d1b1a3d1c15d487395862f1a22ec6b5064e14945f1816508ba387c08046dd81a639fa222cd41088a2a14303424785c61694123406580ca0cb42938a5e80eb0a2c36e8d8c80cb272c03a89cb0dda272c4d58f9d125a260429380eb137a040c64886b7199a256c2ce89b512de2d1c0de885b11e222d403283f31396066c17a844906d2267c2028873028a331c0608bd114021e0c5278c1f0d962aec212848d13b6392a439c8f110e61cb465887230aae0104581485b85ea065c42d826880eb251403a896e86d316141b48a1707961b2a2c2c6cf0a662f42075caff176a03ea048c0910b0a03ac27c4aff8dda272a51ec5d516222bfa440c4c50a3e32a237cc0d31b3d) (ReplayFast.packedGroup 6 0x2e2e2df82d0970f0d7c46180d309d92dbe308903894531a745144b67818e13aa5aec23702b601b258fc5450ae215bc4418419081e2c7a415c54519de188c441856f1056183254fc5e1153d21c62a28cef0c463d3c2b788710832103c0418861163d2d6e1af84e696b30f1c35049ef897a27ba59fc289167e28c225fc4bf09d2139c0688a01181d280e0698a02969306f4171819b048e33aa5a3c549097a147c748843d19752d160bc830102252cd606f84f6845b08b43054b1f8c121834250847496370c9462e41238bc2106c5568123165d2c461a88ca08cdf19bc5ce4b0b8f121302581c97f131e13044884aff8982243254ec4bd0a2e30c454e84ea95fb152c03c46f9864e14945c586f8957f143c3124a03940606ac55f84eb057210545184a038576280c15f41ad88361784290846b08ce126c0d64af9878e3fea501c69d166a28c2461c3cb06ee14cc1e58ab50356230c15e869d146227f620a857491870f2c0d58533156a13944fe456596aa0a2c2b283cb0d8606ac46182bd13fb1a1c2ba456585160d7c5598ab50c6e035473c85650d41224e30a8a02910f246c4a7874912991a1628e84f481cb252448c8685128e03944a088ff126624dc7c888870c8e251c49b8919146a1b844fe8944910f16bc49988ff110e24ec28586ab104a28b45d94887926606f449b8887112624fc3748e4891272d5449a488792661b8c3778695128903964a480e512791d3e6f4800e81cb1a144a388ff126624dc7c889191192212c4468b85128a09bc2e086e71e0e05e46828e5b070e2094413882917462aec3c4871b110e1574072874f02961c545cb893a8e9f0d646948e2f17b9039621b85c101ca06cc14e89428d0b0cc449989371f22246434288ff126e224c49c803d192a25140bc850f0b8615743f087e90e9e1dbc38d811317260b0c63c48938baa1af428d893c8d0b224c49d8919128223fc49b8af9127214243128945059f0b3c3424af9866224f428d8af891270cc4449852115f31aec3768948912724cc48c89371f220cc4449893d0a2e1af435d86f30be5224e4a081bd11fe224c49c85b1007a24f45568a470bb6037c4a28b931b9e1daa048c69b01212b664718dd7001d2b4619186f8953b124457a4a818b0209242be4a75861a3632167c6f31d6e37341674a69818e04ba494c42f081a357a467c6531449225e07b82d30a96166a447c0bf107d21361cd8da0908f0c5c078866119a210f46ff4779882e13aa300c6f70ca61802382c0a502d204f234cc6711dc63c3a346c729088e06742ac45838922108218dc31b112d0f3e18c85828047130401187e2804325cc01086ed176a25b2032c3011725008e180803d0a862aec1e78c9d170d008601080650bc2008c54086b680cb1a144b78065109a25844b188cf004225ac4b3888112ca140448184c10c4a1f8448e87d30d3229d42674065925221344b0894b0d1a24d4170870512c6233c4b2850112d600842d484ad12ce211c34c84cb15a2147c1f9891d009625b40de826f00ca15143bc86810aea191c41c484792d6258c2d4884d12c21f545398ba30fbe1304481897315a22f9432388468d1b1a344b38a81178d1f7626780af064e223c097817101be1f742a0468d8d0a25bc42689610e0a00844b580491ede1a320d6c41b1eb612e40d68576919f2a04010896d167a25ca426c29112d920f65ad8e750d0f151c03c45a58982258a010c5a50042259c24789728b4b1a1401085a50be62a0465789668b4b1a1c4b0896b12d224742d280210a4220f44818a810d76324c54e82df12da252c49a88cf1b5625cc3b6858515de401a41eca810d0e00844b688450a421aec4b68103066225cc1bfc58506fe29a2343c0210d0e25ca382c6eb12511a2e1f980d68d0f2f044b64021804225ca011c51b12cd00864b6896915b2008414880228167149c3434023926a25944b580f312de167c376885311a222544b0868b0dd620f43088a0112061a640a28505017e0bdc0bc87d30e0a2be42028ce8804325944b5896915b203cc4b7859f0dda214c4688895109a3d9c6628961123a240c3758179060209bc2828af90fde1f4c3b78c81099e132c05e80b307fa008c01086270c2a06dc6c94af98f522c141df4ad992ca25a44b1868512de2b6457c890312ca100c2658a7312da1f7c260829112c12be64b389650d0a25a44b1840315a217cc62888811d6624d256cc50112c524a6494897295a325cc3768db512cd20f64b7896b0dda32444a58af912d23a7c41e891c9597073406682dc8fa312b45b88683048a1cd2136c5010b6a100c30a826d0fa220445b74aa194620af2540c6ed12e5297e28d8ad1008e175421b8aa11545295e30a819d1405049e2e68127173527d628e8ca893e702e4151492981e625ba3ddc5570aaa06543dd49218b6e09bc0a4886d0e6a111c5ee48fd92aa16cc4ad48fb8a960272479c51514b5161e2c388a386be1a8241fc83f099d21e625689ca8483168412047fd9dce1ff2437c6eb1ef11a363468a5690db1bac80848478dd63e622b3c9210acd1896375862480fb1a8c03e43958a0e0e5207ec65d01f920b60ec88788f8704ec7e147498dd61d22397c59f1e211c4e14488f28d67167c80046af898a3b7a33cc2890e5d191632e8ba8828312fc68040cd9bf237fa03cc0cd00f104e609c8078826b)) (q (ReplayFast.packedGroup 6 0x1bac3768501157e3bcc47088c10fc222045e3876f119a0ea446443b791f206661e888d0820300cc46c806f009e01340288115076a23e407988f103b20edc08088c111c2145c0cc8abf11a9040602585250df2040437d8af6876f232422c88c105f60eda22cc06f009e01340288115076a23e407988f10b56023429288e1097a32ac4668b4911ca1bb45aa88d0876f00cc46c806f009e01340288115076a23e407988f10b56022404588c10a1e238428b83b7148e1f2406f8528806701bc027804d00a2045447c80f311e2076437684590dd6235405980331182232417d845d09072f04401445d8112022c46e8505111d116647c84590c8e2f9222cc8f90dda01bc027804d00a204541da80f311e216ac0ec8d4b102620643b78bb10f1211645d988cd1922230422e88dd0a422bdc5618b2b1a911176045808f0a0a150222cca9f11c10f160de88cc876f355434588e0875301bc027804d00a204541da808d01120b8c80c411580de0144026804f022a200a190c40d09cd0a0617e82f111920a2446642738b761aaa126c35106e23d6446a4115822a23e208cc5030a1a144446e88d9023223020b6c16d0d4d06ae2a4864f0c1105b65308ce0822b05b44728549022a188c2b781ab115e216440588e0839f33bc45786230ade3d3c438848510860f2c77541ab83b204540b6882b11c905b60d588f102da073c37588d4839f05b40d588f1039e1b9447a41cf822a09320b6c115039e23d412688d504e60bd4174816d119109ce0e788f504e601dc4684273822a073c47a824d11aa06ac47885b70aa215240ec808d011e352455d876f0f56204c7ac86831a960d4430886470da6164c2c68606849b3804643845905be0cb446e88c9104623020e7c1ab11e216dc2a881d9011a023c12688d504e60a04353882510522e8c55d871b0d06352c6a48611039e1b32140c30705e20bf446088cd119211741b88bd084e7093437888d4849b06ac47885b7022a15240468089011e0c0c23089eb104a0d445d18abb0d06352c0f286110c8e06cc30386d30b1a16620d5c11503b21bbc2a4864f0c3a182430386910d1e1884126848305020dcc6294115822a09cc47a411591f2045416f81ab0a920764181830705e20bf446a88c1119a23241b8830916a20a2415b8a0110423b945f18beb0b122d32139c8f9022a06ac13988c9064205b646683a911aa0c040b643a986e2321c81b86fb0612046c0ae8bec8643076417782e9118223545a88a01206d09ce08a82e305f623340b6c8c11102238208cce3d11c1045608a83a911ea175446c85010a1e237446088e1168e234208ac3a911ea175446c804f00a201bc02681ab0fce16740ec81151a921dcc3e38d550806237447c88d10dda0da208ac3a911ea175446c804f00a201bc02681ab0fce16740468089022a06cc0f287730f8e355420188dd11f21bb41bf4115875223d42ea88d90b9e23c4027805100de01340d587e70b3a1524044808f022a1dcc3b787c71026355422a8403084a23742cd86471a961b8c0b64115875223d42ea85cf11e2013c028806f009a06ac3f3859d03b2023404481e519c204645fe818f022a0af208cc35117fa16742ea88d9031e046446685cf11e20234044808b022a0aec19083270d62235446082730f921cec38d811305860eda139c8d91aaa100c46e816d86fe23e208ac8d9031e04642a4808d0112022c04780af02da355422a84030aa6109446e859b0202191c460867d14ca04520b6c0af0112022c3e087c914e61cec08a88c101a6333c46e4119811a0224045808f05122dd46b6830f04e60d441c2816d0576037c5f5842508aa1f2439d871b02260edc46088d502320f1458a43a98b16209455d83a88b17013c028806f009a06ac3f38d5d0dc62ed21d4c04f00a201bc02681ab0fce16740ec808d011235240f28ce10366063c1d4858b0d5620943e28bdb11e22ff415e835114f92ff614588d097b716742a48089011e193c2e8859b1a32236253ec9eb11aa0dc447c458b8d46162c15e82bb06a228745ef88d90ba223c44f588d5063e0d7c0aa49eb8dce118456b8f588b1713fc34f858b1461134620684ea8753167467081ab03b23524027805100de01343f383a90d3e28c426884ff0b1727ac47044d1815e1674044808b09a10ea6057859d19c202240d581d91a92013c028806f009a1f9c04583a909a31aac40f88270fda29cc57281151182034c46e858b0aa613422c5c59d011a023c53e88d90ba223c43728b9a87530ea428188dc8753152445141cf81160d441b883a911a906ae5ed85cb0b9223d42ce81ab11920bf40e788d90b1623d20d5cbdb0b9223d42e588d90b3a06ac0e7858b89fe2f7c27a88e08357172447a8307035623020e7c8f5011a02243558825157607940d9829c83572f6c2e488f505be0c0c17888d5119a0a245ff882117d6162c0e78be3001e0aec15c81ab06b60db410b846f0c152fae2a4859b1b820b625f1c5490b16073c062800f08e6181a5edc5cb11b217242ce854911a22f8c5ed88c897c7109447a82fd0a1a0224047845514c61aaa5efc50706be23725edc10b098a238241ec5e310792f6605284fc93f722e443b89fa97af13146724bbf8a062f1440f8a7319fa279c79f8d92976f31b403c4a9197d20adc15e82df015e2a425d4c4ad17371a945ccca670d05) (ReplayFast.packedGroup 6 0x232416f845d195e2382044c06f00a2013402780890fce022c2d085b311d223c45c288f88117022c37182810116045437488d4822b022c4688115024e180478283910dc6188447c8c0506c21b3424a808d950e14da045c04f00a201bc026880311a2023446a808b10ae23c2046c04f00a201bc02680890fce046409381b3011a0ed47248647022a3c1404588f10d4e20a438d8f59078a23441a8838504f22af2046c08b11e2193c04688d510820f12046c8d1006623142e9827f0d2632e43278549024e072c7e0806d11c20ad46ce8139071e05f446d816e81170464027805100de013404487e70d4e20a438d85290c8e0464046808b0dc20e141df88d507222342044c127022a04640378051009a013c0b688f10dca068c04483b50b4e23b42a289f1104a2e8c6a586471e0a1822044c16d11e21b9409381b3022a233408c808911b216fc353881d140a0b2c06f824d09fe2f7c27b88e0849b05b447886e5011223642df8119006623142a181a30d4e20943e285cd1aaa0fcc2b74089806623142a181a31af223240b688f10dca0464044808b1a2223742c588c10a162fdc05f8ae8834705b447886e5023202340478611049a23a415285bf11b2068c3548825174619fc3238d1d11c1068e0b688f1054a16fc46c824d11d2068c460858b91c2120e26284370d090a96308816d11e21b9408c808d011e2e64353424d8c2205b447886e50232023404785a7173227c20d1c033118a179427f806f00a20134027850b11ba40d4401416d823205b415288d5034623741268e44834705b401988c50bbe0464470835f034600cc46284ff0a1a144446c85cf11810a9637b82a511f10e2e1af8adc854b00cc46285df0c5a369c61583730d9905b601988c50bbe1b8c37488d511f20a9413f862d1e860dcc5bc4127806623140b688d907161b8c2c5848311ba049c47286e511e21ba446a88f9054a09fc3168f43096d120e1c5806f00a20134027867d11e21b9c47c848311a919f6310838a8b170e2c0b688d9006623140378051009a013c2c585df0fce049c46e86218dd2235455788f8824f141c093458b87161b9447843a9918613b420e841517d22a821c5c16d11b214341d4416d80de0144026804f10060e2c0b6865d11d114a608c85b313d2299c6a5438b806623140b688e90bb201bc028804d009e16542a4880282db05b4294428191e21b9c14088d482db046401988c50dd21b9446a88f111f205b455783d107162322294c033118a14a446a858b0bd6188429488d50b160464046808b10521c6c1df83851c0623e2310c1190066231472286a90d4e237427f85110b422304470835f11ca173e494841b16cd16ae1af8d028b1b1a1c276458b91e2169c46a8119011a023c1e289f1070a20945d18a1b0d0114a608c808d011e234429488f10b4e27c44128ba30d02191c2c4c3910dc114a608c8033118a022c04783d1118214443f286a887a309fc1e844598bca06a415b869d163a28c21e2c115119a04641e243d186521f2a1e2ce7715ae3bb21dbc13900d909e630e88f8822b09e408a88d50dd20ea608c81a383461aa21c5c45d11810a9637288f111f218b44194281975a234213cc50311c223746558eee824f0464044808f080616e47f586aa8233046446a82ed119a0be446483051182238433c839f11a1046647c86f1024e0dc446482e70231049e01988c5054a09e414088f10dca023404786cd0d9e184424a83cb00da23740ae8503173616fc2d985a7024e236447288e9119a232c17388c8854b0b7c0378051009a013c5f988cd05ce0bcc46488c106e20f6c0c08bd110050a0614088c905ce045446642818066231447c816d8dee0dc4575904a824f00cc46285bf0b66169c46c88e511d20334093411597e623e2080c4c3182d00ce01988f502da2354181806f009e01340288115076a16bc08086e90d4d040614088c9006623d408088f111f21bbc037804f009a014408a83b50b5e209455d83a9054a2332140c03311ea05b446a8303020223c447c86ef00de013c0268051022a0ed42d786330dd22374353824d8a06068e41387891de505b608088f111f21bbc01988f502da0b7c14082fd060e23244608b1906e2334c366416d91f204044788aaf11ba00cc47a850300de013c0268051022a0ed42d7808d01121aac4128abb03ca06f408ccbf31199040647c806f009e01340288115076a00cc47a85af011a023c372810111aa1bc408c88c905fa27c44128ba315761a041d486470dbe233208cc6f1006623d4372806f009e01340288115076a16bc046808f06e204643668ef30c222052080c03311ea1b94037804f009a014408a83b50b5e023404483030202068c0f2816d0789068e01988f5060619b4037804f009a014408a83b503b22aec41280ce82db232401988f506061b94037804f009a014408a83b50b5e0234044808f03ca33840db818f02da068c3ab8805071609343d58ba30c322f721c5c16d11ca0a24037804f009a014457d880282db0a2401988f506061b94044808b1aba27ac413835115ca0af415b80af061a3b844604101806623d4181806f009e01340288115076a16bc046808b011e2dec412882902da2e8c55d871b03362f741d483bf0c320e2c3af8808806701bc027804d00a204541da88f901e623c42d5803311b2040446e83b711aa))) (q (q (ReplayFast.packedGroup 6 0x2234281817d113a379c2418891110a3a847c4417d801a22b40b688b50ca628d445e416d816622e42df81b0823302cc45c800d115a16742e985d9116a06c444e40098de20022018c8a5001a22b401885d9019f38dc45840319142003445680b3117200ac018889d0a0e033c26587d50f8a114c2ce85b90b7e22a445a85430352194c0289020819f003445683f3080629dc45440b3801a22b40b68bb51161003600680b3019e22a42cf8118819f2294006817d0166167465788a1005e00ac0168a9f0d721adc44e82df09fe147c2d8888511123e4c52088911f122232059c00d02fa2294017802b1dce1fe440087ed0eea033c454819903f222240598d4d1c960bec44c8657110907e677380cf115220043c987ff0f8e00340be88a5049a1afc0fc889c849b0b7c18c84dc83f32294006817d005600c40fc41999dce033c45487ff0f8e2294006817d005600c4446819909160c9444e81f995561aec45084ff19f10666006888d1dce033c45487f90fda20040be88a50af222240cc8891061e2bdc0fc8aab0a36063c4508a49113906660be88a5001a2f1c4428793005e00b417782ca819f20043c98775114a00340be8579005e00ac01680cf111a2904444819903c6063c26481f9978e0c3c55584a8833305f4452800d178e2214520888905be0bbc35c86bb06de2242067c8010f261ffc572800d02fa033c45081991122137416f82e3101e22220ccc00d02fa229454f889d005600b46738f93110a222405f85091da5033e3c98775001a05f4452802f005632bc55585db0bc60b7c45a888909ba2e4c18a8898801b22e40be80cf001a066444288b9114a22640fc82ed05f22244446824d0cf107e644c8199110a22e40fc8825145a09e444888a5098a27d444e85ad1dcd09e640e8a05005e00b416541f9806200bc3748a451152229472286a90d4e228427f850d0b3a16bc1af889d0b9e22220ccc8b902fa06640fc889904b700ac01685110dd205e457386a8849b0e7c44a41f982fa033c006c8b10ca200320ccc2f3060a22443cb8898819f22d42d38199019e2214372851113c9033e45a85a70332229437281f91112033c17e830305e2223444c8781112107e645a81f9113a1b942d3802f0062284c452851d049a224407887ce849b1a9c73b82e71132039c44641f9916a169c0d8c4490a1a068c5318c8e801b21f400686d883471b945c54127860e0bc4093417d8362066412681a3115207e40be888d02da22e44528bb911420d7c28a8d03118622f2126c1f9036205b445c889d0a1a323c12d87be834707e40d881a302fa22340b688b90dc6229401780310b0228b44128b6d1772144445088851c7a2e2c44e41f9834622d437e88bc8363068c0be888d02da22e42ce85a70b5a16bc2d088b5113a222445481a9063a11641b6862f188d068e0be888d02da22e4371802f0062226445e81b111220bb452288a9034616742d385ad0b5e22d444e88890ce618b40d4869d1a0e15dc45083f30832140c54841a3913205b445c81b111220bb40d141b1917a22640be888d02da22e4452802f005606c445481f9049a22242d786ef116a2e4c3b5825b949a3b9a126c1b1115205f444688bd03523aac1b3889483f3226445c82df060a0c0c44288890786389c23d41b1914a22f444c817d111a05b445c86e3005e00c42d08a450b020c141818a2d110a22244128e2716da140c45041a382da22e437181a282fb05b445c817d0b4e22d437788bc82fb05b445c86e302fa226417c81a38d4e06664128a2d1dcd05f637888bc82db1bb445e4127910a19e4448410d8bc63e6c3218325035220f423d810c823322d407988bc81670464454859d0af200bc01588890be6392c6a682fb1132221405988bc823322a42ce802f0056179c2f4889d1112392c6a682fb0336226452486ff1a1104562a38b6681eb0a240e68b9d0616362441788fb057102261d1834704260d2409b806d08f204ec2a683dd011605a44248a010c0e1b3432386510dc61bb437880f5022a0f2c24684910d4213144d386a1098a265c04786a1098a273c352881f14e60d1c10984cb099e02bc08c88510572022409382dd06160092093c52b066e06a40fd85911349022605782b905be063c35084c5011e040c0448e73035e154460a844908121ecc3938041124a2a640de89528233273c352881f14e6132c00f881d140a20945168119011200cc4ea88a512f224f44a98cfd184228ac0fc82c6823324f45d5890a822b04dc06e40f587460d2409d813714021b34376854d0d4213144d6408f8b3a15bc4e8408b842604ec09b847100d9022616e82d7062e0092037c1b11f5a1822028c57307c21fc2027c5d70cba0f4c0278be5135d013e2a4865d0b2636745128020803300cc00c8d3f00850136019801900561cda019c8e1011223d401988c5009a0b7c192832f1192230447c848f08b9013604488f500662314026848f11f1013608c88d5011223d401988c511ba013c46c804d11ca03d447c404f811223d40198d9511890136201806f009e0134028808b076a168c08a8033011e140422b8ae0823301bc027804d00a2022c1da808911ea00cc462832b096a1bd43f386bf11b2168c55588dd080614046088d54822b022447a88f901e623c4375819911a9022e01988c5011223d42eb88f90dda096c5bf86b91182) (ReplayFast.packedGroup 6 0xdcc72b432b865612d232bca5904f1194e6ff80f71bc5168e20d846708d6126c70c8d5b14b5157e29283270b5d0dc62158370845b08b45664123849a201c30c40d78246145c25e80d70b46157c523846d1681048e24780f3035a048c023464d94221bb4079886a8c7337fc16e462981a60f2c36385d28c4312f469845e98a8e3b6c31445db80d62a6a2ebc28914e9174e1918e2280bf0e7c02f8b068b9f0a241858e9a8b8b01e427445af86be280a2d1ccaf091e2ab437d83308b371b0c7568a008b2f1b4c11e83ca8b231464710458f86be13aa091c1230359162e06983230a46011477b8b8d025d12562a58ff683f7106c24a848d03f6341a2bbc5751a6615da295c49700d914a62a28f4f0ae9144e76e86ad17f216fc496425f84be15d2288c5dd1a0d142e20d854507b2092a277c52309dd142620b8d3689f3135464b86e105ba0c2c2c781d289e30d7c3bf44dd938a250c173895889a307543e144c99d422ca225bcc7d125e3cdc4ae44a98982242a248c3551fb9122e29883cb06e618e4366447b83ae35ca22ec2810361116613981b0806700cc4fd4009801200cc5df44538066320a223c03300121a62213c0330d19108e00480331e1d102e00480330fa1102601980090f750fd6019800912410f6e019844687a7002401984f0878b0024019840a802b00cc00a43c380660024326439d801200cc6c94029806600a2120c033001209021cbc009006633b21c7c03300123dca1b8c00910d90dbe004803310dd0d6601987fc863f00cc384431d806632c218ac009006633a2187c03300123c32184c03306b1077e004803303bd0c1e01980091ae90bee004803319b90bc60048d2885c700240198c848577002438342a580121c2a140c0090e0509f6004803313f109e600480330e7109ce01980090e69096e00480330e2101c6004803300e10946019870e849b00cc3984059806601620fcc0330e5907ce019872a836300cc3944199806628aa0bec94d0dd6256c079895e82db3ce44df416586ce35fc08d412d94620a242cd82b503a207cc0f782be80e717642a48072824f1d444da402f805e1314017851d1bae03a408ccf1509ed044638284f881eb031478a812c805f039c18f8111135e0dc437880f502361b340c0802e82230c7c29180d31d6a00b415d80b3164a0db420b84eb09de1a6c60084871e9e271a07ac6fd1a8a2d4408d40cf924a17044d540b3805a3972018c51d12a50036518869f0a460032017c3db046a0942016ca310d3e003606984d0801322f40938899006200344568009005a344401788b50dfa0e742e38373096e1b4413e83ca805f00344568009006200b4688816d113900b60048623116100ae2df8b708013049c44c8031016622e4015800911120c1c17e82f1110a22340b28890801302cc45c800d115a04640168885001222341738891108e2292004c1271132003400488ac805b049c44c80b31172003445682f305fe2244446837101e900ae4548127113200c405988b9005a2234015817d09b900ae01880b311720034456802b0a22143444288a506be339444e402b816622e4017802b019e22242dd819b1531033e0938899006200344568aaf116a05b444e80cf114900b605988b91152049c44c800d115a00ac01683710332221428881b103f202bc0888ae5104e09cc004888883f3049c44c802f005a0c2426441b1816622e42888127113200ac01687910f262b9441481130d5209cc71f81710dc6222454a88b48333049c44c8031016622e4017802d01a60c2444882cb02fb2abc3c988b510521b944f44127816622e4017802d024e224417682cb016622e4374817d024e00c400688ad0f1e1e4c55d8829033238ac41688b5115222742a18423117906660be80b31172049c44882ed005e00ac2e08b9282fb02cc45c800d115a22f40cc8793105205f43738b851169066605988b9024e224417684dc82fb00c405988b9024e2244176888902fa221400688ad0d52144c4528715113905f60be8199116a003445681b1039607e427f8e21114907e605988b9024e224417684dd0f2620a454941b1801a22b42e987651161066605988b9024e224417684dd0f2620a4018800d115a1b9c23086a91cee22a427f85bf17c222720bec35f0061049e45280b31172049c442830504b5049e6558030819f10dc2ec8311084e359c3304031914202cc45c802f005a00c444480cf11220bc4093889d07ea335a093c8a5001a22b421b80cf0062049c45485430b962bca093c8a1016622e428180311112033c44882f1005e00b41fa8272819f05f444680311112229445080b31172003445681270332227428181b1115209cc01780b3117200c4444802b114a05f44468127114200344568199113a140c0d888a90b762a640c78289103e20945398abb099e02bc06785d1116a2e4c0fc88bc819f003406788ac83f322cc44c41b1886e150c68e85cb0cce165c6d18fb883332294018888902fa223409388a1016622e400688ad005e00ac28385c519ae2a6440f818f02da29cc45a84cb15c20fcc6ab88a8824f02cc45c812706060e5c44c417d8062222445280b31172003445682fd02fa2e5426e417d8062222405988b905fa22843c9882919ae22743c58a73114a00344568cb309062212018c8a5114202cc45c800d115a00bc015802d0062)) (q (ReplayFast.packedGroup 6 0x26bc7cd89170656261408683cf12be0bac2a180db134632cc5398cb70fbe063c564805112e6233c567410d8bc626bc7cd891701b6268c195810d129232cc53987df059e2b2206dc97301b6271a11ac2f703b211244d18505017e32cc4d7883f0fb23654021871b06321c7c4af8f7b04e508c621d8e3883ff151c261810a83c718bc7ab41c98a8a172432e88491f7e32645fa8c4514aa222c3078a8d19e207420d5c4a9131105fe05c80c108b9059e1cd8f18825f10e45d740cf8a622bd2043c58f015e1a6c26d85750d961b4c0c786e306a2020671886a6805f0bf40cd8a891ab900b634d84e8802f1a8c45b89cf13b213fc1af801702fe020449e802d005e034c275841b082e021c4d740b3808a0c8c56f8ad0810f26941af80d309d60fcc5f482bd1ce6063c4928e690b7628ca040c17f12a60d7c17380b3134a020449285bb0336033a040c08712a60b9c05989a502fe07240d589ab13d2207c3f685b307e60114081808118aa04bc4d3855b03c6063c0d989af0796059c194885c839302bc04041ab8bd60fcc4a982e7016626940bf81030392269c2d086a7103e1fb42ad818f010231540f181b3200609ec0d541e385ce1684353881d140a39241658c3b1a6a1d1c13c41c982fe0d7c274812f825e06ae1e589ae825f1764022895305ce02cc4d2812f040e0ca40b389ab04f6081411c822b035626a20b3c979081a254c17389e9103a28140b3887501be393c7c583850391059e033818502ce058c0e4c967078e35f2097c40d05ce02cc4d2835f036604bc4d589e913522074098ca05046104be0e585d9008a078c00788d70256058c09880ac819f37243534081882e0fcc4a982e70166269408180cf0102269c0ff89ab0dca16cc4f4812f1352207c40e806d0a921fb4502855b031e07240d98231858e08261c288488393400c11a81c9135d07fe20b895305ce04bc036827b0102269c08180b3019e26bc31a86ef1571078e21a84b308d1020617380b3082e26942d0808103c607fc036812f81a2315429989ae81030b9c05989a50b4215e408180cf008a105c1f9835f10c626ac6c086e501021a9c529881f103a0d443f68bcf140a2e440c786110c2626bc369853309ca0f2c38e812f01be0c1c21340cf881a105c1f989a505ce0d7c431859d0bd617644d589a70dca27c452989a9103e20741a887ed15de2f3c5028ba71722063c3088613135e1b4c1e5812f084e033c0e4c87f12cd033e431861304a21e6439e83510d3a02644b3835701c6033c7c68346825f0d544bc8967019e0dca043c35f010e1a744d48c6d16cd021e4a982e7016626941af84eb015e072402284e715ba04bc6af846b010e123403684b903c607fc2d089a708622d9a0ffc2e714a60d444d7863516f1078e4d78aaf1af5072649285bb03360a8c577881f0d4e05fe4d786e51af62abc4d5412f86be254c17380b3134a040c224859d025e17ac2e88925134e06f40cd824716921db43c58c3903c608ec020412f8b3a0d7c27580af09ce254c17380b3134a26ac37286a714a6207c57782a3031e066c49289af079604bc31589a8825f0d4414b86a1025e04c61e38966825f01147ae80cf047a07fc13a812f1e520d2a097c16302d204c2067c213135102ce1af841b09d62b74057811514b617942ee892513561b94453881f15de08240bf40178d46273c00b89af1812259a00bc9ab0dca04bc49280b312f20c0c35189d9139e22dc1af8231127a229c40f8aef09fe033c2758add015e005c4d282090391033e4d586e5025e2494059897906061a8c4ec89cf116e08c449e88a7103e1fb406783f308362f2c4d2423189fe35c42d7802d01a6227a059c6a3139e0d7c45b89d909fe08c449e80b301a61de41b642318462269435189ab025e033c4e784ff124a1b9417e8d5d103e1fb4577819b1c8e0d7c51142318d4622dc18989ab0dca04bc49289cf06be276427f841b17c216bc2758add127a02bc17e88a7103e2bbc10485e902fd082655a89ae8393031c2a3817f8aea063c15140179c56207c57783030d4622dc4e780af01a6005c49e412f93b2112435188b7139e13fc18b8045039217ac2ec85e51356269c4d286e504123ca40768831026204bc0d9817f01a6031c4bc893d07ba0be47248a450c92195c2144209846227640e485eb04121a8c4e7835f116e13fc20f89af16ce04f41c68966883f01141af8185083e26bc273853107963b6c4d4862b0a9a3c24231842d14aa3a8c007427584ea08d4007842d18d2126424e860b135108c64ec86a3116e01144e784ff081a031c18b8edb025d072610486a3139e0d7c45b89d909fe08c40e442098d4622dc4ec89cf09fe03442b9815918a9072602283170412003c0e4820700da105c235848d09cd08c635188b713b2011418b89cf09fe3ca40768acb106204c409789a70b4606cc0bf80d3134a031c4bc8d7b127a103417c883708cd08260228317010e103476d8a68840f081c11882088ae70c5c626424f88460cca11dc72304f107d66f081f5186107c625e85171bc22b7429d41258bc60c940d48b1b049e012409281f11c760afc5188f710ae608ec2098a4f0c81036e2a285e3009e036c2b78415078e228a339c88311a5093e0d485e3064a081c105824f154e21a45ba8f6c8cc30bac63c8d910f4912d63eb83c686f305741bc82b886e7) (q (ReplayFast.packedGroup 6 0xcb44a6826f02fa0b7c081884f0892332c4ab81b7020e156c3f987f50fda2a0c3ba88110dae134c0f386470182010433d8cbd0e4218540f941078b6e066c13783fd080a041c3b681e700821c7c391828113e602e43c1878514421cbc0fc817706aa0532083c40507fa1fb4083872f02fd06de2db819b036e1b243b687ed15de0b942ab42758d6e09ae28f895284c327344af902d122d094e2a4810a84a310745c3424792e2301c60242459ce21b8c4b881659b9a30dc3a7411b8ca21b5a01ccc7100720d9c1458b790236334c0b28e8706463b9211cc6e30c6508d676e902683f707141c382c683e3243c0e8898c80af1b9402b8cbd0c2612ac5cd8541048a05e413880710ef5074626289f4829f1684215822316f904964a180bf122103d67db90248137026c16440db929e2b844aa409f9e7a37c203aca3915c1019609d834880a3381c3d64023935e0744032805100462a7c5dd851b0dea01d425e841b14b6340c0f884eb022a07ec343833080eb01940118a9f0dea261437989cb0a36074407a8075013e3d143218917051a08d44a4409f80ca008c07a8051013e3d3407d8261163d027e0328023153e1bd40e8805117760cc401080650516131408489c680cb03ec52880db0c8e0df40118065024a245c4e580db0c8e03ec03a805100461adc37a8985051a053c5388949046a26bc0108ad311c628941e3800f0742085404f8df4829f03d402886b70dea261435e8125122e27044af89b91396167c07d8075004624c402389af066206f45518021084a053c2c083510bf22002092c9b901ea27044e5859f00a2049401140db937203d44e089cb0b3e014401181d101b6245c092c5271eea1adc35e86f5064e049206dc1d1137203d44e089cb0b3e03ec03a80510046040c4d78bbb0a360a4406d82df064a26141468949046a08e454b8246813f0d1c04f813918b214ec6184247897a257c4e589c11372167c43d853d09ea10947ff87f910022ec43f68aef0f26204c3978f8b060e32f434081b1075a02ec1504239939607444d78075020603ec148828d01ea008c4dc89c10b3e036c4c2805117760c944a4823505be257c43d8239084a3ffc3fc87ff10022ec43f68ae50e36204c3978f7b197a1f6c11ec27d01be2d8c0f942398a3630320e8c9af0d5e008a07ac02301ea014418d8f7501f607262a4865d0b2a164c21a84310912043612a81d081eb03d43798023021a297c4d7410d81ea1bd41468917130a1bcc4e5807500a2008c4a489af13de08d47e28a3c80eb1b8c03a40f5804632344d7407580a2008c35b80658a3626ba028c9c7135e019401185ed1262179c4e58291130a09bc737805112be17544e085e11372167428d810d024a0084145807501ea268c3238bb3171e28ec3fc8553031e29cc5d240f5944a0a2c77e84c501ea153408541259262257c4c282e9139627040de89b910f6252474c86c910b61db43b58e590fda2bbc5268a05179a02c415185810596184c1aa83df01360d62086c0230a3601942f6893100a2257c148898505d2179c4e5826f1cde17544e081bd0bc226e42ce8917051a036c3238021021a252474c8627196e1db44d184bd048d04360a7828b144a0d441e087a9098a227c5d887eb14fe160206dc91712622614137895f138226e45d98a3b100225cc74c871b1622053a032c0230bda24c4028895f052226142f389cb0baa27042f089b90b3a1ac40328cc5122e2c1433040659262272c4c2826f12be270474c826b1475014607d80230baa014435885ed004240a40e9826480a32c4c4b9404f807a2d12011c0230de6013c32c865b001e1b6c1d18020809f28fc011c04f0c8e265402889170a1e008c08689af130a25cc50d8cf115920e144af87e105d61f4c3c68dbf05922a5c4d1404f932a21e4028804f1396008c4dc85b5021a26bc4c28ac904721f844d18bb1197610942be404f938203ec0288023122e265402787e305222b22027c04f126200f44e589b90b6a143c43c8abb0f8a1154212829d03660a44032898480a30144086898480a3272c4ca887b0dd6036c4e08125134614040e48051137236fc5a5823b84da29cc30987df088d01460e48647138e036c4e0899513961bac09289a3135e147c28085a910f20144440854504c224c4025895f0c12181c13782e9037a210c2ba818f1106078443287dc8393036c4e08995139604944d189af10f2072411cc9950a0216a437589b91b7e0a9c5a5826d0faa184c5d1874908ad07264ca85a90391049609289c683930144440893116a6257a092c0db135e04940e48a9d0a9a031a0e4c1c9088a11b453c41c983e2378403584870ac2181c7518663001e03bc5234125935e149406d855f0a8a098431e8973078e10540a085db1431036e4e586eb0756265443c81250926036c2928931009626e459b86f912923a644e385490cba11140e48bdd0c2219145ad8487071614ea0e4c9cb138e152417a88130ede1b240d98973135e12f46e28e90824b0494498804f138d04964ca89a30a02272c43c81d90b8626bc44081251b7e0a9c3ea87c5089e271c212829d1c2a2122092c1d90392271a011c9cb00a224c44ca89170a1e04344c281250b92008a092c9950a1e272c31289c0821b0a444e340db935e150c28b84bd09ea10f4748802080a30cac08680511292094c09240518bc6) (ReplayFast.packedGroup 6 0xc6637080210262181c4b98609042a0e8c0078cf112be27341c8898505da127c1c286d70dc60a9e4d784c509ea13f427f80df1429088e0108131139a25cc2a286090c0e0854111898519e2257c17689af0dae131451286e10dc606b400783851292127c27a84fd09fe037c3548a071f15088e2c48972826304c401b897319e226bc5128fc70393367471c413182621b844b98391004234e2098c9730262008442b8e8e826325cc6788021137227344b9895f044618042a4898505da0724498875d026220742b489af19ee2652098c1b30261072601089730c02261430f89b90c2227340ec85bb1c563fa40c1881f05162d5c5e987ed1346155415385d10391088e4dc884104450c4e325825b1019088e01089cd138216844af8b330c2225cc3b4898505da39dc183881f103a20a40e187ed140a1c6c2ab85550592088c06f86e107420e8c4d7814510f613146f883c7013204e4056839d0196268a183c2ed141239da181c0211d1d08ce0108c59129227341a880af02b62d7444d8a5300da0e0c19e859d046618242a485451d622ef44e087531fd90bf601084bd09d60ae415e83e7034a3c5407b8336822b0d9c2b24023815e034455a86d309ca045456a856e8043008c01042eb9fb625ea156c2ad176d03ee8198a7881c305dc18a404f924e2434027898a804703ec0118be50dda1b6c33180e085571a7415542e188220b8403642e5878e2f245ac42e18d3a0f1c1f18e928223084c1a3834b0d3a0f1c74983e902210b3e49b89390e922462070c3a307420382166c92513121d244d5404f8a1e013a155c54d0bfe04e41a642a3862a0b841e08f7b06a61162149c02112e10a46343824881af0f2c06b40e781ce3152146c18f1a2d052e17c8dd8805f066c2b1802f053e052c1ed424f84de169c3748d47078205dc178824e849313b41d4841d0ada3baa061c2490e82026c061814b1fb9092639e82731a6a0924166427b8a2a34aa13ac69b118610742c641e78b82079a01cc6ef007109c6145830d073e1c4c583870505ad09ae0698e7284a71b4c1a88cfe845f151c4fe42258da62af410983ca83f31bc46dc8b011611046e18f811a83eb1bc45d641eb844209c20f4c6f1091606de3788374835b0a2c084418b8a9a181424f8bd90f5d05f62628252828706cc72440d786be0c8406b4135861a2b1c06c885081cf12fc06340a5814a0b72045c2150426022c007846f14960eda059c0e70a4602cc2c5411f83160b1a08dc27d020b1a0433d822508fa07ca075ce03146e37f206dc3af095d033626284fc8193172c2a1841b165a0d7c0758105019a036c32e8af90a72032206dc5cb0a862c3c082861b06be03ac50e865d02863f8462080db09a231ca082c35f12da2be4066c5cb083603ac0668b2d0862046c0f6810481b703ac2e5841b165a10c408d81ed0b3103362e58543161e03ac318835f14b6148420d8a770c5a148c4798b2d0d420aac0be80cd023e10c422d8a27019604d4278815901b623ac0d981e90d2e05bc1c2884d0dc613fc4e981ad058e00420d6c793105209820bec0eb0b96106c5968543161e40840828689189d047e32a8c4081d7172c2a1835f01d62cfc350411b86be106c2e58543161e047c7fb84991eb503ae2e585431581036e32789c681af0d7c27384e9082e032c036407186be1712020c0710f3d00464ac80110a32254a008c0db0082240408d895702fa03ac4a7852d002215144aa895f008225742b488270f122f0403b894d0982256a008c17d01ae004431e40f38c7a1b843048343097a181c7908097082a029c27e401192aa246c008895b0ca2177c30d86e10c1215c47af834310c10046020895d0b5a03cc256804112ba25346458bd5104e1e2400840d7808225740be8569104e1e2406b895b095a06b20bec04112ba1ba44af8bc11299046e08d871512a5046e48080db123601044ae894f0a5a2ed4371811b12b612b40be85cd12aa15a44138789035b257c5e08011129905f62a4865d056a164c6de843f1092003c2448a25151a01ac52a888a82371bbc4af4107852628a2079cbc112bd036e06b80db12aa03cc311895e81e7036c4aa895b01d6253c020895d0b8215140ec84ff0dca12b44a98519120231d401e8bf9104a1f14660845507e610942b785770bea063c32e8e1b03662c5a06dc0db01d714544a940db8082257406b895b03b2257c5e089e1129a1184413894f12a62c2c28c890081af257c03bc6ef023501064af86ed01d6035c29086bb020e036c02080771782256203bc6ed066201dc1bf822f0c99035e07986ed01ae03ac08380db0be632bc4a940d792be03ac083804101b6011c0be895303ea230c06b417d81e606b4290841b11862d6a075c17d12be036c37680ea82fb25544ac895f036e05f406d804118c2246c4a8890112663cc40cd836a836f0a444a6417d80ee252a083c95f1672256206dc95f01b6123c4a940db92be036c4a787fb12a5036e4a88107129a036c4af80f312b6010448084c10dda1f845bf87d31e61036e4af80f312b6010448085e30bda253c51c80da820f0a444ac404192be1bb4020895f12b20da44a540418082041c13586ba820f1bb44af404192be0cbc376804101d62552020c94b0aa2257c376832f01e6010413a81eb0be501064a8895f01e6256c197891b0b6e0c9c499819b0dda))))) (q (q (q (ReplayFast.packedGroup 6 0xcd601088b68663008419b432f80420ce2196c021125d0cae0108876865300844c1432780422712192c02106690c86010895c863f00844e4431b8042273218cc0210e010c46010899285e7008429642e58042273a170c0210a5d0abe01089a0854f00844a3428380422452130c0210be9090e01089be848300842f74233804226da111c0210bed080e01085f083ff00844e8407186be01e403841fd85d61502038c0710b0613aa0f7c02102aa074475c4151897a0c2c1448c6d01ee01e405682d7057205ac0a841ad88661a1207ac0f50b2505be219842f1bfa18e20b4c4e909da1454542407780ee02d209dc5b919e904de0108cad12ba22ec4c1411b944a085400784c50235047601089ac823711cc24f8f1509f9032e2a383e50ae902d64e3802112e62734065864714f2199432e8651074627044e585a7023602d44dc8037023a04dc147813b129205a416e82d70366074c188857f130a28b47924169819629e4120813682c707bc0fe826482770a3c1d181ff09aa3fcc1f285750352009413282af00bd04de010811d019619744b98a790746046c05a89b9006e19444e589c10cca191c4e6895f027605a41458be7068e04dc0b1821300da104c2ba81a912620a0c34a86e307ae3a5a0b4c02112be0474065865d12e629e41d1811b016a26e44e089cd0ca2272c2d3894905ce05a41f9840f082a265436089a282d3008409d89db139a257c4a482e7023a032c32e8973138219444e585a7135e050e53c83a30236191c36d86e30d4e2094516857d084a0fc4691860302d20d2a09dc9db004225cc4af83510196199432e81d714f20e8c08d80b5137227044e686511396169c323813b1292050c0b781ad06ba3a044348695099a24c40c785e50ea506b608e8973019629e41d1811b08e20fc421789ae82df00844af813b028625cc08e80cb14f20e8c08d865d1382273432889cb0b4e191c4ca816f06ba11c41f881a3084a29b20b7c02112920d440658665023a19740eb895f1382273432889cb0b4e29e432389851d0221a434a84cd14d624c40c78425135e3aa40778d228287008408e80cb12e629e41d1811b016a26e44e6865113960fcc2078415082626544d1835d1d022ac209dc021023a25cc0658a790746046c05a89b90cba27044e686511396169c323835b16ae2614740841308e23494535411d819625cc53c83a3023602d44dc83c7023a0d2413089af098a1b6c0b781ad015a0f3444d411d92e6032c09d8a7882371a6c2a6813b05c902d6065897314f20e8c05a85fd02360d3c09d8973019629e405a85fd0236394408e411b8042032c2fd8611028619744e089cd0ca2272c2d3897305e612d440f83f3141902d601080cb12e629e41d18c2d12e6032c53c83a3016a046c032c3c700c9046e08d811d8286080a08dc0b50196050c4b98a79074605a4130834b06922d0c301822307e102d601080cb0ca219742a88143023a17c40ec89c1139a272c2d3897314f20e8c323887b06a208cc12182e101be09841ee87190d4e392440e81c3038a281416482a707560d741ad838908f225243cd82bb0b4e1a9c7248a53099a20940e280b5033a2e8c08d42e1819625cc53c83a3054e0d7436d83cd01f60d046cb813a854f0084065897314f20e8c616424392e6257c14782428467008406586510cba15442f8897314f20e8c153895f051e374c0b48232854f008415389cc82870084065865d1382273432889cb0b4e25cc53c83a30cc6191c2128fff145a20941798143063208cc0b482e086330084065865d1382273432889cb0b4e191c2128fff145a20944b98a7907461c6435342f38042032c32e89c1139a19444e585a712e60a2c147894912be0b9c72a86a6828700844b980cb14f20e8c32e89c1139a19444e585a70c8e10947ff8a2d104a198c1a4813b02d2058c1f5814312be0bcc35589af09fe13da179c021139a0b7c17682e705e626144a4891707aa39743718e6c85c3050c4af82a785da0b9c4c2835b1291047608e8261019a26ba130c0cb14f2236c4d7411d823a285a121c0cb0cba27044b98a790746198c4af814312be032c1208a788467032c4b98a7907460b7c119895f05ae090607c89ae8467008418d89cc8287008432389cd1e360b5c16e86e305be050a08ec11d12e612d4111c9af004227344b9828f12be0a2c4a482e707e61a7c065865d138219444e585a714f20e8c323887b1a4613d436d80ef09fe1b8c48b8261048620944d18ba30a2a0b844ca814504810476065897314f20e8c30183ef023a0d2c0b484fd135d0476010847107de032c30185510cba27044e68651139629e4332864712e60d441ae8b57130a3a04434894916e60be45bd8e49103e06cc577829f1d32047472882039a4626ba08ec021040608141478335135e047427e41318c12022c30340cb804204c44e6897319e2257c37086d7070a0e841d183910dc6003c4c282ed01960d14305849f054d032e010897319e2257c18c86e1070a27341c8898505da088c4dc85491382168436b86e31cee207450282c901be207c53983a10746003c2a6869d0d3604c4056831f04660d341098605135e02bc27e84f70866126c27f84411346032c27084e30a550c7e01080af12e633c44af83190dc227341c8898505da1b5c371854d00f22a2c4d1431b85da0b9c4c289ff1291) (ReplayFast.packedGroup 6 0x10ec1538055126e1ba42ce86a7103a28142ec893d086e2e5449980e50a3a024427d80df01de0b2c6a186b484b7009c04b8939127a38dc4a1409792860a9c28684490876015449b86e9004e15e44258077128a16fc25686ad103e209c4148a730f121c6c49e8849070a00ac308842b012e24ec57083950a8205dc0914097804e15247338077087612f42c8855c8057143437485bf0d5a20945d184d70056099c1e14027928601dc4a28027127e0a9c21d8937012e11844138789104a1f145d189410b42212c12d80bd0c8e0b0c06f82d08587250c03b8945004e24fc153843b126e025c230825b127a207c5398ae112760d7c4138789089213dc28c855c84b70b6412d86470585096e4a18077128a009c49f82a7087624dc04b8461104a28b44a085a104b615f2161c939126a250c03b8945004e24fc153843b126e025c230881d140a209451680b50dce25042d0884b0c9224f4678827902de096c499893b0b020b0c0e18a8b0a06279c1fe809b05490b664a18077128a009c49f82a7087624dc04b8461104a28b44a085a104b615f432382d1854e250c03b8945004e24fc21d8937012e118440e8935140a1b846788385059224ca12dc939084a025c4a18077128a009c49f8941087624dc153884b127a02dc167893a816f11844128a2d0dce1684545850313ce0ff421481c10f7a1ed405b825b07b63932167c5151819070621487b70f7a0aec0e0825a82df238c1eb851507ee307c06b862b044903864718dfd0dc1025e21d82d1054d009e2208026806f15bc2ba85e51105009e153843b126e251437382d91096015401389390a1a1ab4412882717461f143c4893d012e02f43238943006e1514304860701e61b84170884302363c8205ec4ad0a1a1b9c199868104ce09e4391854101c205e469e8ef0812f0b64153843b126e25143738055004e24e428686ad104e1e2441287c5174612b405e81d9059e11542278097044234f43924097804e250c01b85450c8e05bc04b8606859f10940b7c835127902f6013893905b20a9c21d8937128a1b9c02a850d0d5a24f441287c5174612b448c8319059e38cc1f98647128618442278545084a181c421835f081e1a82013c93d017a0b64153843b126e2514373802706ca011c48c803b00aa25040b78717172505be0d981bd126603c40b784fa86cb00ec21d82a700aa24dc02288ff075205e4356882715ca044c06f87cf1279009e05e803b05b20a9c21d8937128a1b9c02a84ff08be009c3568045104e23fc57281790226037c066893c817b0b64153843b126e2514373845700aa212c1b284ff0d5a209c41487890e36009c2f2893d0a3a145447f893b02f22a2c2a080bd094e12ac2328315085e0efc1e0838506a2250c370893500ca29e2013c93d087624dc4a28919054e147407288ff065e0b0468289350082009c132436585b20a9c21d8937128a1b9c22b80551282111449e86a7104a2e8c18c84a708c610cc217894306ca02d218cc919054e10ec49b89450dce0b645ee83330c22191c4a185450c121b5c4418d170631111621d82a700aa24dc4a286e70bca349c23584a7091a16ac49d89f10a06209c49e87890a82111467d4457854e0fcc20d893b0a06279a222cd61085e131408c444180ee250a21dc0b50de22eb449a42e993be0c84174832c887319ec23e868087eb1bac1fa44358a2a3bea216c06b16c909261af824882ff199c0bf442780ce3eaa1fac2e907e904b634e812c871f0e3c3c341058a3a3e9200ec01d0209049e093831e883f16f46cd44099b161022209c5b116a5103e34f84f4875b0eb45b0405f851e017a0f7c1ef05c904ee283813a8493230c12442318b422df20bfc083046100ae372802a8037006c0bf433f86be2d9a186c30d067d07762f281dc873b007c1ce436380d60d8a097c54d025d102e2ec866e839f15140e743eb8a9637121f3c4bd15b1069e2f281a684f712f413d43e395c60caa1ebc5310a110f5647e8320879f1d8c15743cd8a8635e21dbd01702390eb679d829287533c1c153439b9e660c9a1c8ced706210e3674a823287173b5415743179d8a0c9a182cb0d064d0c0e562832a85f3277415742d993c60a9a02acc7f06e60b7c16882f905fe241402a897d12f203c4262838a82f72e141a5405586e6015418180eb0695015605a837301d60b4417c82d912ea14342d686a5104e1e2441287c517460bfc4828c7f03b20dcc4c084ad12f203c42628cab09fa25dc21288c7089e11541ff803f0e3e1c8439187550eb215040bd840b00aa186216cc2d105f20bfc482831706e50b4649e8937060a23fc1b981d105b224e463f837303660b7c49b830511fe03c4262838b1e0216b4374838d084a284c168438d86e603c406642d985be0dcc63f8937060a23fc07884c505b20b6c27e83731bfe10e46fe438b99a237fc21e84fc862f07444bc42d18b5a0b4216cc0f1062e0b621c4c31f04861d0c18843838b4e15fa1bec0f11bf509162a485928043008412242478042091a1bac02109b90dce01089d286db008425b436b804231921aec0210ef90d6e0108ea680f7008403d4033804200ca0b6c02102d9023e010808e869f00848074155804205521a6c0211fc90d2e0108e70868f00847fa434580423caa1a0c0211da10cf60108bd286730084732405b8042016a19bc02118d5)) (q (ReplayFast.packedGroup 6 0x61e5f4836706be18dc20e827504be13b20c0c2890c7a14540d3802c82d312f40b4415186ba13a41f28a84827f382c18f832706fe02b4119832106520cac034813f01a605441e5853106be1b1c361862904360cb41b5826f0302003429181db143a13ac0c7822b0486103451d81bd0c8e19240f0860b15761dbc23a87ab102635bc1c283f4830304740b0ce1f0a3210841f08c2681eb191432e80f482a3034c310811c827f0c9c1bf813f07960d7c36386c3023a0544149415798da01e415e4151851602241078213021629e4007818b0c1504fe1938121052504e604981f7168104861b3828b1566022406e862b030e03540b0835f055604e409084ed0c7a103417940e58a2a03943dc412991c6083c1fb87151e4d0456145885115fa1a82042c0d305160214135842d035d03de04a8afd09d9039657e82fc815b230c1af82490522045406a8ab51dd61b4c20e825e80d30b7c0f48289044214c4072835f00d204a4056807880d30b7c0f480e5051201a432f80ad98da0c12034c1f901ca08d40f4822107ae0124705853105be0d7c14486a10522025c120839f074e0e940a880691ae606041698df080d30d7c034828909da104407b865f027e02b2094c20b05e613a2072c2210a6201a40f4828905be1b7406980e50bae08e41af84ed08223b6c0568157025207b416d813f9cfa04fa128c41709dd08e6110825103d20a2406982df113d08860fc81e905120b7c5f485d705720adc06a806d034a08d20fcc1e903f2039414941f9865207a414482df05060c0419681f904422fa403680d505710886034821503d20ca41418301065a07e41e580dd064d08561b3829284170ae4276841717d107e61bb85ce83d304dc0ee8e2703d107d611c834a83d70ddc2e941e9823a25e4176895283bb0ba44f0832882e705cc18a40818ade15d42ce818f010107161c3827c836f270c19b81ff0d5a209c3c48b0282b718fc0ad41a78a2a12f427b84f5085e02720c0c0a10f59056e03683cb09d2056c3694171881a12520aec2af16fa266208dc6090236181a018c15d06e607d401841678a86300a018c03105250576018831a826708543328608822f30842bf857d038a0f12022c4ad03d61d0a018c0450061014e5e28503169d01161738026806300c4029895a806302d41908031072224cc0d188270f1220945d1881f14e612b433682a70a1a16fc02282ff109e0dcc1d581e90de20e2c2a083951e7e1b5c2298647044101161908053202a01140188391071a0dcc4af86f10346207c5398ae112a216141ba405380ee0dd2022c373016a0d844a540318642237c1b6804506e60b7c018827f0bd60f4437b8167164e082c3d0881700a638341c0862d1f5900c605a83730642237c0189015054e0db408b838d07aa04cc0b8895082670c841b9813303f2255a08bc6f1030201140d385e5036e0774036848d16761192018c321202a0a9c1b68373006202bc05a82990716140c2678a73103e2f145dc859d07aa255c0d381b70a86057408b4299816a0dcc0b8cbc106e900c61b682df00623132099c8df076e14741b680450892213c4998bc50a06207c41288270fda29cc51687890e5e04cc2a084ab099e030414c83d300b22fec33887bd07fa10a42be4133978a207c539850311be0b7c0b88b9f02650a9e01386e51e050a1e60f834884cf131408e41e58a9610f426283f083c7057c2e38cbf03c63d1a01ec03d05de079212dc41b063e090c1ec8575011e0cb40c788f6848f03dc27e41cd848e2f0a04bc0cd012d00d62a185cd1c2e07344f6856f0cce0f845218dfd1bfe00d416e42598a620d7c57c817f082a0fdc23b8bef0dc109562a384150add08b625e8ca682d70d44369831a81b304541b382b9056e036407740f9898a3e92077c7af04ae086203dc3671c122b1c06c82b9057a0c2c7724063898e0a0c03d80df00c50396147836714e902460bb8458810b0d9c14581da80a31ba44bf404f935202443088027009e0e9402880831fb20964704896c81070e9416a807f01060a2433284c50d42153407b865305ba0954704860b08ea01a4243813f0da60ac40564051a052271a027c0e50122009c05a861105122fcc03380850c8e19ac251849d094203bc07c84bd0c7a238c60684fd01be013c1e58eeb092e10442a7404f931e0cdc1a5832712fe07fc308828900d60ddc775805109c2144c15e881f104a209c0c787ed157628b457287890ace15f4027834b0ee2156c225854081f32674193897f03fe0d2c0aa86a5103e209c3f68a730f1220ec07c844913660c144e189bb016e406a07cc99d131e2b8457f863a81df0c9c5f980f11956110c4ce898f069604ec4d940858c22019c042405186160a243698eab05720de40d284c507960142042ccf112d9019e1448845010a12f4636807901ee02b427c84fd02d637f41cf86d5093e04fc033874a810b211414480ef14f21b5404280f905ae0c2c0e940ef898a1b846fe8cf105121a842a680f709fa13dc219849f05c208b43a5830d018a174a072c07701d6271a048c091050e0392066cdfd0cce10fc44b80cc81cb009c04882891352025e6b486e111de408c0074091804e184402ec65d0a9201dc02e839f02622b1c1a2405d8cba01dc1a2805d0a9219743048645051235bc2378a8d1dd621cc0338536804f009c04b893904b6) (q (ReplayFast.packedGroup 6 0xd3c4e186a7104e1e2425687710a81001608e80170002015435488290e362094516802b1812009c4bc89ab134a16cc4d48071134e00143598d4712a60d441478cf1011229e2002c5b30d52207c57787ed14ae218c414871b104e1e244128a2d17461124139827d04f21ec40178a5900f22df45c88195072615f43238057000a0fec204809106aa3fe42a040578b66218c22484c7080e0a9402b8099121615342918e1101ad01e6414871b104e1e241ed8613088e12440bb83551a1e1c32038ca1d10920f1c0b8847307ed00ae015811c80b7009c16f803105ea016c132402b80020154604834f0d4e207c5778af1104e1e2441287c517461fb419c802712f226ac4d289891352052c256854102ee00ac4d380bd084607cc037c613080100ae0008055181215e47e38a1d0cba1524424802b1c2201bc19d83430c220a142cb406989fa10942be8a810625018627a84f7087a3c52027cd1f1c6a14fa023c54d08e2181a01dc543171100366a08af50c1900060fa800106ce2fa4298800d1c5a259a009c36b081607fa008c3b902e60eea006c00117d20d9c00683d712cd0036000836712c200041b38e0b00d2020c5f48531030e25bc4818337069e1ab441387890b4900060418069000200441bf801301a6175c291800d04920af4135818f1dca382c02383cb0a6614c41af86c309d60fcc206803b035a0f9c23a8c7a8077259c1b580170d5a209455d80890f5e0614727812b17f600ec4da89271cd6079a023c01301a600042918c54802700441bf800100260f2c298835f11861b0c02782890b9e28740238e0b027e1a841018157045601c4030834709be11a2030ce19093e0182038c4b911560186331860a809f004c46185310796000402780f7012a10d44b3404f8022004c1e5800100f215340258967086a18f2025c28b011229e47084045857a0ae418581828027004406e80d50da618743088d1b0002020c034812106be13b41f9840d14620af450e818f03fe25a45908558802300040418e0b015a00440698523001a02cc0ed818f00260f2c1af84eb07e61034022863d01ca153a022c36b002e2fec4d94013801a034c0b486d3085a18fa008c0ad1c16000404182970022004c144804f057a0ae40c7830b06d601141e5853106be1a840f4833516fa2692022c0ad1c16004c008828905720c2c1b582bd031e0a5c02780010106060419a8b7d1365004e00880ad1c16000400983cb012a10d44d4401386be1b4c2768417081a18fc5188094802300040d389a88003021429888c300020584008828b12cd004604288c30a6200040b08967010a0f2c0008115010601a44618e0b069e14c40b083390d5a207450288251746034c0f5804b0bae040c2998089187e0d8c0c283851c9e04f40958099002225e417182cc8003045404283cb0c56230c0008289027e31b41798070800301840348085066e020c4618e0b069e1ab44138ae500021e244128a2d0f8a2aec5d185330312012408a83cb0c560dfc1af80fd012a1a74518801301fe043c120812700fe075c0968ff1066225bc15f818f0456159c304864712c6221c25681fd0d6609cc05e8bb30eee0112096c2630452182432386d51206258c4128ba3025a26043a18276825b209c3c484c112dd049e34e8b4114f237c41088b4c821f28c434e865d087a2d34108812c81ff0bcc07f84eb01f627da030c08300d202144618e0b069e0cdc35688270f1220945168ba3009204541e5862b06be138403c854d09aa0184087863d055a3034154842507d210f430382410c8e3db40938963095a407c45f81fc822b0214461835f0a6204544d48e1f0a3210841f084f4822b02144618e0b069e020c0348297066e1ab44138789022a04e4144804f057a063c5be890d12f6262c26089b4827304540428e0b1186020c03480fd069e0cdc35688270f1204e208ac083010a230c70583cb052e0454042808300d2230c705834f066e1ab441387890092018409ccb0312dd045602785cf03ed043e0418069010a230c705834f066e1ab44138789009201844b781ab12f1018670588c306be14cc1e5828b041e018403c8115067a09040eb820504521ebc70483a3027903f6461853101ee0f2a04ac095057903de1458e79012b06941ad4085812a037468d86d301aa02140f6815101ee1534144863c810b38b4042835f0681021604a8d1b0da6184430e834f010601a471683390d5a207c3f683f3010a26945c889a6810b346c3698a8507c2350404280fc81ef037406a86d31a3607b40a8835d0a9a0f8431e81391a45025604180691c1602b436980f70512175c0a3863d012a0d74308834f0bae0cdc144863d021e07de4c7897f1fbe270a087c0af097a1ab44138ae50bae3aac03c818f07da2df427e890d05d6043a0a3c35f05121a8404a834081ef25b40568e0b06f61b4c14581f71c5a12f431e804901ee0254120835d03f2051c0c1833c828f051c159847a83f301fc12b813d0a9d051e0a38c2283ef1b4c70580ad010601a41a783390d5a207c3f68611134a0d7c505834082a30bcc0a84083842a020a0b4c0d304a104fe14487a300cd020e09f8327051202b40b483cb0b9e055c77281c70525019e041806682d30a2463686d301ba03540b4811c83db1b4c06e8a8501aa0d720f4c5d70b9e011c14488e3012e12e41018ba10a9d) (ReplayFast.packedGroup 6 0x1be5e28def07a901a61b386cc80af10dc11f404f8b3a07fc21b8244807730ec1e1402b84fa09cc0f983db080a2da2011ca311015005e18a83db0cf500361de898e80030004371800d06d201dc149896f0dce2582006c00100a20082002c0210dd225ea000c017000a0ca400081cd001a0c9c3118545083600dc3048a79167a0f64064866503a61b5432380230642013c14940238192096a006c0050046000400b81cd05261514311800d023a12f45ac841504aa04bc13084bb00d23e3c68d8471183d00362a281330cba020451284bd001a0722011c327002f00140008055002e00ac20d80c900de25f44c089f10046188c2a283d9006e247c30486470076253402b897880770324100897c8057005c000800500aa00ac1af897f00fe2582015c001004e015400b80050046197401d8960804725fc00bc00100aa001400b802b0836032403780230c46151468b83d9006e023c0c786090d4e191c412882917462aec38d885312d625bc48e826f1f6a0ccc0f081bb037a01041b8406f96ee2f0c31683cb046e1442015c01700020154002802300de00ac4b385451d061a9c42988270f1220943e28ba30c46258c05e864701e502062a2865d0c12191407a8d510b9a0a74441810d045e37fc2c3402b8002005c011806f000a188c2a2865d0c1219144b181a306be259c50e800d00563d741e58531042211d424f8e3880df008c03b801712dd00ae414871b103e2bbc0028543002e000401380550da60d4414f82a1031e02bc2b886210b9a0eb4137891c804725b400bc001004e01540028c0916aa00ac20d80c90046188c2a281330076345c1ec8037011e29e436a818f03a6013c037869f097a021c04480170a460d44264406f98120324311854507b2106c04780270d4e209401d8ba3103e2bbc323850b0aa201bc0848b590796041c1f4821b15e20d5416789ab124a0ccc5c184ab0245013e1478e5105b9008e1af8081000a00ac5aa800100aa020c29985310d8e26a4013827b0a2a238c1fb8023009d020e002841b0002009c02a8252810300140158b550d8634ec4d4402b800a00040138055005600ec32e835f00fd00ee2a28e1106be0f2c037402b86be263c0158c09007616b4802403b80020154013850d0d5220945d1881d104e1e2450287c5135200ec18180bd0c8e33c4370895916060e1428c8b351f1500ee60489c28057000402a800500560d7c01d402b800a2d543618ab50c6e0d7c015407f9812009c037806904c2206a037c5450c461b4c1a88c1f083a13b4057808080d3151431183cb0a62084c2138f2d0326105423a406182ce20e201dc02700762be420a825904a500ae01d8af9082a05fc0a084ed08ee03440f282f2800b0014015829280af12f428a80e10f3a29e2015c005005625a2024c2bb0502093c7cf402b800a25840008027000a0154015896d00ee07fc353881f0fda20ec4138789104a1f145d1896b12de295c016896312ce14540808048805b143405e86490059012625e83d70a2a238c23a80d70c5631ec27b88db001d00b6256807e805700144b480050056259c25e800c805700ac0008005052a152403b8055004e00b431e80a1014e1ee41a78057066e2584353881f15de214c414871b104e1e243f6814b12de252c4b1890300de012202bcb2f02ea1882024c4ad02f23dec041402d800a259a015c00512d9003604b80cd1bfe1b8421e8de4800b0d7c002802b000a015c0068519005a01241f081188093146427a403d8d6628bc0fd402d8a320da42cd822d067e2b741e586c7025e0fdc088400d9812001402b802d0482003418f8311069e0ca4000802700920a0c0348325007a2c2c3f9403d864208cc12180610c2213043f0876f010a0cb40de826f007902167b68b7318be081c0eb8eb104ba0892030c243179a155c804832c805b30240178a1d0cba0f1c51282b507d6088c0e5802d013d015e0068326805b1464710866903960fac74880c7067e033c016400d800a0034015c3d70a2a238c60f83f7005605bc53c84f5085e0192015c3d7183e238c28a8c0902b611dc09483c7081a10bc25a400d800a015c0158337001a0c5a02bcc09069e000402a86a7104e1e2400289b3001a015a015cc09069e000402a86a7103e1fb4015883b104e1e244128a2d000a009c0308975130225f44bf84ad0e5e0034037890500d2253435980839ba21162030c02b000201540028c09004e01840068083131d003628c83690b36039c1e585330a621b1c1098111001a0fdc097833e81070d3c353881f0fda20ec4138789104a1f145d189c314ae01bc25689bb017a19240384061805630240008055000a01840db8069851e31b4123903119e10186604834f00020154353881f0fda00ac41d88290e36209c002802700c226444a78907131a05e477482a306aa02ec0a64061869e1a9c40f87ed1076209c3c4806100d213044804069895a1a9c40f87ed14ae209c3c48825145a01a4359807f80de01c6048854080d31a9c41387890982243a030c6a7104e2b9440e8a05104a28b440f8aef0fda256c48989bd03f63ba45d3823d00d1015e4c5850d136a12b40fe402b800a00ac27f83371c420e8463783170b362152015c005005600be1478096805700140158a1d0cba0f1c512843d184e146426c402b80020154604800500561464030402b931e)))) (q (q (ReplayFast.packedGroup 6 0xf0433a867704f229ac5c88a590725006e354881d140a07ec40f8aef001e209c3c487ed04fa09cc17880790a822e6c20483b10766026c150401580aa01dc1a586a9103e2bbc53987ed00fe009c02e8f3f19b6132c00d897b1302077c2d9801480371aa440f8a730996009c79f865d00fe01dc00d8955136a25a44d2804f0d5220745028579007620a438d8825174634f40288315054607141d7801d1651006e35488270f12207c53984cb19b62a2c6598f3f0a922bbc40e807f19022e041c783fd03be052c0d881f300361cf43e6806901c6017c7988483129d017e502805f05922c8c06d40698d5220744d58b2312a6017e3088609041a09cc0df8732809f013c1a6405d80ee0d2c4bb8951079e25944cb820900a319742a48307036613141f58b58804700040418023001601540138053103e20945398aef145a01145548f3f12da019c4bf805112b226cc4dd8cdb099607fc4e1800f19020ff41ac40538d52024400240238002020c00580551352011402889b302762e5c4c784830249003e0ce83530161002e005800f0027000415785010622008c172400f8016003c149401187e60a32007c00f00a60a2c042805c801f002c007806b0525003e005829300be017403b800b063e08cc121832100020abc010805306520cac1b3828b011229e43708385001e0cb400883110026147407c4013865a0ca4141833118f20ae41e487a880232b845a5823b0825003e02e828b06ce02240298a790f2a003c370838500be01dc0ff800b063e08cc00082af00420ca4195829700260a0c09b817900ea0c440748433098a2d6427e818b01260274252836310a2129c258818f0a8201b460d87e10fd205143f784050e36155c00886150611019e377816480bf002c029805d02fa0a4a02ec00b064d014e005811c80270c8c00083670516004c0448e8b1ce6184453c83790a6e011c062401380160c8c1198001055e0d9c14580131ce60adc0ff80af031e133c53d85568017002c026c00100730b9475c802382aa13fc07c401f80fa266c74689228027000401c400b8026007c144802300ee188c2a2800b021204fc814805d009a009402981cf04c2017c2b5841917d22bea02fc289021215142948cc307de085c05486090daa0b72029c36704e2017a026ce750352032c05140238026007c4b6828900020d9c1cf8271038e036409a87950431007e009801f00ee188c2a2834b0046013402984f3039e167435288251576279c1f98d17031e06a44b781dd12c2252c4b58dad1239014e4b38013003e188c0118077069615141b3828b0112275c57d8a790d5206a4098881d158e28141c28953134e287c492404d8002004c00f8545009613cc4b2404b8002265a011c5450cba19141e68609021a0a7447383e90046354200fc05112da007c022801306ce0a2c5e189d715161aa4057882510a22aec0c781a91376270c4ac892b0b4e06f40f0826f12fd007e022801312da05ec1b3828b003e275c0578a8a803f150c1b3828b1f8e1a8442880ef043202ac00f8e08808b00044ce401f82fe0fda009c01f051201a403b834b0096004c40f8a73099e02bc02688450f46019c3628044809b007c03589668097007c035800112c9007e00f8969003e01a414b800112ca25844a58077069601bc40f8a730996133c55488290e3620745028825145a2aec09d82ed12ce01340ff896f12d602dc2be8535009501361768a73190204ec03b896f0b66152432e89631c6e015c2ec81b3021a24741638b4d172609a41c381450099007e034807706960a5c00083670516022453c801f10ce25ec4da899912aa01bc176881f104a20744138829151629cc5168a050f121c6c26589a502fa1b840ff89b1070a026c02583df03821304061811680970bb404d8a6b0b02030c0cc81791b760fe418a83be803f01a41b3828b011229e403b834b00e204ec00f8981129a25d42d986a500a620740578a0505720b7c02587950dc2003c1c28433098a2fc427e404b92f2007e038806900ee0d2c09d83670516022453c804b02fa1e5437081ff001e0e1435289e7103e209440e88271052007c20283fd14e628b450287890e36133c05788510572063c16f807b12b6255c05b8231029e111c80d407b851602bc15c82df013601ec0cc85811c3a1314507407b931a10cc262810b035a062c48784a502f23daa025c07100d201dc1a5813b05160d9c037881f104e1fb45398789099e02bc42882b9031e0b7c025895303fe2aa4640813b00f6269c4d58615016e111c535407b83fe155a025c98906ce0a2c044854900e6012c0d74071800225444cb800100d201dc4cf834b079e1a94413878910521c6c40e8a05104a28b45d1881f0fda25dc176885f06ce0a2c0448a79052e1b841c2817d13361acc0a783f504e61d8403d861307b601c433b814880f7057408f819e80d301a44b6806b851200041b3839f04e201ea034c06b0dde01a44b640919e9205b203ec6e912ed01a66388367051601a45768e8702a603ba035c9b3069600044e185b30d4a207c41487ed14e61c6c4b68367051625fc4ce89590736320402980af10a2063c0778b311126184455981530a6e01ac0d78e7312221dc46dd8f7b1005004e03e80130d49021e1478131050d021626281088107140c4ce40818c46182430388831086345a03fc3e31095) (ReplayFast.packedGroup 6 0x13140ea8143023500961a98a8b017207ec17882fb0a8230841d782e280471aa440f8a7309962a2c05c8cb3103a28144128ba312ae00ec0108d3d03e5007e005802700aa0d2c354881f15de0014539801509960fcc0048af1003a345c0c7829f06a6188c2a2808f151602e479f881d140a2094516895b137a07ec1898c21072d0076354881f14e6132c54580b9104e1e246598f3f10521c6c40e8a05104a2e8c4e189bb0b4e25640fd801d05e2200c2a08d3d08fe0b8c1d88b9a802b002c000802700aa0d2c354881f15de002400a8045003e0a7c0c78965000a33bc2a28623051e0e7c35080cb01520b746e98024803f00142a2800106a2346c4b2828f160e1a8404480ab02a604f200bc64713ed005600280010016009c004834b00aa1aa440f8825174628b4413878915de2bc44a8899b133a151431182f9133e1f144b280151652063c68b8cef002e191c303813113ee210c24283c70bca307c1a48385003d005e1c180bd1d8e17944c340158002002c013800906960154354881f104a2e8c413878915de2bc440e8a05133607ec17c899f0f8a0d541a9899705e2116413c84c50a821c8c0bc83b3075e242421c8b9b1d1a0b1c082847f007e15ec2288986801300142a1801500122f0a00ac015002e2e544d44017800a002c00086230cba006401a86450eb6210a00ac00b00aa0d2c354881f14e6005400b84cb07e600644bf40218e8a09f40718d62802f002c013805506961aa440f8a73002a001426583f300322564354881f14e63cfc00b4019800a150c00586230cba018468b40178d52207c53984cb15162aa440e8a05104a2e8c2bc89c3024a26a401d80170b7e120c4c7401787e634f418a836f0cf62dbc4c740158002012c4ce800d800a150c00580010c4619743228d1d1086059c040400996ee18b40f14005801600040028009001e0abc280831105ca05541198329063e00540e88243004e0c84018800d02ee03041aa8cc7029a1e12006c00d007a0cac01582f104fa09cc3f781f307b6101424040158a02120c1884009800a0024007c077064d002600282330012090c00082af00420ca40058027063e07fc0078029002a0bdc14180190f821f7c08e81d1062212b400b85408033001400580270652005417b828305be00041198009063e07fc00782af14e63cfc1e98611064e0a4c147839f05ae03b476d8a790a9a011c04340158002002c0138005065208cc004831f001e0abc00a87a71022047400d831f00420ca4121802906560c54011801903e60a0c21181d1071100a630984051f663202011c72f033a0d4c612401982f202fc65b8075107e2d7c0cd8018802b00040058027000a0ca41198009063e07fc0078243055e1fb45398aef0e5e3cfc67e84cb07a6077c1ce8611064e0a7c1a88293051e0e7c58381c70112022c1068a790c0e06342a681b30149003e12182af06560c84018803d003609cc00681b1005629ec640400d8e5e29bc0074009800a0ca400585790012016c1494009800a00040058027170a0abc004874d0f162044006831f055e0084194801b002a0d3408e8483098a018a00dc0c106aa1e1a00ac321063e005408e40178806107c256826d1aa500562bc823306560c9c32e803b197a0dbc00b831104e6015c1c38ab6801308cc1948a731e7e2b8467e84cb06220024006c293005e0472004c23303be2bbc3f68321001e02c41ce8351052600242ab859d06d60c9c32e854900e6164c1d1843100c9002630883270cba1524304820d031a06cc0da85950bb20cb2002c001001207bc0058055004e0034029881f14e62bbc00a8aa91e7e00144bd897d190233f426585a107a6077c01440058016015400680150012009c00d80eb00a6207c5398cb3121a132c0028cdb151626c455488290e3620945168abb17462bbc4da81ff12d20a3c1cf89a501e22dac16e89271cd606cc0cb858103c20f7c0c8829b0091006e00a800b00aa0034004802701d60d2c029881f14e6320479f8aa9104a28b457781ff19662b8466d84cb03be0ff40a58b7d063a0d640f889a6802b000400d8001133200344cd85a100fa25dc005805500a620a438d8825145a00241608027133e005424883551a8e010200ac0010016009c02a8009001a014c40f8825174628b4413878912ee01f44cf89990fda1f1442f899b0b42295c016899715ca259401181f30029008e65e864719e100561cf828f12ee1c84211857f0366099416e80df01e22424197817902260764021400d801200345ca89a4801b0054004800b01d60154013800d0cba33c442480cd12cd00361a586a9103e29cc6598a8b09960c3c00689a917ae244200ac0090002005200dc077133900564ce8997019a2122004c00b0002008c01c80770696015401386a900fe207c412881d105229cc5d18a2d140a1c6c00a81ff00363cfc004897b12aa26d44d881fb19b600743f382fb19b20e540e181c10b0100761a9821d165100261a586a9103e29cc00d8f3f03fe2bbc64080091516132c1e9830f00510026354881f14e6320479f81ff104a28b4577814b1516016466d84cb00120c3c40483fd16fa185c1ac83b512ae0e1c0df8306803707fc1a586a9104e1e2441287c51746207c57787ed12ee25444cc899b133e003c016801b0d52207450281fb10521c6c4138789103e1fb40bb83550a82)) (q (ReplayFast.packedGroup 4 0xc7c375832b0aa229cc67e84cb07e60064047824300420c441ff81f30246108c5b887f7022d008600285450c4615bc00580010bca00dc1258193090e0fdc046401f80120c9a00ec0030dd607cc1518745038a09f40bc80e3037e0b1200ac1f3049a071413e8767058e06e40d04009801200145e18b7702be002c000853700ce2a92004c00b00aa0014000834b0d52207c539801512ee132c1f98009129a25fc31185451a2e15bc011896080130004005802700aa0d2c354881f14e600544bb84cb07e6260456d8cdb001225f4577800512fe345c0c7829f0d52207c2d38a731e7e32cc40e8a0512f20084262873f020a0d5c4ba8227043e2ea200ac0010016009c02a834b0d52207c5778a73000a005465984cb07e6007400f86230a8a345c2b7818f053e0d4452e8d1b0046259c294890301e2121c29b815302b203ec790860911060df44304023851e0e7c0b18672803f0074005802700aa0d2c354881f14e600542658a8b01722bbc5788825145a2aec4e1801f0b4e04944d4896d01e20a3c1cf82dd16d606cc495858117260f7c22681c0803f00244dd401d8016009c02a834b0d52207c539801509960fcc413878919662bbc79f8af1103a28144128a2d0012001400e86230a8a345c047818f053e0d441a9801f00460094480894b12a6) (q (ReplayFast.packedGroup 3 0x400482af064200c40018787017e02e4003878b00120ca408e800d048607ec13c87470042038c0e182ca800f000400482af06520014005802714e62bbc26580110161000e00f800b00620024190831f00321e2c3d387df1022002419486eb00020abc005802706a6006c19580150006001c08e800d003a090c25581990a820ebc6c2401580120ca43758001055e001400580270c460d4c00d832b0aa2008467e87d9151e27cc0c780151a2e33bc255859d0a820ecc3408017013100860048329000a047400684c5048607540fd83dd00650066002800b004e0024194801f0c4605ac1a9854500020abc19080310036) (ReplayFast.packedGroup 1 0x5a80010de20e62000c00300260002001c04d0003002400780090002007c1498005051e099c084400180120a4c00f800b004e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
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
  intro h13 h37 h41 h45 h46 h48 h81 h112 h122 h123 h127 h173
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u173 := negOk (f:=f) (i:=173) (fun eq => h173 ((endpointIff z 44 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u109 := (R u45 Z2276 45)
  have u47 := (R (R (R u45 (R (R (R Z2298 u13 13) u37 37) u41 41) 45) u46 46) u173 173)
  have u61 := (R (R (R u45 (R (R (R Z2301 u13 13) u37 37) u41 41) 45) u46 46) u173 173)
  have u111 := (R u47 Z2382 47)
  have u43 := (R u48 (R u47 (R u45 Z2383 45) 47) 48)
  have u39 := (R u48 (R u47 (R u45 Z2384 45) 47) 48)
  have u63 := (R u48 (R u47 (R u45 Z2385 45) 47) 48)
  have u15 := (R u48 (R u47 (R u45 Z2386 45) 47) 48)
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u61 (R u57 (R u45 Z3111 45) 57) 61)
  have u53 := (R u61 (R u57 (R u45 Z3122 45) 57) 61)
  have u29 := (R u61 (R u57 (R u45 Z3124 45) 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3792,(R u1 Z7 1),(R u1 Z7 1)⟩,Z998,Z1705,Z2739⟩,⟨⟨(R u71 Z312 71),Z3941,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1210,(R (R Z1926 u37 37) u46 46),Z2884⟩,⟨⟨Z526,Z4017,Z526,Z526⟩,Z1392,(R u48 Z2234 48),(R Z3316 u112 112)⟩,⟨⟨Z777,Z4098,Z777,Z777⟩,Z1532,(R (R Z2618 u49 49) u59 59),Z3566⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3860,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1073 6),Z1742,Z2783⟩,⟨⟨(R u65 Z402 65),Z3957,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z2000 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z566,Z4036,Z566,Z566⟩,Z1414,Z2263,Z3352⟩,⟨⟨Z868,Z4120,Z868,Z868⟩,(R u127 Z1575 127),Z2649,Z3612⟩⟩,⟨⟨⟨Z163,Z3902,Z163,Z163⟩,(R u7 Z1116 7),Z1794,Z2803⟩,⟨⟨Z440,Z3979,Z440,Z440⟩,Z1322,(R u121 Z2100 121),(R Z3104 u122 122)⟩,⟨⟨(R (R Z631 u69 69) u109 109),Z4057,(R (R Z631 u69 69) u109 109),(R (R Z631 u69 69) u109 109)⟩,Z1462,(R u48 (R Z2461 u46 46) 48),Z3412⟩,⟨⟨Z911,(R Z4156 u62 62),Z911,Z911⟩,Z1613,Z2665,Z3653⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3918,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1158,Z1839,Z2845⟩,⟨⟨Z477,(R Z3995 u43 43),Z477,Z477⟩,Z1376,Z2156,(R u127 (R (R (R Z3263 u111 111) u123 123) u125 125) 127)⟩,⟨⟨Z682,(R Z4077 u29 29),Z682,Z682⟩,Z1511,Z2571,Z3488⟩,⟨Z973,(R u65 Z1670 65),Z2687,Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3817,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1002,Z1716,(R Z2748 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3945,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1246 121),(R u70 Z1941 70),Z2888⟩,⟨⟨Z537,Z4021,Z537,Z537⟩,Z1402,Z2238,Z3320⟩,⟨⟨(R Z791 u112 112),(R Z4103 u43 43),(R Z791 u112 112),(R Z791 u112 112)⟩,(R (R (R Z1558 u15 15) u29 29) u63 63),Z2626,Z3572⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,(R u70 Z1086 70),(R (R Z1768 u39 39) u43 43),Z2787⟩,⟨⟨(R u65 Z409 65),Z3965,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1298,(R u48 Z2022 48),(R (R Z3075 u58 58) u59 59)⟩,⟨⟨Z574,Z4042,Z574,Z574⟩,Z1418,(R Z2271 u112 112),Z3372⟩,⟨⟨Z886,(R (R Z4127 u43 43) u53 53),Z886,Z886⟩,Z1581,Z2653,Z3616⟩⟩,⟨⟨⟨Z189,Z3906,Z189,Z189⟩,(R u7 Z1129 7),Z1799,Z2813⟩,⟨⟨Z453,Z3983,Z453,Z453⟩,(R (R Z1345 u25 25) u59 59),Z2132,Z3204⟩,⟨⟨(R u6 Z647 6),(R Z4061 u62 62),(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1477 u125 125),(R u121 Z2525 121),Z3427⟩,⟨⟨Z929,Z4162,Z929,Z929⟩,Z1624,Z2675,Z3660⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3926,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1174,Z1850,(R u127 Z2850 127)⟩,⟨⟨Z503,Z4003,Z503,Z503⟩,Z1380,(R Z2166 u122 122),(R u48 Z3283 48)⟩,⟨⟨(R u71 Z723 71),(R Z4083 u29 29),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1516,Z2580,Z3501⟩,⟨Z978,(R u65 Z1679 65),Z2691,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1034,Z1724,Z2753⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3949,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1258 121),(R u70 Z1949 70),Z2907⟩,⟨⟨Z551,(R Z4027 u53 53),Z551,Z551⟩,Z1406,(R u48 Z2242 48),Z3328⟩,⟨⟨Z847,Z4109,Z847,Z847⟩,(R u127 Z1564 127),Z2639,Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1095 70),Z1775,Z2792⟩,⟨⟨Z424,(R Z3969 u53 53),Z424,Z424⟩,Z1307,Z2038,Z3096⟩,⟨⟨Z578,(R Z4046 u62 62),Z578,Z578⟩,Z1422,Z2372,Z3378⟩,⟨⟨(R Z896 u81 81),Z4147,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1595,Z2657,Z3632⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3910,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1144 71),Z1821,(R u127 Z2834 127)⟩,⟨⟨Z460,(R Z3987 u29 29),Z460,Z460⟩,Z1360,(R (R Z2141 u41 41) u58 58),(R Z3208 u125 125)⟩,⟨⟨(R u70 Z667 70),Z4066,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,Z2541,Z3436⟩,⟨(R Z945 u81 81),Z1634,Z2679,Z3708⟩⟩,⟨⟨⟨(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39),(R Z3930 u53 53),(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39),(R (R (R u7 (R Z298 u5 5) 7) u15 15) u39 39)⟩,Z1184,Z1884,Z2862⟩,⟨⟨Z510,Z4007,Z510,Z510⟩,Z1384,Z2200,(R u127 Z3294 127)⟩,⟨⟨Z739,(R Z4087 u29 29),Z739,Z739⟩,Z1520,(R Z2589 u122 122),Z3512⟩,⟨Z984,Z1687,Z2695,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3831,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R (R Z1053 u69 69) u81 81),Z1731,(R (R Z2778 u53 53) u62 62)⟩,⟨⟨Z368,Z3953,Z368,Z368⟩,Z1283,(R u71 Z1988 71),Z2911⟩,⟨⟨Z557,Z4032,Z557,Z557⟩,Z1410,Z2253,Z3337⟩,⟨⟨Z858,Z4116,Z858,Z858⟩,(R u127 Z1569 127),(R Z2645 u123 123),Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3898,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1102 70),Z1783,Z2797⟩,⟨⟨Z431,Z3973,Z431,Z431⟩,(R Z1318 u122 122),(R Z2061 u112 112),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z612,Z4051,Z612,Z612⟩,Z1427,(R (R Z2378 u109 109) u112 112),Z3385⟩,⟨⟨Z903,(R Z4151 u62 62),Z903,Z903⟩,Z1609,Z2661,Z3645⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3914,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1152 71),Z1828,(R u127 Z2840 127)⟩,⟨⟨Z469,Z3991,Z469,Z469⟩,(R Z1372 u123 123),Z2148,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨(R u70 Z674 70),(R Z4072 u53 53),(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1506 u29 29) u62 62),(R Z2564 u49 49),Z3471⟩,⟨Z951,Z1638,Z2683,Z3715⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3934,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1200,Z1905,Z2880⟩,⟨⟨Z519,(R Z4011 u62 62),Z519,Z519⟩,Z1388,(R Z2220 u123 123),Z3301⟩,⟨⟨(R u48 Z758 48),(R Z4092 u43 43),(R u48 Z758 48),(R u48 Z758 48)⟩,Z1526,Z2594,Z3546⟩,⟨Z990,Z1698,Z2727,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3811,(R u1 Z15 1),(R u1 Z15 1)⟩,Z999,Z1707,Z2742⟩,⟨⟨(R u71 Z313 71),Z3942,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1212,(R u70 Z1935 70),Z2885⟩,⟨⟨Z527,(R Z4018 u29 29),Z527,Z527⟩,Z1393,(R u48 Z2235 48),Z3317⟩,⟨⟨(R Z787 u112 112),Z4099,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1533,Z2621,Z3568⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3861,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1074 6),Z1744,Z2784⟩,⟨⟨(R u65 Z403 65),Z3958,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z2003 71),Z3052⟩,⟨⟨Z567,Z4037,Z567,Z567⟩,Z1415,Z2264,Z3353⟩,⟨⟨Z870,(R Z4121 u62 62),Z870,Z870⟩,(R u127 Z1576 127),Z2650,Z3613⟩⟩,⟨⟨⟨Z164,Z3903,Z164,Z164⟩,(R u7 Z1118 7),Z1795,Z2804⟩,⟨⟨Z442,Z3980,Z442,Z442⟩,Z1339,(R u121 Z2104 121),Z3198⟩,⟨⟨(R (R Z632 u69 69) u109 109),(R Z4058 u53 53),(R (R Z632 u69 69) u109 109),(R (R Z632 u69 69) u109 109)⟩,Z1465,(R u121 Z2516 121),Z3422⟩,⟨⟨Z913,(R Z4158 u53 53),Z913,Z913⟩,Z1614,Z2666,Z3654⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3919 u43 43),(R u70 Z275 70),(R u70 Z275 70)⟩,Z1163,Z1847,(R u127 Z2846 127)⟩,⟨⟨(R (R Z496 u15 15) u43 43),(R Z3996 u43 43),(R (R Z496 u15 15) u43 43),(R (R Z496 u15 15) u43 43)⟩,Z1377,Z2158,Z3264⟩,⟨⟨(R u71 Z714 71),(R Z4078 u29 29),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1512,Z2573,Z3489⟩,⟨Z975,(R u65 Z1673 65),Z2688,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1003,Z1720,(R Z2750 u125 125)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3946,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1249 121),(R u70 Z1944 70),Z2889⟩,⟨⟨Z544,(R Z4022 u43 43),Z544,Z544⟩,Z1403,Z2239,Z3321⟩,⟨⟨(R u1 Z795 1),Z4106,(R u1 Z795 1),(R u1 Z795 1)⟩,(R (R (R Z1560 u15 15) u29 29) u63 63),Z2627,Z3574⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1089 70),(R (R Z1772 u39 39) u43 43),Z2788⟩,⟨⟨(R u65 Z412 65),Z3966,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1300,(R u48 Z2025 48),(R (R Z3076 u58 58) u59 59)⟩,⟨⟨Z575,(R Z4043 u53 53),Z575,Z575⟩,Z1419,(R Z2272 u112 112),Z3373⟩,⟨⟨Z889,(R Z4128 u43 43),Z889,Z889⟩,Z1587,Z2654,Z3617⟩⟩,⟨⟨⟨Z190,Z3907,Z190,Z190⟩,(R u7 Z1130 7),Z1800,(R (R (R Z2830 u39 39) u53 53) u63 63)⟩,⟨⟨Z454,Z3984,Z454,Z454⟩,(R (R Z1346 u25 25) u59 59),(R (R (R Z2138 u41 41) u46 46) u58 58),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u6 Z650 6),(R Z4063 u29 29),(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1478 u125 125),(R u121 Z2528 121),Z3432⟩,⟨⟨Z931,(R Z4163 u62 62),Z931,Z931⟩,Z1626,Z2676,Z3674⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3927,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1176,Z1851,Z2855⟩,⟨⟨Z504,Z4004,Z504,Z504⟩,Z1381,(R Z2167 u122 122),(R u48 Z3284 48)⟩,⟨⟨(R u71 Z726 71),(R Z4084 u29 29),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1517,Z2583,Z3508⟩,⟨Z979,(R u65 Z1681 65),Z2692,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3828,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1039,Z1725,Z2765⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3950,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1261 121),(R u70 Z1950 70),Z2908⟩,⟨⟨Z552,Z4028,Z552,Z552⟩,Z1407,Z2243,Z3331⟩,⟨⟨Z849,Z4110,Z849,Z849⟩,Z1565,(R Z2641 u123 123),Z3579⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3895,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1097 70),Z1777,Z2793⟩,⟨⟨Z425,(R Z3970 u53 53),Z425,Z425⟩,Z1309,Z2043,Z3097⟩,⟨⟨Z579,Z4048,Z579,Z579⟩,Z1423,Z2374,Z3380⟩,⟨⟨Z898,(R Z4148 u53 53),Z898,Z898⟩,Z1601,Z2658,Z3641⟩⟩,⟨⟨⟨(R u6 Z259 6),(R Z3911 u29 29),(R u6 Z259 6),(R u6 Z259 6)⟩,(R u71 Z1146 71),Z1823,(R u127 Z2837 127)⟩,⟨⟨Z463,(R Z3988 u29 29),Z463,Z463⟩,Z1365,(R (R (R Z2142 u41 41) u46 46) u58 58),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u70 Z668 70),(R Z4067 u43 43),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1492,Z2560,Z3437⟩,⟨(R Z947 u81 81),Z1635,Z2680,Z3710⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3931,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1187,Z1890,Z2863⟩,⟨⟨Z512,Z4008,Z512,Z512⟩,Z1385,Z2205,(R u127 Z3295 127)⟩,⟨⟨Z751,(R (R Z4088 u29 29) u62 62),Z751,Z751⟩,Z1522,(R Z2591 u122 122),Z3514⟩,⟨Z986,Z1693,Z2696,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3854,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1057,Z1733,Z2780⟩,⟨⟨(R u1 Z370 1),Z3954,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1286,(R u71 Z1991 71),(R u121 Z2942 121)⟩,⟨⟨Z560,Z4033,Z560,Z560⟩,Z1411,Z2257,Z3339⟩,⟨⟨Z860,Z4117,Z860,Z860⟩,(R u127 Z1570 127),(R Z2646 u123 123),Z3608⟩⟩,⟨⟨⟨Z141,Z3899,Z141,Z141⟩,(R u70 Z1103 70),Z1784,Z2800⟩,⟨⟨Z433,Z3974,Z433,Z433⟩,(R Z1319 u122 122),(R Z2062 u112 112),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z618,Z4052,Z618,Z618⟩,Z1455,(R (R Z2379 u109 109) u112 112),Z3386⟩,⟨⟨Z905,(R Z4153 u53 53),Z905,Z905⟩,Z1610,Z2662,Z3647⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3915,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1153 71),Z1830,(R u127 Z2841 127)⟩,⟨⟨Z471,Z3992,Z471,Z471⟩,(R Z1373 u123 123),Z2150,(R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127)⟩,⟨⟨(R u70 Z676 70),Z4073,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1508,(R (R Z2565 u49 49) u58 58),Z3472⟩,⟨Z952,Z1639,Z2684,Z3756⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3935 u62 62),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1202,(R u6 Z1918 6),Z2881⟩,⟨⟨Z521,(R Z4012 u62 62),Z521,Z521⟩,Z1389,(R (R Z2221 u111 111) u123 123),Z3303⟩,⟨⟨(R Z760 u15 15),Z4095,(R Z760 u15 15),(R Z760 u15 15)⟩,Z1528,Z2613,Z3550⟩,⟨Z991,Z1699,Z2729,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3813,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1000,Z1710,Z2745⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3943,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1213,(R u70 Z1938 70),Z2886⟩,⟨⟨Z528,Z4019,Z528,Z528⟩,Z1394,(R u48 Z2236 48),Z3318⟩,⟨⟨(R Z789 u112 112),(R Z4100 u62 62),(R Z789 u112 112),(R Z789 u112 112)⟩,Z1534,Z2623,Z3569⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3862,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1076 6),Z1746,Z2785⟩,⟨⟨(R u65 Z405 65),(R Z3959 u43 43),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1296,(R Z2005 u111 111),(R (R Z3073 u58 58) u59 59)⟩,⟨⟨Z568,(R Z4038 u43 43),Z568,Z568⟩,Z1416,Z2265,Z3355⟩,⟨⟨Z882,(R Z4125 u43 43),Z882,Z882⟩,(R u127 Z1578 127),Z2651,Z3614⟩⟩,⟨⟨⟨Z187,Z3904,Z187,Z187⟩,(R u7 Z1120 7),Z1797,Z2805⟩,⟨⟨Z450,Z3981,Z450,Z450⟩,(R Z1343 u25 25),(R u121 Z2106 121),Z3199⟩,⟨⟨Z633,Z4059,Z633,Z633⟩,Z1468,(R u121 Z2519 121),Z3424⟩,⟨⟨Z916,(R Z4159 u53 53),Z916,Z916⟩,Z1617,Z2667,Z3656⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3920 u43 43),(R u70 Z276 70),(R u70 Z276 70)⟩,Z1170,Z1848,(R u127 Z2847 127)⟩,⟨⟨(R (R Z500 u15 15) u43 43),Z4001,(R (R Z500 u15 15) u43 43),(R (R Z500 u15 15) u43 43)⟩,Z1378,Z2161,(R u48 Z3281 48)⟩,⟨⟨(R u71 Z717 71),(R Z4079 u29 29),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1513,Z2577,Z3491⟩,⟨Z976,(R u65 Z1675 65),Z2689,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3825,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1004,Z1721,(R Z2751 u125 125)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3947,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1252 121),(R u70 Z1946 70),Z2890⟩,⟨⟨Z549,Z4025,Z549,Z549⟩,Z1404,(R u48 Z2240 48),Z3322⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4107,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1561,Z2630,Z3575⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1091 70),Z1773,Z2790⟩,⟨⟨Z417,Z3967,Z417,Z417⟩,Z1303,(R u48 Z2028 48),(R Z3078 u58 58)⟩,⟨⟨Z576,Z4044,Z576,Z576⟩,Z1420,(R Z2274 u112 112),Z3375⟩,⟨⟨(R Z892 u81 81),(R Z4129 u43 43),(R Z892 u81 81),(R Z892 u81 81)⟩,Z1589,Z2655,Z3619⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3908,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u71 Z1139 71),Z1803,(R (R (R Z2832 u39 39) u53 53) u63 63)⟩,⟨⟨Z457,Z3985,Z457,Z457⟩,(R Z1347 u59 59),(R (R Z2139 u41 41) u46 46),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R (R Z656 u13 13) u46 46),Z4064,(R (R Z656 u13 13) u46 46),(R (R Z656 u13 13) u46 46)⟩,(R Z1479 u125 125),(R u121 Z2531 121),Z3433⟩,⟨⟨Z933,(R Z4165 u62 62),Z933,Z933⟩,Z1629,Z2677,Z3690⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3928,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1178,Z1879,Z2859⟩,⟨⟨Z506,(R Z4005 u53 53),Z506,Z506⟩,Z1382,(R Z2168 u122 122),(R u127 Z3291 127)⟩,⟨⟨(R u71 Z729 71),(R (R Z4085 u29 29) u53 53),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1518,Z2586,Z3509⟩,⟨Z980,(R u65 Z1682 65),Z2693,Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3829,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1045,Z1727,Z2766⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3951 u29 29),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1263 u81 81),(R u70 Z1951 70),Z2909⟩,⟨⟨Z553,Z4029,Z553,Z553⟩,Z1408,Z2251,Z3333⟩,⟨⟨Z854,(R Z4111 u62 62),Z854,Z854⟩,Z1566,(R Z2642 u123 123),Z3598⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3896,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1099 70),Z1778,Z2794⟩,⟨⟨Z427,Z3971,Z427,Z427⟩,Z1312,Z2049,Z3098⟩,⟨⟨Z607,(R Z4049 u29 29),Z607,Z607⟩,Z1424,(R (R Z2376 u109 109) u112 112),Z3382⟩,⟨⟨Z900,Z4149,Z900,Z900⟩,Z1607,Z2659,Z3642⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3912 u29 29),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u71 Z1148 71),Z1824,Z2838⟩,⟨⟨Z466,Z3989,Z466,Z466⟩,(R Z1370 u123 123),Z2144,(R u127 Z3246 127)⟩,⟨⟨(R u70 Z670 70),Z4070,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1493,(R (R Z2562 u49 49) u58 58),Z3439⟩,⟨(R Z948 u81 81),Z1636,Z2681,Z3712⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3932,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1190,(R (R Z1900 u69 69) u109 109),Z2869⟩,⟨⟨Z513,Z4009,Z513,Z513⟩,Z1386,(R (R Z2217 u111 111) u123 123),(R u127 Z3297 127)⟩,⟨⟨(R u48 Z752 48),Z4090,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1523,(R Z2592 u122 122),Z3515⟩,⟨Z988,Z1695,Z2698,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3858,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1069 6),Z1736,Z2781⟩,⟨⟨(R u65 Z396 65),Z3955,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1290 u25 25),(R u71 Z1994 71),(R u121 Z2943 121)⟩,⟨⟨Z561,(R Z4034 u29 29),Z561,Z561⟩,Z1412,Z2258,Z3341⟩,⟨⟨Z863,(R Z4118 u53 53),Z863,Z863⟩,Z1572,Z2647,Z3609⟩⟩,⟨⟨⟨Z161,Z3900,Z161,Z161⟩,Z1105,Z1786,Z2801⟩,⟨⟨Z434,(R Z3975 u62 62),Z434,Z434⟩,(R Z1320 u122 122),(R u121 Z2093 121),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R Z628 u69 69) u109 109),(R Z4053 u43 43),(R (R Z628 u69 69) u109 109),(R (R Z628 u69 69) u109 109)⟩,Z1456,(R u48 (R u47 Z2440 47) 48),Z3388⟩,⟨⟨Z907,Z4154,Z907,Z907⟩,Z1611,Z2663,Z3651⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3916,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1155 71),Z1833,(R u127 Z2843 127)⟩,⟨⟨Z472,Z3993,Z472,Z472⟩,(R Z1374 u123 123),Z2152,(R u127 (R (R Z3261 u111 111) u125 125) 127)⟩,⟨⟨(R u70 Z677 70),Z4074,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1509,Z2568,Z3477⟩,⟨Z954,Z1640,Z2685,Z3758⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3936 u62 62),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1204,(R u6 Z1921 6),Z2882⟩,⟨⟨Z522,Z4015,Z522,Z522⟩,Z1390,(R (R Z2222 u111 111) u123 123),Z3305⟩,⟨⟨Z768,Z4096,Z768,Z768⟩,Z1529,(R (R Z2615 u49 49) u59 59),Z3563⟩,⟨Z992,Z1701,Z2730,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3816,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1001,Z1715,(R Z2747 u125 125)⟩,⟨⟨Z315,Z3944,Z315,Z315⟩,Z1215,(R u70 Z1940 70),Z2887⟩,⟨⟨Z534,Z4020,Z534,Z534⟩,Z1395,Z2237,Z3319⟩,⟨⟨(R Z790 u112 112),Z4102,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1539,Z2624,Z3570⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3863,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1077 6),Z1749,Z2786⟩,⟨⟨(R u65 Z408 65),(R Z3960 u43 43),(R u65 Z408 65),(R u65 Z408 65)⟩,Z1297,Z2011,(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z569,Z4041,Z569,Z569⟩,Z1417,Z2269,Z3359⟩,⟨⟨Z884,(R Z4126 u43 43),Z884,Z884⟩,(R u127 Z1579 127),Z2652,Z3615⟩⟩,⟨⟨⟨Z188,Z3905,Z188,Z188⟩,(R u7 Z1127 7),Z1798,Z2806⟩,⟨⟨Z451,Z3982,Z451,Z451⟩,(R (R Z1344 u25 25) u59 59),Z2117,Z3200⟩,⟨⟨(R u6 Z644 6),Z4060,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1476 u125 125),(R u121 Z2522 121),Z3425⟩,⟨⟨Z923,(R (R Z4160 u53 53) u62 62),Z923,Z923⟩,Z1621,Z2674,Z3658⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3925,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1172,Z1849,(R u127 Z2849 127)⟩,⟨⟨Z501,Z4002,Z501,Z501⟩,Z1379,(R Z2164 u122 122),Z3282⟩,⟨⟨(R u71 Z720 71),(R (R Z4080 u29 29) u43 43),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1514,Z2579,Z3495⟩,⟨Z977,(R u65 Z1676 65),Z2690,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1032,Z1722,(R Z2752 u125 125)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3948,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1255 121),(R u70 Z1947 70),Z2906⟩,⟨⟨Z550,Z4026,Z550,Z550⟩,Z1405,(R u48 Z2241 48),Z3327⟩,⟨⟨Z845,(R Z4108 u53 53),Z845,Z845⟩,Z1563,Z2633,Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1093 70),Z1774,Z2791⟩,⟨⟨Z421,Z3968,Z421,Z421⟩,Z1306,(R Z2034 u39 39),Z3095⟩,⟨⟨Z577,Z4045,Z577,Z577⟩,Z1421,(R Z2275 u112 112),Z3376⟩,⟨⟨(R Z894 u81 81),(R (R Z4130 u43 43) u62 62),(R Z894 u81 81),(R Z894 u81 81)⟩,Z1590,Z2656,Z3620⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3909,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1142 71),Z1820,Z2833⟩,⟨⟨Z459,Z3986,Z459,Z459⟩,Z1351,(R (R (R Z2140 u41 41) u46 46) u58 58),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u70 Z664 70),Z4065,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1480 u125 125),(R Z2537 u81 81),Z3434⟩,⟨Z942,Z1633,Z2678,Z3707⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3929 u53 53),(R u7 Z286 7),(R u7 Z286 7)⟩,Z1181,Z1881,Z2861⟩,⟨⟨Z507,(R Z4006 u53 53),Z507,Z507⟩,Z1383,(R Z2169 u122 122),(R u127 Z3292 127)⟩,⟨⟨(R Z735 u111 111),(R Z4086 u29 29),(R Z735 u111 111),(R Z735 u111 111)⟩,Z1519,(R Z2588 u122 122),Z3510⟩,⟨Z981,(R u65 Z1684 65),Z2694,Z3778⟩⟩⟩,⟨⟨⟨⟨Z35,Z3830,Z35,Z35⟩,(R (R Z1051 u69 69) u81 81),Z1730,(R (R Z2777 u53 53) u62 62)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3952 u29 29),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1269,Z1952,Z2910⟩,⟨⟨Z554,(R Z4030 u62 62),Z554,Z554⟩,Z1409,Z2252,Z3335⟩,⟨⟨Z856,(R Z4113 u43 43),Z856,Z856⟩,(R u127 Z1567 127),(R Z2644 u123 123),Z3599⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3897,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1100 70),Z1780,Z2796⟩,⟨⟨Z428,Z3972,Z428,Z428⟩,(R Z1317 u122 122),(R Z2059 u112 112),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z609,Z4050,Z609,Z609⟩,Z1426,(R (R Z2377 u109 109) u112 112),Z3384⟩,⟨⟨Z902,Z4150,Z902,Z902⟩,Z1608,Z2660,Z3644⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3913,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u71 Z1150 71),Z1825,Z2839⟩,⟨⟨Z468,Z3990,Z468,Z468⟩,(R Z1371 u123 123),Z2147,(R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127)⟩,⟨⟨(R u70 Z673 70),Z4071,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1505 u29 29) u62 62),(R (R Z2563 u49 49) u58 58),Z3456⟩,⟨(R Z950 u81 81),Z1637,Z2682,Z3713⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3933,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1194,(R (R Z1902 u69 69) u109 109),Z2875⟩,⟨⟨Z516,Z4010,Z516,Z516⟩,Z1387,(R (R Z2219 u111 111) u123 123),(R u127 Z3299 127)⟩,⟨⟨(R u48 Z755 48),Z4091,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1525,(R Z2593 u122 122),Z3545⟩,⟨Z989,Z1696,Z2699,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3859,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1071 6),Z1741,Z2782⟩,⟨⟨(R u65 Z399 65),Z3956,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z1997 71),(R u121 Z2944 121)⟩,⟨⟨Z565,Z4035,Z565,Z565⟩,Z1413,Z2259,Z3351⟩,⟨⟨Z866,Z4119,Z866,Z866⟩,(R u127 Z1573 127),Z2648,Z3611⟩⟩,⟨⟨⟨Z162,Z3901,Z162,Z162⟩,Z1110,Z1789,Z2802⟩,⟨⟨Z437,(R Z3976 u62 62),Z437,Z437⟩,(R Z1321 u122 122),(R u121 Z2098 121),(R Z3103 u123 123)⟩,⟨⟨(R (R Z630 u69 69) u109 109),Z4056,(R (R Z630 u69 69) u109 109),(R (R Z630 u69 69) u109 109)⟩,Z1459,(R u48 (R u47 Z2444 47) 48),Z3390⟩,⟨⟨Z909,Z4155,Z909,Z909⟩,Z1612,Z2664,Z3652⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3917,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1156 71),Z1834,Z2844⟩,⟨⟨Z474,Z3994,Z474,Z474⟩,Z1375,Z2154,(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩,⟨⟨(R u70 Z679 70),(R Z4075 u62 62),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1510,Z2570,Z3479⟩,⟨Z958,(R u1 Z1644 1),Z2686,Z3759⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3940,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1207,(R u6 Z1924 6),Z2883⟩,⟨⟨Z524,Z4016,Z524,Z524⟩,Z1391,Z2223,Z3308⟩,⟨⟨Z771,(R Z4097 u53 53),Z771,Z771⟩,Z1530,(R (R Z2616 u49 49) u59 59),Z3564⟩,⟨Z995,Z1704,Z2733,Z3791⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
