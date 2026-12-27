import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s1672693 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 7315693645) (lf 286739) (lf 286739)) (node (lf 126455515504802) (lf 3424585) (lf 126455515504802) (lf 126455515504802)) (lf 106115691323553) (lf 123709622509781)) (node (node (lf 99516071190675) (lf 974931) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488486564) (lf 3285391) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12027664488512367419458) (lf 105181121531399715726917660)) (node (node (lf 120409073885339) (lf 141304358887615) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996995749) (lf 102266661453876) (lf 103915996995749) (lf 103915996995749)) (lf 7315497029) (lf 53332690051161)) (node (node (lf 106113677910169) (lf 3522841) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723839311925) (lf 125358687682646) (lf 68723839311925) (lf 68723839311925)) (lf 14698586323) (lf 15906676933))) (node (node (node (lf 368669) (lf 1067481769849749676) (lf 368669) (lf 368669)) (node (lf 12416524453) (lf 3424597) (lf 12416524453) (lf 12416524453)) (lf 5033746499) (lf 15101272217)) (node (node (lf 47830836387863) (lf 7852564565) (lf 47830836387863) (lf 47830836387863)) (node (lf 11745452199) (lf 3162491) (lf 11745452199) (lf 11745452199)) (lf 44535120453701) (lf 139103053717661)) (node (node (lf 6241624093) (lf 141304224555201) (lf 6241624093) (lf 6241624093)) (node (lf 35737953443865) (lf 1753174) (lf 35737953443865) (lf 35737953443865)) (lf 5436465223) (lf 123710025179345)) (node (node (lf 2886000675) (lf 3227943) (lf 2886000675) (lf 2886000675)) (node (lf 139100906021021) (lf 126459138850916) (lf 139100906021021) (lf 139100906021021)) (lf 102762974726248130400632900) (lf 16040911047))) (node (node (node (lf 1204243) (lf 69826438324303) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 3195229) (lf 102815948431523) (lf 102815948431523)) (lf 55530236715075) (lf 122610379350219)) (node (node (lf 84628054252196339615170568) (lf 8523833435) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11215908654132681343016) (lf 3506559) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 14564335817) (lf 69825498701855)) (node (node (lf 4228128799) (lf 3383707) (lf 4228128799) (lf 4228128799)) (node (lf 34638576115755) (lf 128655343566906) (lf 34638576115755) (lf 34638576115755)) (lf 16040714443) (lf 1859683)) (node (node (lf 55528088969251) (lf 3391797) (lf 55528088969251) (lf 55528088969251)) (lf 35738356244511) (lf 52232775721043) (lf 59930565173291))) (node (node (node (lf 12013756563) (lf 7449976881) (lf 12013756563) (lf 12013756563)) (node (lf 4094042157) (lf 3424613) (lf 4094042157) (lf 4094042157)) (lf 117111747322053) (lf 53332555817037)) (node (node (lf 7969822190145161576596) (lf 141304224522429) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12148170915) (lf 139648178307096) (lf 12148170915) (lf 12148170915)) (lf 129206375243971) (lf 140202833862863)) (node (node (lf 12819095703) (lf 3326223) (lf 12819095703) (lf 12819095703)) (node (lf 855787295844221082) (lf 123158724870216) (lf 855787295844221082) (lf 855787295844221082)) (lf 123709085556937) (lf 15504007363)) (node (node (lf 125906229502117) (lf 3375425) (lf 125906229502117) (lf 125906229502117)) (lf 1144019871287689374) (lf 999917878962077846) (lf 1071986469458690250)))) (node (node (node (node (lf 1597587) (lf 68726792429645) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 3162443) (lf 26940786663433) (lf 26940786663433)) (lf 141300197728433) (lf 123709622509769)) (node (node (lf 117110136283283) (lf 1007667) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 3457393) (lf 4228259887) (lf 4228259887)) (lf 118211393167559) (lf 123709890977949)) (node (node (lf 837756402579759250) (lf 140754603065534) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447573) (lf 117659824472116) (lf 103916265447573) (lf 103916265447573)) (lf 13758980293) (lf 53332689952801)) (node (node (lf 123705863938201) (lf 3277083) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723570810909) (lf 139652339056726) (lf 68723570810909) (lf 68723570810909)) (lf 14430134467) (lf 1062975421309026468))) (node (node (node (lf 1417373) (lf 7449960551) (lf 1417373) (lf 1417373)) (node (lf 1400875) (lf 3359063) (lf 1400875) (lf 1400875)) (lf 13356277955) (lf 52233044189259)) (node (node (lf 118208171548823) (lf 8523800663) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452263) (lf 3375485) (lf 16040452263) (lf 16040452263)) (lf 44535120437257) (lf 9298167940976811278492)) (node (node (lf 12684861595) (lf 3187075) (lf 12684861595) (lf 12684861595)) (node (lf 101716973658265) (lf 1884262) (lf 101716973658265) (lf 101716973658265)) (lf 6375989323) (lf 141302345490593)) (node (node (lf 11208532131) (lf 3457321) (lf 11208532131) (lf 11208532131)) (node (lf 139101174472877) (lf 128658296356966) (lf 139101174472877) (lf 139101174472877)) (lf 102762974726246480931749908) (lf 1892581))) (node (node (node (lf 1812127763) (lf 131407411994831) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 3342687) (lf 129204361715875) (lf 129204361715875)) (lf 55530505183301) (lf 121510733373595)) (node (node (lf 84122774184073) (lf 8255135803) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751766697) (lf 1245208) (lf 106114751766697) (lf 106114751766697)) (lf 50032947060803) (lf 69825364451407)) (node (node (lf 6375596059) (lf 3326217) (lf 6375596059) (lf 6375596059)) (node (lf 94905178124558541550665754) (lf 116561118134336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8781650092566125297862) (lf 6778806307)) (node (node (lf 55528357437477) (lf 3522869) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 103367511432038939215151126) (lf 109412288176133265261609002))) (node (node (node (lf 29138736029715) (lf 202317522370608) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315365933) (lf 3359079) (lf 7315365933) (lf 7315365933)) (lf 1026932878649893058) (lf 68725718605909)) (node (node (lf 1269787) (lf 140754468700348) (lf 1269787) (lf 1269787)) (node (lf 837768498751226002) (lf 105564391079976) (lf 837768498751226002) (lf 837768498751226002)) (lf 129207314768067) (lf 122610245099679)) (node (node (lf 1318945) (lf 3227925) (lf 1318945) (lf 1318945)) (node (lf 1548349) (lf 138551887888456) (lf 1548349) (lf 1548349)) (lf 123159329734856) (lf 8634112179769926238370)) (node (node (lf 1026919682631049378) (lf 3506497) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 35738356162593) (lf 48934106603593) (lf 1071985919098699946)))) (node (node (node (node (lf 40134926082057) (lf 130307900350669) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920724719606218145828) (lf 3342667) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 9445602264933595545760) (lf 123709622493385)) (node (node (lf 117110136348821) (lf 111830139851395718072385586) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449468971) (lf 3359091) (lf 7449468971) (lf 7449468971)) (lf 127008023044291) (lf 139103053766861)) (node (node (lf 1946378261) (lf 17249067261) (lf 1946378261) (lf 1946378261)) (node (lf 846777897163571348) (lf 126455917625396) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832771277) (lf 12986944728738600517664)) (node (node (lf 1008894837821505688) (lf 3178785) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557187765) (lf 128657491050586) (lf 106115557187765) (lf 106115557187765)) (lf 8043744303020015894674) (lf 61029808136231))) (node (node (node (lf 385055) (lf 8523735143) (lf 385055) (lf 385055)) (node (lf 32438747488291) (lf 3490135) (lf 32438747488291) (lf 32438747488291)) (lf 13624729795) (lf 52232909840411)) (node (node (lf 117658348617879) (lf 17248755897) (lf 117658348617879) (lf 117658348617879)) (node (lf 3288719405) (lf 3473789) (lf 3288719405) (lf 3288719405)) (lf 12101460473106039095304) (lf 53332690034775)) (node (node (lf 14832378013) (lf 3260675) (lf 14832378013) (lf 14832378013)) (node (lf 12953526441) (lf 105565599039546) (lf 12953526441) (lf 12953526441)) (lf 7449862223) (lf 141302345474209)) (node (node (lf 11476983971) (lf 3195179) (lf 11476983971) (lf 11476983971)) (node (lf 7084401006900703232156) (lf 139653681234026) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 119311307415701) (lf 1892521))) (node (node (node (lf 82814444134824463330082835) (lf 140203773452495) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1053937981860438178) (lf 3473761) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 11953940561512800755778) (lf 120410684874907)) (node (node (lf 101715631349909) (lf 14020088513050675347548) (lf 101715631349909) (lf 101715631349909)) (node (lf 105564995944616) (lf 116558433779736) (lf 105564995944616) (lf 105564995944616)) (lf 58829979639883) (lf 105784551419033653416149022)) (node (node (lf 86441664369572614550798358) (lf 3260685) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 105016045559963) (lf 125357211287616) (lf 105016045559963) (lf 105016045559963)) (lf 6510223439) (lf 7181459523)) (node (node (lf 10773348923201055662114) (lf 3473723) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115691405471) (lf 122610110882003) (lf 131407546245323))) (node (node (node (lf 46732801122323) (lf 202317387923504) (lf 46732801122323) (lf 46732801122323)) (node (lf 12684992683) (lf 3506535) (lf 12684992683) (lf 12684992683)) (lf 1630279) (lf 53332555767885)) (node (node (lf 50031738740763) (lf 69826438225983) (lf 50031738740763) (lf 50031738740763)) (node (lf 29140480991253) (lf 119858042454056) (lf 29140480991253) (lf 29140480991253)) (lf 1679437) (lf 140202699579551)) (node (node (lf 35736342732825) (lf 3162391) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723839311931) (lf 123159530176596) (lf 68723839311931) (lf 68723839311931)) (lf 5704933443) (lf 13134604257418382426148)) (node (node (lf 56627600613411) (lf 3195205) (lf 56627600613411) (lf 56627600613411)) (lf 11806208975238511067168) (lf 48934106505241) (lf 7315742797)))) (node (node (node (node (lf 110512261243017) (lf 139104127590605) (lf 110512261243017) (lf 110512261243017)) (node (lf 11342766245) (lf 3211601) (lf 11342766245) (lf 11342766245)) (lf 1597507) (lf 119311307448473)) (node (node (lf 954862087519248530) (lf 15168323762) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11879702699) (lf 3506547) (lf 11879702699) (lf 11879702699)) (lf 1035945575462789314) (lf 123709890928797)) (node (node (lf 4093911069) (lf 17249067201) (lf 4093911069) (lf 4093911069)) (node (lf 1515577) (lf 1523770) (lf 1515577) (lf 1515577)) (lf 15906611405) (lf 123710025212121)) (node (node (lf 1335331) (lf 3227941) (lf 1335331) (lf 1335331)) (node (lf 103916399665325) (lf 126458870415456) (lf 103916399665325) (lf 103916399665325)) (lf 51132995624981) (lf 13208400238163494748198))) (node (node (node (lf 1433759) (lf 8523735087) (lf 1433759) (lf 1433759)) (node (lf 10994736874783114616866) (lf 3359067) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15235375299) (lf 104576584825608357357895706)) (node (node (lf 13745439023113) (lf 8389615723) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737416605737) (lf 3383707) (lf 35737416605737) (lf 35737416605737)) (lf 14564270279) (lf 53332690001999)) (node (node (lf 8117414157133615939732) (lf 3449251) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1531963) (lf 119859250413626) (lf 1531963) (lf 1531963)) (lf 14966989007) (lf 9445746397716005191840)) (node (node (lf 15235113123) (lf 3457325) (lf 15235113123) (lf 15235113123)) (lf 9298010295745849426076) (lf 972894631594852500) (lf 126459139653800))) (node (node (node (lf 14161191059) (lf 1076488969238724782) (lf 14161191059) (lf 14161191059)) (node (lf 3288703019) (lf 3162467) (lf 3288703019) (lf 3288703019)) (lf 125907571876035) (lf 990912328639266970)) (node (node (lf 101715631349897) (lf 114852565098911132447113276) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557187603) (lf 125354526933016) (lf 3557187603) (lf 3557187603)) (lf 113813212455107) (lf 123710025195679)) (node (node (lf 14966595743) (lf 3211535) (lf 14966595743) (lf 14966595743)) (node (lf 105015911276699) (lf 139650862661696) (lf 105015911276699) (lf 105015911276699)) (lf 6510223433) (lf 15772459235)) (node (node (lf 125905692565667) (lf 3309885) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866543) (lf 122609976533143) (lf 130307900137643))) (node (node (node (lf 46732801187861) (lf 958547) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906250925) (lf 3441003) (lf 15906250925) (lf 15906250925)) (lf 56630151028807) (lf 68725987057693)) (node (node (lf 102815008792731) (lf 14093884496544365527102) (lf 102815008792731) (lf 102815008792731)) (node (lf 93091568007182266614972436) (lf 128654135607336) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 5436448837) (lf 9371954918371161129118)) (node (node (lf 10625612834976808796184) (lf 3408153) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570860077) (lf 138552693194836) (lf 68723570860077) (lf 68723570860077)) (lf 5839151123) (lf 15906676963)) (node (node (lf 127005338427555) (lf 3227975) (lf 127005338427555) (lf 127005338427555)) (lf 141300197744829) (lf 53332287234073) (lf 59930565189677))))) (node (node (node (node (node (lf 548883) (lf 7315693613) (lf 548883) (lf 548883)) (node (lf 1384489) (lf 3457353) (lf 1384489) (lf 1384489)) (lf 141300197744817) (lf 119311441764553)) (node (node (lf 117108257235091) (lf 974899) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 3375473) (lf 1433647) (lf 1433647)) (lf 12027736546106405347394) (lf 123709890978005)) (node (node (lf 102815008776339) (lf 141304358756543) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996995733) (lf 105565196386356) (lf 103915996995733) (lf 103915996995733)) (lf 7315628109) (lf 53332690051153)) (node (node (lf 123705863954585) (lf 3162395) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311917) (lf 126458199326806) (lf 68723839311917) (lf 68723839311917)) (lf 14295916739) (lf 15906676901))) (node (node (node (lf 630813) (lf 1135037413930401964) (lf 630813) (lf 630813)) (node (lf 11342749833) (lf 3473749) (lf 11342749833) (lf 11342749833)) (lf 5570617411) (lf 14564270233)) (node (node (lf 1252017190694215698) (lf 7852564533) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 12819226795) (lf 3187075) (lf 12819226795) (lf 12819226795)) (lf 48933166964805) (lf 9298167940976811344076)) (node (node (lf 85837127663781805736280084) (lf 17248821441) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 106115288703145) (lf 1785946) (lf 106115288703145) (lf 106115288703145)) (lf 6376005711) (lf 141302345490649)) (node (node (lf 3422871587) (lf 3375401) (lf 3422871587) (lf 3422871587)) (node (lf 106115557138605) (lf 128658162139236) (lf 106115557138605) (lf 106115557138605)) (lf 102762089264516544363790356) (lf 16040911015))) (node (node (node (lf 1543675923) (lf 69826438291535) (lf 1543675923) (lf 1543675923)) (node (lf 129204227498147) (lf 3277149) (lf 129204227498147) (lf 129204227498147)) (lf 46734412128323) (lf 122610379350171)) (node (node (lf 84628054252200188107210760) (lf 8523833403) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 97318524526761) (lf 3539327) (lf 97318524526761) (lf 97318524526761)) (lf 14027399305) (lf 52232909938767)) (node (node (lf 6375612447) (lf 3178761) (lf 6375612447) (lf 6375612447)) (node (lf 34638576115739) (lf 138550948364346) (lf 34638576115739) (lf 34638576115739)) (lf 14966972615) (lf 6913040483)) (node (node (lf 55528357404707) (lf 3424565) (lf 55528357404707) (lf 55528357404707)) (lf 69823350956091) (lf 52232641470487) (lf 61030076801099))) (node (node (node (lf 14161240211) (lf 7449747505) (lf 14161240211) (lf 14161240211)) (node (lf 7315267629) (lf 3457381) (lf 7315267629) (lf 7315267629)) (lf 125908377215173) (lf 68725987057755)) (node (node (lf 7969822186296669536392) (lf 139104127525053) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12148170899) (lf 98967321215016) (lf 12148170899) (lf 12148170899)) (lf 129207314784459) (lf 140202833862815)) (node (node (lf 14966579351) (lf 3490067) (lf 14966579351) (lf 14966579351)) (node (lf 855787295844155546) (lf 125357748158536) (lf 855787295844155546) (lf 855787295844155546)) (lf 114912791199944) (lf 15504007331)) (node (node (lf 810742502202319010) (lf 3408193) (lf 810742502202319010) (lf 810742502202319010)) (lf 1144019871287591070) (lf 999917328870719638) (lf 1071986469458690218)))) (node (node (node (node (lf 1597603) (lf 68726792429613) (lf 1597603) (lf 1597603)) (node (lf 31339370061861) (lf 3195211) (lf 31339370061861) (lf 31339370061861)) (lf 141300197728417) (lf 15101272279)) (node (node (lf 99516339658901) (lf 811091) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 3482023) (lf 7449485359) (lf 7449485359)) (lf 127008023060679) (lf 121510733455565)) (node (node (lf 981871590655615122) (lf 140754602934462) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101716973625493) (lf 119858847760436) (lf 101716973625493) (lf 101716973625493)) (lf 14832738507) (lf 53332555800657)) (node (node (lf 123708011454621) (lf 3490077) (lf 123708011454621) (lf 123708011454621)) (node (lf 95507501207548606221221916) (lf 123159932829786) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 14430134419) (lf 1892455))) (node (node (node (lf 1679517) (lf 8523735147) (lf 1679517) (lf 1679517)) (node (lf 58827026571307) (lf 3408215) (lf 58827026571307) (lf 58827026571307)) (lf 13624713411) (lf 52233044189211)) (node (node (lf 118208171532435) (lf 7986798679) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040583343) (lf 3391869) (lf 16040583343) (lf 16040583343)) (lf 48933703852041) (lf 9298154428528259072156)) (node (node (lf 14832345243) (lf 3195139) (lf 14832345243) (lf 14832345243)) (node (lf 12416622761) (lf 1917034) (lf 12416622761) (lf 12416622761)) (lf 7449731147) (lf 123709890961617)) (node (node (lf 11476967587) (lf 3506473) (lf 11476967587) (lf 11476967587)) (node (lf 139101174472861) (lf 138553901154406) (lf 139101174472861) (lf 139101174472861)) (lf 102762974726248130400518164) (lf 15504023753))) (node (node (node (lf 3422740499) (lf 131407411994799) (lf 3422740499) (lf 3422740499)) (node (lf 129205167055019) (lf 3375457) (lf 129205167055019) (lf 129205167055019)) (lf 55531042054213) (lf 122610245066955)) (node (node (lf 101715094462613) (lf 114248139091603012690067514) (lf 101715094462613) (lf 101715094462613)) (node (lf 97318457409704) (lf 102264782405656) (lf 97318457409704) (lf 97318457409704)) (lf 58829040083011) (lf 69825364451359)) (node (node (lf 4228112407) (lf 3178765) (lf 4228112407) (lf 4228112407)) (node (lf 94905178115550791936065562) (lf 117660629778496) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1712209) (lf 7181492323)) (node (node (lf 55528894308389) (lf 3359035) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 103367511405016791359471638) (lf 109411845445267746617638954))) (node (node (node (lf 46730922074131) (lf 1657385143260282928) (lf 46730922074131) (lf 46730922074131)) (node (lf 90673421238059478307651620) (lf 3408231) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1026937276696404162) (lf 51133398294557)) (node (node (lf 32437673631771) (lf 139104060407996) (lf 32437673631771) (lf 32437673631771)) (node (lf 1482805) (lf 109962437656616) (lf 1482805) (lf 1482805)) (lf 981897982156300482) (lf 140202699612367)) (node (node (lf 35736342749209) (lf 3277077) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738222026805) (lf 139651399532616) (lf 35738222026805) (lf 35738222026805)) (lf 1728595) (lf 1876069)) (node (node (lf 1026919682631073957) (lf 3522881) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 11806208975238779568176) (lf 48934106603545) (lf 1941613)))) (node (node (node (node (lf 145138219417609) (lf 130307900350637) (lf 145138219417609) (lf 145138219417609)) (node (lf 10920688686960707141640) (lf 3457357) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 9445602264933595480224) (lf 15101272277)) (node (node (lf 810733705035423890) (lf 1859795) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 4228243495) (lf 3391859) (lf 4228243495) (lf 4228243495)) (lf 127008023109831) (lf 139103053766813)) (node (node (lf 4093878299) (lf 141304359002337) (lf 4093878299) (lf 4093878299)) (node (lf 828761849185206420) (lf 128654940913716) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906513101) (lf 12986944728738600452128)) (node (node (lf 1008911880453079196) (lf 3211553) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557187757) (lf 138553095848026) (lf 106115557187757) (lf 106115557187757)) (lf 1744981) (lf 13208400242012121219142))) (node (node (node (lf 647199) (lf 7449927759) (lf 647199) (lf 647199)) (node (lf 58827831894059) (lf 3539287) (lf 58827831894059) (lf 58827831894059)) (lf 14161600707) (lf 50033349713947)) (node (node (lf 117658348609682) (lf 1777849) (lf 117658348609682) (lf 117658348609682)) (node (lf 35737416622121) (lf 3506557) (lf 35737416622121) (lf 35737416622121)) (lf 12101460473106039078920) (lf 53332690034767)) (node (node (lf 12684861589) (lf 3326211) (lf 12684861589) (lf 12684861589)) (node (lf 12953526425) (lf 109963645616186) (lf 12953526425) (lf 12953526425)) (lf 100949364644900102929465414) (lf 141302345441441)) (node (node (lf 12013854883) (lf 3244331) (lf 12013854883) (lf 12013854883)) (node (lf 9298023808194401697964) (lf 139654889193596) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 121510330671253) (lf 1876169))) (node (node (node (lf 10134659219) (lf 140203773452463) (lf 10134659219) (lf 10134659219)) (node (lf 1053944578930204834) (lf 3490145) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 11953940565911115702338) (lf 999920078253867210)) (node (node (lf 119307817394325) (lf 14020088513050675347516) (lf 119307817394325) (lf 119307817394325)) (node (lf 1466419) (lf 117657945423896) (lf 1466419) (lf 1466419)) (lf 58829979607107) (lf 123710025195735)) (node (node (lf 10805829787) (lf 3293453) (lf 10805829787) (lf 10805829787)) (node (lf 103916399648923) (lf 126456722931776) (lf 103916399648923) (lf 103916399648923)) (lf 53331750395977) (lf 7181459491)) (node (node (lf 10773348927599370608674) (lf 3506491) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 140200686117051) (lf 122610110881991) (lf 131407546245291))) (node (node (node (lf 29139004497941) (lf 974965) (lf 29139004497941) (lf 29139004497941)) (node (lf 15906218155) (lf 3539303) (lf 15906218155) (lf 15906218155)) (lf 47833655337027) (lf 68725987057749)) (node (node (lf 50031738707987) (lf 14093884496544902529118) (lf 50031738707987) (lf 50031738707987)) (node (lf 93089501971846011145191444) (lf 123156577386536) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 5436448843) (lf 9371954918371161194702)) (node (node (lf 53328528777241) (lf 3211543) (lf 53328528777241) (lf 53328528777241)) (node (lf 33539064504365) (lf 125358553464916) (lf 33539064504365) (lf 33539064504365)) (lf 5704933395) (lf 13134568224772871192612)) (node (node (lf 56628003282983) (lf 3227973) (lf 56628003282983) (lf 56628003282983)) (lf 11806208974138999439392) (lf 53332287332425) (lf 7315742765)))) (node (node (node (node (lf 11275534473) (lf 139104127590573) (lf 11275534473) (lf 11275534473)) (node (lf 12416524455) (lf 3342673) (lf 12416524455) (lf 12416524455)) (lf 4765294659) (lf 14564368537)) (node (node (lf 954862087519273109) (lf 8389566565) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 11879702695) (lf 3539315) (lf 11879702695) (lf 11879702695)) (lf 1035945575865450695) (lf 139103322218701)) (node (node (lf 6241394717) (lf 141304358772929) (lf 6241394717) (lf 6241394717)) (node (lf 35737953542185) (lf 1572928) (lf 35737953542185) (lf 35737953542185)) (lf 8707854109071898132676) (lf 123710025212113)) (node (node (lf 2617548835) (lf 3309861) (lf 2617548835) (lf 2617548835)) (node (lf 103916399665309) (lf 128657893703776) (lf 103916399665309) (lf 103916399665309)) (lf 46734814781461) (lf 13208400242012120989734))) (node (node (node (lf 1695903) (lf 69826438324327) (lf 1695903) (lf 1695903)) (node (lf 96218878664867) (lf 3391835) (lf 96218878664867) (lf 96218878664867)) (lf 8338874188302428700867) (lf 104576584816600607743361050)) (node (node (lf 48930482233365) (lf 8389615707) (lf 48930482233365) (lf 48930482233365)) (node (lf 3288703017) (lf 3408255) (lf 3288703017) (lf 3288703017)) (lf 14027399365) (lf 69825498701911)) (node (node (lf 1302559) (lf 3482023) (lf 1302559) (lf 1302559)) (node (lf 34638710399019) (lf 123157785346106) (lf 34638710399019) (lf 34638710399019)) (lf 16040730831) (lf 9445746397716005126304)) (node (node (lf 8338730055520019054755) (lf 3522861) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9298023808193998979228) (lf 990909030104334484) (lf 1925227))) (node (node (node (lf 10403111059) (lf 1144045712696787118) (lf 10403111059) (lf 10403111059)) (node (lf 3020251173) (lf 3195235) (lf 3020251173) (lf 3020251173)) (lf 117111747289283) (lf 999919527894007962)) (node (node (lf 119307817394313) (lf 14020088509751603462204) (lf 119307817394313) (lf 119307817394313)) (node (lf 3959840803) (lf 126454038577176) (lf 3959840803) (lf 3959840803)) (lf 120410416455883) (lf 123710025162959)) (node (node (lf 10671579287) (lf 3244303) (lf 10671579287) (lf 10671579287)) (node (lf 105015911211163) (lf 116561655005256) (lf 105015911211163) (lf 105015911211163)) (lf 12396644407632502292552) (lf 15369789635)) (node (node (lf 125906229436579) (lf 3162431) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866527) (lf 999917878962176198) (lf 131407411962059))) (node (node (node (lf 10182836931263069331474) (lf 958515) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 12684992677) (lf 3457387) (lf 12684992677) (lf 12684992677)) (lf 56630687899719) (lf 68725718556749)) (node (node (lf 120407194837147) (lf 14093884494345342271550) (lf 120407194837147) (lf 120407194837147)) (node (lf 93091568025196665124454420) (lf 138549740404776) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 6241787981) (lf 9371954918370892693662)) (node (node (lf 10625756950164884652056) (lf 3424537) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570860061) (lf 139652204838996) (lf 68723570860061) (lf 68723570860061)) (lf 6107586627) (lf 15369789637)) (node (node (lf 95668787273890) (lf 3342663) (lf 95668787273890) (lf 95668787273890)) (lf 106115691389105) (lf 12691792317210438565960) (lf 68726792478797))))) (node (node (node (node (node (lf 141841429446674) (lf 8389501005) (lf 141841429446674) (lf 141841429446674)) (node (lf 26940786663461) (lf 3490121) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744801) (lf 14564384981)) (node (node (lf 99516339626131) (lf 1007715) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 3408241) (lf 3288719403) (lf 3288719403)) (lf 12027736550504854511682) (lf 123709890977997)) (node (node (lf 120409073901723) (lf 140203773386943) (lf 120409073901723) (lf 120409073901723)) (node (lf 99517816152213) (lf 109963242962996) (lf 99517816152213) (lf 99517816152213)) (lf 100344827939109294114947140) (lf 53332690051105)) (node (node (lf 123708011454623) (lf 3195163) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311901) (lf 128657222615126) (lf 68723839311901) (lf 68723839311901)) (lf 14295916691) (lf 15369543845))) (node (node (node (lf 630829) (lf 1135037413527748780) (lf 630829) (lf 630829)) (node (lf 11879653513) (lf 3490133) (lf 11879653513) (lf 11879653513)) (lf 6644359235) (lf 8265118743802991411352)) (node (node (lf 1252047977422446610) (lf 7852433461) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 16040452267) (lf 3195259) (lf 16040452267) (lf 16040452267)) (lf 48933703852103) (lf 8265136760400524181660)) (node (node (lf 10805813403) (lf 1157564759124213952) (lf 10805813403) (lf 10805813403)) (node (lf 106115288703129) (lf 1835104) (lf 106115288703129) (lf 106115288703129)) (lf 7449747535) (lf 123710025179297)) (node (node (lf 6644129827) (lf 3408169) (lf 6644129827) (lf 6644129827)) (node (lf 106115557138589) (lf 138553766936676) (lf 106115557138589) (lf 106115557138589)) (lf 102762974726248130400632852) (lf 15503777959))) (node (node (node (lf 1812111379) (lf 69826438291503) (lf 1812111379) (lf 1812111379)) (node (lf 129205167038635) (lf 3342685) (lf 129205167038635) (lf 129205167038635)) (lf 55531042021443) (lf 121510733439179)) (node (node (lf 84628054252200188107194376) (lf 8255266907) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 106114751783085) (lf 92369177608216) (lf 106114751783085) (lf 106114751783085)) (lf 7969930299079227113608) (lf 69825364451415)) (node (node (lf 2080595991) (lf 3211529) (lf 2080595991) (lf 2080595991)) (node (lf 34638576050203) (lf 139650460008506) (lf 34638576050203) (lf 34638576050203)) (lf 16040714439) (lf 7181475939)) (node (node (lf 55528894275619) (lf 3473717) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956079) (lf 52232641372183) (lf 61030076801067))) (node (node (node (lf 7748434236364146507923) (lf 7315529777) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009381) (lf 3506533) (lf 4094009381) (lf 4094009381)) (lf 125908377247941) (lf 53332555816989)) (node (node (lf 7969822190145161576584) (lf 140754468831452) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12550824099) (lf 1376296) (lf 12550824099) (lf 12550824099)) (lf 120410416439491) (lf 122610245099727)) (node (node (lf 14966841503) (lf 3178773) (lf 14966841503) (lf 14966841503)) (node (lf 846779546229620890) (lf 126457259802696) (lf 846779546229620890) (lf 846779546229620890)) (lf 123159329751244) (lf 15772442819)) (node (node (lf 1026915284316102818) (lf 3440961) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1144019321196232862) (lf 1777753) (lf 1071986469458493610)))) (node (node (node (node (lf 13020446866) (lf 110016824868412175078228012) (lf 13020446866) (lf 13020446866)) (node (lf 26940786647049) (lf 3244363) (lf 26940786647049) (lf 26940786647049)) (lf 7121298999747529801888) (lf 14564384969)) (node (node (lf 117108525703317) (lf 811059) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 3506545) (lf 3154468903) (lf 3154468903)) (lf 118211393151171) (lf 139103053766869)) (node (node (lf 1286173) (lf 1153061708313116862) (lf 1286173) (lf 1286173)) (node (lf 103915996881045) (lf 123157382692916) (lf 103915996881045) (lf 103915996881045)) (lf 15906480331) (lf 53332555735073)) (node (node (lf 123708011454617) (lf 3359007) (lf 123708011454617) (lf 123708011454617)) (node (lf 95509714830349899919622172) (lf 125358956118106) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 14698569923) (lf 61029808365639))) (node (node (node (lf 1679533) (lf 7449960527) (lf 1679533) (lf 1679533)) (node (lf 32438613270563) (lf 3424599) (lf 32438613270563) (lf 32438613270563)) (lf 14161584323) (lf 51133398278171)) (node (node (lf 86871620378770) (lf 2105561) (lf 86871620378770) (lf 86871620378770)) (node (lf 8781505959783715651750) (lf 3416479) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101460473106039095364) (lf 9298167940976408625308)) (node (node (lf 10805813397) (lf 3219847) (lf 10805813397) (lf 10805813397)) (node (lf 12416622745) (lf 2064508) (lf 12416622745) (lf 12416622745)) (lf 6375989319) (lf 123709890961569)) (node (node (lf 12013838499) (lf 3522857) (lf 12013838499) (lf 12013838499)) (node (lf 139100905971885) (lf 139653412798566) (lf 139100905971885) (lf 139100905971885)) (lf 121510599237829) (lf 15504023721))) (node (node (node (lf 3422773267) (lf 140203773485263) (lf 3422773267) (lf 3422773267)) (node (lf 129205167022243) (lf 3408225) (lf 129205167022243) (lf 129205167022243)) (lf 55531042086981) (lf 122610245066907)) (node (node (lf 88520954929289) (lf 2072701) (lf 88520954929289) (lf 88520954929289)) (node (lf 105564995961004) (lf 105563317338136) (lf 105564995961004) (lf 105564995961004)) (lf 58829979623499) (lf 69825364418639)) (node (node (lf 6375596055) (lf 3195149) (lf 6375596055) (lf 6375596055)) (node (lf 105016045559987) (lf 119859653066816) (lf 105016045559987) (lf 105016045559987)) (lf 53331750412361) (lf 6913024067)) (node (node (lf 55528894341157) (lf 3391803) (lf 55528894341157) (lf 55528894341157)) (lf 11732417495893935505438) (lf 103367511432038939215052822) (lf 109412288167125515646877738))) (node (node (node (lf 29139004465171) (lf 1657385143260282928) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686315) (lf 3424615) (lf 11879686315) (lf 11879686315)) (lf 1026937276964839618) (lf 68725718605901)) (node (node (lf 50029725442067) (lf 1153060608667254972) (lf 50029725442067) (lf 50029725442067)) (node (lf 33538661834789) (lf 116559507521576) (lf 33538661834789) (lf 33538661834789)) (lf 1053955576194228418) (lf 140202699612319)) (node (node (lf 53328528793625) (lf 3293461) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738222026797) (lf 117661971955796) (lf 35738222026797) (lf 35738222026797)) (lf 5839167571) (lf 59930162274341)) (node (node (lf 1368103) (lf 3547567) (lf 1368103) (lf 1368103)) (lf 11806208975238779568160) (lf 53332287348809) (lf 7315742821)))) (node (node (node (node (lf 145140366901257) (lf 139104127639757) (lf 145140366901257) (lf 145140366901257)) (node (lf 10920724719606218145800) (lf 3457359) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 9445602264933327044768) (lf 123709622493337)) (node (node (lf 954848893111279762) (lf 1859763) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 7449468967) (lf 3424627) (lf 7449468967) (lf 7449468967)) (lf 963883583378350274) (lf 123709890928845)) (node (node (lf 6241361947) (lf 141304359002305) (lf 6241361947) (lf 6241361947)) (node (lf 846776247694688404) (lf 138550545711156) (lf 846776247694688404) (lf 846776247694688404)) (lf 14832738501) (lf 12986944728738332016672)) (node (node (lf 1008911880453079192) (lf 3277089) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115557187741) (lf 139652607492186) (lf 106115557187741) (lf 106115557187741)) (lf 48933972369477) (lf 13208400242012121219110))) (node (node (node (lf 647215) (lf 7449927727) (lf 647215) (lf 647215)) (node (lf 58827831861283) (lf 3178841) (lf 58827831861283) (lf 58827831861283)) (lf 15235342531) (lf 104576584825608357357961290)) (node (node (lf 1253401) (lf 17181638840) (lf 1253401) (lf 1253401)) (node (lf 3288719401) (lf 3539325) (lf 3288719401) (lf 3288719401)) (lf 13490512069) (lf 69825498701915)) (node (node (lf 14832345237) (lf 3350935) (lf 14832345237) (lf 14832345237)) (node (lf 12416524441) (lf 116560715481146) (lf 12416524441) (lf 12416524441)) (lf 14027448523) (lf 9445746397716005191888)) (node (node (lf 15235080355) (lf 3260715) (lf 15235080355) (lf 15235080355)) (lf 9298023808194401697948) (lf 990910679573217476) (lf 1876137))) (node (node (node (lf 10403094675) (lf 1144045712696983758) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064422562) (lf 3514795) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 112713432342723) (lf 999920078253867162)) (node (node (lf 101715094446217) (lf 14020088513050675216444) (lf 101715094446217) (lf 101715094446217)) (node (lf 3959857203) (lf 119856968712216) (lf 3959857203) (lf 3959857203)) (lf 12175256455500821782594) (lf 123710025195727)) (node (node (lf 10805829783) (lf 3326221) (lf 10805829783) (lf 10805829783)) (node (lf 103916399583387) (lf 128655746220096) (lf 103916399583387) (lf 103916399583387)) (lf 5436448841) (lf 106993846205060452603936802)) (node (node (lf 99517145063587) (lf 3522875) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117039) (lf 122610110881943) (lf 130307900334283))) (node (node (node (lf 46731190542357) (lf 1007733) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879686309) (lf 3359083) (lf 11879686309) (lf 11879686309)) (lf 56629748359235) (lf 53332555767837)) (node (node (lf 10404224882845128286226) (lf 14093884496544902529086) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 93091568025198314593337380) (lf 125355600674856) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 5167996997) (lf 8265145767599913156766)) (node (node (lf 53330676293661) (lf 3277079) (lf 53330676293661) (lf 53330676293661)) (node (lf 33539064504349) (lf 126458065109076) (lf 33539064504349) (lf 33539064504349)) (lf 6107619411) (lf 13134604253569890156580)) (node (node (lf 1324114368627269666) (lf 3342661) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 106115691421881) (lf 53332287332377) (lf 68726792478821)))) (node (node (node (node (lf 13423018121) (lf 1135037413930598604) (lf 13423018121) (lf 13423018121)) (node (lf 11342766217) (lf 3375445) (lf 11342766217) (lf 11342766217)) (lf 5033730115) (lf 15101272265)) (node (node (lf 1237015) (lf 8389566549) (lf 1237015) (lf 1237015)) (node (lf 12819243183) (lf 3252619) (lf 12819243183) (lf 12819243183)) (lf 1035945575865442498) (lf 139103322218653)) (node (node (lf 4093878293) (lf 17249050849) (lf 4093878293) (lf 4093878293)) (node (lf 35737953542169) (lf 1638472) (lf 35737953542169) (lf 35737953542169)) (lf 1695823) (lf 141302345490653)) (node (node (lf 2885984291) (lf 3162407) (lf 2885984291) (lf 2885984291)) (node (lf 139100906021045) (lf 138553498501216) (lf 139100906021045) (lf 139100906021045)) (lf 48933972254741) (lf 16040911075))) (node (node (node (lf 1695919) (lf 61030076833871) (lf 1695919) (lf 1695919)) (node (lf 102816082665643) (lf 3440987) (lf 102816082665643) (lf 102816082665643)) (lf 1613893) (lf 104576584825607806998102042)) (node (node (lf 48929945329673) (lf 8389615675) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362477613) (lf 3441023) (lf 4362477613) (lf 4362477613)) (lf 14564270277) (lf 53332690001951)) (node (node (lf 2214846491) (lf 3514795) (lf 2214846491) (lf 2214846491)) (node (lf 34638710399003) (lf 125356808634426) (lf 34638710399003) (lf 34638710399003)) (lf 13893198023) (lf 9445746397715736690848)) (node (node (lf 1351717) (lf 3211569) (lf 1351717) (lf 1351717)) (lf 1564735) (lf 990910679573102740) (lf 61030211084331))) (node (node (node (lf 12013723795) (lf 1144045712428351662) (lf 12013723795) (lf 12013723795)) (node (lf 7315234859) (lf 3375461) (lf 7315234859) (lf 7315234859)) (lf 125907840311491) (lf 1810525)) (node (node (lf 6789122479188201341064) (lf 141304224653533) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840787) (lf 128653061865496) (lf 3959840787) (lf 3959840787)) (lf 129206509478091) (lf 140202833862871)) (node (node (lf 12819095707) (lf 3260687) (lf 12819095707) (lf 12819095707)) (node (lf 102816351084699) (lf 117661166649416) (lf 102816351084699) (lf 102816351084699)) (lf 123709085573325) (lf 15369789603)) (node (node (lf 99517413531813) (lf 3277119) (lf 99517413531813) (lf 99517413531813)) (lf 864796144299262110) (lf 999917878962176150) (lf 131407411765419))) (node (node (node (lf 10182981046451145187346) (lf 1007735) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 15906218149) (lf 3178861) (lf 15906218149) (lf 15906218149)) (lf 56630687883331) (lf 68725718556701)) (node (node (lf 102814874558611) (lf 115457101795695841518534718) (lf 102814874558611) (lf 102814874558611)) (node (lf 93091568025198314593222676) (lf 139649252048936) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 7315529805) (lf 9371950412022486253726)) (node (node (lf 10625756967207516225564) (lf 3473689) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738221977645) (lf 119861129461846) (lf 35738221977645) (lf 35738221977645)) (lf 6107586579) (lf 15369789605)) (node (node (lf 126455112851618) (lf 3375433) (lf 126455112851618) (lf 126455112851618)) (lf 106115691389089) (lf 12691760790363645214744) (lf 68726792478765))))) (node (node (node (node (node (lf 1335443) (lf 8389500973) (lf 1335443) (lf 1335443)) (node (lf 31338833174565) (lf 3539273) (lf 31338833174565) (lf 31338833174565)) (lf 106115557171361) (lf 119311441764505)) (node (node (lf 117108525670547) (lf 1007699) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 3441009) (lf 3288719399) (lf 3288719399)) (lf 118210990497987) (lf 139103322218715)) (node (node (lf 120409073868947) (lf 140754603065566) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916265447589) (lf 116560312827956) (lf 103916265447589) (lf 103916265447589)) (lf 14027432139) (lf 53332690018385)) (node (node (lf 106113677893785) (lf 3244315) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570810925) (lf 138552827412566) (lf 68723570810925) (lf 68723570810925)) (lf 14698602707) (lf 130307497435301))) (node (node (node (lf 147339658756124) (lf 1957999) (lf 147339658756124) (lf 147339658756124)) (node (lf 6789194545579406164104) (lf 3539285) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 6644392003) (lf 1794139)) (node (node (lf 118207768879251) (lf 8523800679) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 3219847) (lf 12819226791) (lf 12819226791)) (lf 48933703852101) (lf 9298167940976811344028)) (node (node (lf 10537361557) (lf 3162371) (lf 10537361557) (lf 10537361557)) (node (lf 12953526453) (lf 1867876) (lf 12953526453) (lf 12953526453)) (lf 5302214727) (lf 123710025113761)) (node (node (lf 87650737709102135901454371) (lf 3424553) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 139101174472885) (lf 139653278580836) (lf 139101174472885) (lf 139101174472885)) (lf 102762974708232082422267924) (lf 1071983720075411622))) (node (node (node (lf 5570207763) (lf 140203773485287) (lf 5570207763) (lf 5570207763)) (node (lf 102816082649251) (lf 3318163) (lf 102816082649251) (lf 102816082649251)) (lf 46734412161093) (lf 121510733439131)) (node (node (lf 88520954929301) (lf 8255266875) (lf 88520954929301) (lf 88520954929301)) (node (lf 106114751783081) (lf 98966247473176) (lf 106114751783081) (lf 106114751783081)) (lf 1663051) (lf 52232909938719)) (node (node (lf 4228112411) (lf 3227913) (lf 4228112411) (lf 4228112411)) (node (lf 94905178124558541550665770) (lf 109964048269376) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 16040845519) (lf 6778806339)) (node (node (lf 29140078370853) (lf 3506485) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956063) (lf 103367511432038939215151174) (lf 109412288176133265261609034))) (node (node (node (lf 1220629) (lf 202317522370640) (lf 1220629) (lf 1220629)) (node (lf 7315234853) (lf 3539301) (lf 7315234853) (lf 7315234853)) (lf 954875284611965122) (lf 51133398294605)) (node (node (lf 7969822190145161560200) (lf 140754468831420) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12550824083) (lf 102265856147496) (lf 12550824083) (lf 12550824083)) (lf 129207314800843) (lf 140202699612375)) (node (node (lf 8191210140627843104918) (lf 3195157) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 855786745484361882) (lf 128656283091016) (lf 855786745484361882) (lf 855786745484361882)) (lf 123159329751240) (lf 15772442787)) (node (node (lf 1026919682362613922) (lf 3473729) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 1581121) (lf 53332287348821) (lf 1062978719843958954)))) (node (node (node (node (lf 1122313) (lf 139104127639781) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 3260747) (lf 31338833158153) (lf 31338833158153)) (lf 9445602264933595545776) (lf 14564384921)) (node (node (lf 117110136316053) (lf 679987) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243499) (lf 3539313) (lf 4228243499) (lf 4228243499)) (lf 127007486173379) (lf 121510733455517)) (node (node (lf 2214830107) (lf 140203706269886) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163571364) (lf 125356405981236) (lf 846777897163571364) (lf 846777897163571364)) (lf 14027432133) (lf 12986944728738600517712)) (node (node (lf 864779649745649816) (lf 3522847) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 95509714830349899516968988) (lf 126458467762266) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 14698569875) (lf 61029808365607))) (node (node (node (lf 13691617436) (lf 7449960495) (lf 13691617436) (lf 13691617436)) (node (lf 58827831877675) (lf 3473751) (lf 58827831877675) (lf 58827831877675)) (lf 15235326147) (lf 52232909905995)) (node (node (lf 117657945956498) (lf 2105529) (lf 117657945956498) (lf 117657945956498)) (node (lf 1450033) (lf 3441021) (lf 1450033) (lf 1450033)) (lf 12101460469257547055112) (lf 1826911)) (node (node (lf 12684894365) (lf 3227907) (lf 12684894365) (lf 12684894365)) (node (lf 106115288604825) (lf 2080894) (lf 106115288604825) (lf 106115288604825)) (lf 7449731143) (lf 123709890896033)) (node (node (lf 15235063971) (lf 3162411) (lf 15235063971) (lf 15235063971)) (node (lf 139100905971869) (lf 138554169589866) (lf 139100905971869) (lf 139100905971869)) (lf 121510599237781) (lf 1892553))) (node (node (node (lf 5570256915) (lf 140203773485231) (lf 5570256915) (lf 5570256915)) (node (lf 837765199746654370) (lf 3440993) (lf 837765199746654370) (lf 837765199746654370)) (lf 11953868503918762827842) (lf 122610245001371)) (node (node (lf 101715631349911) (lf 68727732019261) (lf 101715631349911) (lf 101715631349911)) (node (lf 105564995961000) (lf 109961363914776) (lf 105564995961000) (lf 105564995961000)) (lf 50033081278531) (lf 69825364418591)) (node (node (lf 6375858207) (lf 3244301) (lf 6375858207) (lf 6375858207)) (node (lf 105016045559979) (lf 123158187999296) (lf 105016045559979) (lf 105016045559979)) (lf 5436465225) (lf 6913024035)) (node (node (lf 10773132750418941878306) (lf 3440955) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115691405487) (lf 103367511432038389123694614) (lf 109412288176132714901618730))) (node (node (node (lf 46731190509587) (lf 202317522141232) (lf 46731190509587) (lf 46731190509587)) (node (lf 11611234469) (lf 3457383) (lf 11611234469) (lf 11611234469)) (lf 1026937276964864197) (lf 68725718605853)) (node (node (lf 50031738724379) (lf 2089087) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661834773) (lf 117659019165736) (lf 33538661834773) (lf 33538661834773)) (lf 1053962173398221003) (lf 140202699579599)) (node (node (lf 53330676293663) (lf 3326229) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738222026781) (lf 119860995244116) (lf 35738222026781) (lf 35738222026781)) (lf 6107603027) (lf 13134604257418382426180)) (node (node (lf 25841275035683) (lf 3178821) (lf 25841275035683) (lf 25841275035683)) (lf 11806208975238779502624) (lf 53332287348761) (lf 8389501035)))) (node (node (node (node (lf 145140367032329) (lf 139104127639725) (lf 145140367032329) (lf 145140367032329)) (node (lf 10920724719606218129416) (lf 3178833) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 9445602263833815416992) (lf 14564368585)) (node (node (lf 954862087250813074) (lf 1728691) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7449600047) (lf 3473779) (lf 7449600047) (lf 7449600047)) (lf 1035941177416278210) (lf 139103322218709)) (node (node (lf 2214830101) (lf 17249067233) (lf 2214830101) (lf 2214830101)) (node (lf 846777897163456660) (lf 139650057355316) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906480325) (lf 12986944727638820388896)) (node (node (lf 1008911880453062808) (lf 3457315) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 139101174472891) (lf 125359358771296) (lf 139101174472891) (lf 139101174472891)) (lf 48933972369429) (lf 13208364209366475784230))) (node (node (node (lf 148439304618014) (lf 8523735119) (lf 148439304618014) (lf 148439304618014)) (node (lf 10994520702001000833058) (lf 3277145) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14161633475) (lf 104576584825608357357961242)) (node (node (lf 18143619768341) (lf 8523849851) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362477615) (lf 3359103) (lf 4362477615) (lf 4362477615)) (lf 14027399367) (lf 53332690034719)) (node (node (lf 14832607389) (lf 3416479) (lf 14832607389) (lf 14832607389)) (node (lf 864792845361676440) (lf 117660227125306) (lf 864792845361676440) (lf 864792845361676440)) (lf 14027448519) (lf 8302034753247350751392)) (node (node (lf 12013887651) (lf 3309867) (lf 12013887651) (lf 12013887651)) (lf 9298023808194401632412) (lf 990910679573217428) (lf 1646761))) (node (node (node (lf 12013707411) (lf 1144045712696983726) (lf 12013707411) (lf 12013707411)) (node (lf 1417261) (lf 3539297) (lf 1417261) (lf 1417261)) (lf 117111478853827) (lf 999920078253801626)) (node (node (lf 119307280490633) (lf 14020088513050138345532) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557187619) (lf 123155503644696) (lf 3557187619) (lf 3557187619)) (lf 12175328513094859710530) (lf 140202833862875)) (node (node (lf 12819112095) (lf 3162383) (lf 12819112095) (lf 12819112095)) (node (lf 105015911276715) (lf 138551351017536) (lf 105015911276715) (lf 105015911276715)) (lf 6510223437) (lf 15504023779)) (node (node (lf 99517413499043) (lf 3277117) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117023) (lf 122609976631495) (lf 130307900334251))) (node (node (node (lf 46732801155093) (lf 958563) (lf 46732801155093) (lf 46732801155093)) (node (lf 12685025453) (lf 3391851) (lf 12685025453) (lf 12685025453)) (lf 47834058006599) (lf 68725987057741)) (node (node (lf 10404368998033204142098) (lf 14093884496544902398014) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 93091568025198314593337364) (lf 126455112319016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 7315497035) (lf 9371954918371161194654)) (node (node (lf 53330676293657) (lf 3375385) (lf 53330676293657) (lf 53330676293657)) (node (lf 68723570860085) (lf 128657088397396) (lf 68723570860085) (lf 68723570860085)) (lf 5839151171) (lf 13134604257418382180388)) (node (node (lf 96218610196643) (lf 3162439) (lf 96218610196643) (lf 96218610196643)) (lf 106115691421857) (lf 48933972287513) (lf 59930565189709)))) (node (node (node (node (lf 13423149193) (lf 1135037413930598572) (lf 13423149193) (lf 13423149193)) (node (lf 11879653541) (lf 3391829) (lf 11879653541) (lf 11879653541)) (lf 6644342851) (lf 123709622395033)) (node (node (lf 47830433718291) (lf 8389566517) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040468655) (lf 3449251) (lf 16040468655) (lf 16040468655)) (lf 1646665) (lf 139103053717709)) (node (node (lf 6241361941) (lf 17249050817) (lf 6241361941) (lf 6241361941)) (node (lf 31339638497305) (lf 1736788) (lf 31339638497305) (lf 31339638497305)) (lf 5436465227) (lf 123710025212065)) (node (node (lf 6644080675) (lf 3211559) (lf 6644080675) (lf 6644080675)) (node (lf 139100906021037) (lf 139653010145376) (lf 139100906021037) (lf 139100906021037)) (lf 51132995510293) (lf 15504007367))) (node (node (node (lf 13825851550) (lf 61030076833839) (lf 13825851550) (lf 13825851550)) (node (lf 129204361732267) (lf 3490139) (lf 129204361732267) (lf 129204361732267)) (lf 46734143692867) (lf 122610379350227)) (node (node (lf 84628054252200188107210772) (lf 8523833451) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4362477609) (lf 3473791) (lf 4362477609) (lf 4362477609)) (lf 13490495625) (lf 69825498701903)) (node (node (lf 2214846487) (lf 3547567) (lf 2214846487) (lf 2214846487)) (node (lf 33539064487979) (lf 126456320278586) (lf 33539064487979) (lf 33539064487979)) (lf 14966972619) (lf 9445746396616225063072)) (node (node (lf 29139809902627) (lf 3375413) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244527) (lf 1761367) (lf 59930565173323))) (node (node (node (lf 14161207443) (lf 7449976913) (lf 14161207443) (lf 14161207443)) (node (lf 3288703013) (lf 3391845) (lf 3288703013) (lf 3288703013)) (lf 125908377182403) (lf 53332555817045)) (node (node (lf 7969714099905612644488) (lf 141304224653501) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12550840499) (lf 138548666662936) (lf 12550840499) (lf 12550840499)) (lf 120410282221763) (lf 123710025162911)) (node (node (lf 14966579355) (lf 3293455) (lf 14966579355) (lf 14966579355)) (node (lf 855787295844221098) (lf 119860189937736) (lf 855787295844221098) (lf 855787295844221098)) (lf 123709085573321) (lf 15772475619)) (node (node (lf 125906229469349) (lf 3350935) (lf 125906229469349) (lf 125906229469349)) (lf 1144019871287689390) (lf 972895731106496662) (lf 129207851638955))) (node (node (node (lf 10182981059645553156114) (lf 974947) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 15906349229) (lf 3309933) (lf 15906349229) (lf 15906349229)) (lf 56630687948871) (lf 105180088500219139439820828)) (node (node (lf 120407060603027) (lf 141304358887647) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973740181) (lf 1474612) (lf 101716973740181) (lf 101716973740181)) (lf 6241755205) (lf 1843297)) (node (node (lf 123705863954589) (lf 3490073) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738221977629) (lf 123159664394326) (lf 35738221977629) (lf 35738221977629)) (lf 14430150867) (lf 130307497681093)) (node (node (lf 126455515512999) (lf 3408201) (lf 126455515512999) (lf 126455515512999)) (lf 141300197744825) (lf 12691792317210438467608) (lf 8389501029))))))
set_option maxRecDepth 524288 in
private def p1672693 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x2af4536ca9f14d9365e45081cb05ea31d462f493d9ace24f45464d95800e00243b44d9394562ab45494c21984235e26c8c2bf0429363e4528d4e9b1b0afc4344d8b889616826c4c6d70e75361e2b685a09b0b06bc44c4d83905623ca6c0c58f021133b63a287ed105633b43b84d7f99ba1dc26bec827120d35ee1b488ea9af315b42d24d778d0e23a2677c17719dd35d627686529ae713b432d49eb8ed2226249fc93f13d535c641d87929adf1aec4794d6d8ada19cc2d28cd511b135ae46c8bbf977e29826b4c55910cd359e2ac88709acb11ec3cc4d6390761e526b0c4490edd357e2208473095d35762bb89269ab7197421e85ba9ab31fd44694d578cea30662b8857317bd1fde3a287f7089a1dba5f8c067062524ae553892a925b24b42228c1897b72fc401b499d804e2f6c4ce4d5584ca097c1f94bd788f615644338a83157222ac5eb4d5380e60bda652c077194935460f687949297252c0134d4f8ada353603b85a49a97112c3b74d4985b2249a494cc850edd249e49489269a8f11ec2e34d4580ee0bda6a1c44b1a831dbc53185a09947161c6514d3f845e08d431b863501de03cc26984cd17bd34f643f8873039634dc69dcc750ee134e61e188f89a6f220c439807703960c7c17c4a09954628221dac42b0a1211b21d9c3b500520eca69ac5810ca934ce02e80ac991f0eac6474d2f9a5e1a6c40c88e49a5f327c6974d3183161a7439c4d2f91ca239c34e8c8e9a5b30e42754d2b920e242c1eb8c4a9a5314542334d27972e182c5c04d259a4a2d843058b5c9a4b183430e8b7e9a4714542364d219a3a206440d8a75005e347e1d588e89a3b239447383a914e9302e18f8011018929d63498c0a9283250453a8a910f8e18bc4484d1b874e0c4268cc851007d342668489c09933181c64c4d1784fa00ba501ca8b1405345613d802e9a270cb445a4d1194ba20c44a08ab711f9343e4688d0d98e62aa2685c8311965342655689a49a0f31d41794d058d76333c681cc6d0b8d340654f8a2c984330842e34a29957228a267fc2bf042d33f66318a5c93bb00dc1e6895d1502277267dc55d0a3533e623d879299ef1d6444c4cf592e22a8c4c84cbb8a4632ea679c5b30629258616f8391061d24d601b893512c133c61bb834899df156438a4ced99ba23ca675ca69157227f2674c1070cb532d62c38cb499cf32c42594cc19982168a50fca1f155a2932672c429092d338e453884311e53386083836699bf0e9c47449ad927e26b24d3ca9f134d33766398a5c99b7335c46a4cd9990a317a66bcbbf138533565df8a2099a720c4668c7430f251dde3a187988ee71dcc43b8776999f1aec45488f6999b1bbc665c851120d33264798cc798e6292a662ccb712f1330e153803e9983288438b8939149d305660a8ab6997f32dc4f14cbd8e2a32ee29288f299730c9c45a4cb7955a270265ac6d30bb932ce63988f4996327fc657caad14bd25fe52a897e93072a8c4c145ab91ee14c447a45a38b4621e42d54cad806e03dc4ac8985954e2612655c4e90cb132a61ce8360994f11940174ca58ada169a4d4c37111a924ee49d89a899471b94650c4e70cb5327e40d802e993b2ab45554c9b98e626fa4d1c9a3156d32662bf85de992f0f4c5e84c958dba1772648c5811921324e274865a99231a0c32a49c9927e2722647c3a9005d32362d38c8b927a2892644c91f1169321e48e88b4990b169c531ca631516288a641c2f91903289463fca55138d31f64ff8c7b955a287a63ccc7313f931de3ba8c7598462712639cab9156d268637385e285fb2a744d042f385e621ec17e4c71868e272e4a089ca940b24f45024c6f901e239a636ca2d153e2af2635c95b13f32a744fc4c698afe180c2ef4c67931226d654089b498cb0b541bb82f498c72ae45344c618a2a00ba62fc8a108961dd262ec7430ee1316e48b8c598c4222d262bc3a3005d3156462856f112130e62858c3898a715fc30285dc98a30a1411b4c4f883a13d426a8451189b282455189ee9897151461f4c49849a1fa2623c7450fda1f22622c7450fea1f1a621caa918832ae453a4c3f855600fa5e6c89f179930f64148b989877143432c49a39572268a61cc50d11c930de44b83530ca930d6082803e986708f41b14c3187b60f6401f4a6f951629ba5e1cbc3000930be03385a4985b06f43c44c2b827200ba614c3db0de2243a613c19702cd30960838654984724ec5314c21982a28a260fc6ed183b1bac01f4c1b8ebe226260cc92b0009305e49b8a1f0b4930564a08a1c98271e243da81e297bb00140e68bdc98231964607c58f181b16340064c0b8d2200ba604c3a117a9301e1d08c05873e00ba601c2e518030b9c0064bff8fc61fa413f850d005d2ff60808bd497f724444854bf9922223925fbc4e3005d2fd64278bf3909a00fa5f8c95917df009c5f6c92d12992fae414879497d324a40388927924e00125f3c76509d21f9a5f2c7650ece00325f1c07117c301e45efc00517bb009c4938bdb9546252a5eccaa3124d2f5e534879297ab205c40a802e97a7139c375865297a30b7c1c88360979f1ffc5e6c38111a52f2e24585da9793112c5b04bc791561e4a5e2c4e508752f0e01b892b154e25625e0c959006d2efe49c8aae977b10bc21587e0977716242c5800c977307541894bb7811e16e25dac127005d) (ReplayFast.packedGroup 6 0x14ca282ca130a0909ae4dd826a92bb26e413541a7932e069a0a8c98f02a125564c681508247262c091405192c6014201bc95f006d25464ae8036804f2554013494f929e009a499c951004d00164998004926324c4002492f925e0012624c767189134fe4638d3e9c7b228471e4c558e8a3152676c8bf19d937364548dcc9d3f22ac74f4e258ffe3892726c8a31c9938fe4508e3e9c931d0c7244d6d913a35b26d7c0611b5d385e2c78e169bb7163c6ed4bcf91362f3a039c89f00e53b8e44f8ee29c6b22a471a4cd3914e334a69cc8c31a71356644d8d589d830cd47604dd3913e374a654c2df195134c64908d308fef22843fb4c65913e3192786c8b71799311645c8c449d93247c7644eb5864e2582628c3231d69096612c8c509c9714247254f0b83aa077412842cd84da0b32784c177063a0fb2783c1370d5a3c1601683ba9e07139c3294f01872e35da77fcab711e93bf627387e09df709e420b4ef98942219a77bc4e70ebe21243f04ef589ce152253dca8b14f53bce00c80e69de331cc6c14ee18fb219624e1ca9f138529de5568a7692b30494208494d916e3b8c420803712b22a9c4a68ee10ffa1fec0134eef82be0d82776c069017d3bae122835e92af255c01b4ee984e60942773c6dd121536e623d8db89dcb14243c44453896212cc20d84529dc719e41c488d49dc3234c4688389070e19dc013407380e60e2417b4edf823e0bda4a9c027148e254a76ec6c50aea171a76dc8b91db31fbc4694ed78cc62dba6e6c5591b9a38d2544ca891516294276acc9d14553b4e098802e9d373a6c4334ed19a1a377a767c8b711a53b364a2892b925600125f6c2c1004e2fb44de49f3953a27ca765c24b06bd27c655389f09d930e5c4734a2d953e28b42e44ec780aa049c04c4ec5836606c41af4ec3956e21a2760c0190c46039275fc8bb0cc6234275ec26f06bd3aee41d88f29d7309341af4eb78fde2dda75ac1df12c13ace1b4840e9c170b9c7054eb1890e176a757c6e7121d3ab61578eab83da089a754c58711313a9e2388ea09d4b054c09281909d47061408281669d3f3a7c3c94ea18a9613126e5c86714d3372c5344e9f9116172a74ec8691d37234c74ccc9d15093a5e1b3835f02522ffa40fc03712ae250a40ec81d005a207a6d7c0631b5d3a5645c8c4693ef2a8c4fb4e938ee21dcc3a3844e9d231d0c45388310f293a3e47a8e8d87862c6a745cb2111522cba744cbad11522e0a743c02b00522082742c5810d1a23a469a8e838ca609fc0948c39005d0f860b0816518a50f7e1f0803907bd04665578a4f0cf2235408c87109d031b3c47b4e7f9c4623d273ec0c1017e05dc579801116c139ee350869f005d39e634d869d005d39de35c87150a42171a73ac02b005a0ec2739c55910521fbc4334e718bce361a737c313061e04cc04a4e6d96820dc45aa4d438e86350a702c3a71c0935062b785f31a812a4e54988909cd70cac57f4e6988962c72733c6f10dde00fa732cb3516662cec59c8e638be615bc6c54e618de200fa72fc2d51631397645288a316e5396e18d8b1a9c8b15fc7224c55889631543b78c23152d39661ea803e9caf01dc5644e4d839639346d64e5582c2178a729c6550cae10dc2764e518e861d145d44e4f825219624abcaa312ad393663a82f49c9710ac2764e498f2633f43b74d939122364c2e34e4791462c9a722c6050b6d390e01b80a312ba2a044ba4a5f955a297a720c2d505e938fe2d08a630ee938264558e089c7b112c2568c7d0b4138ee48889069c730ddc55788d89c6f22e43fa88d09c6b22dc6b74e33916e2342718c2bf10e138be5598c8b1af138b644e87ff089638ae4688cd50b41288654f8a209c53211c4834e278b8a12c2712c89b11a22efc3b84a61953e29824bdca9f12f5388e70c8abe9c43246445a4e1f8fbe196a70ec1af0ed1386e45b87ff19a6373c4684a01953e28026f0c6031bc1386653787929c2f002402d8d729c2b22fc47a4e138fbe0d9a708c0610211383e0048491015a178a706c7430ffe352a555caad1555382e02d83609c13171c3c98a6f145d381e17488989c0b0e741ee4e039bee279a700c8a719a6366447b4d9b8bda366a6ffcd9911e52aae55588d09bfb0e0444f88d49bf72afc6fcc86f1bef2a2c5444df588f637ce2ac84ac9be30b8c44c4c7f8afe176a512ca2518fe0bda6f7c3c311e937ae3f68dea9bdb20c423d8d039a0623ca2c8c007001616426f5c7450ee1256e4ad80369bd322cc20a4de7998e1c426f2ca4f0e2d378e38b8a5394aa294a6f0c57f1795377e45c8ddd8fde23426edc009020e35ca621cc430f91376644b84e917ce0d7432d4dd78ffe1dba6eac36911a9374e45e837711a926a645e89a89ba328a45254bd9800a2f644c84dcf98c62aa26e6c867156f2adc6e5cab91505372642e87e09b8f0b7c1b04dc5811e039a6e1cd0d11a9370668688f29b7f1c4446a8dbd993a293252fca5f18b936ee4148db98e961e4a4e0c36912731fac4734937949a293c49b89391382280417c84b31b63019c6d8493d927a294a6dbc3bd10d236d641389089b67022418a4db1887a16e26d7cd95113136b645181cb18b936ae3078d129b0722fc6c14da9840a21a26d3c7eb0edd36966318a1c98d731ac01b4da38bea36860bb87109b3f01dc17c4d9d8be6366e2ac870e9b33)) (q (ReplayFast.packedGroup 6 0x35e42e384250c6a1c3c27a84a100e23e9a67acf9f0ada33d458b8ae3161a23dc32f8abd15762b045108d011426294c2d08d790b8e172431a871108961134222811700863ec267accf511ee2e7c4488afc99eb0b542b68abd15762884680898d1426171c67a865f0c6a149c7c84cf5973a2bcc0e58cf49f3b242c7ce4fbb93da310469f87c89f3b3db47ce8b3b166a2d1459e8b0116722cdc32f8f710ade22a42f38fb518f6284c73285a11af218dc31a849f088a01e40388fb9137228a45608a4b11ee23cc38881410a560a5c7bc80f49f73171c2e48faf028a285407a8fb785ae24bc4c34fb5966a2cec2f388a9167215bc7b8865f1456293455d85c70b921c3c38888f711e6148409f8297126a25444fd89891f6e18dc51e8a2110623ed27dbc13f0092043c07a4fb5966a2ce42b78b3b0cbe39942d0849f088a120a7cece8b1f393ece5bd88a916d925765d388a917011fe63fc895c9f3b3eb47ce8afe9f6332bc2938faf142a0b6c4978f93141a253c26b87f914b53ebe3a187491f253eb646188c917293e767ce8b1e9f57149c7c984d7089213dc3b94fa991ca23a41d58bd49f3b3e745934fa78a4e27de22889ef13ee249c3a784829f4b171c2e4852709421c3c5258c7311ee3e8e1e48e429f3b2c8c5728f9d1f432c847cfc5e716493e767b68b2111222c927cbcc390876145c28a88e499eb0b546578c7b142a1d0c5cc87af16c2112c2d087730cba1fac47248918ade0b5432f8f97145629342e385c90e1e1c44290813f11220c6c18f8cf50c6e28f45108f91131933d609f80ef01e605e467a80a2912314840e5856f11221d1c3a48f91143a289c4f689c90c6e18d472080ef01e613cc7c04f918e921d1c3a185a11af2112c0388f909123072c2b782d5131a263c4488a3d1916272431b86351af22a6472080ef09e601dc1b98f9b82f23e6649989949f2f197c2b782d518f632dc5098a150b4235e454c86370c6a1d0c3a387490e8a112c226807900ee01c40788f930b8e28a4525870f0e22147c7cac17909ae283c4ca4f938a4e3e462418f8f800a27ea7c6c2d518f628542d0874308962e0c3d78b5c9f170b5463d8cb7142a0be472087470e9201e40388373124e252c7c4c6711f0f11342d04f8589ae3e0e4978a0c9eef1d1c7bb4f7d95ae3df456a4f8186e62f7a7bfc99102f13df62b7865f0e1e1c4465d8951132a05e408781170c6e16945108a3c9ef70f0c54c8c9b11ed3de64c28bc09eef1d245e14f759416135a7b9cf711ed52a661b58a989ee3230c4608b389edf230c7b54f6d9eda3dbc5c586c516fd3dbe35a86bb16f93db65cf8b890d622e527b5cf3d16313da611f87e49ecf16e421485de9ecb093474b4f638aae15445ed4f6191722caa7afc091074a0c427aec15f02153d6e0ac81909eb30a9415481ba9eaf07e43d34f55807a14fc7a9c7e91526093a7a8c8bd11722d027a7c5430a7e10ea7a6c16301613d2e29c85669e9305dc3894f479c622b127a2c54309393d0e45d88b91721358e3a588a71ac53d0658c8f3d1e7f229c5944f3d9d1a23da79acf3517621fd45d34f3b9b062caa79cc8290f8d3cde0af81089e6b2ec47988ba69e6739443fa876e9e631d143b74f138eb22a847894f2f95c22e7c57e8b6b0bf23cb62ac801109613cae37985470df200e40b1885d0f42177a794c54710ba3c9e01c86fa9e4b1d9c37bc2e111311bce37b803b0de53c8e45e88b716893c862c1876511313c7e22b84c49e3b058c0594c3d987a2e6a78dc2e1113206bc1874f1986220c5c17081e49e2f2b941908ac89e2b1fbc3ff8ba29e2716043ac845f09d216ec3f08a930cb220445da4f11964e2a8c57f4f0f96fa198c5bf4d59801606dc27587e89503350c5408d5911a1383e2dc81350b6938361718d6d8b0a2262550c68b154135664698377161a198c5854d43917622f459c4d2f859609e413687e298ab10ac22d8aa4953f001c1718a9e957322f46e988d10ffe2c3a556c377117a1ffc5518cd711a52a9e0158108954b1f845498824951706ac5454aa383963192550c6410d1e2a4c0174a9f81122a76189831104f6079254dc58109d2138c32084690b692a065408b391176234254cc2d50636072c17a4a978eb2160422f8a9589d210ea549c7e104e61fa2548c17706420fca545c26f03c52a0659d86631671296e0e48c5c94b31c4c544887094ab228462a4a479142350a520c5e71ad928fe4908d2e947722747064a398b12383a4efc8b91ab10b3614c82cc804f277c013400593be00124a4c9df129125be4ef896e806f291c01b496d948e25b24a8ca8112a124ce540893292632a044984a0f9502283a497ca9d125d266654e899892d32a744b44947953a251a465caa711951d56553875494632a9c5204a0b954e282a4d8caa71361259e5538966932f2a8c4cb495f9546257a4edcaa313b526be55189ae92e32a8c4b8498d953e263250acaad1525284e5568a3a939b2ab44e6498b9572262a4aacab912a927b655c8a3884d727b4135415193da05424eac9ed13a926064f6898082472954091405194aa01424ddca55147d26e652a8a308a672a2c2994505951614124aeca8b12b9069e54581a691972a9446549979542232a448ca9b1121263e54c8890931b2a54448498b952222424b1ca9711211d5652d875492bf29643aa4533942a) (ReplayFast.packedGroup 6 0x28244a54ff98ab23f827eac605116a0c644b8c57f1c8a16d4033878105ee0da4476489191ee23cc1e18fd48f7f22443df89709f0b179c2b68abd158228846808f8513193fde50f85a09feb294c3874ff38eb2203c3f088e511ce30e47f4497192e22cba7f8c9cf147a34fc1a3497192e22c827f7c831199236724b8cf6d1f5a25c27f4c1370d493f965668fe916913dce1998f7292e31ecc7f68971160e2c345858fe5160a15b432f85c71ba2366a7f6cfed16e217a45b04fed8bce17b45ad49718f661ea44b88b6f16be2e3c7d2c56d1bd925c63d987a90aea25c45cc8ded16c125c62ba82d50f661dac7d28fed12e2171a7f6c9b915823fae41888f29fd301dc32f85a492e315d423d8b5b0cbe20c44798abd158228844c68a5312e13e962ba87a916ea3f8432f8d9d149e29345108d01142616942d086370c6a01dc03880f11f491efe44887bf16593f9e49f8ac28f7f2cbc3df8afe9fcb1ea43d98b1108f62c127ecc47b1c111efe5928f6d0f7e2c842f68fd90f662d7a7ecc2d51f5a15d47ec8b1b07860dac6678ac3127e1ecc5758fe3857e0c6c1f54fd99fb23efc7f0c7a90f662d923dfcf6d16423eb43df8b229fbf0bdc1a48f0907da043c022813d1fbb03dc03e8969130d3f5e23d8b5e8f7f1efc5724fbf8e9620ec50a8f83957623ca3dfc57505aa164c3df83c306360dac6678abd15762b0c4e18d01131a273449f8e4105ee171c2e483491e1206fc021842501de3e0a3dfcfdd0f523f5c2ba85931b0620ac55e8abb157e2b044e18d01142637dc52985c70b921d2c3a987510aea1ecc5b2855908ee219c7df87bf01e618f27eec5751f6a2af468085c71fba11ec3d48fd29fbb3f647edc7b3168d3f663d98f9d16cd3ed67da88f69faf15d416a8a15157623cc3d48fd59b0620c47e9cb531f3a2ea27e0c2bf1acd3efe002892713f625942418d9b0cca19847e081c7129526ee2c1845f0875224659386f3067226ec4484fab87960f245ed49bb9eda2c844dd8b229f0701f4498896a937726ec5968aff0aea3eb416a8fbf0bda17bc7d58afd1f06285455d8fd29f572cbc16a8fad1ef63f4c55e898d0e863eac5a987af168d3f4e19c8f731f8f3ef45644fbf85aa2e7c5798f7b169e3e745cd8745142a2aec6c149bb93762c923fcc1c906da0ae411787f89f7324bc4d982389f571d147de8fb893772bfc4dd8ae49f070b542c987470e921d1457c8f9d15d20f0c1b58ccf157a2aec56189c3139a24fc1a48f0901de03cc56289270c36259445a807d1f030c6417b49bb85aa15d47d681cb13763e047d58bb3199e2af47c1898c9f570b542ba8fd3039615d43a087451f8e1a847c188f71f7e2ec473d8a9917aa26fc47389ed04e218d426387e69f071d143a487470e8615d455e8abb14c2340450985c70c6e18d40798f831f553e0616a85751f023f4e50a8abb1fa323dc5974f818cc2199432e81cb0aea1d1c3a48fc71766333c7bd8abd16ae3ef44e18d0115be172418f809f1f0239027e3c7451f8e3efc54c8fcf86360dac7e6ccb71f97278c7e4c2bf07d53f1e3a4874703960b542ba8ccf157a2aec4e18d01139a1724474836905f639041a48043063e03c47e2c92b12e6028a7dec61b1f213ee67ce8adc9377072c16a85750b263eb47dc898b131e28546c98a4b137e26e44dd8abb153217247de8b2e9f8725a44a74fbd82960f24479852f12a2255c4b589951f8218dc38880ef1f793f0616a86650cc2252c1b982fb1c82010c18f807c9f732cb43a28fb9196e2a647da8fbf97623e745ac4fb59f6a3a327dec33d02f20c7c7204fb995761d1459783391ee63ed67ce8b2a9f630f24479852f18d6120a7cecfa90d421a7c5ea8cf5991e239a448cf9d077a33d44488b189f4f188c45a489191222c845928fa18d622c8a448c8911f2723245914f8594a6171c4b8c9f70e1d2246448897116e62e5c2f38b8092e317947d08aed16e22dbc5b68b0716f217bc2ba82d51c762b4445a8e650666262c5a489bf153122464488b73174a2e5c5878b81171a38ec32f82d50ada25c463d8a13142a16942d08635084e01c427a8f930b8e28a4525870f0a3e3e9c7c28ba09f4f211c5d18d9d0ea63e7e228800513e93e4e32f85a109ea169403884271f2627dc2938a511bee3e144138ba1108e2e8c3df886692e315b416a865f145629342e385c90e1e1c4409f8f93131628742d285a100ee01c420d84a109f211444f7897101453e4e32f870f0a4210944fb8a1d13da18dc31a80f309e63e4c7c2c74f0e963e127c9c4251742211c5d18d9d0ea63e4a4fbc4250a4216942d08071094213e44fb489191222c7a732c7430e8a2dd44238b7691232c845918b2515fe22445724cf599ea39927c6c2d5142939967b68b3b166a2d1459e8b0116722cdc32f85e71ee223dc7da856f157a31ec5098d011cca39c46bc86370c6a127c222807900e23ee267acf6d1f5a33d45bd8b7315da2dc45b78b6d160e2de447b81cb1ef615d416a8abd15762d245308d01131a284c3a187470e921d145bb8fa90cba18dc31a80f3125e28347d585c70bca17bc45a833315a133d67d68f6d19ea2e045c48aef16fa2c245bf88f71ef615bc32f8abb16963e342f285f515a63e4619988b499eb3eb4591856d19ea2e5c5878ba70cbe179c16a88f7157a2aec5608a211a0226345098a530b42))) (q (q (ReplayFast.packedGroup 6 0x37dc821c7eb208321a443382b51ec540fe3f5869314ea2f5440d8b5516a21d1481ec1cb0ee10ae64e1902905aa0f0c1b583eb1c820bdc1a4834705660ae40df807101ee261c4c489b5047240ee49790398ae21d444c650379bee288a81ac0771e1232fc17b50338b0e183c2ee85db0152029c084865b0a7a10c4276800d20632f54817c76704861f8a816c56d0b9140ae1b5816f07d940a616a837500f20bda7bccac3127e2aec4e68abd13860b541e1836b06920d1c17b83eb008a03dc1428f78a04f0564209502585ee04441a45023930a26c411c834b008a03da810c75910261e2280fc01109654076400855710cd406e0bc8712a033072c3b94e4f8756323c61c85170cb2393c2dd4e8584123a145964fdf958624fc55d89cd157a270c16a83c306d63f7a742ce85163d32b61488caca02f25a44ad4e8391d2239474186549fbb01147ee501597aa239a742c3390f7f1a3447488e504fe160474287bf101e20640178129026619642dd90138a7e392a7f9c47506911efe34688e911ca09fc2c08e850f7e04cc0178c390cb2393e02a8f368f7f09fc2c0868d0b6e16ec30b851708d200bc2158e4e84132bfc1048b2488eb27545614209965e08243df847515c929f633a867117dd166e445859b0ee911d65968fad08ea378453e4f7d883e11427bdc8311d1d3dce63a82f894fb2c8c7d688f3104e23dc1e183c907960b5419c8b1f0ade197c53e8f73200a17943078ad91efa3fcc5278a4d15ba263450987c30c693dce32f856f05aa0c7c03b8d4d143a289c4f689c90c6e0cf417b4a7d839629f42f2860f0c1a320c7be8acf149e112c51085a099070c7c4b64a7d916a0c644b68f73159125b603b8c831a99154e2138f7b0e8a1d244958005132628440bc871309e6147c26b4475957e37dc16a85530d6a1b0435f8b6f12da2e343d487b308ea2e3c5af8b9110621564433886f101e098c15f82b511ce2d344ab8c8f14fa13c44064475957a29b455d87a90f662e3c5af874b1ae2358c50a84750ae6402a4b6cabd1386288416a8a9912d9154e2a98b22a01b15c42b989269f2319c4803496d969a25b4445874517223ea432e8d4d15aa2f663078f9092db072c55e8a61157628544b6860d18be2d7a4b6c9c314c222d418c87750b360be22a9cac114a62af4510855317b225b458f856f0cbe353480285e50c1e18343878559159d401680288b49fc70ccc564496d958624fc55d8a13139a2af44e182d507860dac18d8f090692390417b834707d603bc07981bf038e0acc11c89b7136625b44a9807d0cc215bc31a898d084e24ba5eccfe3157a288480985e515760b548068ac114a6284c58f856f0cbe263431b8d4d0e221d4c07780f301e22f640bc501385aa22d458f856f0cbe3efc6a68fe506662b643d48ada9fcb2d443d48b529fc72b0c49f8db1878624e61b58fe28aa72af45108f7b1b62154c18c831f116a1794307860d15a22b3c2b7865f1b15154e0e58abd138639041b48939157a270c720837306ea0b5417c8ac114a6288455d888b0e921d1c80985e50c1e18347f28f8b16ee2b445ad8fa900d21974497870f0aa6253a809c74311162af44e182d505f22b045298abb116a404c03b901506662b6c7c587af0be62b3a80ac74311162d4c7c587af0be62d1a809cb4916ee2dd41998fa90f5e2b4432e8b5b1fa715642fc870e92732af453089390ee136c655d82d50e8a28542b78b1e9a9b17d46a6420984122c92676c28712ad08261048afe8afb403450a857d125d082659782090f7e33b46d88ae49f6b239c47486a117a936c65938db11bc31ad45914db19f5a3ed45968fad1ef63f4c0e582d50c0a1ebc45a8db11bc13d9e20d84849b630c64302857f196e36c417c874100ce39142dc869f08d2002c2148f6718fe058c79586f90f4e00f40fd4fb5965a1d0c0e582d50afe181445a83191b62378655d8fb499db2b9459782090f7e0b542bf8ced0d5e1ad45c68745039618142ed88b508e20c646d88a6b150a35c45c78de116be40463f6900f8ab220ac4334ced964e072c67644a3894612843874db1995e32dc3ba8db105f140363a8857b142920fe0bc8716834f29bc16a874b142a15f42bd900b0f2a20fc4ad892f046a06fc0d3500b83e607c45e150078aa61c3a7eac217042a066c0fa42098f7e08245964f2f857e2a42104c6050f661ea445a82090d5e31fc2388d2d173e2bf45d68b6b126e15645d8874b10521e4c5388c63140a2a0c797886f06660afc5ac4d2d96461ad45924937901e34b4448ce7b11c9082657f8b25165e082416a8605116a0c643d987a90afe3eb44488abd15762afc56189c314da27346fb893f1faa39ec6968937165620ec7df874b1ac61e4c23885db0bbe058c37c851d200e0f0c1b582f71c820d1c1a483eb03360a141f68047084604f45e150098afa15ec0788bc2a00f22d458e85f9200b2b24800c333163524de3d48fe115ee3fe45d485f910562b6c4378333057e2d4a104c2d50c0a22d418c87b30f5215fc8008b9f15fa2eb45b585592006197473d870f1a5a293c5288bb114da37dc3a588290f2a21bc1028209126d400e302857f0b6a1e04472500185aa1ea47d68891157a2b044e18a531faa197459287b30e1e156458e4fff8ab22d9a696c81b0eb2239c13d82710f121f8c3f3845f0a8234b27fec4d71ff7) (ReplayFast.packedGroup 6 0x2f02845cabd149e26244c1895113221afc2cdccbb02f21c52245cb2f04120ce4791859b09162c92844c2d5155e2aa44e1898d13960d241a381a50f8a08e401081c701ee421e03882faa1030b541bb90850b562af455d89c3193a2734814904d1ba60d2433d90811306252a842c2d506ee25444ab8989210a374c469867b0cfa252c638d04d04ba31c44df508585aa2abc55489c3139642041a4448b85aa0ddc3398dd31552272c6398349068e23d447b8ccf0d5e1b0484285e50be617d48438aef15d6161c2ed848b10622bda843caaf0c4e0ddc843831b159241cc58d50878522270c16a8e41209a0bdc84081bf0b2e26244c689b50f8a08e2842c6731ba62aa463988f70d7e1b0447a837705aa272c1a3829106922abc4e18a210c4e41f44a88bc1131203dc03c82fb0b4a0674825508380f20bea840c2d520520bdc03880f6a0ff0bec2d281bf209541f62b980710b49166e19c82091e46166c592507b94de258a83cc8b520df1ecc312459b95ca3a34837831f0b36179c83bd0731591166e837831f0ce6374c1bb8ac9155231cc5598a5305722abc68089c314420f241e582d520ee072c17d8071155e29845e0905d0b36263283bd0730d7615b438785c713ee262a837c6731ba62acc5298aa918e62abc4e18a2107920f2c16a83771c8240a482682f7037e01c403b906f0bce41d65648e8d20e72f6459050718e2223cc38781690a4a104420a895704ee26441dc810d02f141be22182b98d7e0ae2221c95708862f02104c20915fd393e34688e511d216047278e82a0db11345ed506b8e8a2c4a834c8311621419e4158b12a0cb01d4062506391d2239c40d8a74a0c311c425644439296110c495505f94162f02496d05d13161dd416d892ca0bb1d243a3892aa0b71aec816420984122c92829c82b173508261048b2ca09715c42b9892a9f6301240524fa3938e25fc64589c51406308c03b85f50022112c7d88c0b0e1a12ca742c1b1049d0ace1e58fa284133a1410482b311862cba824cf7917aa3472159c2b3165d40d61b59034a08b15b45c4503f944a35e2819c44b0b4d3f3607486549f63112c2d0888b18bd3e2e14582950421110e2b884430b411e3621e8788857332ec38742b385aa0ce457282b306360c7c58d8f791f161e3435786bb208e412468e8bd52066320c15c8e8314ba1d142b5898a8f1b0b545728f8b063e412468e9053190629745328a2918e6322c47b83cb07923f342f3856d0b8e262c297878d084a1d245e08fb11256112c03885a69f9b3de45ea882b05713e2e7bc831f063234747c586af0d76411c0e58c8314ba31cc47a83bd17aa0ae43a2898b0ad63a0c47190449f1734744798abd14c241248238c838fd63de43b8874517aa2caa15ccb8517b22b72159cae505660ae47e68f8b0d5e1aec4788d1d05aa0ce464188e906d239044df89cb069203a432b8c39191d320e32e90530fd63de4819807719060be44458d3aa0672f54413882b170a1a4453a8bd520662b727c5cd1d20a634747c58f7917aa3cea7c5c7eb05aa2af455d8a6113863e2c17c4fcd95ca0acc15c82d51f9a1abc35d88f120b640fc4e789e5209623a41b4834901d219542c38b20a0971a4c8258fc986d63f2282dc33911ce23941b486931c820ec465b827113c6209c7e4882b10622d545a9875f0fc53f3657282b91f9a2b9481f8abd1e79415e2258772a0972f54815503f94c2270c720836906d640fc4744fcd8672239c1b48e41137e31cc7b542b98396415c15c81cb1e7a1abc35d86c11f9a412c407881b14ea3a0c2c3882b1709412e5c085871d061a4c8254fcd83963f34828505990622d4a7e6c8e706d223c47e688e706d2071c0df82d50c4e40a417b8071057e20ac41c83eb13c627341a4834718cf03dc6338238a0a320c47f242b98396415c15c83cb20a1415e68e90539ef23484825cbd5207720ac5d142b98c4e2b0c49f8abb139a2af415c8b1aa05720ac5aa42b395ca40ac35786c10d7e1aec159903b11ea0ef41e48e8f208e0b5468e904b137e271c4bf8d1d1ef22f548298e830ad6161c4c587451709414e32e88e314ea09e420784131fc605a42fa8077190602fc4a8857312ea0292825c2d51c820be41b4807711d23f8c822c40f04f229d2821c44b0b4540ee55e89c31c820da4473904d20524112159cae503960acc8238e8e85672b940e3902b0d761afc36086af157a2afc4e18df720520acc8218d1c9ef31a4c68f42b3957a270c8148abb139a29840e381bf05aa189c15983c907862d2c4ad8bc10b0e3a0c81f88e706d20bdc038903b20450ace55e89c32052298431382b31ef22d2c81f85871d050ace55e89c320522aec4e682d50c4e239c1b482f7069201c407b898516362b0c49f83eb05662f02815cae505aa23cc55e8abb158629844e1893f209a412c1e5902b20a6390417c836900ee23a4473865d0fd640fc7c58f851a42415656c8bd917013e2e3b88773111616747c55053879623cc0e5904720a32b0c49f902b163541361b981c71c81412e57288f3157a270c814904d1d1a41247208369209541363138ae511e62af455d89cd158624fc15c89c320520b54826836905ee0d24038807701ee26244c1899102f22b0452989330ce21c44827c5e52009413657288f3157a270c814904ba08a239a824c1cb208f34845935045957e)) (q (ReplayFast.packedGroup 6 0xc02184830b9d18f626b863ca183004425750bf82be196280dcf63203542f638a84fb0e2142ee21285c6a173049c02a8092a16f0b541b58f09069242d64e689e29ecf00442588f6709653b7e16a8edea167203c4754edf86ea3b7a858ca7d178142be2818beea15b2f04855c9b1047142a640787889aa70b541ba8d52a13f0b5481a507584521f8a41fcf63107d09761bc88d304ba0d1a7cac3cb07922f02027c04f15fd14be65d852f09613dde1e18f9486872abc55489ed0c6e18d407983430a563ddc4c64f9586e23b5e0bb83ec809f013c5974209816e1c420cfc4c90c69013e572804f0412067c59283391e4642a20cfcb25033e0c7c18d8319009e0ce41048f231dae427c591866320ea3e52838c743164d3e566e98ab314a62aa463983c907960ef4466833920e23a3276bc3391e4613cc6e98aaf15522acc4f68c7314a62c8c35a88f3163e1ad451083cb05aa15bc4c686350c6e14ac3e1842701de41d42d087110e1e13e47ca44f38ce63b5a0cfc4f315c905162b78071131a18d40cf814489e713cc5924047939a011a279c04f0672082479184f32153429459144f389e6272455a904f9ba61e3e3318b2289e70f0c1e483cb05aa0ddc720904d05ee06fc59186630d6a374c5548ab313da31cc529904f200e01a427980bb0f1d413e6e98ab314a62aa4639904f05730ae43888f7f92ae045c7bf44f38d6a0ae43878bc117de24ac279857b0c69429e09880e6a14b198c35a8dd31a1a23da851c179213b255c4c841458a56109c5e14049828a012407b404f809e2cba662c14b0282030a638c14f0d722f02382c7430ee90a3e0a3908c808f0114023834b142a0a3c382404f809e2c92521c2d506ee374c469850318e219fc08a811f06920bdc4e189ce89170b541bb8dd311a6140c245867f0236047c0398cc5018919fe33f89331485122e0e3904d04c6342410b404f89160824027909d15c942864e28a030959427616a837706723c8c58f909d06320c7c84f88f7157a2aec4e18d01139a0d241a38c9d0c4e0b541bb83391e46374c77188d30cee097445a85cd8bca3bb44a7893312d226242e6509f8d763bb445a509d8c4e0b541bb902521322abc55489c3139631cc17b834911ee011436080f7130e25a4656807ca133409416a83771ba6234c33b8c711f8e23dc55e8abb138627347208349068e06fc4a9908d136e00c4845c7ef04713f1e7e3902585aa0ddc81245cda12201f407b82fb028a06fc2e685c9084624ba812cee3155e2aa44e189cb2049401e7718cd700e532b635f86c105aa0ddc7e38aaf1552270c4e58c7305ee0d241a388f500d232b27e3c6bf0d820b541bb8dd311a619dc6388bef178220e447a8abd1576270c4e6908d069131c616a8c70809f013c57249939566294c38849738cee401a420c97313262f040bc8840809f122c19c82091e46013c7e38b1ea0eb179445a4fc7863e3f1c7464fb185f639dc03e4f9b977e234a73bc0430af2172265ecbef197a2f02420c7151cee14842bc80a30b991fee3ff8e928ea3254484e896b000201f22cdc1c705f515362a68714809f166c2f283c90796189c16a8377009e270c720904d05ee06fc033875100e602ec0348b1f0b0216dc32e8dd315622aa45598a7b1396294c265878f9ec61c4a3a8c37705aa270c17b80670bca2b2458f85810b723a34788907308c617b458e404f8c4e273c5578abd2132374c4e289bf0e0224ec027459b8c4e166c3c7837705aa270c17b806900e639040df904d07920f2c7cd8ab115522acc53d89cb18e6294c26588f30ea242344a5834b135e21044ab475187920f2c33b8f630e1d132e1e483cb05aa0ddc35f88f112b62f044978bef2046132c3fd87510f8d3e6e1bb82d513860bdc034807300ce413472083c90796374c4698677211a252c84a89570d7e3e6c1a589d5158620dc4794f9b938601cc33b894b135e19740df8705131a15dc4a6cb1f1c8a2c823c7c9c306ee0b5417b86270f1e2acc529894d0cf2045c38886bb20e93bb6302861b15a525363c78ab314a62aa463989c3209a0f0c1e483cb129a32f635f82b9197619dc7cd8714929b270c8268951178226545f781790cee1f067b187168f1f0ddc4e18e41037e0b5417b904d07860f241e58dd31dc6234c33b908d12962fbc49989af132625ac0bc807d008e255c4c686bf0e0a0d2c4e989d514a62b0c65e47058f8208e22cdc627139e2abc55e9099138a26fc4e3893b12fe166c6e9867706ee234c77186270e0a013e4798627106e0f241e5895117822624027470587920f2c16a86bf0d761c144a88bc1131225d45f7825d069603dc7d88eec8b37189c84c89c5127626fc5578dd30cee19741bb88d31dc62af44e783c307920f2c845909f0b3623cc027cdd30cee0ddc4698ee307920f2c16a8bef129a071c12e880b04c60d2c07b804f0002000c4c587550f1e084284fc3c907960b541bb86af0d7e2f0458f8bef04ba0d2c0748d34a1332abc84c4841908208e284ec951178225ac811807d008e01144c687c50695426e4e3897f0181426655e89cf1ba619dc77183c907960b541bb8e41209a42340df8bef12a60d2c5e089b70d7e08e44a688f2a12f118c2da50959c824134849c1bf17bd42462bc80490b91423e22f85b4a11b0b5482682f7126601144c480f68b372af452789930b36) (ReplayFast.packedGroup 6 0x23cc55e8abb13862734147cc65051e43b22e6c04f06ee230c16a85930b9a26bc35a86c11d1a2a0472d902521322abc55489c313960bdc7ee8348995b15fc2c08f6c9503230c16a831f200e1ad465649af8b26230c74690a51fbe23da420c84308f2388c671470b8aee171a2e6c04f0b9a1ad4591858110821c2c35f86c10d6a0f9c1bb88c305aa26bc6e98aaf1552270c4e58c7306920d1c47a8839105600dc4a889b7131228dc07b8021022208e40df82fa946f0004022859b047126be35d8eed0d7e1b041bb88c305aa197433b86790e021c0c2db8067135e23d455e8abf138637dc17b82fb13a7082c43749af86ee230c41c8bc1135e234c5578aa91566270c6398a530b3632f24d7c80717dd1c2e35d8eed0b021afc36086af067223c43858dd3155e2ac45308df7136a26bc08689d30fde1ffc5908c7f18a62b245958b270152029c3d987a90212328c32d84e9092d274e4338559163a1ebc3d98b291b5a2c9a4dac2bb100e21a24d7c3c91ec63eac40288668e171c0c33c867711e21afc7ca8fab0e16427a420c6c10d6a0ddc46182d5063e401c3c78fc7155e2aa44e189cb05ee31948268349068e01a40df80f7131226d463988f5107220ac11c478f863e230c16a900706ee1e3c6e98aaf15622aa44e18a7b13960bdc632904d00d206fc35a88c309951e3e47888c305aa0c7c80386bf0cee1c0c7ca8fab21b21c2e15d8807138a37dc43645cd809e17343858abb193a413a385c8c311e620dc47b83c90796360c02785cd0e160f9c2c9837705aa21045578aa91566270c4e589ed14a61e3c59185fd92a23e5451b89b1141617f487790a28bfb1c4c38885590aae17f42ba898d0c6a109c26b484191860ce46e98ee3150219dc3fdc8071f551c2e1bb88c305aa0c7c803870b157a2aec4e18d01193a0bdc6e9806700d2197433b8e451e1e42542f7857721762632385c31f155a230c47b88f31b0620dc4188de121ca0f241e588c305aa0c7c80390e3138641347b189d30cc6173e6e98dbd0e1d17361f3804f135e1fec55e8abb157e2b0453089c31a0229b464e89cd1bee294c461837711a61ffc40387ef1ba619dc32e8ee30b02189c2c982d50b9e42641a483470b9a16dc03382fb040e082c0df884110621e6c3ca886f0e9a15442ac870b129e27e44979091090121062c0865d0b6e019c17d81bf1082422c4374841907208e44a989b68b9f230c1bb88d3100e16046e9865d0cee3b8c16a83cb0792173c77685b71ec6019c17b82fb041621bc41b8fb08b9f0f241e5858106ee0b5442085b700ce0bdc17d820b1ec621bc41b88310b9d21062f28bef108143a651489fc8ff7230c47b83c9079623cc2c083e71b0620dc3fd8eed1f622abc5548ab31386272c52983c90796164c1bb88c31f2a255c4d88a3521d619e487490ef80420b5408b810f05f643b61a581bf047143ae4ab8a350b26428c84f90e98e261c442ac85fca13f197433b85b700ce166c5f7508b9ff22c9a7d8c377213d1fee46188f711e620dc41890eb1a02270c53085cfa116164c4618f950b9e27c401186791dc62acc5298d9b1fc22d8c0e587fa8b9f422c1e483cb0b260ddc16a8f95126a259c4fd8fb10bda3f845b181cb0ffe0bec3b8888b0b9d3ec62c990e903963ec2875c8c311e620dc47b83c907960ddc557909f9ba63b8c84f508b8f5e2ca24d7c627009e0ddc46182d5063e401c8758abd1576270c64e89cd18ca41346e9909911a606fc33b83cb079242344a5834b135e422a875c04f118623cc18f8aad106243a659390e78f522ca2872c5f91fc22d8a4e9c31f18ca06fc826837705aa0bdc1e483cb1186401c7ca8f6321b2408c33b8ff513a5438e1e483cb11860b5418f900706ee2abc6e9909f91a6255c33b8807129537863d787b3155a20c45d04553863a427a027cae5009e37842a98b2ca1c307b474850df8ada171a86dc5591062219a818c0112061154e46182d5123e436c2a983c306d60c6c15f83eb13ca278c4f089c3139a31cc17b8e41209a0d2447b88f50b5604440df81490d6a20e486ec82b20462f022a9c8c305aa2d245a686b50ade197c86e8abd15762b04510898d1426294c6a690c30c6a18dc6ce80f301e22d1c2a987b316a1437635a8f3ca1b7436c561893f1b622c6a80dcbc112a229f44ca901aa1b7189c46182d51e7a1b0458d83c306d60c6c15f88f507d620e441589e513c6270c4e6904d05ee39041a48347008a04440df8c669e7b230c79e5031a03e12c421f8484979718345e54de1a062378459650d9863e354c8268bee9bc3013c6f08ac3127e36c486bc91f1635378646190d70786378447b50d7809e247c4618339169a1ad47b550d3878623da85bc16d17b540c659690d30c4e164c461804f123e40c47ef88f4a063013c48f86270b26230c19c8827216e40c47efcfdf163540c62c0868d11ee333c3578eed0ca634d42db85b50a1210ac85c808d01062ed4084803b001a40c472550d59e6e196285bc04f123e2c6c34686270b26230c7ef90b711ee03a43578d348b370b541b9859aa1a7013c596891f1d19434630b90969d1f230c74750cf9c8a42e469a50bfa17e194a866c78915161f9a861c66521853e66388870f027e05e42ab8f98a1970f0c864c36b1e113f7e461831b1fbd431e2aa87f110cd43163b38898a18703bc31b45cf80fa)))) (q (q (q (ReplayFast.packedGroup 6 0xd2487c88f5037e044486e50258d0e1ce447288e9025e354e13f83b0818303045964c839246063439c873d0a2212dc29b8562947f39142dc8695146312d4214846892e3230c5e08f95204925062c086830b6d030649182d50dfe250431086130c1625c40608d2715a62db40e5831f00ee43ac17c8b85138a308c1d540c192e2250430e86130c42179449188c305aa1b3c36686c501820c7c56c8ad115aa072c875856d1a3a2b74641874521f5030637f8a3f105603044e289bf138e308c6fb8c73191625fc1d590f915b22dcc5b18bc100ee353c8638a311816046c34040c19186354c55e8a6107562b645b980c116c5354e41588c321f223d46a981cb0756390419dca5d067631046234d5395b22dcc5b18bc121b2030454390c6947f411c85589c7191628fc8758adc947f43ac5bb8b670ada01dc81949719282182c590876b124625c24a0c92311860b5451f86af164e354c8758b2b10561d143f683ab12822972855d0472156072c1b48e40a15743ac6bb8b90a08f43ac5d14d5396461a1c68e88e90e6a144c6474d31863222d24b8c6c512e128fe3578d31147d25c68238b22834f069c4b840c1802215b403b831f05aa28844bd89c3131a169c06082f91aa64134223841f013e424a6f5c7390e7e14e42b149719636210618d90aa8afb1a5c4b841a79eea2cb40d383751e762af4530837516562c9c1d5c1cb1bd50dd649190ea84d732042d341a787563cec4918d21157a29b45618abf15760eac88187a91bee273446182d5165620ac1358b291f7e1d2c6b18fdf163a2c8c420857d03e6431c0d3894f20120f2c1ba83488757248c1d551039246230c3d787b3164e072c87590ff1ca22af4530877122031fb459550ff91e6360c4188ba89a3f28fc34e8d1ea1d73ea434e90ea85230a447e450fd867623d287dcc2312c543e646183c9107223d264fc819193d43de50289c6a1eb111c25650f38d2e43c62bf85b6a1db2a1443350eb9f5240541d48e78a1cb15bc16a807101e60142871c74b14290dce34386d30e7109ae1b981c7057608bc3f9826aa1070b541ba9082a17711344009018875731bc1d58a3ea16f1fb43b750ab91860f0c7e48fe711ed389e2718562932b354c008904d11861b3c36690ab11ea20e44a88bc1132a43640be85551c4e030a855c8f11f5615544338501203d0a464f289e313c2270c4e68c73209a39041a48291068d42965a68a991719427e03b85a6a13b1e4c44585c69eef0c847bb4f678bf23d9a812c839056a409284cd0872116252c33b880511a1422e33c837b11a925ce2ac85f91fa625cc38a8679216d422615d8870a10f0de4827c80711a502de6808a21205a02dc6bc4da99d221ffc6d48c5c841328846808a531af208248164f759eea2bfa812cdfb11e9406e190817707e1401e40188689fbf1d3c0f887949fbb10ac7e3c50908d13ec685c85ba9daf0f0c76b4f7d9326374a239c4730b8d3dd60108b2e9e1f11ec2564e23928e253a66bd0e9095932f638781430e2d2a062ab850110cd1e360de878c935f05d408f871090db1d0c5d6483f851208523fdc5810d1a16da0bdd09d02f51e3e4e182f68043008459245fd8cf619f44da8faa8b9b072c843905c851f254c4db837705aa0a3a2cbc377118626fc4e48c73156a23cc6e988d3106e19ec33e87fa852316ac47a81bf02920a44297cbc1105642aa010c02115c9013e2ac8aea8043013c1bb88c305aa173401090a5163e19cc6e98aa9139631cc1a488f70b5623d40a484cb85aa2aa44e5834705220d2455789c3006e25445e089b7131242242b9904b01ee06fc84142b98f121ecc233422d99ae374a107c31f1a890086010878f15022c7c35a82d506ee374c55789c31552272c5588a7b1bee288447886bf07920f2c4618f9512b6261410782b900e201e407b834b0996201c15d822d10da412c4978707131a107c2d044cb85aa374c55489cb11860ddc1e580790d7e3e544c286b500e203dc1a583c912a226545578ab314a62ac453d83c3099620fc0d2859713190ae617d820b037e412c2d2870710dd083e16a83770d6a230c63282f7209a40a40df80710995051666b82f680430ddc4d78cbd028a008433188c3155231cc47982d5155e2acc52989ed13960f0c1e483cb041e15bc861898d0c6a3c3c41b84270f8600947ba8f94841f230c47989c307860f241e582d51b0620dc2fe4021997a2acc52988c3155231cc47989cb155e270c4d383c307920f2c1bb82d5041e00840e3859b15020ae458f80710be620dc7ca895b130a251c17e80f7002a0d2c41882bb045a07d4109420f997a2acc52988c3155231cc47982d506ee2abc4e18a011442388c58f8fb1004601e417d820f037e072c2978f7d106e3e527beca2113e2412c4c68f7d0b5114be46185f30a5e16948258f949f63230c47983c307920f2c787c8372035388e33c8e22828b32f44618aa918e623cc16a8377155e270c4f689cb07920f2c63282f7209a06fc7878663028a2c7a787c37705aa270c17b8fb1118623cc16a837707920f2c7878071106e3e54811903912553c3e1e483cb11863c3a7d8c079163d3c3e41b87509c4719dc6f0c8371f5532f66e98a818ce62c7a4d7c37705aa0c7c4d78aaf13860bdc03b8b1e935f230c16a831f200e0f241bb8dd311a619dc33187ef100e3eac4a98837136e) (ReplayFast.packedGroup 6 0x25ec034892b014a13242bd80c3131a17ec20f85550a0908361068e9c80db41344788edf00da201427d8866833f0f0c58f83c90d5e0ddc46182d50dfe374c46990870cba20143f7806d021a3b7c08f811b022a26fc4e389cb12fe0d2c0cf86cd1f2a26c411c8199034a262c2b585c10b8616dc2da80bf1592020c1598b5108be0032159c9231f79067e5908e4518a631fc029809319063a32036c67f0d923eaa024c8c3139e2af43de404786ee230c16a80470bca1884309860b0c3a01b447b8abd1576270c6808c9d139a374c4699087068e0d2440287ef022a24cc4c4819f063e2b4456986690091067e16a8377022a254c4db894f18ca0bdc0df8045047200c4846892f0cd218b45b6847316b501b6036831f15a22b4c2cd8ace80db0b541bb806d155e2aa44e18c73163e083c1598ad280db230c1bb88d30fde20148438dd3155a42940368dd30cd242aa05ec981146501b64618ad116b6253c7d5801113e620dc2a788f318f2114a023c37711860b5437f804711ee2af455d8abf1442270c5368c9d139a37dc6e988d3210e0d1c1a488050ffe1fbc08a893312a62fbc4a5806d131226dc50c80bd0cd2067c1a18239201a00c441c828d131a03dc001807112be1e6c4b8855b094212942d34343938606fc0d282fb0b3226320cfc033006a28dc07b40bd908204544a58a6d11860b5437f80bd0cfe20c47ef842480db270c16a837705ee31940df8115134e1bfc499895317de25ac4db8a19047200c401a8839056a0a34846866913ce21bc10a80110ab5011e0cf806d11862aa463988f3106e0b541bb8aaf138629841e483cb1782011c0e587ff0b9a1dc2023c19f11862aa463988f31062011c42080bc80db230c5548c7311e620dc4188d83008e0c7c1e483cb10820ddc05e87ff155e29840e587710e8e222c80c89c305aa0bec55489ed13962ac46fb8bc100da259c505834313ce13fc31e406d94c2072c3b887470e9240644e182d505f6269c5e0895b13e2417417e806d03ea1d4401282bb089e21c42548212833f011c1e4884106ee230c16a8dd311a6421c40287ff0fde067c3378f7b12a6252c41b89b711e602f455e8abb14da27347ef823906961096079862d124e1d344c6419f91860ddc46987ff0fde20148438dd3008e0f241e5819f0cfa3f242cb893312a626244db88c3106e23cc55f8df71576273455e8a6d10820b5405e8fdf04720d2c07b807105f6081c105879b0a4221ba0cfc84111860b5437f867f023e045405e883111e62af455d89c314da273417d8fdf0696067c85640bd863e02f4802419f8416081c42088c3106e23cc55e8abf14da37dc43785210f3634c405ec9231fc9011e1e483cb06ee230c16a8047155e2aa44e189cb13da31cc63282f7209a23cc6c181bf106e2f044d88239069604440228bef204624ac3369009033d011e461837711a61fbc4028dd30cba421c1e482d5214a3eac499894f12a620dc4b582fd136e23cc55e8abb157e269c4e18d01139a319417b828f037e019c0238669125e01f42bd84cf131a10943a6853303ea219410a80bd0172172c4a650ab86ee374c46188d3210e1fbc852880507923f242cb8837051e11d447950a587920f2c46182d51dbe04544e289bf1276272c639834b11e620dc43090ad037e0684108508580f23eaa823c6cb0d920ddc46182d51ba6421c315866d0cde0d245f789d517822b0c87c4ff386ee230c16a9081211a3fcc87c503386ee230c16a89cb18e60d2487c85ab029242124e9cfab13a6420a4c2c3c90796255c50b8f9505aa3eac2ad80790bd241fa011c98505aa008c27c85a900e2408c07b81a5069528b63ff88668f7b0d1c3de88f480930124816459b8ada0acc55e8abb1a0232742e3847720490ace2cb856d118623cc6c18831106e166c8128071155e0acc51650259186374c8438fc88b373e541bb88c305aa166c17d81bf03963f246e98aaf144226342d4841f0ea93f2633e867b1f553dee336866f1f5537e655489ed0c6935164ea8ab493cf03cc077807c81830304572492d9916263a3e2c18d0e7115f618e8d448523247434b85bd0e7e1ce429c850f0976158a0d3c56d15d9030646182d51eea069c060857d16ae0f0c1b5831b052115f635782d5067224742be86210c26182c30e87c520662d2c5b68ad306d60c6c6858cbf041d1f1634388e511d239d413f83b1025204bc32b873b0a6a158a2bec91d0d5e230c16a8339204a40cc698857d138a26fc4e38cb7184627b463989e321f2342c5a68b4b13ce1b243658b511782072c1d58a0b16aa1f145a4856f217624b44c5800321ca03cc3a184d7013a2d4c31d85e10f5e124c32e873511ca20542b147c5923a1a5c8798c530f8a031c39c4d0b87863f224f3c91d0f520ce435790251a6215f44df8c7311863dec5a947c5923a1a5c8798c530e72014c09680928afb40cc685857d16362a64593457d8d961b2482686af11860b543d4857d13ce15bc58d83c306d63f2472089e513c627840df898d139a31cc1a390f911ea1f1485649e791862d245ba83c31f9220c465989e08afb24743d482d50d2e1cd42a5857d16962e0c1e182bf1f9220c46fc89e68afb24742be4d0b91862d3485283c31f921ea44f08d0b171d40ce46182d50d9e1b343628b4d07860dac18d8fc913ca278c4f089c3139a31cc72082f7209a)) (q (ReplayFast.packedGroup 6 0x427a2e0c1010cb1166e09483ba851b0d84138836683430a340d082368b33371c1b282a31dd1165e44d83810636072c265417d8e82224c0be876e8af71d14415876f0a673634297ccaf15091416451874521f60eaa267c38502e20fca265ca6113861dc4264c88d05e912ae69c8ab71b190a4634b88e511d209fc148802f0a261cd439f8407095305640c74291825e04cc148444f89ea113a252d0fb0edd122e4098811061e0c4c099802e8583142c0174289838a2f720e7c74905ae28520a7c8b70ffe226c3a188a71062073c47a88f3029e0a2416087931c92386c5358a6d09fe32bc64e8a8718ba234c433812104ca252c65d8956858320c445388b7039e23d414488f30e861ffc44d82c1150e2a145308c9d18ba1dbc46888d309fe0484132828e858322dc41888a7039e23cc296848b11ea0a240a787430ffe226c4338957126a285c4fd82c10ede308c55888d109f61c0c2ad42c18a5a106c27c84810d76156a0e7c8310e8622dc3ff889b157a2aec55f8a6114da32746fb8c5d0ede3a446d488d111a621a4132819b09fe0a1c0908bef12a626f44cd82c11e1a073a245c831114e1d0c45b87ff1136122c4798abd157e29846fb8ef90edd122e2458831114e1d0c45b87ff11362a1c5428a8314c232746398c5d0ede234446988f504ca11240908289051f2fbc147448b9062229c3a188b70ffe226c43388690aaa12843b78a5d184631cc55888f511a2234c144828f024209845f7428990621ffc14982891d2211de534886888e722941bb866908a70bdc64085a4864b0c944b044438dde2144487442592322f621e5c91b1dcd0f260ad80ac86871d843b1800c851f14b411cc14f178101ce771888900e5084e2db85b9026e329a106c74b17d5082e44a8f5283eb063407341bf8d92338a0d2c5df0a8633920cfc54519c905f621e85b481df1b145c040c18ade18da052c053012501b60118ae4808f067412d8238804b20dc23b8d02804703047ba804700460092019ccb315510096012831b063e00cc1bb88c305aa01b40e587ff11a62abc5548a611386272c6398771069243e42d581490b9a2f02036c02506360c7c019837711860b5437f806d155e2ac45548a21134e37dc4e58c73068e0d2487c88f50b560524415883109962f044ab895b0d8a18ac2b789b1146a0bf44c681a50eaa08e40fa841f038e201c15d85a10bfe084c255887080db009418d831f00660ddc46182d50dfe374c4699087208e19ec33e87ef1266009c5f7894b1312286c03686cf0d9a15b45e08839056a43e455e8abb157e29b44c689cd1bee0d1c1a48343051a03dc001895f10de1e6c23d855a80db109458d403386ee230c16a86ff00da2aec87c88f50b5600cc0e587ff11a62abc5548a611386272c3b882fb068e0d240d28747029201145e14033959200cc58f406d86ee230c16a8c9d139a374c4699087208e0d2440281150cfd00ce1599050804b00941bb88c305aa00cc052802501de27844df8d0b00d903be6e98669206501b60128dd30cfa2ab433d83770cd20b541078ff311860524367834913aa2b0c47a842520a100ce4618033006a1b24840402586ee230c16a86ff004a01b4052caaf1552270c4e58c7318ca41341a3834921f223d40df81490a5d01b646190471485009646186c90b5634345214023808e0ddc16a86ff11e2008c2f286210c26182c30e806d063e2b4405290251f2a2abc5588aa91442270c6fb89cb18e617f44da802520fe2014842406d85aa0ddc2f283c300da029407789c9156a4092077c3c907960ddc16a902918ca0bdc82681bf00e23f248128cd5088502962f286cd0a5a148c6928ad30022083c87b84b080db230c5688b6d16b61b14008848b155e2ac4554897b138628046fb8c731329008e023806d06ee05f455789c3155231cc4e58ab11bee2acc0cf831f0792230c37f8ac9004a201440387ef014a008c3648f951f5626c403c90ef01de048a011c6ff033e05f45578ab11bee2aa44e58c73004a201c40289c3063e23c410586cd0046274a105c4251d19029635780a4804b0ddc4e18a21063e23c41e483cb1186219c65d8f950bfa255c51a80230d8a15bc0128e9d136a082c8418bee804b13e42aa85ff0b41008e1e583c9126a29244ad82d506ee270c47885fd1f2a288446186d10ada263401284f9004616a481c875300e224ba012c3770bfa26d44c24023804a008a0bec3771186234c3ff817c833f23c41e4837711860b5437f8aad02fa2abc5588aa9138637dc4e58c73041e40a463282f7209a06fc038819f041a219c40287ef1f561b24147420d94420f241e588c319763e544ab8fab088624ac51a8555207217fc3629022833f0b541bb89c305ee01c482690290cd219ec1479039212905f635783771186374c46990250cba19a43f786cd1d1a248c3e289230e7206145918b21164e2cac65a85870eb234cc44c406d808e01b418f88f10d5e0ddc16a8ac9163e05f45578ab11552270c6fb8c7308a61b1459189410d06019c17d820b10de152c74689230e6905f63578dd3014b197474689230f8901b602388f107860f241e5837711860b5437f8aad163e067c5578ab11552270c6fb8c7318ca0bdc0df8067128201b459186c90d8a3e544ab8951132228d44ba845321b201cc402817d041a0292229ce8f084b2b244919072814b) (ReplayFast.packedGroup 6 0x47fe40382bd10d147f61f181b106cd47ee2c68898a3f3028436785c8984b163c61251f783b60c5267fc011064233fa8fac8bd06e2234a8f9c8970b1614c604a83148a47148c2988866a3e313a43294db79b6e0faa8f7c2bf07e5463e3a5918ea3db10d424b51eb90c20fba8f4c4350939479e48988e8a3cb20a43f68e48a3c7041c1b251e18fea1dc28efc38105ed47063ff91c10edd38ae3f7889d1c5547765378abf1c69476e2b68fd8a3b31be42ee51d782ee379a8eac6731bbd474e217846c9a9722846a551d1820e19628e7c89d1ce619cc8e6ca85239732746ef51c98ab2112c43391c78a5e1dba8e2c6730be6470e225889b148e1dbc44391c198462ac446851bf885e11a28dec42f22ad46ee76281fa80bf017c02e889883df0ad40f78214a373221c47951b781ce039402980b2a36b023c2db51b38eea223417c51b1902211743f08545087546be1b88b189a77072c69d8a98a35b0e7416f835ea3571fb43e34fc7977a3f1a8d4cac3127e0faa8d3c8a71c2946960048094a34709343f351a185be0c3c8cfc399073600ba8cec3d9109e243a8cdc8d111aa20141bd894aa13b318c514909ca3330cac196801aa32f040409c5195864e3f8c57f8d8f8bd6363a8c9c2ab07ca00ec42d519191363a728c7c5f11fb1352e3f68d4aa30f15fc8c3518d8eba1e228c5c7590ebe4626593814f1651461e30285b4a30b146409b802ea3070b7c3684aad91362ab28c0c125021545fe1cf88e69ac32f541d788e8899329844e184c90ee9276e44d88091ac10f361bb8387079a276c4a5517d922a33348bb917b807e1bc48bcc3d7121545de48a917590a60f544844fbb918a3eea8b9c75b0eba00328b8c163015945be17085ab85c600320a1c8f50b56050c1458bc0a2db0224048810a930b16044c28d34a2d7179c452807922ce287c6bc4a0f89ae283c4c451698aae19c489c516782ea19d438851658266024a264c8770991458e5828b0908f638248b0c8291625457e25e8d28a2bb22cc113515b857a2f6a385c41b0e15456609b812b06c5455e28b8468a2ab230436288f2a2a718640495151923e3e728a7c129021145361d68e7aa2971ffc62e514984de093a8a3c3a7026223a28a2c12d0825450e0988190a28304ac08542398a4608e289fc75f0f4d44f618883150656079289dc6cf078e23ea89cc6bb0e1d44de48988e4a26b0e0446d4289889a11141444a5b8b9614b42e441c198ba296c0e04f8b83e63e2c3ca5133839207060e08bde9af715b42d381cb2262111417c82f3111a0b646bd8771125e09a44a75131838a0b5c17c426b80ee09aa116c22d18c93be63af884b1df144be4238908a25b234c4428770a257056c08551298d8a360a135c8a308963214135512786fa073417951258dd217720a8c0f107820542891cdf71b1944861b582d51c9909ae0e5826b111a317a88fc4410e8e1dd205fc177017d44763399095111e353288dc613122e22d288cc8c10d8a23da88bc5750d62172288ac6731b0d416e454905aa227194c888c5470fc1443e42686eb121d050e0a0814311ed44364538f74a217227c15f83811d39442664e89e2a20f22f4469510591722352149c293050e0faa854c7592151440e21f8bdea1f70e7418a50f79172438a878c89d0cd222ec46a50ef8ade19a42d250eb857e43962ac886ea1bb0df40e382f4a1b302cc78e81611215388e7118012a18f278c64e8dfca15b0aac1f150ab84960f641b350a587020faa849c1c72125427e4158e14a137055405950958702227c03b86730bea0bdc4e389c319162abc2d288871bf9353e35c854c944b01dc2f58a251a9d423645a87b5066d42163ff88daa08717dc8214cbb80ee229465d508383963892135c1cb04d5420644f814511a541fe4158e94a0e707ec3d3504f808a03d2826c387209d411e2c085baa07319ec46841f58c4207d2819c31307ea0c52812c41d09a940262b79008a0470ff439c49d78666316a1c5c93313ae0e2a806c33301b9402603b8472a00b0a7c1654ff39226241a7e4c4f909f6361a6bdc121023a35e2366c7eb1af5009636680249f470b1c1564f7b8dae242a7b7c6b11b353d4e49088e89df3092c3f14def918637ba771c1730e2d3b7e45b8dfc9c3705940af83629b53182c6a3c9231971321e3058c869a4b28144f44d0b8152064a681c7470e92249a65dc1cb1f460be2135c44b114a317c17c888b04d532ce3078ca7866a22d2641c8b710623a72640c47b002201dc2f5856d138a26fc4e38a031452322c4bf84b110ca1694605854b0d5e19740b48c798e7622b439b4c61a1360be23e2c47b0e961f125f5c1cb057e132c4f283ea97bb039c071815503252f1e2b688651ba236725e1c5e702ee353c524ca1f0e21290e22581cb1c7d28de3d38a358f5e125250dc3d313e3246448549e79b36293c5268d01193a171c44388d093a711342228bde937b262c5544995912e064c0a989510ca9261629f865892e30a7c20a495f832e063c3928157121525460ac8192929b1aec7b748659156351a3e2c829178d1ef630090f08eab204c408802e8ea30cb4368c08f06211b2667584b08c7b11f423f8bc28c5b0eb41d7802e8bff239c47283ad075e31822fec39f074239ec017851711c917ee3df868d11d223941cf83a10b9b145c017459b84f6166a2e1c56d0bd6))) (q (q (ReplayFast.packedGroup 6 0x17842c580aca60b09fc13e8316a60719cc71b53019172226c339825b11a24bfe0b786bd13254bf65ea87e2a5f716340178a7509be194a97cc3a1073e0d440178a7509c6195a90fc89d243d3626334867315e2362457952f78fde377c97ace9910cd4bce2a085870cb6268432992f182564a0a977d2ed0bba15fc2c58094a5db014c05652eb87b20d7c152890e9ddf05947774c958c163252974c6950d3200ba973c5ed10c948864539220a5cb229c4189221a4423a42971c68b0cb14b7696e8bb311762e5296ec8b711822e4a96bcd6125ba203c4718bd5102e04ac09a92d705be0d94970c24d22794b5e96b8b18a5bf1f9c3f082a5049d4b7696b88e7073a2c62803c2bd200d4b6e3f087e50ece4b66151824ea5af23246b08b2325ab1a44349862d202935866b088e4a5a7247c82451b994de2afc53889b9106222a42f686bb23722192968c6bb1bd94b3e29e843109d54b36172800ca597214c487528382b64a0a964c12d031d4b1e3f78b12a58b1b045e052c38cd238ca960c10106c94afe24485daa09f0e0c15e83ea829318ec31a8149209d006600c84c4a57b058403252bb83f200fa90ed21d0e1d3bce19a8ef2a57315b42f48e2ca56f158c39a52b5816e1c42959c87f256321f48d852af9bde34348fa52ad8c16176a724c44b1c914aae50a8abb11f9412e45c8dc11c6d096e3398e37156229ec74a8c45155227b46fb8aaf14c22acc3fa8745117246c43fb877110ce21a4222819d04b615441428f63178226c4505904b1256096426a80f300de3ebc1bd870902454aa60b283d50dc200fa953c6d5007d4a968fa92a39a1a434a950c4e909294a7e225929d88f6392294dc56d0bd2291a94cc50b09d94a5e2f386b10e1d4a565a98b4f16a22d245a587430ce61ffc949c56d252326f4468528f967a072c5734f119e222b92946c31b15c94a2e0b083dca513196c329812b02114a1e01486aca50b1ffc59e528380b60422931c90b24c6241a6f9c44b0be637ca940cb3500ee2b2a93ed27d16e949fe3a1876ea4fb2c445cc8b531ae22b6a8b0d161162113ce2798b710cd22e2a5f0c571038a2f8293dc24706bd49e629a85070ac949de1da865b0ca604ac28a86aca4eb41ec6dd52738bea05dc5248d4c817f01dc18e80bea4e304cc1dd526f8dde49b64268906a4d7213c4844cd78bce15b423d844b0ab2335c432526985562162933d12d16c949961eb8e58a4c705846255245922e241a91ec2a9007d482e58d9095159147ce27988d0a39322ac59451c38b2e2bda4fbc88b13ed0f361c083cca23b22848e45099917a42625f5c8a317d5008e101802299770c7c65d457b8fda15ea239c56f08e525361f3894c80db23bc036402185d600827dfc8a71f7d13663b284d89e6715fc8f94d71914a447242bc7bb1e650eae45183aa90ab229c6b846a790aa00f442b46a38d4600ac35349f790ee27da1e6c389079932064528c80a06317dc81851c18e86470a5f5c31b17d5008e4778022a3231ffc8c84e2b917238aa8d9c8a3236546c644d91c0978722945e1447385aa11ca4a6c8a9129902de2f580b680db0bac036425d917a09724b6c8a512d9008647780209f7f22fc7df518f9052463a84ec8ab2139136626c91b0a0130b548044a25914a2892265c8a30995154e452855298ab10bc62a4d59912a3562799c89b1e6547e64549244a3571d148d5514b915247e26cfc8a51b3d434e46190d2a2430c6c8905095863a42526a7c5ed1a9d413644f904ca26b227c89a50859136421286ec89b2295430e18d90dca11722f48455087917a421a0e7c8a3039d35364528d4c9f5f23248614f918be63e42107c8a5041d109e2138fae9eab151c7aa4d718e9635c28d3c8bd247938de44d8e369a971d146a551a39076469a88cc8a9223143be44e90eea263228c89841bf918206fa83ec8a520f940a645290289eaf1d8c7ab4a9991462a6289fc767234543ce423913e8c031804879444f883a113a4ddc75b13753a161508e84a37b14f4905477f8efe46f28a4c1ab22910f2602d83c8a4c338b458e525f872e23a292ec88511e5496e1b48067062149663398e70a4af001c0ed8e6e885b10b42bf8466a4ab229c35d847b095a42744fe525385ca2262928c91f11c9493e2bf8898a49b1ad4331870ea49700441908216a49322cc06f5247886e13aa922c6bb1b05490e0038092a16320d48585241955e0824559523f917a0ddc8404ce38d7e338a91ec89f06ee234a91dc1b303f548e648c8fbca38b1d0c8e252378356079291ac39d11d5207e40f8012a46718642db523180ce0c5a4d0c587134148be0038098a45b0f4c484522b922a337a896c89b089619cc8e04d558706355489652298e92066c3b852279f7a32e404952258012024a911cbd9015948866cc88faa43f19cc719476d80220c840bb82bf0ab21c545278a51134e28046fb8217203e1db46b3521d9b7a38ca90dc26304d20fca27ec50309fa1c5a2a6c6bf0a9948664a28014a42f1d0c3ca521583d606ea88ec31d2239484e32f8710a0b7179c82d521191361fd43a289df0ee20da40de830ea41f228c7ba520d9006252a77fc82b1dfe3632905c431092d48262c58898a40f29f44a24295852a2f0262ac45f18a93a7e23d8e9e95572aac5155205913a0e14901c67d11a9480644e867b088e16828adc2b722b5) (ReplayFast.packedGroup 6 0x3a229e0cafd174e4f0458b8beb16b150465d98b87175e2e945bc8b9d0fda22843b7940999ba47e2852ce510d5e0ef4a089301282a3a2c0de90a49ca339445d1874b1741496636a86e5227e0b9432c835b06a23614a0450a59e2a500c9fb90a524b223dc55e8a61282f1dcc59354098d5e0b9401e800728121d044759415012a4c0418a9411162a2e1c5d78ba516f22b7c3f6856d00ee24a2a0ac03d00760f8c78e8eb5066602640715413973e2dec2f38b88a823500c9fb8f15077a5004852925911ee503e55e940d94c2502e3b78b26a8130b94a03c1ff0375501687f9259a4b22e22a01c8b711722ec2a00c88127fe4fd292ccb9f24b22dea9ffc8ab1d114ff689f86a70a914fae9fe87850eba3994172800b08ce4fac284913f0cae1a9c1ad87a303754ff63ae93fb85ca3aa29fcccdd0edd4fce84a8ad8a7cb1aec5cb53e18ce62e5a852ca1d144631cc6118f35116e23da732c2e5007a002c3758e650eba1ecc3c287a90f6a22640ff85810376119c1ad85090cad399637593f307a60b940038e65130a16041ad83510202194c44c84db035e46fc3db90a49ccb002c37593f307a60b9401e803b077a10f423683b508d600ac016850f227e194c32b93e5097a1ebc3db88930ad6161c1ad890127c207fc0c981bb037a07ac9ae8b2d260239949fbc89b113a2dca980d30127ee2b442f78b70a7ef179c2f58ad6a6032dfc5b685f515a5399678a882727ea1c145a48b7315a22dc47328aed0ede4d446c4c93f14cd1c1698087050b4238ac5118b5522462be2382c6731b122e5c5a78d8d0a5e1c12980cb5317322ea49808ba0a7eb2dfc5b68b850ce638aa8e4d1c916414fce9f784db27e3301c47553ef8cae0d4447553ed963a2cac5948e7316494fae3c2875d05ca002c23385090a1e195c2a4835b09321e940dd53e99e2a39746578c9d27ce221445c876f17454f9e5e688d1169219cc5a753e58ca61604236846b0a1e12d42a453e3874200ba9f0c2ab20ca1cdc39a8157120200fc35384e7227d4f7e16f90b8a7bb13ec33f52c1a33e4b029edc16102b60d9a9ecc2a707c54f5e0ad805b01654f563478e44a7a71d1425253d1975619a45c753cf805600b41dc53cd81ce4f2e3da801ea3e316348f853c994ee29aa9e3c8930eae177c2ee854323d94f1628785150e7d49d63a59274a787112c6578c7b0fee2f8662f907d0b462f842d050fb85be43ea494c8a112514f063f58ba7076a1f843f68bb0a77f16044c28e4b0cb14ef6346858120c623944078c9f025204cc4c286591c9616ea9ddcd870b4215bc5be53b9908e243a9cdc43d27354ede8b78898a5ef156497b53b5912a0c4a9d9c6691c554ec62c580ab0bc5181e30393ad011e16dc28a8e7b0c5a4ebe0ee83169c4705d40bb8e22a75b023c98d4d8b910221cc6c553ab814e019281ec87f10e640f29d4c7ef22154e9e1d587ed0a654e9657d93a395be3cb45ce53a186ee469c6a28348a73f197c6a652bf8c064afa9cec19108294e662dc8e0f01251c8e3919398a73719742da53998e3a16d29cbc6e11fe511ce03b8b3108e62d5a9cac49100194e4e1c083eca7231cfc36d8562a71f158c39f4d3d8fda34f29c6ca490b4941962a38165187d05c60b89064a717212c424803ea71313a496f538786e21fbc9c2c2bf1d394e0e097818ea7030dbc7b1537f874a06427e6c65d1f994df609a8094a6f721344875379805e11942da5377805604b42b18736a6eb1d84006537384ea0b2a9b8c53709294dbe0ed8312a6db12242f0473381c6037409281930e66241a9b5ccc90e254da6170800ca6cf146448f93670826103c0988333005e09cc1b1835f1d4a054c173868702154d9e28c8279005e456414c82ca9da70cc4207841105923b4a87acfc921e94d960458310a15f19a431d50a5807a00ec017810b09ce0b3c40e828098af0e9462b45cd9c8a461c09985cc8287050c32a4bf78b0234d40a1c65302022fda08dc381116e27945578abd214a0fb47868dfd04c6050c08d90aea6c70e7c44b88e704e645040318364a6c3224c3f48a931d094d7e2c7800ca6bb344c31187b8a6b70fac65f82f4a6b3181463f4eeb873e3baa8f3c69723cd4d5e4898ee689531cfc2548734a6ab231c4628b38a6a7327c3c081330b794536473914d11c93fde32f844b1fee4a5a551c3ab18ea2a8a6ffc83b1bfe358a9a8c2bf20354d3e0ea830e867f0cfc3e4534d803613129a5c249007d4d2634b9136a553241c9548908a68f2bbc7978ad2a68b1bd44875343912e075c1d68314a6831e9c3d58494a67f214c484533d86ca0574085533b912e024418a5339872a0e4c017533791d223941d08c9ea66b13345ed5333912631243f18c0904fe143441253318e8a277c3fa8c42a65f11ec6c9532d84820d7a995c89b113e2c3a994c90912160a94993c547007d4c961ad92d8a467020c919438b84d20e2a8a0c36506be05748a0532386be0d841229321820200ba98fc68f0d1600ba98ec5750d62219298dc57f0c0e16e298cc08f025e04c436888970b6d47863a291e0a62f09ec0f453158252042a989c62d11ce4c4613e8314a61f1abc48551c18fea4702986c5d91e9939fe43b887310ea20c473f530b913e01b2984c7390e7a14442b144b78dba3b9c48382ab07ba4a2c0ab85e1096e1cf2983c6dd1dce241c1ed8c4b0bb6)) (q (ReplayFast.packedGroup 6 0x516aa44c75d0f0a512aa2dd0b5069e1c14a40803f07b24efc1a888eb0b02392c32986af02020b941e7829d05460ef421e8d6328b6521ea328e5121aa521c5d28bb3175e2c5447b87ed11464fe2a43cf15265651f447b8abd1576298464e876f11a6520e5a88381161d51f69958ba7162e2d6479a8bbf179d516e6b1934f0f72118401781d7050148564578f1aa16b0d3c3829481007e0a7415182ab1986160400583bd242a1d743c284630fc606eca3e8e4b05a60b849df865328b603a4094812511d6520c7ab87b50c3622b44598613082e2cb47a88aff113e432485a54859662442c57350c99ea22c6c58c8b2b15ca0dc415f88290fde3a7285acb3f219242d467854838ba61252a40c16502ba34d2a3fc2bf16a1517e3ba87731136517a723ce47162951f62c08007277e50d42db547b91461dd2a3ccfe71eed51de78a945f1749505ea0b9475995e2a1458e8b2b201e2c92673c5f919cd478644d91e0a42b4854a39c76728d5485601c87050b02002c00393bf021250d401587aba89e11a2382c34f00161c1490a875d0f0a30c4a25803f020a059432b8e4b09c6093423387e30f562172a25c2e5054e4fbe12381baa42b1c14172834f00160ef421e846d076a11ac016913f096a4fbc0b2803f1986091c1ec87af0f6e51cc91a944b242951ce35793f728e3519486a8e51165e2c9c47b8abd14c21dbc78a945f8fda2ebaa25c89311d60d4432c53efa27e0b941de93ef0cae194c9fb810506b6224c01f8cc305560f3c1ec81bb1eae06f43db8b2f280739445938775280629745d7944b1755500e0a78af728032ea42bd8b52a1ab500ca0047058016001c38288930ef611b41da802b21aa194a382c34f28be1ecc382546f9e46230c5a1546d91ee23d44188400a8d70aac15187e28e0b0d3ca2f84bb096a12f4005843d08da0ed4a2e802b28b600b4003803f02120aac32b87e10e0a19642c386fb0f6e07ac6a383dea8d351a457e8bb3174e2eb45a28bb116b20afc4148371232151a67919401a8022ecaa33c77514ba308c6398ab121fe2ecc5bd8bb126062e7aa32cf3f165d1c1600381090cae00fc15583bd07aa240c36b86e70cb23d5c0c9856b11ca1c143db81ea8e0b4fdc0de81d526ba1c129fbd3f7174a22845bc47059ca21c145d28baf0fda5182382d3011ca23c549fa94610e09518e49f93508e0b2e8c5b98ba110521c12a30c76f14ce24fc58d8b2515ca4d44564545f801611ac233875d0f0a00ac284945ba8b651760b2815d0cad516e003803f198604241518659112e06eaa2cc03b28af00f41f2520fa8aa2d0c5d2920f162951569958f75168a2cf40a78b3ea8a7075c0175435824e04221a7c03b069e00f4a1a83e4a83b4ffc3da942328a2227c7ba8b33168a2cdc59f8b41283a2ceaa28cb1116122c3458b8b052372510aa25cc73234535969ff8b89175a35945b55435a86a16041a7803b000e1bac32989850a820424093944aa89f12f42db544d85aa33c2a25c5810b6e51264568906a88f1f14a22ca691ce5510e5888b0916261f1458254378f4e06cc44c5435801650d43ae8785286e136c15c544181c603940968098a1932e6459f8b531622432456d543f96ee1d2c5ba543d8b0e176aa1bc34f007a00eca1b83e4a84350845c4543b966e15b459a5439897a12d42ed5437a86a1e143ae834f0076002c0039433021200ac15c5435869e00f401d800b000e11b41da802b021250cc1f253e1a7c22dcaa19c6eb0cad50c655e88f6a85f00f401d83e2a85b2e8c5c08ba116c611ec42a542b8eea215ca03cb1303962be29ffd3ff1d122e22a00c8b7117e2eba1fdcba310762e821a7c2e5007a0d3c4c2858106b6358c1fd875d0f0a39963da940687f70b941a785811ac626141a888eb02020d6c7328007087a500435786e50a7e1b5489f942b097a12fc3db84610b6e0fec017542b8f72508ca14934f86564d3aa14ce511e2a500ca0f8e8921fe2af45308a6d26561dbc5d1942797022e843e28b62a84b0cac187541f974e226c5cf8b6b17622eb479a852f1ce55006172834f0b0226141a8810106b6002c003865309b614f4234802f26b212f425f87b70b6e0fee6c283faa7cb4f949f5cbb3170e1aec5ce53e5965e4966200814f214b4f945c0440197321aec5c143fb807a00ec14082cf07f6100475a91b70125358e3b18898869f3994172803d0016001c1de843d214a1d743d987850f521ed423393eb003e00ac28486af0dca1b5489f92590ad65004764923511d623944a88099069e22b445780e7037607b4a0f93c11d1220c447d8abd14da358c3cd8b6708f62e129e0d3c11711507e5d68b5317322e0c57b8ba915b647e4a0acfe726a1500635787b30f6a007c3d48007283e50542f2940128472da45d98b87175e2e745d5941da3721f12a00d4030f661ea41de93f528025074a10cb9f16d62dec5d68673178d507ea0f8b69170e2ebc5d5918f15bd507e98083bd28064fd4a0093c1283b23dca0dcabf283337dc9f653c196d62ec45d6918f15c14966172865906b6501a852ce6505ca002c00383bd087a11b41da846b005600b4287913f097a12fc25a87af0f6e1a9c9fe86af0dca1b5492c88931ca24294a088ec9246a23ac0f58369069e06ec0f693c11d1250645d18ba1117e37faa0cd2e516a62dd457b8ba9162222942bd4e89914e) (ReplayFast.packedGroup 6 0x52043d583f70ef651ac1a7845f246651ac781800c9f8f1eac1fb877b28d60d3c7e392db82ca48ce7aa803e9f8f1eac1fb877b069e47c43d98bd29e07163c781803e97a753f4a54846687ef0fdc1a787ab25b652041f2834f0f564b6ca4083f70b022f4c01f4c698b02194c32a8fdd286a513a1fbc34f0f564b6ca408581007a0aac151829d13a22ef47e384e3001a12f425a84bb246616dca1a808900a6021c69a8c69005e545c37d87b703ce0a041fb84a9123a53d21fbc92307ed545e044829d05460f5448188e529ea1edc0f352db876a51744e8803f181e194c7aa854723a600b496d54a9805a4b7a4e8c2ab1ed24b6a3d5c34f0f562744a54845f277e5436083800ca9530d3c3d589d10ef61ecca7e91d1001a1634a5454f79b32468aa70c2bf10521fbc23b54c3984a532c329548d807e14fc8e8c58f23a127464e8948d11ca0fe4475548d93a253843d58785069e53dca86845f0b02118c23287a907ca00f40068e4b0ac6125ca8b94c32a3a1bec309892329195476722860500a6177aa61c7a929864d64309941caa2f315c6d9c2e31b6543065b38af917522e148608adc8093468c59f82d506ee01248d3550da9ee27443d587850ef60d3c3d487b50f665194a8695172a37542ca8cd509165d5366a858f7529b22d0aa8bc6af28ca53841f2803d1c96303ca4b83bd087a0c9ca82836918ae0fe422e8cb9001a1794171903300ce54543698b1f165a53b444e88f7157a2aec5108c9d0b4e234ca77c56d29dd5456a32950f11ee544e55f8df727da2cb2a88c8d50ce63b645bb550f97622ecc5bd8b6b175a473c5cf550d981e5342a85d50b16f2229458a550b913e2274583550995fe01b458c55078bc6176c30783c8aa0b0c5ca1a8658a9ff53fc5a15503a9e22deaa80cb43176653fe0368b14a0cf419c58b502387fe408aa7ec5090856119aa7dc831167d53de4e887ab069e53daa7ccc57064e0c5aa7bc3d50ef6303ca708c1d29a127464e883dea9eb022404383b3050200baa79cb3726162c22a78cb6b0bd22e22a77c7ef170953b65d88b6b17122eb423d856d0e9620a470450c188f64302a75d1a308f653a66cc8854a74b4e945b454e78fde2d02a6ac7ef176127463d5877b069e274422f8581277e2264030800c93a353843d5877b069e0ef4a6a89030dd6241436b86e711ca392c66194bd292e1e9c3d98c0f1132196416980e9165a2c7c58c89d1168e2d545a994e5a39e2d3a4e8c371069250644e854e396962d1c3e28b52a9c300ec725945ca9bf0b541b58348a9bb22947ba54d9a9b2536c9858b3516822ccc59f91cf1675536e5888b05161a2c4c8e78b06a9b32dec5a2889d1ee9535e5d988a7175553561a78c0f0caa194c0ae8e4b29a700f41ee54d19132195432980612995533e0ee9424a91f1b9401f47aba91e1eac1a793bf020e0d64006842f299b160444c54cb885600323d5d48f29021eac9df88e5286a52ee45687fa8f57523ca4085810f560f94a5d94cd0c26532c2db54cda9020f9401e86fb1c8a532ea1a93bea83f507c5d9540b90e621fca0554c9a36a16dc9768089272a177a723d32b1c8d4a3e9478b00a98f1dcca62cb631746403c5cb4ce790e653144548b5d17022bbc5c38b8516fe2b4c0088f151e62156467354c597122e7c5b58ae115fa516c2ac85ed196332c480f54c38b02195ca1a85b6a983014c00654bf81120032a5ec4b5274151e659e8b51174e2bd45cb8ad928f2434aa5dd48f007a1604a5cce4b0ca54e8621484948f57523c2c0834f277e05743d586af0dd6241436b86e7198600fc0ae9435292e0ef421e83d5274210a422b842f0f4e2cb4a4fcf151ca22c9c44d876f297229745a58b4716aa527c5a954b99e2a394444d876f14ba308c6318ab1291247d47368b37167e1f1459953a181d2003403088990b6e36bc3a085e5097a186c45987b1153a525ca5a8e5f27422d0c5d28baf16ae2bec45187ed1a754e8678a93a1167a2b9c59894b787022faaa5acb0f160a2b8c5868b030eda2b1a9d0cf15274152ce19483108f57523c9df815d286a1604329850908561eaaa58c56d1c1152be6398a2911ee221c59288bf295b2d9c5d492e7170941ce3d89072a95717cc5bf54a98cb2529e1ac8898a91f523ca52c3b5069e303c32c810706b2528e006842f113152865d8945b17122eb45b58a5d293f318c3e2548f869e523c1da945d07ca0ed401f949d8dd6303c3295499974a2ebc3a29410a92b2e9c5bd8bb116d62ecc5cf87452259523e85a8705076a0d3c01e8039181e19643298aa7097a12fca4a9499293a527c37d948f1a39527e49088ed07ef0fdc39f548f87fe1014a4785dea93b0ed41a78c0f0ca65254a4c83dea937526c46188bf1681526e5a288c71761526648188e4a92b00e41da834f181e196455386530d5e0ef421e93f7292a1ebca38543580aa50d2a4ad49700722a9c60783d50dae1b9c3d79494a92f3d445a188c7175d52569fb8b2d1ca210f478a8daf252a10bc0065295a39222641699295164e524e3b784a5184650eca48cab123e9523e02d83c9286a039aa46c8b507fa1cfaa45ce512822053c20050b7974a42dc5d754899e2a234aa39cbbf23e9516e79a8bb2954f11ac2378009154d42d625d850f08dd0ede015802d076d1c1625a842908d50d3e1a78705290200fc85a948928e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c5aaa5c6ad026a04dc1748317064e0f7aa8eccc71b39539e344802ea06705943728cc3007e0aac3d34ddd87ee118c22f84590852002c00483f902ca0d3c31f87850ef6145432e843d0dce1b5c48189050dd6226466182e90f4e17fca4b86ad026a04dc18b87b5065a2c7c9808b2d113a39646c38a231442280c5578ddd218139665ae8b7f170a473c5c1446387f205941a7863f07ee1dec819868308c616cc2d68e590f52515c0b286e51132125c2ef8d3307be0ccc5ec8405279939661a790330b5a16cc34783f708c61a0c1fc81650c7e1dec37389030dd61ed445a801f1cb205944a8951ca9535504a7388d088070f7c1f28d21191e100c151828087f30d3c1fc80090b1a52a2024d3ff2a1654049ff95490092540ca7985e9166601b45825549966a2dec0368b0680934ffcaa494f31b0e28745108c7318c62abca21954100922d02aa4cbb1171215b4715554796d22e1c5d59543176555165ad8b6d16f62dd4aa1c47b1cfd55066e9953f9bbe2c4aa0ec135026e0c521fcc3f70f0a0d3c81985810d06118c2d985ad0d1a54fc3d483df28b20fe424b85db283954fe1a790330d1e0fdc2c0877b29022264708865b1c96150401e89072a7324641ee55379bbe2d02a98cbaf16d22e1c3e28baaa89f0aac483503387ee1e143bd834f0a2a0ae21ffc3fd07fe1cf21fcd03307f24da2688c1bb0019274648a8d2087f30b8c81943f787f20d3c1fb864113a205941f2816518390fde68883f9069e0fdc25e84bf289e160434185b30d1a4c7c22b95311d161edc3d79537007600e40b0815d246640bc006806505c6483aa2acf7528aa2d0aa9bc3df263e16041f282ab205e54dc1998fbd080a46daa9bd53707c954c61a783f907ee513c22b85b3097612fc25e8d110a2a28c4a9c83d707aa2fcca9855398b021edca9c82ab12020f7494588b502ae057406f83370cb63c943ed953d9c1a0032a9cd31f0d1a1a3c34185810cba0ef48178907115e54e40b0815d001a019454f889505a61f8c1148b2d15fe2c641bb8dd3117a54ee6a28346aa73064c1ee80e72a6f51ac4e8800d016222543248064aa6b0ddc1b88b02aa67019400655319dea00faa97c8bd2a5b1d0c8d8544f876a348c004858d2949464e59e89a916a10fde28a846f1fba11a42c0868f0cb600241fb4d11869e1454518858723261b9c688519387f20d3c8c981650c8227441f251938b0e0d3c28a8a311a23344425e85da9a23161c28a846f0b5a176a1fcc34f1a221a0ca2783f902ca515c1fc8165069e513c688931f0d1a16cc34185810a2a19741de843d0dca330c01f82ab07be54b422b87b70f5e51948c9916f064e315c188552d946246fc23487a71132002400587b905d20cc4a95c1dd18ae0c5a1fcd44f069e344498f868d0b5a16cc34185810a2a28c432e83bd087a176c1fc84570f6e1ebc9ff919307be0c9c62b8a9f2a530c5ca93c1d70019464e723952687f30fe41a78515146234442c085ad289e176c34694970d0619741de843d237e11a400591931ca24ffca0f942328da46c455e8a6d2859464e8c99072aa4f525c7ba8b41167a2d0c3fa83fa87f30d3c6888581007a392c1fc800929490fe61a78d110d06145451885810b5a513c2ed931f0d1a11a43db87af07be0fe465c952287f30f7c14e82a307f20ffc140952303ae549654f800caa474ffc907544f869e3444346865d289e059448286e70dd652f46619517087a2cb4a90d40d2a3f226c593540da8ee525c468940d155d547644c951f1c1a0174a8e551f801a02cc170951d81be0cdaa8bc7410f4e3942a27cd110b020d3ca278009295310aca52544f9a221604a40834f0d1e1454234944f29521ebc1ee8919120e150432d8daf02113c0ea3b8f02a953520401f54a58f56196aa40c03b02ba392c32d544f869e34443478581007a00e4725865b02121ebc6d74d11869e14541da87051a46474c23780090b1a12f43d58d110d0e196c0b2944f2902515ea2b86faa903177c44c8d3307be518648f8bd8a89f163400580091206239c94ac62d1c0d34461a7851508de12fc25e91d31a461c141da843d252a5184357949727ee19741de87af165e3944a32944f216e34445d5544fa8ee525c9fb944ea8032bdca008ba0a8c310f41a78515076a1c1485a8d2323a611bc25e84bf252a525c9fb858d0cba176ca4087b70f5e39449ff86a728c215245d28baf1766504457d803f0af6055c5ab89230e7952061a78d230b1a145423784bd0e0a0ed42ed843d23a612fc94a949727ee197415582a70f4e4ffc5969461a8ee513e1de83fb9ca223445578aa914c231cca2d876f07f623d294ad49727ee00243d5858d077a196c0b289050dce1bac36b8cc3007e1ab43d383d5016604d40988e5101be51dc3db929528c22e92781ccaf193a234485b47ab82560fde0ae8108869f0d3c3d583f71e061deca35944f08be5204a8b94f4a89f3c0c3d994a907ee1eaca7e944e9f8f467c18a4f03a94a52041fb94a91e0652343d5834f1f8e115c0065517a91a00327e3cfdd289d3c0ea52858107ee1eac1a782ab07b20a8ca358f031f8e225408384e31fba0d9425e85b7010e00bc1cf8b2d23162cbaa7acc25001952a61a787ab07ee30948f8800ca94b52941fb544fa0ca3f1a919c7af10b93f1e3f087e511260d6c32c4f0385562ef400643f79f8e) (ReplayFast.packedGroup 6 0x515c59d55eba6162bfaaf4c1530e75579e0928e10a227139c88955e5858a0a02aeed34b2bb944462739110abc71aec59b4bd3a9fa119c5e987e10fce56b401580072b5e00ec42e55e182523842aefc4e70daa194aaeec7e3247a3442aedcb4916ae2d3c88a8b4aabb3195432c86eb1c95575e4148fd8abab243cac4865684c721bc1318866aba72b445768f2f169157465b88b7f161a329456b55cf8ab211ec88a8c7d0959561645e9584ab9b2cdcadf8dd2ab970e045984f0f963a2c9459085591e1d25660948958ab9323fc20955c7963a57164328b289e1f2c747878b28ab872dd45b68b7125ce2d6aae0c8971eb2303a8a2c133228956fe5bf867316d956f6a7e95bbab5a00fa197c40f08260cbc75255b99c965624375890ca8ff51fc57a55b7807e3d5c00655b58ece5302ad9c6d92b3556c63398b98ab5f04249a585470cad562e5b9958b16f156b63f082a50fcd375e4188b2890db2e9c4368dd6ab57348c23683b5005600b432c90bf25063cdc00385df1e521becad4c7e5007a093aad3c84f1ed156965c38b79162a329456f557b8ca6139c2db8c692af6568e01c885cab43236c46a88bd250908fe427823f0fc5567e3ff91a6ab3b4ee43af8ef7225e1bb447f90f30fc60a8401f559b8cae1cdc0a98108ab331dbcacbcbbf234d565648795890ca5564e0ee830eab23053c5934cdd99ba55c2ac7c2c7081d56368d38b0cab17053c5ba55758ede4f821fdc3fb277e55d42db55898a82392a953c6d9254d561e1fd93bf0b6e1bb4a1a558586ee0d2aac1d4c10bbd56063b3934b0fc555fe3b382430fcd35be5ac8b4b169e51bc6b74087810e0032abec6532aea1962abdc655176a0154817800caaf3397c57f4ccf970a2e6c9938cceaaef072c572557582be50d284dc0e7153e426c071545b974e2ec45d9945b177e38daab9c4bd09761cd2ab8cb2716563c54798556f83fa094c156556b967a2d0494787450ee9558e7ee84690a2a194aa53c83b1bdd4c9e5a083c316a940360e58b149fa31a346914ce98d06348a1fdc65318d200ec725434fa326235471b8e6c809310f41a78515009233a42c6842b085e4c9ca4083fb0f0a116422f87a90f6a387480680291fa200fc1f18ec90d5a1b54a535487906220ac5d45471a886373ca9f4fd1a8ca19741de955d06d20d448cf839f0cb6542c86a86af165a23545548c731fa1403600f94650b1a002432e83bd14ea00bc86a8101026a04c4344865b1f8e543c357950b11ee2af455d8a21193a2c94596953f1bfa51c41e7803f0dca02cc8069301163e445472c54719582294c5a4932b9b3a2d1a1fdc04919d24c9c2c69481085e10a4215800b00120d3c28a865d077a10f4a3886830b6616b4346931f08ae51dc70e90d5290e00fcab38e8b2ac6508c1fd94a305be4caaab1d0731132151cab1548785560a9c1e787a7124a1ee4a4382211169521e1e783bd1f8e5574a4383510d5e196aaafc327062151c60248ce9264e1634a40842f08560d3c28a843d08de1edc3d7858d1c3a51c432e83bd2ad64fdcaaf556d8daa1522aafd46521aa51dcaaf556b9d920e7c1f1955d2a962262a38c3bd14ea00bc9fb81010cb61abca384e1d8b1a554ca534ce980920d3c28a8e1d19d21dec3c287a90f6a0ae42c0931f2ac2551a674ce1d069e1454024865d077a28c423684690b021a0c346931f09761ebc122956b2a8e22543b38ce90c8219249ac836506d2467c72393ff165a2cbc45b8dc328d933a63f282ab2466151c674800caad70f641ed95699dea00fa70ec34f0a2a012470e877b0f0a0ae42c0954caacf523c9ac556386b2196aab0c3d907a60b3c1a688989c3b0d3c28a80490cba10f423684690b0216cc346931f0f6e1ebca3b95631c8e55841e98e1d165a131cab288d12a7e22e489a8b54aacb39445578ab114c229ec3b78ba3174222e479c556385be3f1c0eb89eaaac351dc1de8e4721aa5194aafc3fb165938761ec83d3059e557caa58e1d1131552e16f954aaabf0d3444c8769048230c414086eb06a2196aaaec2a3053a0a02aadc65b02561ab2993c42f085616343f3946b177a0d6c32d8165264d55663b79557995e55565428868aaa70f6460e54a7a94e196aaa8c2450fcd375e5d38dd71765553e5c286bb173552060b29480aa9b300c44c554b85ca079a77ac6eb109a3bd2a1ec6e728793f1e16f8fc6aa8f51ac12287e30fce139c42e554382c200fa96dc7ef1655377653a839f20c50fde414910a869b0d5c1a6828080930d3c28a83bd07ee1dec3c2804928d6377496d87a90f6a1ecc15c85810d061a341f2946507c2100c58c8f752a76227caa3553b962e2c44582954316114b6e00592db07f153cea798b88a94b19043f0854710b9457e2d6915ea8af38d459b4ddd80920fdc3bd946b0f0a0d3c28a865d1bba0fe43da82b90b021a3c346931f11320b4c201945707ae118aa2bc3bd07660b3c140822915fe2c6459688bd2a6a54ec6e94ddd8c8224143f045ab861e0c5c171809488c73844650803e87f316341fc440391323c942d543f9801213a4a52404987ee1e143bd834f0a2a19741de843d07f20594231845908be37743d487b50806515c36a86890d0e00fc01782a3053a0a040248c5707bd515e0b294569a43247c6904403801600240b2863f0da62264aa5840314e953765a28b7b29ba)) (q (ReplayFast.packedGroup 6 0x56e2b19c4970bbd56e62c08785277e42fcabe95b92bc216dc45983169b9356b48898dc8a9a303fc3bd87850f521ecc3ee8581237a517c725803b0a7e14d4a6893592c6616c44598312ac6751942db91b50122063c39b95bda8462cbca43941b28ad56e62c095998ef62262a2fc58125c73834942cf2500191f763c2877b01fe01243ee82b89a0f544c79d4c778ada39623eec02d00561ecca7e8d290f0a1decb128c770fba1ecca7e96250f6a007c3c2877b064e1e74189957d0b0e163c04a840b115a034c20a82cb05320a6c0dd8c0e88170c9c689840b236e056c0724cb98c42351a63bc02b2c4a0edc3ce87dd9132542c3d487b50b0e4ffca8c479dac4a589c18a858f2af903fe02487dd01fe1ea43d78fdd08d211ac01585150b025894abe88990b6e1e7463b47dd92221efc47288e70a2a348c53a827b0ef60ae207fc04928be03fc68384bd0f6e1f74710891906320c9c7238cb90cba2cb458c8ab9155e270c7884cb992161bac3768cb91211341e2c08fdd08d2558c015851525c61bb4375957d1e6e00fc2db8daf109e31de45689088fbb03fc024945f0fba391c21e87b71a0e2d0c5d28c771755341e3db804928be03fc3ee843d1a0e1974acc8b3d251e2cfc9428b01166243745df9134ab33391c45e9617155e270ca928ba115ee2d4c54c8b109a0f1edc25e87dd0b0210f42db80672b322cf4573928f167e2c0459890dd07020c6c6835599ab322e8457b8b532b7a2c42accce4715fe2c9c3a187ff2b3154b65df876ea2bf0c6455647dd8b021f747ee84690f7200ac28a83b706565894abe83108fbb2cb43db8581087a457c3ee865d1652549645e952d164d4da60d78a9ca2bf2cf45738b3f250a2cc43a1889b0ede32bc5428d8d104e20a44848b41115e3c94a9247dd897a16041fd85b71e4a52fa07fd45f0b0201243bd889901fe457c59687dd1631457e48c915f116658ccb1289590cb11f763c2846512321f74024890912161bac376877b0f663dec65c865d0c8256ec9b455899fc22e645c18b111ff217b42e7536995fe374c850d419156132e62c085b72afa58bcadc47dd99720c9c62b85b1062d03fea2f85810ef622643da878500924da41d980ff263e1f745968aff1652227c85082e900c2196c37686eb007e08fc86450a1913e55fc86447dd8c82243cac4884f0fba0b3c14040ffa8be16043bd87b5113201247bd93690f6610f485096332c4a196407f82e9036e2bfc3f38b2d113e54be8648b28a1430b4c2c096150b6e019c8508b3315ce2d0c59d8b3f16022cdc598847b0ab217b41c0889f2a5d428659690a1165158ce456890b121256e437686eb2c5f213c01f50a1aa6a4284aabc89f15fd42860338b2505a62bfc59090a115d62ba423d85590bda52ae94694aaa1432c6c18d8b1d05ee11ec2ac85ed214154be18d94aba1420bda9b4ce0d26d1517e0248f7b087a52ac691846d08d60ed4382802b005a12f43db943d28be246465c890b12124f3c3769005081e104c1998190a8bf3deca2f95571ce339c459e928f16762cfc59a8b370e8658a2738d3f71ce22dcc5bc952f16e939c6b178e71174a2eac57d8b87162a1d0c0e596298ada58ca738c8bd2c2e2abc5108e71170254b45c15557a8be0edc0159625005a555c7bd802d27ee22642b5858f2c5206f40f281ab0fce3944592940d174a2e1c5bc96338bce38faa2fd3f71ef657c4a2f963316e62de45ba8aed16922c1cb1ac7ff224158cead8962f0ce62e9463bcafb16ae2c543a181cb18ee2a62b17cb9d172e2bcc5868b4f2b7b0c6c556545f876e00acb12802d28be555e449957d062a06bc89e545f9ef657c401693f71132163cb1481bd03ca06ac3f394971ca2555c5b98b7916e22d24a2f8371177e5442aabce5128ee56c4ade867315f62d5c5d790b7057e20a4aab55bd973a2e5c5798b4f187a0dc415f9190a95701243bd87850f660ae469494fd0056589444c94ab1232242c48486ed0dd65704ade8858a95710f40248f7b0f661dec69494fd0f0a0ae401596251132161c3da858f2c52542cae7856b2c5e52aaae7cfed16662d0c59d8b3f166a573c59b54abac663fb67f68b5d29562db2b19d50b2c66168458f5633944628845018aaf1bea22f4b0b5631ab622dd2b17c0491ef658baadfd5bf170d58be596962d963e58ae3398b24ab6356c45d55629805a00acb1383b712320c9c65c8909062639bc06990050829589e18a830f065a0252b12c8970cb242fc7084f7b922e3deab11c93f12714a8e95189a8ac433c8c46a561f935234346f7561d892e1782b0dc8311bdd586679188d52a6a2d145808edf1661585e46a9535160237f45985615a87a3abc2a284969beb2eac5c38b9d1bea2da2b09d5352b962c02b08d4972c1a54c2b07c8d5110a22f45998b3f19f22cdab06c8d511a21fbc736560b8b0e1b4c32950599186434c82c88f2ac1337bc58154a797322ceca538b4e9eef2d045d78b9b16aa2be47bb8adcac0f2ccc1e18b46ac0b18548da5603975e2e145cd911516ed4c9e47b9327107657bab00c5dd2bff150c24b55fda34e2c42afdc7ef10d1534617094d0abf3161c3699438abef373459d55f5968201b458955f3940a2a32af8cb43167619cc59a55ef967e0f0c5a9415b82c6056c32b5045a08a2deaaf4c6d92bd2195aaf6cdd711e5515e6b78def1686) (ReplayFast.packedGroup 6 0x308c6578ab1150a575457d8bab175e2d5cb11c8291b1957e616f835f0356589aaeac9df11b656e6592867316ed5556728947727ee2e845d28af516a22e8c9f088b910520afc7819554ab67041437695d4ab63474491a82df1ef6582ca90800d27fe44fc72890d50d4e55b401f824706be0da41c8936905a2521ca0082ad03da1e545968a6b193a5222ad7c857177e277aa90c1050db2195a688c40b009212d48e8923505be10f43bd87850f521ed43d982b90056143cb1383691a2254847e888990ad6161c7f6942327ea55eca11950f290e43545928e351a1a5442a90c2df1132548460795b12b5e06eaad8c355048e5754a198530ab5f07fc0d88f5906ce193448755a996ea2ea4acbd5b11c5554868e88fd09a230da48e8923505be3decb058fd12a4219641aa957b1a215486abd9520aa8b55aca4390d527fe551447a889d157a29b4a98557b963e2274596556b976622745bd5521ac1612647bd86a72ada0da416f956b0db254840f6915f181d55ae1b48f7b2c16474416f865706aa3446a9081ed1a21548686a93ff1656519e5948b2d041a4fbe6e78ed8a6d343545d98bad15fa2d645d894d510524e128afd3ef007d14c6376803e864b0b7c1c883250a613f4689f800c97a71f84ad6885c896b0b7c28483b5233e1e141af8dc71f8e041c5da82412995102e07f87dd08163f4447288eb115a247448f84b51cea11b4234858107f61edc3d7957b0d5e51945978aff16323dd4746905911462b0c57a962316a112d620587dd1fa2239445688eb0c5a142425a85812afa1fea25ac40b0fba3f4447583af0c5a1424b1283ad11ca247c45780ff087a11ac3db84b5113255f49b493b4896b1edc597889317a62c7c59388a115ca2c6c2bd8b2a88171f7407f840b28ce12d43d787b11fba11a428a952122be18147238e8b29f154a6ab5940b165a2bfcacb8b18aa4b3dd4afa8b3d15ce2c04598882b274d54863d78fdd08d200ac28a96250f6216048af85b11166358c54e54c7957a2aec55f8a61193a37dca6381bd061e0da4469889b2989522ea3b8ba717662bf45cf8b6b15c22ec444d85590bf232c4798540d86d25032a2acaf3169e15ec5cd52e38d762e045778b4b0af62e12793c03d1e4d12d6a33840b0fba03fc25a8fdd08d200ac016851525c550a6063840ca4b3507ca11925928514b8e2c0915f0c0a194c32c90bf1e523cdc37d80072b5236ba8afc581205f55f42db44b5a8ce1f7407f87b7096a391c7bbd46528a912d67bb840b08c21edc3ee832718ae2a7c25a85b32a524c7a25ac40b097a16042db84b52c753dde3db84bd01fe519c3ee89251eee391ca2a948b29ae229c45a8b3f17422bdc8af8b109eef03fca33840b0fba10f47bb865d165a40bc7289520a05f1edc5968581087a4b8c8178b2f2a4a4b8e597946f28ca24949ae92e30e8246c4a3c552588025494ad5c14f16793dde07f94670f6e12f4597946f28ca102c2c087dd087a46d425a94871eee515c7a0902f8d5e50e27bbcb2d157a2b0c530893f1eee215c59344b58816118425e85810b6e02440178089096a519c3ee80ff2af640bc7929582a05f0034794902ea8cf102c2c087dd19d2184c4a094670f5e5422ab5cf3b2bea2af4530956b1e6201b458754678816184c4a087dd19d21604a3395099fba55f2a33c0ff0f6e519cafc93ff2b71522e5d38b4517662eb457e8b172c6a2d62a33c40b0c26250404485810fba33a4942963a8f3b23cc55e8b2d14c22c9c44d876e88171f7407f843d27ee11ac3db87af08161e74928946f28aa21fca6b88a717422dd4ad891b097a71ebcad68dc90fc24b7c3f3858f246600ecad7479d88161f7423587af0f6e03fcafc8b2f27fe4fdca84440b8fba11ac3d787b7097e12f4236802b0e0a0ed469180ff17a6102c44986530cb256ac6d78f36881710f4016802b076a1e74193925128de58942058311061e55f40de81e50356161c3f38e5128ca4fdc593948b28cd102ea3793f706d2102cacdd477165a50364699403955e2984ab8440b864e3724ad687e70b0e163c8a4840b1cdd49465d38bb3175a2dec5cf87431e4619cc8d8479d805a00ac1db93f70f3a06f40f281ab0fce3944a348b2d2806503474695f097a71f7423587af0f6e12f4236802d00560ed485a8d2301fe012492883b717a61e740d781e4a4a312f46a34bd39a460ed4236802d00560edc168879d03ca06ac0d480070fce56ccacd86a70daa0ab401f47dd81fe1dec3d487b50fba2f4c2c0868d277a23ac232889924a222b431685b72c7604cc02b802f001a40bca328aff165e209c58c8e8d1d1e2b0cb20c93f2c7f2b9449c8b1a97a71f743d987a90f0a1dec07f843d057234a4a7e802b24a22f4c4729625123a3aa47f693ff165e53b658c94871d1e534655e945f94023c3aa0dd4ed16f51f763d987a90f0a1dec07f87dd08ca53442d9941b28bd53e67ba8b1894d321dc439889f160a2c445868b131ce629a43c9545f8d061ed43d4963ca83753e4341946528be2cb45978b19290e506c74755bda8ca56f2b1cd639176558f659694652c722c64a3295eaac732d14b1c8b16a9a353443da87a901fe58dab1dc5812afa4efc725803b286958e644f8f74ac6f5194adccaff16322cb49858b2ea9a31f74232878529a20c9c62b916f061d53463ee85810f521dec07f94d11b92))) (q (q (ReplayFast.packedGroup 6 0x358c0da86a723ca1b9401f82ad055e0b443db942b10ea2c9459588bf175a2dac5d38559238d50aea328dfb28562eb458b8b6b173e2e9c2ac88a3238f1fb441491c710dd50aea328dfb290e23cc55f8df7257621bc3f68b630ab22e5a6fdcbb117363ffca438dfb11e54796a32839f005e10f48f28b2f290e2c9c58f942b117e2caaa15c8a111e6504655e8a6122021dba8f2d465087a1184a2893f51652501445191e5110e22fc5928b6b171217b4aeb540597022d8c5d3942d23722e5a8f2d40516d62e245d3847b23c95016a4388f3157a2984536942d0fda3cc29facba917622d9c5c28b9b290e46e467c532d88163cd43828e13202619641a984b52b324cb47b08b2ca65b391c1b4843d2b3549ee72390b7a1aa39449fa9487216e23cca6b88a7175256bc5d050b7957a2aec5308c9d291242da79ace130e0a102c25a804911d63cd4a61932105ca4cb279ad01323a242fc79a86eb001a0b9493d803e9e6b404c32c8101217e1abc21e90d529320b94762835f0482091c0dc802f007e150c2a386e50daa1e9c9ff94d11c8e51dc92c8e510f6e1184a088f3511a24f84a158a5d14ca31cc6459404a9a34ffc01790d5087a1ecc232950f1fda521ca6888f2a933404cab94e138e0a102ca7a8e13184a194c32a8143186e041413d84e7001a1d9caee4e138092102ca4c95730092102ca4c87051c2659266008898ab67300467b54f58816012475c95b329e948ce42e92330f523f72ad9c04908163ae4ad99572ac871f9c1ae8898ab67193c6008360aae747440065499a27e193c2d84e13912a193c7094eb985ca3ae2a33c659281b0d543f345b185ca16c29fec1f705594fd65d38bb12b5e2eca79acaaf1552298463990ff1e694c8632986550a124c82971c10506cd4aee6c1882b1d85457e2a185470f4d37fe17287632576457a5fcc24103751c1620585810b1e4fd41da8fd127ea1604236802d096a11ac3db81eb097e12f401583b52c0a163c2c388971126102c21e8bf90e0a3b2447288af123a4d7c971815b288237fa971c0990326039c6ffcb2f16562c7c59388a1290e2ca49ff8e51117e37fc0f68b2503764b8c11488f3157629dc6234e9587562b926ffc8bf260237fc3ca92e314d631ecae84705887a161c2c093f508d62fe474a949921aa163cb02800d28ee12d472393ff08da00b43db81eb0e0a0ed485a8897081601249fe810506c2195c1b486af165e234c6e0d4871b814ff6a06964a9d2b2fe42c793f50b025814235800d0d4e11b401684b50f6e07ac0158705076a42d444b840b00925484ab6964b007e0eec123892306ce1934ab94bf98b024fd423587b7097e12f4236802d0056581420584b5009210f4ad98bf91ef639440f585810b1e02642c388971126391ca3b800d2c8622bc48c83bb2aaa064c1af83610ede039c114864d14ba2994980890f165a310464588271d2a580a9fac5810b1e102c3d994fd1fa2224c2c087850572143c2c396050f661264a7e8897081610f49fa88e5122224747f6935f27fa2d9c5d48b8517622e6c7ff948724a94ff67f693ff27fa041432b86af165e53446c153fd9fda4ffc5979487117e2ca4a2f8abd11e61abc9fe915f03da08345388a051e1d4fd644985810f0a0ae4287802d0056161cb0287b3093253f420584b5009210f49af964927e93696a8595311b4a56929fac6a721aa161c9ff85812a16225c2b594671fda543ca1193f5290e56a496895972c9a04141b0836706d2593a968cb6725a22e6ab26d64b06d216042c38fed28464354b26564f8452310ab26d45f155e3b62b25c89711260d84762864d27fa457aa33c581112e224ca90956d22be07b476283691656542ca3356498b02542c2c780990f661ed43c28587112e15ac449843d1ef656cc7f69643115a22bc48c83bb03260d7c1b093cd0452193448788272c8e31f4b2494da98fb3fb48608c7d2c055926acb94e5188722e43f78c431db1591e6fa8ceb2a6153963d9876b07023f945a394e51691565ea1f874b2b2e2eaab21c90b12121bac7ac8858ac0b1ea43d7846a84330864156500da01a2bea9fad3f5170d57e645c8b53295b0e0476c4d11912e224c68851efab8e2c8275ec02f07264cb23cecb5523de2be22d8c24d06cd12d6205804905be12d42d885150b664c7c8cf8ebd1f8d16c625a858108160b7cafc879d097a16c44598fdd062622648e881af00191e7620584b50b020b7c2db80892c8a12d42c085b70112003421e840b096a48d42c095f92c0a01242db96432ac61abc7ee94ad227e1e72b0ac2df11311e7686a8e51283e51dca4394650f3952b635785810b6e022416f96151132003491a82df227e06e41af8b2d28ee0da4593889b02fa29746118a29156252244ef8887295a2c92b21c0890122590ab02c40b096a160416f861312820224b0296459ac60032b02c4b50c262504044809100923dec2c09605081657e421e96431fba558c85f960b0daa003400e923505be44fc01f90d5048e0d7c1b4830d061222643dc8b2d28ee06d411382af164e226ca5094871d39590e16f8461233e00bc996800cabf30b7cacc44b5896a348c3d98d28ab6322cc3108e6e9a2300fc0fb915e896b102c02484b523a248d421e8d1108da11ac85a870527ee00ac01687b70f5e56c4006913f2bf20da41c895d59ca251dc9fb95550ede) (ReplayFast.packedGroup 6 0x3f8493d950f292e2c647469514a4f70c9c62b95049fc31ea4a8787b529b2542cadd8881114e3f845cc8b750be656a2553cf61065e10ac2c6843d24f62a9c25e87b70f5e1abcb258d4724f92a9e01c8aa6a4f70cbc215858d0016002422c845d007a158c3da87a924f61a9c32c8f370052094c16881fd055949ee93d8658a7ab0c9c187527b92463cdcacd812511661cfa7b0c32f007200f435784290b1a002c004843d08be115c22d8f610df6181472285df27aa1ec4a14892527d20da462b927aa853329c05653e980720cc4163942901594f5630280390f72532493ece4728ee54a45974f6188be1634aca432f8d5e4a9c4ac832f2946339e37286e9007d0cbe953842b0b1a002422f8457065d25662a3885a865f525c21e8659217e55f41fd8f37229e4f5430d88ad116600a44ac832f0f62527ca11432fa9163c646738e472a490c9636c803e84370c9425a842b0b1a196408090bf0d5e10bc7328049087a086c4a8832f0dd61b9c01f94cf29ca3d843db87b11fda591c93e961529b549f67f6964727d242da7b0d4e527ee51dc2178009087a3d8425e84bf08aa1ebc0178e512aaa575411e876f06d20d7c5328caf05be552c6458a8527ae0264596828101be49f4157930110d220a4b014f61a8ee3fb43dc801f267e22b44578899236e0b4c16f94b52aea3d849f9557596d22de457d8ba5173a32ec56f53f3a7ee4f9c5578a6114423bc4aed95d127e62dcaa72c43d0f0a11643d487b508ba56647f691c9003e00bc16982df06a60d74b23950b0502536c14f8909115a22bc8db8b1f18fa396445c87ef0ada4f9ca71d5971379533e2178429087a117c22b845b28ee226401782df06a60d7475982c31c8e1ec410c82811ca223fc11088b50bca591c593876f24b332bc85bca8527d937eea718b54865f086c19284b50856163432c81010d5e10bc7328049065e42dc6fd92590f6e1ec4a07d0d5292a51dc594959126414966217858d087a4fdca3b90d511320b7c5938ef118462bfc5968ab127cd37ee86a800b08b21ea43da95990d4e543c0fe82df06ba5194a8582ad1e760abc55d8dfb193a2cb459294db29ca5442197c58d0d5e10ac85f803f0a8e1b9432c8101294610bc214800b087a117c22b845b005e41cc92c87b905be467ca67421b864a12d4215858d0cb2040485f86af085e3994024843d281e1bac3738919121200fca16933f104e0a7caee8e51043651f43db8b1f065e3fb41b496471cb215b4ad48e0908f62d8cad78b66a8fb577400581e70f721154aeb421b92322424152845708b648e43dc93391d4a086aa07c325096a10ac2c68659020242fc357842f1cca10f486a947d2aea5774a3b93f72ca21edc3d8950f1ca25194a0790feaca357749fb947721aa10bc21e889905be552caeb8455292a4c84593965110fe58b48d85321975e2da45bc8ba526422e72b28cb271de229746118c731562360cadc8e32aaeb1abc01f85470dca528e2178429001641cc59790d5087a593c55e8abb14c2327459694a328ee4fdc72895751c65528e21e84591fda517aa3ec325096a10ac2c68659020242fc357842f1cca10a40058009009210f422f8457216e00fc2a386e520e6496416f94a2a85b0b7c1c8832719490c9625a858d085642fc36a803f085e39940248f7b21aa1b4c32c81010d5e10f419290b728fa1edc3da87b128ee4fdc72893ff0e0a43fc55e8a6114da1dbca16547d8b1a10ac85f86d5007e3dec369865902021abc217843d222651f2b27d3ff21fd51f69fb90d50d5e3a2c44c82df2c9a3ceca3e8bb2ac9b51dc55e8abb14c23274778964d17493bc67788f31162559365d18b0f295a2d42b25d3f7165e5004913cb27029e2cb2889c00b08b21ea422e86a727fe1c140fe802f1e76521c11e8abd157e0ab45368df7055e54c496d8868a16f10bc214843d08be115c22d802f1d661ec416186a704320da48cf927a9d6708f43dc889906a6552c140829b853e0a6c3d343258d5e10f449192272bba4fdc19287b106620b1c75990b6864b2cbc91383249de33cc480c8af8994b0d7c14c840e864b57740058009194a0b7c1c8832506be09bc0f24ca5885e3a2caee93f728ee248c357800b03ce444c3d7889906a632944598725082132962378923087a4f1445a818d06323294af28f311de22972af2cb6715f22e145898b7715ba15b4a68826a994b2e8c5b98b81161e2b64a588d83182a3292889d5dd087a1ee485b845506d2444aaeec78508ba575e99c9113a22600ba913c9230012184c91385b6ab931ba4ab355bb9686535c7ba559b92b23cda553caa70cb1565630983faaae745149135565a9a22d74a7ac5f715a553462f485eb159d52c65b18b730bee2b62a4cc56d164150ae50e8a292b8d086e10d82c72b91086e163840d04360ab2993d32711e5506e23d85e929614cb63f693218e8a20ac88e4c0591d6116c60251e5a33e0d7a8e3c393222708f4af24f358ada219210cc23d04320a02732c58d217e444cadd4e13801a0e4c75c4705aa06506a25ac705081612d4024843d1c263cd41b491c70ca61954a619321186e131c72583551ac60e7c13d803d1cca391ca3b8b2d2aca565486a94889ccb1dec73251c79e6a384c382840b096a012421e86af2026474432c90bf02020d4c1aa932d1d920e7c4728911123a2264acc8741001a)) (q (ReplayFast.packedGroup 6 0x18fe10d86410d5e145421e8c770dce1b9431f8ce90f661ebc8e98bd3165e2c9c58f88a128ca394459394111e7533a631f8c770dca1b9c369821b0c821abc28a865d08de1dec3d48bd3165e519479d8ac114a62c745928d9d163d18fe10d864300924c7c31f8457293d18fe10d868d263e16cc2d68c770dd21b9c36986430c8218fc35785150cba012421e94c7146211a48df95c90bbe002400588992b5a51dc67487b12916444c4578925280e505c7238c57062e06f4593889b0ee651d45d95417924a0b14a45945b282e315c1745417a8ee0a040de9416a80f4ce41b15113a1aa22d491180ad065a391ca2d964d1e762c9c9598b2c99d31ee4a0f9429115e2494674952b1c8d33a672890d50d5e3c0c55d946521fd31de10d863f0a2a33a463b8a751222239c1cf80ff0012002c2179294a223444c5d14f1d95da2ddc5b98b49274e2c1a738cb6717362ea45e38b7698fb2ccc59d8b35178e2cfa63bcce90dda1bac0248f7b0436190c32085150cba10f488886ad005204d4098813718ee474c23793f70f6e1ebc01f8f612b5a555472894770ede29946118c8b156231f473894971e3258341968b79170e4c046c34c7da7ee5554a3b8e510ede308c558836105be5754596953f070238dc5aa4c77843614540248ce91ef644443568137026204d401486ed0dd6190431f865d087a1dec3c287a90f6a1eccacc82b91ec20024005803f2b5a31dca4b8fed2c8e0b4c8e482e9062e0cb458f889d1cb2583463e856d29c531de7f69647003e04c409a865d22b20b7c152950b1e3a242445680df18fa2c7c63b8e2aa22333a437594bd0dda01247bd821b0c8618fc35785150cba10f42d6868f0b66531c88887af0f62567423491bf003e51dc004803f2816226442989190f4e25441508f1d01be501ca4b8b272926226ca679570a9272e745b48afb170e2d5ca498adea99f29946118a5315622344a8a5407a8ee0b7c1b18e4706d2501c7788b26a80f29946118a531562236ca8a511199d2531c10d931f0b661bb437580490c86190431f865d087a501c07f8009001610bc22b803f11321ee4ad382e90656077418b8369165a2c9c44d9110a80f0a3444a9551051a0b7c723843d007e08f41b18369222351dc7288b2d164e54b446d4ce98436190c28a865d009210f46748a750d261a1c34694cf1e4e0024005842f222211bc25e84bf0f6e1ebc9ff94a5280e0954a5182cf2a5354943168281037a2c947288b27163e58a45905525a9ba5494a64ce5d160e228458754a3923e3472a03ce510d5e0e7c1468ca911ce0b4c04c8f1d115e038c9808b29165e2c9c58f88a1164215b47df9113a80e38fa888c21b19d21a343d486af0f661a1c53a94cf085e3c9ca5287051fda4ffc21e945f157a593c6c1888527e933a610d86af0a2a444c6748f27222211b48e9846f0f5e3ca4a5294a2a22333a4793821b0a2a444c518931f299e002c21794c922222564839511199d2086c98f94cf08ae53243d8801f085e16cc2d691130d5e19740248bbd17ce4444413824504e209b437d816302b2037ca728e8b28f351e45cf8b89174e2dac5ac8afd15c2524e2f6876ca8f3515c55d8ac1193a294ca4994792a2b54a45ce5479913651e2a49d46f29265454a94cb691b362e1aa8ad4792a0b1ffc46854e5882622bc20654c999d2086c98f94cf08ae444c357865d087a4ffc79494c91ca2508ca0f93f5290e412ca6cd4051741533e10d86430092527aa64c21b0c822ef43f28245081533a6889821b0c821abc28a865d087a33a4341842f254e11bc9fb95ad0f5e516c72890d52c9e3c0c55d51138436190435785150ef61ea43d991131e523c9c3f094c72946119aa63c21b0c86012422f931f293f102c600c4b518020a32889c7b30f6a1ea43bd821b0c821abc28a865d00921a0c34486d50db21c7438f8467005e2f4c01f800b0e0a4354353964f157a2aec5368c9d2a62444ca4f9611296b227458f549f858a104c0fe82710559444e3da9112a9272e7459d92a3169d522e15282a10f4d502e37586ed267e00fa9f9c16f178130ce1cf8c32a7d32efc8f0527d8b2e2aba93dca531b3512d6172824106cd086e25a80090b1a10ac217832f0436194a7f0c109286a453c014913c99bb216c8394aa7aaea2c52197c8eb0cb242fc44c8353229d086e25a842b085e39942c6800b0012012421e821b065e3decaec86eb0dda1b9cabe8f37229e00fc014812504a62a9c66e84bd097e115c3db87af03ca3d8416893f71ca251dcaaa876f195e2a145328c8b292e4f5c0fe91c901be4c0415688272bb63f8418a82d3292649466c68afa9fc34c049fb8e5128ee55543b78a651916525c57f957927e656927b0c919082640144844cddabb23cdc01586e71ef6525c21e846f2b0e179445688b3267e566ca4f9646954f1bb42c695d900123cdc0158f7b08561b9c005843d0f0a116422f87a90f6a56647f6964705d249ec58f889d2a5d0cbe10d86af096a10ac2178e6500160024024843d065e00e47b08aa71fc24fdc93e87af24a2525ca328cdd165949f621e846f0056589493e87b1292e525499093f728ca337666e90fea4fb00b401581e527d20edcb13927ca7d3525ca4a932127ee51dc93e9627064e0da49f45321a8ee4c829f4d4c729123cec5578a6128153f86215858d087a1e1422c87a908ba) (ReplayFast.packedGroup 6 0x142c35644c18b024c7c2dd91530b690d2e39d84c10e71078e545834b03c542d644b83669d9751ac76550858d0a539a7ecd1bd0bc53c0e34185b49d6717a47ec4d6f851a4c7a6a2c4e5007d1e1601692868e57196c285919f0c7f371c1b282a304a112f613d83ba869709ec1b1421b864e2a72024c21b0a2a03fc3d487af08d20024518863f19d24d64341868d0b661a3c2d685810f62007c7ee865d009210f432d872b250604240a980df06964ee4485890f28ee525c48c8827097a21dc3c28b9d15f62da45c38adf16ae17b42ac8d8d177b57cc80f4785a3622c9a25ed4770f0a2ebc57d8ba516ae0afc25e4785a92e1e121a5c0ff0f5e1ec400f821b0a2a33a434785810f523f7431f865b0e564a0c2d985ad08d20024084815301be00e401d91bf11320b4c074800b14624d64341868d263e19740248cdd177a2f9c413822904e209b4a728e8b28f24faca0b8f23069635bc55d8c9d17f723443ff91928e5703fc10d851519d216043d487af237e22647ee863f0cb611a400586830d1a4c7c2d98a310f621974024843d2c863acc8f2954b06a60d74a3b907308b2391c140882710a20abc86a945b08da23445d78ba5097b1d14aac446d955e2ac45308df71de2531222cc58d007e041432d43b596d643945cf40ff8c7e01243958bfb0e56528c31f80ff0436145422c846f08da1634a1c87b7076a196c343869314ea002c00491d30cba10f49ff84bd021200ec01c8bd3059e0954a9447dd91422c7a25ec63f01fe086c28a845908de11b42c6943927fe1cac34394a30f6e0ed432d869314ea12fc25e91d30cba10f41cf9551020a239c728819327ae22bc44c80e505a60b7c9808b2f163e2c9c590856d1142361c8888a1d117e262a395c21b0a2a03fc22c846d0b1a18fc024872b1ef649da395c72b01fe086c28a845908de4fdc236858d001212f485a91d3076a18fc32e843d24ee196c34481090076054c5e9873d2936248c5968785a8060d3a395c0ff0436145422c846f0f6e4fdc236858d216a474c1da8a310c7e1974024843d24ee196c34492ad020a00bc9ff95510d4e152401f823d0e56248ca16947c8e571a9ca3b90d51ca2516c7819487280229ac542879503da0ab4157886888b318fc0248d4517f6086c6a2868701fe1cac3ee84590c7e163421486930856196c94185e31fda1454a5187b50012042401c82cf001600ec53a87850ef610f45e98255050218b49ff908529b9430635d8b6ca10b4ffca764d458e561f74215858d01fe18fc10d8515009235147bd955a9bcb00ec6d2c1552611351610d85150c7e03fc39587dd0b1a10ac21484591a8a00243bd865d0092196c0958109005e1ab401d815317a6369449193091166104413b84149b4b526c5978b2d1b4a5834aa2889d1d1a2cd26d2d48727fe2abc5548a6d18e637ec6f78b189a8b4ab4aad4ceb9d1a2cba395c7850ef603fc31f821b0a2a012439587b305723dec48594fd0b1a2444aad48cf912e191c146472f96e215645ad472b8f0a1dec07f863f0436145432e8049087a1ed43d982b9003e53f4004858d0852196c0958105005e5544600872b0d0e528c1cf819320c622b44579507236e3fb43978b2f1fda2c94a32945f0d762af479d472f96fe2d745a58ad328be15640bb8de48e5704ac00480990d4e00bc00f865d0d5a4ab49eb950b119e4ce4aeb803f0a92152c395872f01be53941578ceb1a8a21bc438948729a935165438a85140232746ef8b67170a2ddc2f490c09803467c16f9626919f1a9c00581fd0012197404c950b1802152401f823d055a0abc59690d528e2233c5578a6d1bf60e049b4948725b63a72600d50b003e19742a5872b0e5e037c6008ceb96f23694a688b8698034354a3888cf155e2ac45368df71bf60e049b4948725b6219a467c8d108171fbc5d88b131dbe2d5207fc63f0436145432e8049087a16042d6868f0b664c7c34686830816242c48788af1232209ca0f8a3126b2300407f8009085610bc22b865b11321ee4074928302120b4c01d803902a621640708be7003a08a4138826d04de0c5c1138e4703da233c5ce8b8716d22eac5d288ab0bda444c6758df4919f46746a287432562233a6a2cb5316222cfc1c08d452109233e3a1921714d632bc64e876f2b42233cb0b519d961e2cf48c98d459a8a5612600c63f04361454a0f8a3126b2102c024890f104e1a0c346931f0b66160432e843d23ca504425d84571802041c8ce9477259a22643b4824106be0da47238b2d2806236a8cec105233a55a2a08ce47087a3f748df865b2c8651dc8e4942928222e1c5b48bab253a2e92a08ce4711725042a14cba316ce2ea494e8b84a823394478190b6a7cb0774189440b8c7e086c28a941f14624d64341868d0d1e160432e843d27ca102c004842b085e115c32d810900762f4c72890d5284646c4a6c53e58c7e086c28a941f14624d64341868d263e16cc32e8049087a479472394111ca24354a2d8f0315764f94b275411a63e50441228be6a83f086c98f85810c7e012422f840b096a041c00682e52b3147967e382df04de4792a0bc89b214a2cba889c74319f135bea2b91131add0d2e7919621155231cc4e5945706962d12a08d31f282222543b3950d05195046aa886491801444e1b88b44896b196c25a828d05ce532a674c7a90f5e11ba63bc2710fcd)))) (q (q (q (ReplayFast.packedGroup 6 0xf72a54c3b709d93f3616a8c9d139a52a47e68cf0a8fb15142a0947cadb300ec01c8858adaf09fc18a56d5923645e2b69c7550fa21a24b694efd909a3bf2b69c0fb0cad4bce2a292f2ab9b525ca988ef52951385e02d8e170cb6142c32a433f94ee32742a0803b292e209ca6c95cd2da615ac60796d52be258c4adc8ed90e9643dc3f7833eadab23443f5878903b654dab69c65b0ca604ac7088898ab9b224c44a877d0cb6194ca1a865d11aa0da418a9536a71347c43c293888c07160494386030972493c2dc8e0f22de00fc054805d012554b6ae68b08a71313a48f8952d27115b4644a877d061d3bd6a5e95bf2c621f14adc424f8eb200f427396cd0fd21f8412781b71022002c2b48ef51d521262b67c1db00193ce63a58f38a0832b94595882920815506347931f0eaa408413787e2aa6f5504a9b56cd89ce2a4ab65c90b0556161c7ec8c4b25e600fab64cb3d06e22d42b63c15702c20392b62cba1167e58c43ff88bd11a135ce345868f0b02180c25c943d2506121c6b94c6998d25ad2b61cc9d14ee234c79c8e6cad8300ac28c8d80ad7f0f6cb5ec00d2b77163cadd56bb82ae0f72b5cc50b0cb5539e45e94e6ad6f34d4823815d28695ad669a9435208d5ace3ac946b0fc645243c44bf789ce2fda83ac371117a32744e691f5068e1fac83a565d918e5972b57d6af16c535be3218d6ead631e1439555b9ab722ebab57cba116e63cd45c056ad96b62d74582856d2cb95aae5ba8b6d22262d6a9e1cb3d16022d0459993c316693f66373816102ba3f6432d56a9a92e0d3caf893e12b721fd48fa8b4926062d3a7ecc4b91fb15a9e36b868903161ceab52c3d92d473d940065107aa6a441ab50c2452d3d387e44981071c3e478ab4fc7e3112a0d9a958c029256158265b494bd2c115a7619480e704460c5ab4dc6e7120d5a661eb86ed12192a562c68a94ad2f2e1cadf8b4b13522cdab4ac0a700194c9648193250cb55a4e5378df7106a485c1438868ad233e648164cbd906a217c65e8bc0ad1f0914b3e8be700195a360388288ad171a342c088e911ca0e7431685170a1a5a26abe90469f1f3e3c24056858e865a12b43cbd50d263024474568598ba0a243b756838ada3e0ab3fc5b72cfe59424a4c94913e95a0685c85b6acff42e49df567d848a478ab3dca7511ba0b242074f8391863e0c7c6c8c31f1959e6274800cacab09ec13b8226864702344a042cd902e0b3416192fd0fce150442e42a186460e9c53a81dd0592595418782e104020a9c150840f11ba0a02770c1011dc24b02b3bc323074e1a3453a86930b5707742d555e3924235daa53d5e3294d4b5696a8d60aceb003408395d5194659ce1e89671879e00fa5fbca9317ed4eae2c0810705ce4eaa522d305263d1a060138a450d0159be12681baacdb04b409783109d633ac48b7561b9596586c566566b8d0a158439a5669829e2de2b33c14f170d59960f281af035657ca5fcc2e517f1598e1728364acc32f843ba502782ca409ab2fc2a306c1597616a898aacb7012428d4d818ca6360432b5659a6720f3c2095657800e0252b2ac32303ba089ab29cd951aaf0b9c44c4be185aa07145f08d57142959462c085b49d7722fc75d564b94ea19043219647873e0914aa8889506c953a65ae86bb16c109965b3883b11e60994a745643a6724c8aa71d4e309a94eae04193aa97c3112c6578c7b17c130662d185a100f23062b08c39903ba0b7c1875231837a48c29c4c00b0eca4e22b04cb3313522d1a95ec4e3227d44461739111257a00faaf9d2c109c61f9aaeec135062d4b0616f92c1005d576e44986452aa157562c3810705ce444465183672ba31ba4125803e9ecb1d9c1728f64ab9344fc75c84e3267156ee17391109087210c23f879297ef4c7c5fb52878eca13a494355a9802a085a9f1c2df233e4c8a775d3231dd64f8aad3c62d11d5569640583831d9d2a563b28a94ab3b07cc4229216ab3729d40a1520389c6146a781c389240518462c086111e0503fe21e8da701fd48de137923690131134404876ea09729f4812c1750e2d215e294902484cb22fc4798abb14ee327455e8a612096478442b89df188a13fc13281210a4e3fee7fd9024ab2f565444b9152ab2b32bc64e9210ab0f04940c7515394ee327471b91531889561659f883b168155d62ac8b6aaae30224823556997363ffc433555bac122c02aacc03b0db2394aaaaca7b157d553e33e867b129554be3ac84e9282e47c4a96c65b02561d529c2c371270954ae30c8bb689171e0c245552981160c5aa8ac74d0f252ede2c08bb68973178c25c85dc985b1fac6164fb1a98a4c7c7d852b18b024ac2a76cc0f1be20032958c0912561539e1bb82d5068d20fe0f9883ea9c7282c7ca54d98f0203faa67c2bf1905532eaf688b71659531e6fb8e72a98b4c7c69a54bda8f22da2a57c56d163d527e27691d0a9273b546fe547d88760032a3ccb5b0ce62d82a2fc35909ca196a6eecddd11c9468e1cf8a74880331cca5784012346553a61ac2e506ce0ab461a51e385ce478aa14d23503c229d2a0fc58d282f13a421d87e1282315145e95403a27e09340dd84e70fc60aa442e54019a1e23d2958d31f0b751cae16f81070e563092943c487087546762c686550ca6040426f802ea2a719742638652a223041c612828d06c2196c98f9085026e) (ReplayFast.packedGroup 6 0x1fbca23889d239e05b459d544796e2511c5b64e6d9fda525c5b38b77170a2d5473695b9173622742b6847b2a223ffc5578ab3144234045298d790b961c5c033809d02d20374b724ed9965a3b642c394a101d61ed43d98b2f28ca521ca548da9255a11c459587ef1b7629bc5368abf150e3a3cb7654a9963a2cac58f91cf16491b2636487929db32cb4a50949701d61ecc59794b5163a4ffc76c8b18a1fb2a1cb754ed9a90e4b6c5908b2b0e961f145358a6f193a29dc55f8ed921fa1f22968d3ff27ea2e1444592d0a94303aca6c94a929422cb2a54c7590b0e52a2a50c0eb29422cbca3294d9269a1d54409908523e21fac3ac94b5163220c43d99591255e5aa658d94ed2bef0c9c92bc2e124ad56461968621011606249e654a181d62cbca5a94a0aa5f02c403254a18f663c8c4188fed29b24d343f58b1d294257dc59b54a18fd620c4a3292af0eb25364a5094a9aa5e3c94a7654a18ad6225c245832716963a346828b4ea69b1d643c4941f2163076ca7640eb965a03ac7ec826784ce2c9a7ecc58721621edc61fd707115a242c97989071fb249bc61f50b18b0e1ee430684b90bb63ac49788489090e498c44c8919115e1f7c3b394a924291f7ea608a9c8fb7053ca8742d196f6086e2258b6a81571ee42c3860d0bb6121c2448eb1097250e4792889925e202ac0fe94c10fb61f7c10d83df055a0b4413a8277062903ae0758b2c8d0315b4455844b0bd2444c94e8a6b1006200434040eb81d642c440e8049269a5284593534d9ef6245c48396d924d2312cb81853b0a824d3419588b5250e315cb53802f1b020b243968416a69b1ee49ae861d2699528685895910f6e053c9fb8b7b16d6112ca505591a16203ac3dc92f5029e51a297ac61d1a8d42c659380eb27ee42c43db8267122e241c413884f109a47248e287ff25ea564459b95aba53e2ccaac8cb1d0ffe28ec2258c23253a2ac48fa8b4aa5eb1ffc59a8b492d56373c8fa51c5adaa00fa756c7ff029e2dec5b58ead16b142c607593f70f7218741338f7b122e351c4838827109e0f740ab834b0e7a19742a58b19117a1ffc6fad2f511a1255645e8aed270a2d223bbd5ab1689099e0a78b2e83832e745c385e70ada22ac3a18b69089611ec2ac8cd71bea38f435c86bd13fe27f46578c6318be1dbc8898267216103ae59693f72e36525ca3b80eb16822cdc59a943b167a2cecaf8882904b622ac2f388d10d7a2abc5598d0114a6172409f871081d75c6c07587b703822d8c5b98ba3239e2e5a0e0c0eb0f6e3fb41959591165e5c6ca3b8e5127ee2554a3988ab0eee202461e81c092ab246448391c9104e07060e0947310122e6c6c38b609013471458e41c196ee2d6c6c38b6c81d72c9cac88b2f2e3651dc728949727ee03acb548aaf15622acc55a8a6114a624fc8e48b1b163e5a4c1b8880882db2bcc5a78c3d270903aea3b8e5127ee2464485935d120e0ef441391c9163e2c945908673252646c446882dd088a11345578aa916562b945648a6104b602840e086bd02da03ac4aa571bab224fdcb8d87b72e3a2cd45998b3d0896573ab8ecfed06564fdc597971d16c62dcc5cb93e1170211ec2b6855911562fcc8c98aaf156628845008d0114a6169425885cb0e2e019c007809d017205a406e8ad8ae3b3fb419593f717e651cc3bb8b1b0ffe47d45578a6114762c72a39cb7f16ba2db43ff91c49d5b51cc51d477791562dc45ad8b490ab21ffc23d91f5155e2ac45308a0114da37dc86e84b10eee359c0de800f1d595c6e58c8b27117a56449fb8743165e47245f98b1f0ffe2c6c1b891f52de62abc5598ab514c2294c49f880990122c84638c74314c21dbc222856d131a0b7416d8ae5164a070449582bf0bce459c0ba8c7107dd2fce48c890b120e0f541eb8bf2ae333fb40a78b6316e62e5c9f090a5178e2e02768cba3172e4f845c08ed123f1426e047832d0c36426ab8bc6052e0d3206640820eae2b188468957138d120262a7ad71129ea2db2b88c5e90be22b42918c18d0c4203948db8161082133662258cd905a6262c52e8a1d18be48c42d34cd988960c441878067037a3362b87c1a9001951e65a3947929d24a8a682c8a708f634120d3c1a715dd5c1e2c397070bb9565e0bb80c49b0f33e4acb8a6a84cb229ca7482648d0331ec3408d86ae1b2abc767570b801202b2340c6810b4d5c263058587196a5c1e2ed91bd25e120ee5c4883b17095c165bb883b16f55c0e01d802b0d0a136c6c056ff94da5bfab80c96314de5bfe67c8b1cadfb16043468e82a5e7241c979890aadf7206434888e48d03047c3405699adb25a62979d2f324d14bc632992f10cb55be61b88d8d1d32235a7e2c74f1f89191653a8645102e55fab7bc5a52d1b01e4b4656f598822a0a949c67325255bce15b883523215bc640d81d90f115bbe53a88dd03c21e22b76cb3f168220a4b75cae71b1a2cc2b74c54109d955be005956f1a895b9e64f88eb0f1209ec1d856e5973605dc56e4ff392261a1c7f996d92dca163c6bb890b229e5b9c93456e59fe61a1c48996e4adcf150432b56e58ca61504934890aadc72e048d594d390522e0a943c03b29a5319e01d800909ca042432d40ab89724a1c055803e850b0fac1f68285027a319a943d28700195b865928b1f15fe353456456dfab4e138c3f056dd961e1d0c58856dbaaba)) (q (ReplayFast.packedGroup 6 0x1ffcabc8b19117a2ae457f91072a6a2abc53080ff1b5a16e45748067251a420255cd5791c420c6457f83771c9a2b92308c6830c2212ec63c8c9102a631a22bbcb2d164e35ac92287b901d6391c8e48b21163222f4abc87ff0e8638e455c9107155e2ac4536898d2d2615dc2bc8d5122262c726a8caaf14c2437455489cb104e20a4483890f115e0ef475594e7038a07347dc4ab99c72246491c83311216241c00e83d7104e31a48a1865d263e2ae41648aaf082e29b46a896549d572abc53090dd037a2ac46fb8a6d140222ac3ff8743161a2c142f685591ace11ec25882af0f32003c75552459ad603ac7238267174a2da45d98b870e8611ec6698a6b237232bc5ce80ff049d38e62c08683049e31a47ee90be9ad703ac0848d6b0b0e30fc3db84b90c1a176c9318919165a2c9c57f8e4716321ffc8838aaf14c238e261fc587187d35ae0758e471ad62cb45938b192af22c7c3ff87430f6e472445e8b210ada262c52e8aff1c7336b45724d6b821203ac72386271ad62e945bc8b69170e070437f89171afa1a026b5cb27239204240758e471ad61ffc9228b37166a2ccc22595cf1c724a72922d285163d38e641392449ad7472408480eb1c8e246448388270ffe35ac59b95ab166935ae0758e470212246448388270ffe242c1eb83d5239255e445e92f3238a150429d96a71b0219749c48e3916122d741bb8d6b147538e645e87430ada4a6c4c68e3916094e2645e8b072d560ddc5358c9d11b14bce723874317e6100ca39856d131a28545578a6b2b994a7e455929ea50b1ffc3a19107117a2abc5548a6114765ab23edc7db2a1e4c840a793e0a42b1d0c0a78b7b16d644b45cf50b78b0e195432991bd2a0d3f669858b0e8fb751dca8793211c661f6c5588b63172e531c5d14ea590622eca708c831174d361e01d95a293e3248c207433f8a322092132c2c5055904269138b2e81d703ac2c0810929b209944f8826502125364075931f03c2408419f88af064e42c219fc0eb263e0424a6c81e12042525c3d997170b021bdc958833f011200343ad8c670f12126c3f589bb098e2cac8e4874b1e7220a453c8c4dadfe2c82132c0eb0212536412792b10f665c5c1328c4d064e56f2626c10901d6536495887b32e2e099412794971cda51942c086f7189a55c42da90470caa194cb5b88ad0c363a94263800d0eb62264181830508221e24597945716561fac55d8a771e713136075858102121bdca6c92b10f665c5c132824f292e39b4596868b263e078419f80890b5e22d44928c57001a5b44633878909361fac4dd84c7189a3ce453b90b6989b2ec45b38b851b9a2e6a37bc75d0ded0cfe0f093b5260a1e22132d4d90eaa4d32084c0eb0b020cfc3db832b04ca361c08489f18b6a5adc456890a821303ac19f82650f6e0cac6c389f128ee525c62692b122363f642c0868b263e077470890b1115a2edc00e90fd001a319c24d8109112a10ec2638b27242a2ebca9893c91e714856728889b2d8642da084c58121fa2264ac984392caa196c1008039021143f61708f1b113206d4b2a4e119c42315c2d783169b0f160487e49f18b023c941958fd90f6e4ac462689f10019099619f832b0f6e03aca328e11292e2074024824f2e2e3944313940527ea508c90a948704ca361cb33521596d62e247368d869c230cac3db85811c2243f67ee95630092194c22d88250b664c12708c7b72e2e0cac2c092b113e24a14626d57105c602249f2931e93e32a54633849a867f03ac2c085930c4e1ee424f8617067e3f648e489f1103a0124958824f2a5616d42dc801b0cba1a2c0448ed9189a0da4708800d242a42c648589071df74a1c9344e1198ce159426291e90862226432d87ab1c225b644874c4da8ee3944a4b8b2d11ae2abc5588a6d1bee29ec5928b2b164e46c46dd8f391052407420e8527089e313426a4ed9864e38824f8c5811e4a27c4024846108ae209413f827d1b6600324f8c5811e4a185c2da85b90cba022400683f9152a243c238882713e22cb45938cd10ffe3b6453688bd21f93b6644d847799a2373ca82433f81d60cfc76c832708ed3b66913946888ef03ac2c087b90c2e0cfc40e80490b7202242da868b2a56006c12792b128ee3944a3288b5124a315c78d800d18ce159426284710862196c75287ab29ca0abc73684770f2539b6a43882917610cfe3dc8581067e01242308457104a09fc13e8db325090cfe3dc86172a5616042dc80890b6a4c7c1278f25001a1d9479083f909d2507c17f83030cb609e445a8ea5081a2492127c5810d06184c2da40eb965a3b6407587b329b2093c19f816d1ef6245c48392692db214ec2a092872e065a9c1938d4718ae00bc6c096d103c21cb477d8788867f5c1c45692f282db1ed43d9833f123222bc0b6433f8f6647244838403113a242c934833f216d100e5bb944716b5093e76c80eb0f6653643ac824f2e123dec48b8907109e213424d8a951cda0f74b6984030f12163cb674e6d87ce275cb54424f81d61d6412785872712100a127ced901d6093c426882729b21ecc58f8b19164a39b458e424f920e22bc1274e6d89362a5445e889d0eb215643398df50fd642c43c4424f8eb21ecca6c890f049e5acc24d848b152a225c201416da92e007c0b68b85115639b20b6c8290fde05b45ad8b3315d62d1c44e938482db) (ReplayFast.packedGroup 6 0x4bc72986570a6a1cea787c0eb009634843da87b329b239fc2c39707115a183c83180ab1d060da453a827b2042519457f8b2f2406521c7878b3ea4072cbc57f94651cda2c64787cf751d1e22945618b71127e574a73fcd210f6a1ecc9ff8f0f1cfe2dd458888a51f7139fea6e8fed106239fc59b8ae716662cec598847b0d76156415f909d150621ba73fcfed1eea480c73f8b09114a2db273fc879118637b423d86bb1cfe0f0c5a7520396b622945824f0f8f663fb469094d91cb62cbc594948729364ffc968874b189a2af479d8e8f294d396e407934c869702acb7788e12da102ae83196fb0c59012e07580ab009624743438d7711ca09fc6608e7507622084094812f0cae1cec273834b0ac533066bb86871ef2323c61c85132bd23602025c0ab01d6012c72d87b7216e5c1c32e8a750bca22cc456860f003a3c3c66091c49e1f29d434894a3191e0b2413e967b044e105ca2c81571985396ea3280ab0b57396c2d594f899232c5c5b58afd19762b82025c0ab01d6012c3db8b29164e480c648404ba8ca02ac0758fa50b563ee478792d3009547165a88b3d161e2e9c5b98b9715b241ee1e185529983330483d8b3f16ea2c445cc8adb16a657bc2a94cc1962e2dac5bd8b59173e2b84225855900ee05dc660507b914e20c458f907b16762d845868ad7169e01dc6f78c15208541ee00e907b16662c14b038acf0aa62d1a83dc831114e1d0c225911d0fd6239cb2a81ed1d2229ac5378c7b157e168caad80772c3535cea51891f20921fac7289487223933c63a185ab1fda20c46788fcd0d0235cc8e2907b10062004225855924aa2cdc4618def157a2aec53096609ae72c246b98b04a4071d0c2d593ff2946247c82487eb2936514473691c5168a2e245b5904505aa180a8e2d1c51f991a065b0868116fd47163a1907b0896447494e8b7ea0f72ccc5ae94e92d053f365ad8b6d16e246e4b554fb99eea2cfa7d2cb3d161e2e9c72e806c9e1f16aca4d8f0f168a2c5c57e904517620b542824f0f98d23dd4afa8b3715ce2ceca0483aa925b24b42d04eb78b561d0c7ba8c69166a2b9c599928f16762b2c2258cbb111e38fa72dcb3d161e2e9c72e802094872c5c5b58afd208a290a2d5c8a311422c1a055c0eb1d5602ac3db85ab16520a8672d80d7054102ae0558b289d5724743438d7711ca18b428685132bd25b02150cc912809035e19594a3123e337cb3b82a114ea344c06b93049cb7519496a92d3123a3fb46488b3d16c62e9c8528b731702230c7d24c91a8ca2cbc4188e5b166e2ccc6488b3a9cb720c47f68e8f157a29b4b558b1d1402112c78745ab86561edc07590b72e0e1a443498a750c1e18b42d54e3996d62dec88e8b9e9ae71aec66b4d51a406569a678c831168e2d2c5a78c91a372444a25cd45d1b0102ae07587b901561f74648804b0b0e12e430692f10bb610c429e84ed00561a4494186549923247430e8d772cd618b23eed4a3123e0c9c7bc83a719be29d49ae822d84fa4c14116830e815703ac05592d525a62474025cb19164a012c2bbc7dd164d012e58d8ae500962cbc590846390621aec255404b964e2c849ff880310021d0c5978b1f118620c47468def0d7615b42f392211c122af456081f108fa34044c68a5320b6012c8b38bde845b015c04a416d96ea2eacb1892b881d72ca459680eb2af215dca6c816d049e1ecc6488c3f0f6a118ca4b8c8119e22cac11687ef10525212678c581187e2464b4c890b120e5ad41de882724d219742a0865b01d22c6444f91c906ee33c44e789d514da2ad4b074c81961a2c14a2194451625118e2bb8c9101d653640b685810f6a1d6444c8aff08c63544456890b19022c626a8c5810b6a16e498f8057204207641744c81877a5adc32e8dd3144b590455a44638b02246448596b707aa0f5c3478462845b30fc127822d113e0ddc5128aeb15de2be49f787c4944b0ddc16a889f0b0230fc51283bd121622b42da85b90cba019cb0b8aaf138629b417b831b1bf5289644f8fcd13c629ac49c8dfa845b2c14584916108f629a46a8416d965a15dc3d98c91187e03ac3da816d239255e47bd8917120e0aac413950b045a525c85888592db2069c4eb85410a765a9c6c0865d15fe2c845128377163128966b58b1f144a3204567422da9b22c643da8f7b122e241c4268aff0eb20aac3d991c507ba5b4c0ab8789261206f454586210fce138c2b1873b0cba2b941168d6b863e2b22308cd6b15dd069e0d38aeb15de184457c4d6b96964ea45c24c818ada320423d927515b9255675b89549aa32c045718b13270e2c0a0b6cb2d0aee1ecc6488c3f01d655e4a8587b502da2bfc58c8377187e3fb45f98b25163e19cc6e98aaf15662ad451089c314a624fc58e85590e2e05a4572820f1592007c6a888af115a039c0338d791641354648583bd2c7d349615f8b9d15be4e8c6928a90992315dc3da94d901d63244127963c992303ac2bb87b528ca546a634cb01221a2c5a55cc9230c4206341999309007646da308c74b0c0741ec67c457781d635ac2c085770c0a314c9ac8611187e498cabc87b728724afc24389190b6a16e46b994c115fe4c7c0338767165a180c58c823f0fd648fc72d928d15d118466b580eb1c8e2ae43db86111eed2ae66b597170aef2cb459380eb0aee1edc6b586112a46185c2c08e470e86))) (q (q (ReplayFast.packedGroup 6 0x578644f95f8a92b4354a4a4f519ea258321a7cf51069d38761ed8e1ca1eb17a487a53e7913e4f9a012c8a900490a463098290978f17cc5e355638bce558a23ac8c308e952b68c2967aa86f22e4a5652338a8248ca652c3cf194918fe16f863ea79b1d8ca1b5333849a4cca9bbc13526ed4d9e3d993cc91c7238c9b34e4991423922989c02d262545ae33a916a8993228c2644d3b914634ea8b4c5e722d1166616f859880470bac011551b914e546a962c8a9258915f6452857ca53f228494f55418eb25502421c8a9108550b61e7942cab4b226cad24db9915636e2889c8ab22253c0e44f8f029f1322847c451e5805a47929a9c5b32c7540ce3b09032a22b227488a50498bee4122998c8e326a533e64558cf8a58722e499846078afe181a857c8bb215d02fe2fa80bea52f2274961523f8cbe4a5a89dc2d5247d3ac6454913a929b0ce44a64615912e3ac2191c61506453aee4538eba9e6b17a479a55cf909e5a92ae6c6e32da939b63c58e6c9ccb1d94732548da91a30921fcc3f923e1513645e944caaa70594aa9534f85c24d3a954c91b2551173613f85ccab8315bc9cf531d8afe4afa8a3c5ed263910162029146a7cb1b4c9f255bd8eba5bc2ad5c68d2ca1215e27a8856ab47224cae0536f85c24dbaac3c3532bc151be477946e82a7054caf34e8991de3a228c0c1532301461613f9184937b0b544528673117a26f46e94a8195021142ab1c8a500f219d481f555b8d7a54ae0b78710852720d41498794aa4720cc5e0551b878a211447d52c58d763aea2a6c8310e8644744018559114e230c47a8be1157e2b045818ac71bee294c0bb886f0e2e1c542a682b714fa4b125f0c8310e8644744008803114e230c47a8abd157629845f08c5eaa33581c5b08b47160a154c5674cf1a98e53247f6883119e22dcc8528b63161e15b46f68b3d110a3e0aa6bd30127fe33ac58f8b2110623a3c561893f1582294c55e8abf29ae2c6c5928d010ada230c35d905b22d219d42e3847d159205dc8a5809f164e22843a1898d05b618f449782b72d26253c13483eea9bf2e845ba881f97322ea4a348b6488eb0f0c6f7847529bd0ed69ff8b89175a2ec45ac8b9f16d620a43a5847b0f8a156438286c914da1ae435e8a87076a0afc15b881ea9ff143441054d79d1e2b045298b250d761c4456481771635531e5c18cf117015266a4c8b7aa96b2d3c5aa9469168d52a658c9465294f3dd4a538afe8a6b1a1c7558d7711ca09fc6608e750a6a0ec2a53c8a5163d52865708b170aa62d62a4ccba717122eb45cf90450f562daa7e6cb7516f65c147e68b729f4b3c5c58d4eb79f4a3adc7dc4c9199222e9aa42d4652a3151a63f6911c8d031a04584545997462d9c6cb8af8a06b2c7c57f8b25206a2b22a2bcbb329ae53fa512cb19144a441a6aed0a12c2d31f63d98c7c8af315e46ae508ba10e19cc2f386bb21165a42a22c5590b9d3bce3118ef2a8731cecac38656a8672b1c56e93a91589046e1e1811aa81338c415e8e22a80b1d2c5955149ab5a45243f353f5a50e243a9f7c15703294f962c393c98c161774956891724c5046e1b882d502354f0e0a79044a44305540c75049863e09aa810cb73160e2ab45764ff39756183c31181c09eef2e745cb8b99029e2e7a71ec32706623dda633d12d111638b261fcbb3170e4facb41478facd22dca08dc31d00ee1e3c08d4c2f8ada434c4e8cf8d157524b602a8127012912e6169888f185e0c42075ccd51ae1012e075804b0b021efc34688ad0b6e34d42da812700922f54b1d404b81d6012c25c892d12225bec831890b1c763a0c472858d101e327cb749269025250ca496c4b9009603ac488906313a2536453a827b204242c2340cb3716da2dfc5a5855315a512e6075804b1222488425c86871aee44dc13f8cc107623fcc09493e489734884075804b1c76244448582ab104e23343138c670f6e30fc25c90b107ba05749f2865d125a2ca472e8b271fda2c7c340949916421eac58e492d9fda2c445838b0f16122c14586856d0f5711ec2ac8e3c8973319c02587b7187e3fb491080eb1222242c71d882729460cc482483d72af247243f588b51ca249a4312854109725b0432e8a7511c64a3c12b82c904fa1eac20b865b01b615ac11381ed253639749e18b3f16ea2e845b28ba90896231c49653c38f2a29ac9e18a15118e2e8c5bb8a4716cd4a6e5888b07161e2c2494d8b0498cf4884075804b1c76244448582ab077a1ee4633957921620f740ae93e50d2640541b493c915fe188c58c8b1b1e2e39749d18aed15e6154c56253c981d6012c63389112162242c71d82ab07ba05749e493e5922238ec47287d10cad4f26075804b122222d418c922118ce242c85883bd0d2640541b48aff2af2397458d8ae527470afc593938983964d6a9c3c8b309894bce5c08b0916962bbc9d38b84a5a32c3c3f68b12a51f36bc922528595c636345814c678f72012c0758911121638eca518d2b1ef241241eb92690a8214ec25c8a7511c609e494288b30666006c2628d230b1a319a942c8b5082e188c0c85255916a037431252458012163cb74865aa443012c075891125aa488406b90b0a44303ac025891125aa1f7485844b99222242c4728e870971480e3488a750c5a3c3e13e88e6809703ac0258f0f123a1a1c6bb96fb11ca203c64f85358252) (ReplayFast.packedGroup 6 0x270c2be8ad29b0b1fac461949b16b2203c5d391210f6e2bf26b9cb1f114a0b5450a8abb165e33ac41888fc8ae3012c06d8b2d117a0bac36b86af163e542c9ff85711ae627445c087b529e527469ff856d13a2586ca814d738f6e1ecc0368ba693a30b542b68d9308f6586c5b54571917a0b549e1898b1552567a227cb590afa2b8206dc04b01b62ca4446887f110a1abc3a18571089e31f44e88b37166a2cec5a295f11f0a3faa4e8c87f0ae221dc3a182eb1eea1abc3db87b513a133c64458885176637b45b449d19fda2e949f096af06ee3b54b10444f963215c43a1887f10ee0bac7ba844f0f6a2e02227c57105d621dc43f8f750e86189c22788cd0f6e1ed46788ba6889f0bac43b887f1eea221444589d10d5e1edc7f68ceb089e2e7c6f68b60889f1d0c4458885089e2ecc6828b6893a32cd45a48b6d16e22dec7ba83c30f6e34145ad45718e961abc37586ed0ae2246461789d118fb34849698e50987f173c5a04c2f8b9e2e124e8c91913261d2c01f83d51212213c72895b917362f1c3d98b66932750fc2e7cf81007d15c637686eb0ae224443a58741007e41c45958573901e213ca3589088ae32c7c3578b1916422cb43a18b25089f222c43f8877110a0bac2f386732c2e173c5578a211a0227dc2e340db9652012c35782eb13a2036c9ff844f166e2e245b68b7f118620c445288f31f062af455d8abf0ae615c45308a6d193a37dca968b871a42528c5c087eb1ae63a446698867245214847c7444f889e2c622bccb3b0bce2d0caf88c7d0eed113e58f80db0d5e15b445293ff089e4b4c7368f83165d113e2b688a5089e30bcb0d8b9e889f3a9461f40dba392246437686eb0d5e113c45280db166e2cec01f85e707aa242414f884f0af20ccc20a81690b2a34847108b3d0c46335c599459596822ceca4b8b432be21fbc4c988d08af324641ea8909109e0bac56585791b5e3de40c8457996822294a4b8b432be21fbc6c78cd511a1036e37586ed089e229448c86af05d60b542bc80b50666453c01f83d5121248f414f884f082a103c5c28169030e0da446385951a42528c64783a91c4241543f591850a1a188c06d962516ba1ee42258227094a07a42b58d848b2b2e144638b7f114a2e1cadf87ef11b226f47be8e59155e16543d98a610ede2e028a7c333114a15b48a78d211c42188c3dc803f0666388431185e529461fac9698d2112320bac1ea8daf058e242406d8827247a089c70481bd08f62d9c5b1965d14ba31728a7c56d05aa229448c914f173a00fc1bb88bd07aa262c4848aa9109e3b6c5cd514f8ada0ccc48c85e7185e499471089090c46209c704847b16d13e061ea926a8af3246437686eb0d5e0bac2bc8f791eb600fc6d7d4a325a6348448c83d512120a7c20a84130662323c1d4918503d61434ad18a5f8cb236bc8a74579a6020b54452891927462dfc5c395bf007e2b4c1bb83d500ee374c7be8909155e05a414f89c31f021052227c919166a00fc16a83d51212209c91e829f109e113c69094a31ef239745b987eb0af206441998e210c46036cb5587b9044e29ac0de8a5e8af31054209831906620da47268aec889f2ddc46382d516e22db4175950b16f20ddc62184030fde511ca888235155e2ac4530898d14f615e479c89ef089e1dbc3d98b72a7472c945968c2f8ada26f24e8d1c91632012c58f88a52c821abc1758627274630bc7ba87b713a22e2473f94c693a322942b689d1173e2dac66b8e7f174d27464e89058a747012c58f96410d5e1bac37693a3164159a64149468a7472c6c9d1856d165a24443d98fed163a11ec704882710522424595880f07ba1d64a3556619e6a34045278a2f140637dc23d8559178e197433888e509621c543f594091acd4e8e4528b2d1222598416a803f164e2b949d19121077a1fb4484884f165559863db8b252ca32c9c66b8b1cac9f0c74564564d90522dda617c8a516ae2e1c6178bb2ac8f26fc5148f34ac832c6458f8b210ada26f4592563d8e2a36f48fa4d1d919a56fc5c492a3169533066608d1c8c3f187c0c18738933322944a5894f124e266403882f705f60c6c0e8563b914a01e433a85a4ac3720c47c14f89914a3e240e68bef14fa01e42d241cd9006073462e4d7b914a35ea9d1c36b2745202e44d880a87f716041fd5421aa0650828cdd0872335583645e96f8a8db23bca364ff78bce3fda77fc7ed1dfd1eae2b687aa8edb17e43b64291923a0a42471c8e31d91567640b9646a77b229cace5033892240ca88ac5e72229170e45285c28c0f0ca430350af8ade42ba732c4e91cc917368c285cc926f4ef449b4d1f908e5a6c3af912f199a241c378960c9243248468f560f908e245c48386d70ebe1b8448481652c1b330c3d3803f05461fa4a35850d259d581e2f396909f0b22947c253a386364e8a7f8c8c51fe130fe4528c3e9aab391cb264c19914a3062399d4350e65096e44e825a9017202c6aa411b913e046aafcc8a32d090fee1fd85b4a52b301c94a55e99e7e57aa25bc609096d4a4e1938afea33722f48cd49e78bda279a301c8ab0c05444644e92929dc33b840174e89820e4442200ce89080151b69ff946c9fef15b47fb4ded915237b277fc8bf1dfd12e643d84b88f5717cc3d54c818f16320281fc8a5207d34162f68d04abcf23bcb27529d91564a729c2c8bd2709)) (q (ReplayFast.packedGroup 6 0x313c79c47dd8ffe57e23c7c785067d173e1738eef051a49c4032459591ee23cc1de88271ec915e63b291fa8ae700e408286550cb6142c78387850d5a0d9409a8e890ae613b400582508ae713a4126800c8213012c36b8b2901ae0422255d6671701099e3c78b7a80332c6400c8b2900961abc13386d7163e2c849ff9059157a340479a84638f662c72133c04b0dae2cba00ccb2915fe012c36b93ff0d5e2c7c1338687123a23944748d610fd63a1c316949b0a2e144c5979487164233ac47e8abd1a023cd46758b1b164e2c7470084ab0c3a11c4572801909510a8645e88c31765099e02586d7021107b63f68829184629ecb49905f03d9082659482a101b6082463e8b2d01b60a8410485730af2222c442826716422c7c592804b0d5e179c3d984628af31d2c3a18c7d00961bac3768919132615e4932844f175d15e676c804b0dd61bb448c8c2f0bca1abc59387b3164a19cc2e78e708ae7082463e804b0d5e2c445848b07161a5b7458a8673178e1ecc582444fa4d600fa104cb2900961abc22780d7041215cc59b8579166915ce06b8b2d1642082402586af04ce2c7c2b688bd0f663fb4231d4211bda2c72104c0d7064e012c3578ed90dd61bb448c85e508c6082461f803f16861eec1ea889d0b2a24240b4897081af348406b87dc84133b642318b2104121ecc5968b250ce62662104d3f7164a2cb45938673117a22ac2f287ff101223443118aaf15660824564446392323b64193803f16f20f54484884f053e100c20a840f0c464dfa227c3e700961abc5808b09160e2c34455856d089e2c5c461883111e62af455d8ac1193a294c2318d21299255e450a44639a022c1c2f3950b162a422c33992b4889f012c5808b0911562c1c58685e70ada1abc37586ed1232499401f8909109e2c4c8b188c72af2113c7bc8daf03224a4c3118e20889f2c1ca858b15131619cc5548dde85432ca458c82a10e86036c2b9844f1cfe2c9a227c04b1e521d0c445887f10ee22143578b1f08c6113c67587f7169e2d645ab8d050f6651e23fbc87710fe1d2c446874119d61fdc5cf8b9b173a434c83a8aba8ae7012c35786eb0dda15cc64d891125aa02ac7284c9b80961abc5908b1f16362c943fbcb2d0e9b179c3a7874d0e8621fc43b888506e219cc46a8aaf156628846808a53222a35e479a902d0e1e010c7e48f9e8ae71d2c3a08b09160e2c3458196dd162600fc14187f7162a24442b947f78bce1d3c445887f10ee22141b8867311aa2abc5598a211a02294c6bc902d0b8e556c021863c88c734745c3444f974a2e9c5a88b970ce64a8a150cb2916322c8459280db163e1fdc2278e7f0542036c0258b1f0fee2bfc2278ceb1e524ffc7938b2716362b946b98c9b065a118c3f58d85112a1d9c3b28a9d1b270204006446388c62cba6c2d4a52dbd35ce5978eff16550a8606d8b1f0fee113c73f80db163e1fdc57f844f0f6e0a8264dd4d7165d1fde02586af089e24445908b2523922bfc96a80ab19362c6c3fb88a1164d1fde5958b2715ca1fb441488c70bce15b47048d8d08fa2a1c5468a61131a294c3fb877105ba459c8994c9b8f6e5942227c04b0d5e113a638cc7b193a28546ea84b893a3179c339856d113a22f44d48aaf15662884680898d14a644546bc870b05ba0b6c8b38711124e05dc4b2807a889f2cb444e844f13a22dfcadf8b5d2d2e36f46ce49d1964a58b44cccbc71639113e3db962b164222f444e91c90f662c9c58d87ff2a0a0dc48d88aaf15662ad4b79844d14a624fc63841eda3561fdc26a40db8096036c0f6844f1631210e343891d101e239241dc3811e1a48146fe904d0a062662227c6d70d5e2ca443b8b1f165e113c421883a8e530634199872890874ffc3da806c90771d0c445888517022d8c2f48dec889f4ffc22747298c4246da23ccba7101e2ec2227c7b700d9108e39491b683db012c06d86d727fe1abc0f68b7517062cfc5d688a50ada0b544618f8d13162aec52e84231246113c5d586871a424b4ca5195e317422ea46478d4b0a2627445b2444f96ea2e0c2b693ff167e0ddc4528bad11860b544c58aa91f1a2aec8d38f832c423c0c82688f70a063782211d0d316a507b602580db0dae4ffc36a86d90d5e07b459b943b166a2d1401f84231246113c3438d2125a6528caf18b3d2b0a1fac647929f0a262744599444fa8de2cd4452943b089d108e1418b45166a0bac59884790d0e247447288e904fe0ec4086812f08462ccc79a8a2f14de15c64188cf888471fac48e88a5168a0bac30e873f0a9620c4211949b101e2cf44338a87150629845368c730ede07344218eb120d911e6a3788a5089f0bac418842391e62af4abc898c83db012c06d86d727fe1b5436c86af0c4e0b542b88687123a239447487eb089e34849698c8f1cba526c35384f10a262c7c4e881ed17122d745c0883b170a352c2258e4914ba1294211847918e6310447e94e32dc507b62b6898f12c6285473689b914de29ec55d8f3516ce2dac01f8b630a0a311c47e8e9115d608a41de81ed1f45274630e873f080e22d2227c91d0d0e2394474827f06d20b549ff82eb1cea0ec40978133163e35cc2b1873f0c42326c4e888c316d6591c2274c9b85aa2e245a58ad3106215f464d8d3893a322944e84d73963e229416a8d851ae641142b68b4b106234e40368abd1de6) (q (ReplayFast.packedGroup 6 0xfca01bc8a511561dac05a8ae5165e0c6c6c682bf0d764b1475888f32a3645a4437916b1112154401b895714fe20348618d09083d24c65978e351659028e2ac80a2842b2cbc2f388ab0d7649748ed40a3a2b621ba00bcb1b15fe2c9458f89971a02000468e8c3f0ed6005c2b688ab0bce2884452963b14da24c44d38ae501460c6c15f8fdf0ce2085420f8be90b4d24c6455847d2a29107e4a1894b002a071c10b421594da270c455876b083e11444d889f505b2430c01340a394da22ac5728fdf057e0c6c2b68d010bce288445289a70ed6168483e841f14fa249c498816f128625d400a80a3042a296c8054017915634042f38a2114da25ec03b831d02ee363c05f85c3018a19c404f841f002e3cd460586bb15f9005e00b8fdf1f3d347658f89971a0230fc67ec7b7163930fe79a89498d762cba00bc017129211424cbc99715fd2a0623d8f2c94fb249c4f78f9f1502155c6f18a8c932f08240008703165a000458f8b25144219cc88a8d71132d26c63b58f9f1fbe2b9220fc8ab08fa107c3c949978bce288483e87b30ada34042f38a6d2b8e2c7435e8cf91d3e10fc7e248cb94425b82436c7b50001215e37683db12151c36887870c901319e433b915a8fbb21a470183f28f971d643fb8efd187d1c3663e803e8e072444831859fadf6301a299c8050aae19dc43384d59d3244d215ecc31007e1bb4485400195fe000459342b7927e0fc2000c001163500d65278a8710de0adc01a86c10d7e2f04825915a806b2af45438a4f006a1c52000cb2100022ca214ac16f0e2900d647d83e910dd00065928b1f000200d4a64820909aa0a5435d883122d6335c299886c852b4ffc14a849f057914ce572831b057e14ca15ec5e7119a0ce43138afd06360afc29989e5149e2a1c15e87bb0b3e1ae435e870d106a2f0446587031002200c42f8a7d0f5740945f74703857e0c6c2f387430ada36b47188a5d14ca1c0c384898b19160fcc1778d788e1b0afc18d820d10de1fac38483f307e20da41de88eb1d725a3c53a459f86360afc2998a4f039615b42f3916b0b3e20d4419870d1b5a42ec0e6885f17de4fcc38a470d94ba299c51489ad0b8e1e44108459fa2d60c6c15f8533150e072c3a1856d0bce083480e886f1c12200c2a8847d17de252c4a289970b3e26945158a6b1f16085c8168bc1014200522cfca15039e3522299c1cb0ada179c5308a21134e270c85d8d7b1f12085c03b921889ab2c7c00087b70b3e135414ac7430ada179c5b58cd70a661ae435e89ff13fa32bc63d8c631f12359414a91128b3f280458e853388f637ca26ac6bb1062135205ec5e7017e02f481642bd9cda0af435d84d5a2d621b215eca871cda407453c87430ada179c5d887ed136108362998dac8003000459341a1905215646e587c480032bfc01a8209122205b4b4387eb0c4e2c6c5928b21163e3944a6483390b3e27945278a79150e2ca448887dd0f56083440485510aae15b42f388ab0e1a1c0c32e867511d20da442b882910d2382415e847d004e254c50889b709aa1f2c0d0879514d632bc15b8237000257e242bcaf906361e72106c5e72ab64a34106837d06fe4102404ce3110ce20a457c420d9b6e0af415b82bf041a2be23d5c7ab0f6e2d9c4048829056e21a23eec5e712221f74b3048098cea19c42b685e711562d9c414886910ce0af42a8870310ad1eae2f387ab2ab61edc4048b66841b20a41068866901320a44348867057a0adc10647dd8d5e4a7c4138e3a8b3f39445308a211386167c5d483ab1a962bdc3db8b648b3f179c2b6963b12221dbc22587710fba19742cf88e906d22c743db95f905b24a3417b47dda0fa0a220b6c8e52346239a01ad4c9041200d45888b09160e2c345818b0f162a053c58b89710ce6179c589953f22c24bfc12d4035a99200d40b681c19756489c5d9416d9eee2024ac5816d0ce62e845c08b511c223b7c6868e34806b532410483390c4e00d45c38b9d17562de45ab8ba50ada179c4558743038225c45d794770fba20a453c8a87203a26c64348867057a0adc2a8820d0d7a45ac42bce0912a6009c23e89b7142213543e58237034200043ca8cfd2bf108362a888290e8622ac2f3856d17823d8c4d88a0b00f245acb1d892910ae28743e58c630342083261fc03f07b631f23eeca61174a2ebc1d587b715f500d6a6482090c4e2c7c3ee8b8116a22e5c9f0856d0bce0e044b88f15174644d445c8e2b155e00d45204971933225c201acba3117250dc5588ab31bee29ec529955b006925c66188c7d007e1fde61f82e7020e42aa01acd01174222ac72887f7131a00d435c82d712e11f76a648b1f04122ca43ff87dd155e4f9c59288b90ce6236c89a836916aa26646188eb9193600fc12591e3187d326e01c86ed189e5afa3eecb250ffe29846d687dd28e61edc57747dd8ce62884530856d0bce58ec83e87dc98fb00e437681052b7616c40068c4f89d2116261fc84f0496573c3b28c2f89d21fa24ccc6eb221e139c4268c49181e527432d8785067e0d6c3f249938b6200324b8c8ab0b8e39dc31e486d8e86179c2b68e0908fe293c5438abd22d2546c7588957200e252a0b6c673116e053c5c18b531dbe1ffc0b68aaf16ca1edc8e148099eee2eb45bd904528262d645d3867307021ffc46d8aaf14c2288443696f721b91fde5d18f151ce6) (ReplayFast.packedGroup 6 0x478cb1343b583aa052c00093ff076a51dc7bb826721aa31c46108bad16b22e9c5d98bb115fa39b49818d659d323632610d477290e1aec4798abb157e32746fb921f24a22d5a1dac3b50412000416f839d1a9230845974d49800e1a4c53a81d72c4d30860a583b5000208241ce8b2503aa2c7c593800727fe394416f92350fd63a1cb1381bd035646b41de8d1d157a298461043b5a7fe07540a583b527ee51dc7bb826721aa2cb433988d1155231cc6b24c7184ce3ddc9ff8e5118e235246b2cb2f0d76532a6a4c32b0ada179c86a93ff15761c345964c7184ce3ddc406c67316590ed69ff81d50296082400082df073a20346ca83b512920404b13923703ca46b413e83bd246a239c32e8d0918e22c9c59288a1115e2a740338d79143a31cc5978d1d8d7630ea684cb4916e62dec5bb8eff15d931c62f39413169e30fe5cb8b9b1dfe2bca1dac1d5029620343b4820900020e749ff8e5105be0caca128311037a077453a863f246a467449687eb0d5e3c9c3db80b51e163fb41da91ad290e0ef447d8401157a297468096af1f9a30864508770901b082400082df18420824000839d03aa052c16f880d12920404b1381e504fa48d432396149877521c47d494985be18fc1b2802d005248dc600480d84120e7416f942503ba29d4406863f246a145c2868105181e194c4a4800c94ff041c4498e1f14fe196a610c58f113129062b68c2083ab07540008209029625c448892d483ab052c104800105be4ffc0ea874111261d943b3840327ee3ddc492800d04ce041c2f38a4126ba2cb45f48673187630fc70f8dc71e4e3bbc1f14c3f820e0b7c8cf830909c601947a6865a9877224c9da91a100ce138c6bc865b143a1abc605cc7329962cba5f4d23703ca09ec8f14a4184ce3ddc9fb832b0f6e22d43128c0b0ce65264b8c88b724ce2e82201c39d080659f4006440394ea48d440a8ee083ab052c104800105be100c003824d17d224940ea9403037629040ff82a705523a5a520c2670fd6082416f942506560da41898e6f00ce1edc5208d1284cf099c5ba4a419fda3ddc9fb8c0b0ce6290445b949898173fcc5d241d5841200040a5840317d23ddc9fb824d037a07540eb966525821fac19f850d1892209c7948657020a42b475c8369165a302c76788db0ce62dea605caaf155229846398e35175a31745d34be9849a001c16f839d235a4d3c1b2810117aa589caa3966488070824201800094ff138c8cf4997904a0cfc61d49499e9e1bea395c58d09d23724a0b95ad294a49da201c2df113215e49af430d8dda5afa0a5c14b04120004055894914fe224c3ad875d061a1ecc7f6840322e61cac16f93b5061e019c1b4899710db4b6c596430d861a2c7a395c32d10da00b43c291d1184a14fc276430d94fe1d7444982090002052c4a480ab22e62c942f381e12392082416f81070e5618fc3578369061a019404e902d0f6628ac5178d01193a29bc52795311dea1c3c44e91051ffd29fe10480010296252405582df1132163c60781db0f6653648c687eb0806296cb138b2514fe29f653e8baa94b700ac52d4a7f8ce622741b490a111b5265e592899714fa22743398e2f11b529f65b481a1175d296e014882288072dd42018b78936306845a3499797522eac4bac8b914812526055853292631d6416f81db2cdd21b616f872b020e3d3431f830900c920368cf802f020218fa3e5c2df233e468418881e1125a18fa386c89d18e1136615f92ba8297000410480ab02950a4e196829288f31d6440884e32b5a2f4c6e494a509b2196c0838fd085270b7c8cf91a106220784045802e82972cb458f8b29164a2cbc45b856d0bce1aec6f68462815702ac381814b052623743489429115e4682149c39d246a327c40c881b02024b046548599048e0f8c0b2803b1ca5052e3ac880f285201243c4403794ea0914aa89547002f19241b1400196422ca459282090002005c01b814b052614cc4148b5485271dac8288b58829708240008017006e2c7c5968aff0ce6179c2b68293144235c483e88ab0526340441988350296172c23d846282970e04721816f2ab6052c5268a57193a24fc8f59134852720cc41a8a4f155e556c89a885f100e201438b817517b500de38188270ed620a44188e6d08f21d643d987e10fc653f4122824d1825005e58f80010412005c5578abd006e2c0c5a788a505262d5c3398e3516b214cc6ef8b548a671d6420f8c310dd62134b6684e7120e31243f48c0f2649107e3fb870c85272d3c2f388ab0e062d6435d88f3110a1ecc8ed8b46806f00dc5924215851a094201bc209000200dc381950b10da005c5578a87163e08545718b151b1a19cca9f87eb0f9508561048001006e1c0ca858017155e2a1c5278b1f042a179c2b68b2d070219cc46a955b110a476c67c86b914d631ecb1d920101450856000803710da005c5578a87149e279458f82090e06542c2f38215070219cc46a955b110a222457290950ce60e0429991ff0bce15b4455831b057e558c81f886f07e601c43848f6317de252c7048293128a11f45398015124e26b40f742158e062cb201bcaff163e005c55e8215002e00dc55e8930817b0e04797403790da005c58f8001119a2af45438a4f006e252454385e7149e2794455916b15920c740bb80bd17861c5485e80a10cba15448ad88690d9a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xd3411180e68bab39445d68ba7173e2dacb348bb08433521c6d78abb157e29dc6fb9569117e1f1a05fc58705ca00342ed85dd1a0a10c424680a9007e1a4453a929511ba196c1618359043102ae05580bf163d02ae4cb875d0eb6225405580350002183c00685d50d22301c61d45d5820e161c61291d10dca175427680650056026a60cc715198e3aea05fc9970eba1d6c0558035000200340838c190d5e370c3d980bf278d370e3ad875d001a029c3d993c6817f02745978daf157a25ec57f8b1b164a02fc5644daf96523aec5954c198b0e176c2ee8e170a7a196a4cbcb1f0002161c44c82e705ca02ac60c860f012e36bc37481951b86327c34989969b8722b46ee4daf8c1a161c85b8691252a30ee45690629833000401a87b50156161c44c82e505ce30643578daf0f6630ea6d7c58711320b9c172800d28ca0cbc3f58d85965e13665958b1b09b22b9261dc0010b0e226417382e50156306467386af006a19743488a75252a190c11e8363077a2c94a328d8518762cba6c2cac114a6367458e432f865e23ac26f8c069833161c00685db0bba25c421880a90ca6196c3488693252a3b1c0c99063115e4d9a4cbc3a1232d25c62c385db0bba10c401bc3c90cb500d60008587006a0b7c7928cf7113215e4201800d2baa041c53f8ca30dd200fc856824b23c6467c1cc84e3132e1f9201acb1f006e53240008035119a3ddc33989710eca1d9c0068b2f1832387c7838c249833041c65186af0dd2305401f83690496478a4b8c037006a2334000897118324fec0064d7b84f607aa4b8c2e712e1347613e81ea9a0b161c2ed91bd0ca5306601b8035119a3ddc39587eb0f1e47c42e0cb2f0d5e17024b8c5872baa041c6518971020e328c2c38c250ae63c1c3c78ecb007d3056a3288cd116e370ca654c1184fe0eea4b8c6e9007e092ca3591e30bb309fc4cb45c1a8ca233490f8aa918e6532a0e2c51708dd00d60008b2d006a087c44a8be5020e071465183652ba2387a01ac035043f5a1c0b641c591c2301c27191d0806b161c10f88988027112c2f98559223a2004401803514c228845008c5f0966071400992071831087e2c382e505ce0034274821f17aa23742e0421f9cca592c6ec4037963e2c9401b80010b0e33dc16987b5043e161c67b82e705ca1d643d9860f003e0034a6c84e90876507c10487550262040409a865b0bb2037a10fd20b15fd00de01b80010eb251942c38cf705ce0b941da8b57001a2eac5d984e91d4a082435681010cb6328c3578bd329961ed43f58abf22462bea104c7591b92308432c4037876a1d644078c07006e23aa00bc0172aa107b620b83d1228500060008b20828b051446a41c191962af2000c0010412070475a8391064e07b448c83d3285a103c10f937283db0704000832704120b7c1c8831100ce07b406b897104ce3ddc2f393f717422eb45d596310ffe35e466a921e92e307b400081c101ae099c7bb85e7064e082416f83910622019c9fb8eb5037a25c43398d79143a288c6398c2321ba2e9c7088e3492e300040e080d7165907060f68001041225c40e0891907a6242cb4c89090dd6216414f880d163e2c9448c83d312161abc5948c11164e2cb43398b2b232a33549814c118bce24641e98909104e3944710840f082a0e540c891db0c462c72406c3d312320e5c92f869105e33b4c47141c183da25c472894c927fe3054a3b8f7704ce070486a9111182219cc4688aaf15522984639880d162e2e9c1788770982b2c9458f80010412247c92f94a314ea09e44b88b2f123e497c32e8c150662238c1de93ff1a3a2af45109194982b179c48f925f0cba0e5c9ff840f082e0ef40b486bb1bce34724b8c1ed00020824969897103da000496981c108f3462459741c1838207b600081ed064e082416f839106223ad40f08c5108f2246476c83d31ec2034c83c4479963e0004690820903da3ad40ed81e1064e0b7c1c8831108f22cb486a93ff00ce2c94608c89d0bce19cc6bc8a1d144231cc55788d129aa203635d90fe88f30e4416f83b5264600bc5da83d1079e04d423c803e8a6730546bc447989ce30420f6cb1f16522c940008d212a1607b423c891904120f4c48586af1212209c59691c90ed62cac45c874b0ce6179c2b68aff25b6473c71591111bea382416b82d90aae11f47cf4479963e000469081ed27fe2c9486a8b2f0bce542c3b594870d7623cc55e8abb1442327459686732a2254fc6bc82ef1f0907b60008d21041214cc58f8b29165e07b459243b5876a11e20f6c80d03da0004690950b07ce082468283bd1af6572461085b09af700041f38d212a1607b44068d05077a4ffc104876b08f24ce499182d30d7619cc57f88311f0a38d2682c6bb0ce6179c2b6946d1a0a2af455d8ac11442340464e8a530f6635e482d921f160a01e403b88071f313086080875488f3303c23c480d83da22dc59743b590224af20f6c0011a422cb20eacc9b007d052e0ef942480032c8458f81d50296082400083b51842189c8e48b29164a4fdc59394770bce2cb42b6880d165620a46ef88b91c5637d45588ab3088a15440f68a532ab62c6a3cecb552dca1e726b9cba116a22bd45d28ba3057e22e44148e9c92eb2e5c5d28975174535c64148b2a98e32e845cb8ba516c6473c5d14c2185be0e7448888e711d23a1c53a920304e6) (ReplayFast.packedGroup 6 0x2af455f8ac1158629845008df714a624fc2d58831163e2c644618e8d164e053c9728e01165a11c41028b1d0c1a177c05692ed1a66001c7548a9d1b2a22bc96a4205a03a1d0c2ac90e51b3a17cc2258c5f04c612cc38a82870cea08147118bec8a9b2cbc3d98035002602ac02586af28ca3784561893f0a9a16aa2e9c8670ab22c922d5cb9916a657bc57b935115b5153601a801300961abca328de1157e37dc4188b1d164a0f7e8728b1b01ff0afc57240ab965e0004307801328ca00d402586af01560d2c6f08abd14da29845948b1f164e03fc59587ed09b103fe2c38f250b0e2c9c4508cd30e8611c407f8e5c869751942d540ab8f662cbc00987b928ca00d4009804b0d5e378458e8abf1bee007c7a580010c1e0f7c37485870156344c196892529b21bdc72d834b0d4e521c592855910ce21bc3f582af11d6569c1d783ad0a36064cab780e729820392055c0352952004e3db80350faa1ed49fb881f0faa000401a804b0d5e004c00e87b5281e099c9fb8f77124a51942c394cb157a2aec5308a6d193a582459380ab1e4a0cac45a85d30a9a341eb628baa8a9b1d0c62f80ff037a2a5400682e3061e0c4c1db8133005e4384b2a40ab8be62c9c2a680aa802724941019465016a183c3da8d131eee4fdc009881f968a2eb45d98ead174d1f563da8b25043200d402586af1a0e1f543da8203103e22b496a4de19e7a2c623eacd07000200d402586e90d5e161c3ea87b51bc211c42ef80ad1a6636547544d51aa322cca5f0cde316a91f5659280350f6a341c0258f4b0406519400086e90d5e207c5978b1f16522b2458d85f5164e161c0bb8b1911863cf41e18e01158211c452985df0e220f24699865d0cb23aa43ea8d50903f2cbc58f91c5299202ac2a685f5103d02ae0558b528a9b15345988b4716063a345f0454d963254641e1854c9a0f00d40258f4b0d5e00043078ca70f6a341c10c4e59972e2d846a58b9a9a0f02d410194650b0e207c7928d07175a2dec5cf8b6b174e1d0c4508e59149e298450080ff1be611c472ec5df152a5a5272cc5590be6367438a865d02d235445ea88df01165a726a8c0491aa1341e58d8b29163e161c58c88c31e7a0f0c55e8a61164e1d0c70084710bbe029c00688a101fe2a5240fd465165e2c94009d4c900262cc45a48b53168e2d445818e8d0be62f82009cb1f165220c440f8f3d157a2afc5608a011bee294c0098b05161e17cc22585591f2212cc1318e230e29004e4188b2700262c7240fc83116662c0459e80138e86004a05fcb71161a229405f4553966643ac57340eb8872196205fcb3b221a2e62055d5ef15b62c442a98b3e806b00042c380350156435405f860f0c1a543ca079465103e03ac16f86f7113245cc72186af1a0d390e00085872d6242da075cb25163e03ac5a98b5718e32d1c8e78b5481d7521c59694db18e203aca194e1f969e2e745cd94371619207e0558001006a02fc30685c18f6a503a1a6c25106c502fe0558925006a000440f94771eee4fdc13380bf1c3e2cb42e085870bb617742448487069a38d61e48e2f8cb64a6432a434d964e4d741a64e1f806a02ac40f93f70f6e02fa40fc035015624943d9950f103e1abca898dae98e3542ca6d83812a21207e00094d90f66161c2ed85dd1a0a46f43c2865b0202041c1e4802f22e6344c28c889905ca304a3edcbaf162a2d5c9d38afa817f099c728949518e21f6ca43881e815700d400085870156594c05f860d04312ef65b38add15f23ffc2258bbd21d5380e72894de9bc72e6cb728fff0e2917562ea8b7a8433086458f4c3b8ca615243488568817f00d405580010b0e02fca328ddd0d5e1ba405685df08e237845938b2f290e36bc55e8abf14da37dc6688b5318762ea26f0d4651bc22dec3db85d49bc3521c6d78abd14da39443db879329bd37762c385dd12e20f24056865b0caa00ec94c4dd597362d9c56e876d15f1331e5cb8ba316c62bd46c18ab721d5265e5bb8949a9ee2152217cba11746229c42a8d991c2902fe58f8035015600042c380bf164e08642178b2f0b0e331c6e482df073a265c187894903ca190c13e92349b93521c6e1c225164d331ea438b27065a089261dcaf70fda3632217c5db090e0034217834d132f0e7478d442f865a0d361a68b17175a2d6457e8bb11cda4e9a1a6d487044b2bfc5958b1b274e2b9210cce51069a2caa05fc035015639440008587066a1edc2ea9487017e0b7c1ce8f1b29665094006808b03ba29d497d92350d5e1fac6d78abf1bee265a05fc0350156394400083350f6e1754a438ca70d4e161c05f8895043210e421784350bb61abc6738f4b1b5e2afc6fb822518760872112ca750c86238411e8364843b23ac28d8c06843322542ea94870d4e161c3b481af0372087435786e50dd236bc01f8abf1bee08641128a750c86238446e955d0519089672886591d8e04040c980e7044a4ff41a888eb18771fac4cbd569069b2c9c5948b252cd22c7210cc6af1ca2131c1118218858752d45a84223a2022c9a10ec5870bb6177468284970152238401e83e306bd02fea438001066a1edc6538e510b0e2264172800d017e1abc3748ce71b5e2aec55f8a771bee088c3f58e8711ba0864ab48099132a131c45f87c901ce19641148225043a0d641564223866a0cbc3498a750c8602640c98c330586)) (q (ReplayFast.packedGroup 6 0x43542d583bd02ae55145978b1b290e23d455e8abb14da3274a98818328ba55642838c788b570414add80af02ce1cb4a9086552ab253f426f88970a1a00341b381ab231915e601d803910ba05fc3da81ff069600342c782e719ed0d2e3ac82e5049a1f8c3c181ba84cf05fc08295bb132505fe01c803b189d05b600080bf02b6041401d93ff02da4354597948702fe0ef40ab9545163623d455e8abb14da3274a988183059251720c1c65d0d0a1a248428dfd11aa376c04a944306d20b7c0f0831482ff02fc08295bb22e602bc0b3817f0306225c2c68367051a0034842802f035654842868ee48307195444c873105be42320b6c03b0072217408283b502da05fc0ab87552d4200ba0adc03b000218840c1816d0f6a007c0ad96c702c20cb406f9377013230943428dda82b70004310803b03064c2408280bf2b76059c8b98267112e0a34842815b05931cdc283955884cf18843da801f0caa226434482df0132075645780e682db00ec01c885d020a1d641da85630e6e1a248428755048a551cb4f40bf923a1a1c6bb816d24be0e84603851318721cec39a95210c42063a000c0010b0e004c373804b143602fc306943d0bba122424392631222035c01f83d90fee3abcadd8827001a0b9472e92eb27ee51dc1b487b7036b2cb458d8ae52c5a359446d41b3a8ee35ca05fc00100261b9c0258a1b017d03361e9890a817f02fc00080130dce012c06681b3133208620d9c00100261b9c02580cd01ae02fc01f87f70431035e01d8c2907b631f4b6c40cd8dce244471d821f1216215c9348c4b0a8216aa05fc00100261b9c02585870e06397485b8785017e035c06681d481af000400986e700961c0c85b8785017e265c1288ddd22e6378c78391e2819b161c67b910f06b2328a05fc7030dce0f643fb95bb132e45cc6ee4013836a012c35780bf036630d40d98013019a06d406b87b7069506ce3d980cd817e00040da804b0dd2004c2c380cd281e247ca5180d71ef22f64a648f5b28ca06cc32e8a75230a09e420b8331164a00dc75b41b391d20ea4a7f8a5e819b06d405f804b0d5e004c6908e38817f06d402586af00264b4c05f87b3165a2cbc791946527ee57b455d8c9d244e341a05fc01325a602fc9fb81b500961abc1338f77019a00dc5968f230ce606cc68388d1244e1ffc5d340cd819a02fc00992d3000206d402586e50c1e15e444a82c922dd033605f801325a63ddc0da804b0d5e033401b872b16222c5c58a814f161d1cae7bb826727ee2cb479186730366341c6e98776836751945548ab318e6294caf695750e1d03360098001036a012c37486e525a602fc01f9465241e0b1c9fb8e3d1eee099c35785870c1e15e444a872b05d2002c0d981ad092e089c2ef80cd165a3c8c3398dc1081a51ac3f5897111a13706791946506d256844b8caa918e657b4593921517591cae004805d2c6515e62c385791132125c3b38970817f00042c387591132004c96981b500961abc3da80bf064e3c9417194d9269a1d543c183a5062e04d4b3c957c817f5194a8596392a9254047ba946f017e57b4339951d16650b26274872b0f1e58940f6c02b005220920dac1b50d5e380c16481ed0f6630d69fb82671eee51dc86a9465165a19cc59784099b8238ca0dac0011c06183416480130b0e02ac2ed85dd066602a424484871c2e00fc353800d079e091c172835f0b0e22d444c8409036a30d2701c1ed0592380c3578e39a1aa5194a87951321fd388e30785da9b9f373c42a4e0383da000485b87850592004c2c3940f1cba265c6ee875b001a041cadd865b079e142c128933923c537762c38e5d11320b7ca6c8c12932f146441142c983da0b242eac7b30b832cbc9138b28885f153400642c983da0b2400980010b0e10bc37286e90a9a38e2217c2c903da00042c3854d1c450b2600081ed0b0e39741da8cf705ce0b2437486e5002659c400081ed0b0e39741da8cf705ce0b2437486e500264ce401f824b001a0d8c274864304110b260008587059242da0f6c1ed002600042c3891f25a634844718bd92ca60f441e7842f0c1a523c6ee442f8002004c48f8bd903da238c1e885871a424b4cb2980ad079e10bc238948f0bc510be00981ed11c60ef4969842f16ea265c5bd442f802607b447183bd29461fac69092d328ca1754a43842f1c0639244a48b6683db000400981ed0f6e39942e0800100261ba437287b703da161c2a687b51c7300fc1e7824b2baa00343b284e917ce1fa43f588271652489c5d387431c71399600080130f6e07b42e08001002607b43db85870a9a1ed4711c0010b0e49dc00990b70f1e59d4711941e85931ab408096790cb507b6198891f29460e5c92f8bd914ea52b416481ec91c7247c471925e94ff161c16f88990a9a00340838a7f0dd24c3401f80650612396a72ec75d24a5396eb2f83649c8717742ed80a7090e38d68b992530019388e21c84350b55378e3ae8e4322e537865bc8adf154e2c545d28afb16d2317e447904892e3003440fc0a70bbd1f569fb88d51d9e56e43fa93e08b57161ca83865a8a9b0b948624287959e2b748e08ad8840b009c4fa84508157161c2ed85dd12e2122471a4037806e2d6c2fa8ace806f17cc2fc8ad0806b161c2ed85dd237a00da009cb2f0026153459280ab28ca000401a804b0dd21abc2c38de10696) (ReplayFast.packedGroup 6 0x17042c386d3255a182c72e80331c86121cad980aa8067161c36980bf255a11c43058d05237a1974344908508ce2cb424c8b2e80330004019877701b6006457f87b302111dde00087cb12463c043bb85c0932712f456f47cb80021f2c3bb85c1123a1a1c1ce88e883071b640ab818292e3396c8f192cc90472eac5d28b57162a083457d47cb8eee17043bb80010066247410f87b71b922cba3bbc7b300651cb658895e117511c1652d8c108d4f0b9c670459fabca2e8a283d19f06a24614286865687cb0b7c6e3835f0202041c91b9626876b22dc47b8d0d1d9d0b26744800c84132e1c5bc8ba516d22c5457d820915bd0b165a48b5316962d1c94f8b5084a72e1c5bc8bab174a4a7c5b442098ada41220fed085233906360ad90b50ca9056e6128247047a46740064033800200cc06d801915fe042400080db00322bfc193892300961b6436a86af27fe34840c692570f6a2c7c0ad949b0e0a521c9538b2d03fa082415789f1077a141c47e42098e0a4ffc1048b850fde4aea104c705290e4ffc87f8abd157e34046fb95fb059107f658f889d0e0a521c353949b03fa4ffc1b483a304a6082415782ad077a23f455e8abb1a0232745908edb0591082644e870504122e0c5c287ef1905082644e8705290e4ffc87f8e9d157a1fbc68082c882b71d640ad8209058a0a74a35841703161d52162c7590822103c0c5829f05321d543f1420987ca2174697840e82b71d6462b83a309c6204496f4033800200cc36a86d902b6248c104871f0d0a421401f82c52cb10826000815b1246497c2e0800102b6248c92f80330db21abc104818d163e1c1486a93ff0b3d0996198958e831b0ccc0c68621279646da104c00102b6248c1da933904120b7c75a832718a250b40f09373062200bc0968416841300040ad83b526721d6401987b5003e0994104864b09d25532104c3b526721d6436a91d104122f4c04b864d0eaa062c09c426592460ccc918415b8002056c34385c10002056c343908500661a2434286410c861b6436a86af08ce1c1413282df233e396c01f44678eb209143aa87e682b700cc35784670e0a056c593872d157a36ba396cb1f0e572984381cb2b1a962c72308c621194e1ee2233c15b00021704211c91d043d0b265bb8ba91e6a2d9a132cb2d21aa4ffc96d842282b7000416480330db21abc9ff826502b6435458f84670b3f43fc283cabd1a022c84a68856d2b8d119e82293c0884743fc55e8abb14da3274233426580020b2401986d90d5e188413287b5003e1c145968daf157a29b46fd85071a260cb421145079576327455e8a6d28864b6c78642c9923a167c4744265800200cc36c815b82b633dc2a6820905ce59e20adc58d0b1e1934325800d189242b42d84033800200cc05f85c080670b24000815b017e1ed400f82650cba1a1438183bd157200cc19392570f9500ce86a93ff2a162cb45978507290e00cc30847038002099484286890d0a19740ad87b5003e02fc16495bb06962ae42bc85068c2323446ef94ef16ed15e6a578b208a0f2cb4a8590d50af22cbca438b1d25b615546fa42658002056c3da801f059202fc13283bd07a20f3c55c85070ad6303cafb8b2d0af22cbc3088b8316ea2d945d494d10cf6111c715461196422c74a758b2a8a0f309472e86531a8a0032132cc250002056c3da82c90d4e02fc283917304c9141e0008c25003e2ae40578ea30ad6225c6078507020224b4308857909e23af2308c32726dd15e6a858b2d165e2c845948b1d16564b6c57f8ac915ca11ec3e2918f1ad600444a48a6b14e61b3c64e89ad1d9e20fc1e64265984a397444c86550ca6530c0fe82df020a04041ae8579005e00341328d448af300b42868c128593000405f82c90b8112ae2558b82897b2b6c0a78ad8859300040ad84bd0af2139c1da82c9112e59ccb214579a3e230947e88c210cad12f61da87590d1242143aa82452a8e5544324940688cf12f46fd434b83c230020d3d0850285056e00080bf0b82056c0008467210a15e41f181a71126303c0ec944a834f000423386850696056c2bc83e3007a376c32e80bf034d16aea4388f48af3000423390850cba0d2c05f95bb119e069e72e800d0eb6226416982df0f6a069a2aec7c51639069e597950b21aa4ffca438b2d28e22ca45958499034e18443f7847b22162d1a24ccb291656373c6ef4467800202fc1a590d502b64ffc233889309320ef460783e32896076c5978b2d25b6521c47a8abd157629b464e8dfb2a6212f678694428933119c2c68499112e30941a586a702b6000405f800d0a0e040432884bd06be0904123802f007e1574ab644bd8b1a224c1b48579077612f4608802d057115e63da81db29b246343f585792ad64da22bccb1b16522cb4abd94cf15c9141e32b828d06ce53f412381ab007e463426d882288cf397432a81010ca630940ad8001016600343ad84e509be22642b182df0f6a31e4763801f031e188407188af0e690d2e00080bf0eb20d2c34490850eaa576caa895471cba13a4b5e434b984a47c4164834b020219443aa8fd086970b2444b83b523e2119c0ad86570a0e4f64856834b181d141e3ac85b127c60a341b387d918250b268f88c251c69056e00080bf02b617020c1c105059254820b6c15700765174713873682b7000405f810500764ffc0ad816d0af2))) (q (q (ReplayFast.packedGroup 6 0x8740ad95bb02861ea4a3b93f70cba00342c696150f621ebc7f6949526423b447198aa9156611b46398a530f4a112c5b68b710e5e44e2235c143000208740ad846b0f1e27c2235c15b13e220443aa96430202456444b87d90cb5056e3d888e2828708740008c2508b2050c4ca8bf9001a00640ad865702021ebc25a881d18064354a4a846b0f62341c762835f048200bc697c51b0a7614dc3d34d07a7ee4c84768947706d20e443ea8aa908da31cc3d2844b16da2dc48fc8b768f4b2d745b091f916cd056e01e854109b614f43d8933923761e9a0a1c0010f5e087425a815b003220740a1858d184a159c24a818c82b7050c10e84b5184a00041338c351819050e10e8c25000219540828143007e056c601964482b7056c25a919d07261ec41af87a92a9620748e34143843a30948f88e13028512d648f925e843b000410e8587096a56ec3d28c3b8076124c2ed85e30c1e02b23d2c001043a161c25a95bb0686006493b8d070f1e27c492986498f0a00349ca843b0a161ab48ac948b04a112d6000821d1a0e161c00c8691180e12d424985db0bc618347058343187512d634884b50ebe1e9225aca750d22161c00b8ea91bb60b9460182ad272a12d43244d078b0e309432a8343055b226417293952a0d0876000821d112a1d843b1800d020e56ec612828d14e9087600087af1fda0ab400c8001043a19746708c3b2b764fdc86a9477292a4c847198ed115622aa453d8c731a0e123c0068c031ac615ac323836704523a2c79d94e91c5a41fc5bb4d07803230ec9fb800119c2525499094770cba38cc5588df72b7600f401d8d070b1a351493b843a9a0f300c00688990c8e0d841b38369045206c43d38827258655a261dc001007a00ec3488a7508de233c44c82e505ce300ca3e848f1a8a30ea670cef7002e1e3a10ec2ad17f2087400c8001055a26546704c7d9d1631f2670d49528ee00043d88e8b09b1324682b8b6698fb51dc26c4bf9807a00ec2c68d450ca5087600082ad132a00642358bf926e214f410e87eb0f623a2c59784d996422c9435d84d897f3006400087b117f20e741f24bf9855a00044ca801908d631f441385410a762fe410e4c7d855a00ec6128001132a300c00680b31d161ec400f88990ad600643d38ec5180e0e8426d81930132152428988e5115a037c52d8c5118b72dec5b58b1715fa2b848248ba698a320ac78e82c3044a42946634995984a21248f896a2855b000415695bb068600043d78019055a26543c7865d27ee3fb462890d528ee52549908e331da22aa46398e8b1e7653a458f8e2d0896222c8d84c51800227c61338ef9007d265600087af132a1254218858d0ca526562b382ad0032314440e94772b762494000818d0b1a467444c865500520b4c16f899527ae3b1c3d8801f13e2492492a418d8002300c006846b113229cc42d818d02b6568c080865106be146c68a4c51ab76000413391f1001a30d66008f6498431254608d5b71803212c01f42ad80020ab44ccc75f08b21a443d2cddb068511660008c2506850ab600087af1332005c0008a75119e226460182e505a61a4c3488ddb00321f2c60383e50132007c23786490f4a1e8421884590cb600e411e93d703260ab413c88e7115a037c11189f08c9329d44678017087619246198cdc97f31fac1434a5fa0a62e7a521cba70e8a290a4ccc0010f5e00044cc8c250f9600642b38a5f112e163424a846b001a29cc42d818d02b6568c328821d235a3472539c7a72b6e06c49714a5f803e309444c8e830caa0b4c16f8c37115a04049eb88af013223ac07187eb13e30a1c52d89f110562dea52dcb551e2e167a4f8c9f110562e7a4f8c82b1921005e3488c0714ea1a4c5ea8245002d26664cc88971dd6205427188eb281a195a4ccc8992b3630dc40b88ea932f20aca3447cb8f620002161cb5116aa1d141614287963e2c9458e8b2b164e1d1488e42539be62d9a0eccbd51bb100663d480018032000436b804b1ef60f6c48b89071896286c05f81d90c3a22d43d98c310abe213439a873d103a1a24024818f01b213120ecc00100321b5c02580bf03b24fdc48b8907104e3dec1ed8a1b27ca18441438c31109a150429d8e5128ee50e416282530cba1a143449085251e30040de81dd069629843b88b2686972a1c5578d8d1bbe2be2143d3f70dae241c41383db186221342a0853b28ee2074a1c82c504a6197434490852536063c1c0873d226a17945578ab51442270c49f964f163e0d2c32d856b0b4a01dc1438ada86970ef41ad835107d60abc14081bd1cae0bca0ecc1d90032000436b804b1ef60f6c1ec8a1b122e241c24c803f0a8214eca1c87770d0a1a24842858f069512661968c5a83b3000400c86d7009602fc7bd83db1436245c48384990c4230c442685410a7650e48428777112e163460786471a520764120918d0e0a0d923bbc65b020e0d648b9889889331b5c7bd83d9122e241c3da94d903fe30c429d8735210a12644498c0f03b22fe224cc5411cba196c083917328f9121e29b873c82130f4401f40db95f235ac2cf4033805a1a140a1401980020064369804b0b0e182c2ee92ad017e00cc16f8899086a036c24485c1113233dc70b917281b70004369804b05be161c956860b1a0a46f43428689210a196c8cf81072a4e589a019c00100321b4c02580bf2a16) (ReplayFast.packedGroup 6 0xb4405f81830f52207400596050f5e1ec42c382e50a3a0f8c0b6835d1af606ec1aa86570a7a15043d3435d85ca0d7c1b082410202194467d802e82db0b9431381b11d8a0d9c080816c85a342141f188ce82db0da49fb947721aa3a2c59688d3155231cc5578a610776095c1ae816d1332099c28382d11de126664698ab114f637dc5578a611e3a2fac74e867d0cf651fc7fd8ef082db234c5548c7302da2f14133435d86ba34220b6c16d17cd1ab652f818c8537112c5ae8d8f159d07f624992ac831b00040198c0f0286060c05f87a9103a0124247954c8307308427388492d9a303c84286528067050c000803303fa002c14d85870306248c3d887a90f5e12541a9803f1bfe50b46bd818c86a70b94005800700720f4442d8a7283070a6c2c381fd05ca002c01980010f5e12540c1818d1bfe00e4082885b06ca06c43d3418d85ca06a40d583530f4d060e14d858703fa002c00087af092a00cc0a180bf0f5251dc9fb87b105ca001c86a8369031a37fc01c885b14e60ef47458999165a234c5578a6106ba467cad8868503050d763568267184e086c778418d86d20a6c2c381fd001600043d78495028602fc01987a9103a51dc9fb800721aa06a413d87a7210a209c61d818d0a963a6c596435398760d7a14dca5f03f908f68f08c9083fb303c0a180bf006600043d4881d0f62585416481e7001a0d4c14d81fd238e0e4c01f810504790d4e9ca92ac8537050c05f800100660b2400687b10f5258540f3881d28ee4fdc3d790d506a62264596823d020a0d7401f829b0cba421414082af17cf23445548c73156237dc5578a6117ce21a214dd19d0ca60a04218829a847b0b2400687b10f5258540f380bf103a196c32a8431210a337411e955d06c50d4e0a180bf0002585401987a928ee4fdc3d787b121aa0da444c8353186e196c32e84c7165a23545578ab1155229846fb8a7b18e62fac5f3cbe704cd2fae434947f188a2caa5f3cef1178a26642258b6b10562d9a5e2ce8b0a0e2dec82294f11c5a2daa283c8f11e75099e81d8ba682db0894a3f4033800200cc003800b0f5e11ac2c38495182200040a1803308d6161c3d787a90f6202fc133824d05ca001c082836506d24ccc41387a302da06ec28383992cc91ab63568b17178a2c3a356cb27178a2d643568afc978b22dc47a8abb193a1ffc767416d82ae05841de80010f62007c5e2862102da5c4c06f4bc5a7ee3a2c1048b2f116e23d455d8c9d1d9e2a963ff8b2684cf099c61a4033981e00043d48143017e00cc0d38bc5154a3094b3e803f230a3be2552cc01001a13a45524bc582fe5922356c7ff17d50b2608382c9184911667838e5303b300ac78241438002076401e845911261d843b1875f001a041c612865b0a16050c2b9c7850d5a094409b91e28287076422c889300021d8c3b0800d020e196c612850b0ebe00f401d8143180e478c7748ec907c511660ec8143077a000422c800b05ca2f9c2b98bc50b0e30843d887a90f5e581440e8bf918a23ad40eb81a903560d9496086510c8e34ba628d49508da58b49904c2189ce30825e2c45914bf0b946b180008f4b1d144158bc488db3a2ca3b90d52a1652549908ed111a22aa42368c730f4a23d447b844b2182297a610c84918912f9e22c82e5113215cc25a8647132926667d98d08932b0b943488a75180e1916120836488b3050c22c81d88ae7050ca1781d888b3303c4ba889928be00320ecc00103b2224c3af899508b2041c164d6b91bb507660a1967303b200043d493f70f5e1ec40a182c905ca002c00383bd0c8a435461d9477292a4c842b985871d163fb424a8ed11a1256dc3d3810503620d941b487d5076a2abca748a611442112c6a596028ae70b9400580012c2a15cc6ff81eb005a1e146ba464580021ebc3d487b105920b94005800703b2050c12686450b0e3084082836526661e8c0dd827b03d6141caf9464585ca0004b0a8573007e37fc68e8ef88ae758542b942c9828659cc60781d900021ebc3d482c9292a050c61d87b10c8a04140838cc30f4e4e5463e46458002050c1648c3b0cb6195428584ed086227c466e42c9981e00043d481d902860b24083835b001a47c43c78be6859300043d481d90286196c32a850b09d21e3c356946b026a0b220ecc0011332050c000897503b2002c1728d631d523a2c3228c3b0f621ea43d7801f092a56dc3d383d1020a05840ab81b106ca0e841ce8c0701321a4432b8c39115a037c52d8c51165d30ee155885a984f2ff45954bc5917e2f125fec82b04492f163e395551c29191617292f90c8a09344758bfd06c907664ba8c0d12ea22641ac86550cb61a4c0ec800d0862337415589f1854e1e9a0ecc1d9001925d62c78d568fa3112c5ae4649a7ee3fb415685a50b4e112ca5e42ad92ea2e0210ec0af184d050e000821d02b656ec0a18587187600040a18587055a11ae1728d6284a72e6c1298ba2855b000410e815b028656ec4ca87a908d6161c93b8649055a1952235c5872b7600044f8878f0ca647c43e896a28287000410e815b2b7626540a1846b0f5233845e282e50f621ebc5fc83610c8e22625fcd0d51a0e52525e2c9950002303c0069277091f123c5e2499586860002235c001043a056cadd846b21aa1ea44ca800b05ca1ec43d79495092a341c539835f054a216a4cac46b0002)) (q (ReplayFast.packedGroup 6 0x6ac0eb87a706ca4b0423885370a7a0da428d82530cba08f45df88da842b3fb4a3b93f7003e510410a43979fda0ef4a3b93f7003e04041a8819301ca24b418882158412296c593821516922bb4a5b8b06842b0854a5e86731a962efc70f435580021ea40908353068604841a98001002e0b441aa803e86bb1d14a344355802e00044288c0f001a123c71d927686a7000400b82d1000e163c0838c25007e196c42884e709b638ec2b942d187b24b2a130d5d316e1094e5ab8afb1a4a2da210ac8b911a238b455a8b61168e2baca318ace831b14442b24121802e3dec00086d7122e00ce6658c30802f000401980170ec21d8c3af8121020a059405f415b83b23c1ca4f4121842a048400080170eae1d7c3a080330f5e0634372803f079e056c86a8252831b00043d787b1042a048400b87570ebe1d8c3b0889500663c9c0068107291a2fa40a1865d1d6a0ef423694a3072e3ba48f1416d95ae2b3c4cb8adc824300043d780170eae08541a181070f621d7c3b188950e8200cc0908f271cb60da40c6887d02da0e74129d49526422c7c5928b1d225a2c9a0b6c2d102da2d649468b16831b0da400087af002e1d5c1a1879f0f621d7c44980330d5e06341ce8c07073e094c8e88c39115a177c0538b2f04c208948158bfd1ba909865a88267198d094e53a8f06842b00cc36a80010f5e005c44a8343020e00fc72d80330da63a2c00080170eae1d7c3578369042a063686a93f728ee063210ac91d0d0e301c0c1cc3923a105b644182d116f62c5c5b58afd1b2e2e9a090c3e3028502fe01c816c802f00cc05f810502ca04842d88c0f006602fc0b28105024216c4000801702b61b643d487af11320b9c00684e9030642fc3d08785067e1f820c1c4e9087642fc28a846e824300cc05f86e9002e0004090803b001628d41a941218002005c01980bf02ca056c0ac86e90db200e43d887a90f5e2fe470d94e504da094205fc033000202fc090858d0b1e161c0c1800d18421bea0c1c64d0b0e163444b80010daa0d546074121802e02fc969803300021ea41308121184200fa090c0010066005c05f92d30f52098401f92d30f5209843d8832e817f005c0198001017e056c25a83cf0c8600fc4ac89950a8641ca05fc017006600043d887a90f5e02fc44b858d0b1e161c326800d06aa457c36a81b117f20d9205fc00108d600043d4881d009251dc3d787b121aa005c01986af0242525499080bf18060034083835d0dca00fc0c183cf1cb611c4353836904521f545578ab11552280453d8c7304a6360c43f882b0f91060e10a818286bb1bec793832f83f6457a05fc009091e00fc05f93950df5048600087b10f5258540f3881d0f5e005c01986d30daa00fc1e791c70242003424a8183a9161a9a090d085002e000401986d5007e0f3c49186d32c2a1ea440e804928ee1ebc3d8801f0d5e02fc2188659020200bc28d87210e4e2264ac388b50e523a2c2098319055e167c95d904518b502fe1e7948b0876193c26f9406802f00cc00080bf12ea005c00582e51ac63aa43268355007205942d8885b146a29ca00bc975181a00040908975017e00cc3579615030600e436c86e9020a05940068e8b002e216c83987b10f521ebc23884311fda42fc32e8691180e386c114832f16f6290c5d84017802e32aa197cfed065e221c45f8b8504a643a42e3432f9e762c9c55e8abb140229dc129882b188d094e1298b768307000401989751132003401f835d0df64e54819948b065e30cc1b18a750306301a197c00112ea190c327832f08760f9628b8ce886bb24743438d77180e561c0c1c4df0cb1048605f80330002048444b858d0b0e19340c18355007205941b385b10362216c51b4355807e091c1b382ab0f5e0c9624a8f568307303c090c00108d60004b0a80bf00661ea4090832504c200fc0828183001a13a485f878f0fc201243d08a94864b048400087af0f52525400087b10f525854168cb2b05932ff4593412180021ea405f803302420c94130cef91096092c3f4864f09d217644b8412180661b4c00087af0f521ec4b0a86af1d162bfc59690d52a160484a44948328ee2f345a48b5906aa3cea10acc3b13e10636596812111a5060e0b181650b9d05b66018143842a0d9a090caaf155229846398f3b16f62ec406dcba71a962daa05fc033000200f48af87b1017e48ec44c40bf807a00ec44b8c0f0c9a47f204dc2c9001900ce0a1800100661d7c3ab87630ec2225444980bf0f62036c000803b03fa00340838c2517d21a2475a87af003e2ae404d952e817f0004019875f112602fc06dc2c9068502fe0a180bf000200cc3b18761007600f400683e32b7500ce00081430066060c01d80bf0c4e063400586ad0ad6161c0b687b10f521ebcb02881d003e0b441de872906ba147406d8eb50356075c96040db9d162074a3b93f721aa082462d81211056036c8334121a6721bfca0088f5157a2aec55f8a61193a37dca44886710d204842a584fb055e098463c818b005e090414081bd164e08f433f435d85ca1a14842864726721912168c2d10a3a4ce41ae42d1919e42120b6c6ad031a002c00081430066060c01e803b017e1ec43d49605103a0b440b6851d233e0f8c1f2451d89b633ea283c7db17490d56a3b8abb1aaa32742258f0d168d05b60008143006600ec01e818d0d5a) (ReplayFast.packedGroup 6 0x1ed422c834d965606364148b2881ab099441382ab054a242c373818d0c360354172c5fb2b55035630d8573011a020c45a80d500ce0c648e48d13194e1604260889905a60b943d99477103a391c41180490b6a197434586430aca13142388f4500160ba41b183690366236c55789c314da0bdc6688b1085cb160424d87b929b216d432089bb001a0b940d6949715fe1e241a68b2d0fd644ea260d1e922e620743dc80490982131401685648ae716043fd85b90bb219120c6c2a50556209c2c086470c9a063444c85730c2e1ecc45a881d00924e6417f85b88ae7063401c8827055648f414f82a50c8e242c373849b003a160444c864d12161b9c1328573060a0b7c172800d0f6a20740249399087622cc3278227262e0d8a288c38105e90c163268b2d003a1ed4a3b881d164e226c288832b044e01240ee8305263e411a2b9c5810cfe0b7c1728573001a26ec22f864f0c8216ec8b283628cff2cb458c845910ee2cac3f785cf0e964e1457b418d904e0aac15286470c9a242c3738265031a1edc01c8827055648f414f82a50c8e19348b9881d04ca242c3738895031a159c0758d6f06be0d9c327867f2cb6467a33fd1650092411a075cb2d22e62c9c44d801d28ee225401c85810a220cac11381af03ba00347f0931f01d5144658c8b2d04ca4284883418da3d2160400d9173103a144430b8049098a06342da45118ace1442326c5810d1a5a2c47485fb22ca16ea288c8950e821abc22c8b2d22e635bc1af8367103a15cc5938369233e193c28d843d2b5e1442323c90b0dce1abc13285810d4e1efc32388991c1a015c030864d0ca219743db8657a92e2cb4324889f1ab919462c095d9208d19363df8581066e22d459686170f722c6422c94d9165616ec3a5865d2b11191e6ca87b50c8d19266408b108c8f36543d9874104ca1efc48586e708b117662c094d90b71116658c8b2d16561fbc2e783711e2e11622e7cb53169e26c45a5445996561fbc22c8adb15ee2e645a982bf02ee1f7222ccb2b23922c946268a871ce62c72132c91904ca1164237c6eb1995116648c826522ea0b1e1f2803e84cb09943758a1b0095099613282c70c9a173c1f29239123200fc1ea8f81121624249948d950d5e1b9c14f86a70f662c6459694970b0253642ec8067228a02240c89579082a104c18c88b306d216d432e95891902051644f814484cb0f9448c858104ca1bac50d864684cb1924163864d0b9e0f9491c8919007e0f541328909053e1164006875d0f72185cab985d888b30b1c48c923907ca00fc1ea890b0dce47a4484829f0b9e09942c0845908dd193648c880d1c9d19265f282c68b9f1a0c30986d71ef6408c88d42c787ca24642c08899058e001c17285cf007e1bac323c9070a824a222e7c91907ca0b1c2e7858111320b943df82e1000e48e41ea8f7b12120a7c2ec91450125173e7c0803f0dd649b2163c58111320f9448c82c700c2173c32386eb130a241c34592448c8f160448c83e5058e226403085cf05ce1efc02b8009247200fc71783d50dae242414f85d98b021764a6c8645903a01222ecc5bb0b72450c6f445cf9f0200fc272c6eb19410b1e1f28581058e1bac00684e514364a222cfc5ef15010b1e1f292390b3e0cc488d803f04cb0cc448c83d504ca0b1c4858415025e3d6a2cfc58107ca48e448c803f07aa00347bd890b12121b9c14f8459093611ba2b9cb2d164e51dc2b98af315ee2be457581a115dd15ce2b98c8124b236b22b9cb6517522e6458885358ab20eac28ec52f10cd11be2c087b91376536432085bb0b6a4514459939c88b348e422b86171db24e621f2c9190dda45e21a9c91d0a690d365988ae716822d0c9d48b00855b00041f28048841312447118a3883af2cd4a1d8b33167a2d0422593d282b7212c3f441218002005c090803b0dda0f6c08288571436243c9dc8f7b1222209cadd815b05ca358c1b083670ad6161c1b48459045206ac1cd821d0f5e0cb43d8831300ce1ea40eb8b7716f24b0c5b941d7a8ee0b0c1568649144628846118df7155e55a46c6921115f5056e08283db0dda00e401d830d0286163416f865508b21e141a641218242005c000891907a6286c99f8c1c8243005c000812103ae1abc37386eb0f621ea43d78fed091e0824004858f05ce041c01f8be91cb60f643fb933f06d21a9c48888af113208a40ad93f706261d04033808108de51dc15684fb06a614466ea8b5489f72d5c57d8b69173a1db456f448f801600fc24a88531ead082600b81d70dce02cc00087af0f62007c3d486eb0d5e048401f83d90fee303c006933f0ec2244445688af2c2a51041048a5b072e11be5b88b4915da2d6c5b9876d15a10e5ea3b93f7072e520c11e8c2315624c0c70f43979db62abc5308b27047b352c11e8aeb03962c121aac52f1c610d4e45c89df155e2ac455a8a2114f624fc58d87cd098e474432e8d79268e2dfa129c3d9267d075e090801700020b441a987b10f521ebc00f835500161d8c172803f2c0a21446658c211c76243c45688af11324fdca3b881d077a15ac2c380b31fda0e5c10a846d01ca39bc0d481ab0f4e0d94238836903ae094c5a88b9717462bd456c947f1db6442480d41d78002308417281d716922ddc576872f16f256545428e3088db59b40c941d78002308400b885105ca1d8c73781bd0352)))) (q (q (q (ReplayFast.packedGroup 6 0x16047d840ab81aa244459681e901aa2444132858103421b9c30280d70a620c3405592bf1c86107c3db803f03660f64757882704490c360f481a10dce035448880d70a624d642388605122e09942c080351a0a46f420f93ab0cba0c3472e87b522e6003444c845f1c3a0b4c98d8eaf00ce209c5348649169e2d1c97b8b548c932ca457f8381251a0bdc0a289c510fa221470c45318b021fdc2a68648861b391ca3b830d16a62d3c5a38b550ab222e44148df4861b2ca45928b1d15fe2cac2ac83810a61068618687b303411926272803e8c8738c457b43f791720fda186c265163606840f480d5122209942c0830d0c8513962c084e48c8751dc321841f0f6e06cc3248b110e5a49f457b41b39c8e520c0d94649964e35c411246438b02594c30b8643273210f457f8b2716560e04ad74643a8ee160416f87b711322ca430b86428c8f298486e4643964e2b94595889b105205f45428d8c82fb32bc64e817d0cba38da272c6eb109a139c5fb865b0eca54320d0c0d5122207a448b81a10b020c362a684e50fee1604186803f0eca1bac4268bf68b9f064c09681310b6d139601d8c9a83430684594430d8fee0c34006803f020e13922cbc559149a2a146a787150e2e359c35e88088a6322e44148e9a83432c9458e81a1164114465928b1d15fe2c9c57285590ffe165c5438e3083d307a4025428587024e4ca73944d02ea0674022828489831604a62931f2d0108fe004800b05d23c820f4c0d51222245c13286e711fe07a45968b1b083e2c9411f87b715fe1ecc58c8b29164e58d4572449b810616e211fcb1906e208fa20fc61b0b0246d4047832d148a186c0248bb6847f186c8e4858116522c74590855908f617b40d0823f0eb21ed444c8aa105a646d42da85b715fe10f4033889f295508fe58e86af0b022a6c593889b0ffe279c32e902e83434b6c0d08b2a83d3099458d80d512222cb406a8917164a2c6406a89170dce160413289110d5e1bac37688ff03d2107c3ac8aa121a22264789819509361facac087e109c6193c37686eb007e53b4006823f0766015c615449b959205dc58e8b210ab217c438a8a4f149a340464e91ef10f247d220fcb1b165a1604552841f1632185c5928ac902ee2ca45938b210e86226c2f791f5155e2acc5308a530ede4e6c388441f964a2c6420f8ac8889f3f7432c441f82ee2c9c58e8b21113615642f8963c86172ac458e8df70ab2087e7188ae483d3099406a891712221b9c0f487b50f660c2a0f4d47703d21edc5968531164e2c6444d90a123e907a65968b29164e226c86440d583d2035410f841f098203521fdcdd10e2907a60f4804a86a3464c3ff835086b355e455789c30a222bfa0f4c0d50dd61bb422783fb0ae61ed43df83fb0f6e2cb41328b1b01aa241413286ed07ba173c7a683fb250e330c151829d003a126c1ac86470c862a9400e87bf06b2391cabc83fb01aa16044598227037a07a413e823f00921d042dd8067164e1dc453389c915fe593c17c46438b02190c55085af112a1d94a9946478f7e391c2c088b515360c643f287eb035e16d42dc865d00ce2cb42ecc5d9166244ec58145d986a21596abc8aaf1386477c57f449b8b021d9cac08899154206bc0d6915d0b690d662e783fb01aa1edc19588b50f6a012c37586ed09360d6422743fb81aa0fec10f841f09831304aa989068983213461843fb87f61b5c02543fb81aa159413283fb00961efc57f8b2d113e03541de890509821ecc59387ff144913062c084c10c361ee4a6c95410b6913063df8aff165a16043dc94d92a8216ecb5980670fd62c6c78b913b16310fee2e780d50aca13041fd91991f4e006a2e7c6e72d96241a2b2c90b1212443c376962e8983160406a8f250f7e099494383fb0c2e012c376890507ba0a8c26085b50b6e3154a5f44c1a63e1a2c3208aa10aca1f9444a91e9098a461413e8cf287f70994943858101aa3c9424d87b90eb22a5ca9e43598b023c9413286ed120a0f74151835907f63f740d787e487f72a54ab8800c86b34c7c3208aa10b5e1f9444a827d2dad0d468839135160106be7ee877f0fd10356132858101aa00ec01e86eb1216241cb7e8c4b104e14ec2a095670ca6196c32e931f0d060fec3bb835906a20d6ca3b8899035e116426085738c36329a260d0b90ae6185c29884c1173a29f45c344c18c92428489a4459865658420d7d6fd103a16041678281037a06bc0f3876926ba006c22c86171e3d116622c84c117551166a3b8b2d1ca2116459045318b9e2d52260ce5117522e8445c8e2488b32c7467c8bd714d62e5c8a98b9a87f7035437582652161035606a88590a62241a075c3dd120a057432d8e2f0012002c21c8e0681ab03ac06a434f869e235c44d96c8860b1dfc02440eb8b021a0c12786d72971035601c82650b02035448389092d360f6466187bf292e03ac30d88b51a2615cc18c957915fe019c9a98b2d0b6a19740a295352b9503ae14e83d904ca16040758899060a185c45a85730f6e0bfc19b4305898209943df830506170d3433f40eb87b20a7426087bf04ca45cc40e80eb0c2e22d42b987b707f60cdc184830b2aba4c7a075d17328ee1d0413286af01d62c9c22c8c3d165620a42e78adb15ee1db45b244c18f7e09942c084c11132383402b80610ae6194430b865d0cad13063a08d950f66) (ReplayFast.packedGroup 6 0xf5424787b1001a007c45780610e662a7458f8de1072e296a353cb471a962d42345cb331a962cf2344c36d17dd1a1600487610f4e163421892888cff1d5c9a04651857e56a22b2c565183d17662f38b208acb1b9c59085d9009e1abc1aa87f70002194489789190aca2c6458d889d009e0004592867313522acc5298d9b0caf1ebc58e45d986aa013c00086510bb244ba328c04f00021d7c42786eb0dce0a9c15190f30fd21ebc9504355809e0d54000891922e90ee620784152672315c13f812f0771193e3a689d086ab0d54027801886ab0d5459546498f5e3fb21aac04f000215943d787b106a919162978d6686ab2c6c59387ed163a2c945728d4b0ab20d522fecb1b0bf72c9c57f809b15c917664888b2c8acb013c58f426591d20994472451197322dc45b08f3516fd13fe72c8b7086a30d4432d44f98ffe2bea272cb9715b22bd4a3f8a9116a10fb68c2931087672e946688baa80af015c00643598e8a231c3e343518a7a10c4717434f8a36467a186d5a70c5a4c42174c4ff09f21c3a168cbaf0e8a2e92167cb251592565c58d42bd922a3e72142c01f01b909967438d52846f09fca7f421d8bfa23a20f3d6f510cd06ce3c08048835f563459d40ab961a359c582404f809e1ebc05541a18bb22c941a88aa9156a0d644e5893f15fe0e0478482851595026e54c8c750755013e05582650b02013c9f286e718a64d64249849124c6244404d817d183645bc3d887a903ce2cb20bed2f109da38bc0159282813702ac37393590922124c2c0846b02fa026a027c0ab04ca1604027875f108e05f40d686eb0dda068401f93a129161ea40d787e2835b211c3af93b90a620fe424a90f3279a0a9c83941a1809e05f405585811836211c3af86eb0dda2a8424785bb2afa015cb3c417d8156160460d854d0fee0b9c272800d183e313a027c0ab0f5205f402788af009217ec40e417d82fa013c05582650b020684ad585b50b72207498f81b3083e0cd404183b305d2358c0db81ad05020b3c01e8039091d06ce2c081a10b7205f402780ab04ca06cc298821d273242e40048e2e843b160417f80891132358c9ba41b38b0206842da865d2b5605f412780ab04ca1abc3d8947703650686459804e82fb1604127804f04ca068410e95ab0b6a19740be841f066a2cb4288864916a105f62c0824f034208742da931f04ae16e432e82652b5651dc027831901560af419593991c8e42e417395bb0cb622641de84c7165a2c6c58e8b2b164e2c942ac88b91bea20bc3a083391c6e05f48d88e251562278c2248a7b0f9a08a40ce823723c626dc1b4895302ea0fb215ec3372c2a08960448342843b02ac168804f11620af20d0c0ab0342554ca0541a1915e013a032c2df1f8e0e641378364809f02ac3d4804f00ca068445687bf0c89079e2888b1a8343160402780ab00ca16b4235821d2985019645a89110c89013e05587a901561ec40f3822500ca09942c0830d2b5616d42dc949728ee19740338b1b165a09941a78ab11bee02ac13285312236160478b8b2503422bfc54f8565009e16be01c890f02ba38bc32d800b0ec210c48394565891e00fc944800d10a64b2c3b0843113e10c360f38065223609942c0830d0ca65adc263890b121e2444413949728ee2cb42b28b4f16a22d1c5aa855922a643b22b2cb271656226c8d58a7b29222c62186c06503ce0c34132911b0b021974346949728ee2c6c456890b120e0574413865b098e159457d8baf174a3634b7a91aa8acb0d3c5588df714f63634ab48c4515e9013e41388671b1a013a186c26501560c34298c85127e90c3601f88532891079e13280ab044a1ec43578065223616040f395ab0b6a51dc32e81b3a92e14c41a781b315662d3c5a5927b168d06ce1a78b2515622acc6fb8a5303660afc6b38b1c83cf02ac11286eb0dda1ec424786af00ca446c0f392b1153e3cdc60f800d061a2444b45430d81561d8442982830bca09942c088ad267e0a9c3d384310cb2197498f8257163651dca4b830d0a6313ec5d2430d869e2c945598a530e221c3c0b781751ec5079e05586eb0dda123c35782650b02079c01f88ad0f7e4cfc1d9881d2db64c7c2dd8067163651dc7238f17164e13ec6ea8565220e50dc58042e985d20034058c7611131019605587a9044a0194058821d8156307c1ec88ad267d03565cb8b631fa62b62058c581116a16d44818d6f05ce0b7c9cc4065844a0c3405885810156446c2988581015611ac13280d50b5e2444032821c844b446c05582650b02186c11287b11c1e1bb400f8951236d0876488881d0052079c10e93752ac10876168890f10a2087401f45af81560b4415ec46f057902c63d880aa80cb160400482e7020e5afc0588c250b5e019210ec10504390c36112911b015616043d8830d0a635854283ca9f06850c362c085b50cba56ac13280ab0f164e6417395bb11320ef41868b57173a2bec5d78ba515be2c549a88d8907550c363a085111fca2d54581853115d1089688d80ab0f1609942c0861b083e1ec4ad585b528ee007c723865d061a5b1c48788270a0e08947f2864996aa2c0c57487450a6322e48414225869629841128a85193a44d4a9f430d8b9e46da112d56910ce21a4942947f0756013c57941e98e8a34ea0d9caf315de366c57541a1a27644d459e927d15cd035e18d8ac481ab)) (q (ReplayFast.packedGroup 6 0x56ac8de84711222519448f8b2f1ee20804a4382271ca206b2113cb3116aa25245a941ad835a2af45368793165106b64798def0359080611f957f001900763d88975115e1edc3da891d123e2444302857f003a25c48c389512b56197473d88e111ba116487e81dd2b262254a32820118a6177c35785431e5611c48de86f90fc200e4728825529360a041578227059a2d645cf8ba716d62ec40bb85590fda2962166d4871329089e5708adb15b22b2c6758e00840325c48c38e7b0f6218143db895112ea22bc4709593112a07742bf801d21fa1164ad58e0f0f6a247448f89111a6600e40b1820126b2089c23882cd1ca2265c5708adb15962b744a4cceb1291265ea4d94650cba2cbca438995035a3a3c55e8a6d0f262e3c35a8b98932b3d0455e8ac114da294c3c98b991fa62d924b8c7b10f6e1ed44b881a4930b2cec7e98b32834b18142bf81a492eb18142bf87b7116a15cc3da87b1065625444b881a5834a314a4b8c6050afe25544acc03b02c633949ac4955a5da02b42db80090d3e11a24a8c57f0b724e64029800918a657fc2ef449b8c36161424d48019002483248ac8e9102e39e246dc9fd1452451a467c1cb0ffe132a463c4f317262e7432f8b78917300dc5b085f715ad216e5878b8d172e15bc32f927290af1b6c9b64825923a208e47388e5073e39e20e7ccb7142a073c17982d9124e0dfc4a5480da30a4532404c751011e238431684610b791fde4508cd88fb7363455b8e8e8fab058c37a47cd8a2a1a9237dc895112e10ea37ac6f5009e1bea3d6c5190d491e163c787850b491e3e2b7856d16f91e16279865f172512ae2558b888eff0024059477791ca144c39f47698a76151c39e474d8b0616140064733864e3d7a396c7b5003e1bb6048832d0c364c6407346eb981e226236bc56f17291a4e1d3891f11cd1a2e48e88e711ca159634d862c8a630b7c18891a10122345a297c759101e14bc2a287a110ba46f4ad6452f8eb21f843f18431237a53f43d6878903562a2c9ca858b276d11be44b908e87cb225c36e93c8872f325493192ac86a70e0415f90c707d50b1e58c91a715fd082e02787e9036e082c96c803d00724d12160c5db0bbe1bbc378805d001a00fc4278d58843721344238496842b1d643aa878903c2076c16092de835b1a3434b8b390d6a2cea0bdcb7b04362e9a030c7450fda4fe46c1404f82f6018436b8917009e000423781ad058d05ee02780610002583c09086d706a6245c483882702f608543d887a927ee1a4ca3b87af16360d668fa9385155e2be457a8aeb050f29846a5421580c21b5c48b8907104e013c00081212c1e2cd45a087ef0f621ea43d796eb0a5e1a2a0bdc0610dae013c00081212c1e0d4c596410f827a043c0bd41e7900a40e20d8d44f1dcd06b6429890683431d5c9db4061809e00043d4806081cb593c57f40618aca013c00081e7108e241c48c93b90242018494580e50b0e0e5a072c04f00021ebc07240eba0422cd2072c0eb009e4fdc2b2800103ce211c483891902424ee41fc83bd0ebe1eec0308627042a4a2c1ee849502ae43cc3d888ad115e41cc91d801f035a039400381b103524d8458f87e31cde138c3f59579154e209412b8b1b164a19cc78b81a083cf013c00087a903cd08560278121000211bc48c853083cf013c000856503ce08542c3835901d651dc5e583e4842b013c00087af009e159410a890701d60a1a10ac04f00021ebc10a469392aa2de2143c82728ee0a1a2d7d41d2c4d085602780eb28ee08541f2c827050d08560f383e5007603ac02780010aca243c1de816106b2224c2b588970b1a163c3d88495003e1e9cb8788ad115e5b1c737821486b300ec02785af0001079e0f3804f000201842b28237999600fa0f3c1e7009e0484030953883cf013c00080610aca346448740eb809e00042b289111c76242c423872d0f521bb4396804f0002159471d88471222242c07588970b1a163c006823703ce29d41d68d4883cf013c00085651c76211c396882707ca1ec46e140eb8aca2444485872d02ba0f9402780011c76211c4138ccb0242018474180eb1c5e196c32e8a750d26480c00484c7075a589c47382d30fd61ebc7f681e70dd60b0c59283590f622c9c4508733177a231c3a287c714f228844c68d8b16390d6619683170f62019c1ac887510ee22845d18b6315ea1f1cb7a90ea86b33fb41ac8b8116c62bd46bc903721d50d667f687330b4a28745118c411bee0d64ab44733911615b488e8b5c83cf2ddc59a8b730e5e231c0f391aa8e5b013c00085651222332c030803e846f2394474823728b91ca60828e2e8e4f2d4c5b290eb15ed1c865d58dd316211bb62c3816102ba0d444d046eb96762d0459e835d16651b9e843954f23351af60d881fa8d4f1d8c54e447f88fe1a9a35cc86910ce3f248ad46ad8fda231c41782331b1a5bd462346a78d72437a342c68b168119fe3538b54891f05dc567435596e22f245cb40618aca013c00081212596214c1518e3b120e01842c383550ebe51ac3f487a9115a1e3c28688250bba19540149282872f22b42ee40618aca00e4027800110a6048496582a70d0a00f41cb8061146a43ca1cbc04f000200e401e8c0f0f5e123a030c03d009e0004429856525960a9c01c81210d0a05f471787af007250d401e885325960a9c33f89071c76) (ReplayFast.packedGroup 6 0x16f228bccb1195648d416f839d198e332c28b802f1042024497045178356145cad58ca1115e2a7a66cc09117a9332e45681aa998f06ac65592351222247c48e82df073a46b41b2815d115e0c44298916d0a1a145c2c08653230e3c9c1f14cc395b62e646778b64996332ac91a81ab073a00b44578530995706ac488808105be0e742d79141195639ec13788af061d32ae65581350b3132ae04a8599915e0c420d5c39d11d216640d5804f0b5f1a3400b4599873a239c474851918ee0b7c00385af202a00bc2cc8055262516be0148135227906ae1ce88e711d2146463b82df228209cc73d802f0b5e04d40d5913c81030b7c1ce832d23060c3c18881210116020447d826f005e32ac473851911d132ae16f839d065a0c4404591830242020447d830f035609bc48f8911195600e41288bd5001a1d94017803b09c21f8442e87b10f5248da655c2df0216396c1f18dc691f70b7c1ce8caa91f32444597487d91f621f447c4c7d98fa367254fc2df073a0c3c1888a9f246e0244655d33d2359328616f839d06564d3cac983110a62022404888150b32042c01c815d04a246b264dc5830019324691b830e9903228432f8fd318fb287c7314c7785be0e7447388e918de327c40d812b283a076c31f4c759656352c5934c4d92220c9c34983a71db248ac63a8c4d124218743dc4c75874e1a4c193891126ba314664f8c4f8f0654a2626cc450822242c0988f5a988b0f5c1ea9143082e09e41654c3b91361ffc75f478da4961e3480f4c3782ee17e438b4c358d6a434a617c6dd036130ae1d688e6908b2d8c3f68b66834f09140d34795911a0b5c16c892f2016256c4228794984f23148714c21901e1d648664915922a208a60fcbd511d527064e082f4922b302448a4c1d8aea23043628dec9823293c51095c0981b00a412292fc980316d4320843a97f34e2c6174bf7924a22d25f5c47b2372334a01ac543091200d25f4c1370d552f9e5a38b050b261bfc5678be5009e24445af8b69297a570445d8cd51bf92f965b58b05168e164c37f8acf1aa2005c5af856f0cbe1ad49394bd7a4561a4c5e5ce870f592f263f99088978b01d42d24a81889617d42ac8cb11a95281e302832d0dda023c54080e301ce247c68548f18ab21db480f8a07140224fc543935111e243aa5dfc7350e7a2ef6098818e907b134441e87c6976f461409b87650f1214542158c77005d2ae62c1845f0b7646143c440039176000c02290af018214a426b4aa79176236a4fec6bb0d62236e597804f16451ba60ba811307e513f63028587230e16dc0d284a325da1ba463f42cf965e2a9435a81f39fea2b0208fcb1d0f162b2459285f90ab22b9478b811f0f22407c32e865f087a461c58f411f95922c740088203164a17e4594855913fa281c5018a0118e626044d6893f14a22a1c55288db16360afc78b81771b22406c87588710f220b3c90d81f3198a20cc27e811f17b52a965948b2f28ca20c435a88c111e5236e5008a8713fe31ec6578b25163a24645508b2b27da2cb446d8b1f0ade197c6a596e1164e0c9c66f8693074e327c3c195dc91b7246430287b91db22544232878119e9167e46d859e954324647c0926f22f51e4615f8559002205dc38b8a4f14a2269c5008df71b2212c43c890e4952322dc41885ed15221aec4458dec953706cc1274a97a5b637d2548d1dd19f12a062bf861b0dda107c9d691b50a2a1aa253ece33177e4062539c89f09965c324a0c613128129a601486a894bf23dc4798f6b16560ef441382df0ebe3d9452dcf212a791a261b7868894b30ef46e34a43969e2bcc5218ad6948b2b545a68af114870c8473e4a3996fe2e1c3318b7c946f0b846b14a359cd22c9a512cb1f02ee2cbc591894d0cbe379a4f8d045009e1e3a4e8c745165526c658d91af165926861b2835f02ba42b24cccceb1631265e87785a7132b2da42258ba48f1f1e3c58f49758cd250024b8c44b12512556334945a929315d459148dd95a62dfc6d08b4a8c0f2d5c3348b488a3b0dc446b44a3834a339401d92ec88b744ecae59080843b1a5c10e4459815a058c2ed40a7814e10d65958b1b163220ac69c42558afe177c2ed816312a9089e4ac92ec835b3a3c58c40a7958624fc5928aff15922c6c8658b18803b25d43da87b70f620074303891d123e24442bf80a71cf6461c722843d011a020c017851708b601240068227035a2e7c5d38b6b175a2c5c5d885591cda228c3f6851d24fd089e2a682019cea23aa0d6d48728ca2c7459284350ab22a1c5418a0118e636bc11386af0e0241849ac40a79222519448e86050afe06b42ef85db014e02a4357820104aa521c6d78abf1bee2c745928435844635a212acb9f174e2dac5d68b1711460952100c02917aa08041f4c0492b5508060148bd51eba1be429f959d040109563a18559176239b43f68867150e2a345308a6d14a63cc43c9843d094619748c341ad805a2444a32891d123e181423891bd1462126c8c395ab0cba23740d683e91ca209545cf8ba716d62eb45d885591cda1e4c3f68dca87d355fcaa8843500190956a328e51290e2c9c12a8227844e0b3645f88c11721089e47988f5044e2d3c35a8b4c84ab2af455f8a6d1bee1e4c5cc8b65175215643f68866844f2cac5918b1d04462c9435a855925760fa49b541ad805a28c48c388dd0c0a))) (q (q (ReplayFast.packedGroup 6 0xb9c9044d25914e31f2691cb6916c6053c5b24c7d96ca31f45d04d1d86ca0d7c0ae83e29a332d2c5a78d17968e2f1c5a94a4990624552507d55b0e1e03d428f8a0e8b47216c2d18be490b72b6442d8b508b4729242d18c811615168e2258a490b4632045a64a4998fa2b522d1c07702ee29242d14d0b9a9a31ec52692732655342674388e69a0f33346188d05999a242c99f8e6095132a243874cfb958e2c345818c37160933d65cf8b59186f156461b4cf394a63f4a178d339123e0bc2043c61319ba16dc847808699df00ac0ec912b06c11e1686a90fe8a233404510878f1fda14443c295c299ab33548774ceb913a15bc2fb90ef0b42480403a806b2205324e2c68c9299d30934b314ce18cc637e475f4cdda5d24de2665c0910d3216da663cae110562b72662ce790e6a35844728513104132c6691871b09890cbe197803e995709f40f24a598ebe211c52c90f299532e9c5cb86b51719234e6a188d28e5f1cbc3874ca387a20d7a084d2d905460422650cb230cbe2c9261fc1651ca903ee07d865889cf328c27386e50b0e194c09588490ebe3bdc5498bd5067d30960278b7c977b2b4c5778b5d16da41245c040bd970e2df451c8ad316122bbc45d8dfd221202f248dc91b22e909b613682ca971355f49ef865894bf2ef439a4a599d0a1fa24fcd31f2d11261e34b88e8930323cc14b88f6907f1ec403647d78ab2198c6fa45998aea180a2c2d5cd122e3e041e6c03f0dc249b2167c00116462c745948b1f165e20c41678b25079a2c9c2e085850e86182c3eb43cd963e000459182cf164a248c2cc83cc8faf1f5c59045998bee17a483b43cd963e000459182cf164a248c59788c1165220c4a328c1d1642182c2cc8bd91b5222d4596957b15922bfc18c8669002201dc8778a1d1446289c5108c731276260455788f5107e23540f38cc507990b3e2ac865f0be60b3a3ebc56f0d8a3aca352c91d07422c645979465165220c40d68ac3127e266458d87b515ca58fc3ed86a515fd166648e849f0c1616640d8c3a126ae1b740d88921250e18feb5d93088b33182ca328b2f123a22d45948599164e1ed4572883107422c6431f8aff064e2c6c3ed86a58fd61a2a31fc91d07422c643da88a500d90e864118c9f0d3a0e8447445998ed6161658e8b2708962ca43a1859300022c8c2b7891d116a18443dc8ac9065617dc57f848300ee088c4944533965e2c8474591548a631b148948a5e8a2f21841f9448389060dd448e826f06d2245472f8531138e322c4e28c2300ee228c58e891d0a2d14c62be8b1a8a2f112c82185f70cba169c472888b1b4d120e48e861d06ea1edc05a82eb066e22d2137c8e90d3a40520d5cb4d15e22a645c6414ba26e1f8c3f2869b0eca13aa040d2871212151c4854065864e3222020c39d05be06ac28b804101121662020c06509060ef40d580410f16100c28b8911123e247404082df073a09bc033892d00b2014c72d889902960f8c01d8eef27620c362ee860d23d906862258ace829714cc0a540658806145c00381ab123a0b7c1ce81a1061a019467b80590b310c360d5839d05be145c02a859880cb0b7c1ce83650c7e00a418640418806145c0d58911123e247404082df073a01042c5889900ca06843ab8cf716a62b6c5d68b7517322e3ca4381770bea197c35a88c10e2229345258a1318e6030443e80e914b1019602082df0a2e162c44c8403000e06ac488891d01020e7486b806504de019c496808506ca0c3431f8bd50ebe48d456d8bad16ea2e645d08b8f0cba05dc2fa856f11421ad49c6430d805a09cc352923484df100c28b80070356247416f839d227a00b401486a50619019624185170b16100c0d58911123e247416f839d1b66181400e83e1246e0f8c1b2803d00b64762020c4030a2e06ac488891f123a020416f839d00822d2c5c48b8300ca120c5c083bd0296022470683110ebe0cac5c28aef1d163bfa0a5cb8916fa23045bf8f6d26022db432f88dd149631cc74588f680cb020456981ab123e2d2c2018b7d123a2dfc4888f6d0a2e0b7c1ce814b03421d5c577930116da37c432f806311ba371c52b83bd28c501060d5891f00ca06840208b1a8343145c0d582df073a16140448db3062207844588e7b0b6d010604081ab123a244428b84031eda0194597804100120ce4594826f077a06840318ca880cb06ac48e89110806145c48f8081073a435c24183bd00ca2cba201c5170012001c0d58911002e16042d78c2523a255c420190128907145c00382df073a32a402a91e5227901967b6804106720194137d301164a1e3c2418b2280cb22a4004800705be16140448db3062244f419588b1005a09f413780650b6e268407481030cba0f8c01e84eb0fca30fc59588bf115247e455d8ac3142624fc2988af10aea18da298ceff26a22b62241c8a91182446455e8abb158234045098a530b8e2c7c8b3865f247e556c31b86350a4203d4210898713f23dbc24145178356244448e808105be0e7465592350a2e14c4650831100ce02544968e8706ca371c3eb824d001a0ef409088990b122c84299d301164a2cbc58f8b23164e197c88c88a10a65328645781aa8a6314c465592351036203c1ce851703560204496863f115e495a298c39d05be16640d54517995648d40d5839d0a2e327c40c80910a6243ec4588a9f8f0e) (ReplayFast.packedGroup 6 0x3bc5c64529aaf20e7657f8b2715ca072c45182f481570afc0554127923248b202ac7ed1b1a3bfc43988bf150a29dc8d5857b09ea220c5418c7310fa14a462389cd193a189c36586290c6238dc02a823306921a245e040558fda36345438a610e8a3bfc4398771037a22fc5428a77188e08a446f8b2d16320b7c1ce90fb06ca015409388fa91bf4e9c57f4815960a352c58347cd922e1b7448387a10bc11eb65758af5158a2bb45788afb15f2112c2fb93b28f334c240158131256d068e3a78a1503461e620d0c1a115a11e4e1df83c106da4e023bec3c3186a3f9c80d4779927a30da393c8e90f5a239a2bbc3af1a11159648f83a71f521a4c80a8817176d154e6b0856504dd07ce0f990d286030c042bb45099a0a333493241b19222182c3d981b086032c7c452830115fd138640a8a7e871f1ac45e34347934e28046fb89b286030c04abd4303989e1d52180c041071e1ecc3d487b50602000400f832d1b56183c48f891d12220c0c1a390b309c21f3410a44e18116429a1a3c759101e26641b4862d165e0d1c28484e1215245bc0ed8bbb19ed0d1e43d887310ea1f843f38827045206b455d8abf139a37dc59283470aa62cc22ffc491276d0c0e58f8873164a2cbca4383030cbe23e2247c11f16510c06180875d05c20f7e0ed9257115e35e41d78c9f0bfe1e22180c38f06020c9c1ef87b30f5200043da90e7023f2c6c08f8b2287bf1ea4180832712261a92180c38f190e0e3c5dd87a900021ed43d9804106021d643ad87790efa4ed4a608693278e22b4472865d06062cbc04091ed0bc61abc5948b2b10520f7c592445d96762cc45658ae716663c5c3c843df963a2c7c6ce8a511bee0f7a22cd0eb16350c0e477899908b90c061c78bbb0f5200043da87b300822264171800d12fa289448888ad165e26641818301091e197422e852f08b2177a22ecb1f10e621d42d58ac114a62c9458e8d2d1b390c06316830111be1172247c3170f0623aa181cbbb10ee21cc43a806706063624859848f290e16ac04e8abd157e177c5368df708e22c943c98726944b0b8c5218a2506064df44744a25862e28941d78c9f11c9290e3c1830111cd289618b862d230a117622e878892fb0e9c48f8cdf0d264df43c1831692ef1ad47f748f996722d345af888f15e1123e58f88b910ee21cc43a9487091e1abc2ed847111f225f44bb8a6f18e61e4caf785aa91f3290c35a8a44891f521c58f88b910e621d49938abd157e2b044bd8df714a6290c52287270cbe3fbc388848f168d0e3e1c7832d11f20e9c48f8c5111cd23e647c88ef008226646ba887910ea1ea4000946d1eda2af468087b31fda47ba1c7c7a911f22c840208d7526020e3c59286bb11de2c6458d8001144a2b221c7cb211aea23e4020891f1a4231bc59288ef1eda0f9c58f889d114a21e44398f3b15762b044e68a1314ee294c58c916916463ebc91f85510f52521c5958d8b071d23e63d48d75008223e46378b2f1aba1ed462680811b4349a471d8d9982ca1bd26bac91d0d1635d41d78c9e9b2b23947f488e69b134df400480532c02560a1c7cbef1f2a254c4ec887b10ea0e3c1a480f11b11362e43b88750fe608bc3e44d8990f621d44a589531f56255c4ec8233071e0d1a6bcc8e711d2327c3c1941c9227244c1d683af193e31da489c9131ae931de73c913698df31dc4078d6118de17fc09b82149aeb239c474881b1cf1030e37080c28c7f1ebc9ab860b0dba30bc6838ccd0c7d35ce8fc8ab7201d35764888d5992162424b6c85478a8e1bd26abcc4b0bc1355655b8d8298331ad460c4d53977658526a7cd4f010a03f41888dc702720c9c9f74d4f865a4d92655c12d1947104420b829d05952ede09a83270f6e3c6253fc759101e31bc4728137005e09ec5db82b8911f43ac55b8dee902b20544728c390a2a3082372cab711e5030e371803e80ff21dc4398cf91b324552021c0c3018a010c03f45019142449c17c913105e60b641bf89d2839f0c6c0e58743114232bc65b8dad28f6449c17c8501088a22244478883039d10be48e88e487c737e4468430d86623c420f2c8930fc615043f34035806a0b7c0f2830d0ebe22642bf8bbb19d2093449686e50621079616f803d0496396c1af82ab07920f8c18a83111162153444c842f03ca32ac3b28605005a3da409084ea9163224c2c4858709cf1f8c3f4850d09d510be01e82df0a9a22642ef81e519561d9453f802d09d63da21f1c2df1cb60154496857f1e4210ba186c2df061a0c3c188923706be0d940ae84e7007d0c3601a82df0dca48dc1268315177622643b2800d298201541b083e3007e05941868c3e87c700ec1f186ef24de22c42ee46e586be0d9468e815d079200fc377884d24de22c42ee85e1112614f43f444e780aa049c496810b0c0a1b94977403585be3ad41c88327246e0c441af8ca306ca0f3c01f8055024e24b41e4810b0afe18142ef84e7006935267d085c68613224c8cf83090b6e14542dc4d45857e0842071c61b065a023c07149b3857e38c43f5878c84b3197c5ca404d8e8611142268a6d0ade23044538e911062334c4c688f303462aec5098a77018218d40268527125e26cc50684d70fda4aec6238d3f04b134964398d248e5f1cbc5b84d3b910e222c2b78b8b17262d7c8968b8c9a5f293c5268a21193a265c92d90f085cf)) (q (ReplayFast.packedGroup 6 0x28844e18c7311962c4458b8b0120d21742465c38100ee15f42d282d50bee2cca06bc8cb159a035c56348cb91960c7c18e8ae891972c0c1908ae28b37166c1b34815958e2b6c5708acb114e4c2a2e8c8a71bdd11ce58a8afb20922e921e5d3090f32063a10cc30116f62dd44539548823719a49e88b0b172a2ce4453811a841f2d245668b470bee11ca0f4c4970a6e00ec5df411f8afe161c2c48bbb0ad6224c10781e9079623e408f860b185e1b74983928b250e587208fc1e90afe083c2c38dcb112615ac5dd83cb11f21744618926f04321ed408f435d86ba2e322e8c57f041e07a42c38815112615ac5dd83cb11f20ef49438ccd0fd6174458f88cb01cb039458d48cb9b96232c58d45d1912615ac5dd85870afe083c0f483cb11f2067c84692690ba2241a465c8b92af20c0481a8b3916762cf4599865f148d20562c3857f112615ac5dd820f079623e42bf8587118e0c042b588cb102a293c557926f0a1230c45e548f98602244448b8901118e23e45278aaf19f614245e58815049a1f8c3f588d1226a22ec5a64bcb9a86585a47fcdbd21e1232e51088ca91f3288448b89111197231cb7043cb841e15fc2c3856b07961bbc485937b1222245c46388cb102b231c5278aaf19f614247a187d79bfa2c6a284cb5715be2e7461b8b68879707a4107857f0602161c2c58589177615ac24b85091216243c4888917118e22b42f080ad07925b642d883cb165914be45d87d688e72d245668b0308e62d32284c20f1776225c44985d10de200fc2848909116a3d6411083368a131b742bf820f03d2161c6e586f10d5e0c042b5891111fe231c1ef852f29b63d0c2848b7116b62ddc5b7964d0fde1f5a284c509164914be56f8b15173a342c5bc450997ce110c9398b1a8887473c56e43df97764d2c45841e983d2341422185090f62245c488820f0afe161c2b587a907bd14262c585890bae1bc447f95b687bf2c8c6f088bb118e0c0448793b9104e1eb4a3b88d11aca2c6a0f4c7b103d222b448b85870afe24444638903041e162c2b587a91bc20f7c61883db0927124c05685e087bf0c041e5cd432c2e232c55741e9841e1ec419b88b50ba2083c3d88337116a182c3d48d1f1a0e241c41383cb03d22e5c3f68b9a8797161c3d8857f0f522c8c47c86ff163a0f2c1328bcb19990f2e37f83011bc251dc3eb420f9232142410a89190afe161c5dd88970ad6224c592820f0d5e174437886ef1c4200fc18c8f8107aa24241528f59037a2c8c5958aff163e231432f96e1143a289c4f689c9159203046cf80e906ce55e2107c57f042a2c9401b89190602161c2c588931216033469583d707aa55e401f80ad24de17845948b1f16462cac5648aff163a15648e780772b822cb45118a271846280c4e48c750f6a2b9418f901f041e0be421e8369037a1e2447488b318890b3640a8b0e842b24642c595cd0796182c36e92a92446355a0e0c2151032206c64f852f0b0e1ea43da81c1123e123a12cc25916f5070610a881b193e20642978893112e2eec2bf83df0b0e15ac3d4819f17ca1974a328b2f1a5a521c16681c111e52f9610a88191126225c5dd857f07be23a4647908c8a5f247473c88e9025e4e4439c42159126225c5dd857f07be162410a891d085e239c34d8e7904f60ae210ac57f0b0e16242b58893033e1ed45f288e5116a197469483190f1206f410a8ec92af22c9458f8fe312da2bfa10ac3010f52372c10a8ad7169e2dc45b08b0d15e622e403b8cff0b4a322c4d54215806e1e3410a852f16922c0c5a68b590d6a342a5f2c7a90f6a247c216421595a2085456e478d97ca2d6a297c1771cda15642978af115fa306457c452f8ab20afc8758a87134e28043c6442d8b0e123a10acad515c2197c4628db2833f1ed43ac880f0f520854000852f09c2244448f88ad123a067c6ea8bbb0b12162c21694fd21522a2c0f287e309d62174015850b00720aac08585b12dcd10b62c48bbb101e308489f842d1a5239d4859419f901e1d648de8c21033e1f826eac5db0bbe058c79586f90a7e1f82297c21518de244445788ad0a5e495c5dd8cf70bb6177c1719170842b1ea440786050afe24dc67b89111baa461c4a88e0f008208526eac7a90eb2117c0d2805d001a06dc05687e70fc600e49194dcb96a62b6c5c78b75173232fc5b28dcb0cbe373e50f8c369b972b6c5c78b99273e2c426e4c9111a0d370e6cf8afe9b8352845a24db38d6a229c7f74da78eae1d7c33f4d8b89a24cd26c4cb5911522d2a6bcd12f1c52059404086f48523184c14888b49a972b2c2fc8b3a9a4f228c16a898e9a13181412a4ccd91ce39d46ca450180ee38fc51389c90a0132fe5c7856f16e9321e5c6856f16e509562ed85df04aa058c628d2ed0b71313e4a48b20988f2bac577886515ed30d65938bbd95fe2b9458f8ac920922c725dbcb0716922dc45768b3515a22a6465f90ca94ff2ef4584426b96022cd459e8ae704d62cca522cacd160641245a44a43a0d62c3a512c90902ca241a4d9c12b22b20d840db825092fb2e3c5af8a4716dd216e654885b16e524f65748ae315ce2b1483d8aec83d316fc5cd8b0d15e6349c5a781e9167523ee57f8b2715ca2c947f18b1d19762c7a47cd355168223245c846d78dae2dea43ec32b06210a1614286248d132c748898b208c632e0c3628b8e81df) (ReplayFast.packedGroup 6 0x22fc5d18b8517522fac5b3847381663b021e7c3cf1112221443a847317462be40e5877506363dca239c3cf111221d445f8afd174e0c6c3f681cb1ee63bc2216c465193e4fc21efcb55117e2d621e7cb13117e2c5a0c1c04f0b5e048417288e90c36301c0c1864c806700cc48543c9857e1fb432283aa86bb2cac4628b2285e3244492f8ec907a6146417843478f6e1842135d3371cf6206c8bf4263923a0e8212cc8c11fdd091e15381fe81d30c0437f8f750f16537410c8b3312ee2ce206ac0d501d22f644918b24836302a436f85e081d303a43c580d5048e2c945728259123a06c4352861084b32c6c15f8aff0636161c591857f163e03543078b2d117619a41a983bd04b2245c77342598afe2c7c2c38b23165a19a458d8aff07021e2c1808b2f1332320c60a87eb25b61abc2e842478c1e329c3da8b250483247448b85c0847b13843dc40e981d21ec459440e981d22c9411e81b101aa183c48e88b5063215fc1808b1f16362c7457f8ae516522cbc15f87a9164e112c0e5857b1656245413789992af20da49ad41b1923a18fc0d887b8847b03a457f8ae50b0e2c6c5918b2d165222ec11dc11b03f31ea459341739222347a08fd42f1161046e18d8bcf0702233c55740e981aa15fc180858717b251842128923118e2e745cf8b0d17322bcc3d48355172e1ffc53e40d581d22c9408f8b2f0afe2c7c2b58bbb0b0e15fc08f823d006e07e407480d515aa2d7c08d865d118e247c7d488e911ca2e44647882b10320d7208dc58716be15642bf856b112616fc6a68a1d144631ec6318df7149a1c3c38b86c10d7e05cc08d8af10f6a1ec46548b8f12fa20c4748880119da21ba08dc5591a9a31ec526871702e61c3c35f86c11446280c6fb8a1d18c60c7c82480110962407c5c6841b087a111c08d89fb2062229c418879510ce30b44b6411b804e24d441c826281ab15ac5dd85870afe047c11e80e904821ad432f88c1006e0c040cc80d502362b146ce8559149e29345288a21142637dcb1d85a120fa18d421f8447000a249c508823b1295046e35a865f2b8231ec5268d9c81ab230432f86b501aa00dc1808acf2b82287463d8c73149a1c3c08d88a71ff1046e7ba8d83130a16545b340d5806e0c0408d8a1d1446289c63d8c73184627245268d9d01aa2b3c575831f1a6e0eac7ba8b670b2a09aa120c65f0afe0c042b587b50236287463987b10d6a197c4608c7d1a4a3faa11ec037060206645638b0b160e2c1458b85591182197c35a8fd31902293c5268a51161e28845098df70b42169431a843f088e01d40358005124e28444a5823b0f6a2b8a11dcbc904c620dc26b41f981d2047c2bf83010b0e224c0fc8b03158e2c2c5868b07160a2c5c2ac85f50cbe08f461b87b5149e29441a38ae283f303a408f857f0602161c2b581f9006e1e34120823b10b62c7c11e844b169a2b542ac817700ee169c63d8a4d1a5a1c5211dc7b5047509065bd8b9515c209646088cf4847b197c35a85a284771ea4074842c83f303a459241eb89e633546fe41e99ad62b9208dc037060235342d081a115b103aea3283012af23ee46348f7525020512074c0e90c16248c45a83310b1603ac49087b9023607a436d849283d307dc5dd8897112600fc0fc81bb291608ec2eb8e792612101c7a9411b83d635ec78740eb8c1603a449181f7116a0cc418c811f0afe161c2c585891776225c2b581e90f5208f42eb86db007e56dc08d884b01d508f62b5857f0b1602b42c38bbb112e178424987a1007e0f7c08d80eba8ee08f462d80eb0f5908f656f8b7908e62da2075cb2301d64a5c5578a610d0a2c9c11e8aad162507de01d81850dbe4c220f4c7b928ca161c18c857f0602162c2c48897112602b40f485e1237a125c29b83ff0e7a1cd4203818b2302197469486ab06c21464abc8789229206f458f95012a6e205455789c31b8507a63dc94650b0e4b742bf83010b162eec44b856b11261abc36d803f023655e40f483df104e3d640de8b232a02086440a866903ee1e0c31a84c7229107de51e8a1313862aec6cf88f3162d07a6180946503d22c445d6806d167d07a6abc8b2f1f7e57d20e0d3cf080e2fa49c7411b848e0f3c1b3931506bd03a60f486db0dbe00fc3058bbb112e224c07487b10f6a07dc5f3891d116a08840dd8d11269608ec73c826481d307a436d86df0c16047c08d87b9038203a208dc7a9179503a608f803f0d5e15fc2c38bbb112e15ac08d80e90b0e162c5dd83df20ca16c498a8eb881d3046c123811b25ba2cbc5968daf16462aec64e8a1304820da41b280e90c6e181c3348381160d090659690f1163d07a6305811f0afe161c2c585891776225c2b5889317ca07a419b88b5123a1ee408d83c90bc246f424b8537007600f42a2942f03fe312412081bb0b363472120ca8b04821c141b09181021626cc39b470583b21c121e4c0ad079205849ed83610b6233bc54587058e0a0ae20f4cbe50c16162c2c487b517ce24740f485e11bca02b25f3c11f0b812f963d487b1179715ac2bf8c34892700ec24943cb8796297e3b4853b14bd264e1e5897982ae4c2247cc9e31b61232e4c98ae082e305c43358c1712f117462c3858b0b122eec44b8893049a44fc3f181e5237a13ac42e82ab19de1782107c8070706320a08dc0d70602515c10c820f102a046cb0c8aaf1552))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf7c00b83ad016207741959425062e0b8c9be40b18192014c1ef805b0d0e00043d7804f02da080200bc0b101a6014c343805b009e032400b91c52a4a21fc44080d708060802069c05b00a61a443438a750192000402780171a42528c48f8c8f04f21ec405383272af21ebc47d40a7882e103c0ab914280b7014c348868714ea0324000804f002e035c02d80a71a42528c48f94611912323c3f582790f62105c069930506ba0c04abc8e8b03ad029e029868701ae0324000804f0f621ea4053405b866a0ccc029868701ae032400087a9009e029a029c0c90002013c00b805300b6247431087a9116a344c199826480b7032400087a9009e0324029805b28c200043d880d7014f2cac05380db163d029e6578a85164e1fb40538b59173e2bf47e08b6a81b7029c06d416d9656029e5938b1f164a4cb458e405b819200043d8804f1d16035c064801706020d7402d8d212946247c3f58cdf0459016e02780d70192000400b835d079e1ea44cc8e8b00b62d0459e8b311dfe2b9a02dce8b00b62d445cb826704c22d8a02dce8b163e26640538b1d00b62af41438af880b7016c59540d781921ebc00040a7a13e333a029c0c900021ec4029409594c20eba029c053012a035c192891d07be029c2c78df1115a013c06480170e8200043d782c90402266458e82c3163e22e40b642c39d1617745938b1b15ca2b2459286af0ed905b60b68b51172e099c130c88f15e905b60b6826115f24cb457942618896016c5aa88f11735016e4158eff0585014e0648001012a035c192891d07be029c027800922de163c003801700b6014c32c86550d5e14fc276802d227a0da43d887af040210d455e8ac314c224fc13083af98ea2c72100c3af16f5029e1ef8325123a035c04a858f014e0804329440386022edc6a888b902da112ca2a893d11e22912100c6af0192000402780171332100c3d7820088072dec6e08b9e8403471421a8abd157e2b045308df714a613fc01b878d20222f82053c0d7064a247402780c9002e02542c78009040213b429f853d0caa016c2f180c9009e005c4cc8681165e2c9435d80a68403143410043df81920062192c0c900021ea406480010f5e0324000804f012a002406b801704ca45bc3d8858f11ca23a413f94ff2afa37c435383191d061abc3f58369064a582c7458d84864b2c7c19283af97622e7c5708b6b174e2a0457e4325859210d4a3a8ac31b4e13fc49f8ed71591035e0648001009e005c1808d21123e1ec44748cdf191e30e406b960b0f5e06a47ba82c996822cd45658b3b167a2b9c5408b328353220461a40d78f5e1ec42bc8c34812b0324000804f002e0c041ae80d70686025469094a3123e1ec43f58e8711d2337cb128d7b1d5222642b5858d001a1ebc53f8c5b115206a4116d57903af529c0eb41a9913216347548cc1254e1b547ac8324812b032400087a90192000406b804f002e0254132891d03523a1c47581290cb2161c74587b12a4906a602780c9002e0254132891d00020d0c06b96251d5202c47459524816303243e5409581ae0324000804f002e08b404a96250352064c058422d80563a1cad341a981ae0324000804f002e58940d480b1801a163405841a98192025400080d7009e005cb128d630ec63aa4005830106ba1ebc0d4868b1d561fac35786d50db2125401f95b71d16266459795a3104e2c9c0de88fd13a235fa0d4c0c90002002c02780172c4a358c9a1802f2c0a1ebc3b18ea91d162cbc0d4851b0fd613620d4c5671e9600ec6c0419386562ee206bc22d11d60da4027842f2946032400080170f5e1ec43d4819303524714a9280d725a221fc440888318b62edc3f694588353064c11688e5115e032400087a90f621ebc4758369009e10bca5180172b4e0ebc26f84db012a00348b786a706263aa40d484950f4e3a2c4138b1f05863c5c59781ad158624fc27287ed0f39064e11688e5115e032400087a90f621ebc4758369009e10bca5184c7002e064cad383af09be136c04a800d22de1a9c1898ea9035212543d38e8b1332209c59781ad157e2b0c6fb893f2ad21e94272422d8192000428687af0f621ea44108e8704fe23a448e88af045a247c0c9c0c9009e005c8e2952511022ef2083cbeb1641032606487bf020e4d4ca5d41078192041c3df40c983060324083c8ad2b55032634684b501922d540c1891d169e013c5ac810716961aec6c48403160610f49df8101085a0f7c5a841078d1a12d402780c916b22d54201801d0c0a461c7228107011a10b45fe8b508193032459541078d1a1604b3f40c9830622b41e78183123a1a3425a84030b02013c1ae85b50ff610f49df8101020e041485c8193085a124c23980c928ca0b2400e8ec11fba194c35795e7157a29b4a1383df91460182064c04f0806060c48e83cf0d1a16042da93bf020e04143fd90b9096a04040c9842d092611cc41583df0ff6100c34685810b6a4efc85c80c90196060c48e8105096a04040c991b7003a2b92239c82b161e237c571801d08e65142249c68d0b0216d49df8101085a100c1e7882b0f62124c57188df161d124e572882b07bf4e9c59343cf809e2cba1aec35d009e4354a4d8183115a0d7402790d5293616bc25a83df0082060c48e8b25024216042da87fb087a4efc0338101020e041485c8193085a0f3c00e87b1165e) (ReplayFast.packedGroup 6 0x20443d98783091622cc457941d064e06bc0d9812f025a0c520d7c81100261d6444c8081248e203c3f581af06ca242448387e902ca4d2a204c6630ab238c45784325a39234045928b1d16422ca42f6832486cb22642b58bbb14b6472418088c726022cb46a188d1155e34045928b1d16422ca4192c47b1a9106be3ac8013101e1fac413884f0fa607fc0d78a5b0602231c5968d4311a211ac55841af83b606ea084c9171216242442780c281f3231c1808a21155e2cb405bcd4311a1025e196848a810b02143ac81af0f6a20448cf80130eaa203c3f580b71aa6025c07c8b2f16460424125c6c516410426594883128ca4b74af68abb157e32746fb8b1b1b1a03f657d8aed252e2bc207cc0910d32184c54f8fc6812f1d640d78811233e021405b8d530526004c3aa880f0fd6042407c83bd012e383464d4097965a4b7404b40f9965a3db437982df25ba1fac6e3835f01fa03e412587d90fa6003401f8f2108660c0446393010a9223442a58ab31fea2c92084c1af05be33da04bc097165d02de16f8759049a076c75c944b1a3902163ac81af05be1ed44088293233e203c00988130eaa1fac39983271d6a59b492b8311020202145da8923001a0d941b087d90fa60ef4084946524ae58542198bbb0de615242a58b2f1eda231c18092dd012e51b45d58b79173a2e1c56f8abd1d4a02dc9b541af901e004c96e875510221fac0d78091165e0c94399832718ae225c3d9831728ca1e1c2dd8e0f0cba1a642f286051eda2cb4af68abd1576340464e88d110f247ba192c1af00261d544078b2f25ba1faca328999064a1ed43d9872d08121194a368abf106211ae6fb85d316391196302857f086b1e047074409967e2e3c57b8adb16a62e6415f877c864b2664a328b2f01224b743f586990c261ecc3da85bd0f7a332c596878726760da4192887716522664a328409157a20c447a440994da2c842b88b1c864b234c1da8aa90c6231cc1929119164106be407801325ba1fac1809465081226643da8b2f035e2cb2216c669163d10264078b2d1022315c1938301101e004c96e88130eaa1fac3d987b50f060c0c18b8067025a328c49188c711a22acc64584090dae2e7c5bd80370b49102696e88c728ca100e1678af715e62bb45758fef15e61ad457843439a5a57b20d7cb1f035e19a49e8832595e22ce45a688310fb50a1e9e88b74835f375ca004101882e0a1c2084097860251b44638d0e8027204c0278101012e06bc3d480130eb216041928e0d0685056ea45815a875f2d145bd8ae115fa2c5c18f8077227506be3d48755035e00042c0861b02a906be027880f012e040415088130fd600042c0931f075e179426090970d5e13f459793ff2bda2aec64e83df165a06bcafe43df9a962cca1d7c80f012e040440987eb263e160486884fd1652013c597858121a2013c15083df035e0eba1efc831173a4fac5c38b6919e246e467c43af968a2ccc59d8a91166d06be45388310b0243441d78abb157e32746fb91a7035e35a458243af91e61abc867805a86871bdc00642b5a1f20ad476142a185423c8c5a143258b0213a422f89f8812f204c8428097000e163c0438018812f1d5419280970f5200040488940864b204c4088bb51282006204bc0970b020062191c6d90daa192c01f934b02b5025e40990850eaa195435786d30f52000419189410eaa04b40338813210a577c080804f1022203c3f5809721a2184c2b1873f0f52248c9ff8b2f13320c94a9d8b1516064a945804325a8de397c072845b1659040609087550202204c2c0931f0cb213a4164cc0319ed0b0e3048856853b1d7c5498a58850f0a749b941b38e721cfc370856282ab023434785b681c7023c196861b003e1bb46e280e302aa0a1c0d980b321360b8c23286d11a2a0c4a0d9c57f036636aa143c0e3065a186c6e2815509364eb405942759fba31548ab87e084c31aa428585190fc250446ea422d8c6e18d4088841d17bd08267da839f18122242100c61b002e1a343fd808d183d06ce196860f236a281c3988dc481af183c19980930f52322402993ab08d655349ca82092ace3004a45804917f22072063ccdb05e9024e1a1879f103d022632f844b1a81012e0008581002e013c1ae8a9b0f6606cc04485b50cba012c5d88bb3175a2dac5cf8b170fde1564736822c8097000400b804f116a2a6c49287b301122c940008581036616d42dc8e0f1656013ca32948700024c7c32e801706ba098410080d714de09ec13a8abf21fe23d435783bd009656eca728093018e314c02d426197563fe458887ef045b227c6fa40d7809e5194a4381b30002160400b835d040229bc5368abf150e035c87f88f50d5e0ef402595bb07263974049800d0eb61e2413c94e5018e314ca118e7316b9080602794650002005c1ae8b2d15fe215444f847104021fbc20442018d5e1aec9ac8b20811300042c081b30b6a4c7c2dc8017009e22d41008925079e02241d181e1290e5b4418789610f120b84a32804b0fd600343578c011e7611c455e8abf14da37dc59288672ad221547fc420180022a6c0eec16d0f71075e0478bdc81a73aec069885482db005c02780db8f62170206bc6bb0f09034e357847126b103263b9889b1f3502c65d88ba717664fa44ef405b964a27f459040538b0e183c0549124802f03240298a7500b6)) (q (ReplayFast.packedGroup 6 0x2aa4639834281f320443aa80ab036e0ef402e80850026203c3f5875926723ae407c41b792461a64309814d831637aa07cd46525ba03e45d98bab17263a945b4814d173903e6a3292dd165e03e45859069160a2c340a6c6b50dca35a207cc89f164a2c7407c865d0cc62e3c5488b7d05ce15fc302908f001903e62ac8dd71be902ae02e880f010a004c04bc7eb01172cb457f92dd165e2ca458d883122162b9202ec0ab012e203c009808b00ba231c18088ef010a204c3f587590f6603e448c8f811c422fcc55082cb0d5e06dc4f88fed06d20fd44848827165a05346a195c71daa2362095c5f3163902ae40780130116017404287eb01562a8407c4125969a15bc5a440f9918e2cb459287b301f104365888b531ff244d474c864281f32c6c180830b01f1037601b88b916e102ae02e808b0026204c408880f0fd602ac3d98b251646231c086830101b904360958b4a81f344d475f8b0a81bb2cb4059c30b1d7d025e009808b0f66025c3078aa1091d025e3d9805d0116021400988130eaa204440787eb0eb202cc04b80ab92323e0416580aa816717944638301016603e458f8b2102562cb48e48125155e2ac45598a01021a37dc5298b1d164a366c2e2855921ea359c258940901b902ce31289191f02061c1998bf30596328c20a813307ae0a1401f80b3000e3d520dbcf81204e00fc2a38f550a7e164410588988157246450d81272672409c2a340978602025c0db8b86812f231c0958b25118e2cb404b88ef13e2179418086b11d7e2abc5588ab51a0237dc49f8c4701560afc18d8381115a36da0dbcb7f16fa2bbc5ae8b4b1d7e065615f8158812f2bc4585809716bd056674c8d6682572d341818b48817b35a46c68b4680bf2bcc8858b4e80bb1ecc009875510221d6402f924f0afe181470781a508be017400682c1036e4b3c10d87e8812f156426a8e3080bf1d6440787550026021404580971232017c30d808d003e02f40ea41259a86584c46b410d9a022c7459285ed222e2c8a05ec759101e1d5400980850116025c48c805f0c36023409887810b79017e3f580bd12922cb402f810d032a04bc092815702b2243c3e9836315fe0c94b09889f155e234a02fc05f015d02f65bf80bd16950436596805b1292472400f8b1d021a571c5158a2f1a0232746fb8a4f1636330c095847b10ea2c9420489e682572f340558ae2812f022c04280130eaa203c3f587b308ca025c48589090d5e209c42685470faa0564596812b029b2dfc5be8b09029a2d72095c01f163a04340958b11171e2e640a6c89f0a5d04ae23d909d1506174a086c5e50bda17c456b808d01bd025e3aa84650f66007c04580850026204c4078759077a091c04b810d07a63e041eb803f109a241c357853f04161fa444c82290ad62cb4abc87b30fd6350c09585e507be388418c8781029a2c3456385ef1611053644f94e706ee273c4ea89c3156a0bdc46c80670cba16f2095c12b16fe2cdc5848a39288a2d72095d5c7145634044e68a4f025605345868b0b158e198c7e9414da9ce2c62095cb0529ce2cca086c7b30eaa119404580850026203c3f58b2d021a2bfcb09889f1642234c4a48325155d04363ac8c31109a241c29f854318921fa44dd800d06ae35b204bc7550eb2023491c861b0f061e04707849b0b7a225c2c1800d230a04ac09881bb19d2037c124928a811702143aa8811122e1614045911b0d32184c3d98337031206ca045c3650212161448b80130eaa20443ac80810116062431087b3003e1e640d986dd01861b8c482813505461fa406f877f09d5022e04283650b0a245c0098755021a203c3f5908d0c160532042c01310261d5440787eb010a025c44b82df05c2022c2c2849907ca0b8c34c808685c7245c04088ef021a27c40a687b30f321abc58e94f5163a0d6c1718aae829b23bc4f883012392245c2f2861d16360d6c5578ab1144234046fb8b2116522c7458f847b10ca172c3578523029a241c41386b886b72cb418089b111a50b8e68095c51641022e3da809705c20b8c00682df112e021400988130eaa203c3f5808b0122117c2dc85bb0bca186c30b86050cba461409881af165a350c5908949064a2abc58d851d08ba2cfa0d7c3271232328a045c09705c602140d787b3003e022a181cb4f0d62346206ec0b7193a2c942cb8b1c81170d6c196875501160c0c097936701ba22b486c435b865a1d54045860f01ce04bc18141af901e004c04b82df010a06bc55087b3091d06be17581af20de3b620d7cb1f1642016c59291c916322cb458d864f1651025e3d9809682731d640ed89311eca512c0ff4097835e0214408919f079a049c1b280970eb222642b587b50026204c40781391b8e3ae44878bb51776296c3578311118e0c6458e8b2926020d6c5bf8ad315de1e445a5435b90ca3404527872f178e2c9209cc139102202140d783650ad2467c1e6875911321ed40098755101e091c1ed83d9120624c401f8a5b0d46353c0068433086e152209cc085035e0d944078811233e0f3409380970eb222643da80130eaa1fac4848907048e0f6c1ec86af1262065401f8bbb14b614fc8e4930116360c0435188c70fd22cb41ad813900ce14445278aaf0e5e330c46e88d1148222ec7eb43cd909e21343e9803f07b60d7a1b2c91702120f6c1ec83cc835f025c3da80850eaa) (ReplayFast.packedGroup 6 0xa1e1b2825306963944143812907b60f6401f89170186241c413853b07a623bc305861313e2187431085e50a6e2c9c2a48041104a1fac743895f0e76197494d8b1f163a112c94f892900ee2b6a2a4c30116f22eac5b49477132a4a721a5c28704c62cb2143c12907b2245c0618907104e0d941ae83d304a623bc305861313e21874027834b0a9229ac64e828714ee2cac3f78f3906022c8c3148dde850f23341808ba9050e377a2a4c60b1642094c1b2856916561f14594434b86ba0c042f28b1f06962d9c5ae8b5f0fde571c3348aaa869717942c68dfb163e0d7418085e50a9238b459095c7164e34043da92db0695163658f830114d629c464e89b92b8e2df45c286691bbd152646682870cd22df46dc8b90825323bc305861313e20c0430e86210bca245c02781090a6e152412989091216209cb6c86af01861c6415295c7163e28ac64e858b00820b7c596836706be04a4085800706d2018c44c87410b1a506c76d8ba88b1b3b6c5b3458b91de27c448586af2b8e28bc5378a2b18f62c7c2c394432a622b2499b8a350b85161e47789f12b8e28ac63d8b1f009e161c2b38ac90a96363a2c3c8cd009e2c445ba8adb050e50ac6c7455d9ad62bfa2a4c109165615a42ae85491651152e3348b228a931794309860b0a960c0402787a916462c7c59386690a910b2e0c28411082a0e8c16545698c3a2c722aec54b163214dc084835d11de182c30989f10c3a18842f28917009e1e2c45585692b8e1abc48688271656161c535855c8b0f29dc63d83010e961fbc87b87c905b608bc5918b1d15922c7c2b8c66919d515a65178a6f0aba28bc5378a2b193a31ec455830117222d9c5bb8add0cd211ec0d18ceb06f2201c46c454b965a14dc2a588ab0a7204241ae88ef0c16184c4f883010c3a179448b83531216209c357871911ca1facae38b1f145615a46ba8b27253e2c722b4d579280a28522b3cb130e96458a2a5cb290a73245c29c454988961fd49dd8a631e6114f63348c7b193a309c16d8ceb06f21ff446c4539a67e030c48545378c162c82129c9170066094c061453194c228843b785a700d6340a291c8ef12ba3f6228ecd8d0a332adc0db45118d5e4d62211cb6315d62d1c2118b048a1b15d436380a10b9113f628a91be89db362c31a44e591523b7226dc5750cc6524c2e344d98d2a391226acb77252e2e42260c83310be1eac65e449b8d960f1c47b4495837a031a249c53f1b31123e2f98c668917184c6a3857f230e332c254835b8a1e0d6a23fc7ef1ae50a563608294814715648ad80a310e220e44ab8800810b1ad46f3808488e717a460e438f8cbe0e3a235c75b297d1196931935888bb245c14844439f6a20346b04437837a2fc2114c6b50cbe15bc1148abd144201342d044358d6219a49208c3a8867245c30840859ee21ad44538084884749f45e6440d96860a840278d42829709bc0278c7704e24e5c0a544099006072482b44038cba35821fac3c71d010f1641c83c511e90f9616c807105f10f7e3cf91ec879b1d4c3e443b982c64e2a1d7c7ef10561ad42978d6910e635521adc5630a6e1b6c63f4357a236181437a4353922224221a1c74d11310c963d48ff917310c0e45b883a85cf22a429842e391de30520b8c07502e10b3e1808510818f227c06342c1913a1b9a157c04f283d0226450808880ab20ac02a40878e9a021a151c31b06a50a768b787de850b22847fb4249860247ca114c8a71491086e423829c8417225c5c441f58e9620f20f3c8a11cc507962f3847e83ab22740f340bf913a4752006c00d017d070660794c282ab16040aa419385c2064a0dbc8a922a9061e2118016829b227ca1b412f8b06423a081c843002d02669698016801b040c006408381060032031c0630019016602c800c8013002404c410b8012042a057c009015d001e003810a815b001c05640fd88862b5a07cc3210f2103ae3aa81e481d3197ca95405d8f6a017205bcc732bd902ae2f88c1c810b23cc82c94fa80bb1ecc05b80ab00ba203c009808510261d5440887eb01d22cbc96e8b2d036e062c491946501f24c2c0758b8f16ea2d9459f929726722abc6518a2106662b6c03b85f721dd03e61808b0b20d225d458340eb906206dca3292dd11ea2aec64e82cf01f903a64078b2d010a555c02e880f016e519400992dd0fd62cbc07480eb11ee2aec55f8c9d1bee2c9475f8b8f21b62d7a075c0130eaa3db46568605086903a646388d1155231cc69688f6816f061c3d980f9077a02ac02e80850026204c3aa8811101e1fac05b933901d2062ca7282cb0532248c651915911660532074c8c728ca4b742018b2e816f0ef4a32820b01d603a40c58ca329ca22cc165803d0ac61e6439f86af0cba0c04a3292dd165a0ebcaf68d0d016d03a618092dd01d103aea32820b25ba0da45f4812f03aa105418c88b30382231c0758b2c8383070439f85390e71075615782cb007a00e42b181d50e7e31e430586fc83ab0c04a32821a830f1ecc00f80f906020ef4055805d28ca021400988130eaa204440787eb030e0ccc0ea820b077210441578369026607d410dd6391f72320ca80420b86024b7449180e9918e3dd47dc80e9167507561999339081a328c1658299115a0d8c5da936681f31ecc055805d28ca203c00992dd010a1d5440887eb036e03e4b1c8b2d058e))) (q (q (ReplayFast.packedGroup 6 0x472448b88b513ae1edc6a3884f06ba0a9414f89050dc6209c02788ef28ee207406c95790a6e2c8206cc01b1ca2036444b82d31806552c094802b03165962094ce4702164894aeb83630ac211541b484070e7e13142dc865d08e227c44b1898b14de2aa446c83b281b30d7c1b383950216001c03189ea80b3028405c891700b22fcc45a87af12160ffc2af926880b3028411b82ab02c2052c05c8917009e23bc45a87af0f6e0c6410a812901b22c6477d826f07ba472419b836902ae187c39e869d0d2e130c18089f101be0024917805700b222643a08f932af2262c4df852881b308dc05082ab042a04a405c87b7122e1ebc45a814b164e013c477836507b62094270835d24d239448e4833718961fac18089f10abe1da439a80d91cf21a6c262936323a610f444c82d30949085605c89170f5e22d411b80a1164e08541b28c3107b60d74728855f0ed2151439a8bbf01b21974262843d23622cb210ac917017222d418c87b70f5e08545934237922e242a10ac0ff16590586050891702c2242c155954282c3028405c89170076157c3b48bbf019e22d20a5c0a10172245c36e88b50296058401d84890abe0b0c3b485db019e08545df416182961b7448b8161192a242c10a8c31096d05860a587af122e02840b08c2f007d0586b6c81610211052e48b80b901421b740a5885310a21f346d2803e8297245c05c88b50dba1bfc3dc832b01aa0e5a050c9170a9202840a58917017222d419583190932351c29e8b19164e2c745728b1b1592004411b8b2d04a62cac3a287b904ca1e2c06182bf03560a0c5578ab1156a29844d387f9127e276c7ea84cf1339094e48b80b90296028445a832b2c1e1ee211bc04f122e02e40a58b2109322b240508b1d0be2313c45a832b164e1a2c22e85530fd60c0411b8b1e82a3013c3c7845d170e15d45c940a1922e14f405c814b1a8e22d419587af0932094c8e48b27063203fc1a380c305061abc8cc8b19009e2ca45918ae516362b245908b2d189e1d0c14382bf0d1611742a987eb06022c7c59585eb1052382423884bb05ba0b6c31e816b0a1a02840a88a32897726342528a87087a3a8443542ff8e3612ec2de85b505fe224c27cc1bb0e990d1e71d8b2c84a7245c29e84b681ff226c58c80ff077a2ca408490c881ff2c6c07f81ab91361ffc8fa40ff86e22ad449f80ff07d5052e1298b290296245c05c88b504a606ac19887b883572bfc593814b122e02e42c682530a7a013c0d5834704ca1abc36e8c4f2392228c3a1804f163a2c8c5648b21050e17c49974265921a4a1c4c941ab8296094c3dc414b922e1634129853d1632013c47787b709f20d4c9cb8907144a0ef401f86af0dba0f548e4814b06ba3944132865d0d2e0c044f8898b131a26fc57f81ab16562c6c1b58ff08297245c05c88b50f6e13e412983190b1a2c9c137814b06d21fac5728b291c9a2bfa27cc7b70172245c45a83190b1a094c29e8b27009e391c2cb89070b0a1b7457f859b15ee2bec5788aef09f21d0c6a185750b1d166e2c289170a7a2c64027859b0b460ddc6a1811b1c9a2d4a2d1cbab22422d5a2cdc7ff1659165e72387b70172245c45a831904a614f458c8b271ca251dc5728aff03961dc453389c918ca2cb229bc35d0f6e02e448b88b506322c64593804f15fe14dc2df91c928ee3944723857513162974abb87708a6f14dc578458f9156262c52e8aa90ee236b48068bcf15d1163648b95790a7b242448383d90185094e48b80b9116a0c643d78b270ad2080c1298b192c1e013c57f8b23165614f42fd8aa30aea2c6c59689d708ba30d22b4c7b115c914f61298b192c1e245c2b48b850a7a4e5c512809b007e246c5a54569922e152636e89068a7b2e1c5518b848a6f2e4c5518b9089c31a5c48b898708ba02e445a821d0807301c2de80d10eed0a1e1ae88c906ca2c62094c041122e02e46a380810d1612640618907132633143d7881710b102e62708b270c16184c05c960f0a6e1ec42708129163e1a2c3f588ef13e20c0430e85e50a7a2c8411bc04f163a2c8c5958ae5089631d4008874512522994533807500d6322c50289ad2776357c32e8667226648ac67f8b1a8253245c05c8129050e0f5406183d7046d0a1e027860b0c26188430e88ef13e204a41de82870172583c3d884e11f4a2c6ca3b8b19165a0dc42018fcb0f5914de27080b92c1e182c309861d0a7a179429b453d8c422b2229bc8ef13e22c7c58e822316562bfc593807708961d1449444e18f5202e630580b9164112be6468d2688073274657830123ea19fc5a440b991de182c30989f10c3a18842f28917239202e420189ff145629acae386af009e2c7c58e8b2315922ca423d86c70d86172c04f87b515ca0044257843f201635f43cd44038172182c8e48287163223bc30989f1060218743108917009e327458f8b1d16462b2459484031656161458d84ad165a1ed41a544ad8cd226a2201c04f16462324613853d2af20f4e4898b2c869731bc27040b9964e2ca4027860b0c42187430988ef13e20a1c58c91c90bca245c1a5874306022c7c58e8b231592112c23d88c90b960f4c4ff8a6b095a12bc88980b910be25c21e9c44b0e8632bc63d8a15147631d49dd957908062cb21a5c7430c260c0430e85e5145628bc6578a0314de2c7c58e844b08f6444c256885f0edd) (ReplayFast.packedGroup 6 0x1ea454d8aff0c162c6c596889f290a4b741c0928d15ca2ca40508b2b0eb20b2467b846f08be0b4c32e84950f11018e02887a9165a1bfc06a83010002022ca42886d059233dc20c82d315fe2014028800125ba2c6c5728b23163e0e049468669028a031c03c8071212500263d4860b0f6a007c37f80d500a22f640318cb50bba177c9e386af0db646f467284970016021c00481890e3e02e43c48c1304f623b404596372aa221b205cc7eb193e022a004c7a900a2037c39f865d026a002434b92e92c6e025c3d49551165a2cbc6d78abb0116327420540878ac6144c0168c1280c7182c45a86ff01aa033c03186af010d018e57f805117b2182c3da87a9116a033c065806304c61bfc06a87a928ca1dac58d8ae516522cb4597883101420e0444f94cb16560b8c55e8abb19ee0b2432e89c314da327416984191c8a2c7c7ef830280c70144a32860b1632266403183730c023eb411e8b2f290e23f4561893f2c7e2bfa031d465165e57ac59640518dfe245c05c8051116a1ecc031971501b2035464a80cf0185036606c835d00a2245c03180b92e2a1ecc3da87a9164203fc0848151165255e402788ef10521d2c0b0810b165a063c582814b15c5063e3a588290142227c575859915e105868e4830113e25c020a8c91700c602e480088b482174d2499891e68213245c03180b9116a0ccc58d89170a7a209c028826301fe03641ae80632e2a1ed43d4810915ee2eac9d48b108213014413180ff1642018c48b97150f6a1ecc0848b0515c6052c58a410980a21ed457280ff00a2098c0508b2c81ff2cac06cc051122e018c05c88b506661ecc3d48365021201743ac808128d603fa061c6dd010f176c243930880c7054448b80b9116a013cae681b30186063c1ec8127054a018c0c5840706be03641b1406382a206cc061818f024e0a9414f83d90172014448b87a90dba351c3d989210b0a2cb4ae6835d009e104c1b48393072a085459587ef010e058443d82d311b20d9c557800702162884536806328862c845648cdd1b1e2c7a043c917017205440d980c3031e049c14f9659278a0f6420983950726014449085850f521b743d986af165a351c027865d010e2c7c3348b7d16be5c442c34087817205446a3808700a108568738050810f021c92185bc8367161448b80b900a222d43d48907121649a41fe8768831f02e402881511a8e161449089170f661ea436e80c3165a0f544848827165255e41ae804f16562bfc44f8b210e9625243018b1c82c347243a587ef15fe227c46c8aaf189e26320a8c05101721ecc48b87a902a20d94084805d0eb24a1ca3580c31325054602880b90f66245c3d481510dba058413296d90795058605c8917260d054602887a916522c6c02887b515ca2c8402887b3163a2cac028814b07a6245c05c908d00a1052ea7087c481431fbc1fb4059906a548a028c0b9122e028402880591a8e12640a5885310a2030c4c9890a8297016448b80b9116a0cac02887b880b3014405080b9122e016442988510a7203fe061803f007625e202cc91700b2242c48b80b9116a014405084330f720cc44c9803b14bd016648b80b9116a01440a580a10d5e1b8c0618905109e0aa415284330f720cc407f815100b22c145888b09158e17c42b34059922e01442198e5106ba052c0508827164e063c58f8059163206cc11b81608367112c0d08b5d0bd6162a0c7c917017222d402887b9044210cc728814b0142209c593845d28ee058421e85b51126225c27c416191461dbc52e8c6302c10546027856b0f1e16dc2da92c9278a06ca07fc0510142030c219814b0dc6245c05c88b50f720884198884f06ba0a9414f8905104e2c9c32e80ff28ee20747238b2d02a24ba4140836911b22abc53681618d122ca20a8ce51163e0b1494d8bcf23622abc510829a81ff0284427835d054a01440a58b27009e233422e869d1cf2054402c8b19073e30cc1af80d98216300a02ccb1f0602472472883392af2258c611870280a3036457f8161122e02e445a83190f6e014405080590186213c4298e5106ba1b84371814b164e013c24c9199239203fc0a88b2d08ba1a2c2bb83010fd6063c10a88e91cf21a6c2778253234a0fb444a889705a6129421e8b2b08762ca42389274842b18b48c2877682c3245c05c88b500a2028402c80c3054a214c48286e10dc6052c0278161042a12648cc82df06be0d9c8cf839b2706042c2b0873f04a71274658421581b22bfa0b0c0d900a2028402c80c3054a0aa44828aff122e02e445a849905be0d7c1cc830707364ba417f84a881b3052c0278c4f009e2c8c0b080a100b2030c427885306ba052c59380d916320b548e48505165503660b080d914f20bac48b80b9116a0c643db805101420164061884f10a639441ae849f0296209c59391c9066e02d410a82378fd6208ca3b42158396228c3b88b1b1656299c15f8505235626b410b82d905ae134c766801482c31edc57240d9964e1edc05080590186213c06c4129885a2c8a06cca611d2a2caa028c91701721edc6a380a100b2030c42788531ca20d740a58b27009e22d44eb83192392036446682f108ba054458c95790602262c58f89bf16422bfc81480510fd6239c1d48c7680a3258c611898f094a1dc4b4681cb05122bc456280f3013e014206cc14b0142016406188530172)) (q (ReplayFast.packedGroup 6 0x45c0924129863e2a8a092c0511649045e00885590cc6377c5578ab31402294c258901f1ede3f4c20d81290909043e22585f70b4102ce3098d46808704343d4804300a2047c3d880b301db20ac59740b380a2099ca3b835d175e2be45c88b551762226c08d82bf106e20e458980b31c6606ac76795a509aa19bc3368b1906d2014c5ed82df170a0f1c3a888a907ea331c561832102d60ada059c35d113601445d88b67155e2ac45548a611a0237dc63989ed1c621554059876f0ee60724076887f0cde126c5ed40ed8e8e222c959849b17b624d45e08a1120ba135c076863a816701445d88b670896129c2508b7709ca014c5c24043821a1ea4a3b87b1023e010c5d78ba316ce2be45c88b55024a2e6a021c10d0f5251dc3d8811f06ba010c0598b9d15e62e5c5a7811b161902ce723810f15f62bc40598ae8821f043c09c81170846198c5c683c9161504e65a6866316ad043e0878b5116ae2c0c3a29082821f391c15f810f022f2e945b483c91629043e21181591bbd010e08687a9023e1ec4416882f164a007c1ae804315f62bc45758af515d2198c3a2912d18762bb4559810f14a630dc5624043a8ee007c1ae804317262e941688b6916ae02242ac8e3116f22a1c5468a8f021e269c5008a53127e13ec56f8cff0a124d4438081c90cca198414793a480870bac00f811709e6198c33c86770ce6043c5a68b5f171a2b542ac8e31064205dc00885f9150e2a145478a6112f6327449f880b1f86010a08bc01f0f16045c5a88b4d168e1d140448c3b0ab22d245578ab3021e28045298acd1ede3f4c7b381298d6e31aa08bc2bf022e04a43bc8b5f16c60c2c61d412995b22b545678125832a30ea08bc01f021e0c2c124410f865a186c37681d6821b047c1ae9487021e049409487b5003e05140278051027230f42ac8d7117522bdc5c78b530fde20b44178663057e1de4086811715b6186c196872d03ad052e2fc80f8828b39b45d6413982521ed408f8125021e521c413835d1ae22eb45d48af7171e014409387ef105a20bc61e83251632198c08b923915b600442fc81391bbe1c8446b887310f23b641bd83790c0a534c3588d9b149e29346808a130a1a13b209ccaaf1566280452984b11ede1c3c23885111705045e5c786630fde32fc5ba82490be62abc5588ab31c5628846fb8a53088e43bc5e48d9d0e2e1adc08b8bda8253047c0ee8d71290e043ca3b8bad17422e3c028889b187a428475f412596ca20a45b340c7818e1dec2dc411f96561ebc0c6410f975620a45d7410b923a2452084cb2b1e7e36ec59440ff8c16162495685df0dbe5c2a075c75f1d5245bc2748491055a1bea06fc8bf105646aa06cc6050f521ecc4a840cb8196078410985b90622117c8b740cb8626032c18b40d190ce21c412f828b17d9033ea6681208197225455c916e818739ec1d680c2818f1d7423540c38d4239ec64f81e101860c5444a916f08be1e22061ce7b03c21a8464f85b30f1256f423540b995ca116458e4057920e24241ec8e6680a715fc004860b00a64ab42ef86df01724bb426c405380a615fc3058a3e80a7014c2bf8009018610a451884a300561e7c02b40c38c16014c2bf800912a2383c3cf849100af490c02b889880a715fc004860b00a622d4245832b0d2a1ee405c879f0bfd02e62bf860b255a177c36f92ed2e1611a42dc40538c1615fc0048053255a177c36f871d25da1ef2029c60b0afe002402987230b72182c2bf8ccb123a0144977803b07be17042bf85fe80a715fc0048a3108521a54287916f00a61b6c1ef8898812f20ac59540538c1615fc6658d4718a6488463c40098c160024689832d00a615fc8da93ad011e1cc438e869526ce28c49ac40538012182c689891d012e014402987a92b22000405c9465165e375c59681ad1576327458f89b121e22c8a05cc7a90c161ed4689891d00a2000406180b91659030e16f875919ee2eec0ed824d02723d64075885c81730c0409480b196362b945948b2b25b64734b114053860200243058d13123a025c0288053024202c405c8b2d01862dec0bd8955172902e630580510172212c42487a1036200fa061c0b100121ec4029832d012e2c9c58f81210a961ffc09082df060201447198aaf156229845108df701862c745728c751b1a209c05c40c386022d1c092844b20ae10dc2d440b98ebe58545dd824d023e3d92058c0090c160904689409380a21702029c0090c16344c48e80510b82014459780090c16344c04b8b1b00a226643d8891d05422c6418080b50dfe2c9c58e8ae513622cb458f82bf03561ffc2259191155e2aa455a8837107229844e5893f0ede0fbc446810f0691002604b860b0dfe03540048053123a22d43088cb30632024c05880b9018655e457f8b1916360c041b5883f10fe2b945938b1f1b2e2c72061c91d0c16208c0c381c5122a553424885db1f2e10ec36d84ee8173014459740b1923a182c300869701a21cfc1ad918680a70024028809701b6014a04bc92317b1014e004805100a60a8404b8b2c80a700245968053116e025e5938b1b010f2b9408d8afe80a7014430586ff01aa00243dc8093165a2d645d38b1715fa0e040e5811b01624b74aa686d300a6069c5fc40638ebe5532004c7b500a21ea4004891d1246018c0438a9b012d022e1398362810f1bfc06a806300a2) (ReplayFast.packedGroup 6 0x1af20fdc7e90a7e1be42738039001607ea14dc04f17ad0a06140840c8533364cb4a80e085130e9c6518289185509b614c826c851f22dc55341af8cd215bc45b87ff07c623445548c7313da360c0d78636833b45bc44b861903390a2620b827919450a1e8b78897033b023c0ce40cb83c2032c3c4428387220b7c0668ca51ccd04e60008613123a04e2140cd4311922e4a13dc0391a3909ce61d8b2684cf099c5964195832a04840d64267a4c22c9a132c89b0cf63e1a12ec56f1a5d094e24880fe8427198c76f41d1874e4f520cec4570b7105363af84910f4e176c1dc85de822b11ec36440f796e619a45c6402380462cba03ec023079e2c8c0118b2f00a201f43318b2480fb32746e9402380461ea446682eb0f6a06ca011c0f700fa008c49180310c2632dc175830d116903de03e8023124600c43098d3080fb3274acf81f9113e2c9c79f87b5004100c664e959f006207e4000402380462c6a023c33318b100c65918b1f193a0ddc8784023993a3b7c4e683c3289a0454786850329ce227c16a825d196e22f41bb8213008a254c4a7894b133626dc4b4898300462f3c0188e41063a01f4256928d0f6a1f2c5c64031833a074476f81150786053449c804713c200c441c8c7301ee18ac69c4023993a3c3476f8503139a0f0ca268115113e0b5412e8377117a32dca738213129e25a44a9899b008a019c32e88ef05d6164c722807d063a31940ce825304062a6401185230f524ffa129c7ff03a1084e44f82f705f60c6c0ce8953179e084a120ce8b00d9032e2d985ad0195070660781c12026196211ec5510d661c3a11bc89723ee2eea110cc7b193a3c0c443963a843b107422840e98d6e03a210ac4810a4e14b431a4213933607420a4c933129e2624497841d029108064a9894f13b2251c328838c81f7303c09b813301f613a4a9941dd8d06041436c8d3483af37bc4d18cfe8393020c2dc41c580161d9c0a841b3abd22cb20cac19511e5053e25580ef0c621b140a78b9283634bd43d987af000206ac2e041af8ffe38cc5548c73155e288447988f7130220dc0a38bc1141606bc27a844509ad06be8d885a9008a41720d5c3a7123e15942bb8726834f4b7409082a0832b092c59141919876191c557418f955e298481e40738ffe072c451831f14ca2acc54689c7223e1dc480c808900e622343a48449129e0be4034892e811b160c2db85b5011a2f5460241558ebe186c346858102aa080406795ab17aa519c2158c02831b023c06540e78ebe51842bf860f041255342a6849126b232640b188af0b9e0cbc0738ef9011a2f520bdc87f1b2d057662f8cba800f0574003416185be1d9c18494bf0629056616f8a5b049a2ffc674415792463dd20a8c7e30fce150427541458a3221ba09cc2e5000104a648f8327074e103c20b8157080a0642092c7af01c503762fb80dc818b0c8400881770bf215644bf8a0514a6031480f8c3700ce356a08fc57f0c0a391427e85b881bb01dc4b8409b91520fd4636914a81130aec4038d668087184c48e88b50d2e08744c38403052100f604b834d0086209c5978353077a38ec357891100a2005c3d887a90f5e00f402b8e67163245dc0448b5f16ce2d845758b63168e026c5828dab024a2b3c7ab817726a22eec4f48d0914a603749098b5a8113010c4138b2f06a638ec01e8e67054e45dc48887af0f521ec43578051002e047c6d581251eae545c5dd8d09027204a41118b27164a022458f413996a22ba45aa8b4f159a2a045a4412995e22e2c5c6876d15a9049624885d70f3e4eda08fc043104e2cbc71d803d1cce45dc488805716321ec43d480a78bfa2caa01ec7af163a2cbc0288827008624445128e3b0dea1ebc3d487b1002e00f4053804101c62f5c04040a78086005c5918b2f00a21ec43d48b25007a2cac1118ae5164e2bfc3a2808907922c7c91c8b1a807b010c597882706a624445128e3b0f621ea402886f5164200f45928b2b164e2b9441380a7024e2bfc1e48b1a814f15744138e3b0d5e2444abc8aff1146072c1d58a6514ce272452982f506d223a432e8d9a807b00f44888051008215dc70280811eb623a447381af064e09e4053411786d64d6a021c043012e0f3a064c0c90d9e07245ed410d8bee112c44d92b90ada19ec33e810d155e29842988409129504362b688a911360b0484389570a623eac367943081db2ac45598df714a6359c15d89728087010c59540d18cc638cc35a8cf31565010e596804307ce04343d494770f62047c1ae80ed00a2045c5788aeb15ea2bcc3a28c3b225a15643318ab115662bb471291b11bee294c91c8449158a03442fc8ee2822f010c076891900a204343d494770f16047c1ae811710ee222c3a287c3171a2d8c5cb8ce1105a20bc75f85590d6e1ac45578935140227ec7b39054822f047c58e804301da014408687a928ee047c1ae8117105a20bc0928b9715ae226c91c8333118e2dc41aa84ff1a76299464585a10bca3882092c12507ce1564331812915b248e4180824916e6321c5578ab30be62884529870f0e2e265c35b8f7e8253198c48c8c3b0112389455981cb14a63dbc09492391dda3b645634129960e2b446d58b6c824b01445c58b8d15aa44b491c8b6e822f209c416882f16461ea40938b19024a547c08b412580a217942fc8ed9172e04a458641178f16)))) (q (q (q (ReplayFast.packedGroup 6 0x3a2c6539715165e0e8408187a916322c845918aff16361b14420806d15d601fc57b41bb923a188445a833300a200247458ca72e2a2cbc3088af528fe2d4458781bb163220fc420830105ca03ba0ddc051165e2474085882503062e8c3f580ef257504e6596891d0f5e187445a87b30f6e04e4b8a8333164e2bfc0998ae516360144a328b2f00da2c640858825007a2ca43f5820c827304e4596416390562c3c46f8b028273247430e88b506321edc3d980510f5e04e418d816300ca0dd401e8b2903760ef44718b192af22cac1118aff164e2b946d6833b1c9906ee0b1837516561edc0b18ae50f662c9c3d7861d0272014418d87b3123a22d418c946500ca0dd4594803d1ca22c8c24f8b2f0fda2bfc1d581cb14ba299c6398c63188227b44d688fd19a23e2c06f81f50d8a1b2c49a862f0c52134c4fd821482c701443d7891d0c3a22d43db87b3165e0cdc020855316362664a328b2705a22caa0abc33316320bac0ab88b4815b15fc63f85df02c602b206cd42f09cd004e2bf88991806117c3d4860501b2004c15741a5809e30a416f846d034a002c3b3824d1eca312427387e3048e13740f69453037506965dd82990eca5852056c0ad2e160a72054c57f0c0a014402787eb28ee02a4426884f007e399c17e9359230e25448de91ed04a23c94b0a92de815351dc3f58051009e0694054857f0c0a098208fc051007a209c02786050afe0694128833f023e098628a850b12a216e43f08f250eca52fa08fc051007a209c02780a984c246fc13a40838152047c3b28767010502a6054827505fa2fd2054c051009e09848c3802d0a160cfc3f095ad109a399c01f80a918a5017e02f8ae316062c3417d938480bf01f454280bd00bd090e3ad85892c2908962258c8520ad054e8b783f91926054c20840cf85be1ea43d787b10242033c2c08305044a141c45985b8817b02f46b48aea83931dd421e81c884371a7c73d868d048607120b0cb87170212ac61d8c2482b3132c4f28a871b6d04a60288693025204c414d409197e624641938ed90506185c3dc912f07ae086c1ab400785be3c842c9889b06d20e0c1c2894f13e63a4c0de830f062a058404894bf02b2001c75c42a1848a44f2141c3271232014464b80cd05060a8409342b590720ad218dcb2f06ba4b740858f7083f71e8c0fd42898ab21aec6e685ed104e09d42da865d243904c648f8327074e0a246b081310e4d0c2e2fa844b11e106968c38e45034a09d462a95b4844f461c1138e4484c315fc30291871c1e1aa209ac431061503663ac857f0f525854164812f08be098409a931b01b10c3648484930fc10c2e2468bd284e31fb429a415187f64b9a09bc8e511ce04dc73a83b11b2a09c411f8150843714fc2a1821a86131644792407f906201fa160c2c11fa90c1e5cc8b8f1752198c35887ef03710bde17b95c70bda2b3a113c22703490c0e5438a8314da31cc06942ff809e01445918b250b3e198c590814b0c0a3b6458d42fd92b2069217dc89f0cc64b1cb068b02831b186c196818c85ef17bcae3427f86021a5c309891d0086261c217829104fe3a1c68982b307610b4677f8ae4833b1edc30b935d033a2022094c91f1f7a04a2162cd6916390b0e3d986050afe2544acc81a512b234ca040c08100a236846ae428d88ca314a0eec08f1cf623840ee42798dde4c72128c02d14d104a60948cdf04f239ea0eec329275d0636047818d26de1d320e0d51f165906e62ac8a891ad105fe5928b2716362b24572805b0eda2c720a1c6f5007e513c4854133964e228c57f4105aaae2cb2045c75922921e22006c58100720414006800b02fe022c16f814302ca196c21c8898811705fc00b817f001a002c04581050072160402781b903ba1abc09982511576327414681c10b690a3686a8e470cba03ec5964251809e3a2c128413382fe041401c81dd009e06e474586af165e43540458e470b02186c5968133217e197413dc0fb155231cc79d413382fe003401d85810c82392c2dd8133005248920eec039020a05fc0dc81dd011634d432e8b2d1c8e013c86a80fb155231cc745805b009e094679d8b2e83731604673835126b105fe006858102fe13a43b290bf263e0914aa8827f1c3503ee78a88d0801b041407d8d350d1a022ca62804f18060a341e8800d048a09ec1cc8e4706d207741de865d165e0f847458b2d116e23545548c7300b623da07dc00d180616040b281631ade03ec85f400d9806041401d85810e5205941b3800d0372226207dc10506c20a3427185b101f600ba099c00b0072160498f8251217e16ec70d84df180e04cc99c83ba8117041401c85811cba022c98f94c5217e05940f185bb0586137c274802f04a204cc70d42c39cba0b2400641e38b02117c16493be811704142c0808b08be300c16494810519022e2c08e5d020a0b0c146889505be1ed40f1878904fe022a161c04f165e0774082803b0b020ef40b283d107c234d4745865d0d1a1ea43d98d872a820d7439485ab165a10043ad8abd1552585453694511dbe37ea160c2fd12b50aee64887e2856f20c46648fd2855b284c64e8301118e377c46888d50c6e18d44038805022610842938ffc836706cc58c40ab95de2bc457b8ac501562baa153c68d2b4e33643fd42a595fe55e428242a182be151a140c35d25ae0a020fdc1fb2916) (ReplayFast.packedGroup 6 0x1c445159117027e437c23e807900e2581c0bc8387132201143a7892680bf179c45d856f0ce6164c46684db1bfa0e041568aaf008a28ac5268a21037500de57f8ac90b264c0401991c900b6044c0278b23117615bc5928673113a01dcae08a1d1442318c51489ed155e2ca431b8dfd1636246401b81e920122c6409380cd104e151c09d8b21148207948488ae508fa402c02f9217164d017e0278b230ade1eccae340378f6a2c9c089804f16462b2459295c10ce622ec2b780331652472444e811c8067044c01987af009e2c8c59287a9119a164c01b88bb0ade19cc13340338f5e2c94089804f164622ec339889d006624643d487b1115e017c42380bc80672c9401981130ce6164c8978d05261e36d47f687a91e2a06220cbc333082a104413b9004831306e458e40338f5e044c01989011232013c59188bb164a19cc44e87a90f6222bc02f80bd8ebe062445d8673113a43c44688bfb032e0da43f582df0575017e3d887a9007a03ec74c80bc8067044c0278b23117615bc59286730b2623343d781d3164a044c3d787b100be35f40198673113a07445588df71c5202f63d480bc80bf044c3d7804f164622ec2b78b250ce6164c466805f03a710940e9405f964a1ec43d78113009e2c8c45d856f0ce6164c466805f1a0e074e3d4864904cd017e0b2804f164622ec58c92870dea347c6d587a91e2a00f402f40bd9e2a02f20e8c04f164622ec3d48bfa827b19cc47f8d9c808b22ec2b78673113a43c46df8aaf15522acc51089ed14a616942d086350c6e08f41748d9d008a107409e84511f3e27bc4c18a0912ae044426b882f0462310a0ddc5e721be27dc91f41a196a206445a9419791763afc46a87ff290505c63398b51091e2d1a07ec0fd159d051e2b78aaf15522acc51089ed14a6169431b8da322ce011403d412b98e627b447b812b11e504e635a8c7313da23dc4c08ce30c6e051c4ee412b930218d431b81470a562772089c59302e2044c00c8b2282272c943398b2f113a065c55d8c9d1c6623342c981a70d6a15bc509863509ee2354134863702262b0452981710ed604ac20e802713ea3674228412b832e2af45108b250ade04e4339889d0255065e5928b2f0d6a23340cb8b2f28ca532a0cbc7a902e104ae09585a08223011408880f4832b09a431b81130c6a13dc47b88f31302051c2958bda83132abc0c3ca2103072c740f38b2682e3164c5938139164a23340d38673091e2c7209cc7af027105ae3eb8afe827323342ea412d97a20e4416f892d2abd04763a187ff143a288c510898b18462abc86e82ed11b1042e2c981eb1645000e2b7889d18f6327450992010b4223546ef843f023a253c4a5892f1412000a081c37b1f55037655e8abf144229b46fb80619fbe26d42b84029a34a00a46554055825a065a021cb2d123a04e403081030086037414880551639037e607875f0645015657f8051123a154c00b8b23007a2cbc58c88c307ce015445a85e50c161e3c7458195157a29846808b1f164231d436287a92b8d0156028891d0aa6005c591803d06022cbc58c83c307ce018418c832b16562c7c5648ae50ade17dc15f805500222c9c0b880df1bde1f6c55f8ac30fe61fc46fb893f12a62fbc43783f11336075c49d854f02d6074c0f78bc081bf01443d4946481bb010c0818b2d0272037c1f3806101ba0c040288b2f16320dac16a82eb07861ed43d4806d0432229c56d8af71f9e15f206ec2eb00c2247406e40df8206010c596813900c224741488b2716320144597810b007a005c59181831ca2519418082d5118637bc23a8abd1576263453b856f0c66037c5bb418380a22cbc030830105d620fc3d881a882172c7c03084831591010e59681390085040e59681390206010e48e8183164620943f5810b04c6010c020806100ff2cac57f8b2715922c7458f874500fd040e59681391636040c4908b2682c72cac5648b1d231e2ca2081c09916460dd43b581030166351c6d48327060217943c7816305a6074468d8b1f163a088c0de80670449058e0288e8b0bca0c0401e8b2f1632230c0308b2b0e8a1fb450a8963030e2aec53d8b1f02c60682081c061123a0a4408141878ed6230c11184a482072c6458f80611592014404c8b230ade0c043b58375007a2cbc461891d02062c145b3884505aa1d140c38aeb1a7a14120c3c56f11860cc43d888b516ca17944538c2712c62aec53d81628207014404c8b230ade0c043b58375007a2cbc461891d089617dc0c383310f6222d4728860b27fe040c03b84ae830f0264591856f00c22ef2081c5f70ade0c043b58b1314864b441668a5512e2297416e80750205058e46187c70f92134426984cd046608d41178163131628740c38bef0cd62f120c3c8c31f2a2f0436592aa82c7230c16e8341125623f43658bc0820731044c587c70f920b6c26984cd045e2f7a06ec613211901fe2b780dc80c3247431088b5066601fc0308b1a80ff247431088b506665c543438017030e35dc2178e7517aa062439c873f0daa158a030c051165e01fc0dd891d0c22188445a8333063200247458ca72e2a2c8c081810b104a010c01e8b1d04fe1fac78e92f30a3a112c362806115f1040e0288b23165e3a2c48e8b191332040c571816316120afc589826f22320da48d44103914620fa03fc91d0c4222d419980510012)) (q (ReplayFast.packedGroup 6 0x1ec4b2896b12ce255c49982b106f23a74013805916c900b60028b250226013c591856f113a22ec670851f0aae2c64339859304922aa44f6863701e203cc7d785f5005a252c7b18a091a0646c420e84d7105e3eea016c113009e2c8c45d8b250b2609245578a61144200dc17580330ade19cc44e8379005a259403d85a9083a015402fcc5d1651015612f81c31d3a24bc01e8a0d0f76135a016cd0323621dc420e81c3124d009e3d98b26800b2c940018037022619cc0028aa11db200f43068b1d00374b6c0dc400596322c9401b82eb0066044c0278b23117615bc339889d00363674387823d0aae00b45578ab11552288453d89ed0b4218d431b8faf083a03cc07880450ffe015401e87bb09ae2844002802680ab22ec2b78673155227b431b80f30c6a22745578a210b4210747d7805513a6252c3a48a091f76135a02ac8bb0ade19cc55489ed0c6e03cc31a889d155e28842d0841d06f2001450884d71a7e4b0a002c76b0ce622ec2b78aa913da18d444e8aaf1442168420e896f000a051c0e181a0808b10742288f9f13de27d45048957004e135c417822b100e0f32016cb190226013c591889d095a2c6a00dc8bb0ade22745278a4d1442327450985a111a23d445fd8635087a1fac263808a800722745928113009e2c8c02d8003163219cc2c9802d008a4c0400d8b4b11ba36f4256401b8b2601149808055164a044c0278b23006647243d9801a808b0154016889d164a044c0278b23117600cc01b805b000647242b78673065a188c3d98bfb16422abc55985e714423404529804480ab00b45928113009e2c8c019803700b6000c58c91c905d62c8402a8b6516a60dc409e40558ce62f1c3278b46805b23345928113009e2c8c45d80370ade19cc76c85e5005a188c1338b21006e044c76c802d0c461794592804f164600cc3da8055007a2c741c7830680ab24645f9805d0eb20c342a389050302065a016c03702263b642f28b25009e2c8c01991c90b2618943d98b210037227459384351591000e00d803702260a0c02d8033164a19cc0018d171695000e0198b29003600cc2c98fed119a044c8e4805b009e2c8c45d856f164a19cc44e802d027a36741c18a4f149a29b416782ad0346000a016cb1d003700dc089828300361ecc01e80332392016c01b8113009e2c8c45d856f164a19cc44e80fb155e2acc5108d0114a600b4311832d1642179c022d1170b4a1c4404e806702d20382016c8bb0ce6227407d8ab314a6164c9808b1b164e03a412d8b2a8037006c01b811305060b7c01991c900b6013c591856f164a19cc44e85930f760c243d980452602017c02a85a50b42019c21e8311227a0c548cc802d048a09f43f29279259e4e1a02ac113009e2c8c5928a21155e09ca00dc7b30226006c427884d007e0f6c2c9804f006e0c243dd828305be00cc8e4805b16462c94022805f1dde0d7c02a82a080bf164c9808339117615bc339889d06d2467c46a84f1155e2aa45598a211a0227b452985a50b422c6c31a863711ba26bc73b841d141d015602a892d02ce02bca6040458b26044c027803706121eec16f8b25065a1edc54e80671b2610642ec88cd006e044c19c80332392016c175804f164622ec2b78b250ce622742c985a5143a31ec5108a2913da293455781190c6a18dc0b0824921e207548488a0f0715006e466803702260a0c16f80332392016c0278b23117615bc2c986a3164a19cc44e96d90036188c3d9832d103a03ec7288f1508da2abc9488ce1236e28842638b21097e130c2f3851b233e12e200dc827006e044c14182df00b600cc0278b23117615bc5928673113a164c98080450b4a019c00d832b10fa0c4c1b481bd03be36fc0d0817702de5b9412d8ad88037044c0278b230ade164c980889d164a19cc01b8283008a169403385a1087a209c46680330d46006c02f80450b264c0401991c900b600dc089804f164622ec2b78b250ce622743d988af1ca23c543868a4d150a2c6c074823d22ce1ae446e405fadb20b7c6ac8143189614ec2a084c50f6622cc40e834f062101162c9930100b62c943398c7b144229345578b1b0e2202fcb72403795fe011401b80330226013c5918b25019a017c2128aa10f6603f4ae094191445017e06680450226013c59188bb0ade2c94339889d02221ed402f816b16362b9458e82d905ae0b545578ab1155217cc5108df713da58ec08585a1240202240a441118f66011202fc0450226013c59188bb0ade2c94339889d02d62c6c5578ab115660e043da8a21138637dc529928d15ca0bd415f81c70f662c7405c85f3240213046b340458226013c5918b25008a2c9c3398187155e30ea022c7b7019a2bfc5938113009e2c8c5929577032100de0198113009e2c8c592805b239200dc05a805f16422bfc2f388bb0ade19cc44e8045155e2aa45598a211a0227b452985a5222a41f488b86350c6e366c388870b023a04fc4c689bd1f6e044208ec5e721be41f421381ba808b22ec3398dfd18762e841c7804480bf2c8402f80cd80662ca202fcaff164a00dc01991c900b6044c0278b23071e1dac05a8113009e2c8c592805f008b179c45d856f0ce622740228c7b193a284c11085a1209a02f60ea8635083a0812022c5e7117615bc339889d1456293402285a514422abc08c904d2c0d01162f38673149a) (ReplayFast.packedGroup 6 0x1be78a889d06b22d4201ac0050006018c0048047119a164c02881a7165e22742b78669006a2abc5588aa9156a28844d38df718e624fc0228b6316a252c456c85a1132e480421f806b00ea01bc3d88ba1114e38440df849b078a47fc5ed406f96a22d8c44e8af528fe0c840088cff1b22066c2b8892b041e47fc4cf88391fa90116334856f000a23342c9800300a2069c0378b47008a38b2037c00500060144597856f0cd201ec3d888cd0b26069c37f806f159e2bac3ff82bf0642363471884cf107220dc03f844d0ab6285c50c895717de0f1c827407f86420afc44e86690ade16842d491b100d602ec43f905d07e208e40d7407b913a233425e810f1a4500d6334802b000a000c0318009008e23342c98051034e227487880fb17f60da4b0a8035269e2eea037c44b0cd215bc4668593000601440d38b2f113a38b43ff92b30bee4a5c8d888cb155e2ac455487b114c228846fb8c73158a16a47a383c5093610246c685550a4a255c5e0894b00de4172031c047000a23342c9800300a2069c597889d1d16017c00081210f622c644cc8b210ada2c9c58e89b115ca1ffc22585e92572009415a867d0cf603241da405f96422c8c334800300a200144668593034e2c9c95c8b1c808f1ea401bc0050b26000c0288b2f00022c8c01b8009163a2ca42398b20808b2b342fb8b46806f2c6c466800300a22cbc002859300022c8c01b800300a251942c98001164619a401587b5165e227405880451632375cb0f404580ba011201bc56f2aca2c84a3286c52b8e31b4a65402d8db607f2015c0030056248c0238003006e014446680db000600ac1f38037000a164c0288b2f0dfe06a457f930b16320484591802d01aa1ee412980631e2a01fa018c025021900ae57f8037000a164c0018051165e017c0048031024200ac5914031800a000c01b8aff00be0024466859300a2069c597889d163200cc0188abb0f623d04000814e80bf233400180510b26069c072805f024255e45938ac90ffe01dc22d405f800a23342c9800300a2069c591856f0cd22c7456485f704cd00de3da87a9000a017c00180090dfe035401b8b230cd223340288b2f113a06cc03d8093155e022a049c0030dfe001402f80d500a22cbc4668593034e00dc5918009036601ec04986af255a11c4536810881275194334889d21fe2aec64e808ba5b638ca03dc0510eb20174aa6813501fd019e334856f119a164c0018051034e2cbc44e8a3d155e2af40ca8e3280bf2c8403380370f52017a033c005164217a458e405f800a2c8c0018051165e2ca460e8b1c80ab04ac50e40378b260062002c7b3000900ce58c8241165d00b600180511d162c8c4668593034e2cbc593824b113a19a43ff8e33155215bc095402b913a2c847458b27004f1b140d7400b919a024a002c7af119a024c001c113009e2c8c45d856f164a19cc466802700061ed458e85f304cd000e0018113005a009c00286af006e00cc2c988cd0f722a8402e8759008a002c5dd889922de00ac2f185db0c1e22b46998c3f121500ae8de84290115002e3ac800b03b60b8479282b900560edc799832d061d01163ac8d53049a24c43f182a903fd00b65958027164a00cc85080be804f000c01b81130c1a3b6458d87b3113a2c943398113009e2c8c2b788bb004e23545578a21006e000c3068ed9000a1abc30a87b7006601142d28067164e227433988bb11aa2abc5588df714c21ffc016870900aa0c6418981bd00bd0156339889d117623545588df7005a1ffc55a893f0b2623341f9886303690116339889d117623545588df70e0e2c9c016c7ff043d009e01b80050d5e000c30686150f6e2c94089804f16461adc35980330ade23341b48371070a0e0c58c87b3004e30ec3ff8aaf15622ad45108df7127e00b42fa8707145a02747a3402d8ffe19cc44e85a504ca019c4a5915b0622255c438886906321c2414b83f0800b2c94089804f164622ec2b78673113a01142fa8005093e00b46d18177149e29346df8a21193a284c1c283830b4230ec05e4005808a02d401b800505be044c1418b25000600cc0278b231176164c02a8b53168e05c4638813d19ee0da45dd8237125a33a202acb25008a17d401b800505be044c019804f164622ec2b78673113a368c0bb8a4f1b7e28841b485a500ce21f45948ae502962c72022cac9006e001416f8b25000600cc089804f16462334196802d008a01ec02a8c3b0ffe2ac46fb8b1d0f6e02746c68ae4813b0cb43078283104e069401e407b8ce62274466849f0be609746ce4055964e011601b8003065a183c00282df02260a0c592804f16461ed43d982930486007c0158bdd1b26076c1878369027a2c72016c037000a044c1418b1a800b2c9401b82eb0226013c59188bb0ce6227458c80050bca17cc2fa8ed9005a1ffc4038805008a12b47ed8bfa808b15bc5578aa9144227b431a86371f5e03cc499894f12d627cc03d821d0b5100b6089804f16462c6445d856f164a19cc2c98249155227b431b80f101e63ebc5598a53156237dc5578a21113a338400285f50be600dc1758055013a01140168a2d0e2621c48ad828b2145027644e867300aa13d42ab85a91bea21c403d828b202d015628f852b1be9011601b8113009e2c8c45d8b250b2609245588a7b155e288417580330ade19cc44e80450b52))) (q (q (ReplayFast.packedGroup 6 0xcd457282bf065a2bfc18c8b25060202d45978d2d118200d458e87b3164e072c01c802f06720f9401f837d06fe011c17c80450b3a11344a58201130626944d58a1314a6030407480f4808b2c7c0018b2d066a010c1998319065a00645978d2d006a2c743d98b2700b21d245728aff03960114a3d405986320cb457f8b2f066a2b9458f8003165a010c19980191a5a00d458e87b3164e072c017830119422c8c2b78b1b007e0df41bf804705f20f944e9804521761dd43a38be2808b2c8c58f800300862c9452e8c730089011e1f282d705de274c2d48a63236500fe57f8ae5163e000c3d98b2703960c041f28b2f1182010c592839d05e60b5c01f80458f5e2a9201fc1cb0ade2af455d8a610992132c50990bb100608b2017cb1f0006010c00c8d2d19420cd45728333065a2bfc18c8b2d137e31cc017403996362bfc58c89992af2045a00cc33316360cd457282bf065a2bfc18c8301009e006201bcb2b007a4e9a01acb2f16362b9415f8aff119a010c2c988a5006a328400cc12100322c644cc9579164e0dac9c440358b262b9458d849f119a010c5928d9d149e294452b8a211bee24fc05c8db110622c6459481210f52060c59140218602013c0908b2f1d16008458c402f96462c944778aa5138a37dc49d89c71916294c58d8cb713c636c458c8b1b057e2c9410187a90f5e085c0c18b1d003e02e40088b1f1b3600f456480e7164100b644d876b163a2c6c0018b1f119a1ffc0168b290b82013c5918663187614bc5578ab3007a34045299147186e2c840418ac8805b2c743ff8b1b00062c7c0168b230b0200bc5648569006315640628a8d1c6100be0018b1f051e1ec40718086805b15643ff8b1b18762ac46fb8e310ad1001e0278b2300a22c940018b1f18762ad449f8ab11bee2abc53087ff0c2e127c58d828f119a046c6c68f2f1c622bfc413803d1362155c003402b89d21d7c8f890471eaa10a40ad803e8053218402c83eb02820fca002c0050085002e59788b700162c6c001802b28ca224c44b8b1f068616046568b2300522c640168abb193a084c592402d8b2a36ba015c00b05d6000c58f87b700561abc02d8c7f12a2089c21485150f6a11a2015c00b28ca00a458c8003113e2c6c1c08b2f116e2c7c1758b25163a2b240bb85f91b7e197433185b70b6a2c8c85c81e3089d00a659788b7067201f455d8f6a804f29ac55d80d280172c6c002c00b0f6a0012004c07d11f100160028051165e227ca32806d1632009c0048b28804f184c341824f0b02078c0978e5d2a1900260288b2f000a227ca32806d16320e043098b230012197434a869925d20b8c35786c5164231fc967846701610026597889f00da2c6445b82eb119a04bc6018ae5106202848858b2b0fd61d641a1824d038a1f8c0ec89a0800b2c7c001c0050006164c0138029001200ac016875f0002017a015c003005200ac65c8046805b000c0288b2f012e00ac014832d004e22542c98f15005a00bc000816d0ec61d846c986a6805f000c01480050012009c3a088cd0b2601440d38b2f113a2c8c334929700ea37d48d88aa9094e31cc0db8b5c805b3c540018051165e025c01580050052002465c88cd0b26069c44e895d16a24abc58c812101ee03bc13d402980522c9c001802d0c160014013802f006a2c8c01b859302422c643af802902da014459780971e2a1d0446681a7113a018c018402d80060014013802f006a2c8c01b859302422c643af802902da014459780971e2a1d0401588cd034e22746a3806f005a00c60188a610ede112c1ac8b46806322745578abd23ea2d1c6c48b4b159a2ba487c856d006100b63b0875f112600b201bc59302421d843af88930bca5594016c02d196a1b4c0be40358052009c017875f1e2a00ac002800300a22cbc2c99297155e2ac455a8a211bee24fc01a85e52962351c022403580522c9c0018051165e00a4013802f0ebe3c5494b8aaf1442025c55a893f156237dc313802b000a01d46d48044805f000c0288479005300a40138757000600ac01b8da9164100a62c980270eae0004591856f000601445978759012e001436281b729a200e455e4027805600140018051165e164c01a8cb91b52559401387b50f5200049ff80ab16461e3c0148aaf156228846808a6d1bee00bc36295c6805f2e0c5ae8ad310620182014c593005600d419380031246009c3d480011646014459788cd0f6a32e46d4800501564ffc0d390f1252e0da4134802903c204040c5802f09e2019c5c18b5d15a620c406e81bf11ea0ef4081812d1631019e2c9802b000600d46d480270f5200043c78b2300a24ffc0028cb92aca2cbc362806700733404ae34027964e000c0158035000a36a465c956500a22cbc44e8039164619a403d8aaf14424eec2258b5d1152009a03ac669113a01d403dc7ff252d01d65578aa9144231cc9dd81b70fa100e601a802b0006164c031892300021ec40908d4719720c9c01c80290202062c39281532abe595c37540398746315c1d2908509c6589444c80df1b0200e4a2e82ca80c70014395806280530c5c187802922dd018e2c9802b000600146d48cb92aca0c9c4668051034e2274557948906d23a2c5958b1d0af21d143fb4035805623342c9800300a2069c44e804700c600d45918001024203ac03a8aaf1362522203ac0050129) (ReplayFast.packedGroup 6 0x5400cc00f003a2c84002891f1f3a1edc0b14015800a2b24007801d164217bc37f805b163605dc3888a4f1a021edcae3400f963e00045918003008632840078b1b0006010c592800515921ed43db8b1d1b9e060a007cb1f000a2b240018043164a17d40008ca1165a2c8c2b78b2906621ed46448b270f6e003c58e8625148e2a841114013964a016c5908c4f02a1003e3db8b1d0f6a2c9c5948b2f005e2fac00e8b2080131ed41988e2119121702002c0150c360024457800f15fe001458d8c892472004c3da80da802700240078aff000a2c6c00a9239115e186c6448105165a2b9400987a9164e1ffc00f801902ae063c163401f80261ea4593800f15fe001458d80150f5e2c7457282b3164a2cac01e8270803300240078aff000a2c6c45780150c36322459680130f522c9c3ff87af163a0a3c1598b2524722cbc082918b0032016c5908dcd0512209c2b585810e9a312459184c719c1006615992390c3615fcaa680d7092205340fd85da802700540078aff000a2c6c1598b25001248e459788af0c3632245968b290b8251943d9930b163a2c645488b2100321d640094019801222bc00a800f15fe001458d92390c3632242e087b3163a0acc5928b2f165a2cac02583af1645003e00488af002a186c047841f031a2c8c593800f024a038c5948287033a0c4c59685c1037a01440c88b24801f00540c68b27011e002430d87b103262ca43a68743236a16e432e81dd087a2cb414791b0800b0f9c0048015001e1ed43db87b1164e2c745948005164a00b45968911003a041c597400f87ce002400a861b001e1ecc3d48b29000a2c9400c8911165e20c405c8a8318e62a9459194d92b55006658e8b250ab24a3457283e7165a24941478381009e2c8c3318dfd15622ad46fb893f017202247188517005220140ba8bee801f2b94593800f006a2cb2007cae500122c9c01b82eb02664a341f382bf1222072c01c8b2f123a2c9400a861b001e2c7400f87b90ab21d7c0aa80e716462c840a28827181a39ec0468c030686093406c8f64801f00245728b2703960bac09982bf12222cbc48e8b25251a005430d87af165220c410687eb001e2a941f48b22801f1d0c4188abd157e29844d38a6d1bee1dd410b8cd310de10f40078ea68013005430d8fbd0ae6344c58d8ae515fe002458e87b3164e00dc01a8b2d0412006201ac28f0235006600a861b05ca002458e87af16521ecc59387431a262bfc2b98ae503963ef458d813300322c640539121153208fc3f589c511ca04dc611821b11260722004c019164a00547de861b1a262bfc2b98ae5116a0c6458d8009165a0b9459182bf006a1ea4593813303960f2459582090ebe3ed409b80390b9a35e201acae516360afc24f8b290f7224dc595803d06ba1d2c05c8a87150a2a0c5478d01142629dc639893f228e2a94590826b051a2c64357963f06d60efc1e083f302ea400c32e8e7b04ae362c3e783450c71002624f8019164a005430d8d1315fe15cc5728fbd1636233401a8b29007e02845958759008a23bc54880091642004c58c4045851e2b9458d8b2f079e2c8c3318dfd05462ac41de8df71b6a02e201fc035093e00542b987b8806b0a3c00a861b1a262bfc2b98ae51f7a08ec58d4019802a186c6898aff0ae62b947de8b1b00860014147823a802b2c7c0018043164a005400c8b27006a22d4311860f163a016c5908cd716521ec4010cb1f00062cb40218b250ab22c841428b23002e008496a8afe806b00645938b1f00062cb40218b250602247c4888b1b165e00d45948001005e20c43a18b23194234b458e856f11822a943db8abd15762afc5618ae514c229b40268a131bee24fc15f857b24fe1dd47488cd30c6e18d480e886f1006081c29084210dd23ff201acb1f00062cb44888b2f0032010c59287af163a15642f9803516463284696870f143e060a01acb1f00061ebc58e8b2d123e2c6c4888019164e010c1808121002e2c6401a87cb01d62b9457f8f752af24a341b5817a806b2cbc4618b25163e17cc2ac805b164215e4745894d004a07cc55f8ac10ce219d46fb8a53052a028a00ccb1f00062cb43d98b1d003224443d4802f965e2c7c0018043164a2ca40009465164632846968258803300543d98b1d163e000c5968043116a1ea43da834b0c1e2ca4595803d00b62c843a5941a802b2c7c0018b2d00862c941808319065a0ccc19a8aff16362b9415f8019164632842b7802f1222005459387b306962c7401e85f301721ea45438a8d165228844d38a5320fa1684b1d80e9047a111c21f90932016084200acb1f00062cb4017891100320ccc58d833515ca0afc021832d15fe0c640e5801516320dac0ac87eb199900563b58b1f00062cb401780191646010c19a8b25002a2c742ac82850f7237245904015963e000c596833515ca0cb457f81cb005e244400c8b230ade010c650833316360afc18c8b25060202d424f87af16521d0c01a803f28f658a45328a67195e2c8464589ad150a015c2d48217104e01e400a8869203a25144018bee807f072c15f8445089a00fc4d289e3042e00544a18947124e0f9403889c5138e308c0e6894f0dd205d41bf8122807f11342228caf039e07345f140358e86072c16b81f11a8a26946578cb713821dc2017cb1f00322c8c2b78003008632841998b1b165a)) (q (ReplayFast.packedGroup 6 0x2cbc00d89110d5e1adc359930f120e35f41de82ab25164d442f089e508e2288453685a10b4a1e5c222806b2015004e00480051e2e002c594874315ca2c7c0018ac900862c942fa800119422c8c2b78aff2dc2072c280400f963e000c596800b0002010c6508b25164615bc1808b290012001458d806515425b845979465143a23047ba8138801b002c00487b8801700245728005159200540068b1b0f5e2c743d48b2700162c7c0018b2d0086004c592400b8f522c9c3d78b1d00122b940068b1b002a002c0028ac90c0a15fc1f08053164a003c06280310eda2cb44f482230d5e09549a8875f27721244aa68998801b1ebc005801500322c940048ae5000a2b2458e80110bf2008448f8919165a2cbc0018559163e18142bf801d15fe003425984b1087a11c42dc8e0f014a177a006c9ff1406008c5288b19249a0034591402183f200540058019164a2c740048ae5000a2b24010801d163e000c5408b2d1656026409840218016005400c8b25163a0024572800515922bfc0ae8b1f0aba15642fc8029155a01cc58c8a53001a341c591924d165d006630589230f5e07da00ac00b007600245728005002a010c02888cd00062cbc58f8613003206146a389230f5e4c2457f855d020a1ea40af816500662c9c3ff81cb14e60da4813826d06c500560048005002a1ebc3d4817e80372c8c592800915ca00145648ca124e6368c57f8a4d14ae0104509893f163218dc9a8833d1e5d00563d78b2500b600145648b210bde005400d891900122c743d48021164d006e48c800b07ae36d4897804f16461ebc58e8025165a198c00d40258f5e013c00488cd00521ea40944015802a2cb401a87a9004900d6745805b1642001458f8579006a0f9c04c8b23194200dc03281b10c4900de59788c1060200240028f7500aa5b8201acb1f164a00145648b1b005601040908aff19422f0a015cb1b165e0024572800515922c644cc94151e79009600a8b2d165e1ebc00fcb25164200240028b1d02fe247c7ce8b2b044635ca00acb2f00b62c94590800b119a1ea459381c10ffe195c0018b1f02760024572800515923734068883710722c8c0768957001a426458c400b800a2b2400a800b163e000c596804301322c94591801f0f5e45f458e8b2f1a5a32040fc401f80162c7c0018043165a0054002801f15fe1ebc3128064803f2c840058b1f0006010c02d800515922c9400a8b2d013232846c78c7b149a367432b400b8f5e164c00a83e700122b940028ac9163a00440128aff0aba00a444f87a9164e1ffc0e58aad003e2c940288053165e2c8453985f1070e0e24015843d0892002c4a5874d033200d42208926806b0b6404f806918c100ae0048ae503961ffc5928051165e29cc1c48387000a2b2459085f1113e004480c8a5d14ca299c6118c73140a26b4558901f042e38cc9ee88630a65002e59080511d162cbc309828f049e16d45918c4f0cba1b140058e32803f005458e80250052002457280050aba2bfc3d48b27155a2c6456480110dfe17e42ac8073140a294c80f84b1087a11c4015805b16423f4c00f86630ebe2c8c2c08a952a9900ae302857f18a2177a014caff00122b9458e8b2d0086247c7ce8b25165600f413881f8804b005400480b3164a00745908025165a247c7ce80990f522cac11181291ae62cba012c7a9051e233400a801d164202cc02d8b25064e0024572800515922c9c0e085070ffe007c0488b2f01a237345918837107216040769615113228dc468916f0cba13a4105802a803f2c9c3ff88cd03822cac01e847f0a5e236a00ec0b3164a0c9c0048005159218143d48e21191202b459381c10a0e2cbc59684910ffe03448b78ea91645005600a804300062c7c3d780190f52014a00cc7af163a010c0018b1f00a22cbc1478b1b00122b943d48b270ffe00d457f80190b02093c3418941019e542200cc00515922c842f8800915ca004458d82bf1f4a1e2c5918c4f05ce1474012809b157a20e44d382c0802b1ebc00a8b1f00122b943d48b27164a2c6c0028ac9163a05fc3b686050afe1abc01885dd044634cc60d40158f522c9c0078b2d164a2c6c0048ae5000a2b243d78b1d02fe004e540830b165605cc597400f8f522c9459387af0059002e0958aa880131ec40048b250086014446687b50b81002659486ff0016003c00487b700b62c8458e8015165a02646278018801f1edc0028ac9001e2c842f791c90dfe016c58d817716522c742ac815100261c54443804f149602dc59740158cc62c8c0278a91165d003e005865d001e00143db82268017005400587b7165a1ed40168b268017002c37f8005159200243db805b16422c7417b8dd11fa5002e00a8b2d051e1bfc59480051592220400587b7163a002402d8c4f056e0f3a004c00f0c0a0022005c015165a1bfc0078005003a016c302801f001639ac5fb401f802a2cb400786ff003a016c3db86af26b211c44408879051e2ca400287b5164e047c23b401d90f20014564801d1642007c2fc8cfc803f003c302800515922c6c0bb8015165a0a3c37f8dbf0e220e045268aff193a0cac3db87b511a202a45fb401d800a2b2458d8177110200542df85ef189e1c440278c0b1495005637f800f000a2b2400e805b164247242f78015110e313c0278099165e2c6c8eb95ec802b003c00e86ff00b6) (q (ReplayFast.packedGroup 5 0x2c94477801316462a94561893f157e37dc594883100122b940028ac9163636343668f2e8027002c594800f165a20c40018b270002002457280990d1a005c58d80130c2e56ac23082a715fe08343f580488027003c5968043000600040058005044e007a007c00300164622001c0050016000400780130f662c745648003164217c45978b2d165230745488b2315362c92001c00b00265194597800f00022ca40048ae5000a18142bf8831002a031cb0a800316363e940d689b113320afc8d440038002002c00c805d0afe181400a80c7001e2cb400280130f66089c32e8b1d28ca2cbc1478b2915920c9c05980cb164a4c7c0014019802a004c597800b165220c40078b2d00122b9400087b316564b6c1818d8d27da36a458d4015801e2cb40058001000a002400987b3044e19742bf860516522cbc08289510366117c1648b2b2396009a009c463001e00460048ae500162ca45968051164a013c5918663051e00040028ac905fe15642cf814b020a2c8458d8aa1007a2a5a007c00100162ca4002800915ca2b244668043164a1ecc58e800f009e2c8c2cf8b21044e030c161400f80162ca4597883128ca002457288cd00862c94000800515922c7400885f90ab200540078013044e222c08a8b20802b23340218b25163a15640028ac90bf20024572801100162ca4597883128ca22141ae86c9033e11ec5904013919a010c592800515922c742fc8b2f0002002c594800f044e2c8402d8dec801f23340218b25165e002ca32800116520014564865d0d1a000e69682b68003002c00780010f6600bc58e40018016003c0048b1f00062cb40098b1b123e0d2c01e8ae5000a2b240218b250bea00046508b230ade0c0462682f115fe1574b70957900ee288c2298df706d2239c3d987eb0589004e0078b1f000a2b240018043164a17d4005800119422ca40048ae501f2118a007cb1f000a2b240018043164a17d4596800b00022c8c2b7830116522c9c0078b2100b608a45978911002a2c6c009801b00820a0200ac00b16522c9c1808b1f00062cb40218b25000a2b242fa80011646003c5908229165e47240068743194215bc0d582f115fe5b8458c8c8b1192349a007c00d164e2c7c0018b2d001600040218ca1164615bc0048ae5000a18340078b2b06ba00f411180151636019457f96e114c60eaa00ac00915ca002c58f8003165a00145648043164a17d40008ca1164615bc78b8177057e004c6c687dd0036010454686b71632294c356836f06da1f02007c00b16521d0c0048ae5163e000c59680051592010c59285f500023284591856f0602003c1f381770026010458c80851192) (ReplayFast.packedGroup 4 0x800f165e0034001861700222c72001c00d165a000c0078b2f00a22c940278b2300162ca4593800915ca001476c8aff03960642002c00f165e0144592800d165a000c0048ae5164e00145648007005900360078b2f00a22c940048ae5000600040028ac91222003430b88b50632004c14686af002a2c6c19b82bf02ee0104221914d163200f411185cd1b1a1f744748a8d151e1974529893f1e921e4c9a84015801e2cbc0058b2900262444000828d1cce1bc400682790c2e22d418c805100062c9c0048ae5000a0af403282f124ca088c57f95791212393414f83690826450c4744013801e2cbc4888001001a185c45a804f00062c9c005800915ca00148e48c4f00260af403282f116560d74152401392220cdc020844301010036001800c801f000c000800f165a010c00986050c2e007a009c00b165200245728003164e003c5968043164a23bc0098b23154a2af453693bd158624fc5608a531a5a3cfc00080051592005432e8e7b04ae005c58d802b26a23cbc7a48041078e3d8c1bf8afe802f002c0078b2d00862c94477801316462a9455e8a6100062c9c000800915ca45440328b2b07562bfa00ac00f00862cb40058f3f11de000c004801500ca12d409994f8802b002c0078b2d0086))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1672693 : (runProg 6 (evenMask 217) (s1672693,get4 s1672693 0) p1672693).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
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
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h56 h60 h64 h91 h116 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u52 := (R u116 Z2647 116)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u124 := (R (R (R Z4074 u27 27) u60 60) u91 91)
  have good : Claims4 f s1672693 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R u56 Z2765 56),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z950 u67 67) u91 91),Z3654,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1621,Z2250⟩,⟨⟨Z450,(R u57 Z2921 57),Z450,Z450⟩,⟨Z1105,Z3823,Z1105,Z1105⟩,(R Z1768 u3 3),Z2353⟩,⟨⟨Z616,Z3246,Z616,Z616⟩,⟨Z1300,Z4049,Z1300,Z1300⟩,(R u6 Z1924 6),Z2436⟩,⟨⟨Z771,Z3439,Z771,Z771⟩,⟨Z1494,Z4125,Z1494,Z1494⟩,(R u121 Z2096 121),(R u116 Z2579 116)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z2802 u120 120),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u116 Z992 116),Z3710,(R u116 Z992 116),(R u116 Z992 116)⟩,(R u1 Z1653 1),(R u124 Z2268 124)⟩,⟨⟨Z481,(R u57 Z2954 57),Z481,Z481⟩,⟨(R u71 Z1148 71),Z3865,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1800,Z2374⟩,⟨⟨(R u6 Z653 6),Z3306,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1392,(R (R Z4067 u27 27) u91 91),Z1392,Z1392⟩,(R u7 Z1965 7),Z2466⟩,⟨⟨(R u1 Z804 1),Z3501,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1517,Z4147,Z1517,Z1517⟩,Z2138,(R u116 Z2626 116)⟩⟩,⟨⟨⟨Z368,Z2820,Z368,Z368⟩,⟨Z1035,Z3743,Z1035,Z1035⟩,Z1696,Z2304⟩,⟨⟨Z551,(R u57 Z3117 57),Z551,Z551⟩,⟨(R Z1184 u8 8),Z3885,(R Z1184 u8 8),(R Z1184 u8 8)⟩,(R u116 Z1842 116),Z2392⟩,⟨⟨(R u7 Z694 7),Z3341,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1439,Z4085,Z1439,Z1439⟩,(R u71 Z2000 71),Z2488⟩,⟨⟨Z849,Z3564,Z849,Z849⟩,Z1537,Z2171,Z2707⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u56 Z2863 56),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1071 6),Z3778,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1730,Z2331⟩,⟨⟨Z576,Z3200,Z576,Z576⟩,⟨(R u121 Z1251 121),Z4031,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1884,Z2416⟩,⟨⟨(R u71 Z729 71),Z3390,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R Z1477 u125 125),Z4105,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2048,(R u121 Z2528 121)⟩,⟨⟨Z889,Z3614,Z889,Z889⟩,(R Z1583 u91 91),(R Z2221 u123 123),(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2770,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z957,Z3661,Z957,Z957⟩,Z1628,Z2254⟩,⟨⟨Z457,(R u57 Z2925 57),Z457,Z457⟩,⟨(R u7 Z1118 7),Z3829,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1777,Z2359⟩,⟨⟨(R Z627 u69 69),(R (R Z3259 u123 123) u125 125),(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1307,Z4053,Z1307,Z1307⟩,(R u70 Z1938 70),Z2444⟩,⟨⟨Z778,Z3446,Z778,Z778⟩,⟨Z1500,Z4131,Z1500,Z1500⟩,(R u121 Z2104 121),(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u56 Z2807 56),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1004,Z3716,Z1004,Z1004⟩,(R u65 Z1670 65),Z2278⟩,⟨⟨Z507,(R u57 Z3011 57),Z507,Z507⟩,⟨(R u71 Z1155 71),Z3873,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1812,Z2379⟩,⟨⟨(R u70 Z667 70),Z3318,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1415,(R (R Z4071 u27 27) u91 91),Z1415,Z1415⟩,(R u7 Z1973 7),Z2471⟩,⟨⟨(R u65 Z821 65),Z3512,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1522,Z4153,Z1522,Z1522⟩,Z2142,(R u124 (R u116 Z2675 116) 124)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2844,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z3757,Z1043,Z1043⟩,Z1705,Z2311⟩,⟨⟨Z555,(R u57 Z3124 57),Z555,Z555⟩,⟨Z1200,(R (R Z4017 u27 27) u91 91),Z1200,Z1200⟩,Z1857,Z2396⟩,⟨⟨(R u7 Z701 7),Z3359,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1451,Z4091,Z1451,Z1451⟩,Z2005,(R u57 Z2497 57)⟩,⟨⟨Z858,Z3570,Z858,Z858⟩,Z1549,Z2193,Z2722⟩⟩,⟨⟨⟨Z424,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z424,Z424⟩,⟨(R u6 Z1077 6),Z3784,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R Z1742 u66 66),Z2335⟩,⟨⟨Z580,(R (R Z3207 u122 122) u125 125),Z580,Z580⟩,⟨(R Z1263 u91 91),Z4035,(R Z1263 u91 91),(R Z1263 u91 91)⟩,Z1895,Z2421⟩,⟨⟨Z739,Z3415,Z739,Z739⟩,⟨Z1481,Z4111,Z1481,Z1481⟩,(R (R Z2063 u72 72) u120 120),Z2537⟩,⟨⟨(R Z896 u66 66),Z3618,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1595,Z2225,(R Z2752 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z161,Z2785,Z161,Z161⟩,⟨(R Z973 u52 52),Z3670,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1636,Z2260⟩,⟨⟨Z466,(R u57 Z2929 57),Z466,Z466⟩,⟨(R u7 Z1126 7),Z3833,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1786,Z2363⟩,⟨⟨(R u6 Z638 6),(R u124 Z3291 124),(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1318 u122 122),Z4057,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1946 70),(R Z2458 u64 64)⟩,⟨⟨(R Z787 u72 72),Z3469,(R Z787 u72 72),(R Z787 u72 72)⟩,⟨Z1508,Z4135,Z1508,Z1508⟩,Z2112,Z2613⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u56 Z2811 56),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1015,Z3722,Z1015,Z1015⟩,(R u65 Z1679 65),Z2291⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R u124 Z3097 124),(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨(R u56 Z1167 56),Z3877,(R u56 Z1167 56),(R u56 Z1167 56)⟩,(R Z1824 u52 52),Z2383⟩,⟨⟨(R u70 Z674 70),Z3323,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u124 Z1419 124),Z4077,(R u124 Z1419 124),(R u124 Z1419 124)⟩,(R u7 Z1978 7),Z2477⟩,⟨⟨(R u65 Z830 65),Z3519,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1528,Z4161,Z1528,Z1528⟩,Z2158,(R u124 (R u116 Z2682 116) 124)⟩⟩,⟨⟨⟨Z391,Z2849,Z391,Z391⟩,⟨(R Z1053 u69 69),Z3761,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1716 u2 2),Z2320⟩,⟨⟨Z565,(R Z3179 u64 64),Z565,Z565⟩,⟨(R (R Z1215 u72 72) u120 120),Z4021,(R (R Z1215 u72 72) u120 120),(R (R Z1215 u72 72) u120 120)⟩,Z1866,Z2404⟩,⟨⟨Z709,Z3376,Z709,Z709⟩,⟨Z1457,Z4095,Z1457,Z1457⟩,(R u56 Z2019 56),(R u57 Z2505 57)⟩,⟨⟨(R Z868 u2 2),Z3594,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1563,Z2197,Z2729⟩⟩,⟨⟨⟨Z431,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z431,Z431⟩,⟨(R u70 Z1091 70),Z3791,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1746,Z2340⟩,⟨⟨Z596,Z3231,Z596,Z596⟩,⟨Z1277,Z4039,Z1277,Z1277⟩,Z1905,Z2427⟩,⟨⟨Z751,Z3422,Z751,Z751⟩,⟨Z1485,Z4115,Z1485,Z1485⟩,(R u57 Z2072 57),(R Z2563 u52 52)⟩,⟨⟨Z902,Z3633,Z902,Z902⟩,(R Z1612 u64 64),Z2232,(R u56 Z2756 56)⟩⟩⟩,⟨⟨⟨⟨Z187,Z2796,Z187,Z187⟩,⟨(R u116 Z981 116),Z3690,(R u116 Z981 116),(R u116 Z981 116)⟩,Z1640,Z2264⟩,⟨⟨(R Z472 u66 66),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u71 Z1139 71),Z3840,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1796 u67 67),Z2368⟩,⟨⟨(R u6 Z647 6),(R u124 Z3297 124),(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1375,(R (R Z4063 u27 27) u91 91),Z1375,Z1375⟩,(R u70 Z1951 70),Z2462⟩,⟨⟨Z792,Z3491,Z792,Z792⟩,⟨Z1512,Z4141,Z1512,Z1512⟩,Z2124,(R Z2618 u52 52)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u56 Z2815 56),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1027 u5 5),Z3733,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u65 Z1685 65),Z2300⟩,⟨⟨Z529,(R u57 Z3110 57),Z529,Z529⟩,⟨Z1174,Z3881,Z1174,Z1174⟩,(R u116 Z1833 116),Z2387⟩,⟨⟨Z682,Z3333,Z682,Z682⟩,⟨Z1428,Z4081,Z1428,Z1428⟩,(R u71 Z1993 71),Z2484⟩,⟨⟨(R u65 Z837 65),Z3531,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1532,(R Z2167 u122 122),(R (R u116 Z2696 116) u120 120)⟩⟩,⟨⟨⟨(R u65 Z403 65),(R Z2855 u120 120),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1060 6),Z3765,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1722,(R Z2327 u125 125)⟩,⟨⟨Z570,Z3183,Z570,Z570⟩,⟨(R u57 Z1226 57),Z4025,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1879,Z2412⟩,⟨⟨(R u71 Z721 71),Z3384,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1466,Z4101,Z1466,Z1466⟩,(R u56 Z2028 56),(R u121 Z2519 121)⟩,⟨⟨Z878,Z3603,Z878,Z878⟩,Z1575,Z2214,Z2736⟩⟩,⟨⟨⟨Z440,(R u57 Z2917 57),Z440,Z440⟩,⟨(R u70 Z1099 70),Z3805,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1752,Z2345⟩,⟨⟨Z609,(R Z3235 u64 64),Z609,Z609⟩,⟨Z1293,Z4043,Z1293,Z1293⟩,(R u6 Z1918 6),Z2432⟩,⟨⟨(R Z760 u8 8),Z3433,(R Z760 u8 8),(R Z760 u8 8)⟩,⟨Z1490,Z4121,Z1490,Z1490⟩,(R u57 Z2080 57),(R u116 Z2568 116)⟩,⟨⟨Z937,Z3645,Z937,Z937⟩,Z1617,Z2241,Z2760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u56 Z2766 56),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z951,Z3656,Z951,Z951⟩,Z1622,Z2251⟩,⟨⟨Z451,(R u57 Z2922 57),Z451,Z451⟩,⟨Z1110,Z3826,Z1110,Z1110⟩,(R Z1769 u3 3),Z2356⟩,⟨⟨Z618,Z3247,Z618,Z618⟩,⟨Z1301,Z4050,Z1301,Z1301⟩,(R u6 Z1925 6),Z2437⟩,⟨⟨Z772,Z3441,Z772,Z772⟩,⟨Z1496,Z4126,Z1496,Z1496⟩,(R u121 Z2098 121),(R u116 Z2580 116)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z2803 u120 120),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u116 Z993 116),Z3712,(R u116 Z993 116),(R u116 Z993 116)⟩,(R u1 Z1655 1),(R u124 Z2269 124)⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R u57 Z2955 57),(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨(R u71 Z1150 71),Z3866,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1801,Z2376⟩,⟨⟨Z656,(R u124 Z3309 124),Z656,Z656⟩,⟨Z1412,(R (R Z4068 u27 27) u91 91),Z1412,Z1412⟩,(R u7 Z1967 7),Z2467⟩,⟨⟨(R u1 Z806 1),Z3508,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1518,Z4148,Z1518,Z1518⟩,Z2139,(R u116 Z2627 116)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2823,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1037,Z3746,Z1037,Z1037⟩,Z1698,Z2306⟩,⟨⟨Z552,(R u57 Z3118 57),Z552,Z552⟩,⟨Z1190,Z3886,Z1190,Z1190⟩,(R u116 Z1844 116),Z2393⟩,⟨⟨(R u7 Z695 7),Z3351,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1440,Z4088,Z1440,Z1440⟩,(R u71 Z2002 71),(R u57 Z2490 57)⟩,⟨⟨Z852,Z3566,Z852,Z852⟩,Z1538,Z2183,Z2712⟩⟩,⟨⟨⟨(R u65 Z412 65),(R u56 Z2869 56),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1073 6),Z3780,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1733,Z2332⟩,⟨⟨Z577,Z3204,Z577,Z577⟩,⟨(R u121 Z1252 121),Z4032,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1886,Z2418⟩,⟨⟨(R u71 Z730 71),Z3408,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R Z1478 u125 125),Z4106,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2060 u72 72) u120 120),(R u121 Z2529 121)⟩,⟨⟨(R Z892 u66 66),Z3615,(R Z892 u66 66),(R Z892 u66 66)⟩,(R Z1585 u91 91),(R Z2222 u123 123),(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2771,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z962,Z3663,Z962,Z962⟩,Z1629,(R u124 Z2255 124)⟩,⟨⟨Z459,(R u57 Z2926 57),Z459,Z459⟩,⟨(R u7 Z1120 7),Z3830,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1780,Z2360⟩,⟨⟨(R Z628 u69 69),(R (R Z3260 u123 123) u125 125),(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1309,Z4054,Z1309,Z1309⟩,(R u70 Z1940 70),Z2446⟩,⟨⟨Z781,Z3456,Z781,Z781⟩,⟨Z1502,Z4132,Z1502,Z1502⟩,(R u121 Z2106 121),Z2594⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u56 Z2808 56),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1008,Z3718,Z1008,Z1008⟩,(R u65 Z1673 65),Z2280⟩,⟨⟨Z513,(R u57 Z3013 57),Z513,Z513⟩,⟨(R u71 Z1156 71),Z3874,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1817,Z2380⟩,⟨⟨(R u70 Z668 70),Z3319,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u124 Z1416 124),(R (R Z4072 u27 27) u91 91),(R u124 Z1416 124),(R u124 Z1416 124)⟩,(R u7 Z1974 7),Z2472⟩,⟨⟨(R u65 Z824 65),Z3514,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1523,Z4156,Z1523,Z1523⟩,Z2143,(R u116 Z2676 116)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2845,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1045,Z3758,Z1045,Z1045⟩,Z1707,Z2313⟩,⟨⟨Z556,Z3129,Z556,Z556⟩,⟨(R (R Z1212 u72 72) u120 120),Z4018,(R (R Z1212 u72 72) u120 120),(R (R Z1212 u72 72) u120 120)⟩,Z1858,Z2398⟩,⟨⟨(R u7 Z703 7),Z3372,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1453,Z4092,Z1453,Z1453⟩,Z2011,(R u57 Z2499 57)⟩,⟨⟨Z860,Z3589,Z860,Z860⟩,Z1550,Z2194,Z2723⟩⟩,⟨⟨⟨Z425,(R u56 (R Z2882 u52 52) 56),Z425,Z425⟩,⟨Z1079,Z3786,Z1079,Z1079⟩,(R Z1743 u66 66),Z2336⟩,⟨⟨Z583,(R (R Z3209 u122 122) u125 125),Z583,Z583⟩,⟨Z1269,Z4036,Z1269,Z1269⟩,(R Z1900 u69 69),Z2422⟩,⟨⟨Z745,Z3417,Z745,Z745⟩,⟨Z1482,Z4112,Z1482,Z1482⟩,Z2064,Z2541⟩,⟨⟨(R Z897 u66 66),Z3619,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1609 u64 64),Z2227,Z2753⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2786,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨(R Z974 u52 52),Z3675,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1637,(R u124 Z2261 124)⟩,⟨⟨(R Z468 u66 66),(R u121 Z2942 121),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u7 Z1127 7),Z3835,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1789,Z2365⟩,⟨⟨(R u6 Z641 6),Z3293,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1319 u122 122),Z4058,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1947 70),(R Z2459 u64 64)⟩,⟨⟨(R Z789 u72 72),Z3470,(R Z789 u72 72),(R Z789 u72 72)⟩,⟨Z1509,Z4138,Z1509,Z1509⟩,Z2117,(R Z2615 u52 52)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u56 Z2812 56),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1019,Z3724,Z1019,Z1019⟩,(R u65 Z1681 65),Z2294⟩,⟨⟨(R (R Z526 u67 67) u91 91),(R u124 (R u116 Z3098 116) 124),(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1168,Z3878,Z1168,Z1168⟩,(R Z1825 u52 52),Z2384⟩,⟨⟨(R u70 Z676 70),Z3327,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u124 Z1420 124),Z4078,(R u124 Z1420 124),(R u124 Z1420 124)⟩,Z1979,Z2480⟩,⟨⟨(R u65 Z832 65),Z3521,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1529,Z4167,Z1529,Z1529⟩,Z2161,(R u124 (R u116 Z2687 116) 124)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2850,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1055 u69 69),Z3762,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1718 u2 2),(R Z2323 u125 125)⟩,⟨⟨Z566,(R Z3180 u64 64),Z566,Z566⟩,⟨Z1216,Z4022,Z1216,Z1216⟩,Z1869,Z2409⟩,⟨⟨(R u71 Z714 71),Z3378,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1460,Z4096,Z1460,Z1460⟩,Z2022,(R u57 Z2506 57)⟩,⟨⟨(R Z870 u2 2),Z3595,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1564,Z2201,Z2730⟩⟩,⟨⟨⟨Z433,(R u57 Z2914 57),Z433,Z433⟩,⟨(R u70 Z1093 70),Z3792,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1748,Z2341⟩,⟨⟨Z599,(R Z3232 u64 64),Z599,Z599⟩,⟨Z1290,Z4040,Z1290,Z1290⟩,(R u6 Z1909 6),Z2429⟩,⟨⟨Z752,Z3424,Z752,Z752⟩,⟨Z1486,Z4116,Z1486,Z1486⟩,(R u57 Z2074 57),(R Z2564 u52 52)⟩,⟨⟨Z905,Z3635,Z905,Z905⟩,(R Z1613 u64 64),Z2234,(R u56 Z2757 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2797,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u116 Z986 116),Z3696,(R u116 Z986 116),(R u116 Z986 116)⟩,(R u1 Z1644 1),(R u124 Z2265 124)⟩,⟨⟨(R Z473 u66 66),(R u57 Z2951 57),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u71 Z1142 71),Z3841,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1797 u67 67),Z2369⟩,⟨⟨(R u6 Z648 6),Z3300,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1386,(R (R Z4064 u27 27) u91 91),Z1386,Z1386⟩,Z1952,Z2463⟩,⟨⟨(R u1 Z795 1),Z3495,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1513,Z4142,Z1513,Z1513⟩,Z2126,(R Z2619 u52 52)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2817,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1031,Z3735,Z1031,Z1031⟩,Z1687,Z2301⟩,⟨⟨Z540,(R u57 Z3111 57),Z540,Z540⟩,⟨(R u56 Z1176 56),Z3882,(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R u116 Z1837 116),Z2388⟩,⟨⟨Z686,Z3335,Z686,Z686⟩,⟨Z1430,Z4082,Z1430,Z1430⟩,(R u71 Z1994 71),Z2485⟩,⟨⟨Z840,Z3534,Z840,Z840⟩,Z1533,(R Z2168 u122 122),Z2700⟩⟩,⟨⟨⟨(R u65 Z405 65),(R Z2856 u120 120),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1063 6),Z3767,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1724,(R Z2328 u125 125)⟩,⟨⟨Z571,(R Z3184 u64 64),Z571,Z571⟩,⟨(R u57 Z1234 57),Z4026,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1880,Z2413⟩,⟨⟨(R u71 Z723 71),Z3385,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1468,Z4102,Z1468,Z1468⟩,(R Z2033 u8 8),(R u121 Z2522 121)⟩,⟨⟨Z880,Z3606,Z880,Z880⟩,Z1576,(R Z2217 u123 123),Z2738⟩⟩,⟨⟨⟨(R Z442 u2 2),(R u57 Z2918 57),(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u70 Z1100 70),Z3806,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1754,Z2346⟩,⟨⟨Z610,(R Z3236 u64 64),Z610,Z610⟩,⟨Z1294,Z4046,Z1294,Z1294⟩,(R u6 Z1920 6),Z2433⟩,⟨⟨(R Z761 u8 8),Z3434,(R Z761 u8 8),(R Z761 u8 8)⟩,⟨Z1491,Z4122,Z1491,Z1491⟩,(R u57 Z2081 57),(R u116 Z2570 116)⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3651,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1618,(R Z2244 u60 60),Z2761⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u56 Z2767 56),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z952,Z3658,Z952,Z952⟩,Z1623,(R u124 Z2252 124)⟩,⟨⟨Z453,(R u57 Z2923 57),Z453,Z453⟩,⟨(R u7 Z1113 7),Z3827,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R Z1772 u3 3),Z2357⟩,⟨⟨Z622,Z3257,Z622,Z622⟩,⟨Z1303,Z4051,Z1303,Z1303⟩,Z1926,Z2439⟩,⟨⟨Z775,Z3443,Z775,Z775⟩,⟨Z1497,Z4127,Z1497,Z1497⟩,(R u121 Z2100 121),(R u116 Z2583 116)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z2805 u120 120),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u116 Z996 116),Z3713,(R u116 Z996 116),(R u116 Z996 116)⟩,(R u1 Z1656 1),Z2271⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R u57 Z2956 57),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨(R u71 Z1152 71),Z3867,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1804,Z2377⟩,⟨⟨(R u70 Z661 70),(R Z3314 u120 120),(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1413,(R (R Z4069 u27 27) u91 91),Z1413,Z1413⟩,(R u7 Z1968 7),Z2468⟩,⟨⟨(R u1 Z811 1),Z3509,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1519,Z4151,Z1519,Z1519⟩,Z2140,(R u116 Z2630 116)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2824,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1039,Z3749,Z1039,Z1039⟩,Z1701,Z2307⟩,⟨⟨Z553,(R u57 Z3122 57),Z553,Z553⟩,⟨Z1191,Z4015,Z1191,Z1191⟩,Z1847,Z2394⟩,⟨⟨(R u7 Z697 7),Z3352,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1442,Z4089,Z1442,Z1442⟩,(R u71 Z2003 71),(R u57 Z2493 57)⟩,⟨⟨Z854,Z3568,Z854,Z854⟩,Z1543,Z2188,Z2713⟩⟩,⟨⟨⟨Z417,(R u56 Z2875 56),Z417,Z417⟩,⟨(R u6 Z1074 6),Z3782,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1736,Z2333⟩,⟨⟨Z578,(R (R Z3205 u122 122) u125 125),Z578,Z578⟩,⟨(R u121 Z1260 121),(R (R Z4033 u27 27) u91 91),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1889,Z2419⟩,⟨⟨(R u71 Z732 71),Z3412,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1479 u125 125),Z4107,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R Z2061 u72 72) u120 120),(R u121 Z2531 121)⟩,⟨⟨(R Z894 u66 66),Z3616,(R Z894 u66 66),(R Z894 u66 66)⟩,(R Z1586 u91 91),Z2223,(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2778,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z963,Z3665,Z963,Z963⟩,Z1634,(R u124 Z2257 124)⟩,⟨⟨Z460,(R u57 Z2927 57),Z460,Z460⟩,⟨(R u7 Z1122 7),Z3831,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1783,Z2361⟩,⟨⟨Z633,(R Z3262 u123 123),Z633,Z633⟩,⟨Z1312,Z4055,Z1312,Z1312⟩,(R u70 Z1941 70),Z2450⟩,⟨⟨Z784,Z3460,Z784,Z784⟩,⟨Z1505,Z4133,Z1505,Z1505⟩,(R u121 Z2107 121),Z2606⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u56 Z2809 56),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1009,Z3719,Z1009,Z1009⟩,(R u65 Z1675 65),Z2283⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R u124 (R u116 Z3095 116) 124),(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1158,Z3875,Z1158,Z1158⟩,(R Z1820 u52 52),Z2381⟩,⟨⟨(R u70 Z670 70),Z3320,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u124 Z1417 124),(R (R Z4075 u27 27) u91 91),(R u124 Z1417 124),(R u124 Z1417 124)⟩,(R u7 Z1976 7),Z2474⟩,⟨⟨(R u65 Z826 65),Z3515,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1525,Z4157,Z1525,Z1525⟩,Z2154,(R u116 Z2677 116)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z2846,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1048,Z3759,Z1048,Z1048⟩,Z1710,Z2315⟩,⟨⟨Z558,Z3158,Z558,Z558⟩,⟨(R (R Z1213 u72 72) u120 120),Z4019,(R (R Z1213 u72 72) u120 120),(R (R Z1213 u72 72) u120 120)⟩,Z1860,Z2399⟩,⟨⟨(R u7 Z704 7),Z3373,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1455,Z4093,Z1455,Z1455⟩,Z2016,(R u57 Z2502 57)⟩,⟨⟨Z863,Z3591,Z863,Z863⟩,(R Z1555 u27 27),Z2195,Z2725⟩⟩,⟨⟨⟨Z427,(R (R u56 Z2883 56) u64 64),Z427,Z427⟩,⟨(R u70 Z1086 70),Z3787,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R Z1744 u66 66),Z2337⟩,⟨⟨Z587,(R Z3210 u122 122),Z587,Z587⟩,⟨Z1274,Z4037,Z1274,Z1274⟩,(R Z1901 u69 69),Z2424⟩,⟨⟨Z746,Z3418,Z746,Z746⟩,⟨Z1483,Z4113,Z1483,Z1483⟩,(R u57 Z2067 57),Z2560⟩,⟨⟨Z898,Z3620,Z898,Z898⟩,(R Z1610 u64 64),Z2228,(R u56 Z2754 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2787,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R Z976 u52 52),Z3684,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1638,Z2262⟩,⟨⟨(R Z469 u66 66),(R u121 Z2943 121),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u7 Z1129 7),Z3837,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R Z1794 u67 67),Z2366⟩,⟨⟨(R u6 Z642 6),Z3294,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1320 u122 122),Z4061,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1949 70),(R Z2460 u64 64)⟩,⟨⟨(R Z790 u72 72),Z3472,(R Z790 u72 72),(R Z790 u72 72)⟩,⟨Z1510,Z4139,Z1510,Z1510⟩,Z2119,(R Z2616 u52 52)⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u56 Z2813 56),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1022,Z3725,Z1022,Z1022⟩,(R u65 Z1682 65),Z2297⟩,⟨⟨Z527,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z527,Z527⟩,⟨(R u56 Z1170 56),Z3879,(R u56 Z1170 56),(R u56 Z1170 56)⟩,(R u116 Z1828 116),Z2385⟩,⟨⟨(R u70 Z677 70),Z3328,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u124 Z1421 124),Z4079,(R u124 Z1421 124),(R u124 Z1421 124)⟩,(R u71 Z1988 71),Z2482⟩,⟨⟨(R u65 Z834 65),Z3522,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1530,(R Z2164 u122 122),(R u124 (R u116 Z2688 116) 124)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R Z2853 u120 120),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1056 u69 69),Z3763,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1720,(R Z2325 u125 125)⟩,⟨⟨Z567,(R Z3181 u64 64),Z567,Z567⟩,⟨(R u57 Z1223 57),Z4023,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1874 u5 5),Z2410⟩,⟨⟨(R u71 Z717 71),Z3380,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1462,Z4097,Z1462,Z1462⟩,(R u56 Z2023 56),Z2511⟩,⟨⟨Z873,Z3596,Z873,Z873⟩,Z1569,Z2203,Z2732⟩⟩,⟨⟨⟨Z434,(R u57 Z2915 57),Z434,Z434⟩,⟨(R u70 Z1095 70),Z3801,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1749,Z2342⟩,⟨⟨(R Z601 u5 5),(R Z3233 u64 64),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1291,Z4041,Z1291,Z1291⟩,(R u6 Z1912 6),Z2430⟩,⟨⟨Z755,Z3427,Z755,Z755⟩,⟨Z1487,Z4117,Z1487,Z1487⟩,(R u57 Z2076 57),(R Z2565 u52 52)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3641,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1614,Z2236,Z2758⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z2800 u120 120),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R u116 Z987 116),Z3707,(R u116 Z987 116),(R u116 Z987 116)⟩,(R u1 Z1647 1),(R u124 Z2266 124)⟩,⟨⟨Z474,(R u57 Z2952 57),Z474,Z474⟩,⟨(R u71 Z1144 71),Z3854,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1798 u67 67),Z2371⟩,⟨⟨(R u6 Z650 6),(R u124 Z3302 124),(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1387,(R (R Z4065 u27 27) u91 91),Z1387,Z1387⟩,Z1958,Z2464⟩,⟨⟨(R u1 Z798 1),Z3498,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1514,Z4145,Z1514,Z1514⟩,Z2132,(R u116 Z2621 116)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2818,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1032,Z3737,Z1032,Z1032⟩,Z1693,Z2302⟩,⟨⟨Z542,(R u57 Z3112 57),Z542,Z542⟩,⟨(R u56 Z1178 56),Z3883,(R u56 Z1178 56),(R u56 Z1178 56)⟩,(R u116 Z1839 116),Z2389⟩,⟨⟨(R u7 Z688 7),Z3337,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1431,Z4083,Z1431,Z1431⟩,(R u71 Z1997 71),Z2486⟩,⟨⟨Z845,Z3546,Z845,Z845⟩,Z1534,(R Z2169 u122 122),Z2704⟩⟩,⟨⟨⟨(R u65 Z408 65),(R Z2857 u120 120),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1067 6),Z3775,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1725,Z2329⟩,⟨⟨Z574,Z3198,Z574,Z574⟩,⟨(R u57 Z1235 57),Z4027,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1881,Z2414⟩,⟨⟨(R u71 Z726 71),Z3386,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1471,Z4103,Z1471,Z1471⟩,Z2039,(R u121 Z2523 121)⟩,⟨⟨Z882,Z3610,Z882,Z882⟩,(R Z1581 u91 91),(R Z2219 u123 123),Z2742⟩⟩,⟨⟨⟨(R Z443 u2 2),(R u57 Z2919 57),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u70 Z1102 70),Z3810,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1760,Z2348⟩,⟨⟨Z612,Z3237,Z612,Z612⟩,⟨Z1295,Z4047,Z1295,Z1295⟩,(R u6 Z1921 6),Z2434⟩,⟨⟨(R Z763 u8 8),Z3436,(R Z763 u8 8),(R Z763 u8 8)⟩,⟨Z1492,Z4123,Z1492,Z1492⟩,(R u57 Z2083 57),(R u116 Z2571 116)⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3652,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1619,(R Z2247 u60 60),Z2762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R u56 Z2768 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z953,Z3660,Z953,Z953⟩,Z1625,Z2253⟩,⟨⟨Z454,(R u57 Z2924 57),Z454,Z454⟩,⟨(R u7 Z1116 7),Z3828,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1774,Z2358⟩,⟨⟨Z625,(R (R Z3258 u123 123) u125 125),Z625,Z625⟩,⟨Z1306,Z4052,Z1306,Z1306⟩,(R u70 Z1935 70),Z2440⟩,⟨⟨Z777,Z3445,Z777,Z777⟩,⟨Z1499,Z4130,Z1499,Z1499⟩,(R u121 Z2102 121),Z2586⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2806,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z998,Z3715,Z998,Z998⟩,(R u1 Z1659 1),Z2276⟩,⟨⟨Z504,(R u57 Z3010 57),Z504,Z504⟩,⟨(R u71 Z1153 71),Z3868,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1810,Z2378⟩,⟨⟨(R u70 Z664 70),Z3317,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u124 Z1414 124),(R (R Z4070 u27 27) u91 91),(R u124 Z1414 124),(R u124 Z1414 124)⟩,(R u7 Z1971 7),Z2470⟩,⟨⟨Z814,Z3510,Z814,Z814⟩,⟨Z1520,Z4152,Z1520,Z1520⟩,Z2141,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2843,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1041,Z3756,Z1041,Z1041⟩,Z1704,Z2309⟩,⟨⟨Z554,(R u57 Z3123 57),Z554,Z554⟩,⟨Z1194,Z4016,Z1194,Z1194⟩,Z1852,Z2395⟩,⟨⟨(R u7 Z700 7),Z3353,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1450,Z4090,Z1450,Z1450⟩,(R u71 Z2004 71),(R u57 Z2496 57)⟩,⟨⟨Z856,Z3569,Z856,Z856⟩,Z1544,Z2191,Z2721⟩⟩,⟨⟨⟨Z421,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z421,Z421⟩,⟨(R u6 Z1076 6),Z3783,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R Z1741 u66 66),Z2334⟩,⟨⟨Z579,(R (R Z3206 u122 122) u125 125),Z579,Z579⟩,⟨(R u121 Z1261 121),Z4034,(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1892,Z2420⟩,⟨⟨Z735,Z3413,Z735,Z735⟩,⟨(R Z1480 u125 125),Z4108,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R Z2062 u72 72) u120 120),(R u121 Z2532 121)⟩,⟨⟨(R Z895 u66 66),Z3617,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1587,Z2224,(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z141,Z2784,Z141,Z141⟩,⟨Z965,Z3666,Z965,Z965⟩,Z1635,(R u124 Z2259 124)⟩,⟨⟨Z463,(R u57 Z2928 57),Z463,Z463⟩,⟨(R u7 Z1124 7),Z3832,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1784,Z2362⟩,⟨⟨(R u6 Z635 6),(R (R Z3263 u123 123) u125 125),(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1317 u122 122),Z4056,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1944 70),(R Z2456 u64 64)⟩,⟨⟨(R Z786 u72 72),Z3467,(R Z786 u72 72),(R Z786 u72 72)⟩,⟨Z1507,Z4134,Z1507,Z1507⟩,(R u121 Z2109 121),Z2607⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u56 Z2810 56),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1013,Z3721,Z1013,Z1013⟩,(R u65 Z1676 65),Z2287⟩,⟨⟨(R (R Z524 u67 67) u91 91),(R u124 (R u116 Z3096 116) 124),(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨Z1163,Z3876,Z1163,Z1163⟩,(R Z1823 u52 52),Z2382⟩,⟨⟨(R u70 Z673 70),Z3321,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1418,(R (R Z4076 u27 27) u91 91),Z1418,Z1418⟩,(R u7 Z1977 7),Z2476⟩,⟨⟨(R u65 Z828 65),Z3517,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1526,Z4160,Z1526,Z1526⟩,Z2156,(R u124 (R u116 Z2681 116) 124)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2847,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R Z1051 u69 69),Z3760,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1715 u2 2),Z2317⟩,⟨⟨Z559,Z3167,Z559,Z559⟩,⟨(R (R Z1214 u72 72) u120 120),Z4020,(R (R Z1214 u72 72) u120 120),(R (R Z1214 u72 72) u120 120)⟩,Z1863,Z2401⟩,⟨⟨(R u7 Z706 7),Z3375,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1456,Z4094,Z1456,Z1456⟩,(R u56 Z2017 56),(R u57 Z2503 57)⟩,⟨⟨(R Z866 u2 2),Z3593,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1562,Z2196,Z2726⟩⟩,⟨⟨⟨Z428,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z428,Z428⟩,⟨(R u70 Z1089 70),Z3789,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1745 u66 66),Z2339⟩,⟨⟨Z590,Z3211,Z590,Z590⟩,⟨Z1275,Z4038,Z1275,Z1275⟩,(R Z1902 u69 69),Z2425⟩,⟨⟨Z749,Z3420,Z749,Z749⟩,⟨Z1484,Z4114,Z1484,Z1484⟩,(R u57 Z2070 57),(R Z2562 u52 52)⟩,⟨⟨Z899,Z3632,Z899,Z899⟩,(R Z1611 u64 64),Z2230,(R u56 Z2755 56)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2788,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z977 u52 52),Z3689,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1639,(R u124 Z2263 124)⟩,⟨⟨(R Z471 u66 66),(R u121 Z2944 121),(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u7 Z1130 7),Z3839,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1795 u67 67),Z2367⟩,⟨⟨(R u6 Z644 6),(R u124 Z3296 124),(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1321 u122 122),Z4062,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1950 70),(R Z2461 u64 64)⟩,⟨⟨(R Z791 u72 72),Z3483,(R Z791 u72 72),(R Z791 u72 72)⟩,⟨Z1511,Z4140,Z1511,Z1511⟩,Z2121,(R Z2617 u52 52)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u56 Z2814 56),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1025 u5 5),Z3729,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u65 Z1684 65),Z2299⟩,⟨⟨Z528,(R u57 Z3106 57),Z528,Z528⟩,⟨(R u56 Z1172 56),Z3880,(R u56 Z1172 56),(R u56 Z1172 56)⟩,(R u116 Z1831 116),Z2386⟩,⟨⟨(R u70 Z679 70),Z3331,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1422 u91 91),Z4080,(R Z1422 u91 91),(R Z1422 u91 91)⟩,(R u71 Z1991 71),Z2483⟩,⟨⟨(R u65 Z835 65),Z3524,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1531,(R Z2166 u122 122),(R u124 (R u116 Z2693 116) 124)⟩⟩,⟨⟨⟨(R u65 Z402 65),(R Z2854 u120 120),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1057,Z3764,Z1057,Z1057⟩,Z1721,(R Z2326 u125 125)⟩,⟨⟨Z568,(R Z3182 u64 64),Z568,Z568⟩,⟨(R u57 Z1225 57),Z4024,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R Z1875 u5 5),Z2411⟩,⟨⟨(R u71 Z720 71),Z3382,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1465,Z4100,Z1465,Z1465⟩,(R u56 Z2025 56),(R u121 Z2516 121)⟩,⟨⟨Z876,Z3602,Z876,Z876⟩,Z1570,Z2207,Z2733⟩⟩,⟨⟨⟨Z437,(R u57 Z2916 57),Z437,Z437⟩,⟨(R u70 Z1097 70),Z3803,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1751,Z2343⟩,⟨⟨(R Z602 u5 5),(R Z3234 u64 64),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1292,Z4042,Z1292,Z1292⟩,(R u6 Z1915 6),Z2431⟩,⟨⟨Z758,Z3432,Z758,Z758⟩,⟨Z1488,Z4118,Z1488,Z1488⟩,(R u57 Z2078 57),(R Z2567 u52 52)⟩,⟨⟨Z925,Z3642,Z925,Z925⟩,Z1616,Z2238,Z2759⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R Z2801 u120 120),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨(R u116 Z990 116),Z3708,(R u116 Z990 116),(R u116 Z990 116)⟩,(R u1 Z1650 1),Z2267⟩,⟨⟨Z478,(R u57 Z2953 57),Z478,Z478⟩,⟨(R u71 Z1146 71),Z3861,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1799,Z2372⟩,⟨⟨(R u6 Z651 6),(R u124 Z3303 124),(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1389,(R (R Z4066 u27 27) u91 91),Z1389,Z1389⟩,(R u7 Z1962 7),Z2465⟩,⟨⟨(R u1 Z802 1),Z3500,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1516,Z4146,Z1516,Z1516⟩,Z2135,(R u116 Z2623 116)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2819,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1034,Z3739,Z1034,Z1034⟩,Z1695,Z2303⟩,⟨⟨Z550,(R u57 Z3116 57),Z550,Z550⟩,⟨(R u56 Z1181 56),Z3884,(R u56 Z1181 56),(R u56 Z1181 56)⟩,(R u116 Z1841 116),Z2390⟩,⟨⟨(R u7 Z691 7),Z3339,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1433,Z4084,Z1433,Z1433⟩,(R u71 Z1999 71),Z2487⟩,⟨⟨Z847,Z3563,Z847,Z847⟩,Z1536,Z2170,Z2706⟩⟩,⟨⟨⟨(R u65 Z409 65),(R u56 Z2862 56),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1069 6),Z3776,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1727,Z2330⟩,⟨⟨Z575,Z3199,Z575,Z575⟩,⟨(R u121 Z1249 121),Z4030,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1883,Z2415⟩,⟨⟨(R u71 Z727 71),Z3388,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R Z1476 u125 125),Z4104,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2042,(R u121 Z2525 121)⟩,⟨⟨Z886,Z3613,Z886,Z886⟩,(R Z1582 u91 91),(R Z2220 u123 123),Z2745⟩⟩,⟨⟨⟨(R Z446 u2 2),(R u57 Z2920 57),(R Z446 u2 2),(R Z446 u2 2)⟩,⟨(R u70 Z1103 70),Z3816,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1763,Z2351⟩,⟨⟨Z613,Z3245,Z613,Z613⟩,⟨Z1298,(R (R Z4048 u27 27) u91 91),Z1298,Z1298⟩,(R u6 Z1923 6),Z2435⟩,⟨⟨Z769,Z3437,Z769,Z769⟩,⟨Z1493,Z4124,Z1493,Z1493⟩,(R u121 Z2093 121),Z2573⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3653,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1620,(R Z2248 u60 60),(R u56 Z2764 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1672693 ok1672693)
