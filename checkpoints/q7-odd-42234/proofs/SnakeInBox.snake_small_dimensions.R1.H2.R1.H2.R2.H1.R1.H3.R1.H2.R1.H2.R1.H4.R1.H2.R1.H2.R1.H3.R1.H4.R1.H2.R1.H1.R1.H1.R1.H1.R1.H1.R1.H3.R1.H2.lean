import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506487) (lf 155653) (lf 155653)) (node (lf 30239321546787) (lf 123159530176596) (lf 30239321546787) (lf 30239321546787)) (lf 9445602264933595480224) (lf 130307497435301)) (node (node (lf 1695903) (lf 3506539) (lf 1695903) (lf 1695903)) (lf 7315365933) (lf 113813212455107) (lf 139104127590605)) (node (node (lf 84628054252196339615170568) (lf 1523847) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 101167217803412) (lf 121510599237829) (lf 16711884985)) (node (node (lf 12819095707) (lf 16912678936) (lf 12819095707) (lf 12819095707)) (lf 35738221977645) (lf 139103053766813) (lf 3195149))) (node (node (node (lf 73733) (lf 3293509) (lf 73733) (lf 73733)) (node (lf 100617059360931) (lf 15302606948) (lf 100617059360931) (lf 100617059360931)) (lf 55531042086981) (lf 1071984270166769830)) (node (node (lf 10403094675) (lf 3187075) (lf 10403094675) (lf 10403094675)) (lf 7449485359) (lf 14832738507) (lf 132507192058063)) (node (node (lf 7969822186296669536392) (lf 16643981319) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 31339772813337) (lf 14430036119) (lf 17249067199)) (node (node (lf 87046200935750735069642768) (lf 100067638165556) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139101174472877) (lf 1576312652513787934) (lf 3227925))) (node (node (node (lf 1630343) (lf 3424597) (lf 1630343) (lf 1630343)) (node (lf 92919941079177) (lf 17047519332) (lf 92919941079177) (lf 92919941079177)) (lf 56630687948871) (lf 132506789404841)) (node (node (lf 117110136283283) (lf 1523717) (lf 117110136283283) (lf 117110136283283)) (lf 62126769446959) (lf 7449731143) (lf 141303419363565)) (node (node (lf 2214830101) (lf 14228267092) (lf 2214830101) (lf 2214830101)) (lf 66524279021593) (lf 16711885015) (lf 141304224751841)) (node (node (lf 11208532131) (lf 117659958689846) (lf 11208532131) (lf 11208532131)) (lf 140200686117051) (lf 9371954918371161129118) (lf 3359011))) (node (node (node (lf 1417349) (lf 3440993) (lf 1417349) (lf 1417349)) (lf 1342097980676988962) (lf 15638077637) (lf 909387)) (node (node (lf 47832446984211) (lf 16107217008) (lf 47832446984211) (lf 47832446984211)) (lf 132504104607913) (lf 12396644407632502292496) (lf 2089191)) (node (node (lf 14832607389) (lf 2064529) (lf 14832607389) (lf 14832607389)) (lf 136902151184553) (lf 999920078253801626) (lf 3285391)) (node (node (lf 95119098552483) (lf 16107651184) (lf 95119098552483) (lf 95119098552483)) (lf 1581121) (lf 9445746397716005191888) (lf 3195179)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277117) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628540153895) (lf 136353669906516) (lf 56628540153895) (lf 56628540153895)) (lf 4765294659) (lf 129757741613220)) (node (node (lf 139273) (lf 3441009) (lf 139273) (lf 139273)) (lf 15906218155) (lf 113263389532354) (lf 1080994217999302828)) (node (node (lf 84122774184073) (lf 14228185172) (lf 84122774184073) (lf 84122774184073)) (lf 34638307581975) (lf 990910679573102740) (lf 1153058409375531192)) (node (node (lf 14966841503) (lf 12483625000) (lf 14966841503) (lf 14966841503)) (lf 106115557187765) (lf 139103322218701) (lf 3326221))) (node (node (node (lf 1122437) (lf 3227975) (lf 1122437) (lf 1122437)) (node (lf 8486322024707295297670) (lf 2064602) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14295802051) (lf 57731273498665)) (node (node (lf 29138736029715) (lf 1105925) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 15906513101) (lf 140203773452495)) (node (node (lf 17044376608787) (lf 2080775) (lf 17044376608787) (lf 17044376608787)) (lf 66524816023607) (lf 66526426882133) (lf 17114718399)) (node (node (lf 123705863938201) (lf 117659824472116) (lf 123705863938201) (lf 123705863938201)) (lf 7084401006900703232156) (lf 140202833862875) (lf 3375385))) (node (node (node (lf 11342651529) (lf 3359063) (lf 11342651529) (lf 11342651529)) (node (lf 128104984289445) (lf 17047535718) (lf 128104984289445) (lf 128104984289445)) (lf 14430036163) (lf 136905372803301)) (node (node (lf 117110136348821) (lf 14227767301) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446953) (lf 14966989007) (lf 132507191877809)) (node (node (lf 6241361941) (lf 1786001) (lf 6241361941) (lf 6241361941)) (lf 136901614297269) (lf 123709622493337) (lf 141304224555201)) (node (node (lf 1351717) (lf 126456051843126) (lf 1351717) (lf 1351717)) (lf 140200686117039) (lf 53332690051105) (lf 3195173))) (node (node (node (lf 1679533) (lf 3391845) (lf 1679533) (lf 1679533)) (lf 102816082649251) (lf 15637979273) (lf 7584194661)) (node (node (lf 87421443301523) (lf 2064517) (lf 87421443301523) (lf 87421443301523)) (lf 8855301943827363070096) (lf 16174948559) (lf 1892535)) (node (node (lf 4228128799) (lf 98966247473176) (lf 4228128799) (lf 4228128799)) (lf 9150449853405433594024) (lf 53332555767885) (lf 3416479)) (node (node (lf 125905692565667) (lf 116561118134336) (lf 125905692565667) (lf 125905692565667)) (lf 35738221944865) (lf 9445746397715736690848) (lf 3309873)))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 123159664394326) (lf 56628540203047) (lf 56628540203047)) (lf 13356277955) (lf 57731273252903)) (node (node (lf 1187977) (lf 3252619) (lf 1187977) (lf 1187977)) (lf 12684992677) (lf 5436448837) (lf 7584211047)) (node (node (lf 101715631349909) (lf 1785991) (lf 101715631349909) (lf 101715631349909)) (lf 11437260579666835849238) (lf 990910679573102740) (lf 139104127525053)) (node (node (lf 35736342749209) (lf 14631108648) (lf 35736342749209) (lf 35736342749209)) (lf 103916399665325) (lf 9298167940976811344076) (lf 3260687))) (node (node (node (lf 1105927) (lf 3195211) (lf 1105927) (lf 1105927)) (node (lf 26940786663433) (lf 131956428636256) (lf 26940786663433) (lf 26940786663433)) (lf 15369609413) (lf 66528037642341)) (node (node (lf 46731190542357) (lf 1089553) (lf 46731190542357) (lf 46731190542357)) (lf 11745452199) (lf 8707854109071898132676) (lf 1144046262788145326)) (node (node (lf 120409073885339) (lf 12080783412) (lf 120409073885339) (lf 120409073885339)) (lf 35737953542185) (lf 66526426882073) (lf 141304359002353)) (node (node (lf 8264866511433774596240) (lf 126455917625396) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1564735) (lf 123710025162911) (lf 3522841))) (node (node (node (lf 368669) (lf 3490135) (lf 368669) (lf 368669)) (node (lf 6789194545579406164104) (lf 16913465464) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 15503909063) (lf 136904835899561)) (node (node (lf 7822230220957885309060) (lf 1785861) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 106114751783085) (lf 16040714443) (lf 8892402629997261095088)) (node (node (lf 10537361557) (lf 15302008932) (lf 10537361557) (lf 10537361557)) (lf 136901614297257) (lf 15101272217) (lf 9482770504547611443392)) (node (node (lf 55528357404707) (lf 17047142454) (lf 55528357404707) (lf 55528357404707)) (lf 140200551866551) (lf 12986944728738600517664) (lf 3162407))) (node (node (node (lf 9961593105864873607174) (lf 3539301) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288703019) (lf 972891882010476680) (lf 7315693613)) (node (node (lf 118208171548823) (lf 1105937) (lf 118208171548823) (lf 118208171548823)) (lf 1387141674337476628) (lf 16175079633) (lf 206716307046488)) (node (node (lf 6375596055) (lf 116558433779736) (lf 6375596055) (lf 6375596055)) (lf 103916399583387) (lf 123709890978005) (lf 3547567)) (node (node (lf 125906229469349) (lf 125357211287616) (lf 125906229469349) (lf 125906229469349)) (lf 11806208974138999439392) (lf 1603340847951945796) (lf 3424565)))) (node (node (node (node (lf 1597587) (lf 3457347) (lf 1597587) (lf 1597587)) (node (lf 100616656707747) (lf 136353804124246) (lf 100616656707747) (lf 100616656707747)) (lf 1613893) (lf 13208364209916567142438)) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 7315497029) (lf 62129856897071)) (node (node (lf 119309428072601) (lf 15301927012) (lf 119309428072601) (lf 119309428072601)) (lf 855785096552431766) (lf 1540282755513507862) (lf 1153060608667254972)) (node (node (lf 53328528777241) (lf 131952670539816) (lf 53328528777241) (lf 53328528777241)) (lf 139100906021021) (lf 9298167940976408625308) (lf 3424531))) (node (node (node (lf 581639) (lf 3244369) (lf 581639) (lf 581639)) (node (lf 89464347826474012186542088) (lf 126459138850916) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 1630279) (lf 132506789404901)) (node (node (lf 86321931657363) (lf 12080021509) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 7449747535) (lf 13577312605488510992432)) (node (node (lf 837756402579759250) (lf 1523857) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119897) (lf 66526963769369) (lf 141304358904033)) (node (node (lf 1335331) (lf 17047126068) (lf 1335331) (lf 1335331)) (lf 1432179319744348190) (lf 122610245099679) (lf 3490077))) (node (node (node (lf 1286289) (lf 3277151) (lf 1286289) (lf 1286289)) (lf 8560118009301034123400) (lf 13356277897) (lf 16175145129)) (node (node (lf 30238650343447) (lf 15301640197) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607919) (lf 8781650092566125297862) (lf 2089209)) (node (node (lf 12684894365) (lf 16107315312) (lf 12684894365) (lf 12684894365)) (lf 101716973658265) (lf 121510733373595) (lf 3195139)) (node (node (lf 55528894308389) (lf 1786042) (lf 55528894308389) (lf 55528894308389)) (lf 7084410014100092207262) (lf 141302345490653) (lf 3424553))) (node (node (node (lf 1302663) (lf 3457383) (lf 1302663) (lf 1302663)) (lf 4094042157) (lf 1044953874766004360) (lf 132507057823949)) (node (node (lf 7896026205551422750854) (lf 12080021511) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103916265447573) (lf 1531274456747122756) (lf 1693419987324829752)) (node (node (lf 10805829783) (lf 125354526933016) (lf 10805829783) (lf 10805829783)) (lf 855787295844155546) (lf 121510733455565) (lf 3227913)) (node (node (lf 8412526037914533249156) (lf 16913006656) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 106115691323553) (lf 13134568226422339960868) (lf 3359031))))) (node (node (node (node (node (lf 286739) (lf 3522871) (lf 286739) (lf 286739)) (node (lf 56627600613411) (lf 125358553464916) (lf 56627600613411) (lf 56627600613411)) (lf 9445602264933327044768) (lf 129757943210180)) (node (node (lf 1695919) (lf 3285391) (lf 1695919) (lf 1695919)) (lf 11879686315) (lf 120410416455883) (lf 139104127590573)) (node (node (lf 84628054252200188107210760) (lf 12885426183) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103366241058964) (lf 121510599237781) (lf 141303956185273)) (node (node (lf 14966579355) (lf 17046896664) (lf 14966579355) (lf 14966579355)) (lf 35738221977629) (lf 123709890928845) (lf 3244301))) (node (node (node (lf 172037) (lf 3342661) (lf 172037) (lf 172037)) (node (lf 127005338427555) (lf 15436824678) (lf 127005338427555) (lf 127005338427555)) (lf 11953868503918561476612) (lf 1908841)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (lf 3154468903) (lf 15906480331) (lf 132507192058031)) (node (node (lf 7969822190145161576584) (lf 16644104312) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279136309) (lf 999917878962077846) (lf 141304358887615)) (node (node (lf 106113677910169) (lf 12483723316) (lf 106113677910169) (lf 106113677910169)) (lf 139101174472861) (lf 1576312102153994270) (lf 3162391))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (node (lf 128104447402149) (lf 131956831289446) (lf 128104447402149) (lf 128104447402149)) (lf 12027664488512300269574) (lf 16712016103)) (node (node (lf 99516339658901) (lf 1523845) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605737) (lf 7449862223) (lf 141303419363561)) (node (node (lf 4093911069) (lf 14362001425) (lf 4093911069) (lf 4093911069)) (lf 106115288719541) (lf 14564384921) (lf 141304224751809)) (node (node (lf 11476967587) (lf 14631223350) (lf 11476967587) (lf 11476967587)) (lf 106115691372719) (lf 9371954918370892693662) (lf 3391779))) (node (node (node (lf 1679493) (lf 3490145) (lf 1679493) (lf 1679493)) (lf 96218878664867) (lf 14027366537) (lf 909355)) (node (node (lf 47832447049751) (lf 16643981317) (lf 47832447049751) (lf 47832447049751)) (lf 7084346957107568115856) (lf 12396716465226540220432) (lf 2089175)) (node (node (lf 8117414157133615939732) (lf 2080785) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184537) (lf 120960977551514) (lf 3318163)) (node (node (lf 99517145063587) (lf 16644522104) (lf 99517145063587) (lf 99517145063587)) (lf 35738356260913) (lf 8302034753247350751392) (lf 3309867)))) (node (node (node (node (lf 1204357) (lf 3277119) (lf 1204357) (lf 1204357)) (node (lf 30239724199971) (lf 16913170516) (lf 30239724199971) (lf 30239724199971)) (lf 5033730115) (lf 1062977070777794724)) (node (node (lf 270353) (lf 3457393) (lf 270353) (lf 270353)) (lf 11879686309) (lf 119860593524939) (lf 1135039063399170220)) (node (node (lf 101715094462613) (lf 14362001415) (lf 101715094462613) (lf 101715094462613)) (lf 1396149973103861798) (lf 120960776315028) (lf 141304224653533)) (node (node (lf 8191210140627843104918) (lf 105564391079976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187757) (lf 139103322218653) (lf 3162383))) (node (node (node (lf 1220741) (lf 3293511) (lf 1220741) (lf 1220741)) (node (lf 1384489) (lf 2080986) (lf 1384489) (lf 1384489)) (lf 15369543875) (lf 66528037642343)) (node (node (lf 46730922074131) (lf 1089543) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 14832738501) (lf 1144046262788341966)) (node (node (lf 155033153011739) (lf 2080903) (lf 155033153011739) (lf 155033153011739)) (lf 31339772715033) (lf 48934106603545) (lf 17114587327)) (node (node (lf 123708011454621) (lf 14631206964) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808194401632412) (lf 123710025195679) (lf 3408153))) (node (node (node (lf 6198790635083801870468) (lf 3408215) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 136355548954736) (lf 128104447385737) (lf 128104447385737)) (lf 15503777987) (lf 16175145189)) (node (node (lf 6641530511650192507012) (lf 14228168788) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 91880723694654925561987088) (lf 16040730831) (lf 141303419347177)) (node (node (lf 6241624093) (lf 15033171985) (lf 6241624093) (lf 6241624093)) (lf 106115288719529) (lf 16711885013) (lf 141303956119745)) (node (node (lf 29139809902627) (lf 131953610063926) (lf 29139809902627) (lf 29139809902627)) (lf 140200686117023) (lf 53332689952801) (lf 3227941))) (node (node (node (lf 918828892453732484) (lf 3424613) (lf 918828892453732484) (lf 918828892453732484)) (lf 95669055742114) (lf 15638143185) (lf 7584194637)) (node (node (lf 100615582834835) (lf 2080773) (lf 100615582834835) (lf 100615582834835)) (lf 1482805) (lf 132506252353743) (lf 1761463)) (node (node (lf 6375612447) (lf 100065759117336) (lf 6375612447) (lf 6375612447)) (lf 9150449853405433594008) (lf 53332555767837) (lf 3449251)) (node (node (lf 125906229436579) (lf 117660629778496) (lf 125906229436579) (lf 125906229436579)) (lf 11806208975238779568176) (lf 9445746396616225063072) (lf 3326257)))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 125358687682646) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13624713411) (lf 61029808136231)) (node (node (lf 1319057) (lf 3375481) (lf 1319057) (lf 1319057)) (lf 15906218149) (lf 6241787981) (lf 7584211023)) (node (node (lf 119307817394325) (lf 15033171975) (lf 119307817394325) (lf 119307817394325)) (lf 12819308727) (lf 1761367) (lf 140754468831452)) (node (node (lf 53328528793625) (lf 123156577386536) (lf 53328528793625) (lf 53328528793625)) (lf 103916399665309) (lf 8265136760400524181660) (lf 3293455))) (node (node (node (lf 73735) (lf 3342667) (lf 73735) (lf 73735)) (node (lf 57727112241161) (lf 136354475212896) (lf 57727112241161) (lf 57727112241161)) (lf 15369674949) (lf 62129454227497)) (node (node (lf 46732801155093) (lf 1187973) (lf 46732801155093) (lf 46732801155093)) (lf 12819226795) (lf 1695823) (lf 1974385)) (node (node (lf 120407194820755) (lf 12214255633) (lf 120407194820755) (lf 120407194820755)) (lf 35737953542169) (lf 66526963769429) (lf 141304359002337)) (node (node (lf 8265006124671624773776) (lf 131953475846196) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 35738356211759) (lf 140202833862815) (lf 3162395))) (node (node (node (lf 630813) (lf 3539287) (lf 630813) (lf 630813)) (node (lf 8560118009301034123428) (lf 17047683192) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 8486466157489704943750) (lf 15638241449)) (node (node (lf 1237015) (lf 1785989) (lf 1237015) (lf 1237015)) (lf 132503030849709) (lf 14966972615) (lf 9445818464107209818288)) (node (node (lf 12684861595) (lf 15435874321) (lf 12684861595) (lf 12684861595)) (lf 106115288703145) (lf 16711884953) (lf 9482761497348356702400)) (node (node (lf 55528894275619) (lf 12886425664) (lf 55528894275619) (lf 55528894275619)) (lf 140200551866543) (lf 12986944728738600452128) (lf 3211559))) (node (node (node (lf 1302673) (lf 3359079) (lf 1302673) (lf 1302673)) (lf 3020251173) (lf 1044949476048404616) (lf 62129722662989)) (node (node (lf 118209782161559) (lf 1187975) (lf 118209782161559) (lf 118209782161559)) (lf 1387139475112755220) (lf 8855446076609906966672) (lf 206716307046456)) (node (node (lf 6375858207) (lf 117657945423896) (lf 6375858207) (lf 6375858207)) (lf 105015911211163) (lf 123709890977997) (lf 3383707)) (node (node (lf 125906229502117) (lf 126456722931776) (lf 125906229502117) (lf 125906229502117)) (lf 141300197744829) (lf 1603340847951945764) (lf 3473717)))) (node (node (node (node (lf 1597603) (lf 3178821) (lf 1597603) (lf 1597603)) (node (lf 127004935774371) (lf 16913186902) (lf 127004935774371) (lf 127004935774371)) (lf 46734412128323) (lf 1612345848116068390)) (node (node (lf 1543675923) (lf 3473785) (lf 1543675923) (lf 1543675923)) (lf 3288719403) (lf 7315628109) (lf 7449927759)) (node (node (lf 6789122479188201341064) (lf 15436144742) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 1540279456911376406) (lf 139104060407996)) (node (node (lf 53330676293661) (lf 136350717116456) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138605) (lf 1826911) (lf 3522835))) (node (node (node (lf 1122439) (lf 3342673) (lf 1122439) (lf 1122439)) (node (lf 89464347826477860678582280) (lf 131956697071716) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 47834057990211) (lf 15638257893)) (node (node (lf 99516071190675) (lf 12080685108) (lf 99516071190675) (lf 99516071190675)) (lf 16040583343) (lf 5302214727) (lf 13577312605488510795824)) (node (node (lf 981871590655615122) (lf 12885426193) (lf 981871590655615122) (lf 981871590655615122)) (lf 35737953443865) (lf 14564384981) (lf 141304358904001)) (node (node (lf 2617548835) (lf 12483739702) (lf 2617548835) (lf 2617548835)) (lf 106115691405495) (lf 140202699612367) (lf 3490079))) (node (node (node (lf 1417361) (lf 3318163) (lf 1417361) (lf 1417361)) (lf 8560118009301034107016) (lf 15638077639) (lf 16712016041)) (node (node (lf 47830836387863) (lf 15301910628) (lf 47830836387863) (lf 47830836387863)) (lf 106114751766697) (lf 1712209) (lf 2040039)) (node (node (lf 14832378013) (lf 16643981329) (lf 14832378013) (lf 14832378013)) (lf 136901614280873) (lf 122610245001371) (lf 3219847)) (node (node (lf 55528894341157) (lf 15033909344) (lf 55528894341157) (lf 55528894341157)) (lf 9371810785588751483038) (lf 141302345490649) (lf 3457321))) (node (node (node (lf 1433735) (lf 3506535) (lf 1433735) (lf 1433735)) (lf 7315267629) (lf 1663051) (lf 132507057823917)) (node (node (lf 1253401) (lf 12080701492) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 1531274456747122708) (lf 17249018089)) (node (node (lf 12819112095) (lf 126454038577176) (lf 12819112095) (lf 12819112095)) (lf 103366643761306) (lf 139103053766869) (lf 3293449)) (node (node (lf 8412526040113556504708) (lf 17047224384) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 7121298999747529801888) (lf 130307766132933) (lf 3408183))))) (node (node (node (node (node (lf 548883) (lf 3178813) (lf 548883) (lf 548883)) (node (lf 30239724216359) (lf 126458065109076) (lf 30239724216359) (lf 30239724216359)) (lf 9445602263833815416992) (lf 129757943210148)) (node (node (lf 927837191354318982) (lf 3375473) (lf 927837191354318982) (lf 927837191354318982)) (lf 11611234469) (lf 120410282221763) (lf 1135039063399366860)) (node (node (lf 84628054252200188107194376) (lf 12886007872) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 846777897163456660) (lf 121510330671253) (lf 141303956054201)) (node (node (lf 12819095703) (lf 98967321215016) (lf 12819095703) (lf 12819095703)) (lf 1423172670715166748) (lf 139103322218709) (lf 3260685))) (node (node (node (lf 303109) (lf 3162439) (lf 303109) (lf 303109)) (node (lf 6715398561535624495238) (lf 16107913328) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 11953940561512599404548) (lf 62129454243941)) (node (node (lf 84672462880915) (lf 3416479) (lf 84672462880915) (lf 84672462880915)) (lf 4228243495) (lf 14027432133) (lf 140203907735759)) (node (node (lf 7969822190145161560200) (lf 2064391) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 35737953558569) (lf 1777753) (lf 141304358756543)) (node (node (lf 123705863954585) (lf 105565196386356) (lf 123705863954585) (lf 123705863954585)) (lf 139100905971885) (lf 123710025195735) (lf 3227927))) (node (node (node (lf 9739988966106397196292) (lf 3490133) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101716705222823) (lf 136354877866086) (lf 101716705222823) (lf 101716705222823)) (lf 12027736546106338197510) (lf 136904835915945)) (node (node (lf 117108525703317) (lf 12885426181) (lf 117108525703317) (lf 117108525703317)) (lf 62125695672361) (lf 14027448523) (lf 132507192074449)) (node (node (lf 6241394717) (lf 14362484822) (lf 6241394717) (lf 6241394717)) (lf 101717107974313) (lf 15101272277) (lf 141304224686305)) (node (node (lf 11476983971) (lf 123157516910646) (lf 11476983971) (lf 11476983971)) (lf 106115691372703) (lf 1843297) (lf 3522851))) (node (node (node (lf 1417373) (lf 3514795) (lf 1417373) (lf 1417373)) (lf 102816082665643) (lf 15638143173) (lf 1630363545496010794)) (node (node (lf 84022336846697872777953286) (lf 16644087928) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8855234388183685070992) (lf 14027448525) (lf 2089143)) (node (node (lf 1302559) (lf 2080913) (lf 1302559) (lf 1302559)) (lf 136901614182553) (lf 122060489179290) (lf 3326211)) (node (node (lf 125905424130211) (lf 2064570) (lf 125905424130211) (lf 125905424130211)) (lf 35738356260897) (lf 9445746397716005191840) (lf 3178801)))) (node (node (node (node (lf 1335429) (lf 3309887) (lf 1335429) (lf 1335429)) (node (lf 56628003266595) (lf 17047388244) (lf 56628003266595) (lf 56628003266595)) (lf 5033746499) (lf 1892455)) (node (node (lf 401425) (lf 3482023) (lf 401425) (lf 401425)) (lf 12685025453) (lf 1679437) (lf 1135037413527748780)) (node (node (lf 119307280507029) (lf 14362402902) (lf 119307280507029) (lf 119307280507029)) (lf 1396149973103861782) (lf 118761551593620) (lf 141304224653501)) (node (node (lf 1318945) (lf 116559507521576) (lf 1318945) (lf 1318945)) (lf 106115557187741) (lf 139103053717709) (lf 3211535))) (node (node (node (lf 1351813) (lf 3342663) (lf 1351813) (lf 1351813)) (node (lf 26940786663461) (lf 125359358771296) (lf 26940786663461) (lf 26940786663461)) (lf 125907840311491) (lf 62129454243881)) (node (node (lf 46731190509587) (lf 1106053) (lf 46731190509587) (lf 46731190509587)) (lf 11879702695) (lf 15906480325) (lf 1144046262788341934)) (node (node (lf 120407194837147) (lf 10201735192) (lf 120407194837147) (lf 120407194837147)) (lf 66524279136297) (lf 66526963769431) (lf 1153061708313116862)) (node (node (lf 123708011454617) (lf 123157382692916) (lf 123708011454617) (lf 123708011454617)) (lf 9298010295745849426076) (lf 123710025162959) (lf 3424537))) (node (node (node (lf 630801) (lf 3424599) (lf 630801) (lf 630801)) (node (lf 101716705222793) (lf 16913399920) (lf 101716705222793) (lf 101716705222793)) (lf 14430101703) (lf 132506789388457)) (node (node (lf 7822122132367603810436) (lf 14362001413) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 91882494582086001678942224) (lf 13893198023) (lf 9445818464107210014928)) (node (node (lf 85837127663781805736280084) (lf 15033573472) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115288719513) (lf 14564368537) (lf 141303419248833)) (node (node (lf 55528088969251) (lf 136351656640566) (lf 55528088969251) (lf 55528088969251)) (lf 105015911309487) (lf 53332555735073) (lf 3309861))) (node (node (node (lf 385055) (lf 3457381) (lf 385055) (lf 385055)) (lf 102266259734699) (lf 14564335753) (lf 7584194605)) (node (node (lf 118207768879251) (lf 2080901) (lf 118207768879251) (lf 118207768879251)) (lf 33538661720085) (lf 15101206733) (lf 1144050660230742198)) (node (node (lf 6375596059) (lf 12483493912) (lf 6375596059) (lf 6375596059)) (lf 9150449853405433495704) (lf 1567305453124812828) (lf 3482023)) (node (node (lf 99517413531813) (lf 14631305280) (lf 99517413531813) (lf 99517413531813)) (lf 11806208975238779568160) (lf 1876069) (lf 3375413)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 126458199326806) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13624729795) (lf 1612349146718330950)) (node (node (lf 1450129) (lf 3408249) (lf 1450129) (lf 1450129)) (lf 15906349229) (lf 7315529805) (lf 7584210991)) (node (node (lf 101715094446217) (lf 15033491552) (lf 101715094446217) (lf 101715094446217)) (lf 105015642742935) (lf 52232641372183) (lf 140754468831420)) (node (node (lf 53330676293663) (lf 125355600674856) (lf 53330676293663) (lf 53330676293663)) (lf 139100906021045) (lf 9298167940976811344028) (lf 3326223))) (node (node (node (lf 188423) (lf 3178833) (lf 188423) (lf 188423)) (node (lf 26940786647049) (lf 16913268832) (lf 26940786647049) (lf 26940786647049)) (lf 125908377247941) (lf 66527500738601)) (node (node (lf 46732801187861) (lf 10201636888) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 5436465223) (lf 62129722499121)) (node (node (lf 120409073901723) (lf 12215001142) (lf 120409073901723) (lf 120409073901723)) (lf 66524816023605) (lf 53332287332377) (lf 141304359002305)) (node (node (lf 8265006124671624741008) (lf 136351522422836) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356211743) (lf 122610245099727) (lf 3195163))) (node (node (node (lf 630829) (lf 3277149) (lf 630829) (lf 630829)) (node (lf 8560081976655523119240) (lf 2081020) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14564253893) (lf 16712081641)) (node (node (lf 30238247673875) (lf 15033171973) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783081) (lf 16040714439) (lf 9445818464106941382832)) (node (node (lf 14832345243) (lf 15436226662) (lf 14832345243) (lf 14832345243)) (lf 106115288703129) (lf 9150593986187843240088) (lf 3162371)) (node (node (lf 29140078370853) (lf 14228602964) (lf 29140078370853) (lf 29140078370853)) (lf 140200551866527) (lf 12986944728738332016672) (lf 3227943))) (node (node (node (lf 1433745) (lf 3408231) (lf 1433745) (lf 1433745)) (lf 4094009387) (lf 1044953874094915720) (lf 62129722662957)) (node (node (lf 7896026202252887867526) (lf 10201653272) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1387141674136010772) (lf 1744981) (lf 206716306915384)) (node (node (lf 86441664369572614550798358) (lf 14630977560) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 104466222637226) (lf 139103322218715) (lf 3178761)) (node (node (lf 6641602578041397330052) (lf 131954281152576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691389105) (lf 1603338648727093284) (lf 3506485)))) (node (node (node (node (lf 873787397950718084) (lf 3195205) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 100617059377319) (lf 17047404630) (lf 100617059377319) (lf 100617059377319)) (lf 55530505150531) (lf 13208364209916567142438)) (node (node (lf 1234000593027235859) (lf 3506553) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 3288719399) (lf 14027432139) (lf 7449927727)) (node (node (lf 7969714099905612644488) (lf 16107044871) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737953558581) (lf 12617996333166656798742) (lf 17249067247)) (node (node (lf 53330676293657) (lf 16912810024) (lf 53330676293657) (lf 53330676293657)) (lf 106115557138589) (lf 53332690001999) (lf 3178773))) (node (node (node (lf 1237127) (lf 3375445) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678565896) (lf 136354743648356) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 56630151012419) (lf 128108608659625)) (node (node (lf 117108257235091) (lf 12214255621) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715651750) (lf 6375989323) (lf 13577312605488242360368)) (node (node (lf 981886983818403986) (lf 12886089792) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524816023593) (lf 119311441764505) (lf 141304358772929)) (node (node (lf 2886000675) (lf 105565330604086) (lf 2886000675) (lf 2886000675)) (lf 106115691405487) (lf 140202699612319) (lf 3211553))) (node (node (node (lf 1679505) (lf 3342687) (lf 1679505) (lf 1679505)) (lf 1400875) (lf 15638143175) (lf 9150666052579048063144)) (node (node (lf 47832447000599) (lf 15436128358) (lf 47832447000599) (lf 47832447000599)) (lf 132503030833321) (lf 62128917192783) (lf 2040023)) (node (node (lf 12684861589) (lf 16644186232) (lf 12684861589) (lf 12684861589)) (lf 136901614280857) (lf 122060556427466) (lf 3227907)) (node (node (lf 88253503491431971867082756) (lf 15302344804) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9371810785588483047582) (lf 141302345490641) (lf 3522857))) (node (node (node (lf 1695879) (lf 3391851) (lf 1695879) (lf 1695879)) (lf 4094009381) (lf 5167996995) (lf 139104396091597)) (node (node (lf 18143619751945) (lf 12214919222) (lf 18143619751945) (lf 18143619751945)) (lf 103366442524836) (lf 1531272257522401300) (lf 17249018041)) (node (node (lf 14966595743) (lf 131951596797976) (lf 14966595743) (lf 14966595743)) (lf 104466155389082) (lf 121510733455517) (lf 3326217)) (node (node (lf 8412526040113757855876) (lf 117661971955796) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9445602264933595545776) (lf 130307766132901) (lf 3424567))))) (node (node (node (node (node (lf 548899) (lf 3195197) (lf 548899) (lf 548899)) (node (lf 56628003282983) (lf 131955623329876) (lf 56628003282983) (lf 56628003282983)) (lf 1597507) (lf 127558718357668)) (node (node (lf 1187857) (lf 3408241) (lf 1187857) (lf 1187857)) (lf 12684992683) (lf 120410416439491) (lf 1135039063399366828)) (node (node (lf 88520954929301) (lf 14227767303) (lf 88520954929301) (lf 88520954929301)) (lf 1499191) (lf 120960776315076) (lf 136904835801273)) (node (node (lf 14966579351) (lf 100066832859176) (lf 14966579351) (lf 14966579351)) (lf 1423171020843745308) (lf 123709890928797) (lf 3293453))) (node (node (node (lf 565253) (lf 3211591) (lf 565253) (lf 565253)) (node (lf 8486322024707362447494) (lf 16644784248) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 13758931139) (lf 66527500755045)) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 14832771277) (lf 140203907735727)) (node (node (lf 1269787) (lf 2064519) (lf 1269787) (lf 1269787)) (lf 35737953558553) (lf 53332287348821) (lf 17114718431)) (node (node (lf 106113677893785) (lf 116560312827956) (lf 106113677893785) (lf 106113677893785)) (lf 139100905971869) (lf 123710025195727) (lf 3277079))) (node (node (node (lf 9740061023700435124228) (lf 3539285) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104984289447) (lf 16913317990) (lf 128104984289447) (lf 128104984289447)) (lf 13893165251) (lf 15638257833)) (node (node (lf 117110136316053) (lf 12885991488) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446957) (lf 14027448519) (lf 141303419363505)) (node (node (lf 4093878293) (lf 1785873) (lf 4093878293) (lf 4093878293)) (lf 101717107974297) (lf 136904298930389) (lf 141304224686273)) (node (node (lf 93469629776035) (lf 125356540198966) (lf 93469629776035) (lf 93469629776035)) (lf 140200686117047) (lf 53332690051153) (lf 3178789))) (node (node (node (lf 1679517) (lf 3375461) (lf 1679517) (lf 1679517)) (lf 102815948431523) (lf 14564237449) (lf 1941613)) (node (node (lf 84023517438318590189256710) (lf 2064389) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8855301943827497287824) (lf 15101206735) (lf 1892567)) (node (node (lf 2214846487) (lf 92369177608216) (lf 2214846487) (lf 2214846487)) (lf 7084382990303170461848) (lf 1810525) (lf 3350935)) (node (node (lf 99517413499043) (lf 2080954) (lf 99517413499043) (lf 99517413499043)) (lf 35738356162593) (lf 9445746397716005126304) (lf 3211569)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 14631485526) (lf 56628540137507) (lf 56628540137507)) (lf 1450199766641705027) (lf 61029942616103)) (node (node (lf 663569) (lf 3506545) (lf 663569) (lf 663569)) (lf 15906250925) (lf 5167996997) (lf 1957999)) (node (node (lf 88520954912905) (lf 1785863) (lf 88520954912905) (lf 88520954912905)) (lf 1396146674501730326) (lf 120960574849172) (lf 141304224522429)) (node (node (lf 53328528793629) (lf 117659019165736) (lf 53328528793629) (lf 53328528793629)) (lf 139101174472891) (lf 139103053717661) (lf 3244303))) (node (node (node (lf 1613957) (lf 3162443) (lf 1613957) (lf 1613957)) (node (lf 22542605918217) (lf 126458870415456) (lf 22542605918217) (lf 22542605918217)) (lf 14295867589) (lf 66527500754985)) (node (node (lf 46732801122323) (lf 1187845) (lf 46732801122323) (lf 46732801122323)) (lf 12819243183) (lf 15906611405) (lf 1080995317645164718)) (node (node (lf 120407060603027) (lf 11275477032) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136281) (lf 53332287348761) (lf 141304359002361)) (node (node (lf 7084274890716363292816) (lf 125356405981236) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298023808193998979228) (lf 140202833862871) (lf 3490073))) (node (node (node (lf 368645) (lf 3473751) (lf 368645) (lf 368645)) (node (lf 128105521225897) (lf 17047617648) (lf 128105521225897) (lf 128105521225897)) (lf 15503843527) (lf 16712016101)) (node (node (lf 7822230220957683957892) (lf 14362386518) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 97318524526761) (lf 14966972619) (lf 9445818464107210014896)) (node (node (lf 10805813403) (lf 15301640209) (lf 10805813403) (lf 10805813403)) (lf 101717107875993) (lf 16711950553) (lf 9482770506747171569856)) (node (node (lf 29140078338083) (lf 16912924726) (lf 29140078338083) (lf 29140078338083)) (lf 105015911309471) (lf 12986944728738600517712) (lf 3326245))) (node (node (node (lf 647215) (lf 3506533) (lf 647215) (lf 647215)) (lf 1417261) (lf 1044953874766020804) (lf 7315693645)) (node (node (lf 100615985504407) (lf 1187847) (lf 100615985504407) (lf 100615985504407)) (lf 1387141674337476644) (lf 16174948557) (lf 2039929)) (node (node (lf 4228112407) (lf 105563317338136) (lf 4228112407) (lf 4228112407)) (lf 105016045559963) (lf 1567303803253391388) (lf 3514795)) (node (node (lf 125905692598437) (lf 123158187999296) (lf 125905692598437) (lf 125905692598437)) (lf 11806208975238511067168) (lf 57731139018789) (lf 3391797)))) (node (node (node (node (lf 1335443) (lf 3391811) (lf 1335443) (lf 1335443)) (node (lf 96218610196643) (lf 131955757547606) (lf 96218610196643) (lf 96218610196643)) (lf 111063963566275) (lf 1612349146718330918)) (node (node (lf 1712273) (lf 3424633) (lf 1712273) (lf 1712273)) (lf 8707709976289488486564) (lf 6241755205) (lf 62129856897103)) (node (node (lf 119309428007061) (lf 15301640199) (lf 119309428007061) (lf 119309428007061)) (lf 12819292311) (lf 1540282755513507910) (lf 140754468700348)) (node (node (lf 35736342732825) (lf 126455112319016) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021037) (lf 9298154428528259072156) (lf 3391763))) (node (node (node (lf 319495) (lf 3211601) (lf 319495) (lf 319495)) (node (lf 89464347826477860678582308) (lf 17047486560) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 8412670172895966150788) (lf 66528037642281)) (node (node (lf 83417800140907063963435012) (lf 11275378728) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819226791) (lf 6376005711) (lf 13577312605488510992464)) (node (node (lf 120409073868947) (lf 1523729) (lf 120409073868947) (lf 120409073868947)) (lf 66524279119913) (lf 66526426865689) (lf 141304358969537)) (node (node (lf 8265006124671490523280) (lf 16912908340) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1432179870104141854) (lf 140202699612375) (lf 3277083))) (node (node (node (lf 9887797121271134814212) (lf 3342685) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 8560118005452542083208) (lf 15637995717) (lf 136905372803241)) (node (node (lf 47830433718291) (lf 15033475168) (lf 47830433718291) (lf 47830433718291)) (lf 132503030849705) (lf 16040845519) (lf 9445818463007429755056)) (node (node (lf 10805813397) (lf 16107044881) (lf 10805813397) (lf 10805813397)) (lf 136902151184565) (lf 122610379350171) (lf 3187075)) (node (node (lf 55528357437477) (lf 14362820694) (lf 55528357437477) (lf 55528357437477)) (lf 140200551833775) (lf 12986944727638820388896) (lf 3309863))) (node (node (node (lf 1695889) (lf 3424615) (lf 1695889) (lf 1695889)) (lf 3288703013) (lf 1044953874766020744) (lf 139104396091621)) (node (node (lf 7896026205551489900678) (lf 11275395112) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11363464596172608667668) (lf 51132995510293) (lf 1693419987324829752)) (node (node (lf 10805829787) (lf 123155503644696) (lf 10805829787) (lf 10805829787)) (lf 104466222637210) (lf 123709890977949) (lf 3211529)) (node (node (lf 8412490009117514285188) (lf 136352327729216) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 141300197744825) (lf 1603340847750348836) (lf 3522869)))) (node (node (node (node (lf 1089541) (lf 3227973) (lf 1089541) (lf 1089541)) (node (lf 127005338443943) (lf 15034171488) (lf 127005338443943) (lf 127005338443943)) (lf 55531042021443) (lf 1612349146650951718)) (node (node (lf 10134659219) (lf 3539321) (lf 10134659219) (lf 10134659219)) (lf 4228259887) (lf 13758980293) (lf 140203907735783)) (node (node (lf 7969822190145161576596) (lf 16107233392) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772813353) (lf 14967038151) (lf 17249067231)) (node (node (lf 87045020344130017658339344) (lf 17047027752) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 139101174472885) (lf 53332690001951) (lf 3195157))) (node (node (node (lf 1368199) (lf 3391829) (lf 1368199) (lf 1368199)) (node (lf 97318121824421) (lf 16913301604) (lf 97318121824421) (lf 97318121824421)) (lf 56630687883331) (lf 16175145191)) (node (node (lf 117108525670547) (lf 12214902838) (lf 117108525670547) (lf 117108525670547)) (lf 1450033) (lf 6375989319) (lf 13577312604388730732592)) (node (node (lf 1286173) (lf 14227767313) (lf 1286173) (lf 1286173)) (lf 66524816023577) (lf 15101272279) (lf 141304224751857)) (node (node (lf 1306066984232058915) (lf 116560447045686) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115691405471) (lf 8265145767599913156766) (lf 3277089))) (node (node (node (lf 1286277) (lf 3408225) (lf 1286277) (lf 1286277)) (lf 3020251171) (lf 14564335813) (lf 909421)) (node (node (lf 47830836371475) (lf 16107044869) (lf 47830836371475) (lf 47830836371475)) (lf 132504104607917) (lf 62128917192781) (lf 2039991)) (node (node (lf 14832345237) (lf 2064401) (lf 14832345237) (lf 14832345237)) (lf 106115288604825) (lf 122060556427418) (lf 3260675)) (node (node (lf 88255274378863047984037892) (lf 15436562534) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9371806279240076607646) (lf 123710025113761) (lf 3162411))) (node (node (node (lf 1433759) (lf 3441003) (lf 1433759) (lf 1433759)) (lf 7315234853) (lf 1486230763086635074) (lf 139104396091565)) (node (node (lf 84628054252200188107210772) (lf 1523719) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 103366442524820) (lf 12544200349672429617172) (lf 16712016057)) (node (node (lf 10671579287) (lf 136349643374616) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 139103053766861) (lf 3178765)) (node (node (lf 1368103) (lf 14631469140) (lf 1368103) (lf 1368103)) (lf 9445602264933595545760) (lf 128108474179749) (lf 3473719))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d1642286f30ede22725a1c29100d52d060248120967f2bbc27f4b3d8ee6212428b46bb8cce1aea59dc8a710cd213644c884c9673154c3844b37914e2122575cacb10cd22f657580dd117a1b944754b358f22220c40548079146201a599c7b10df21dc444f4b3187120bf242ec35305c20fea3cac85d0ecf01c43b3879490bf20fc452885e95d72bac4664b2f826e0df2596c67900d52cae1cf87168fbb1dc43ee47d991321f62594c027004a17d2593c4330c052c7633e8b1c964b0adc0424b238ed62182402c80507092c8645287ee963f22944344b1d8cfe01aa58dc89d163321943d74b17885e141a58ac76b112d1ece45087b29627225c44c8810962306241ee47b591461ed2587c38f06ed12062408416961b0e541bb4b0b85f61822584c027004613f23edc89b157e185a3b6c76d0fb52c1e341806a960b2a4c3f64adb95b608e2571c62715c52c0e57e82ee960315c42af47f78ee21fda57dcafb107d2bfe1798afd8fde2bee3b488950de92be61d0806a95ef225445287ef05e52bd63b7884490db13f4436888d10852bce179884515e321943fa4aef914a20fa576cab10fe52bae37188ea95d30d4c0f8825295cf1854572cacb11252b8e01380250bea2b1c37b4ae1912e226444447d591221f5256fc7350e252b76012802305e52b6e3ed876d11361bda56cc4410a2e130c30a4ad78f1e20a6448882895ab0d0c5674ad388721852568c69f0da92b1656287ee959f0e7c2024acd863e0824179861b0fda2b2e4538872956f12ac0354aa5873601aa546c4a1159d0a6e14d82609513181c30284ad0cf601aa46ac4a3051201aa391ca1f146a2a243918a8d11aa2a242af8a1e8e4723545448a1f0abe28d41cc894d11ae0e5c035838f13de23543918a89146e287c48a836f026e1cb436c86e10e6215745198a2f146212143488aa50039235650f8ab7026228dc4a68a89146a235c5658395072e01ac566838f0e2627bc36c86e10cfa1a045198a2f146228b43488aa503f62352566c71f146d2b2e50f8ab7151228d4546ca8d0e352ade51a8a3711ae253450f8a89122a2aa41e9871f06ee1c4c1cc839700d6128c2b14723946e1c9c5448a37146a287c4a6891515961c8c55b84d10ac20dbc38b4acb9512287c56584d10ab92a9651a837f072a0dc455289ac95972a2451b8a35143e253446b8acd15960e64035871d0aba2b3e25187129597287c4a6891506ea0ddc15a8aca959b28d450f894d122a0e5c1ba837704ca2b2e09a8084959309941bc4ab787aa0f4c0424a89946a287c2bf894d11ae160403583970af6159c51b8915156e2a241ba83770512099c09b801d0e2a1cd43978731146228cc50086e30dc21b9452b8a2f14ee1a443158893112a1dcc3b48873107e185427c84390832105a544cab7146a287c2bf894d11ae160403583970af628dc48a83c107aa0f441e989ef010a271455486e30e521b64370872114ae28cc51787150652199c341867f14b628c437b86911126225c3b9876b10e622245444ac790d22b1645288949587038c0708abc95831ffc55fc88d10f12af61078211150b2a140044ab7946a287c2bf894d11ae16040358397146e15641bd8289156d2aee05384fa9573029c1794ab78e2a1c841bb4ab5826e157a559c89b0be22ac63b6886c955f03741864aad84120c2a555c71d0e292aa62de85bb01092a6600481db15312a9e2bf806a954b0cd431586f3112622543b9876910e61fbc30b82ef03fe07240e34aa38f1a2a8602b8a9f8eb61e0246ac37102a60dbc09a813711aa0dfc318894d122a235c54f801d0cd228d451b838f072e0e544f7806b135a15fc24283350aba29f42dd8895112e02143b4876b0fde21a444482ef0be2076420c89930962136c35b86bf0d1e1a4415f8a2f043e0af254fc1c703fe0dfc3188a35071e0e544f789ad066a29f444988950ee61da443987ef05de07644c9821b145e2a763488616952f1d5c05789138eaa002246ac5ed0d660a543438153129a235c14a806b094612b4257848d026e0dc41bf8631122a252c48988d5071e0e544f789ad066a1bcc44a87690fde2a5c17782f1003a074c0ed80a7080e143c50080af016a2a6e0048a9980ae1d54450877e952f18c433388690be6071c4a68a37026a2454546855d072a16ec4d6808503b2085c4c94a958616224c549c8a70ff12a4631885f2951b28dc546871715221c7c2ae4a91929a245409a808507a604c446b84a300d62a3e1448374951b253448a88d7151a133c24384830abe28d451b89db026e04c400e806b04ce0e5c1ba87210e2d2a362ae85bb146d2a2e1c4837695131adc26d84d90872113c30a8a2e950f111c2438416950b01c43ac88a30f192a0e3c6807095031bc437a862b065227d253fc62b0de529f631886f294f7031c2864a7794ee27cc53a89f494ef29dc4e58a7986521bd253bc6f50652272453ac62b0de129ce0f8860694e326c431589b294cf299c52f4a6f866a26f2533ca6114ce07c4536c9bd14d70cf44c34a69940a18ac5034a6794c20cb419481f1131529962928a5714c710cc2834a6186360bf452fca5d137a0cd44d04a5d86460ca44d24a5b94b628f452286251495296e52d8a390c5628ea52dc6270c62290a52cca130a5a28b252bca5714b227f42968a0094b314cc2948a1094af282450c85271465) (ReplayFast.packedGroup 6 0x344496855312ba065c068892d0a9a029c4b085ed0a4a1da431186310c4e25643c689548ed3250437888950ed220fc43484fb0be6159c333866912b215044b2478186fe1c6a068c0d112c11dce0c985d48ee3188c31886270f011c1e5a885f281a31c1c0cb852512ca1b644ae80d10e6a1cc449e8959067e18c437c876f958e17ca068c0fb01a201d402d805911661c5c28180cd002e0284135837b12711dae2ba87168eab1a2438d470781a2199c334896112b219144b2465789121592322c7310e291506398871286a32bf417b40d181f603444b043498ee2204a068c07700ba0164459893912920e5406880cb0a06006405084890ac5065e0e481970ed221d429f895d0692191449781d9126224e45d182fc869324e429f895d032e1da43fd8657127a0d44498835d125a0d2449a831b0f5607242a0894501ba1c1c0538ba306051c1e29280ff033a153c4a645418a7e15044ae43518e0e0c6c0e4809501220764497835106ca095449a892d03fe0c3c06e8bae8caf14fc4ae865706c20d5c49781d91261195e0e481970ed221d429f895d0c8a24bc0ec8931166224e2322c0950122094412d81ff0c46195c3228959153a255229fc525032e1da444a853e8bdf189c378453f83920254048853f125e1bc4311825b06361bd229fc6350de1065e2f7892f0eaa065c29f854d125914fe2f7892f03b224c40e483030bde24bc0ec8931176a14fc5d0895d032e149431a831b0dee224c3b987f9113a1dbc3d780a70ed603743bf89348ec3015c3c2876110120e1a3bfc6e512c91dae18d8525020203fc1178545129a067449e8343061e24d23abc30f045e04020cbcba112ba14fc2f7892f0c6a07644988869107e07242928059116625043378bb3129a1d5c5d5830105fa029c1bf84fb0aa224b4066834101321bdc44b889d12c21dac3b7839f10221ebc0cb893c8eaf20fc2f7892f03ae07340ec8931174221a44ae863512820724292807700ba01644598961177224b43bf85670eae0c0c0668019014212242b189488eff19bc27c84fb083e2e723abc5ef125e1d560ec8ba51261065e0e681d711de22bc043841f09ee00243aa87570efe015c0cb8ba69767144c0e485c50aaa25845d98bb9822e2e7a29fc9450a86258443485ef125e07640eb81cd174225145da8bb91282257431a8931107e149402c88b31776029c17c80cd013214fc33788ef115e021c5de841f00121d543ab877f00ae2efe2b584fa977b17c427c86670ace1c6a5ddc5ef125e076449881c9173d2ee629d8944976f082430d4bb592c217bc49781d9126207245d9cb9b05f919be3378bb1884217c229fc53f12992e9e1f8823502092e862f7892f03b224c441f81c917422e9a5d7c54112892eb63fc88a70f512eae27e8ba9814e0c025d3c54b174e25023c0c9550f0225625d3c52509fa029c1818ba592722e8e1ca8960974317bc49781d9126207340eb883f0392149447788af010e0164459854b0a9e154c4a0894d125a108420f8b9d09f615ac4b080570efe1d5c3aa8009013203345cfcb9b06052e7647788af010e02ac0588a9a97370e5449c4b99833a24f25cbc43908e52e5633486310be12e4e33489588bdf17bc5c74b9180121f4c3acc8a30eb12e3e5c38954971b066c551caa300e12e1e3708964970b037428d478d92ca1e0604b809500ba016c34f8ad10d1a1b423b1c27d04ee0fc23adc0dd061d17be2f789590cd21a44312822b10d2072429288ef115e025404880870be21e344ae86f11126225c44e87730ed61dbc43988890f5e185c30a86b70d7207fc0dd8409092212d413b82510f020c6c49881dd06b20d143e387c90f9a24b449a87570eb61d8c5c387550eee20840048047084602ac080478d8832183404b8095012201dc03a88f30a82196c12a825b08e60d445c24781845620fc3f788ef115e025404880870de2224c44b87730ed61fe443988890c2e185435b86b903fe102424884b504a20c6c3c6875b0eb21e0440e800900ae108c056882785e2052c27d478d853a23bc043878d0fa61f9c413807104260b2c2218b8b876a038c18645ef8bde259439889608c3306541da83ee8bdf20fc04b80950bde186433386590dad2de604a8093066a0c8c5bc893c8bdf072429280950122188c31385ef04b625741ad854b0aa624c44a0892d171302cc27e461990d207242f884190c312e1e47788af010e035406c8abc8c3318342928097012a024403b807511e6196436a825508e6096c34781ff08720c6c30c88730ee6224c37b895d06a215045c2c2290036114a5c1c6670be52b4604b80950e622b425c0c77f00ad2dfe1e0840096fb02cc27d4b7b86721bd2436c86d0be1244e3ab891296f30f1c49a4b7596ea22725bbc63112b12dd657a84fa878f0f1c2014b7381660bc2417c8a1105d2dc6209849f086d2dbe38b87150b1e2c7257cc3a315f12db625484a50c052da65b48b6b8b121a043894b69960e1c4c38a858b15f12d9e255843696cb016c02e80970d1a1b5a5afcb5b0d021a0c5af4b638c0e236a5b0cb5b0cfe19f45afcaa700d62d761d1871696b71c4c38a83a1154f16045534b598d4a13a436a4b5786be06b40914b55873e0bfa5a9c3350de92d4656386f0969f14a45844b4d842e095a5a5c04902452bde57b86f2968b14a45a28b0896931be45a3caef1129)) (q (ReplayFast.packedGroup 6 0x1a3c39686e30dc2166c4fe8a050a62037437b8893114e1fe4424830f0c26147254fc2cb00ae2a7c3f3488b8e762832442c05708461e0c40fc891103d21a614f829d06151fbe61c89bf1282232c62288690ca6311c4d3888512e20c8458282db18be282429886f7112a22943f7888b06fe0e34177806b039210c4303488b987226fc622888512e203744348c47134e0c8461a8653160a0b6c62f8a090a621bdc44988a70ff20c3c0ff82d507fe0dd40c6888b04ae07941354b05987226fc4348c47134e22144b88321188a03743298c351282232c1fe840306fe0e341c5818d00d610c4582888b14121c242a78607187a06c40f2837d155301fc135488b8a621bdc58d8c58910b30e44df8869188e269c3298c35188a144c4a088cb00922ce4504888506461bdc44a88a50fde222c16a82db155201ac21886070392079413582ef18830dfc1ba4aa9871a069c1ff488b87fa312c12d4869986a311461c89bf10d225c406e8c5f141214c419786f7112a22943f78893114e1fe444e88650f5e31041708a0718ce0b5415f889b111a222c35c8aa914192076451881c988330e44df83fd08060dfc1c4818d1882269a629cc4f07fd21a65018c35188a144c0248b391412314c1708a0718ce22144348c3b8dc22832434ca0510d21bc2554c90912821a3c3968aa913fd221602488cb14ae30ec4424c678cce282c632c38f0e29314e61a8b391412012461c89bf188a144c1f0893f120e0ff4201837f071206b44d38a5718a52ce632d8b3898830bbc1878c590392310261dc551035a049461d83fe98a70c8c37888951136224c452888d114e1fbc43c87f905de072412d82510c8e19640ff8a05140e0c3c18580e318a6185a0fdc1c303f5318e024811a98c30a141354c5f8db228320e2c1c506e93176024855302452c1612d8259039207fc1778b05061d316e1c78a0a98b3010c024897101ba0cbc0814c3b813e30ea62bc28506e93156107861698a71a5c34c8c5180e22cd41db4c4f987a0dda626c6690d7121a63488868986b30d45064c4b86fe31260e482ee988f07c45984c45941a310e37189fc90d3225444d88a5111a21a444588790be61ae430b81c9057e31060ff8250987f1cdc5064c398dca28320d5c4f1035630e261ec177029e06c2442ca0913fa149452b853112e201245ab4873910a21ca61dc389071a033a61cc6870dad30de2188602965b0e241fd46878cf62cb2342c68500d21a1a61ac735141530ce3f2882591422092618c63316a130be03380650d1130b62bd87171857157c2ae829502a62a340354c29856a09aa613cac505dd30962c7858d00d5308e2c4858b00d530862ce85d5183f12d428b4c1d80ce01a41d44c1b8a4e13e260cc6270de62b9430d4c1783ca1812592c03f16493056015802f0a19303e0ec8c0f1795304e491808498231b643718a188f1722843c54c0f95da0bba606c4130911302e30a8aeb0be1301e015815d16392e3e015802f0a1d14fe29f8b8e96f3075441fc38105dd14fe5ff89490af62504289878d0aea295c4a6895d12a223bc04388af0ace189c603855501f614fc2f78be7112a226c449841f114a2234453883f10f2212427d861515b2186c28d8517054e2b0c04d859f00e203943c888830f4d14fe5ff8439129215ec3c685130aea159c4ae8a57180e25443138941012e025404885ef17ce225444d8419114a2234239886910f2259429f87310cb2065c49785f30cce1b4c347861704122c8a29fc56717fe1e344a485750af6144c52b895d180e254431385ef112a2294434853f12b10f1e39a831b16f20f1c49a4c0792a225044b2862711de021c45785ef17ce226c4498419083e22344538c0710f2212456c861b0a362b0c5914c0985921afa603c09701222e8a602c6250be12fc62a58bf090832264420486b913221aa601c6dd12891eb644c87ac975f18a45d74c01929a15c44a04bff97aa2512401c81510052fbe31389510a762fba5fec92d01e624d25fdc6310a7d2fe61af83fa97ef145c30a8bf5957e213a5f9c097012223cc03b847708f210a42294bf18c9e2fa25f7c62317d12fb621c851697d722344454be98866025c048847897cf1bc45f2cb4709f12f8e31d860295e307c431e8606908b211457882f0959f02540498357159d2ef61868ac306152de618d8b79177a24c23c7c78f00e12f8631c860295ab0cfc1978339127a24d456a893097bf029c069811a97bb19dc3224bb3812e02543118bb297b7175c431c86510c514fe29f86690be52f66225841697af006409b8656910b229c4424bd58dc625921e3c09501261cd41e34bd38d2218525e8c66917952f3e060830295a3255431f8ad0912f14e444b4bcd86d2031c1b64bcb83b217ca59dcb3b0ff12f2629986f0978f199c2f84ad795ae01c25e2c53314e92f0e05982f29783082430b47fd91321ff243bc89910ed2dd629b80b316ea1bda5dec09501260c6c1948acf12792eee29b833f0de92b5604a809315a92006428886510012ee620c8470976b024c048831b067e048c4964bb38daa1b5c34f867712aa189c4a84b238dca24d244bc33f033a1bd42e88b23112d2ebe0ec85f497571b644ae4ba7966e224a5d2c517174710e42384afb95f613ea5d0c0dd0a311da63b482f096a30b2435c48138b52179a3c6c6d912c91da659b87ec81a3) (ReplayFast.packedGroup 6 0x14cc37a4c99815e13f264bc4cd082a122264ac19507d9324e05a82f099230054008803e991f10cc2874c8d8ce6137c35b4c8b981a143a644c3a315f22a3425685631916143a615c71718561c4a616c4cf18192e3e2bd87170e260a545c78c2d191205740358a8d0ac6322e050891a991315ec2a5850a990f15ac2b48aa095db2bb41794af381662bcc642c53516f9320e489881b0845320632a8a4e98ff159c2e74c7d840e080c5424c7b8f16206a63cc1c90c1507d63038603052607d263bc6770d9931d616483ea98e7209440d4b3d967a224a638c4fd05e610640e4860698df19b45504c6d811e022c2ea4c6b929200540088013101d00262128009104531a63148c678ce222a2416c03909761114004882c98bb15a421084f898b7316c19e83351309316e4c583371349134e269832d066e2682269c9850646261a264c4c909a611da62cc4df09ba2a8a607c45f08ca1b425dbc0c9073a0bfa28ec0dd0a392da65b48987068225aa5b4c32f065a259a587ca410c6a267a4bbc17d036124ae343806b086a182215cc2b50572071a493c64b0c05248e26984cf082d247e0c380f69237060c09c40d181a2254248cc5f1103124564cf8a49176e2742488c07f0b852436016802b0601242603e80790b852006400830e920b10bc23848f191ea23c2480c18701f123f63198637147923ee4ba80dd138523d647a8a110a6225da47bc50d02be141a47ac52d0a7225ca479c8830a5a228a470c01711c123c65198a190a5e25fa456c1c3115923a631b86f291c30304469c30105fe0a440fb48b3833a0cec1f848ad850a07d2454c1d70be5229e3148c0e914b1d245b4401d91c20072451c8cf1145228646588a09133231c44c4891917e2242446c8e91119220e46b888290cb2394432485b91da216a428c8bb10a120c645a883090572374415481991b6206240bc8b7102d20564618814901f234c40747eb87762c3a042c8b301091f8645987ea8fbf22c43f0403b805200ea018c8ab006107ee00f87de809700b40fd40478052012a019c089006501160448046806700cc02240478066011a042c8ad0109005600a80848027004c04240118022021200ec91f0039228e486801c9143242400e4899920a0072448c8fd00392236493801c9107245400e48659246007242dc92b0039214647d801c906323d400e482b9236007240cc9190039205e47b801c902b240400e480f922200723f5c8f300391f86478801c80f701ec00e407980f20072020c041003900fe01f801c807700ec00e4031806200723efc8a9003901f603e801c807b00f400e4057901e015a004c80f00111f4640787ea8f9f203c3e7477d901e1df2038c85b00e11f2e42d882a8ef7216c3bd478591061e123b2c8830ec91d7e441875e8ebb22443ae47c991221f2a3d2c8910f491e8644887a08ef322443bc47c5914620c23e1c8a30fc11f0645187c88f3f228c3cf47bb91421f7a3dcc8a10fa11e8e45087a28f2322643c84799914a1e620dfc8a5037d0276452809c8f27229c3c94797902a1e5a3c4c8150f111ec640a87b082eb21940ba414d90ca05323cdc86510a1103e4468819081d1e6640b840e837f1f0c0df47978f8a06fa3c9c7c1037d05d63dd8174829b1ee40a6409d8f2e02723c8c79901391e263cd809c80e31e4c03847858f2201c202bc78900ad1e0e3c180568ecb1e1402b40098eca00223afc75f00111d763ae8008958700d45614abd806e2af25bac33916e92d863a38b6094cb1bbc5324b65812a2d92629c36518b92f2e3148bca97671cc45d94b538a5a2d4a073c03501cd0b3604682cc833f022c0cf41a181160682165c08d0595077601281dc83bf00940ef40e5806a039210ac0370429084e01b8212888700e4221444580721112212c0270849108e013842289c3023c270404580420112271c08f09c5011e0108046816f008c05b41fb850a07ea627c74318c9311e1ab8b3096cf0d4c6234acf8e862b3a279c02f16cd114e020845285d3025c27940cb8056032a066c02b0199033e01580ce85cb025417242e3812a0b8a173c09505cd0a6e04a82e8835f024c0d741b5812606d2025c03b009506de04981b684e309c414d41b1812606c207bc03d01ed03d601e80f4844f00fc1134225807e089207cc03d01f107f601681fc8367024c0d94229807e08a221bc02f086d07de01681f683f300b40fc41f5805a07d261ec0931879303624f8c0c96e300bc5b84c4b83c607b41354c3f8a622e8261dc19d06660fb259cc069075d2c161c7876a835706ac1e08a0c9117012423b41ab987606aa3d7c049024906ae62d888b140a1ebc311894111962ce45048a690c4e0b84501840103560ff41af8b0496730d841fe82e11671222e3d78c3f1412222c5344b398f5e188c4a08a6914120d8459c87090a9e314a3f8c8990fe121f6452887c988b10ac20b4c398862182a61ac18306ed1e2e3c5807090f30a24135484985520a9c185478780ae216c3c347f98d9e12a436a47ef861203fa3d7cc39137e0f8411587ef06360d841af8353141225c44d38c35141a24fc46489071092310c29880dd0dee226c449889d111a229c43288790ff21ebc187830d054a1b845028c550c2a110421f8c4502d2314259acb3500e1311608180ff008e02a43bb87598eb20022582cc4f0801208642d88209093))) (q (q (ReplayFast.packedGroup 6 0x319445f802b0052003c006800b005a35fc39683b107920f2c36c86e310ca1b8446780f9121a2d8c41582291ace1bdc4498a9306160c3410480dd116e22d41af825107f2046a6c7c0e30a312d8e007800d00161b845b1882a9b03360438b4d8d8b7a15726c5c00f00c612226c3c54d023931966c38c649acf00bc015800f001a002c29285291acd2d8e017802d0c46189c5b14d8780fe0034030826b1b0d1abe03f86ae9b132afc44d8a7e98cb319415a8d87801e0034005888d1b0a20523edc209065a1f6c4744c6580c2003404286a504d601840318d7f18ca1a2c4618d858782360e1c78374921b0c6c191890d117536061c788c298cb003c006800b111a319440a4d7f801e00340058735111935f619c8d129af714a427d4d798a9a22d2249c491092613e26bbcd7507da05140a084fa9aeb052c6b9c14709f535c633387809adf0b0442486b89adb002c006800f111935ae3a487169ad308741e18318907f076c41f4d678a1a22826b2c4f705e5358e2dd880e9ac31ddc0194d5f8c6a07643b7c76f0de53576069818d0235356e37288ec9ab30b2411b47698a5602cc3b48ba09a67076431982c91a6620441f54d57801e00340058575101d3556092812102f206ca357c0810d5d354e65a81db03a6354605a8d4d8842107c54d4d49899e158a6a1c11b19ff05f40d94cbf83b617ca5fac06700ca1a3255bc51b17ea186a542c65508f11fce21f844115091bfe1d283a700d508e638a8713074a0e9c55b40438db61b7c36e8a1d0dfe1bf418d896511da010c20c8a550fe6260c1b28239148210c45a18b07145632c41cc89e696871c54389860502c22d0a3f9ca5500861b7c4e886dd143a1bf418d8cbf13f6037420c8cff141a14ac05987f309fa20f44238a930f620c341f280fe99ff25944768cff145534fe1cb8399184a01ac256871299ff2e3c2bd87170e260e5c1cc84ad00d532fe36e8a1d0dbe295402184190db61bf418d896511da0d8411c8a4116be28aa653c52b17111fce29580b3108a13f21b3c41108a508e652489d112c624a44cf820903b218a465f886710e22b2c54987dd122a185c18782390882212407180dd19fd010e52a89e70dfe34fc4cf8d430db6292436f89d104120bac36e8a1d0dfa0c6c4b28963125223b447580430e2a1c4c627860306fe0e5c1cc856713f60d9c52082ef1846309403580fb0c521fcc3fa8a37141a12343b68af50a4e306c11b84fb083e0b0c65340439a7e267c36d8a4906362594476866700860dfc1cc88a7160e2902021cd3f0e021bfc36d86fd0dbe0c6c02187169a7f1b7c4e886dd143a1bfc37e870106360d841b28d3f13f5010e33389d105d629244b288ed133e08246a18d49148218a45e5886710e22b2c3ee8915008608e26a4c607160e22b46a2c15506f5350e0e481d91a9134fe175896511da260c06e8d3f13ce35343d587fb061a0ec46a18a0d0a56351407f83e505e135364c18d3f05d625944768aef16420bc41bf87150e2e159c6a68a0d1a9f14ac5be4d4d8a1a30946668d4b85120dea6a4c6071481351e1bb837d050e0eba6a2c52b0fda1fd459b8b190a360404021c439008611d26a1c50d0a0e33346128d4186ee0a1c1be4d3f814e02cc2868a0c85471adc57086f2837b0a8c0de82609a7b0ddc1bd82b310f134ee0f886049a730b2431b86bc9a6f30c458f88869a6b0c3469483b50f1534ce43585f29a6305f40d74883929a004c00888829533074c54c4d2f80722a846954d2d86aa2cc2695c4bf02e62a0a694c30d054a0c3a693c0a905e12a965db8aa49a4b194c02484749a4718d43794d218026005401e4d1f805600bc2884d1d8832141a68dc4f10bd5346616f84009a2f1d1438b4d158b0a15c45144d138a6e02cc5bd8ac5958a0bc2688c5290a31343e31889949a1b1ec44294b7386662dca685c5710a1534263198bd09a0f162c38b4d0597d61ada047c08f011a1af2583c681160d340e015802f119616142884d01807200d428d4cff8f161dd40194cfd8aea16942f24cfb80ae20ea67cc6690be133de333871a99eb15142b88a6299e7159c3c04cf1867606741f74cef8406185a162c2c519db19b435c4ceb8ef21e0a24cc4df09321ada674c19b02921742673c43319c53396053850e99c714ec2834ab983922ae2670c57b0a15337e2bd8a6299bb14ec2854cdb8c9e181262cc08f18b133663358aa099af152c53147bf8f7e157231cc6390cee181266acccd0ac51efe0c18562833f067c3c287be99a730342b14cd18baa124c2e84ccf89661222666c1510142032a665c151014204e4664c413093e02042444a958c5e082454a86f2998f24c4008801500262142662c52d1439330e0ad8124998305cc2ce8a82997f18a42fa4cbd8026205a65dc01310c932e629c8b7a8137026c28c48bd8046008445e8100996f10cc3054cb5815e13ea659c4c10a2d106e3c5841b150532262bd87130e2e32246154cb18e2e1c543418aa6995f14cc3c58a83190e2bec27c8421083e2e04056875888372e0420d8758995b321c6424cab8f162a0c3c7875d1702321c20d4ca981c2244a653c0b5015e2e043c189130ef2080c652c0330471328e15082a7046d327e29986f5112a2bbc64f4ca18f162a0c5c08c87084213fa64fc78b0f1e2a0c5c08c8708361d7464ec0af15f5106e20d84f89937) (ReplayFast.packedGroup 6 0x13f2031c2c118b10186268848880bf1a4435c402f868a0c02016c7d30425002e6ad800a80570a9414e83ea8053175c25b84e2803f1ad41f8400f872a0c0a006c52b1741002e00f88bb0056003c006800b005a0c0c44683951185007e47686d9005e002c007800d0fea002c007800d010a231c03088d710ca22fc42288cf0a5a0c7437a88931526227c1a4802f02f605e45c58845119e002c007800d102a0214463806111ae219445f852d063a1bd44498a93113e0d24017817b076205e42ef889d10c62cdc44a8b2100c622d445888ab00be00ac014801f01a60c2408e8ba5031a06cc0bb8c210ba20ddc541837f16fa321a0bdc8bf00c2018c45a8085118e0c7402f802b00520c34069817b023905e645f8063116a0214463831d005600a41d988691a520fbc0698178805f22fc42288cf00c2235c007800d001621942968085118e0c7437a889d10c6224c59b8a9300c622d417585b3119600bc1158369116e23741d982050615237604288c7117e0c7442288cf00c2235c29686f5112a2c845bc850911262a4c2ef889d10c62bbc45888ab003e2a0c64f8c8715420804249830f174a173a45bc52d005600a42ce8c211aba3442017c84500c222fc46788d7001e003400588650a5a0214463831d0dea224c549802f07660c2c10888dc805f22dc04288c7117e0c7442288cf00c2235c007800d0016219429686f5112a2c842d988cb0a12224c54985df113e0d24017830d0616038446d8b63041e23725c8c3d306e92d8e29686f511262cdc45888ab003e327c2ce85170fe610ec5c8821491b70e04177879384ee0faa017c84500c216cc04288c7117e0c7446788d7001e003400588650a5a1bd446588931526177c59b889b157e22c4455801f171603841848ba50a2e1b8441587f316c6185c0178691003900be017802d0cb2181c33188db03a61e4a5d2c52d0dea226c55f8515174a237637088dc974b2d8c30d4b8b810a231c45f831d108a233c03088d70a5a1bd444a8b210a12224c54985df113e0d2459b8aef116222ac00f830f0a32146c660859d0f6a1e3c09588290f122e2c27c8409157a11125c5c8b1003e1724643838116fb1d8c1774789815e1e222d9c0631af105ee0c681b302f605dc2d9490d8a5a0e0c0cd84ca8b67021446388bf063a003c006800b07da0dfc2d948458dc623b23facc1511410186476800b001e003403086e31145018603086d911d9018603188b50aa201822efc31d171514261c18c9289971bd458983ec82f3063408e406185d6021403188b50a2605e41b4800f001a002c432822b0a12232c29488bf0a26018c45a8085118e0c7445888ab005600a400f800b0dea2254449889f16422a4c59b83491ada018408e80d301f21fd4694830f0a32146c0b2837f097e0bc4177878f015e06ec3ea87f304290186007800d0016205403188b5034a063445f8085118e0c74030805f001a002c422837f07da0ec44768733099604ec1be85df18521cb22efc02f0052166c2ef8ba489971ccc2ba85a90aba178439684cb1b15211603188b5034a23b4030805f001a002c399876b02760ddc1bd83d304d51fd6289800f001a002c07c817f030a16ce1bb88148a8f1d9442a856c8a13018c45a800f001a002c27a85b3111905e6015802900160484092817901f1018e005800f001a2234005800f001a021446388bf063a151c432806311ae14242b387f506fe1c5c39988ec8feb003c006800b1a2622842a28d1e8a13002c006800f010a231c45f831d0a8e219428488cb0a6e02cc57d450980c6235c007800d001600bc015880f0ae215142844063801e0034005854710ca22fc175808501f60dac463831d005200b429c819d16f6224c44e889f15262c641a4888d00c60c2c1f781ff057e094440b8231020a02cc486406380160034007888d121a003c006800b0a8e2194031853916f622545778c8480c7002c006800f111a22fc04288c711da0ed41d9854710ca0c7445888ab003e018c2b3884511961fd468985690ad6228c1c0880f154216dc6678a82908b003c006800b1089151e007800d00162234005800f001a151c36e88a28a8f151c46b800f001a002c3fa890d91422116486880e8feb22fc06e852f010a231c0ce831d1162007c05980ff0f561ea45778b2115262cdc5be82f1061a34a428c851b0ad215ac1c08d2e8a8f22fc04288c7063a1b7446780dd1ada1d042a380b30a56340c3b4884505e2166c2b387f51632153c07f818d0bc9340e6b68d571a052116059852b108a2df2681c00f001a002c1bf888d0e821c5a042c08511d9333e667855c98cb2e9c28d4c5189c6175a486c02f005623962bd850e8f3714a437a45b38016003c00688a10a92340a2a3c00f001a002c45085471a050216007800d00160214446440b881611fa042c8bf010a243436c88e4810b002c007800d0db22194006800b001e319437188cf0b3622fc04288311ace2e843cd889d16c61bda042c00d0016003c45f8c650b3635fc37086e316c620ac46789011ace1bdc4498d630b66021414c8b3707c222c445585190a2e038c2208c508b671cd402f802b0052018c0d185b30b7a04742a685931b01358e007800d0016358a6bfc59b116222ac007800d003e002c37086e316c620ac4678d670dee224c5498b3706160c34108820f01c603843f9851698cb)) (q (ReplayFast.packedGroup 6 0x1d403980770eaa24d41a3834f198e2f44497475592ca03cc4b087310bda14fc02d805d15a624c41ca875495a70c1c4ae877112ca03cc4b08735127a2ed444d8abf112a2c7c39889590bda025c04882eb06d22d945bb8b8b0c8e25545c985f108321a4456984709727259407989610e622e4a5c5c097012201746e04b7792ca03cc4b08735127a25743b88bb5112a2c7c3988b8a96cb259407989610e6a0c6c4ae8771127a2ed444a8b21163e1cc44ac85ed0a7e03444968b6506fe36d45fd850a96cb25844b280f30e6217b429f805b00ba1d5256ac54d0a151dc64ae89650bda1dc2079c95d12ca03cc311863116ee2b52079c0f312c12b46409894d0a4a14cc6008d93128103ce4ae80f30bda14fc02d805d1b31065e1ac854d018e1eba079c96515a22594409894d01e614b4371894481e718342f6853f01a224b404b80910de2225444d8893163e2afc59b87130cce17c42f98419032e11c423c84391b3e196430d892f17960824498893501e6365a56acb6512b103464b28813129a2e1c4aa80d11562226c5d588a98a7217ba068c0d112c108be1f683f1053e0b32068c22f1b4a25645c389650e6217b429f87130cce255406881970a96257431385f281a303444b287310bda14fc389866712aa025c04886d908f22fcc4ae841917de17c2068c5ed0a7e259406887310e26199c04b809100ee188c2f985f1032e10646d48470845f17b44b0853f102625344a085351b4a25644b289610e622e1c4aa878d12ba2b5431386f7113a2c6444d8abf0cde025c0488dd10be617c40cb8419083e11e42388659087224bc30d8bcb115207341178931173a04146e68b989ba32594333854096cb17b45b24da59b4a1e344ae4dcf88a611ca6e6c735165536965c389550c4a025c0488da50cd217c420c8dcc9b4b204c4a68b8712aa14e42f7889b157e18946d24d9f887201d40398077128a114c28b84151b3d37365fd84709b83370423c40d1885203426e5c1bb0be5372629c8db18c6236c2596c3431659371e0e48706904320843f44dc5963e17c26e1c0190195370623b8411086d36fe13d828107e136f61f382369b772a846b04db983fa071a5dac813129a1bcc37885250a5a2ed26dbc0950122096c0e082589027204c4b04db5814e0bc40638930996705bc28c4b2d87762cb2092c093012201640928123013e033a648c8ef010e22bc0d0c2c11921026e05b81a102d6026a3cac4c3196516863ca85a09b6712dc26186b69027204c4b2494985920fc2409c07300ea01dc4a4881318d52ff6059892c929315d44a44bb586522ed419f8bfd128936c63348706803f007c2ea4b9b97361c6a6d7c27b07d536b639987169b571bc456385f49b53338c2294da78af625226d2c43917a5368e09b837a980325245ff852d0a52300267dc1f10ca6096a068c50701a2143a0a0c14119f6138a6d0c83709c5367e2cd855d18d5367609b85629b3708a412a4d998d121c4a5bfc09501262dfa112c1c50449365e0498091068e048a6cac1250246027c07c4d93818e142a6c8c47706ce11e2596c09501262cb26c5c39506e932964498a93061e038406e830b02de226c55f876d0c2e21243f9878b039a1dd46524d7986020bf40ae8d789b030bf41c9c391072601aa6bfc30105fa1814303815d095a35e614a806a9adb18c43784d6786ee0df40b0828700d5358e56586149abb011c2394d5b859223a457086b89aaf12bc0b0806a9aa7053c09d4d499a42162c5d28b1d1a7f0e5c38a4d218e2e1c4c1cc8b1c9a3f13c42a285e09a2724d40098011002a2242682c74705c21b5a681c0c705fd333e278874d0bd517e601380250bf132c653e8ac7172932b66a4855e90bf149c05a8c9310be13ea418c92d00260054008883099470c741854c93833615ac2e84bb382ba032a409c73310252dde5d98b7699230b1c55142398812145a005c00b047132260058d3e954b002c55246ff80161bfa642c00b1a412c1e0058b069687002c5a14c2b801630aa613c00b19612d6e0058b5a984b002c6484c2380163222495c00b125501ee005807a9213002c4844079801601e201ec00b007901f6005807c807f002c01f40418016010260ac00b18491a1e0058686974b002c6114b6f80162dba58ec00b16392d7e0058b5e914b002c4524af980162be25b0c00b16c12a9e0058aa691ab002c46a4a8980162a22035c00b00d52e2e5fd895896fb02cc0ce85b3020a32b43bb80449027025c049881296c7354c27d4b479a0a226a59ac4a309112a6e2a680ca91af0cfc0ce84ca901f054c09c47e18fc21cd442d47e18016235c1cf807b101e1f841a982e5051e1c523f0c00b101e235c1cf807b0fc22cac38a828f095e0b94035868902be07c4182480f901e216c1e08814901f0e7c1fe840106aa203c0ad8716901f002c1cf807903621dac4074a9982ae1002476c15b036123760aa813a91af002c3f08b61101d233e1918c270de5232e17f830306b607da463c7330e2522fe210841f153122d645b88b5117622fa461c51b097e146245ac5f3115222d245fcc7d150608dc13d8aa09177081c651861681b7036c28c816b01fd22de0eb88b5839a2a6a458c1d905e522ae0e982f2908b037407f47f5968e13f235ac895163e2f422d9c38103b60bda102cb35077105ee0ff825682f3067407f408595de) (ReplayFast.packedGroup 6 0x2bca3b4c41908e91ad6024825a8d5b012412c405980960162355c321155d16563388cbe8b23012c0a8806a8a431aac04186ac87cf1644033859487cb0cc46994025804a22da1e3c025117d067e31787da824b00e43f94097806e31f204ac3371abd024e19087688123022c0cf408786622de2042c40d105901de01c8d2a80eb0d2c6b440438db2010a039c475098e11e202fc04b0026004400a882a80bb012c0098011002a226202dc04b164901660098c24809701741f0805b0096254402c86230c9e194c325863b12ba24bc62d895912aa0b2453f889b17d61db402f877f126a082411b81c90c1210642198465024901663bf896100ba0f8403b807500e6016c663804b12a2204c4a680950126024449a831d0f1a257402c85250dea225444d8893113a227c5778b2117d62a4c59b886306920f1c4a08509010a03ec2a189450bbe025c20c84fd1836029c2b385690a421814333892712b2259404382ed07ca17242e68d1101a6046c1b4825503fe328c1f386bf0c5624c21f2c05d102625346108c9107e1021e03b807500e6016c663805d063a204c4a686f511262a4c2ef88951642142444e8863166e226c5f588ef012a024404388af05de0e043b88c87125e09540ff8ca307660f946108a828a4301dc03a807300b6331c0258951039218043c082ee812f01dc03a807300b6331c49a805d063a1e344ae8813129a016429286f511262a4c1e38941010a150c4a285df112a2c84284889f06922cdc58a804b12a223bc04b8091010e22bc303860308e60724333892708720bbc35a89590a2e0e042b48c870b3a17246488a8307660fba1e3c05d00ee01d4039805b198e24d418e878d12ba016429286f5112a2c844b0804b12a210cc6d3860703923394179408580ba016c3c6892d00ee01d40398cc7126a0c744ae80590a4a1bd444a8b21009625440598bc30392181c20c808480b32e1c3c6804b12a22fa404b809108f21064092893500ba01dc03a807300b6331c18e895d102625344a085330dea2254590847707c20254049805906ce0f1c1b58521023a029c06782f3002e07246cd412580ba01dc03a807300b6331c49a831d12ba204c4a689410a661bd444a83e106d202140928bfc959f03fc49ec7b1108d24e61c787168eab106430543c7809625443298095012201d412c8db7045101764b2893d0eaa258202dc05b0f1a25741e3892f00ba0cf449e43c780b60c6c0258951012a024467d405d8f1a257402d8965078e258202dcb33127a016c567896080b7016c02589510c96256431d89550d222ccc49e805b12ba188c02589510c96256431d89550ca624bc02e87db12690176596893880b725944ae8bd5166624f402589511026025c04a80930122016c02e8ad108f2180c493868b1b9a0e7c6d387350aaa0d542024ad1966624f45688b231b9a2582591c04b12a210cc20c881300b2017459185989717029c17f4b3397fe25843c6895d102625345688b8b1666250437a889511362bbc5f58b8d0832306c27e8567014e2e7c02589510c022e6a5c6c04b12a2180c303892703e2256449782c90c6e259402f893096672e2c409894d0f1a25743bf893515a2012c4a8843317d2369c28786030c0e1534053892703e224b44ac892f033a037431b8b3301fd2e2e409894d0f1a25743bf893515a2012c4a886230ca6192c31d86f9125e25644aa889511360b241048aef17d61db411b805f0392182420c84331282306c2b38b9a95a3012c4a88813129a2b444ae8bf11282149c6014ad19026253429c8ad11259017e333805e97070c741774b7f832a2e32591c813129a159c5ff8da70dea250444a8aef18352b4e00b80ca924f012c4a8867712c11ad64b28961124e25644448755127a1ad4497863705921ae43488930924f22545778813129a306c20c804b12a219dc493477191361db444a8aef102625342998087115e18dc1648c09047a124c6dd46b5912a2bbc409894d1836106402589510ee219dc35a89588ee3012c4a886530c051ad635a877112631b844aa4771912a2bbc409894d1836106444d8abf012e02443158b9717a51d5649c8735071e2dfa35ac04b0ca62542079c0b306420bc2068c0c706b20c02025c9650db22594591875512c217b402d804b01a20ec449c80f312620e546c582fd0a7f070c0fb40f392ca03cc4b08735127a1cc44ac804b125e25743b886b517690346025892f12ca03cc4b08735127a257419487550ee22ed44498a93112a2c84068892d0126024403a807300ee14fc66381d9061a2f7c179453f92ca03cc4b08735127a25741948771176a227c1a4873112b2012c49782c907d60dfc1f78813129a1d5444d8beb112a2bbc2f6853f01a224b456882ff0e36029c0638667128230242e684fa8097259407989610e6a24f402581ff12ba0ca43aa8771176a224c5498895163e1cc44ac80d1125a024c048830f01a62fec091404b92721d544ae87710bda0254048807500e601dc12881c915a60ec45c18cc7009631044674b8392c201d402d81e316ef09ac6c54b65872a1c6a569c091012a1d5412881c91272259407989610e6a24f44ae83290ee22ed44498a93112a2c8458f85ed0a7e03444968093061a034c08d80a705e624c41ca8b830e351d5649c895d0ee2259407989610e6a24f45da8895163e1cc44ac80d1125a)))) (q (q (q (ReplayFast.packedGroup 6 0x2ef2171c2470caa091c32582e287f3316c37c42e3848e006c21b8b7100d2129431f865905c50dce1b989b887eb16ec2ae42e38ac615741b785b50b4e16ec26b82e286e7294c4cf8a4103b236aa171c0830e360b8c1dd86ec85c70b8c3a786d2848f020c6f08cad06e61b6c12385ff0ca20f92123cde1048e1b6c656836f0e3604c41b9801708320fe42da846508d2196c217850b07ea01aa612c35b1849311e1ad82fc87f3378412386db195a0dbc38d813106e6005c20c855d090601ac36e846508d2196c28583f587ea079c36f8147947e24944af8a47133a273c0a389b687eb020c040829705ce0fd41fc83bb188e365406542479bc2193c12343e58dbe089c0e342479bc2091c00d83b108ca11a422b865b14aa313c5b2871b06fe293c4cf8a41190226e41f289fa9bc3091c6f882471bc2295252cca591479331651b8cc514a537c62d38a551bdf1c6c389838f0ea137b66d88a3e9bd7158c6f4c36f1bcf1c6c52a4de585fa0c0c1ac80cc9bc728645098b95142d091e2dd8de10db2091a6f0c9550906300a4aac56106de1c6a123c2470bfe16ec1e880830dc2194c11381c706e6157a3f9c3351529091e123836f1959091e2dd89550dc21974230824708ca17843f94247995a10bc1b9813100d6078414b8247038d37766ee89b492ab16ec2ae83c10ea616ec1e88081083213145b885451a16178c4aa80c71bbf29446ee8a4d13f228fc19a8cb09bbb26844d989af14ba32c26edcabd061525461c98950814705fc05180f89bb31d342f44dd78c4e185c57286f29a0f14cc2948a370b4a2872452c7491a0e2292103c2071bab1a7430b4d5d8b6216b4652c0131ab90f0e16a83c308050e86170864104b10d3655383a10b0215d43f583bb026a0ff4200834d03612b5e1d2867f0e291306104889b157e185c260889315263294187830b1092110c0b78ad69903290421b84a508ee19a46404cd3995a334a6e9c50f0a0e029c2928afd05e137462bd8b990e262c1c0a9815d191732b464585629b83109c239849d082d36ee0f189269b6f12ac65d4db58a8a36926d7c53d1b2520360f68304877320341dc4b25818e2c926d6c9c70cd2272a6d4c33d18e9369e5b8847298831cc46204da58c76257269bcd090cd234da143c18306fa0f8c143826a9b3f2b7c38b83a3160d08be3f4822e9b33074c4894d978a1a23dc0654d81843a0c626bfc5db0bb2141a6bcc2d504a135a641487829acf0eec1bb4d5f855e1b4a6aec011002a216a161c793058608f26abc0ab004935263e487829a771a7c39d872c9a6700540088013114534c63c58d2b8eea0112589c5390c6e2c4c6134d218a92160c2854cfb889a148a589cb130df132f631383230ded31962948c6516451c463888cbc99e3030c17f4ce5872a2d9465ec2ff01862c7265dc39d073601aa648c5851b5932261a28bd0990b32144b7832912d5321619f832f137931f62f58d310bc131065b78c150e2a1c4c2c686fe84db0a1c1364c35873e0bf438a8b2b052612bc3444c2b83ca181a613c2c919e130960f182fc98471c5c3898c158cfa1bfa609c585118d301e1bd818102750e361c6838b00d5300e38d8c0187320e5c0354bff8e2e1c4c1cc8b0697fb0e5c5c94bfb8e622e925f9c2fd179a0c0a5d5c74517552fc64d88a05132e065c4bd4bef850236ba3c9c27d0f252fa609d806b03020e5c133837497bf02f456a499597be26543178a3897bf189c31a89968097012c6ab4bd58096359a5e8c04b1af12ef60258d80976b012c6ae4bab809635225d2c04b1a412e7e0258d7e8017012c0054b9d8096322237fc04b0dfd2c1e0258b069687012c5a14b9b809630aa5ccc04b184d2e3e0258b8e96b7012c5ad4b978096308a495c04b1255004e02580128023012c0084015809600525c9c04b18291a1e0258686971b012c5d24b878096301a5b7c04b16dd2c760258b1c96bf012c5af48a58096229257cc04b15f12d860258b60954f012c55348d580962352544c04b1511011e025804680d7012c03548dd86f60dd40c088dc96f3189c0ed85f305020bba5a0c04b00b2004400a801300821882599c6270be12cb6025857d0af201aa592c53d0a1929fe19a8a7e964714a437843ab818e0eaa579c04b0dfe1c54568c29306052a9602580151975259602585bb0b7a304a45dc04b182a1a2a438c04b03e234ec30384ad1af10e4e02583928757012c6818301154a0a440b083aa900b030c1aa82fe8fbb012c0358aa7090a15722c3c04b002a32f21f1c1891869051e18f82090c5207642fa886710e22b2c54987dd0fee185c30d830b061e22ec11b82ef05e613040b7827907c6051c3c588048b07012c2c1858700d51dbe318876e902b012c0098011002a20524b0c32917792576025843314c6180c30388f7095e0a4c035495983ca0ae24aac157035d2546098837a8d5b1964356494d865e26824a2c4dd0d6d25060ee82130f721f1a49ac209041e07722f4c1ad0bd124c616986d2849b012c1268046925f0d943d7492d81d201e2493c21b04ad23be1488374917f27740ec8988916f012c0088c84915f26cc34889b091331284244482d894e1662409c4c5093a0ba23f9cb710aca15740aa84ab0b311f6e059833302f106d60d981b502ae2d023c6c04b00260054008888c8f03114c3bfc47508ee129421b477183b2) (ReplayFast.packedGroup 6 0x392e38f87129c930c8c19c896a9c8f07840e34e459b0e04841af81b285c710645b8855d0b52295c52886f1112a2c7c1714e4383da0bf2720ca6f1bb938fe2688c0c9c7b260428c80dd139d38e62ae81830ac538de13683029c37334c6708183830609b2664c43f0a2d04b62ae812d16e1297652e8a6f134122fe4ee88bf0be91cae0ec89b68e5315ec27946a985b21b4a1e8c5bb0b7a1e321b7c011027104b62ae8cc906dd048e3958123025a1b641e88a5508230e5c37d871487a32a9c52a412387a210ac1e88429025a118409183d10822104c39585670832188c70d87290aea1aa471b85211c6238e41de80150b6a136271ccaa7072e15d43a887149c6f1b8c718ca5719f321bc67c8a0314122e5450346a98c461aa43738a57141a33e64378de31562385c67c8a4a8d530f4c00a85bb0d521362394c72b07a2386c2308411082638c452a83d3002a1ca426c4e3194aa0f4c2dd801482470f4421481228627271c19189ae824738e4395812d154e16042ba865908d2119423083d10822104c20c8e1b16c20e5c71b86231c7a38c41ee8019079e06cc52b862306260c5c09180cd05fe0dca71ec2b3055e0a5c0e48a53148228dc50685331b5538ee26c80149c731cac1e884130822118452a8e3787a60f5400a85bb0d4a13624c9c07b07b90f4609683d1132638d62bd8a549c670f7470dc1891c3538c637583dd030a062429143d1932610cc1e84e2b943626dc4e786ab13010f4609689930ae21cac1e0857d07aa06cc1e88b2d0af61414255841908d21b8c7188291050a38ac6ef8285052207b47194e2b8cb238ac719c2ff06f60db40518d869c63382c1e083d11bbe38ae31f8bcd8cb2051a4c9c12d0e56188c27985ff0c76194c3258e2b132615d452a499389e6106471985671c62294c5e6889b157e264c506853317cd38ce2558a77177a166400583f70ea138c61dd875114aa38be5538397173138ae09684f30c96194c31d8e2b0e55228e45188651c5b385c4504e2b89e60f446fb8aa7072e1c845cc4a95865a2a525afc74316bd15de2bb806a9c530c0c17e8347019929de0af816106051cae39584330e5617fc09686230c76194c3258a7713cd389e29b852912e529de66d85670dc627942ba86e51c4a295c20c89e314ee2f9c44d8a07140a26344df8abf1c09389639a8b5e95bf047456f4e23969213e2589c33f162517a639e85e89c4332ec17f4d5f8576357a395c12d0e56387e2bd89e49c3b28d42968a1a9c3702040c08c0d0ac91cae0968b7109e6006470a85650e56279a558ca0317ce28f2437c86f15622bd444d86f109f2282270cca0b1436294470bc52917cd38560aa81810271382e1c9830287b30ca4379436f9c16157a096c36f07b204b4703c71b07e70e5c1cc843100d504b609683d907e62952700cab51c2615721f9ce0107a60fcc2dd878c87e70f4c7008ab51c26381a1ecc3d907e62792708ca531c1e1bca4c9ca31145e271470289929c1b32ec18143d987b2279a392cc5b0de50f6639586e50abe15740c08c0d01060f621b7ce1119a60dbc38d872507822952392c7251c2204b466981371c260dbc38d8e011c2a385c70683dc9c2f0f4c7034e1587a22952709cc0d082601f2708c7251c022794669826d08ca338245fc8bf1345383e4e8832313713836214807a9c0302047004e0b84da0f6a704c9dd13c637ae65889e09bcf0d6417f472596e21c946f3871b06de158a6f3cdeb14aa2dc46f38e0787ea1e32702c209153937ae3928b7107a637aa537ca6f139a0c744fb4a6f94ba29ba392cb7113ca157439289e69c0729045278b9514a51c9639287129bd3294c6ff89b884db0284136424794162c8c50d412d825a091c700801307a637a4669412d848e380409680129c0306240c08e029bff290452789d112ab0c8c65847f59bfe28fa096c07f025a005c3fa8cd2825b091c09689550bfe380400981350312380e60685609c030adc6fec269038d36e61e983d50025255609682470036106421b8b7100d225540c4801300b609a41e98dfd0cb629545b28db89bff19a45264dfd8312004c1e683d3077a09a402d8a5516ca071c0fe86591bf3294c6f9ca4113f6293c4e88329196125564aa8561026a004c1e98a54825b091c6f985ff181a04b256fc9e313aa35f44b6412d95be04b40c48df8825b15840968df98026016c15981c69be7006c21b8b7100ce2b7a683cd0714192b7e56f8de7831206042b04adf802e04e42b1426d82a204e2123c26d048e020400b8cad0feb04e40a883db88ca142a171ca3f172a2932113c1c70dca089a136c2470106020431182e30bfe37cc2418cdb0c76194c325826d1bce0f6a136c6e304da231c4f243f98fea1bc2136ca571bf21c6c37f8adf04da071c0ff83f89bf704840918157019d0fe64f08dfb07f2278a6fdc89b157e2a744ef4df98dca37de5288a4d133a273c5238df58d22067a5c4ca0713662e244be4df3848e0b8c040808307ea0f6c2188de794aa378657c871a990332ec627c34305f90b8e123808301022dc400b801b086e019c09c82e307b629541f9c71b07e61c4a171c5bb0ac1091e123865505c52f3626986f28e9f0d5468142e3848e0b8c656836f1bce32b409880810b760fd424184c508ca11a432c86e30e9e1ce42f0474f87a201ac1e081b30a162f346ca8ccd03ce)) (q (ReplayFast.packedGroup 6 0x214655280131c5a34ca394c98d041226fa369c6d30db22142369c0930af62cb42558123083221442198a6d08521ca43698d41026e22341338375071a1b946ef4a6d885221443728093086615ec20c86d3179923be1328e3a90cb010401e852290a338d404947bf871a0de215cc2b90db2024c2ab812314aa2a9c6a089e685c71d0c5ad42b985c616dc09180930aae219455387bf05710b8e04988650aea0b8c52b88ef0ace1064311885119f11efe3df89e712630e5c56448ef9262024c4328aa70aae048c47749318126219455382b90b7616f43988461002a1a9c49848ef93ce0e5c1bb486590ca16dc52a486581260b8c2b384190c463862428c42b05710b8e21482b98126155c255812317aa1ca20fcc26706f9024e049841305c60ae42ae81f913c91efe2da85b900291cde26b86b083f3024c42882e303f210ac32d84190c46190c73241f98126104c2b181310f7e0b8c0918a550b761cdc00a88ef0cb6219400d81f9084e0b42477c38906ae0dd415583fc90cb17fc21682d1871a0b4403548518caa0b8e049841305c6157237dc80f1c6d0b8e049841300320b8c37d85630f7e203c38d46fb93ca0b8e049842705c51aa64d381d913190b8e04984130ac604c473980930c4629542db842b0d5210a417146a98126104c2b1813114aa1efc2dd801508c2109c353806b05a639b2168c26505a1090e1328243052d0f46536822786520cb44c540938126089c15cc6fb0e25089e04981fd8db22952049c1fd0cb2024a067c2170579024e1138729019e30b42b1813101260ae436986230e3610641cb806b085e294c6838372844f024c52a40cf81261ca44288123019d07f60498a550e36048c39481fd0572214404980cf185a1efc2b18a550a4219741b88def0b4e169400986ed042e39a473540cf9be239ea049c0930cb2024c3948851057207f4369812308c2033c2a08e53026210641e886a704d20dd408e83af05a60af41108146823b1a9c39d86a8819f1ca40918e7b04ce23bc11340938e52394c098813510a2005c15c81fd0da6048c20c86230cba119423486e310ca166c2dd85a9002609a41ba837f1b1a0e5c6c2806b036610bc0678a570dca028c6ee8e41023a2e2450489cd012628625c4c6f3112a2bbc5c48e4d1afa32c44bc4d8d9ca604d443285bb0026085c09882e3085e01ac0f08e6e90cb106473d86e504ce0dd41cb838b1bbd21463948e01185a367442d87290572048c7008c2d1b3a219436988511cee363403d854107a136367008c2d1b3a219440c84191962007215cc64b1bf9089e3948d8d044e16ec38f84610571089e2ae8e7b181a099c04182269bfb1ca473a85ff03fa37f452a8def0e360e5c73d85a70b4a16ac73586ec9cf715742af849f026201aa6fec7291cea17fc0fe8e530dca04d473d855d0b761c7c6fe80130e26085c6fb4e7b9ca604c42ff849f181a01ac0418e7984ce194c1134e758e5238046168d9d1cea216a73bc03d007e0c6c1918319112139d63948e53026e04c4218888d1ce701ac1cb871a83fb18fc394812303fa334c09b86e110b6334c098842f00d637c61338375072e29520fec63b0e521b4c21b8b7100d2191c6ce87bf0aba07f4370885b1be239c66fe8223002539be13381c68487090c15e472b8e562672734c2490579336e51f899d168b02544db4acf968a2322451c0dd159d1b4e39481230da6228c2558505165a315e1c98c571c15228e23281230e521b4c5b2850b01820324217839300d60dd4133888c8da71ca409184190c461b4c2b384ab08ca13cc1c985ff08ae193c1ba837706060bf453b81370aae1644066810b04ce148c45148178606045c17e46d38e52048c66d8d9d16ca10643118817086e019c36986550cb6190c4468e69071239963fa8a3f0be22c7c443899d148e293473289f89cd30dd40e18e608da71ca45b28e6914a90ae60098dfd05720ab43694e6b802608846fe4e69902e048c3948cdb0c4610645b28d9d1cd239ac446846107ea3634371855d1ce207247374e71947e295c6d58a509cdf004c3538dfd055a39b638f86d29cd7205c3948b650c46295437182e29cd31ca40918cdb16ca29542d4855c902f193c31d88169bfb37f40094e67826a1e3240bc64b0e52048c66d8d9d0bfe194c21883931c160dd41bb81310b2238a41338865102e20ac00e8df51121336e24f8b71072617fc1ba83771c1604dc2c882671c25244604189108e531ca44f34ccb9c72332c6694b8f810209b2394c9e50e521cbc5c787130e2a13cc553829119b539963488c309cc7193c3944e6186060bf41ae80cc8e53279c39489e50832188c37189e30af6159c72fc9d51c2e275a394c72913cd39762d2855c9cb7194c72cca4f14a629244cf8df513a1395e0c3817f0ac10b4616882969cab26e419a89fa95bf0d1417e47298e52279471287130e36231c6c686e51ca61b8c38f855d093e1bfc232846908662b7a729c55f0ac616ec6064adf86fe268c0a9826d014606cc56f4e27942a2e844bd427b8d7a09ec35b452b9c4e2864504852b12fd389e71389fd0a6225c24a4c9f31292265a6c6c081181a363254cc15d15313946636894a9c9f303471f85bb0e5935266a481dc82930fe40a48be69c9732147044ac5958a1bca04fc09f00791ca64f28729025a392c4f34093812625fa726ccb11405) (ReplayFast.packedGroup 6 0x1c1a63dc667039207b4383806b095a377228fc1ed00d612a425684a308e2147c2ae4b259bca005c09b8d3c9167120c242845290af0ec46c5476b85d211c22b6c1ed00d512e65928abb1b6e1d3a1b9c2171af10bde42b856c853f0c8c1864231826237920a6c65914aa2d842fe8a530ed629546b28a37133e166c5208a491252258c31189fb067a1bcc44a889b1126227444f8b1f157e2cdc58c886306922f1c0a684f50af6143c6288ce30a0e029c1bf8a1d198a15344c1819d11ae22cc66885d5020a03fc0b7829f046a08c42fa8617047212e463d8422829b279c4fd85fd14a61dac52a8d65146e341c5068a49029a294c4cf8623067a1bcc44a8b2106e60bda0a6ca55072a053445a4b87970e1c4a6b2c7451cde279a62bc7470e3210140d38b1c8ed729545b0876a957715346c9476b93ce1dac52a85fd14922aec52a876b07320e5c5538ab5180219f4049839514d92aee52983951caa27ec55d8bab146d1dae3b589e698a3315c38b483797022a843c58837032a31423b5ca550ed628dc4fd8a53149217f40a688b51caa2aec5b78c578d961c6a55dc62314a61bcc44a8b21141a14cc17b865906e726e4520899f06e607646b242f794a614cc31186f3112a2c7c520866f1372165444e886311362afc3b68b2115de24a447589630d6632d417b476b8e8a1daa45acb650d962e920a6c9fb0bfa29045248a53125223ac4b186b30c46159c2bd857f154e15d4506826f146e2f2429988951136227458f8b210eda2afc431866f029a26e472a8c9d05ef19644cf837303b2081c20f8e5905ee174e5c08aa1116a209448988370ba6167c6fe414d8c4628345298bc9112a2bbc299814d06f60a1455d8e0a829b29242fe8a41141a09bc52985330c462f2444a8aef163e19bc1758d73024e0bac3118bc9113e0d2444e886311362afc299826f125223ac4b186b30cb2267c19e82071cb239cc0cd814d07da029c1d88c569ce72e045508c950f1620dc0b985d29cb31a6c30a84bf1cb135ce47589631ae61d82737c57517490ace1598376991709941ba41538af62dbc3898b1d170e054c6454e6d89e2179c2f081770aa206ba441c015110539ae00b80cc967f2cfc44a4e6986a607b41284e678722390a732c07d0911398e1af81ad080925464a8806a9cb71bfc38b4e59992639362e78aa1096a20dc2e9477380ae2a8441d8a8309c61dca2e9ca8309c606542e94e3b934602544c44e37811602341f745878022161a71ac4b50c2905062b38aa709f617442e7826f028138c637f871a9297394449f8533129538be37589c48937282c2108e19093617c2716c039006e186a369c5450da52f1e3118419178e048a64acaa10ec23254541453f850a14fa6fec0070406110c30d44bd897a102a206c40d08fd0bde05a838305ed37c6287854d199936162b88d1e977711240204baf890a01ea4b3c33d067e259a2fec9e714aa17f45b08baf160e04c43f58e5a8bfb194c2fe4b158182143a2fec64b149e292434889fb133e0b246f889e70c96293c4fd8a5314aa36143118baf0cce2c1c34085fd0d061ae45588e0b111228340618b151776260a6f8c9fb0c96293c4cf82c914a629243488623137229fc44d8beb0d72199c5d789e69bbf07cc553871a94f7153453d4ddd8a4a295c53d88f09b1b277c4f08989033e26ea558c0c9156136162fd81229acf0e346b34a8f87162a3a6becb2d0abd121e09883ae87eb121c1fa4d199c5e1c4a5e6c397154d2ebe3298a5314aa024c3048b5b0c96267c4568e590dd628745d78def154e0a445cc837507761d425d7cb5b13720cdc0e4857519ea1c6c506837f0a522c0a5c4c37d057a04d40094b5b96ca07cc5534ab1965a143a552c55f0aba04c4242806a95372f4c5264a87826e2ad46a083770aca2cb42bb816109421662536cb2d11df143c54d850690df2a1c03e45e78bce11ac2f247f380222a922bbc5730aed1b4e2b885068c87005c09b8ab50182190c2bc81f31c151b0e6a08b2c890f121c03e46a9890e0052321c56509420e4c208c37706f60acc13542d1948e267452889f9139e1fcc4db42cf85220eba049c1230c86048c37080928573399c2b24243802a04d42b24093812629542bd85750246159c20c8623048618fc3738e30848718ec091c1230db2279c049812314da104455341238da60b4404982b914da15d42b381230832188c12186e314ae33e452b84190c461cc432c86e50e5a002c34786a88487279c36982d116e2024c2558437057229b42b28aa708c2115c0918397026a1b0c32e852109b2005416782428d871b4c1688b71012612ac21b82b914da159409a8aa7072e118422b81230d861c52354c86f11de1bc444d8abf10a22ac470b86a90be923be522899b147a2ebc4da46c38d8623bc1ba4a6d83fa024c3698a6d14a90b46168842b1cc52b2637f8816955734640354851931e28545e089c085a3193c091809315922a9c6a0855905a22b24369846108ae024c5538397057212ac2b3812315560dd426c826510a12b2616886d3012629b620c86230dc6159c70c42d18c9e0b422ffc3931cc10b4632585ff0da60ae404984ab0ace048c52a8aa70b0215d41cb8b990ea20b4422b84610a4229b4428c42b0832188c5eb88510ca610ac23285ff0dd621941128e6e94db13642ac8d4090a3214409a81f900f1))) (q (q (ReplayFast.packedGroup 6 0x126e372872d139e1a3c5e043db8196052c39d815313c90c06065873b07920b641ed83fd080225dc088850e8297174c0a58725116a28fc06585d309361b940a58725116a0c0437186230cb2179c2b38989145b282c2948a1a93131bc444d8abf11ce24944af8a4713f2282c4ce89cf1c320ca4104841f0982186a24dc0cb0ba6052c39288b506021b8c3118ab10de2225444d8893113a2c7c55f8b3710c619644c486e5147e166c24d48b595ae2a9c45a449b9ca2286c4738925148e27e45058a35133a126c4e785191926081c6348ad901c62a8a4c4c6590602032c0a5872505d6174c4c48a3f01961b943118ab10dc61bc444f834911262cdc44d8abf112a2bbc58f8a1b11ce24944af8a4713f2282c51a899d0936273c19e820718d22f0456c868f0e5a0ec46bb8c9493132fec56b8aa68603052c065830111eb16a46c243018196052c0a985d30e4a1b8c32c86e502460c0451f412391ea377455d80c7024612b459682931c150c0631186f1112a227458f8b19178e29ec1b68b69060125e6009801510311c9606585d30c46196439280cb11832fec553867f072e1912361c5570d85052e0658731118225e40a586e3147e032c44d8abf0cb21b94398862311ce24944af8a4713f2286c4e7899d0652082430d843f098125e632c86e50d96024c39c873114fe29ec44e836d16d22c643718ddd06030c0405388368603143c469830103ce2cb2460c0cb0e621964311872485a30ec416847258dca1c9444d8abf147e291c4db89cf133a2f0432f8094917f27c45168a13138e089c4bc483793f228d44e78a1b044e26022e9c0cb153227942e987b98b52364a2e9c0cb153227940a98ab10cb22cc42cd85b70c46054c35985d3164a316c378889d10c6252c4498b3711362afc44a8b21163e277446088ff13be274c4ed89d713aa1ee44c489a3117e324c3378ad90ce2081c45884f7106d174e0a986b30ace2a9c1378ad718b61bc444e88631296224c59b889b157e1db444a8aef163e277446088ff13be274c4ed89d71cbe27544c489a31926108420f8cb515b2081c2e94b318cb2032c54c89e502a6188c55886f111362afc5cd8aa715ae1b944ef87b9131226ec32f8bc0964b150460a8c508caf0dbc00a865695ab1aa424445e78b52179c2af814f1cd92ac63718a569533032c39889e4844f0674422414b8e72188c37886f314ae19640a586eb044e26fa53fc6cb01261ce431186f10dc637721edca9907b6143a3dcce3b13b911ae08e846b0a0d17f62af826d0a1d0a760328ab084972a4c188414d879616f4396414b8de21bcc5e48a57044e38ba094c37f05e1032e0a68a4f0bfa29045298a4914aa19741158623029628dc09483e1053a28342bd824b13721ee46178a7f13060ce465884190a1e33340658cad0ac6006459a4a7f8a9a2b542838419095a332c6ff868907762a3a3dcca550c4617f40a6865d045629240a58a3702520f8414e8a0d0af637bc4f3424b94aa188c2fe814d0cba08ac524814b146e04a41f0829d141a15ec5208a53073e0d4c38d8c2f049631ec59889e6853b293c3488a410cd2294c49488eb12c62f242998895113636c458f8aef17d62afc0ba8e030d722a7420f8277059606ec3f287e712261f046438cb503b905d655f8beb0d32185c14e86b88253052c51b85fd148229240a68a4f14a624a44b18a550cba08ac31189fb0ea219a434881291372395453f8cb10ede375c15188951136224c44e84190392074c0ed81ff09b6137c26e8aef16422fac55f8a9316321ae45e982bf058210e42048175141a108c2bd8ce31036287428fc7b90f16177c1094175925223ac4b1822b0a6632bc5be898300920944238834f0a8627442ef8a1c8253293c3488a410cd2294c49488eb12c60bac6fe8a0d179214cc44a889b113a36c458f8beb157e380c33786b90d6e2f4c54e841f05820b1c26e81bb03ba1f1c3e687b9104a244c3c587870426110c094818f076a167c0718174878702bc1e3414b8bfa2904524814d149e294c49488eb12c6295432e86230b8a15d428f83c30e922cac4c18e6f1372287419c85310de6225444d8893113a2c7c5778b2117d62afc59b8b19178e1b4c50680b31a9e036c45586690d222f4c54e8cfd0d72052c14e8d270249147e2e285fd148229240a68a4f14a624a44b18a550cba08ac31189fb0cd21a44739851f1372395453f876f1962375c151889b1126074c2488beb157e2a4c35c8bd30582102473a451f93f615d45278a4114a6147c3698abb0832260c19f8cb08a3f27ec52989e7141a30bc5208a4f0cd215d41ca851f13060cfc3b781c91649147e5278a4106b20bf428f81c9143a14a46d84e738d2219a44fd85c51252258c31180930da6283473989b91caa29fc3b78cb11bae0a8c44d889303a6108420f8beb157e2a4c35c8bd3058239d625a84e1106a1ee4412878b0426177c2214e738aea2d944f34e6f8b4a364a72cc939172d37f62bd87170e260e5437f84ad094638e42874db788f6158a6c9c575173535e62f983c70be133f619c853705ef1bcc44a8aef163e1dbc2f881db05ed1df63be882285ef10841e3805705ee32d21e1c35f009215d43a481ad0aa22d5c2f38cfd0b4e16ac6ca83c3116d35ce2a685069acb0864128451f9cba128c721868884970d4c17e86670c460724125851f0a4a) (ReplayFast.packedGroup 6 0x228e0ce85271c5e316405888a309f50c0606e852710d61eb442688770be2211400688c30c2e107c0558300979b21043d687f116f92ade16086b8806f00e401a8037156d2bae3898bcd0e2911fe35c86b7058e0b0426e886d0b3e217c5fb878700ae10fc3f1883308fe199413081bd0006185c5758d7890db137434886250a4e2a0c62c87c30f8a02d442f8bbf10da123c41e8665159606f454e451f8c4a185430b846b0882147c40d446b8c4a1854646843f084507f63778e1b03fa1cfc2358ba4982b101415783fe95af0d645cf8049055b096c12b82ad045120063988ad7154e30542a0432b93a2267c4c18e7304120cac06e880086af2d7c1ab4e7795862a72439c625186221cc5e04d81869e360273ac0430e1139ce4c18ba113a122860088015114105f62a980490cb613242e1818702fa314a450c013114139be39f86491b2539b625482e89c8b0b6c0f78e5e834b15440d285e485eb2e043c189130f9202bc17882f50662077a70dccf913c52efe05a8bbe997f31743148aa1190e02d427d46298cea32fa260c629098138162948b6297d301245f4413d802e04f26adc33d1ab5262652e8988900b15ec70d428783120a1a1cec39d1009376e3168e0496d71d1456b8b8d184522963a488a516d62be26bec65b0aa635f264ac30d01c603846ed4b7d86662df2636ce3719291dce636877287cb1b6c1f24b63804e2d8a5f4c54d1c891dae01d876a827b2fa409e4d5b8c66356a53fc57b14fd05d631281749c37386c25e4e238a52388a46bc52d11ad0a1e03f828695e701a4579485f8ad6217a52eca5d1869332e2828cca8fb714d43ed490d866a2432734c2db1cd1357631386f6917712bc45d4d3f87c234fa2f3c73b0bcd2a662d48a98897b15ec283448f891e12f2537c2eb14dd0d0e1a18b549aa716bc6ae440b891e102a0bbc1771aa5012e14a804a8d332a845c08a830d32244a72fc35f0d6933265c08c9f1226167c6644e518932109213fc27704fe1d8c2e586be9c7732843c781d10eb9023605a856b1af5022e045808d07e138be2cf81950ba11a6634c820d0c2d389e34c802b0c2d3886525895b1242296c51e86691af12de63138c5d16f22b645c0878b1c331a74704c2110c2d37fe20c84f898731c3461c86fe9be3389c4e44ded89461a226c9cb310cee2d0a6c6cb9f03e2096c12b82d5045136160f88ade973f07ac5cf492f8aa624ba6bec3650e1134fe69f832712d105ee0e4817a9a7f0c74190896e9a4f02840a880cc9a3319a44d74cfd803201842b2412d825a33e636c89e6995f15fc55386ff05261c5261acb9916621bfa1abccad0e860d5c61a4cad8e7e2b5c5538c22982b305438b4c7b856e08a23b5c04100fa1daa4bcc01112f1316e0e48ba898a3070401f4c4d833a04125a4c529169235ea5e3c57b17352cc6340857f0e251abe357814c825b04b44f14b0b990e32d21e1c0b507852ac63e781dc94bb2a9c38581f30c112626287829d160e2c2c38d402f83e200ba096c0cb0246279454c812d0ca61b944c448ff93ba09ce6d889e0825b048c32e89e50196188c52e8b31156204b42ae86e30dca11ec6ee86f1113a2c645e386f1112a21f458f89dd13be27844e989bb0cd22e546d88691065223fc1398664978f04b42878abb014e32145a24ba3942a1a4450b4b4593b6274c4dd89d7044e25b2598c73506a630d2558ca5d024619744f28aa7074a07b456f826f0af6159c06586230dc6295c67c86f1112a2bbc47f831b060a029c27d89d491ff1bc44498b3711362afc44a8aef004e277447f89df13c224dc4ed89d51376275c334841f0d2231540ba8a9d15b232bc561859f0a31297609189e50196188c558812d1736157c39a812714fe1b9452e86e3168a0dfc38d86670de622545908b1f13ba27844d189bb13ae2cc43b782ed01c202725a2ca5d0de622545908aef163e27544d18e09174613dc5624b3193ba23fc4f0893713aa268c4e9866916892ac609189e50196188c2b3857b15621b8c3788b3119f12e8e4ee88ff13c224dc4ed89d51346274c3348533196a2d162848d7896632254577802713ba23fc4f0893713aa268c5b18db0964b26bc4578c4d13652a662ba8733173529fe6f8850689ab1354268841700f926266c689df0d2227824bbc43f158523d61a98e20916b0b6c1fd472580922e8a362cded1499048e32581228bcf1a9c1e4872c8a5719dc29545d387aa2a1c03c452b8e623462269c67b0d0e04c46be436f82ee053c1b744a1890601aa1edc4a10ac909b62af850f030209b2091c0cb07b62304091449b87a62fec55385571a8111ae553867f1a7d048e0918a5087b7048c4f143018b3e2af20a5c73911e9048e0a5812316c228fa091c1230196052c39d86e30c460c042d48b6113ca0f0439686c50cb211ac44d8abf07b511ae37885250bd214aa180c14b16c2052c06583010782048c3118ab10de222744318893166e226c55f86e3143619641ed859b1296239c4928a47133a145c372843f139e0cb426043db8e76188c523849b13390c060a58b6113c9048e065814b0e76054c51f80cb02961cec47a80cb0dc6188c32c83db0602225437886f302461b9426943018296032c1ed83c10cb21cec0a986e30c462c7c5e38a47146a286c4ce852d0de2226c55f849b0b7616f43c686c308d60c0433383891689)) (q (ReplayFast.packedGroup 6 0xb8e3a1893905c62a9c147834d071e0a246d1829307fa10141df83bd01f223b465285531afa1c246fd83e508d221ba0fbc6d9003e2d7c52a40978aca04c42cc401f8db2287436c801f012e32b452a40978db229540fb80970dde386c00f8395184a1b7c520832b16ca199c52489fb149e27444cf869110e50cae00b8581154e079c73041f794aa1bbc70d801f072a07dc09b8da3082234f4142871504d71bf417e41f78dde386c00f8395012e09ac36f8a0d065604c473081f705262d9438a8567146e149c37e88d3014e13ec527883d149227444cf8acb1bb50cae208837b00d2019429f85fe84d71bbc70d8395188e07b4553818908222d9425684a3026a157448489230b85025e36c80968477019c032868a836b01940f98a8883130e4c03581310821040e33c8c3681af13bc23940978dde386c00f8a55186a0e5459486df006e1c2c2bf8581154e2d6c7308bbd026e368c3818b0d04ca38cc3054037872a2d9458386810d0604c44a88b0d1a7a09a41ee81890abd007e3778e1b006e007c04b8b291435025e50e801f806e1bbc70d801f14922ca452340898ace0fac1f7837f0b9a1aec38d401f8db21bbc70d8037003e29547378b290d22293a00fc0370dde386c04b801f0dde1c8c70d404d9a8209aa00fc6d913722954044804d166200dc3778e1b180a317c4cf862d133e0b2449488eb063a0c1c293888910c220445a886bd003e260c195819d0b8e040c6df88a2803f222416486bd16a2199c408831d0c32193c07d8603083210c4600871b154e007c13785cb02060fc41c18c58803f222416486bd09be2d440478209063a149c42f801f183620f44218acb15261db46868c55061e32a43af401f8cce218440885670b9a1c6c1bf801e8113022401b86ef1c362f6c06b410387660b041f740d79372022636c80891662035c4c18c5f033a0ccc059852701ba211423f87a915262cdc11d851a81af295401b804d18be0c7459880d7108e1fdc2848add0a4e20f459b8d011526177c5658843011219444088e6f036a16744b185530206106411d861f0a3608441848ac31506236c207847d154108ee3088515061d06d63288517036a1462044cb31006e149c36c8089107a211c5658a93166e1fdc6868c5f063a177c2848a5512c623ac6808e6f149e2a7456c8ac304222af43c2878902fb1edc0954089806e2cc4026888901121b6462f80d7860e1944293855314aa39bc0be40898456149c36c898301660ccc0ce8089107a211c5658b370f621fdc6868d01117a1f6c08280d7008a1dd4489861703762f0a044c983033a0ccc059822b0a4e17b4044884f10a62afc3d88d3e8113149c584822b0bda260c0598333033a353c6538569173208ec43d8b19020a0224022877d0eee08e464385c704f6293a11dc19d066602cc11585270bda34343be8425020a208c3d587cf1642317c1998c5516e62f0c1c081de809b00dc3778e1b009a025e4fd8b2913f1013636c89b90dde386c3918bcd009a18b436c899f16622f3402686b30db200dc04b823b18bd06d6069843906ca01242a98c531a4a11dc0da843101020ba211dc5270c462104183855302fb040c20c8c1b09fa159c0be41038092349423c84c716da0ba204bcb31179a013431686d918be21342938d0112c6040c4c1404d8db228dc5988bcd0db200dc49785ed0f5a21342938d0110822c245df88771a1a1f6430e8987009a025c19882c919de15a411d875f152e13f23afc775170200cc0ea823c847721dc3f885ed1a1a1094411808700ad025e36f8932809b21dc4c38cef05920cc442685271a02210458487d90bda13e465a8d0d1cfa223c489875f009a06543ba87a70066039411d88c3012d187642685271a0221045848bbf0ffa17b42ef8d610ad21e4427e80af133e258c30e4d61909a149c6808841161221dc27c8cb51a1a39f4026861d133d1eb642685271a02210458488770f5a02cc199819d1a9e1f6c65381050ad2035c6868d610ef924be36f803716622f3436c8e7f13a221342938d0110822c245df87fd0bda177c49785670ad21e4427e817d814e0d94024817d0aa6157c05181208f2321dc62a8d0d09ee1094004881b01c21e443d9812a925f21dc62a884d0a4e34044208b090bda13e465a84fb1a1a223c053818d125d39fe115852710ee1eb442085ed130602cc199819d1a7f353c65381050ad234343bec0450efa1092081c19d0a4e21343fe87ad1a7e0374006851b1186040c2cf8611008a0c443ba83b30f152f6e59489b6911f244c40d80091ca2137c5ed888e9a5734ac0814e7d8bda00246778c55130f1b7c4c34d6199de0022686c43f0c29317e36f89d0979b1b645e6461d90ee33bc3fe82090bbe187465183b3024930167378a4e979b00dc5278b999cde2952598c0370dde386c5068a0b16531cbc435cb990ed32cc460040378db226e436c8a410db227ec01b86d9143900de36c8037149107f60ca85d4806f1bbc70d872303fa317c36c876911d6258c4cf8331059200dc0ec86250a4e21ac42087d90fe222c465f823d016635823b4cc5f03fa1b643b4803690ff2c7c5778cbe88ff149c3ed8d0d0a3100de31288890d22023c646887f0a4e00dc475866908fd1da643b86250a4e1a4430a84390c4a21ac594865b0456258c5e686691306301402485530ed107f60fe86d9149d) (ReplayFast.packedGroup 6 0x2094545878b088602a406d47258dc21b643fe857b0a9a296c3728a4d148e1a444db87f50e4a273c26d832305451c9652689b7139e291c39283231b111c963fa8cdb148e1c9454d47fd8e4e157c098855d10262ad436c88ef0832380473d8c0d04ce1b8c26686e114b6245c34287f50126271472381ff0ffa149444588f0922f1b642ae8ab50abe04c44778e01181a1b8452d86e50dc612cc73d826708321efc45e8c0114be0dd438d86f30762199c44a889b11262c7c55f8a930be2378c51d88d9129e245c4e38a3913e229c64b086911a1929660ce832710891c9e36c8a590e4e2c145284a65912e27e252cca651c3e2962532ca590af616f42dd86c30f1929663938a5914e227943938a590b7a298c2a68433053a06c458a85bb0dc229941e0838916ce21ec1ba8b390efa248c02f85871bea007259cc2ab0e3e1002532c72714b216dc5328a7114c61534219850f014e1b94598cc8516531fc444e8b19106d29c6219898894b32ca44f287270866143c531854d199a158c59885b716521b840538a6505660dfc3728a59136639246e94a5994b222543788a750dea29c419189c8966316f42dd877d00221efc2444b298e4e2c1638f8dd095bb037408047719c62210434447278db21c9c528871f12a11c9e393877095970e4c43d4ac78c2a291a25dc4bb081525462bd8dfd0e261c5c4a882950d111dc63b8857b0b7a16ec3c68771130b15ec36189e4908338c437f8ad08ee31dc44f2898510812a5e37c889d16322d124c3c4970922173a499c5cf146921063b8893317be261c20c89e50db221043728e4a930f00642dd850f1c721224251898713c92a2e3628925147e36644db49879082307438d49338ee216f44c38cd31236203c49949878ee2143c477815d126730bc48cc71b13c9226632e8bb48f7f019c21788ee8ee316f42dd85b70b361dc43be8011002634cc4bc8923003a23cc31886690de222544498b1f166e24643df8abb187e20c23dfc4190b7a16ec008878d11ca23bc03388988ee316f42dd83d30ee21efc1c9887b06ea09940c447bf8db216dc55d88f1130e24cc1e9842f0a1e029c3708a5b0f7e2a2c2ad84b109b629b65268a47147e1a443e747bf91e2296c378889d16321b9464288368ee3261c1e986d90dc2296c3b886e514da0e343df813706ed29b60338069085e29b4283850f026e2f7c29280a706ee1bc41bf889514b32c8452c89b68f7f16ec2de838d10f601ec21486d914b6261c3fa83d30b6e166c28388ef0a4a153409886f10ac6359c3df8895112611ec12e887d166e199471e8ba294b3392417847718db21b8452d89870fea0f4c2db86e514be1bcc44a8b1f152e29643b88d4694b3296c09b813100d609941ba828d057a07fc47784190be229643fe4a9780ce01a42178d47026e29b24e2c7f519b5261e499871f15d524ce3428c2f1266261638f8dfc92d727144b58c4d137924d63488a9d0d7209dc49a4227945e2fc450a89c9044e27ca499c3d30b7a16ec4998951091230046ce887b00f5254621784a314fe158a499c019085229b453f8930925f157c666850e92471b94689490985ba07b412d475583e61d52141c13707b633f42b284c50da20a0c1468da291a72c1c035871b052218121b8c37111aa1c6a45ec735178d229e2f788a3958e2cca3b8c771113316ec098815d0ac60acc3be8488911f0b7412d82930da121ee00982691b720dd2421c35910e1210639a8b9690232e7438b47fd8de2225444d8b1f157e17c451c8a9d147504ce09983f08fe3321437a45fb8bf6024a3edc733178d1f6639881528f9f19a45a386f08f6f03042e947ad939e28fc4db872b119d1b0e1e986c28f4f068c5fc45d39c160e44142837a81ef006409b85d301ee2ad428180a481eb0f5409a80f482af055c6ca4791897a141c6cb86c3150d0d9e1b3840e8efb16ec2de80148eef004400a803a82af06cc0ab815b0a151dd671c850a8ee3394c2874769826a0f5403f804c85d3129c174475f8ebe016c0db86208ebf1d7c5a0862100f60ac4597475f8e6e0ad4597807a8e97145c50b404d809a0df235dca1d13722744355898287b704dc1ed8ab48d63019c59c468b84ce0dea1edc3db17ad0aee4fd8c75133d06de15d86b083171b6c1b040f581ea06dc0c546518e8624e2327cab50aba3804020803b102611ca30fc55f02622c1c703860286c31b641b0461d899a11ba243cb8906ea0df4146848686c333e41f283610e962c1452a436187ca0d8452a87410aea0e5438b447f8c5a2d421b0c3e50c3a295436f847f07ca1d042ba87170e2635f41bf8667149227ec52089d11372267c1b088a68c3b29542a787410aea1c5c1cc8c0109da31f223fc3e508fe29522ffcc1710de10ac03e447f8aea11fa2ccc577154914d65ea855e85c70a24171837a8087010c4dc44c7956a09a41328aa500f511fe3a087690e2d11f62348603094601aa234c6070526180a190c3211785087610e825885670acc1bd442d8b022c72207c47708ea129417443f18aca22642af43e58dba007a1d7c53516f90d8e3348c3086c30c74192898486af0c74186434d87ba0dd2195c581154e2c1c0f7860485c70a541d741f7885a180a00fc6d9003e07dc1ab8a5483ef1b6452a8a37141a007c3778e1b0e8624e42b381f713722904171831b06c20d8c4cf87711305))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12423a8a3f08721dc2049c0a900331b64039811d0b7616f404980110d4e0294616801901820954596822105a60b9c39d86ce84431b6403980930b7616f400880a50d4e30b400c82550d86159c2cd87d904420f5a12ac42f19a636743ba812f00d60b4c2c38c0e8443024c00c80c10db201cc3ec80a5085e16ec2de80110d4e16dc2cd811d1576159c59686c305a60b9c1d586d10636136c2438e1d13c507e60248254823b18fc09140a5812616dc00c8b15018229ec2ab80a50dca247a00cc093003216ec2de8985002100662dd80930b7a00443b5801900e61f6409b8d9d07a60ddc24484ef0946047435840938b7a16ec03987d90f1a09a4217842903f216f42dd85b70b3601cc3ec86d90d4e01ec5658ccb0c9e159c2be8b2d05a6079c13182e71c1a088404986d119fe24042318d8707ad193e2dd85bd085e10a403d8acb199630b421980730fb21b646698abb0dca246c40787750df62fd417f845f03c604741b6426984d216ec2de80730fb21e32134c1f9053a16f453d81b10db2166c03987d904d2159c59682d30d860f5c39d83c907361002243c4870dea2942243c89d10c624ca1ebc9e312da299451a426983f20a742de8a7b036201cc28782690e760b641e4840305f21002134c1f90a1e29ec2db86d91bba01cc3ec80a70dca2cc452841f98b7a16ec03987d90f1a193c21480730fb201ec1348b2d0aae07e44f241e185a6196410b81e104a507e61e981f884430f5c11082bc84d301cc353864f185a10bc21987d90db209a4370873b05b20f2409186d50d9e117c3468a8f0ee909a6327842900f601cc3ec89e519a601cc3538433083216f42dd87d907a621ec0988269059e121c7388221042e051a327c5bd0b7601cc3ec878d00e61f6432789e48ef72fa41b4811e8c9f1b0c32747719832291a3b5c0730eb71f644f24727932a1eb2327c0730fb2141c477850f0a9a2ecc0a882b313c9190e5948a508b0f0a541498bce8a0318d44cc439191461bc2173c04b15a1093e50d8981136e273c19c875a848b0dac12942278ca630aa0d7ce49129a25a20a7cdd112a101ce03985710b5215145808cf50fb615743428227181a024c04084e7099a17842f184770e7a053c0d7810f1a15089e36980738db201cc4f18245086601cc113842f13ca332c2bd8770848b09141138a7b00e61c9c36c857b117a338c4728ddd014e1b843728989190a296c54b42278db201cc4f1807313ca089c219807308321c9c36c88bd0dca39046f589dc849b18ec234422780e6387c113424580e62792113c0730e4e157c53f89e4838f0d7c5a540a99ae624ba039c7270db202a403984330c861b8414e81c7048a089c528424588662cb42bc81f30722036c3e389171c1621ec00a85030ed5089e3938073015210cc37286e10c8615742af850f026a089c03483910f8e245c56a4227826a164424184a3044e07ac3044227954a224403d882b003a193c3488653033e161a0e3c57b160e2d92039c0a90e4e1b6403981c714a210bc20c86d9147a292c3348a330af622f455d8e7b13ee25fc37288410dc627340538a1911e21b8452c8a5b1b8a1eaa0e3c6d900e602a43938a510db229ec4bf8a330af622f41ca8b6519c62394372855d13ee37b41448a191bba029c4e6832714b20dd43d483b115262aba039c0a90e4e1b640398429085e071c34287f5044e2cb428085050dc2174c7058a5b026e07240f38865103223cc3834227885e0e4c7008e7b0f7e099c0f38375052e2ef41e0824505cd071e0548073085e0e4c20c82eb0e4e1b6427a857b0abe22f45b28abb1cf630f433382930dca21045f98a610dc61b84053822b11e2296c37c8895113a2c7c58c8227166622fa039c0a914f61dec34281c7165a15e406d807310ce04dc3db407387221f1c13381e700260dd414b8bbd1c160f04173824d0a06093c03948678152071c59683910f8e036c3bd886f0f191f1e1e98c8a838f1dec34286d90e4e02a43708a7b0aba157c58a8813026a071c03483910f7e1aa4732848904ce079c2668bbd052e2264122c2451c8d1efe2638b90838f157c09a855d1026143c6718b1514f61b642c88483116622643df8013042e078c26381c68f7f2a94446477b8db21c9c05486e114b629ec17584f50af6157c45e839516ca338c47286e50aba04d461e8c850cce37b414482931bba029c23d86f904de0dd45f98895113622741e9822b10fa2c643548227117e1efc38381b903ba1f1c3e687bb0ef601144b58867142e2b744be48678d2205d413086648f7f15ec5b2855d162a128c73240a98e4e1b6405484330f7e15ec4338a5081ef14ec2a6801701ed245e041843310de11a40f48e7890cf1c9c05484330f7e1b842bd8b2d0866293452386910e4a26740cf87fd8dca273a392c65308d102a639386d901521c9452847bf8abe2ad409888ee8e4b1b6451e89b5149619a44ad88e30af6157c45e8a7f0aba2ad43df8131083230341b88c0109661b8c372837514321b844e68a6f0762296c52285f10d22219c6058a93087e325206dc3d5026a3502054c7fd0af602a420c86e5149a28fc4db8955139d02a637286d90e4a1b8452d87fd0af613d43fa8a4d11ce257c4928a35147e26dc4c08a47139e1a44724853916f6375c1518cb11136224c44e821109ba137c55f8b3716322a6c20484231036) (ReplayFast.packedGroup 6 0x4e4378889515de224c59b859b1a22145c584889d10c6252c44d8abf02962a74220843f158605360a387fc8297291c0a3c71f10d504e600c859b0de22274431894b11262cdc44d8abf0b6e23244fe8a050d222a745e984411a1a04ce28c8ac30dca26fa052ca570532296c04989e113461bc444e88631296224c549889b157e2fac44a8b1f014a2774378889b157e22545778b1f112619a46d88b951a1216542fc89d703a62cdc6808d111c0a276c5df8c87078e277c3e980e104262a72049c6f1113a218c4a58893166e2a4c44d8abf112a2c845778b1f05320f4c08f8a07123a237c5188a1713ea26cc51d8a430e96023462e851915b20cd42ca8e4d0ee6034c5c0809312fa1e2c4cc8d810bbe272a08fc6f1113a218c4a58893166e226c55f8beb112a2c7c08f89a711f222e44d688af1a3226944d889af13522c9430b8c8d1a1a358c64984411a220b1c0d08dcb1702037c489411f8de22274431894b11262cdc549889b157e2fac44a8b1f014a03dc46c8a131472145c6888a9d088210fc08ecac30dca271a07bc6f1113a218c44d8abf112a2c7c3348b950b2a19bc2fc841f01ea28545088ba313d62f4c3e78c9309ba2e04412844281eb36c40e986f1112a2c7c33485f90cde16545ca8893166e21f45778d010a2e34441e18723011a0f1c5c080df0f7620bc65082610d2601ca052c907140227f44f48a03140a0cd43348bcb1b6232c434881d30a3d024e0ec88b109ee36aa039c665097617c202ecaa70aae24c200cc0730296006201dc40102220ff200cc0730fb21b6408e8019012600ec2f3873b00ba10cc214842f023e32ec099855d0aca15f459682df16b202941b78e1508010176039803b0e76024c3ec8a7b00ba2cb416f89e507360f0406d88ed0801017600c807300761cec0498a7b0dc60a742f386d9023a15742af8c3d00ba03d4136869f01ee32ec55540f789de128c45986d708e60b84023405d94f601cc39d85e707820e2409a885d1a761cb420086a9008e1a943648dce8077024c02e857d165a15e407b84290a0a1dac36c83930dca382c2e980db05fe07b40f3813703660db401d803d1b0d03de03987d913ca024c53d805d0af22cb436c8073023a1f641c986e501b61f1c371878d0d4a0e4c3e3878d09d203dc70582e705161b4207bc8f1014e140c0a6847880bb024c00c86d900e604742ae855f1576017407b8ccb0a16119c3708ccb181a0204217843300e61b64372813906da0bfc470880e827330340418081027204bc70981e30df504e6035813903da0b7400b8d9a81ef1b640498abb0032017437188f100e61f642178e011cf61b941c981e706060bf4053814680bb024c55d80190abe01cc3ec85070a1e338c29280a701ee1a9c35289e50db204d4491883100ba1fcc4418d3314b22c6c53c40f780e61f644f28093053a00642ae86d900e6047423e80190dca024c28780a70a0e1494671829d1576157436c8073023a1f6407b84e909061334239806b072605360238e43028f0c6c32140f78dca157c09a850f014e141c2928ce315761b640a383d3168203da0a3c6e50abe04d428780a70a0e14946718b151576157403986d90dc203dc3df80cf0726011c27788b308e503de418805d12f21fcc4418d331a26017c4548b1b14b1033e26387bf05ae033c5d783928127006403987d9012603dc08f89e482671cec71f8c0d09d22d6436682df0d19047e039873b0bce1f641e0872d1c9e047a07bc76b0126006403987d901ee38fc353811f8d4a0ae207bc093085e1b6403987d90032047437280f70afa2cb428282cf0266088437188f1023e1b9436c836b085e0b3c5968429086601cc08e87d9150e35042ac86e1028e1e34274807d09b2099c22c888f04d1051e1b5807b03c2098c13441338dca01cc3ec86e3014603e4171828282331b9454386e301f103de00c86e5012610cc20c86d900e61f6408e855d0abe303426686e109d21b8c07b88f1199a046408fc3b114a21fc44498a931c55046673d8e0104ce01cc1ba8295051a303c28540f78a9a11dc024814681eb01cc39d814d0bfa15f4596857905be2d6432b40a58266195a049c0730eb6029400c86d900e6047407a80930e761b941e080f70e5a1a94054857d165a0b7c1c580db080221ec1fe80150eee06c4020811908e903d636c8073023a134c5934093814a006436c8073023a1f6408f80930afa1b9437180f7049e1a9407a878c849f1b64039811d0032024c37280f7023e1b8c2bc80a50fb20b3c12740f780e61f6407b8254849f23c41b58b2d023a1e3427482d105ba1b44149824f04a50b460238473089e111c020826704d32944393837f05a20dd2127c1ff14a21fc44498a93049d047e05280190db201cc08e854d04d215e412a82cf023d09561ed813704aa159208fc01900e61b6408e80a50a9a09a4372857d0fb2047a167c13507aa2f5208fc54d03661e34274847908de012421c844f059e1b8c1b480a701f2047a167ca51147e26544db8a470e56267456689ce84d315742af8ab5026a1aa412a8013091201043bb84ef12090956274861c814b01cc3ec80a513c908860d9854d0ef502960398093165a0b4c2be80190bce1a9c36c811d0fb21b841e986e504ca0af40ff84690f8e0dfc02582cf0da202941b5879108da096c3938a50814b15345288a5f0e4e)) (q (ReplayFast.packedGroup 6 0x344c4008cc706461bd444980e3112a2bbc5df8b3711362afc5908b1f102a14ac5bc897882971df42de85bb0022004c315801911422f1444d8abf0fbe07ec2db8d330b36224c59b8d1101c2149c28b8441087e038c09ccabd1539040e183892280bb006402e86e106c1017608181391c36017452841398b6e04e40818a1b00ba275a09cc5b70dc2006452b810307920a642cd813916c21a9c39d82d902461b943fc86cf0daa136c50581fd0636052c37a41fd87fa100c1c68cbb052a05641d6414b87c2224c44e8b3710c634446808517148e28d44e784410b9e17545d080e30ad6024209cc5b70dc2006452b81030532166c09c814b149a07f410bc62b148d07f659188951136224c44e8abf166e218c6888517129606d65778b090dca0626523824f139d052e081805d13c2040c370859b053200642db8a570272389452d86f111262cdc688889d10c6252c28b889515de2c2444d8abf02061b84372805d1c4a296c2db801914ae050659b89df087e088202ec73507920e3c02e871682730f8400c8a01140e2814534811d1c4a282a08ec69114061bc43348db1112a226c58f8beb157e2e5435c8a9d08d609dc11688210595040e36c85b70206275c08e810313c904762db80190206386c08e8a5710021b9452f86f50032166c08e86a70b6e295c37081230206386c398880113aa1acc44a8893113a218c4a589df13b6274c09c8b370a2e11046808aef16122c7c14c89a3192607f44ee413998ee19dc26d8c7f0e25040e08e849b14a2047424d85b71436006408e849b07a616dc370812314ae16f42cd814b0272040c50581410f362c8c18d899505ae1b943f880f900921ab4484825b0562085c0c4837500ce0bec6a1414194162254449889d163e2bbc59b88631612145c6888d0112960a644fc8a47146a28fc64986270cde1ff4313844101c2038c5418125154219c40a041038b7a16ec08181b5159606220a5c019023a126c505814b0f361b9452f414b8dc216dc08e849b0032166c52b8a0b112a2bbc5848893166e145c680889d10c6252c3918d1115260a644db89f9148e217c220843f0dca273c07080e31586052a0fec6270cde165402b8aa110762a0c27181fc82731a9c1e98137165e0ddc155839309de1b4402584a31b3904ce62c8c08823b00640c5811d0272386c1e9825f14a104762db8139023a04cc50d871f186904ce08e85b70dc204e400c8a570532166c099862304da290c317899903e21b9452188df12ae272c5408893166e146428b8ba101c603844be812506b201240dc82ac84db188c315863713e6265c37281f113920ca437a8893166e2b5c6f84133823a17b42db86e102720bac00c8a570532166c0998a0712ae247451889f514862c8c44d8893113a2afc59b886315b2146428b8c93087e053437289ca829b2c8c44e886311262cdc5d080e301c22a0c3cf881d016e0fe44c3842482671b942db86e10266006452b859b16462274431894b023a04e414c8269029a26ea134cb2311262cdc28b8519112a2bbc584889b157e093c591889d10c6224c59b889b17d60bac51789f31be2324c12a84dd0d2634e435e8997057e07c432983590d6909565918893166e146407080e31742340428b8a830f1e1e7c41480b7088a08e41fc424f95b225dc54e41338b6e1b8400c8a570b36281434881d1088210fc53a893f1192295c44d8893157e2cdc0998a9c83a3358c4498a74823b16dc370801914ae166c52d86f1112a226c44e8b1f17d62afc431894b023a285446689fd1422285c5d189eb1426378c6498bd30f9e3234334841f09ba1ae422182c71ad105060e88706823b1b8452d80190b6e295c3788893166e166c09c82eb028e22545778b09113a218c4a5889b157e2c7c08e8a31148628ec56c866f149a05044f0839504a904763708a5b003216dc52b86f111262cdc2cd813905d6051c6888517112a2bbc584889d10c6252c44d8abf049e28e456c843f023a2a72127c6e114b600642db8a570de2224c59b859b02720bac0a38d11112a2bbc584889d10c6252c44d8abf163e2e5420f824f04c71b94110c9df044226ea127c6e114b616dc09c801914ae0f4c127825f872a017412ac71f0e2d093e52387fd04432b6473b41478de2226c55f8beb112a2c7c50089e9140e281450186691b622e543488a9d08d62d4435c8dcb10460b1c5584139803216dc52b86e1027228cc4da89f71c36088452d81471c3508865258a450d220064504859b0b6e286442f829917ee073c0398147828e29420f0c43f08820c7469a820f0bbe206c0928e511931073e3488bf7087e11044ad88e3109621d428c8a9d15861b944e64073949628f43348a450d22256c4718b1f10fa38842ca866f0006015c3c388330fc6098403941398b6e1b8400c859b014a04e40e789e0829706fc0928a8304be052a0e7c147149906fe2208aef10be177c0708125150606fc0e7814b990e2a8424985ce827316dc09c89d70dc204e40a581b38c56277a0a5c1390dc200642db89d50b36295c37888951136224c44e8aef157e2cdc4318b090a2e252c2cd8b371a22277c54e8441087e2b0c37289ba827300642cd85b70dc2029409c862b029504e600c859b0b6e1b840528139028e286a09cc0190b6e1b842cd8139014906c64f98a9d088210fc56186e5137904e600c85b714ae) (ReplayFast.packedGroup 6 0x1cc4eb405d80ba01cc3718a1a80bb1b94371801d0516073c52f808b00e61b8402e825b057214cc37a889b157e225459082991286242c4d489eb142e2e8c31588510a1203dc0fd8a1281ef18ac29986f5112a2c7c33487cf1af203dc2e38c9c85731b8c508425b8dc201cc3718a1481170064621807380e6022c52840cf9086260204bcc650c260c3a045c08b00e62792045c5130dc200640398a57010600741e9825b0116048c06782ab056a180c60684ab012d0ad63438679026214d2155c0830abe15740988c0d08f9033e0678a470c4e28fa067c01d0bce27e452386f111262cdc44d8abf15b238b444a8aef16122c7c1e9801d0d4e01fc08c86e50d662a1c14c895f146a273c51f81b10ece2a0c3c5883b053626dc14e8567190e157463480cf13390a763788895163e28fc337895f15de2c2444e886309f6029c27185d7031a066c0ce8b81130231a44ce835918c50a6e3378595011a2a82140c6f1112a2bbc5848d7517020a0413e8706811701cc370808b148e18ac52641b5945e18ac518408b8032007403986e104b6022c2f6851314ae0a643918a47149a1bc44498b3711362afc56c869117a634340da426384f6040a0dac6f111262cdc680889515de2c2444d8abf17d6023c13d81b50a31022e2898a570532296c523872301160f8452686f1112a2bbc584889b157e1a4454e80a5147d022e1e987530e5a1a3c15a837506fe27e42898a5705321ff4378889b157e185430b8893166e2b64680889515de2c2444f8349065206c462a8bc1011601c454181030f9a293412f8a3e84b701cc109c019141507f654481ef00d506c62cf8d8e82830ca45354073803a1b8402e80730362050471289d282831b840d8801d00ba278400c851314ae1b840fe81b1003a017452d80731c361bc44498b371a0222545778b0911362afc5f5829913b6277c56c869117a62a740478d0d014a09ec28c86e5028106c600e86e100ba01cc0fe85130032295c14c828b039e27cc4f7893b120623144fb89f504262f1431586910bda226c4498beb157e2cdc56c8bd31a1a06c4110c27b1a21084e2898a5714b6049a0e7c38f0441049e378889b11262afc59b809315b21c8c3788893166e340444a8aef16122a4c44d8abf17d61a4454e8d0d011e029413d85190dca0c4c4e3830919290296378889b17d6023c44a8aef163e36c4334866f03761ae4116827705962a7c3f3808d0f820772049c6f111262cdc680889515de2c2458f8953147226c412d80f480bb1a9c091805c80e701cc4f086e100e6024c4ed89df0032144c52b86e103fa386c53a8893166e340444a8aef1612226c55f8beb0c5617b414c89370d222b64686827b0149024e03989e103fa00642898a570dc201cc70d8a5b0de2226c55f8893166e0f844ef8ad91a0222545f58b1f05321a4454e808f13b6024c17581270b3e01c43e687d713ba23fc3348dcb1ab624d410941278de2226c5f58691011e2afc5e9843f112a2bbc5848893166e029613185188127144c52b8a5b0de2226c5f58691011e2afc4498b3715b2340444a8aef16120a64052859f1506277443f89a280e70f840fe86e10032144c52b8299003a024c519828b136a049c5228a4b0d22256c49088e314b628f433480730b3e1674541887f110e323435b86b9058e06844368bbf15ea2202039ca5b148a292c3488bf700e6073a145c395044101ce5778a5b177e01ca141c2830c5618bc0fd89988507290c31b81fb132d09ee2cf87671506208c7288e170b8e09ec6434093812600741f08127824e1c74435412790d60f4c04183db04421c3c1cc870d072e131c73d87dd0c1201ec0e08b8903ca0a6a049c1fd07a60f8428986e10032295c14c8a5b024e1a3c15a8d8b01261b9413fc3e114be1bc444d8abf112a2c7c5778b0911262cdc680825b0c2e185456c8b210e46167c13f8957050509fe2cf83e114be1bc44498b371a0222545778b0911362fac58f808f00e22a0c3e6827f138e32fc4d0427f8de2226c5f5808f0a2a2afc4498b371a0222545778b091526376c62a825f03c226ba12fc6f1113e0d2444d8beb112a2bbc58f8db1197e09fc0ee425b92a628e4337825a824f1bc44498b371a0222545778b09113e0d2444d8abf17d62c8458f83d307c20a64041801d00321b9439683db04420dfc3878c01072a0e641cb855f098e123452f87dd024e022c03d81b90126096c391859f04be0a0e4e58a3b136609b60468b7884bf0a645e98a9d0a2a04940ff8789057a0afc592425b945e28e44d8859f0b3a16540468aa28127144c04941fd8a261b8400c8a57053228245008a0503fa27a45b08e2514d20474503405d8e62017415786cf085a2e6a0fec01903fa2752127c8131b4d07f614c80190dc22814504851314ae00741e9805d14d207f40a542218f7e1f1c55341fd80320f4c02e8a070d221bc444d8abf0c2e0064372872903f7194c195861e829728145038691141229a41f08a01120e24fc2898a5714061bc40a38db10cd2226c4498d3703a60e445f58abf1526147a081c43f0882038e561851880bb1a9c398872c803b0074018c019031500762de85bb00ba1e3402e85bb0b7a1b8402f89651106040c00c85bb0b7a22842db8d330a4e004c3be80110fbe07ec018859b1a26052c00e8801198e0c8c37a8893166e344400c88a10a4e))) (q (q (ReplayFast.packedGroup 6 0x6c444a8aef1612227c1a4889d10c62a4c44d8abf1642023404b866301ee083c18488db193d03de5778b090c3614540df40f59182290a047c019140e23044ea408988820b3a008c6e10032295c00889d700c727540d9828b13b6277c4dd805f8de2226c5f58691011e224c59b8abf15b2343454e889515de2c240d8821115862a0c68887c104f619a46d8887f1269004635986e10032295c02e801d002223344a1890b13fa28444e089eb17462854194862b178a225444d889d033e2c7c5f58abf1632263c54e81ff042200e403184b300be26a41ca808903e2003c17e80a706b225cc0ce80ff01b22a0c6438afa811318ac5e986b31426378c3348db1083e24d4221806d8f961f3202fc9eb0d662e8c50a862b142200644fe8bc511362fac01c8abf18aa067c4c7889516420ca44858943119a017400e850901ee327c02f8a1280c70b4c699405f803227f45e2889f06922274431889315260ca40b28195076a1864699829f057e03640b889730ba2159c32981f9156a07941fa4039858e33b2008c6b30dc2006452b8011072a00e452d862b0c6e29a40da8a6713e627244cb879b03e2227400782fd1632029c1ac8a5912f500e600883950dc2006452b80630bda299c37c8acf1136224c44e8beb157e2cdc58c808905161c8c01c89f3127626f43488d0d153a2b64108827b04d100e61ca8a6700322b3c37c889511362afc4498b37113a2c640448723113e0d245f58aef0bda0bac02f86911a1a2b64047803903c235dc07a806d1c4e096c09340f58df22254577889f069235dc44d8beb011e2274431827b015a065409940ad99a20fbc1638c6c80bf0e545338019159e1be444a889b157e224c59b889d16320224391889f06922fac57782eb00ba00744a989c900be06c425980ad01ea35dc093866b0cda1d840d083ea81eb0e541d8814b161a04fc0cd8d75026e25240f88de4815b1be44498b370362254c44f83491526226c3b6889515de0e54175869515061e3c403877901160ec46bb80ad1b522c4c1c38033058502b64cb81f105fa2abc1ac897a81172c340988b0716ca159c6ff8a5c81130e545008a0513d226fc54e872903e2022a031c01105d61acc370801914ae051c37887230516225444d8aef157e2c2403189f3137a27c43488a9d04220292031c01905d61acc0a3839500c612cc044832914c236b46e389c681131bc444a8aef1612224c59b889b157e2fac58f86b30e460bac0448691153a00e46d689c70ede05d423f86b91b960b1c4a040398d22023c54e8d0d17a606c46ed8c550422040c541803904f50226378889515de2c244498b370e460e544a989c9147206c46d880f503920ec41d9800f161a2a0c0538151026e2bec6f28c8703ae265a031c6f1112a2bbc5848893166e226c55f8beb0e46017400e805f05a61a445e98a9d15b2344c4bc808f02060ca45e08c55042203d466080398f82097a008c6e10032295c00e8a5f0dea225444d889315de2fac55f8b37007217b40318b09006a1c8c00889f3127626f431586911a1a2a7456c821115860882008c6e1003a00e402e80110c5618dc4cb809300bf0b4c02f40118dc2297c00e801914ae1bd444d8abf11262a4c01c80630e462cdc01a889515de2c242f68beb00ba0044259811f011e02b404489b113422f4c6868a9d0422098a044c6f5112a2bbc44f83491aee226c5f5808f09662c244498b37157e2c8409c89c91a1a07ec093866b0cda068434c8089193907ee37a889515de227c1a48d7709662c2444e886311262cdc036859f032a38bc6888cd107de159c06f82c7156a33240dc83f4827335dc0478b090362049c46d866b0342015c35e83ef0112208c2e584f904723942056c08f161207840d8814b0ad62efc6bd89b1015a343409c41e1811e27246868a9d054a09ec688816f0409052e0478b0903620ecc099ca83024e19ac6374127811e2c2435c86b70926068208fc01d00ba006452b86e114be1bd444a8aef11362fac55f889315262cdc01c85ed00c600d4391801116122c8435986910d2a22bc4e485df011a197c08f8093132d047e04381328127194c1958ab50abe17fc0988b0680232c241698d130026004400a805f198e1f7c3488bd31a1a2a7456c821103c1018e00c8a05137e376c0fd898c8073006452b8a5f0dea226c55f86b30dc2296c0a5806313e6049c01c89bc80c7006452f86f511262cdc01a8723159e2a4c44d8abf17d622545778b1f00ba007403184b30572024c047811f1472271c4d78bd31a1a2a741d981e19586078208fca5f0dea226c5f586b30cd21ae4160827f023d024e154869101250ae637a889f0692224c549889b157e38dc07a8a3914e2271a07ac6f5113e0d2471b889515de35dc58f8db10cde0ae43c9806d0b3e03d4636406380c60b4e09a83d50a6a15fc2af40639a2625e402f8cc703621654348808d00c5052e3598a5b140a27a44df814b00731a447044035807200d428d890a85a31e2c48980e111850b3e2ce851685731bd444f83491b621e4c44a8b1f0c6219a42fc866f1c6e224c59b889b17d62bbc6bb806315421a543ca8a8280c719a43e780630d710a2e01c803518ca242a12dc66b0cda1d820e7c0a7001d022e00782fd014e0d6452c897080e701cc5258501147501ce47e8d0f1335017636c805d00e6304202ec6e300ba) (ReplayFast.packedGroup 6 0x226c449801d163e2afc5498b370882062404e86530556159c2bb8e2308321c9204eca47149a0ca4315892512be28fc536866f012f138469a8834811f29dc73040118db2004202ec67b0da100d620c84fe803b2b9c37840118dc6004452886e5003a00444f2401d8022286c00c8a57002200d43708a0b0782017400e8925146a291c0478a4d0e761cb4352878d026a14d41f884850ac9023e315808e80c71e0c5c0875d05a20384694403580222944372801113ca004450d8011139e006452b801100c61b845268123042627e404e8a4d06521e6c4498b37006a2a4c00e895f146a291c05680f50c5e267404b83b10232159c55a83f5037203dc1088ca3062226dc06e80ce81ef0ca43cd8893166e00d44af8a35023218bc4ce81b1011222545778b09113e0d2444e8b19152621f454180f70f861f14643883709fa102c5f7811d108619944db860f19450466194879b11262a4c57d80f704220c2a07bc3290f362254577889f069235dc4498b37036202245848a9316422a0c3cf8961155e001400380b711b632aa04bca87012d03d6194879b11262cdc51a81b10112257c01a889515de2c2444f8349113a2c6444d8abf10fa007470c8a830f861f1407a83b1023220dc6bd83f90ace321c2058ab507ea2fbc0dc811d0cca03dc4db8a951086267208ec27104ea0faa08cc3290f362254577889f069235dc4498b37011206c444d8abf1c322a0c3cf8b091526258455780051a1a03dc05b40f5856a180c20c8be70ace321c1378e7a815b017400e878d0ed204d41ea837d06ee157c0e18161151102764fc89cf06521e6c4498b37006a22545778b09113e0d2444d8abf163e291c00e895f146a28fc04481b10c4e19bc70c8a830f160a6c14089b7013a02b41d88d7707d631b413b86710e0d02b60408835147e189c4af8119053a159c643855f0aba09bc052c1310941027602e801d0f1a1da409a801b07e1025e15a85fe80c700640088a570dc2085c04b80631435025e0088a1b0032295c00886e11416291c1458723011f017c4e740118022023c04b8b6113c1025e008808f13ae006452b86e100221b9471286b314b6023c70d83e113be1bc444d8abf1c5a225457786b30d222a744ed80931612017c6d689c702ea0292049c6f111362afc4df8e190239023e39a83c1071e1c545478aa7127100463728010811730d42b38aa70e161d5470b40118022386c04588c11495022e0088e1b139a27dc02e801d011e022c18d8a6f064e0c944da897f13360e546f380bb05fa07b40f18aa707e9022e00e805d0dc2004400c8e1b0d66023c2598a19148a27344fb8a3312b624844718a5701161eac3fd884b10ea221c0d88ddb1336024c4da8395015a0e543488bd31c323154686809d024a04fc04c8de5192a312c42b4093948a376c4cd8a33003228240d8801d00ba1acc04784b313ee256c49088e3012e211c3fb85090126027634880391c3231645418cd90d6d025e25986b3003a025c049c09314b5025e5df81b10d22052c07a408b89661acc00c8e1b148a27dc50c8a3314ae2c7c5778097136a0e5404e884f10a6213455f87b1069221846ed899b011602b652d81f1001e0bf4053835914b225fa045c9f700322824519892111c6022c70c859f032a0ed464980ac813b26d41ca86b3003229144fb8a330362022c3168a5b133607c400782fd014e0d644bf8d2701ba2964586851b0f520ec4308824a811726d434889f700322824519895b1242238c04587ff17d62afc01c8e191a1a1e3c541881f190e027472884f8811726d44fb8019141228cc4ad892111c6027451e808b076203d409f856b160e13ec5b280a7154e07cc00740f58d2232541858005000e34341088cab10ee222401c408b8032022c504409d872a1a444ad892111c619a443985f31336072400782fd014e0d6427d897f0ad606741808889024d025e3598e1b148a007404b862d01ea296a04bcaef0966291434889f7143200645048a3312b624844718a57012e213c4298beb157e200c01c8bd31c3231542ef812516162a0a04bca19003228245778a5714662efc2598a451c3627dc490801d0362025c04e80f58126266a04ec2091bb62b045df8691153a328c43b88890295025e58f86b312b6238c51e8e210c5219bc07080af0eca05f404e408f85a61fca008c011011e285c46089d6811f0044370801914ae025c4dd801d025a023c4ed89df01ea1e6c44a889b11262c7c5778b21157e2cdc58480350362278440089371346047c4e9850916f2277208fc7311b25025e00880971182272a04bc011012e03d652f8329100227d204bc05d0dc2004407a801914ae023c391879b11262cdc01a8097118200741418a5a812f1e6c4498b37011206c444a8aef1612226c55f8b1f1c32025c4fa893b100214ac54189a5053627c204bc79b11262cdc04481b1112a2bbc584889f1526226c55f8019012e185c6868bc111822bbc4ab899915062b0c55e87b5061a02641d8811f13660e546c58b0d189608c208fc08d02561e2204bc8c112ae03dc4d9839512ae03dc4d9879b11262cdc04481b1112a2bbc584889d10c62a4c44d8abf113e025c331866101ba25f408f82090c262b0c4cc879906b2107c17e81f11475047e07080dd0f161e74584861b087e14540928c930f2e02dc71d814c81ef1e6c4498b370112)) (q (ReplayFast.packedGroup 6 0x17c4cf81ff143a2ba42dc85b505aa3292045c011146e28345e48893166e341c1cf859b0c761b9c50e808b1ce61c6c1aa8cf1160d03d6008896305d61a443498695149218ec3738a1d0116095438d813f160d038e2cd83e1002224a451b8a0d1a0e383c4dc8e11112a226c449889d10fa2afc5498b3710c603d400c85211492067c30b8e1900be267c0ff8a1d0b7216d465282d50266173c2e884dd16ea038a099c0110ace279c1de8def057a199c583825d026236dc33240198022341c2cd863b0dce244450e87370a2e10e431081ff06160ec44f3838f07c60dd41bb8225038a170c09b88790031048e0d88a1c81c7038c04880b502862b1207acb371526258c494868f0d221a4c34a8a490c761b9c50e81b10a2e1e1421c880b0c4207fc1db830a81c705a40b3830c806f004452a808d0b36038c07a8011149229d44498b37006d03d62928cde806f00dc29d8cde806f004450e803719bd038e008808d006203d470789b91b4a038c2928afc81eb15ec1cf89890e3630b46698b070c020c0c0988e3881c718ec219860715722392046c01114a6004452a80310022048c0468a4f0022290407183e114b60044524892913a228dc5068d070d22067c3348bc9003a017c6d887cf112a226c26e8b1f17d605d470186b9083e09dc1658c330885038e0088a4f0af6296c2cd80111492274452080f50d22258c4758a1d198a29d40e8889b1126110421f8abf166e038c30b41238022293c018811f0aea1d2459585c5002223ac4948963148228346838e0f137237a433486311ada36c417b889507862bbc6ba8ac4823f1d242ba8e58811b00c4008811f149e004409180110dce166c52b86f1112a224c44e8b1f15de2cdc431894b14ae24a44e88a41146e283450e8e031b62146473981c901c202344dc8d2d13cd023604683c6823f047c093c011149d047e008811f024718c4520411f8af6166c00889d11482033c07ac0f51c1e0cbc08ccdaf130503d62bd8cb10832338a067c011198a1bc444a8b1f172a106425e8a1d11262cdc66280378a9a39ca018c01114a600445278031002200dc52a8011019e18ac52440cf819e16942e28011149223ac494896313a227ec50e8691015a0f6467a889b1126341c55f8a93166e03d2067c0110ea221ac4f340318022294c01b8011149e295400880310b4a1bb2018c0110062274452d8011019e144c2cd801114922834475896313f6290451b8df31a0e2f14348801d0f9e108420f889b113a13745f58863088600e46498d68819f295c5248a0d125228dc02f8a1c806f0044527801114aa004401b89e6812f18f44214037819e0464008886b0ea2176c2ee85d90b8a16942d385ab006e025c529862314be18dc2cd80111a0e28744cf86f511262cdc28b8e730872222a04bc01114a6033c52f86f311262cdc549889b17d622545908aef0bda166c0088a0d11d6258c4e889fb1a0e28744dc85df0a12025c335866d00ae151c4118e170472109204bc0111252047c04b8126823f166c28b84390022329414c89631252183434787950f1e20a4222863b080e1884111875e823300446e8857b0ea2176c6bf8805086a334c2fd813111a5033e0088a4f002229540088a410266048c0088a410022294c08c811f0aea16ac2d385a50b8a166c0088a0d11d624a44b189d113f637cc6838a1d07b210646d8889303922cdc7388e73019e26e4007839516ca02ec69e885b0ab62f62067c3d9112a2c841948669019d047e08f81238022279a08fc0110ea2166c5758667023e1c5c1ca8122826718c452941238ea21c5c1bf8df91482294c52f8a7d0ede225444e8b2110c6252c506892913720f0c178411f8aae2a9c0258d4a823300444f38119002229542b8811f1bfa204438b84bd11ca30042a48a8d19a9047e2d585a70ae200446bf85db185a334c6858d9d085210bc60085910e360a2414983751ce2264a08ec37f1ba504660088a55006300443a8814e802300c400840f7864e25fa06dc28f052a100204ec1f30c090046008809d14a102964c5834112dd025e6d98c1f0d6d006632985fe80231b8c04e89e5012e046404e86e1002216a400c812301b61e3427586a50daa1b3414785770aba02942af40db802216a406d40198dc2291c00c8a0b145a00442d48a4d01ee29d41e086af112a1cb4543878d15de13442ae85670ae615dc27c838d08320dd413384d48233004439c873d0e661b8437180f7949a291c348862b0032091c44d8abf13f2224c59b8a93143628b400e892511ce257c00885c50ffa03d630b843f088238640818961076a168206dc13501b615dc2af40cf8a120bda04bc09713ca027654c8010812f027400885a907a61b8439686e30dca1a9c0678df714a208ac00886e1148e273c50d86a7149a249400c8a0b0d1e0a642e28a2d0c5629d400e88951136110458f8beb01ea1fd404b8a3f0d8a29b435c83e10cde09dc27082cb0fa220ea07ac0110b52020c1ed895900f616642158724819f1ee4008409d8dc60272056c61515ca0f6204ec6e500221ccc52880110e6602744f240978a521bc444a8aef169e224c59b8a9311362afc58f895f148e27e45268a3f14da2b1c56c83290cde062404b409d80221ccc50d80190022171439c873d0e661b8450585290b52257c47389cf148e27e45268df70c562a041948691112a) (ReplayFast.packedGroup 6 0xd7c024825900820e7c00980bb0226314402d8075014503ae1cf84a709521c6a065c39f012e004c2a6855106be0b8432c8b61163a315c68284a70b25028e2138015088e051a03ac23f00ea08a204bc03d06be030c0d38c6280eb0f143d34041945200fe0088a5480770d7c024890900d60d7c02482e109de1ab42398427007d004e01e835f009204845ab80f9038e031c05d81a3007601d405180130196010404b8a2907ca034c07540978082028c01e81c7034601241af8121018e191c04b814d002a1dfa075cd9108ea103c252890900d5010601e81c700920d7c09080bb16ae03e4063803b00ea028c0d1801301960104225841514520f94069855d105a3642065c52308922192051c075007a33ec075804906be00f409080bb018e029c07c8b57019600441f280d314ae028c07682db00d6139423c84190862294c52d83f9141903b6075803d00922d5c1af8121018e0f9406980bb01f2096472f81c1007e07b42238dc100d503ae07c80490c8e113c23b84e500d6033e0f682db1cbd032e01d8a2881470d7c02482e109d2096472f84770382111c01f40758076012403a84c90c8e059203ac03d038e068c024835f024202ec5ab809300262eec024835f007a071c0d1801316ae03e403a80a28027078c1b98012814700ec024835f007a048405d888c80eb024c00d801500ea1b9c37186dd0b82032c1568dc10ad900ee01e81c7034601241af81210176031c07c8b57073e038c3f0803b019e028c03581ed1bc9033e2248447012716fc00885c2807701241af803d024202ec06380f901c61f840e381a316ae024c2258447002a01d401d801107ca1f7406581ed055900ee01e804906be048405d80c701f2038c3f081c70346111c00a803b07920ef44f3403b80920d7c01e81210176031c07c80e30fc2071c0d18447002a0b541cf803b0e6a05dc078409380920d7c01e81210176031c07c80e30fc20e7c5ab8523014601ac0f68e691a5a0b6c6408e5f0c8e08a4158812d0cb20a5c0248229010639b45dc80a707c2397c31186530cb6295c04983f9144d028e213847508e219642728e6d094e1c6a01ec35f0092043408f80cf0cb6034c05184b901da03e40b4839f01c600f422482fd03da01ac21380eb08e1041e257859281f30d7c06181a70f5d03ae2308417093a131424540a386be033c05180eb01f2049c061810702d20e7c7148249062e0fea0b4c11f019e059632d80d31451049e051811f019e196c0698343145103e608680f88147043405180f9818e143455d84ab11e9028e08f80cf0cb6034c086835f0092028c6ca810701df2d5451440e9974e3442069c0110195028e067865b0ca6028c32c8623023e0434069835f0092020403f80e9030a068c0c387af014e030c077843908ae116c229841501f2049c2f48a0d14a6319450e4127824e05941218b0d07cd059652b85670c4604b41f3839f09f60ffc5778735112a1bc45294127835604b44ff40f9830a053c05184b10d0a3734078cb0d13cd024e52b89fd141228145038093140103be0c2814f01de027c2138471094e12a424e8e5714520e7c38d40ef830a053c0c386530cb2006c07180ef01e211c440984a71cae28a2078c01b16e213cc72b80e3145103be276847109e6178a071c1e3073e3792067c11f021a0d7c02480cf010203c407781a31b1a065c071801b0f01038e086835f019e068c3d780c301e2047c0778049010236440bf8185055a07b417d806b094e12a41bb8918819f033c08f810d06be012406380bb0186041c071809f024e11d42238449116e03e416a821c81c7006c0f18b9f169a004c071844d0efd049e04f8427197601ac16d8126823f04341af80490c8e05340b288b7089e047c05d86e90dce03e20b2c64706be01246dd810d01d206140d180790f5e112c061847708ea12940a7ccbb116a01aa0a6c21f05aa09620a5c44f028f1394239414387122792086c10d019d04e60088a2882670d7c5aa412780b609641fd83150451016e041807f05aa096402d83fa823f0d7c02487af08ee11d40d384a501eb32ec406806a81c700f407c81e30432095a067c35f05fe0e245aa89e480bf062c515401f949e171452489d11252007c52987510c56033c02f8a0c819f21ac018401f93f606742e289d101ba144c5248327003e15ec2a58cd7097a33845208419085e029c3128c0101fe1c6c3d586671b89023617f8bbd01920a4c035408b8022276201bc7451a3d00c60088a55024e00640088031006e2742018c57b0aba2f1c2af80310022149425e8ce10832127c6658e7b1bc20a4c54783f7177a37a201bc019178e15ec2af855d0062047c008892912c6290451b86310cd235b46d888951136227458f8beb1632380c20c84bd11ca029c01b8db319c6153450e89830b3e0cbc06e88450202172c3e786bf0d2a08d46984037802229046b68895163e380c20c863100322f1c2bd855f0aba00c408f8ce3019d00c600887510af600442a286d319c2303424f8ccb02a202040418c0106e20d3200cc01114a6049c0468031002200644528a548033004452a8037011a00c400889d1011618dc3158623002229244cf801906a621c200cc0110dce28745068e0f0f36224c5498b370031022e00889d101c60e7c2cd8011125228dc5068d071792226c55f80f50116032c524819f0c2e)))) (q (q (q (ReplayFast.packedGroup 6 0x355200fc1a30c41005e0a9818b0a96054c0088a5513ce05a432889fb002e062c021850719c2106466980a70262051c00f89b9133e293c52083310cd207643198aed0be1051e21a8b071805010e32a80428277162457c408b96de16145c3812080bf022c4f340438e7e010c5d289e70e7e010c5d2808a8087052c58e815f0cfe2e4c0a3804b0cfa010c02f813b03120bfc0b0801b008e1c0421b8a8480bf052c0a386d9163a05540258667003e017a021c14b0cfe2e4c0a38b1d0e7e010c0a586dd028e1b6436d8b1d02be0554025866709d2007c02f813b03120bfc00d80470e02114c23a405f8db21b7c36d89e706ee0ec402f89b882c30d6c17f40438db2012c279845f00361c2409d804282971cfc389814b0afe054e36c8a2a82971cfc389871502c201ac37f828d0dae13c439f86d90296164c2a580430e11052e36d873f02a60f920a3c6770c921cfc0a340a1872a003c1bd80a102a2052a10ec1ad0e9a10120e8c4af0096074210dc9910022267a10cc1ad0aa217aa083c717020e1c520f0c3a703c1085e4d580111371084e0618cc2840b084c1d283a7160e0812109c73303f107ee06181fa840b2e3446341fb868e0bfa0fcc7150e2e1a0c5c6409d8d0602720f1c4d7012506261ae8cf082af0ffc20282af05c903ae31286971c6a1ada03ec08100f9017e5208a4913a2267c18f805e811b19640c4405f97962cec556405b818a0584285401f8cb602344dc81f900be283436e86df0a9639d439f874300b61b6c00f804902ae02040f183670a0d007e02f8a0d0a96196c36d808d137239d43a1873f0dbe1b7450e81f9146e260c2978a2b003e279a02dc08d1372017c50686df13a2196c2a58e750e8627ec36e8a1d03f228dc1b2898313ce28ac25e8ce1085e029c666805b076203aa02fc4f500bd07e63a0854f1ce9028e31286290cea028a0c0c37b06ea06041ee41e385d236420f0cc2f0e2907461bb8a8f02aa01aa05fc0bf00f107162198226836706cc51041bf877e0dd20dac3bf025906ce3188a2483630d4c0d884ad094612bc58a81b3073e06d417e41b9944236c451241b3836212b42578b1515e20d4c0d9821b03c61a1432082e104a506ce0d884ad094606ca0dac1e303672f6403c41b186a62edc65d80e2835712b428741a38d461a8409641978cba0ba423c418983f209120c3c0c70a9204820c2cb2d157505fe1a28e6717262d920bec653108505de2c28716829f14b42e8407580ea2c1c2c583990e2d051e389860309562d0a047c4ad0a0d023600b89e680fb020c1ee407b872a0dec208806500d20a242c98b64802f005c3978a2b00f6062c0b48ab51b3a30b458a407b80f6062c00b872f145501ee03e8b65002e0e5403d8b070d020324046800f0e0a1804288407b811e01f45b280170e7e152c344801700f612b425484bd028e011c0a7870308f10336283850b095a1642047c07d16ca005c1ca80690dfa023203ec01700f60e54385816911ba01f45c9828504d501f604781c3050a01f40af86fd05fd01f6066806b05fe232c25587030c05005e1ca8717002e01f40b4c57b0315005e1ca87150e2e12bc0a18017027601ac69e80a115e504ee032815f119501f61ca87150e2e12bc0a188dd05122e4c035808f02be070c465407b872a0d7468182fd05fe062c06180bb02960a14035807b0e2a12bc38b407b872a0d7417f80bb05fa340c0c580c30296070c14287430e5e1b7c554813b05660f741bb407980fa01ec03c812c82970e540a54165838631820a7c39505fa0bfc470853f0192052e6038d8a828f0e541ad8c251c860bfc06080c91a7a04ec03f818116ed050e1ca87150e2e2c1c341815514ee07ac2084133874a1c52096cca5002231aa093cc910b0a0a5446341218b0a142a08fc6770a8104662a2858514c503a6074879a82270ca464d410d816213ea07cc0a7018e13ec50640f5928e00444b140f193a200444e140ed91f6283a075cc0106ed038e721806a819f27445248209061d032e2048442814717cc35c8dcb04ee08b46a44097946e14e408c8cc480eb1c5438983971719016e355852f175a296202ccc5b09f900f627e8a0c8077112c2158472802b01ac5838c3680270d7c024803d012e0054323814d1b76016c035801305c20e8472f807500b2068c08d80bb0076112c628407589de052c35084ad0da1004e03a814306be004c05d82fe802701d404b805b00d600541af80490c8e36ec051801308962232051c4271119004e03a801506be01243238dbb111a004c02480150c8e15342a88af1049e2f6203ac09700b601ac00a835f0092191c6dd80eb026602ec3f0844b084e11ca02dc0150c8e033a00ac097002615342a9835f009201041cf80cb00b6194c232845d002a03d403580bb022607b473480e3029e2b7c63d401586be2d541cf852506be044c00a82d507f60adc1de83c904a2072407640158176038c3f0811301a60e7c292835f002a028c17e8075039209241fd83bf01db294c1398a40814702ec071811300d20e7c1af813b102e09241fd839f06be0924202873508220f7a00ace2904920fec1e284810029016e020839f012e004c2a1854d0aa600f41af804900b60b6c16a806b026602ec08980e30fc2028c40b823f00ea1bb41e2831880eb1cd41e583fe80b701041af8b55012e397c0f6806b03c6) (ReplayFast.packedGroup 6 0x1fc04081610301008607a802119d601120ccc62b0d220a8a0c9c53b086623da0c7c2450a1e10d437f8302831707c417e4175871e24e40e88714819b0a2406640d1818e03440f68d20829f0e7c6274029805217420a2ca370a66283206fc06b0b062c5a06ac2d90e9a06b410e84030096357a032c06900ca165a04cc69b1781025600b899f066e294a048c01714a5015637f82fd06060c6c0538b3f0de9014e0c58a550b8a0c1c2b38053148200646f78b070262157a029ca4f0cd200c65298a4f0c621bc444a8b1f0bda29540508a37152217c40e48055012a014c04c89b9012200c4515409194a6293c31886f10142295444a8aef073e02444c1810d1419026652986310de22254577896312522d8c17584190c621bc444e8863146e2834515857b097a02a4671854d0b3628744c18199029d014e527813f00a610640e48a530c621bc44498b370bda23ac49485670b8e15ac5158a0d11ca12f40188ce30a9a26e46e18a1d15a6074c11c8099190502560288a53149e18c43788895163e17c420c8a9103922274431889b17d617b41f089631252094435b82a1012a159c0a2856b0baa28ac506859b097a00c44dc892f03b214f41658a1d0fca167c1104031873e313c01840958c621bc444d8beb0d6e09441508051112a2c7c54881c9113a218c57783e112c624a42eb85cf0332063c6d9898300e21fa4165809513720e7c048c35501f20c1202aca4f14a618c43788895163e2a440e485f1113a218c4498a9311362fac05083e1146e258c475892901be01542468497083a124464689870bae09446d9816b054202443c780710fd20b2c04a81cd068208b44dc875d1902274406a830e81bf294c52786310de2225458f85f108322a4444e8b1911262cdc44d8beb15de295405083e1146e258c4758929036207640ed899f048e2e043c184db09ba20943bc80450326283420f83c3078e13ec2e385cd01be287422181751492191c22884730092260c19c810482eb2afc5e940df8a2e146406f844502ea32820c9c8eb12c61e0c40f841909ea108c11880a70326260c2a684bd1455064e31886f1113a2c644498b3711360ce40c9423191ca28aa0c9c8eb125204140c985cb18b208e40ba824e8363293c52986310de2225458f8a91039217c44498b3711362afc52a80a113720e7c1188c4f13a206c4204874f05fa260c1a989150dce2e1450e41b18c621bc444d8beb09ea18c44b188eb110a0e7c137827703ae2e4c35c899f0e3606c4099423194aa26e4050839f149e294c31886f1112a2c7c54881c90462075c4cf835305f908c631886f1112a2c7c2f88a0d083e26e4548896311d61e0c3bc839f141a094c0e486310de2227458c889b17d6225457783e1146e258c47584fb04aa096c4cf8247008a004c56f85cd130608c44e8425b873e283444a8aef04a613ec2b3871b0392258c494802504b6260c696805e84b728ac2b381c9113a2c644498a9301f60d046938563094632044e880d50ead0956007805e84a707244b18929014e0c141a98355133e355c4c142518de22b8435f40a1814229520f0c0c9160d06362228c730845042e26e8693031902864f3875114a60284520886b145502864fd8a4f0bda18c412889b9072a078438a8717095e01ac14982e705122ef40508d8b06f60c6c6fe83b10de632c4693889f02160d641a482ba84a319a4318896312520cd43798cb10ede225420c8b211456042c17880a711ca0f0c506410b86fe042c506857b0e2d092605e850c832f0a440ae806a82c30dd41e783cd0259056e50e8011141d016658f8aef00b217d2099c6911491042e00884210cd20f844b18929021626e472a8381070609443b7847b078e0924129410b802217b427a84190c621acc1f086ef06fe279c0ad85670aea2a9c2bf8a370ea204cc5e48af3195e2f441448895014e0dec5778d7b0aae349c50e8ac906b2045408586e702c2065a128c011084219a44b1892907020e0c19a8a7d0ede225417683c715de0944129ca370a6632742b3815a84a300444b188eb0b8a15d472e85471af628720adc011084218c435983e10dde0dfc4b188eb12521c5c3a885c502b6397450e8b230a5222546d88aef04fa35d43b085471c09056e2f686b306fe1c6c617801107c21bbc38b875109ea19a431889e708f6128c46a8ded04de0a4c12489b9177a003c1bd8d8b0636349c40b855b076229f41ac815b133d09262e286690c6200444b188eb07060cd45c085470ede1eec17682491692093e524824b8dce2872124c66914fa225443e86911bae06f433242478d6e1afc13b82a1153d09165c983a5172607cc1818b9303e6163c58385050c11010e1ac80428487186c1538614847f0d1c6814231865e04120b3c167099508a62e785d1092a2dfa113cd7b09f232d46a8422589fa24f40804223816a209a110c4c305421e2a10fc67503b62a420d1c0af05e5028e02a80a2812f025c529418d8c621f3a044c527011106262978a588183189431440378b0a00da03cc0c100f102e605c8078817b02f403c40bb817601e209bc13700f1026604c807882d30cec6ac4161889a150c291415f8022289a0adc89f0692226c5f582c918120fbc26d818d0bc504be097807882a714a459e879a829714a45f2879a828f0eec1c789390e2a12bc1ff83fd02b60a3c0354043818e)) (q (ReplayFast.packedGroup 6 0x227c1a48d77163e1714468821f049e052c1108db083f305d44f68017144e0cd401b81e5141e1e6c44a8b1f0d6612340fc8a21036619cc5d841f993b228a460081eb03f1070e0e18a2882df05bc0b98d10838707ac00b8a2702ea27b40e18329038a270a0e1ca290482070c5c6839713b1070e5148037002e289c0ba89ed03ca283c3cd8893166e226c55f8beb076214a4359805b0b8a2344515872d0386231c34781b30cce1b8437286b9017e288c4e182c10c2e18541da823a848328a438b8a2907622e3438a828906ea276211dc25b020508ce27b85b3049d07960f28a24844b0e5402f4215839206e207ac6e3141d00de4ff8037044a08542a28685185e03d40938a2a844b27fc08c8a28842b28a468a81f5918e28aa01bc9ff00b600dc51441eb8e6628aa02dc05b03cb27645d58a2880b7016c0e2c6e51455016e4e18a29002e289c0ba89ed065228ac51281c5141e166c468873303861b8451081b3144629f444d8893157e2cdc02d81e513fe054c0818a9c83cb32446098545011e048202dc175002e289c294853113fe016c4ba41c58b5e28aa0e1c07513b105d65158a2902ea017a0dbca23009606ca0dac4ed15f106961de81b4832f28843138a2282ab005c513862f0c6a288c0258a20808713b410c4013802615340218aba824b1cc433b8645174a12ac600411b876a055a016cd0d0c2e18540dd8125034a177c01640bf91262cdc44d8beb0f2a36cc60f82a2816f13f40a480b68173012c31d8a0d0dce27444c18a1d01ba26e4059801714a614dc0d7860d05062a4c59b86bb061e34a473988c30a3605cc09c87d5105211140038409042a089411983f880f30d7c05c811a809701e40e284330c76093459381551176323c02580bf0dc2005452a404b80be18ec4ae854d086601e45788b27049a055445d8c8f199a07145ec8dc3032e012c61484d106f21b840db419780f218ec21986070896070c120862082ab18ec0aa8b26809705740258c8e8153166c5158b2d015101e631d8b2700f2055633b86e114a901e6370863b12ba2c9c03c8b07086609345c9850f0d02153430380c9115a065c666837b13cd01e603c8154838736d4219863b164e00ec5ec84c51cd901e631d84330c0e07ac1268b27117608ec287847d17b201e20aac63b12ba1534219824d164e07d445d823b04ed041e0f2863d124d01c603883b880f72dbc5fe8bfa80a70e54083805314ee05540e1807a8287308c0088143072a1914083871100a629dc1ac853e814b259c0524001800a000413a421184220ecc185427584ea1092141c83d0fda31c2140c0f9107509fe27080571075097e2098602816b02bc05a825e84f710d46e9408f8b0a057414a808e849329046588a4e827b163c124858d172615ec600813d0d15084e19b827a82b7056c29682130022287a109c6ef1989010e02483590426010a13dc63503b22bda13cc34f0f5d020e041807f012509de569850e84eb015c41141818ca6163c0c041938ca6339c0c98181960e0602139c359101909c61cf8d6a843b0874695426d8c9632da135c3ef04f208c2134ca531482375c52442638a9a14420afc15f14a505d639a83c102e9097e0c280648453042403240f58b06023e047806a8103020407a8228844f03d40408226814703d4051425d810203d46a6410381ea040a031c08101ea018a12dc08101ea168212ac08101ea0bd2004c0810011094e04080f504d9068604080f50341094607a80810785093e07a8546848f03d41d74239810203d4260423181ea1d82012c08101ea0092116c08101ea0f1a110c0f50102381210ec0f5010234d203bc0f500ed049607a8124843703d469741ef81ea321a0f3c08101ea327a0edc08101ea106a0e8c08118b106c604080f5198106960408758831702043ae41858102244a0abc08101ea2a0a09cc08101ea1e3a084c0f501021e2a07cc08101ea1d9a078c08101ea1e12038c08101ea01c2077c0f50ec9035607a878680af03d402b40d381ea1e0a05dc0f51541019607a8b8080a70e546a28106806300c4520403f86a6062a00cc01903a200fc1aa8053003202ec0e8805f0712019205dc1ad0a860354667406580ca1cf452a406583a206b42a184b900260d5403281a4803302ec00c8a28817700fc00cc0ef06aa2d545b08053073e06c41aa86ef0186006417e81db01761c6c2ae82931bd902ee1cf83550a860bf400980c303b62d8400886ef154e079c05d84490dce148c0698995021211d43798419112a2c7c701401996c20062077c01300a612e4515839f06aa03e2029c01306aa014c00880ef01e20e7c0e880f98e6a08740838715034e055a078c13900a503be0088355018e03ba029ca2b00a606141cd874e80a728ac10d80f103621bbc52b801306aa28dc52a8b6103de2254577805f00a603e45aa421d8e8e0e74083421b94aa07463a481d083df07bc4c788e9142d07be3cd86f3131a18dc50341d1873e004c1aa81ad03a106c60d8832d138606c4196801113a1076e5838dde83a32dac38a8157880a0a3c0ab406580ca055a0d2c1ad06aa17940d282190b5a13b40968cbb182903562788dd901aa354a0d8c0130435061e2b38b6480b7152439981270b0a32440c3850700b62e741d441a58b620692040c081121d002e0f8800b0c15060665b81ef172502060088928808b) (ReplayFast.packedGroup 6 0x5d44f68335006e287c6588631113a218c44d8beb191a261c348815b0dce288a082ca29004226ac0aa889d10c622545908017144e05d44f68335006e287c1c1850905e227fc0538ce90a4a143207ac7bb105e0984205866480a7014c0028a21002e289c318817513da28a401089ab02aa226c5f586691b66026c44a8b1f1522074c19a8cb1043e21f40ab87c30f8a0984247866501571a44076409b8d2a2ada029ca29004226ac0aa8893152605d44f6817102e61b941ab89c2800b28a401089ab02aa227c1a48893166e226c55f889516422bbc0ba89ed002e289c01b8a1f13b20cd446886e1144600144c880870c5e081c0298a2500f62f7408f89ff0dc60dfc2b38533177e283c1778cb5011205e40e581da80a728a401089ab02aa226c55f8ddb015500163708a2300a628a401089ab02aa2254590817513da005c51389d9066a026c512862b0009026e5ee81250c9a0dfc624860a800b08ac3708a2300a628a401089ab02aa226c55f8beb112a2c845778017144e05d44f68335006e287c4688bd30d222a7401c809b13fe03d4002866b09be0662002c533177e17b419a800500ca034c3e4818503be102417780ff99e613e207ac20f01571b944e1409b80a628a40ba89ed002e289c01089ab13b20cd404d871b06fe09ec600409b830228a2029ca29004226ac0aa889b157e2fac44a887d002e289c0ba89ed066a00dc50f88d10cce2c1c33b813f144a18ac5e98691032e066454e803909be01943dd882f037a10343324021945205d44f68037143e005c513809b13fe008451580ab13220cf464d889b0eda014c51282c9038a18dc4e1805f001e072411b820901db1b8451140539456026c51480370e62308c029805e815728ac0108017144e00dc50f809b13fe14cc51489d9001e07240f881b90e62014c5fd40219456029c00b8a27006e287c04d89ff0a6628a40ba89ed0156159c2b4856b0dca270c1948113112a227444f8b1f16320d2407a8a2101fe199c11287170e62289454881c901da0bf4115835912ea06740828763004103fe0538a290156159c5b289d881eb070c583868102a2017c72d8721161903b600b8a27013627fc0ba89ed006e287c37289c30226227c1a4889d1632226c3b68329014e02ac2b385331452264407680ff0e2e0bf407a87310392030c5128975184e18dc0b4819d0fdd03fe1128a2881eb005c5138037143e026c4ff853314521c6c17e8b07163a0852076c991002e289c04d89ff02ea27b401b8a1f0dca270c089889f0692224c549889b17d60ca405380ab0ad6159c2998a2911a20be41b6871b0e2e030c3338731160e28940d981b914420b246048d6f03ae18640e840ab802e289c01b8a1f013627fc2998a2902ea27b457d84fb067e2bbc4ba88950dc2050c37880ab1445026e00b8a27006e287c0ba89ed0136031c4ba8539067e1bd444e8b1901fe28ac37186e501d9026e5158a29013609145108b93002e289c0ba8c41144a017c334800f0dca07240f683d10edd026e51580f5002e289c01b8a1f02ea27b4296809b018e25d419f86f5113a2c6407f81c511f5026e01b8a1f002e289c2968a290a1e10640c7809b03872d9402f409b9442005c51386670386026c0d98ab2838728a46208a2a831f143c0c784350c0238c20dbc0bb1b41065e3158697128902062e78517096a02020aac017144e05d44f68335006e287c64d8b530de627fc507815513221b9c0c9819681c71bfc0fd80e2832312dc06c40b781a609743d080b682f306540b783ec828700dc398814313b10476014803307d208f207fc17513da00dc50f8017144e029c06389750a7205e207ec11d0e3500160028003066a14cc2848c9d19e6095203dc73100f503c60e4826c81b3168c0788858817f1cd46cf40ab8c56289204dc017144e28943788a75036d00de01b86e31455016e0c880d901fd00de0f589ab145200dc0fc8a20806f016c00b8a27006e283c29481e50c621bc444a8b1f0cdd016e00b8a27006e283c51481eb135614a40ba89ed03ca1acc10281b30de2225457780ab067a264419f897504820ca44e1809b0cce2c7c510805b0be6072456f8c890aa21c3425485e08157026c3338017144e00dc507852902ea27b40f286b3040a06cc378889f069222545778b1f144207ac4d581c30b8a23446bb80bf132202ac2f981c90f26093c5d48d7a817f005c5138037141e14a40ba89ed03ca1acc10281b30de2026c33380bf113e0d240e1889515de35dc44d8beb163e28842e288d1181217cc3c9827e8157005c5138037141e14a40f286b3040a06cc37881c311262a4c0f589ab068a0d644e18aaf12e9026e1268017144e00dc507852902ea27b40f286b3040a06cc378889f0692224c59b889b0eda22545778a2103d628a40e185c511a235dc0fa8567171a052c6bd826f083e02ec06987bd0f4209cc4c882c907de026c05580fd004a08f2139c89515de00dc00b8a27141e159c6bd80a7145207ac4d58b8d0b1207b470589d8849b005c5138037141e14a40ba89ed03ca1acc10281b30de222545778a2903d626ac19e833f132225d40fa82418ace2e346bd83a5014e09ca0fac1f5145108ee20c83f8840b07ac4d58a2903f3081451541eb945227640fc8a2103d601d20fcc1f902ea27b400b8a27066a00dc0e181e5141e14a43cd889515de))) (q (q (ReplayFast.packedGroup 6 0x63a028c1f3039d01367358d271a7900460028091000a279c029804d00a219dc008807301361c6c1bf8c01086a143c28380a70a4a03c41a84053802226e2028c0510141013600289e700a2019c008805103d62904029889f069222744318a1d012201440ad8a3713f623ac00889b909ea026c054807b1306067402683b1121a01a461d40678a76004404d807b19c6019c2854069870201a203dc54d0106142c60080c500f5013604d8011017a30041cc842f0106143c6668ad3009902f604d807b02620dda054c09b0022166c120813100f60e5c600842f0151023e15281c480d31744668818080a301a4372808f00a2023c3a285850a8a0322047c0690022023c70d85850a8a141c08c8011083207ac124408f8b0a15142838429085e048408c8c010e36037c05e86e9018e06340478293051e139c104824d0bc6325c088810f08ee359407b40df8a0e10bc66680c6819b04c4583408f8e3603340b040698b0a01a464888c70e66023c58e81590a8a346a047c0690b0a231c0938545011e1444219842f0d1101a62c280690a92037c3a284f10bd606a458e871281bf01a42a48585023234740fd40c989e231f42f581591a2d031e600818d1a961c6a034c54500221614283812100cf333405a40138176046a008c225000a026c55d809b002633740098067032e004c033801102be1c5c38d807b0a16143c0a886670d961b0420c842908aa0c0c05a812f0382188403440b5806e30b412040678b0a151428540118022019c0a840138026026c064807b81422c7438d40138b0a1514009818302ea141a009c01302be16145b280a51756151403d40a583c202d2034ca41114e2922033c677048a38c405a871b00ce01a417d892a802700140c9815f018e02940aa858d01be019c009839502fe1c5c58e81508327057c063896d067e274a063c1550b1a031c0c941af93f60cf44cf4193885e098a06fc15500d2019c06f415582be004c18d86ff047e0bfc17e80c900d607b4052401381da004c068c0d107a205520b9c1731965046e1d9811a831b1a240358b930a16057438d41818ade03bc42a413b826e0dea083c749020e04ec0da8218829b15ac2b4838501de2022092c569093213fa083c7491cc61c6416d8b8c82031d240fe871880f306b43428749024a1a242548100807718f40248551029a041c736812d007624b403c409f80921ebc0e38107013e112c0ed412585b60a54731411f87460052085c00503e904063a48b8d0bd502fe0988036802f22744318893166e225458f822b002e13d452089b914aa028451b81b90cd236c41cf810b083207243a78c4f13062da44e880bf130e063428e824a817f28dc44e8b1911362fac3738a1d01ba026c28780a7108a04042e582350d7d02ae0af80bf0082060464784330ca6181c0e48a73014e064c0558119042e065c57f40bf815601040c08c8f0ca610cc5398ccd017e06bc03987eb00bd02fe05580410302194c2198a73024a047c1998155017e0242055c653015507460998a4e8327064c020418f83fa2d9203cc1a700f1018610f81370e3607dc600405d8c9a305c02e8131026e097c301818f0956093202ec64d0482074411e821504be1224030806b098a0b7402e416597fe1c5410a8c0080ff08f410a806a808b01fc0b2804482d3083c0b4812c84531c54389821515f104362b5810c830709340c1803682eb30b46068b8f0481020e2a68b16809b013404182408283066c0ca8228827b00ac6ea40d1828204f4192817481171ae424a86bc80a31524045404f80a2013a047c08f1825004e0688012806f158c01b424d8aba00da120c55f006d04de09b8036825f04bc01b423d8b0200da11bc559006d087e2ab8036826304c401b4135826a00da10ac57f006d083e2dc80368413169c01b42058b4a00da0fec575006d05a62da8036814705a4129404f809e028a047c08f1921022e3a2808a83f737cc04841bf83ca245206fc54501bd063e32681fc816b09140c7405b864e016a011c02301690636204818c808b06fc0224027804e0972004c0270011038e1a380e283f3194c722403b8c7600ea0face0f012107ae72a809083cb2c3c048416995c605a20edc42b1a49075e2b0803683a3159401b4073800a395200bc01700e5071600b826882bf005c0af40a1802e0282018c0170061023600b808c812f005c04b41c3802e38420dcc0171c0506ce00b8dee832f005c4784185802e0db20bac017133505a600b88e282ab005c4fb4151802e1d420a1c0170aa904f600b89cc824b005c4da411f802e25fa082c0170dd903de00b865c81eb005c52d40ed802e32144e680f713ed02ae2a6895c80a70244379862700a6292204dc57b006d01ee2838419049100461228716800b004400240538dea1b9c0ad4037800a28aa010c335107d00160ba89ed002e289c01b8a1f004226ac4ec8053144a28a43718a0f00f627fc2998005144205544498b371526226c55f889516422bbc58f833511a21b944e185df04a603b2029c005144228a401089ab02aa226c5f5889510fa2c7c00b8a2702ea27b419a8037143e234410f8631196219a420c8a9103a6026c0298105023e019402b8823024a042c05580f4824b106400b8a27006e287c4ec8a290a4a14cc29c815b13fe108c4ba8ce3080e04f208fc021135628a40aa8017144e) (ReplayFast.packedGroup 6 0x84032882502a603a43068893166e1ba44e88123001a006c00381d3115636ac38384f7088a01bc040401b943a038447588951642008405d8065113e0d244498b3715262bbc5068063004e10ec01e8dab02ae020c176802b1945004e014889b157e22545778b1f002228340058a370a6629044fd88eb005e1acc02c805f18ba004c524862700362874027819d130601d4375899f13a231a41038bc10d36050200dca411492189c299889515de3174175889d10c6324c44f834911262cdc44d8abf163e23ac044801b130601d44cf8c69040e019411881790211006e4498b37149202242998a41112a2bbc62e889d10c6324c44f834911d6003400d806680270044506800b146e14cc520889515de00a402c8c5d00be0bac4fd889d10c6324c4498b3711361db4475802f0dce287407481530dd2274473980e10246003403a801303ca267c21d8c21004a00e41848dbc80b3224c59b8895002228340058a370a6629044fd802f063606bc19f83291306274437480e31492189c3758a1d00b2145c20c84390cb2012406b404f912a2c7c5068a410c4e19bc1758533113a218c649889f0692226c55f88eb0baa01a43758071036e02644e84029913e0d2444d8abf112a2bbc58f8011141a002c51b8533148227ec475802f0d66013c52486270cde017c02d807313722efc2ca800f01aa015c3f48029143a1bac4e88e19059a1864084869b097e02b2014c895163e189c2998aef177e003c3d985950cde034c44d8abf113e167c014812b0d3a090c6eb8d0d0a2a08343c4818a80b7002c51b89fb005e004402d81af067e01d44c1405b941a29042998895163e2924313866f11362afc47586b300b6260c03a899f18d2081c0148a1d0dd627440df8a950472086c20f8148805322744318893166e167c04480f902ae050441d81ef0051016e1758895163e28345208a490c4e19bc44f834911362afc577853311d60674086805b00d208c405d8a1d027a06c446b4075872a0d646f38ce505fa030c10a856c80b70bac2898a0d0dd629045248627033a01a444a8b1f0cde227c1a4889b157e227429988eb13a2386402d8071017608ac54a8077037d01a644f8349112a2c7c034405b833a218c58c856b0162175c02d819080e308c406a822e80d319c43b185f2809f1ba402740578a6622545778c5d113a218c44d876d177e084c0ec805701a602cc6d58b0310761de4034404f8dce013a034c4f70239013e4fd89d106520044506800b146e14cc520889515de317402f889f0692224c59b8a93164223ac50e81230b3a004c10b8bbf0042019405d8109023621a465183ef04161724113401393f627441948011141a002c51b8533148222545778c5d113e0d2444e8863163223ac01786b305d60e5402781e5133e01a4009856b033635dc01483b30501004e44a8b1f18ce004c01cc329113e0d244498a93112a2bbc58f830d061600e40708201016d01a607d8189030a2e2a027c63f045601a44c1804906b224246dd804e80d3227458c88931526067406e821c80cf067413588d6809f33941ca8411042a164417f400f8cde003a01cc6710f2617ca017c00b014100b65ff8165047a2c1a00dc17300e20aa4047400f8b2a0192005c00b1756017a005c09100be002c375802d0036002c007865303fa08140338241026211f421888d2805b1b9c005401b949e2744524899f03a2067a005c00f003600b404881eb035e194c01781f11b0a057461c8b07001500b604889e7002227ec00d800f141a28743cd8893166e226c55f8beb112a2c845778529149e23ac2e286e903a229243158bd3153a2b6401c804f05820b244cf80531372088c03a81990cce19ac03481a106fe05bc294802d02ce03a203ac49304fd00b64cf879b113e0d244498a9311362afc44a8b2111d6171428a825b02da05ac3c483ed005a0dfc1798bc300d2029c4c18b070aa206a413c404f8f36227c1a48893166e226c5f5889515de14a404586bd009e13846bb883502de0a940844053872a361200dc00f0036042c076817d01a1006e04889fb00be003c00888eb141a293c50e89d10a521e6c44d8893157e2a4c59b8053026629243158bd30c2e2b6470c810313a2171400d825b0bbe26e2029c011141a28743cd889516422bbc294800f0c760044506807503fa01f400d8b070e1a26e405c81310352058c0538c70803707f41ca8053031e0ddc159801b1a7901f603483f317c5006e3408b1100fa006c24481d680f712d425b8152809f022c03d400f80be1714008800f0a2602445068a4f148218c4334804f03d61bcc124889b08421b9c5f58abf0266292435b861501d602a2027c9fb0122003c28982eb0dce013c194806d8dd62742027ca49149e04cc5208669012218c4379876f0492071444a889b03762c7c5f58abf009e0d8c30a80eb03ba01b406540a9819613844148838801f1714008800f0152293c3348a408153024447589fb141a293c5208a1d137207ac31882490de61dbc2108251112a2d245908509046501361278220801f063c0488011185e07f4333839513f628345278a41143a14a431886f11b62225444d889303922c7c5f58b37001e0bf42f8804d0222045c08a841906b2267c60484db0bc611c42cd8bec81071e8c08483b301c901ee13f86bc80d307f438d4067840a07f41264053819a)) (q (ReplayFast.packedGroup 6 0x18ec04e847700fe204c1264013801e000c009800a8023003c00d800a801f000c0058007149e2904007814f039200440a28db08023000c0a781c9073e28dc11f8dc91305003e5278a4113a2003c4cf832d1a46226c55f8015000e00440a28a0d14822744007899f065a348c4498b37152622545778b1f149e18c40058a37000600644c182491b6219bc633841f0dce29040e68a0d11d62874091810d00c5004652089d1001e267c1968d2311362afc5278011002b376c52440118006002c1cf80110e9e260a008c60d14822744007899f065a001c691800b05d628dc5278539002d003e001800b073e001c0088145002a003c38d401580060d4c1cf8e4300fd0046001839f01361c6c04b800f8cce00c2005c00f0022001c00589e6801f00444dc8007146e293c475800313a2042c00f800f133e279c31b88e9071e225444d8aef16422afc6ed8a49009628340a2863b002a029c00e8be30e361814215807f115a07a409d401d805a000c1c78b070e16069c0988162802b000c1f082f3158a07240ea814d006a181a007c01f0216274400889b9000e293c001835f003a051437a889b17d62afc0078a4903a218ac54e81ff03f2194c024807f04ae09640e482bf119e35c435c400f8006007c1af80110c7a07e400a811f00fe069c38d809f0076279c05f84cf001d007e4e880111372001c51b8a4f130632e444d8abf003e267c6ed80b91491007e0038a371372260c65c889b157e2fac44a8b2115de14e44e880110bda293c475822b003a283407980b3064209f405c8a4903a218ac62a812503be1f345df80d4803b02ac008c011149e290400386690dd6056c0184011949e2904003810b049219a4008801d028a00c200ec419013635ca008c9b91482293c31880070386225458f86691522042c1248aef146e23ac4c18539003a28345df8b1f0cde165459080ef045a2024008401d9372042c1248419013603f42878c2f199a370c1208037099e2cd2005c0030fd6002c0988135160e06cc03f823704ca099c0968137088e311200dc24500060e7c052871a80270e7c01f400f80060e3c12080cd0e35002e00183bb1b05001e00188a50016001c50685371306017c001838f035a1d240fe81010086086434484e7034a036a005c003114a002c375800e8017290452786690c62001c50680030016042c4dc86f7112a2c7c59081b91522094409481fd1ad5004600183e1015e068c178827d0709003e00880f5000e000c3a485c5141a28745208a49001626e4007801b1aba025419c80131305006e5278003112a2c7c68489e7133e0d2c0a3400f93722904527866911d627440858cbd112a2c7c5778b21037219bc54880c1001d004e2a88079020d00463748a4f0016042c00385c511d6283450e8a41137219a431886f7112a2c7c5778b2103722a443378595001f088c026400b83fa09c4001400780061d242c28939045222940bb82951bda2be40c181aa8007001404880110016051400186eb00be003c00186e9149228740058a3713f623ac01780070cee004c03989b90dea225444d8893113a227c5778b21157e2cdc4318349177e022400d801d133e18bc103801f02ae021c0f780bb130e052a00fce2f19e605e200ec64b0cee305c00e828700c2024c0f184e9099e1b4401b82dd00fd006e37a8893166e022444a8b2115de2efc44d8abf11d6166c2cf801d133e18bc103815702721de404381ef03ce2dd410181cb00662b6a009c02f0cee014c5b281af133e159c11e82150c5e2d24028806a8007003c003802f001627ec51b89d1022622545778013003626e45df810500be144c52489d10226224c54983290422226c55f8895164223ac00f8021133e18bc0678a95010e2f041da869b02ae04e40f381ef0f4a225c00180e6804300b433b805d0c9a305c0b4806105660dfc3878b83016a31e200fca4913a2166c00e899f0c5e033c5e081710986036200ec67700b9006e02f802f000e19dc5b28567047a085403581f300aa10643044013801628dc4fd89d1022622545908aef005e001c33b863917c2072420c8013137203fc5c1401389f2061c02f400f80222832003c091001600444fd8a0d146e29042998007022617bc4e886e91491001e44e8863112a2c7c0088a0d001628dc2998a4113f623ac01786b30052324c00980731372001c52486270cde165406a80bb0fd2003c02b801b130601b44cf889f0692226c55f85330d663864166861902ae1a6c00e8c55087210f432c85430092008c11d84748037227458c889516422bbc123400f941a225458f88eb0a6622744318c930c4e003c3d1866f0b2a224c59b889b157e2c8457786b3143a03a404481b70baa06540ce814100ae028c4c1869d133e274407280491bae19641a7817b0345001e373860d002626e40058073002228344fd8a370a662274431802919262c644498b37112a2c845778b1f148223ac50e8c5d01d2054c4f3802100ca209400d862303ca18d4374824713a2048c00f800703a622ac2228b0300f60dfc2e7856709ee33dc2fb401f81c22254590802100ca1eec05d843911261834039889f06922cdc549887d15de00bc0318227010a10ec2b38157010621a44248ca307d607fc0de837f003e188433280450cce02343638718803728342998a41112a2bbc62e889d10c6324c4758b21143a) (q (ReplayFast.packedGroup 2 0x226c5778beb157e00341a1814f014e07cc03f871b0dd200f40e88b0714922f4c20482c5024a33bc09f8001001100360088007028a293c009899f0c6e1bc444d8abf13a20054001800b0032003c009899f13a200440038145149e18dc3788893166e28340058983008e1b9c50e8143001a03742cd8c650872) (ReplayFast.packedGroup 1 0x8200040018747045219fc58e807f16b900060028091000a000c0038a4f146e002c1cf800f0bda004450681450026267c31b86f1112a)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h53 h58 h59 h61 h64 h100 h122 h123
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u62 := (R u61 (R u57 (R u53 Z3110 53) 57) 61)
  have u63 := (R u61 (R u57 (R u53 Z3116 53) 57) 61)
  have u45 := (R u61 (R u57 (R u53 Z3122 53) 57) 61)
  have u29 := (R u61 (R u57 (R u53 Z3123 53) 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z900,Z4115,Z900,Z900⟩,Z1637,Z2586⟩,⟨⟨(R u71 Z312 71),Z3808,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1077 6),Z1879,Z2796⟩,⟨⟨Z551,(R Z3952 u29 29),Z551,Z551⟩,(R (R Z1319 u89 89) u122 122),Z2154,(R u123 Z3088 123)⟩,⟨⟨(R u71 Z726 71),(R Z4030 u62 62),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1492,Z2365,Z3373⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3639,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z935,(R Z4133 u45 45),Z935,Z935⟩,Z1710,(R Z2643 u113 113)⟩,⟨⟨(R u65 Z399 65),Z3866,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1120 7),(R u70 Z1940 70),Z2838⟩,⟨⟨Z577,Z3973,Z577,Z577⟩,Z1378,(R u123 Z2216 123),(R u123 Z3244 123)⟩,⟨⟨Z761,Z4048,Z761,Z761⟩,Z1522,(R (R Z2406 u45 45) u63 63),Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3710,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,(R Z4152 u63 63),Z980,Z980⟩,Z1763,Z2680⟩,⟨⟨Z457,(R Z3911 u29 29),Z457,Z457⟩,Z1172,(R u7 Z1977 7),Z2887⟩,⟨⟨(R u6 Z644 6),Z3994,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1395,(R u100 Z2257 100),Z3302⟩,⟨⟨(R u65 Z821 65),Z4067,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1564,Z2432,Z3477⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3760,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R Z1025 u5 5) u29 29),(R u100 Z1837 100),(R u61 (R u53 Z2714 53) 61)⟩,⟨⟨Z490,Z3932,Z490,Z490⟩,Z1207,(R Z2033 u36 36),(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨(R u70 Z679 70),(R Z4012 u62 62),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1419,(R Z2326 u125 125),Z3324⟩,⟨⟨Z872,(R Z4086 u29 29),Z872,Z872⟩,Z1587,Z2482,Z3519⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3602,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z907,Z4120,Z907,Z907⟩,(R u1 Z1644 1),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3828,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1093 70),(R (R Z1901 u69 69) u117 117),(R Z2802 u117 117)⟩,⟨⟨Z555,Z3958,Z555,Z555⟩,Z1339,(R Z2165 u105 105),(R Z3104 u122 122)⟩,⟨⟨(R u71 Z732 71),(R Z4034 u29 29),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1508,Z2369,Z3380⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3645,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z950,(R (R Z4138 u45 45) u62 62),Z950,Z950⟩,(R u100 Z1721 100),Z2651⟩,⟨⟨Z424,Z3896,Z424,Z424⟩,(R u7 Z1130 7),(R u70 Z1947 70),Z2849⟩,⟨⟨Z581,(R Z3977 u63 63),Z581,Z581⟩,Z1382,Z2226,(R u123 Z3255 123)⟩,⟨⟨Z778,Z4053,Z778,Z778⟩,Z1528,Z2411,Z3432⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3716,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z990,(R Z4157 u63 63),Z990,Z990⟩,(R u100 Z1774 100),Z2684⟩,⟨⟨Z466,Z3917,Z466,Z466⟩,Z1181,(R u71 Z1993 71),Z2895⟩,⟨⟨(R u6 Z651 6),(R Z3998 u45 45),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1405,Z2262,Z3306⟩,⟨⟨Z845,Z4071,Z845,Z845⟩,Z1569,Z2439,Z3489⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3776,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1041,(R u100 Z1841 100),(R u53 Z2754 53)⟩,⟨⟨Z501,(R Z3936 u62 62),Z501,Z501⟩,Z1215,(R u100 Z2043 100),(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨(R u7 Z694 7),Z4016,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1423,Z2340,Z3331⟩,⟨⟨Z878,Z4091,Z878,Z878⟩,Z1601,Z2486,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,Z4124,Z916,Z916⟩,(R u65 Z1670 65),Z2604⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3854,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1100 70),(R u6 Z1918 6),(R u53 Z2807 53)⟩,⟨⟨Z565,(R Z3962 u45 45),Z565,Z565⟩,(R Z1347 u59 59),(R Z2169 u122 122),Z3204⟩,⟨⟨Z745,(R Z4039 u45 45),Z745,Z745⟩,Z1512,Z2376,Z3386⟩⟩,⟨⟨⟨Z88,Z3663,Z88,Z88⟩,⟨Z957,Z4143,Z957,Z957⟩,(R u100 Z1731 100),Z2658⟩,⟨⟨Z434,Z3901,Z434,Z434⟩,(R u71 Z1148 71),Z1952,(R Z2856 u117 117)⟩,⟨⟨Z616,Z3984,Z616,Z616⟩,Z1386,Z2233,Z3292⟩,⟨⟨Z787,Z4057,Z787,Z787⟩,Z1534,Z2415,Z3439⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3722,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z998,(R Z4165 u62 62),Z998,Z998⟩,(R u100 Z1780 100),Z2688⟩,⟨⟨Z473,(R Z3921 u45 45),Z473,Z473⟩,Z1191,(R u71 Z2000 71),Z2908⟩,⟨⟨(R u70 Z664 70),Z4002,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1410,(R u100 Z2267 100),Z3315⟩,⟨⟨Z852,(R Z4076 u63 63),Z852,Z852⟩,Z1573,(R Z2458 u64 64),Z3498⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3783,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1060 6),(R u100 Z1847 100),(R u53 Z2760 53)⟩,⟨⟨Z507,Z3941,Z507,Z507⟩,(R (R Z1292 u25 25) u58 58),(R u100 Z2054 100),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4021,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1462,Z2356,Z3339⟩,⟨⟨Z886,Z4095,Z886,Z886⟩,(R Z1613 u64 64),(R (R Z2562 u49 49) u58 58),Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3627,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z4129,Z926,Z926⟩,Z1693,(R Z2617 u49 49)⟩,⟨⟨Z368,Z3861,Z368,Z368⟩,Z1110,(R u6 Z1924 6),Z2813⟩,⟨⟨Z572,Z3966,Z572,Z572⟩,(R Z1369 u89 89),(R (R Z2193 u41 41) u59 59),(R Z3208 u125 125)⟩,⟨⟨Z752,Z4044,Z752,Z752⟩,Z1517,Z2381,Z3405⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3691,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z975,Z4147,Z975,Z975⟩,Z1746,Z2674⟩,⟨⟨Z448,Z3907,Z448,Z448⟩,(R u71 Z1155 71),(R u7 Z1968 7),(R Z2881 u64 64)⟩,⟨⟨(R Z627 u69 69),(R Z3988 u29 29),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1391,Z2242,Z3298⟩,⟨⟨Z792,(R Z4062 u63 63),Z792,Z792⟩,(R (R Z1560 u29 29) u63 63),Z2421,Z3456⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3754,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1002,(R u100 Z1829 100),(R u100 Z2692 100)⟩,⟨⟨Z480,Z3925,Z480,Z480⟩,Z1198,Z2005,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u70 Z673 70),Z4008,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1415,Z2311,Z3319⟩,⟨⟨Z860,(R (R Z4081 u29 29) u45 45),Z860,Z860⟩,Z1581,Z2464,Z3510⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3789,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1071 6),(R u100 Z1851 100),Z2791⟩,⟨⟨Z526,Z3947,Z526,Z526⟩,Z1307,(R (R Z2138 u41 41) u58 58),(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u71 Z717 71),Z4025,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1478 u125 125),Z2360,Z3353⟩,⟨⟨Z895,(R Z4100 u62 62),Z895,Z895⟩,Z1621,(R Z2567 u58 58),Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3579,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z902,Z4116,Z902,Z902⟩,Z1638,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z313 71),Z3823,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1086 70),Z1880,Z2797⟩,⟨⟨Z552,Z3953,Z552,Z552⟩,(R (R Z1320 u89 89) u122 122),Z2156,Z3096⟩,⟨⟨(R u71 Z727 71),(R Z4031 u63 63),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1493,Z2366,Z3375⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3641,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z937,(R Z4134 u45 45),Z937,Z937⟩,(R Z1715 u36 36),Z2647⟩,⟨⟨(R u65 Z405 65),Z3868,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1122 7),(R u70 Z1941 70),Z2839⟩,⟨⟨Z578,Z3974,Z578,Z578⟩,Z1379,(R Z2218 u105 105),Z3246⟩,⟨⟨Z771,(R Z4049 u29 29),Z771,Z771⟩,Z1523,(R (R Z2408 u45 45) u63 63),Z3422⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,⟨Z981,Z4154,Z981,Z981⟩,(R Z1768 u36 36),(R u100 Z2681 100)⟩,⟨⟨Z459,(R Z3912 u29 29),Z459,Z459⟩,Z1174,(R u7 Z1978 7),Z2890⟩,⟨⟨(R u6 Z647 6),Z3995,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1402,(R u100 Z2258 100),Z3303⟩,⟨⟨(R u65 Z824 65),(R Z4068 u45 45),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1565,Z2433,Z3479⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3762,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1031,(R u100 Z1838 100),(R u61 (R u53 Z2715 53) 61)⟩,⟨⟨Z493,Z3933,Z493,Z493⟩,Z1210,(R Z2034 u36 36),(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨Z682,(R Z4013 u63 63),Z682,Z682⟩,Z1420,(R (R Z2327 u105 105) u125 125),Z3326⟩,⟨⟨Z873,(R Z4087 u29 29),Z873,Z873⟩,Z1589,Z2483,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3610,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,(R Z4121 u62 62),Z909,Z909⟩,(R u1 Z1647 1),(R Z2593 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3829,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1095 70),(R (R Z1902 u69 69) u117 117),(R Z2803 u117 117)⟩,⟨⟨Z556,Z3959,Z556,Z556⟩,(R (R Z1344 u25 25) u59 59),(R (R Z2166 u105 105) u122 122),Z3198⟩,⟨⟨Z735,Z4035,Z735,Z735⟩,Z1509,Z2371,Z3382⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3649,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z951,(R (R Z4139 u45 45) u63 63),Z951,Z951⟩,(R u100 Z1722 100),Z2652⟩,⟨⟨Z425,Z3897,Z425,Z425⟩,(R u71 Z1139 71),(R u70 Z1949 70),(R Z2853 u117 117)⟩,⟨⟨(R (R (R Z604 u5 5) u29 29) u45 45),(R Z3978 u63 63),(R (R (R Z604 u5 5) u29 29) u45 45),(R (R (R Z604 u5 5) u29 29) u45 45)⟩,Z1383,Z2227,(R u123 Z3256 123)⟩,⟨⟨Z781,(R Z4054 u45 45),Z781,Z781⟩,Z1531,Z2412,Z3433⟩⟩,⟨⟨⟨Z188,Z3718,Z188,Z188⟩,⟨Z993,Z4162,Z993,Z993⟩,(R u100 Z1775 100),(R u100 Z2685 100)⟩,⟨⟨Z468,Z3918,Z468,Z468⟩,Z1184,(R u71 Z1994 71),Z2896⟩,⟨⟨(R u6 Z653 6),Z3999,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1406,(R u100 Z2263 100),Z3309⟩,⟨⟨Z847,Z4073,Z847,Z847⟩,Z1570,Z2444,Z3491⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3778,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R Z1053 u69 69) u117 117),(R u100 Z1842 100),(R u53 Z2756 53)⟩,⟨⟨Z503,(R Z3937 u63 63),Z503,Z503⟩,Z1269,Z2045,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨(R u7 Z695 7),Z4017,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1424,Z2342,Z3333⟩,⟨⟨Z880,Z4092,Z880,Z880⟩,(R Z1609 u64 64),Z2487,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,Z4125,Z919,Z919⟩,(R u65 Z1673 65),Z2613⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3858,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1102 70),(R u6 Z1920 6),(R u53 Z2809 53)⟩,⟨⟨Z566,Z3963,Z566,Z566⟩,(R u123 Z1355 123),Z2170,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z746,Z4040,Z746,Z746⟩,Z1513,Z2377,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z961,Z4144,Z961,Z961⟩,(R u100 Z1733 100),Z2660⟩,⟨⟨Z437,Z3902,Z437,Z437⟩,(R u71 Z1150 71),Z1958,Z2859⟩,⟨⟨Z619,Z3985,Z619,Z619⟩,Z1387,Z2235,Z3293⟩,⟨⟨Z789,Z4059,Z789,Z789⟩,Z1539,Z2418,Z3441⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3724,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z999,(R Z4166 u63 63),Z999,Z999⟩,Z1798,(R u100 Z2689 100)⟩,⟨⟨Z474,(R Z3922 u45 45),Z474,Z474⟩,Z1193,(R u71 Z2002 71),Z2909⟩,⟨⟨(R u70 Z667 70),Z4003,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1412,(R u100 Z2269 100),Z3316⟩,⟨⟨Z854,(R Z4077 u29 29),Z854,Z854⟩,Z1575,(R Z2459 u64 64),Z3500⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3784,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1063 6),(R u100 Z1848 100),Z2765⟩,⟨⟨Z510,Z3942,Z510,Z510⟩,(R (R Z1293 u25 25) u58 58),Z2061,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z706 7),Z4022,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1468,Z2357,Z3341⟩,⟨⟨Z889,Z4096,Z889,Z889⟩,Z1617,(R (R Z2563 u49 49) u58 58),Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3632,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z928,(R Z4130 u62 62),Z928,Z928⟩,Z1698,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u1 Z370 1),Z3862,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1113 7),(R u6 Z1925 6),(R u53 Z2818 53)⟩,⟨⟨Z574,Z3968,Z574,Z574⟩,Z1375,(R (R Z2194 u41 41) u59 59),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z755,Z4045,Z755,Z755⟩,Z1518,Z2382,Z3410⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3696,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z4149,Z976,Z976⟩,Z1757,(R u100 Z2676 100)⟩,⟨⟨Z450,Z3908,Z450,Z450⟩,(R u71 Z1156 71),(R u7 Z1971 7),(R Z2883 u64 64)⟩,⟨⟨(R Z628 u69 69),Z3989,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1392,(R u100 Z2251 100),Z3299⟩,⟨⟨(R u1 Z795 1),(R Z4063 u29 29),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1561,Z2422,Z3465⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3756,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1003,(R u100 Z1831 100),(R u100 Z2693 100)⟩,⟨⟨Z481,Z3926,Z481,Z481⟩,Z1200,Z2011,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u70 Z674 70),Z4009,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1416,Z2317,Z3320⟩,⟨⟨Z863,(R Z4082 u29 29),Z863,Z863⟩,Z1584,Z2467,Z3512⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3791,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1073 6),Z1852,Z2792⟩,⟨⟨Z527,Z3948,Z527,Z527⟩,Z1312,(R (R Z2140 u41 41) u58 58),(R u123 Z3083 123)⟩,⟨⟨(R u71 Z720 71),Z4026,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1479 u89 89) u125 125),Z2361,Z3357⟩,⟨⟨Z896,(R Z4101 u63 63),Z896,Z896⟩,Z1634,Z2579,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3598,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z903,Z4117,Z903,Z903⟩,Z1639,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3826,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1089 70),Z1883,(R Z2800 u117 117)⟩,⟨⟨Z553,Z3954,Z553,Z553⟩,(R Z1321 u122 122),Z2161,Z3097⟩,⟨⟨(R u71 Z729 71),Z4032,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1505 u29 29) u62 62),Z2367,Z3376⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3642,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z945,(R Z4136 u45 45),Z945,Z945⟩,(R Z1716 u36 36),Z2648⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3875,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1127 7),(R u70 Z1944 70),Z2840⟩,⟨⟨Z579,(R Z3975 u62 62),Z579,Z579⟩,Z1380,Z2223,Z3247⟩,⟨⟨Z772,Z4050,Z772,Z772⟩,Z1525,Z2409,Z3425⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3713,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z982,Z4155,Z982,Z982⟩,(R Z1769 u36 36),Z2682⟩,⟨⟨Z460,Z3913,Z460,Z460⟩,Z1176,(R u71 Z1988 71),Z2891⟩,⟨⟨(R u6 Z648 6),Z3996,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1403,(R u100 Z2260 100),Z3304⟩,⟨⟨(R u65 Z830 65),Z4069,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1566,Z2435,Z3486⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3763,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1032,(R u100 Z1839 100),(R u53 (R Z2723 u49 49) 53)⟩,⟨⟨Z495,Z3934,Z495,Z495⟩,Z1212,(R u100 Z2038 100),(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z686,(R Z4014 u63 63),Z686,Z686⟩,Z1421,(R (R Z2328 u105 105) u125 125),Z3327⟩,⟨⟨Z875,(R (R Z4088 u29 29) u62 62),Z875,Z875⟩,Z1590,Z2484,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3611,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,(R Z4122 u63 63),Z911,Z911⟩,(R u1 Z1653 1),Z2594⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3830,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1097 70),Z1905,(R Z2804 u117 117)⟩,⟨⟨Z557,Z3960,Z557,Z557⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2167 u105 105) u122 122),Z3199⟩,⟨⟨Z739,Z4037,Z739,Z739⟩,Z1510,Z2372,Z3384⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3651,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z952,Z4140,Z952,Z952⟩,Z1725,Z2654⟩,⟨⟨Z428,Z3898,Z428,Z428⟩,(R u71 Z1142 71),(R u70 Z1950 70),(R Z2854 u117 117)⟩,⟨⟨Z610,Z3980,Z610,Z610⟩,Z1384,Z2229,(R Z3261 u125 125)⟩,⟨⟨Z784,Z4055,Z784,Z784⟩,Z1532,Z2413,Z3434⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3719,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z994,(R Z4163 u62 62),Z994,Z994⟩,(R u100 Z1777 100),Z2686⟩,⟨⟨Z469,Z3919,Z469,Z469⟩,Z1186,(R u71 Z1997 71),Z2906⟩,⟨⟨Z656,Z4000,Z656,Z656⟩,Z1407,(R u100 Z2264 100),Z3310⟩,⟨⟨Z849,Z4074,Z849,Z849⟩,Z1571,Z2450,Z3495⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3780,(R u7 Z295 7),(R u7 Z295 7)⟩,(R (R Z1054 u69 69) u117 117),(R u100 Z1843 100),(R u53 Z2757 53)⟩,⟨⟨Z504,(R Z3938 u63 63),Z504,Z504⟩,Z1286,(R u100 Z2048 100),(R u123 Z3050 123)⟩,⟨⟨(R u7 Z701 7),(R Z4018 u29 29),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1426,(R (R Z2353 u45 45) u62 62),Z3335⟩,⟨⟨Z882,(R Z4093 u45 45),Z882,Z882⟩,(R Z1610 u64 64),Z2541,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z4126,Z921,Z921⟩,(R u65 Z1679 65),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3859,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1103 70),(R u6 Z1921 6),(R u53 Z2810 53)⟩,⟨⟨Z567,Z3964,Z567,Z567⟩,Z1365,Z2188,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z749,Z4041,Z749,Z749⟩,Z1514,Z2378,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3689,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z963,(R Z4145 u62 62),Z963,Z963⟩,Z1736,Z2662⟩,⟨⟨Z440,Z3904,Z440,Z440⟩,(R u71 Z1152 71),(R u7 Z1965 7),Z2875⟩,⟨⟨Z622,Z3986,Z622,Z622⟩,Z1388,Z2236,Z3294⟩,⟨⟨Z790,Z4060,Z790,Z790⟩,Z1540,Z2419,Z3443⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3746,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1000,(R (R Z4167 u62 62) u63 63),Z1000,Z1000⟩,(R u100 Z1827 100),(R u100 Z2690 100)⟩,⟨⟨Z477,Z3923,Z477,Z477⟩,Z1194,(R u71 Z2003 71),Z2910⟩,⟨⟨(R u70 Z668 70),Z4004,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1413,Z2272,Z3317⟩,⟨⟨Z856,(R Z4079 u29 29),Z856,Z856⟩,Z1576,(R Z2460 u64 64),Z3501⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3786,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1065 6),(R u100 Z1849 100),Z2766⟩,⟨⟨Z524,Z3944,Z524,Z524⟩,(R (R Z1294 u25 25) u58 58),Z2117,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z709,(R Z4023 u45 45),Z709,Z709⟩,(R (R Z1476 u89 89) u125 125),Z2358,Z3351⟩,⟨⟨Z892,Z4098,Z892,Z892⟩,Z1618,(R (R Z2565 u49 49) u58 58),Z3569⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3633,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z929,(R Z4131 u63 63),Z929,Z929⟩,Z1699,(R Z2619 u59 59)⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3863,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u7 Z1116 7),(R u70 Z1935 70),(R u53 Z2819 53)⟩,⟨⟨Z575,Z3971,Z575,Z575⟩,Z1376,(R Z2195 u59 59),(R u123 Z3242 123)⟩,⟨⟨Z758,(R Z4046 u62 62),Z758,Z758⟩,Z1519,Z2387,Z3412⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3707,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z977,Z4150,Z977,Z977⟩,Z1758,Z2677⟩,⟨⟨Z451,Z3909,Z451,Z451⟩,Z1158,(R u7 Z1973 7),(R Z2884 u64 64)⟩,⟨⟨(R Z631 u69 69),Z3990,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1393,Z2253,Z3300⟩,⟨⟨(R u1 Z804 1),Z4064,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1562,Z2424,Z3470⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3757,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1004,(R u100 Z1833 100),Z2695⟩,⟨⟨Z484,Z3928,Z484,Z484⟩,Z1202,Z2019,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u70 Z676 70),Z4010,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1417,(R (R Z2323 u105 105) u125 125),Z3321⟩,⟨⟨Z866,(R Z4083 u29 29),Z866,Z866⟩,Z1585,Z2469,Z3515⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3803,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1074 6),(R u53 Z1858 53),Z2793⟩,⟨⟨Z538,Z3950,Z538,Z538⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2141 u41 41) u58 58),(R u123 Z3085 123)⟩,⟨⟨(R u71 Z721 71),Z4028,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1480 u89 89) u125 125),Z2362,Z3359⟩,⟨⟨Z897,Z4113,Z897,Z897⟩,Z1635,Z2580,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3599,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z905,Z4119,Z905,Z905⟩,Z1640,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z315,Z3827,Z315,Z315⟩,(R u70 Z1091 70),Z1889,(R Z2801 u117 117)⟩,⟨⟨Z554,Z3957,Z554,Z554⟩,Z1322,(R (R Z2164 u105 105) u122 122),Z3098⟩,⟨⟨(R u71 Z730 71),Z4033,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1506 u29 29) u62 62),Z2368,Z3378⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3644,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z949,(R Z4137 u45 45),Z949,Z949⟩,(R u100 Z1720 100),Z2649⟩,⟨⟨Z421,Z3881,Z421,Z421⟩,(R u7 Z1129 7),(R u70 Z1946 70),Z2841⟩,⟨⟨Z580,(R Z3976 u62 62),Z580,Z580⟩,Z1381,Z2224,(R u123 Z3254 123)⟩,⟨⟨Z777,Z4052,Z777,Z777⟩,Z1526,Z2410,Z3427⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3715,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z984,(R Z4156 u62 62),Z984,Z984⟩,(R u100 Z1773 100),(R u100 Z2683 100)⟩,⟨⟨Z463,Z3914,Z463,Z463⟩,Z1178,(R u71 Z1991 71),Z2894⟩,⟨⟨(R u6 Z650 6),(R Z3997 u45 45),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1404,Z2261,Z3305⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4070,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1567,Z2437,Z3488⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3775,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1035,(R u100 Z1840 100),Z2753⟩,⟨⟨Z496,(R Z3935 u62 62),Z496,Z496⟩,Z1214,(R u100 Z2042 100),(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u7 Z691 7),Z4015,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1422,Z2329,Z3328⟩,⟨⟨Z876,(R (R Z4089 u29 29) u63 63),Z876,Z876⟩,Z1595,Z2485,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z913,(R Z4123 u45 45),Z913,Z913⟩,(R (R Z1661 u41 41) u49 49),Z2601⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3831,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1099 70),(R u6 Z1912 6),Z2806⟩,⟨⟨Z564,(R Z3961 u45 45),Z564,Z564⟩,(R (R Z1346 u25 25) u59 59),(R (R Z2168 u105 105) u122 122),Z3200⟩,⟨⟨Z743,Z4038,Z743,Z743⟩,Z1511,Z2374,Z3385⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3661,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z954,Z4141,Z954,Z954⟩,(R u100 Z1730 100),Z2656⟩,⟨⟨Z431,Z3900,Z431,Z431⟩,(R u71 Z1144 71),(R u70 Z1951 70),(R Z2855 u117 117)⟩,⟨⟨Z613,Z3982,Z613,Z613⟩,Z1385,Z2230,Z3291⟩,⟨⟨Z786,Z4056,Z786,Z786⟩,Z1533,Z2414,Z3437⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3721,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z995,(R Z4164 u63 63),Z995,Z995⟩,(R u100 Z1778 100),(R u100 Z2687 100)⟩,⟨⟨Z472,Z3920,Z472,Z472⟩,Z1190,(R u71 Z1999 71),Z2907⟩,⟨⟨(R u70 Z661 70),Z4001,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1409,(R u100 Z2266 100),Z3313⟩,⟨⟨Z850,(R Z4075 u62 62),Z850,Z850⟩,Z1572,(R Z2456 u64 64),Z3496⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3782,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1057,(R u100 Z1846 100),(R u53 Z2759 53)⟩,⟨⟨Z506,Z3940,Z506,Z506⟩,(R (R Z1291 u25 25) u58 58),(R u100 Z2049 100),Z3052⟩,⟨⟨(R u7 Z703 7),Z4019,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1457,(R (R Z2354 u45 45) u62 62),Z3337⟩,⟨⟨Z884,Z4094,Z884,Z884⟩,(R Z1612 u64 64),Z2557,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3623,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z925,Z4128,Z925,Z925⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3860,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1105,(R u6 Z1923 6),Z2812⟩,⟨⟨Z569,Z3965,Z569,Z569⟩,(R u123 Z1367 123),(R (R Z2191 u41 41) u59 59),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z751,Z4042,Z751,Z751⟩,Z1516,Z2380,Z3403⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3690,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,(R Z4146 u63 63),Z973,Z973⟩,Z1744,Z2665⟩,⟨⟨Z442,Z3906,Z442,Z442⟩,(R u71 Z1153 71),(R u7 Z1967 7),(R Z2880 u64 64)⟩,⟨⟨Z625,(R Z3987 u29 29),Z625,Z625⟩,Z1390,Z2239,Z3297⟩,⟨⟨Z791,(R Z4061 u62 62),Z791,Z791⟩,(R (R Z1558 u29 29) u63 63),Z2420,Z3446⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3749,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1001,(R u100 Z1828 100),Z2691⟩,⟨⟨Z478,Z3924,Z478,Z478⟩,Z1196,(R u71 Z2004 71),Z2911⟩,⟨⟨(R u70 Z670 70),Z4007,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1414,Z2306,Z3318⟩,⟨⟨Z858,(R Z4080 u29 29),Z858,Z858⟩,Z1578,(R Z2461 u64 64),Z3505⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3787,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1069 6),(R u100 Z1850 100),Z2790⟩,⟨⟨Z525,Z3946,Z525,Z525⟩,(R Z1295 u58 58),Z2135,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R u71 Z714 71),Z4024,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1477 u89 89) u125 125),Z2359,Z3352⟩,⟨⟨Z894,Z4099,Z894,Z894⟩,Z1620,(R (R Z2566 u49 49) u58 58),Z3570⟩⟩⟩,⟨⟨⟨⟨Z35,Z3635,Z35,Z35⟩,⟨Z931,(R Z4132 u45 45),Z931,Z931⟩,Z1701,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u65 Z396 65),Z3864,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1118 7),(R u70 Z1938 70),Z2837⟩,⟨⟨Z576,Z3972,Z576,Z576⟩,Z1377,(R u123 Z2213 123),(R u123 Z3243 123)⟩,⟨⟨Z760,(R Z4047 u63 63),Z760,Z760⟩,Z1520,Z2389,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3708,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z978,(R Z4151 u62 62),Z978,Z978⟩,Z1760,(R u100 Z2679 100)⟩,⟨⟨Z454,Z3910,Z454,Z454⟩,Z1163,(R u7 Z1976 7),(R Z2885 u64 64)⟩,⟨⟨Z633,Z3993,Z633,Z633⟩,Z1394,(R u100 Z2254 100),Z3301⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4066,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1563,Z2430,Z3472⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3759,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u53 Z1011 53),(R u100 Z1836 100),(R u61 (R u53 Z2702 53) 61)⟩,⟨⟨Z487,Z3931,Z487,Z487⟩,Z1204,Z2025,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨(R u70 Z677 70),(R Z4011 u62 62),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1418,(R (R Z2325 u105 105) u125 125),Z3323⟩,⟨⟨Z868,(R Z4084 u29 29),Z868,Z868⟩,Z1586,Z2470,Z3517⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3805,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1076 6),(R (R Z1874 u5 5) u45 45),Z2794⟩,⟨⟨Z550,(R Z3951 u29 29),Z550,Z550⟩,(R (R Z1318 u89 89) u122 122),(R Z2143 u58 58),(R u123 Z3087 123)⟩,⟨⟨(R u71 Z723 71),Z4029,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1481,Z2363,Z3372⟩,⟨⟨Z898,(R Z4114 u45 45),Z898,Z898⟩,Z1636,Z2583,Z3577⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
