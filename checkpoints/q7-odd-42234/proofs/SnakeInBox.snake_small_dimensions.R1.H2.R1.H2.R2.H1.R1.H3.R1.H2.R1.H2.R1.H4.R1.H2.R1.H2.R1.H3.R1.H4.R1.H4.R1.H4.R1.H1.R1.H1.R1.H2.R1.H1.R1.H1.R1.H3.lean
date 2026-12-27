import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2477971 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162371) (lf 155653) (lf 155653)) (node (lf 16040468655) (lf 131957099724906) (lf 16040468655) (lf 16040468655)) (lf 128106595131529) (lf 9076870068535266394278)) (node (node (lf 1187857) (lf 14630821978) (lf 1187857) (lf 1187857)) (lf 855785096216887446) (lf 14027448521) (lf 68726792429645)) (node (node (lf 50031738740763) (lf 14362001425) (lf 50031738740763) (lf 50031738740763)) (lf 68723570810909) (lf 66526426767385) (lf 132507057856721)) (node (node (lf 15235080355) (lf 119859250413626) (lf 15235080355) (lf 15235080355)) (lf 106115288670369) (lf 17114587343) (lf 70926621024313))) (node (node (node (lf 565253) (lf 3260687) (lf 565253) (lf 565253)) (lf 132504104607917) (lf 129206509461699) (lf 66528037642341)) (node (node (lf 14161207443) (lf 1105937) (lf 14161207443) (lf 14161207443)) (lf 66524279021593) (lf 14698602707) (lf 62129856929895)) (node (node (lf 10805813403) (lf 17046683665) (lf 10805813403) (lf 10805813403)) (lf 139100905971869) (lf 4501419935184131276826) (lf 974947)) (node (node (lf 1368103) (lf 136352327729216) (lf 1368103) (lf 1368103)) (lf 14161633475) (lf 14832836769) (lf 8523849851))) (node (node (node (lf 79791760605864921497911300) (lf 3277149) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1466515) (lf 14832738507) (lf 131957033582792)) (node (node (lf 810733705035423876) (lf 14362001415) (lf 810733705035423876) (lf 810733705035423876)) (lf 4501284810151336165402) (lf 1761367) (lf 132507192058063)) (node (node (lf 6375596059) (lf 139648178307096) (lf 6375596059) (lf 6375596059)) (lf 106115691405487) (lf 51133398294605) (lf 8389599349)) (node (node (lf 3837174995301750325256) (lf 15435874388) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 47833655337027) (lf 7181459523) (lf 4722929499901061201980))) (node (node (node (lf 1679533) (lf 10200743941) (lf 1679533) (lf 1679533)) (lf 103916265447603) (lf 14027448519) (lf 1062978719843958954)) (node (node (lf 18143619768329) (lf 17046683655) (lf 18143619768329) (lf 18143619768329)) (lf 855786745484361882) (lf 9076798002144061571270) (lf 9372022478413690945710)) (node (node (lf 35736342732825) (lf 105565196386356) (lf 35736342732825) (lf 35736342732825)) (lf 1581121) (lf 1826911) (lf 7986798679)) (node (node (lf 12684992683) (lf 128657491050586) (lf 12684992683) (lf 12684992683)) (lf 8486466154191170060422) (lf 1892455) (lf 140203773386943)))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 1597573) (lf 1597573)) (node (lf 12819226791) (lf 136355548954736) (lf 12819226791) (lf 12819226791)) (lf 8560226109437932765320) (lf 9076870067985174806694)) (node (node (lf 663569) (lf 15436128358) (lf 663569) (lf 663569)) (lf 1107989974287171734) (lf 132505178579145) (lf 132507057873101)) (node (node (lf 102815008792731) (lf 819217) (lf 102815008792731) (lf 102815008792731)) (lf 139101174472891) (lf 136903762043081) (lf 1085498367919587536)) (node (node (lf 29139809902627) (lf 131953878499386) (lf 29139809902627) (lf 29139809902627)) (lf 869299194305052832) (lf 140202699612367) (lf 4722911483303528431672))) (node (node (node (lf 1613957) (lf 3195163) (lf 1613957) (lf 1613957)) (lf 1466419) (lf 1053955576194228418) (lf 66527500738601)) (node (node (lf 1220629) (lf 327687) (lf 1220629) (lf 1220629)) (lf 16711622837) (lf 14698569875) (lf 69826572574767)) (node (node (lf 10805813397) (lf 102264782405656) (lf 10805813397) (lf 10805813397)) (lf 9298023808194401632412) (lf 121510733439131) (lf 1007667)) (node (node (lf 11745419427) (lf 117661166649416) (lf 11745419427) (lf 11745419427)) (lf 55530236715075) (lf 122060556402848) (lf 8523833451))) (node (node (node (lf 368657) (lf 3285391) (lf 368657) (lf 368657)) (lf 31339638579237) (lf 15906513101) (lf 61030211084363)) (node (node (lf 10256524826167014998022) (lf 819207) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 105016045559979) (lf 4353854988144777773078) (lf 140203773485287)) (node (node (lf 10805829783) (lf 13422362664) (lf 10805829783) (lf 10805829783)) (lf 12953575583) (lf 68725718605853) (lf 8389566565)) (node (node (lf 102816082665643) (lf 16912449620) (lf 102816082665643) (lf 102816082665643)) (lf 56630687883331) (lf 15504007331) (lf 16980476092))) (node (node (node (lf 647185) (lf 12080021509) (lf 647185) (lf 647185)) (lf 846777897163571348) (lf 14966972619) (lf 68727060930667)) (node (node (lf 88520954929301) (lf 327697) (lf 88520954929301) (lf 88520954929301)) (lf 68723839311931) (lf 9076798002144061472918) (lf 4722875450107926216784)) (node (node (lf 12953329823) (lf 119858847760436) (lf 12953329823) (lf 12953329823)) (lf 4722659250934311747616) (lf 69825364451407) (lf 2040055)) (node (node (lf 15906250925) (lf 139652607492186) (lf 15906250925) (lf 15906250925)) (lf 44535120453701) (lf 4353900032388126785574) (lf 140203706269886)))) (node (node (node (node (lf 1335443) (lf 3195149) (lf 1335443) (lf 1335443)) (node (lf 1450033) (lf 139654620758136) (lf 1450033) (lf 1450033)) (lf 58829979623499) (lf 57731273498697)) (node (node (lf 1712273) (lf 16107217008) (lf 1712273) (lf 1712273)) (lf 35737953542169) (lf 1728595) (lf 139104396091597)) (node (node (lf 120409073901723) (lf 15704342545) (lf 120409073901723) (lf 120409073901723)) (lf 139100906021037) (lf 14564270233) (lf 1085498367650955440)) (node (node (lf 55528357437477) (lf 109964048269376) (lf 55528357437477) (lf 55528357437477)) (lf 6644342851) (lf 9371950412022486253726) (lf 136905775456473))) (node (node (node (lf 319495) (lf 3195179) (lf 319495) (lf 319495)) (lf 3959840803) (lf 5436448837) (lf 62129453998121)) (node (node (lf 29139004497941) (lf 12482723847) (lf 29139004497941) (lf 29139004497941)) (lf 106115288703129) (lf 48933972254741) (lf 69826438324271)) (node (node (lf 14832345237) (lf 117657945423896) (lf 14832345237) (lf 14832345237)) (lf 35738356244527) (lf 122610245001371) (lf 4501537042519412064306)) (node (node (lf 1035923583015338118) (lf 128656283091016) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 55531042054213) (lf 1859683) (lf 8255266875))) (node (node (node (lf 9887797121271134814212) (lf 57349) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 29140480991253) (lf 8707854109071898132676) (lf 131407546245291)) (node (node (lf 118208171548823) (lf 15704342535) (lf 118208171548823) (lf 118208171548823)) (lf 103916399583387) (lf 119311441748167) (lf 140203773485231)) (node (node (lf 12819095707) (lf 819240) (lf 12819095707) (lf 12819095707)) (lf 12819325103) (lf 14832853197) (lf 7852564533)) (node (node (lf 102816082649251) (lf 126458199326806) (lf 102816082649251) (lf 102816082649251)) (lf 118211393167559) (lf 57731139018789) (lf 2089087))) (node (node (node (lf 1695889) (lf 12885991488) (lf 1695889) (lf 1695889)) (lf 12819308723) (lf 16040845519) (lf 59930565189677)) (node (node (lf 6789122479188201341064) (lf 12482723857) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723570860077) (lf 66526426882133) (lf 4722875450107657584688)) (node (node (lf 12953329817) (lf 131953475846196) (lf 12953329817) (lf 12953329817)) (lf 106115691421873) (lf 12913148743045081579550) (lf 16577781975)) (node (node (lf 8707709976289488486564) (lf 16643981412) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 3837319128084159971336) (lf 135805726957799) (lf 70927023841345)))) (node (node (node (node (lf 1089541) (lf 3326221) (lf 1089541) (lf 1089541)) (lf 91882494649641645491191824) (lf 129206509478091) (lf 62129454243881)) (node (node (lf 10403094675) (lf 16912523388) (lf 10403094675) (lf 10403094675)) (lf 66524279119897) (lf 5704933395) (lf 1080994218401956012)) (node (node (lf 981886983952629915) (lf 16643981329) (lf 981886983952629915) (lf 981886983952629915)) (lf 139101174472885) (lf 1794139) (lf 958563)) (node (node (lf 810742502000967812) (lf 12885721152) (lf 810742502000967812) (lf 810742502000967812)) (lf 15235326147) (lf 14967054545) (lf 136905708208312))) (node (node (node (lf 1368199) (lf 3277119) (lf 1368199) (lf 1368199)) (lf 12148170915) (lf 7315628109) (lf 136904835915977)) (node (node (lf 99516071190675) (lf 13422362631) (lf 99516071190675) (lf 99516071190675)) (lf 1116998273120764056) (lf 4280059004650550607892) (lf 140203907735787)) (node (node (lf 4228128799) (lf 128653061865496) (lf 4228128799) (lf 4228128799)) (lf 69823216705583) (lf 999920078253801626) (lf 1859795)) (node (node (lf 2066251531580122365960) (lf 139651399532616) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 109964384813188) (lf 6778806307) (lf 70926889492541))) (node (node (node (lf 1286277) (lf 139269) (lf 1286277) (lf 1286277)) (lf 4279914871868140961812) (lf 7449747535) (lf 129207851638955)) (node (node (lf 14429708439) (lf 16643981319) (lf 14429708439) (lf 14429708439)) (lf 855787295844221098) (lf 122609976631495) (lf 9372026984762366017710)) (node (node (lf 14966841503) (lf 16643981352) (lf 14966841503) (lf 14966841503)) (lf 140200551866527) (lf 139103053766813) (lf 8121147495)) (node (node (lf 837765199746654370) (lf 138552827412566) (lf 837765199746654370) (lf 837765199746654370)) (lf 127008023044291) (lf 3984965149814424109092) (lf 4722938507100450177086))) (node (node (node (lf 1433759) (lf 1089620) (lf 1433759) (lf 1433759)) (lf 12819308695) (lf 12396576851988690042896) (lf 62129722662989)) (node (node (lf 7969822190145161576584) (lf 13422362641) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 68723839311925) (lf 66526426882073) (lf 132507192107185)) (node (node (lf 11476967587) (lf 105565599039546) (lf 11476967587) (lf 11476967587)) (lf 106115691323553) (lf 14967070879) (lf 70926621139049)) (node (node (lf 7449600047) (lf 131956831289446) (lf 7449600047) (lf 7449600047)) (lf 114912455614601) (lf 127008828350631) (lf 70926889590897))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3187075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11745452199) (lf 136355146301546) (lf 11745452199) (lf 11745452199)) (lf 128107668971721) (lf 8781695141208057757862)) (node (node (lf 139273) (lf 819205) (lf 139273) (lf 139273)) (lf 1107989974287270054) (lf 132505178595529) (lf 68726792429613)) (node (node (lf 50031738707987) (lf 14362484822) (lf 50031738707987) (lf 50031738707987)) (lf 106115557187765) (lf 14564384969) (lf 132507057856689)) (node (node (lf 15235113123) (lf 12483067962) (lf 15235113123) (lf 15235113123)) (lf 7121298999747529801888) (lf 17114587295) (lf 70926620893241))) (node (node (node (lf 1122437) (lf 3326223) (lf 1122437) (lf 1122437)) (lf 864788446912544912) (lf 129207314800843) (lf 62129454227529)) (node (node (lf 12013756563) (lf 1187975) (lf 12013756563) (lf 12013756563)) (lf 11511308769138242289688) (lf 14430134467) (lf 69826572574827)) (node (node (lf 10537361557) (lf 17046839422) (lf 10537361557) (lf 10537361557)) (lf 7084401006900703232156) (lf 122610379350219) (lf 974931)) (node (node (lf 56627600613411) (lf 138551351017536) (lf 56627600613411) (lf 56627600613411)) (lf 15235375299) (lf 14832771233) (lf 8389615723))) (node (node (node (lf 684626317392527492) (lf 3318163) (lf 684626317392527492) (lf 684626317392527492)) (lf 12550824099) (lf 15906480331) (lf 136355080093896)) (node (node (lf 1237015) (lf 14362402902) (lf 1237015) (lf 1237015)) (lf 4501275802401721630746) (lf 52232775721031) (lf 132507192058031)) (node (node (lf 4228112407) (lf 12080021544) (lf 4228112407) (lf 4228112407)) (lf 106115691405471) (lf 68725718605909) (lf 8121131109)) (node (node (lf 3837174995301750308872) (lf 15704342612) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 56629748359235) (lf 7181459491) (lf 4612235521360850026556))) (node (node (node (lf 918828892453732484) (lf 10201636888) (lf 918828892453732484) (lf 918828892453732484)) (lf 103916265447589) (lf 14966989007) (lf 1071985919098699946)) (node (node (lf 48932092846103) (lf 17046757502) (lf 48932092846103) (lf 48932092846103)) (lf 1548349) (lf 8191327264458147414166) (lf 1974385)) (node (node (lf 10625612834976808796176) (lf 109963242962996) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 35738356260921) (lf 52232909938767) (lf 17114800375)) (node (node (lf 15906218155) (lf 131956025983066) (lf 15906218155) (lf 15906218155)) (lf 8486466157489772093574) (lf 61029808136231) (lf 140204243271902)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 16040452263) (lf 138554572243056) (lf 16040452263) (lf 16040452263)) (lf 8560262138234951729288) (lf 1908841)) (node (node (lf 1187977) (lf 15704342533) (lf 1187977) (lf 1187977)) (lf 1107989973884518550) (lf 16174948557) (lf 132507057873069)) (node (node (lf 102814874558611) (lf 1187940) (lf 102814874558611) (lf 102814874558611)) (lf 103916399665325) (lf 119311441666201) (lf 1085498367919587504)) (node (node (lf 55528088969251) (lf 136351925076026) (lf 55528088969251) (lf 55528088969251)) (lf 869299194036617376) (lf 140202699612319) (lf 4464643554372395663416))) (node (node (node (lf 1105927) (lf 3277083) (lf 1105927) (lf 1105927)) (lf 3959857203) (lf 1053962173398221003) (lf 57731139051561)) (node (node (lf 29138736029715) (lf 1105960) (lf 29138736029715) (lf 29138736029715)) (lf 12953526425) (lf 981902380672499858) (lf 69826438324327)) (node (node (lf 12684894365) (lf 105563317338136) (lf 12684894365) (lf 12684894365)) (lf 9298010295745849426076) (lf 121510733373595) (lf 811091)) (node (node (lf 127005338427555) (lf 119860189937736) (lf 127005338427555) (lf 127005338427555)) (lf 55531042021443) (lf 122060556337312) (lf 8523833435))) (node (node (node (lf 630801) (lf 3252619) (lf 630801) (lf 630801)) (lf 31339638579221) (lf 14832738501) (lf 59930565173291)) (node (node (lf 10256777031044682629126) (lf 1106020) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 105016045559963) (lf 4353827965996922093590) (lf 131407411994831)) (node (node (lf 12819112095) (lf 688168) (lf 12819112095) (lf 12819112095)) (lf 17114341567) (lf 68725718556749) (lf 8389566549)) (node (node (lf 129204361732267) (lf 17046683732) (lf 129204361732267) (lf 129204361732267)) (lf 56630687948871) (lf 15772442819) (lf 16980345020))) (node (node (node (lf 9961593105864873607174) (lf 12080685108) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 828761849185206420) (lf 16040714443) (lf 62129722712141)) (node (node (lf 101715094462613) (lf 1187880) (lf 101715094462613) (lf 101715094462613)) (lf 33539064504365) (lf 9076798001593970114710) (lf 4722875450107926216752)) (node (node (lf 106113677893785) (lf 12080414772) (lf 106113677893785) (lf 106113677893785)) (lf 4722659250934043246624) (lf 69825364451359) (lf 17114783975)) (node (node (lf 12684992677) (lf 15435874404) (lf 12684992677) (lf 12684992677)) (lf 57729259987013) (lf 4353927054535982366758) (lf 1148553160883421374)))) (node (node (node (node (lf 1597587) (lf 3244301) (lf 1597587) (lf 1597587)) (node (lf 35737416622121) (lf 139654889193596) (lf 35737416622121) (lf 35737416622121)) (lf 58829979607107) (lf 57731273498665)) (node (node (lf 1812111379) (lf 16643981317) (lf 1812111379) (lf 1812111379)) (lf 66524816023605) (lf 5839167571) (lf 139104396091565)) (node (node (lf 120409073868947) (lf 15704662122) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021021) (lf 16711884953) (lf 1085497268139327664)) (node (node (lf 55528894308389) (lf 12885590080) (lf 55528894308389) (lf 55528894308389)) (lf 13356277955) (lf 14967087321) (lf 136904835801273))) (node (node (node (lf 581639) (lf 3309867) (lf 581639) (lf 581639)) (lf 3959840787) (lf 7315529805) (lf 66527500509225)) (node (node (lf 46731190542357) (lf 12483354682) (lf 46731190542357) (lf 46731190542357)) (lf 136902151184565) (lf 51132995510293) (lf 69826438291535)) (node (node (lf 14832607389) (lf 119856968712216) (lf 14832607389) (lf 14832607389)) (lf 69823350956091) (lf 120410684874907) (lf 2023651)) (node (node (lf 31338833174565) (lf 131954818023496) (lf 31338833174565) (lf 31338833174565)) (lf 55531042086981) (lf 6913040483) (lf 8255135803))) (node (node (node (lf 1286289) (lf 1105925) (lf 1286289) (lf 1286289)) (lf 31339638464533) (lf 1695823) (lf 130307900137643)) (node (node (lf 14429659287) (lf 15704580202) (lf 14429659287) (lf 14429659287)) (lf 105015911276699) (lf 119311441748119) (lf 140203773452495)) (node (node (lf 14966579355) (lf 15435874344) (lf 14966579355) (lf 14966579355)) (lf 12819325087) (lf 16980353243) (lf 7852433461)) (node (node (lf 129204361715875) (lf 128657222615126) (lf 129204361715875) (lf 129204361715875)) (lf 127007486189767) (lf 59930162274341) (lf 70927023726687))) (node (node (node (lf 1302663) (lf 13422362629) (lf 1302663) (lf 1302663)) (lf 12416606375) (lf 8781650092566125297862) (lf 68726792478797)) (node (node (lf 7969714099905612644488) (lf 12483436602) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570860061) (lf 48934106603545) (lf 4722875449008145956912)) (node (node (lf 7084274890716363292816) (lf 136351522422836) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115691421857) (lf 14967070935) (lf 2023655)) (node (node (lf 3288719399) (lf 16912449636) (lf 3288719399) (lf 3288719399)) (lf 3837319128084159954952) (lf 131407277777095) (lf 70927023808625)))) (node (node (node (node (lf 73733) (lf 3162383) (lf 73733) (lf 73733)) (lf 106114751783085) (lf 120410282221763) (lf 66527500755017)) (node (node (lf 12013707411) (lf 17046683653) (lf 12013707411) (lf 12013707411)) (lf 35737953443865) (lf 6107619411) (lf 1135037413930401964)) (node (node (lf 1286173) (lf 16644186232) (lf 1286173) (lf 1286173)) (lf 139101174472877) (lf 52233044189211) (lf 958547)) (node (node (lf 94569074278532) (lf 126456722931776) (lf 94569074278532) (lf 94569074278532)) (lf 13624729795) (lf 14967054497) (lf 1121531562716496056))) (node (node (node (lf 1630343) (lf 3350935) (lf 1630343) (lf 1630343)) (lf 12148170899) (lf 3984911095072614334532) (lf 136905372803273)) (node (node (lf 99516339658901) (lf 13422878792) (lf 99516339658901) (lf 99516339658901)) (lf 1531963) (lf 4280040988602572242964) (lf 132507192090831)) (node (node (lf 6375612447) (lf 131951596797976) (lf 6375612447) (lf 6375612447)) (lf 69823216705567) (lf 990912328639266970) (lf 1859763)) (node (node (lf 3837174995301750325284) (lf 14362001492) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 112163408068740) (lf 7181492323) (lf 70926889361469))) (node (node (node (lf 1417349) (lf 1187845) (lf 1417349) (lf 1417349)) (lf 4279896855820162596884) (lf 6375989319) (lf 1071986469458690250)) (node (node (lf 7895918115861830975622) (lf 16644104312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 855787295844221082) (lf 122609976631447) (lf 8855513644349823500462)) (node (node (lf 8191210140627843104918) (lf 16912449576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17114325167) (lf 16980353229) (lf 8121147479)) (node (node (lf 1053937981860438178) (lf 139652339056726) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 127008023109831) (lf 4280113054993776934948) (lf 4722938507099913306174))) (node (node (node (lf 1695903) (lf 14362001413) (lf 1695903) (lf 1695903)) (lf 12416508055) (lf 12396716465226540220432) (lf 62129722662957)) (node (node (lf 7969822190145161560200) (lf 13422960712) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 68723839311917) (lf 66526426865737) (lf 132507192074449)) (node (node (lf 15235063971) (lf 109963645616186) (lf 15235063971) (lf 15235063971)) (lf 106115557171377) (lf 14967038159) (lf 70926621139033)) (node (node (lf 11879702699) (lf 136354877866086) (lf 11879702699) (lf 11879702699)) (lf 128107668906183) (lf 135805726941351) (lf 70926889590849))))) (node (node (node (node (node (lf 1204357) (lf 3195139) (lf 1204357) (lf 1204357)) (node (lf 12819226795) (lf 138554169589866) (lf 12819226795) (lf 12819226795)) (lf 8560262142083443769540) (lf 9076843046387410583718)) (node (node (lf 270353) (lf 1089636) (lf 270353) (lf 270353)) (lf 1107989974287270038) (lf 16174948559) (lf 110016382146554406048989228)) (node (node (lf 10404368998033204142098) (lf 14630469649) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115557187757) (lf 16711885015) (lf 132507057660081)) (node (node (lf 8338730055520019054755) (lf 126456320278586) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 869299194305118384) (lf 122610245099727) (lf 4722911483303528562776))) (node (node (node (lf 1220741) (lf 3162391) (lf 1220741) (lf 1220741)) (lf 1080961229026328720) (lf 129207314768067) (lf 62129454227497)) (node (node (lf 14161240211) (lf 10200743943) (lf 14161240211) (lf 14161240211)) (lf 12953526453) (lf 14430134419) (lf 69826572574823)) (node (node (lf 12684861595) (lf 10200875032) (lf 12684861595) (lf 12684861595)) (lf 9298023808194401697964) (lf 122610379350171) (lf 974899)) (node (node (lf 56628003282983) (lf 139650862661696) (lf 56628003282983) (lf 56628003282983)) (lf 8338874188302428700867) (lf 122060556402896) (lf 8389615707))) (node (node (node (lf 900799099506311300) (lf 3342687) (lf 900799099506311300) (lf 900799099506311300)) (lf 12550824083) (lf 14027432133) (lf 136355549880520)) (node (node (lf 47830433718291) (lf 14630469639) (lf 47830433718291) (lf 47830433718291)) (lf 4501284809600976371738) (lf 65426780905495) (lf 140203907735759)) (node (node (lf 6375858207) (lf 12482723880) (lf 6375858207) (lf 6375858207)) (lf 140200686117051) (lf 51133398294557) (lf 8121131093)) (node (node (lf 58827831894059) (lf 16107044948) (lf 58827831894059) (lf 58827831894059)) (lf 56630151028807) (lf 15772475619) (lf 139104127525053))) (node (node (node (lf 253969) (lf 327685) (lf 253969) (lf 253969)) (lf 103915996881045) (lf 16040730831) (lf 1941613)) (node (node (lf 3246879172297385738248) (lf 10200743953) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 35738222026805) (lf 9076798002144061571222) (lf 62129856946257)) (node (node (lf 10805829789) (lf 12080283700) (lf 10805829789) (lf 10805829789)) (lf 2398355985748246003744) (lf 69825364451415) (lf 16712130791)) (node (node (lf 11879686309) (lf 136354072559706) (lf 11879686309) (lf 11879686309)) (lf 8486466157489704943750) (lf 4353927054535982596166) (lf 140204243271870)))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 1335431) (lf 1335431)) (node (lf 16040583343) (lf 139654083887216) (lf 16040583343) (lf 16040583343)) (lf 8560262142083443769480) (lf 62129454243941)) (node (node (lf 1319057) (lf 15704563818) (lf 1319057) (lf 1319057)) (lf 1515577) (lf 16174948553) (lf 139104127639757)) (node (node (lf 120409073885339) (lf 15435874321) (lf 120409073885339) (lf 120409073885339)) (lf 103916399665309) (lf 136903762043033) (lf 8892402629997261095088)) (node (node (lf 55528894275619) (lf 138550948364346) (lf 55528894275619) (lf 55528894275619)) (lf 869298094524989600) (lf 140202699579599) (lf 4722911483302723125304))) (node (node (node (lf 73735) (lf 3178785) (lf 73735) (lf 73735)) (lf 3557187619) (lf 1053962173263995074) (lf 66528037642313)) (node (node (lf 46730922074131) (lf 12080021511) (lf 46730922074131) (lf 46730922074131)) (lf 16711688377) (lf 51133264076869) (lf 61030076833839)) (node (node (lf 14832378013) (lf 109961363914776) (lf 14832378013) (lf 14832378013)) (lf 9298023808193998979228) (lf 122610245066955) (lf 811059)) (node (node (lf 15503515811) (lf 13422592072) (lf 15503515811) (lf 15503515811)) (lf 46734412161093) (lf 122060287901856) (lf 8523833403))) (node (node (node (lf 237573) (lf 3187075) (lf 237573) (lf 237573)) (lf 33538661834789) (lf 15906480325) (lf 131407546245347)) (node (node (lf 10268893331) (lf 15435874311) (lf 10268893331) (lf 10268893331)) (lf 103916399648939) (lf 4353854987594686316566) (lf 131407411994799)) (node (node (lf 14966595743) (lf 14362001448) (lf 14966595743) (lf 14966595743)) (lf 140200686117039) (lf 68725718556701) (lf 8389566517)) (node (node (lf 102815948431523) (lf 119861129461846) (lf 102815948431523) (lf 102815948431523)) (lf 118210990497987) (lf 15772442787) (lf 139104060407996))) (node (node (node (lf 1302673) (lf 12483338298) (lf 1302673) (lf 1302673)) (lf 846776247694688404) (lf 14966972615) (lf 68726792478821)) (node (node (lf 119307280507029) (lf 12080021521) (lf 119307280507029) (lf 119307280507029)) (lf 33539064504349) (lf 1777753) (lf 4169459615997977296944)) (node (node (lf 10805813401) (lf 126455917625396) (lf 10805813401) (lf 10805813401)) (lf 4722659249834531618848) (lf 69825364418639) (lf 17114783959)) (node (node (lf 15906218149) (lf 15704342628) (lf 15906218149) (lf 15906218149)) (lf 3837319128084159971396) (lf 128108608643271) (lf 70927023841401)))) (node (node (node (node (lf 1597603) (lf 3260685) (lf 1597603) (lf 1597603)) (lf 62125695672361) (lf 113813212455107) (lf 66528037642343)) (node (node (lf 1812127763) (lf 16644087928) (lf 1812127763) (lf 1812127763)) (lf 31339638497305) (lf 6107603027) (lf 1135039063399416012)) (node (node (lf 837756402579759250) (lf 16107044881) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115557138605) (lf 136903761928345) (lf 974965)) (node (node (lf 55528894341157) (lf 117660629778496) (lf 55528894341157) (lf 55528894341157)) (lf 13624713411) (lf 14967087313) (lf 136905708339416))) (node (node (node (lf 1122439) (lf 3211569) (lf 1122439) (lf 1122439)) (lf 1482931) (lf 6241755205) (lf 136905372803303)) (node (node (lf 46732801155093) (lf 12885426183) (lf 46732801155093) (lf 46732801155093)) (lf 136901614280857) (lf 4280059004650550607940) (lf 69826438291503)) (node (node (lf 1302559) (lf 10201366552) (lf 1302559) (lf 1302559)) (lf 69823350956079) (lf 999920078253867210) (lf 2023635)) (node (node (lf 57728185999399) (lf 136352864600136) (lf 57728185999399) (lf 57728185999399)) (lf 112713432342723) (lf 7181475939) (lf 2072701))) (node (node (node (lf 1417361) (lf 1089543) (lf 1417361) (lf 1417361)) (lf 2213861519564692815892) (lf 5436465223) (lf 131407411962059)) (node (node (lf 10671546515) (lf 16107044871) (lf 10671546515) (lf 10671546515)) (lf 105015911211163) (lf 122610110881991) (lf 140203773452463)) (node (node (lf 12819095703) (lf 15704342568) (lf 12819095703) (lf 12819095703)) (lf 17114325179) (lf 14832853149) (lf 2023543)) (node (node (lf 129205167055019) (lf 131955757547606) (lf 129205167055019) (lf 129205167055019)) (lf 127008023060679) (lf 4280131071041755430980) (lf 4722938507100450308190))) (node (node (node (lf 1433735) (lf 13422862408) (lf 1433735) (lf 1433735)) (lf 12416606359) (lf 1712209) (lf 68726792478765)) (node (node (lf 7969822190145161576596) (lf 12885426193) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35738221977645) (lf 66526426882121) (lf 132507192107241)) (node (node (lf 1335331) (lf 138550545711156) (lf 1335331) (lf 1335331)) (lf 106115691389105) (lf 14967070927) (lf 2023639)) (node (node (lf 4228259887) (lf 17046683748) (lf 4228259887) (lf 4228259887)) (lf 128106595147973) (lf 131407277777063) (lf 70927023808577)))) (node (node (node (node (lf 172037) (lf 3211535) (lf 172037) (lf 172037)) (lf 132503030849709) (lf 129206375243971) (lf 66527500754985)) (node (node (lf 14161191059) (lf 17046741118) (lf 14161191059) (lf 14161191059)) (lf 66524816023593) (lf 5839151171) (lf 1135039063399170220)) (node (node (lf 6241361947) (lf 16912449553) (lf 6241361947) (lf 6241361947)) (lf 139101174472861) (lf 4501428942933745877018) (lf 958515)) (node (node (lf 98967120789636) (lf 128655746220096) (lf 98967120789636) (lf 98967120789636)) (lf 14161600707) (lf 14966988961) (lf 1121531562716496056))) (node (node (node (lf 40134926082057) (lf 3178833) (lf 40134926082057) (lf 40134926082057)) (lf 1532083) (lf 14027432139) (lf 1117024664621465800)) (node (node (lf 702645114753925252) (lf 688135) (lf 702645114753925252) (lf 702645114753925252)) (lf 33539064487963) (lf 4280059003001081724948) (lf 132507192090799)) (node (node (lf 2080595991) (lf 136349643374616) (lf 2080595991) (lf 2080595991)) (lf 11732417495893935505438) (lf 999919527894007962) (lf 1728691)) (node (node (lf 3837138962656239321096) (lf 14630469716) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 112163609419908) (lf 6913024067) (lf 4722929499901061333084))) (node (node (node (lf 1417373) (lf 1089553) (lf 1417373) (lf 1417373)) (lf 4279914870218672078868) (lf 7449862223) (lf 1071986469458690218)) (node (node (lf 1253401) (lf 16912449543) (lf 1253401) (lf 1253401)) (lf 855787295844155546) (lf 118211661586583) (lf 9372026984762365821102)) (node (node (lf 1318945) (lf 17046683688) (lf 1318945) (lf 1318945)) (lf 17114325151) (lf 16980353181) (lf 8523800679)) (node (node (lf 11879686315) (lf 14630551642) (lf 11879686315) (lf 11879686315)) (lf 7896134315035445444742) (lf 4280131069392286416932) (lf 4722938504900890050622))) (node (node (node (lf 1695919) (lf 14362386518) (lf 1695919) (lf 1695919)) (lf 12819259543) (lf 114912858317001) (lf 68727060930637)) (node (node (lf 1269787) (lf 688145) (lf 1269787) (lf 1269787)) (lf 68723839311901) (lf 48933972287513) (lf 132507192074417)) (node (node (lf 11476983971) (lf 12482936890) (lf 11476983971) (lf 11476983971)) (lf 106115557171361) (lf 17114587351) (lf 70926621139001)) (node (node (lf 11879702695) (lf 138553901154406) (lf 11879702695) (lf 11879702695)) (lf 128107132035269) (lf 131407143297191) (lf 70926889525313))))) (node (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 16040452267) (lf 139653681234026) (lf 16040452267) (lf 16040452267)) (lf 7969930299079227113608) (lf 9076870068535266164902)) (node (node (lf 401425) (lf 15435874309) (lf 401425) (lf 401425)) (lf 1107986675349635222) (lf 14027432137) (lf 139104396091627)) (node (node (lf 87421711769747) (lf 14630920282) (lf 87421711769747) (lf 87421711769747)) (lf 106115557187741) (lf 14564384921) (lf 132506789224625)) (node (node (lf 1351717) (lf 128655343566906) (lf 1351717) (lf 1351717)) (lf 869299194305118368) (lf 140202699612375) (lf 4722911483303528562744))) (node (node (node (lf 1351813) (lf 3277079) (lf 1351813) (lf 1351813)) (lf 1080969475564863632) (lf 981897982156300482) (lf 66527500738633)) (node (node (lf 7748434236364146507923) (lf 10201653272) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12416622745) (lf 14698569923) (lf 69826572574799)) (node (node (lf 14832345243) (lf 98966247473176) (lf 14832345243) (lf 14832345243)) (lf 9298023808194401697948) (lf 121510733439179) (lf 1007715)) (node (node (lf 10846892702916925472774) (lf 13422461000) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1613893) (lf 999920078052524192) (lf 8389615675))) (node (node (node (lf 237585) (lf 3309933) (lf 237585) (lf 237585)) (lf 1482805) (lf 14832771277) (lf 1925227)) (node (node (lf 47830836387863) (lf 14630838362) (lf 47830836387863) (lf 47830836387863)) (lf 105016045559987) (lf 4353854988144777773126) (lf 140203907735727)) (node (node (lf 10805829787) (lf 12885426216) (lf 10805829787) (lf 10805829787)) (lf 12953575599) (lf 68725718605901) (lf 8121131061)) (node (node (lf 10994736874783114616866) (lf 16643981396) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 56630687899719) (lf 15504007363) (lf 16980476124))) (node (node (node (lf 385041) (lf 1089576) (lf 385041) (lf 385041)) (lf 846777897163571364) (lf 13893198023) (lf 62129722712165)) (node (node (lf 3246879176145877762056) (lf 10201735192) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 35738222026781) (lf 9076770979996205891734) (lf 62129856716849)) (node (node (lf 10805829785) (lf 117659824472116) (lf 10805829785) (lf 10805829785)) (lf 4722659250934311747632) (lf 52232909938719) (lf 16712130775)) (node (node (lf 12685025453) (lf 138553095848026) (lf 12685025453) (lf 12685025453)) (lf 1646665) (lf 4353927054535982596134) (lf 140204243140798)))) (node (node (node (node (lf 1597575) (lf 3178765) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715651750) (lf 138555109113976) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 8560262142083443753096) (lf 66527500755045)) (node (node (lf 1450129) (lf 16107044869) (lf 1450129) (lf 1450129)) (lf 35737953542185) (lf 8855378520966094717072) (lf 139104127639725)) (node (node (lf 102815008776339) (lf 15436226662) (lf 102815008776339) (lf 102815008776339)) (lf 139100906021045) (lf 16711885001) (lf 1085498367919390896)) (node (node (lf 29140078370853) (lf 139650460008506) (lf 29140078370853) (lf 29140078370853)) (lf 1597507) (lf 140202699579551) (lf 4722911482203211497528))) (node (node (node (lf 188423) (lf 3227943) (lf 188423) (lf 188423)) (lf 3557187603) (lf 1679437) (lf 66528037642281)) (node (node (lf 46732801122323) (lf 12080701492) (lf 46732801122323) (lf 46732801122323)) (lf 16711622809) (lf 51133264076821) (lf 69826438324303)) (node (node (lf 12684861589) (lf 10201235480) (lf 12684861589) (lf 12684861589)) (lf 1564735) (lf 122610245066907) (lf 679987)) (node (node (lf 15503581351) (lf 126457259802696) (lf 15503581351) (lf 15503581351)) (lf 55530505183301) (lf 120960776274080) (lf 8255266907))) (node (node (node (lf 368669) (lf 3219847) (lf 368669) (lf 368669)) (lf 33538661834773) (lf 15906611405) (lf 131407546245323)) (node (node (lf 10671562903) (lf 15436144742) (lf 10671562903) (lf 10671562903)) (lf 103916399648923) (lf 122610110882003) (lf 140203773485263)) (node (node (lf 10671579287) (lf 14630469672) (lf 10671579287) (lf 10671579287)) (lf 140200686117023) (lf 12839352759550854397980) (lf 7852564565)) (node (node (lf 129205167038635) (lf 14362116182) (lf 129205167038635) (lf 129205167038635)) (lf 127007083520195) (lf 1053968771877191842) (lf 139104060407996))) (node (node (node (lf 1433745) (lf 12885426181) (lf 1433745) (lf 1433745)) (lf 846777897163456660) (lf 16040714439) (lf 59930565189709)) (node (node (lf 119309428007061) (lf 12080783412) (lf 119309428007061) (lf 119309428007061)) (lf 68723570860085) (lf 48934106603593) (lf 4722875450107926020144)) (node (node (lf 12953329821) (lf 128654940913716) (lf 12953329821) (lf 12953329821)) (lf 106115691421881) (lf 69825364418591) (lf 2089207)) (node (node (lf 15906349229) (lf 16107044964) (lf 15906349229) (lf 15906349229)) (lf 3837319124235667931144) (lf 128108608643239) (lf 70927023841393)))) (node (node (node (node (lf 873787397950718084) (lf 3293453) (lf 873787397950718084) (lf 873787397950718084)) (lf 62126769446953) (lf 120410416455883) (lf 62129454243913)) (node (node (lf 10134659219) (lf 16912449541) (lf 10134659219) (lf 10134659219)) (lf 66524279119913) (lf 5704933443) (lf 1135039063399415980)) (node (node (lf 981871590655615122) (lf 16107315312) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557138589) (lf 1117012018962432152) (lf 1007733)) (node (node (lf 99517413499043) (lf 119859653066816) (lf 99517413499043) (lf 99517413499043)) (lf 14161584323) (lf 14967087265) (lf 136905708339384))) (node (node (node (lf 1237127) (lf 3211577) (lf 1237127) (lf 1237127)) (lf 12550840499) (lf 7315497029) (lf 132506789404873)) (node (node (lf 46732801187861) (lf 12886007872) (lf 46732801187861) (lf 46732801187861)) (lf 136902151184537) (lf 3394597273064513765396) (lf 132507192090855)) (node (node (lf 2214846487) (lf 126454038577176) (lf 2214846487) (lf 2214846487)) (lf 69823350956063) (lf 999920078253867162) (lf 2023603)) (node (node (lf 26940786647049) (lf 138551887888456) (lf 26940786647049) (lf 26940786647049)) (lf 918844288368394372) (lf 6778806339) (lf 70926889492573))) (node (node (node (lf 1679505) (lf 1106053) (lf 1679505) (lf 1679505)) (lf 4279914871868140961828) (lf 6376005711) (lf 131407411765419)) (node (node (lf 14429642899) (lf 16107233392) (lf 14429642899) (lf 14429642899)) (lf 102816351084699) (lf 122610110881943) (lf 9372026984762366017742)) (node (node (lf 14966579351) (lf 16107044904) (lf 14966579351) (lf 14966579351)) (lf 140200551866543) (lf 139103053766861) (lf 8523817079)) (node (node (lf 129205167022243) (lf 136353804124246) (lf 129205167022243) (lf 129205167022243)) (lf 127007486173379) (lf 4280131071041755430948) (lf 4722938507100450308158))) (node (node (node (lf 1695879) (lf 688133) (lf 1695879) (lf 1695879)) (lf 12819308711) (lf 62127843418185) (lf 68727060930661)) (node (node (lf 7969822186296669536392) (lf 12886089792) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35738221977629) (lf 48934106505241) (lf 132507192107217)) (node (node (lf 11208532131) (lf 139650057355316) (lf 11208532131) (lf 11208532131)) (lf 106115691389089) (lf 17114587355) (lf 2039929)) (node (node (lf 4228243495) (lf 128658296356966) (lf 4228243495) (lf 4228243495)) (lf 128107132035271) (lf 131407143526599) (lf 70927023743041)))) (node (node (node (node (lf 303109) (lf 3244303) (lf 303109) (lf 303109)) (lf 132504104607919) (lf 129207314784459) (lf 57731273269289)) (node (node (lf 10403111059) (lf 1187847) (lf 10403111059) (lf 10403111059)) (lf 66524816023577) (lf 5839151123) (lf 1957999)) (node (node (lf 6241361941) (lf 16912621692) (lf 6241361941) (lf 6241361941)) (lf 139100905971885) (lf 4501428942933745811482) (lf 1007735)) (node (node (lf 98967590576260) (lf 131954281152576) (lf 98967590576260) (lf 98967590576260)) (lf 15235342531) (lf 14832836817) (lf 136904768684216))) (node (node (node (lf 79791760533807327459983364) (lf 3342673) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1466531) (lf 13758980293) (lf 136355549880550)) (node (node (lf 810733704834072708) (lf 1106004) (lf 810733704834072708) (lf 810733704834072708)) (lf 4501284810151336230938) (lf 4280059004650550493204) (lf 140203907735783)) (node (node (lf 4228112411) (lf 138548666662936) (lf 4228112411) (lf 4228112411)) (lf 12953575611) (lf 1810525) (lf 135255098540210)) (node (node (lf 3837174991453258285064) (lf 819284) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 1630279) (lf 6913024035) (lf 4722929499901061333052))) (node (node (node (lf 1679517) (lf 1187973) (lf 1679517) (lf 1679517)) (lf 4279914871868140847124) (lf 14027448523) (lf 1071986469458493610)) (node (node (lf 18143619768341) (lf 16912539772) (lf 18143619768341) (lf 18143619768341)) (lf 846779546229620890) (lf 122609976533143) (lf 9372026984762097385646)) (node (node (lf 35736342749209) (lf 102266661453876) (lf 35736342749209) (lf 35736342749209)) (lf 9371810785588751483038) (lf 1135028616763637916) (lf 8523800663)) (node (node (lf 11611234469) (lf 126458467762266) (lf 11611234469) (lf 11611234469)) (lf 8486430125394151096454) (lf 4280131071041755185188) (lf 4686022498755334094910))) (node (node (node (lf 927837191354318982) (lf 14630469637) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819161239) (lf 14027448525) (lf 68727060930605)) (node (node (lf 50031738724379) (lf 1187924) (lf 50031738724379) (lf 50031738724379)) (lf 68723570810925) (lf 66526426865689) (lf 132507191877809)) (node (node (lf 12013854883) (lf 117660227125306) (lf 12013854883) (lf 12013854883)) (lf 106115557105825) (lf 14967038111) (lf 70926621122617)) (node (node (lf 12819243183) (lf 139653412798566) (lf 12819243183) (lf 12819243183)) (lf 128107668906181) (lf 9076870068535266394310) (lf 70926621089857))))))
set_option maxRecDepth 524288 in
private def p2477971 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d86318862312a12d7e361871096bb023404889030a0a16b25a2cb451156255c4a4807f0c2e1b4c4a94b4596ba18c430f88d7168a27e25aec8bb136601fc30c86d3135d2d465a889ee96b72d6c5ac88fb0c56242a5adc8750c5622125accb550d261a44527806316af0c743e54b558f8e1f2418d8a4e96a70a5401e80e696a326cc3158956969f2d3c4d7862b12a52d3e30886131291293e2ac8a4e969b0d2c3f34b4b8a2216b25a4c31904d12d1e1e985fe968b1b4c03f4b438a7e12f25a0c59701e52cfe2bd85a4967b0a743c34b3b8eb62a7a57ec12d089e2bf259cc71304021c2259bc73d05092cd630d878496671eb43ec4b318af60f442744af38d8217fa570c7470f0d2b2e3058786958f1a7c3ea4ac589da1e3255fc1ad050d2ad63ad8786955318cc3c64a9b911619b4441489b8c521e1a43dc62f0f0d219615a879890b317142ff48398d7229aa19ec06b067a2084424883890a311fc22840019536224c55a8000904b1594071c3330fb1000600080e315c1058e3498137863e1f22065c75b0b761854026c3c70bc900060718a9b112621ec0b18775104a0a640268859003a006c000885101ce04dc065482585321d1c00e801b104a226c432882d01ce05742be8acb157e221a432c01f003a2aa2416c29915ed209614c87471589058e54d8893156a2a6c449816305422192391c7570f09058e54d88930e4621bc061886910f61dd4566834b1136038c00e801b02c61fb444b80e702ba2bca0b1ca9b11261c8c43780c310d221ec3ba8acd06962cc444d40cb8196058c412884d10591c8e54d8893156a2a6c449829f10f61dd40718021003a006c599889b01ce05742be88771596221c563872309752b2e3ac87890f161ffc30d888f159621ca599ca9b11260a7c0718ac58eae2b12598c0e308b31d5c3c4445788ae1162597c3d50819211611b830304cd208e422880b80d6202c4114ae584562ae254dca9b01c62b92544c74d15112cb639d865c96570cbc3ec4aff89422bfa54dc87b0a0a030c071887b10ee1d9c3cc8a9b0ea60aa44344b1f8eba2c7a54dc021003a2a6a594c30f0f9912fe08982e081c7038c25f4b2786321f2a58fc6b30fa92c4635287d481c7038c2768b11163d2c962be87e696471fc43ec4b1f963e21ca590c2f906d12c7e27e8876963b1a443894b1b8d222bf258cc76f06962b3258bc6a5162b16cc2f245df878e16cc2f445d98bb21c642ef4ae9867e2ba2589c23d06aa0b6a572cae515c12c463b4801f00361e643ca82ad0c1618ec432886f111e2c3e10b81c2961b1634585c6d30fc52c261ea85fe957b1f9455e87e6960f082403f4b0585521e6222cc4590fa92c0e1598798960315843ea4a9b89762a6c248887f15ff15cc27244bf897e224a57ec69300c52bee31d8794897f13fc43b445d8fb211743eb44b7896e1c6c25f4af98e821e22414c84f10512bde3a3878895eb18d40d84af380320c6411a82a5071a099c14381e502ee066a578c2e304a92bbe35387d495db0c64152838695d70c3c16d4ae9847a0a12573c75b0f112b9643b874f11052b8e2b287d895c3008400e8adb10ed2b7e3628add890a1c3a56dc49309752b663b4823505520a1256bc2e90f812b5635f87e495a70f642754ad18ece2a82567c7670a0a15f42d684e509d2128c230879507ee0f7a54dc021003a2a6a566c235054a0a12565c503159312342d64ac78afa2afc55a8788957f1ffc55f888e958b1fd43c44ac38e8e096a560c4250a792afe35f87e2957b163c363807e95770c6c0314ab9803e007412d4ab78fea1e3255ac74510ed2ace1df83ee95631ffc3c64aaf8e861e2a556c7430bb52aae2c384ea878b0f142f2482f909620ba38ec2ad0f2d097e3a9825a84ab095438e825e95531c9412d4aa78796131c22e85e4954b0efc2634aa385661e5a550c5050f292a7e3a2878a953b1d8424d85630796131a54dc49509752a6635f8710952f0c641c64a95846a1da4154828695271414548c6350f292a3e18c87c8951b1dc41ea86390a12181439c84e695171d1c3c54a8984560bbc12b4a878fda1e1a542c74f0762176a541c5b30bad2a063b18a7f8a261e6253ec7af092a1cc2532c44114c929b62378a6c94f7075c3314a798e8a1e1253bc6b70cc529d63b2873e94e71fb4538c7570fad29be3368a6894db083403f4a6b8ec61f8a534c74d05f21fc43df4a678886078c0314a6588861f1a531c73d059e14da530c35906ae01fa52fc6c50fc5297633385d4945b28b40014a5b815212e252cc2db02b214da52bc1130a6d29561d886230ba9294e16d87370fc9294627784b49483000c0ca8a40949f155c0314a4d862628ea525c65d0cc607bc2218062903b2074408c051100f201c4084a498d42179a400c8010005291e2e584250cc1291605b8a43800629060288801109a203a51fc6210bad28f603584791036213441e4a3b8d1e1a340314a39846e0c0c16d4a378e8e095a51ac67714670be43df4a3187aa1382517c7610bc928b60358805109e2072515c81d00d528a607e80a9014d1e3e1cc83950cb51e363c787150f19289e25184a5002d289606984e694471854510c7590f0d287e3a186210f0d28763a287889437270430a89c4943328644f889fb0c1a282250cca1913d618544f74a198c1e18844fc4a178f0a28563a18745137d) (q (ReplayFast.packedGroup 6 0x15cc4838495177e23bc2c98c1f184a23da613c5b30e6130963a2853f184a239c27f8b90984b02340458c2381a60aac07c4c218e8a308260fc75717f615cc48388ff092a164c29f87f50526307a5dfcbfb11fe164c60e8bbf1245308627f878a983f1d1460f87450122023404587870f12182c27d88fb081a103c26f83a701e602a425e4bbf8eae02340458bbf11ee1fd4610880311ce034c07c48038e8a13fc4014c218e8a0a341538c1f8f1213fc4734c1d97f6015c02985730abd306e60a88f6971f1d845c74c198022004c2e74c178ec2124c5c74c078122022c03888a300ae217c1f283bb08112ff630988ea97f723fc481859317fa301c5fd891b11ee1d142788c17182b2b9c3fa8c151245305e046808b051a0a7c07c88e6982b1d6c048808f0f162b9c30587ff122e303638886bf121e3006307890a97f723fc4818c07123613c43ad874517fa14fc02b805317f6239c60a85771822157c3c58c0d0c160244047808d06320e243f088eb0e22300260ac90309e21d6c3a2807100da248c2c88553123e1fb43c48c13854223aa608c08f011a0a345c34bfb89e21d14046808b17f5301e6038c0f8ed21e62606cb9311dd301e48188ff0a7e301c15788e69817064c12d4c0989de2f72603cc0517f223ba601c19304a92ff606188ff1206124c2b08bfd11fe14fc2b08c0311de1d4c4818c0711ce13cc5c94c07811a022c029885f019a0abc05f80fa9807030c4818c05123613c46014c058ed22c12601c4930eb613225fdcbfb01e53006317891697f313cc5fc4bff80da228c05080da97fb246c3ad84f109912fee0548bdc97f31d4c5c94bf78122023c35c86870e1d2fd610b86ea97c70ec425a4b9792262e5c04085b517c52fce33685d697e315dc2d54b978102244c2da85d70cce245c31d8b9711f52fbe24984b497db1a7c2f24beb8d461f525f4c4a902292f9e2da8be58cce175a5cbc081122616d45cb85d712260244047807100de199444f86350dc21c3a5cbcbe5175e02044898091011e1d8c3cb8635121e0f1c54186650e1e1a7c5cb4be58102244c2da879317c7227c2eb4be188122f7e1d384ba97bb124c25c4bdb809a243a5ecc4930e612f5e3058635171a243a5eac1ad0c112f4e0d6860496f70244045860b0c562dea5dcc5530f9528fe3a18a3e976f10a429e4aab8eda2aaa5c6c3c715eb1aac2f240e187621772040cbb9123602045c688eb032623bc2768bd30152141448180e111ce145447f88fb0e9e0d9624981b7876212ea070c8f711d62f4c054818709da01bc451805310be037414d8bb7046a030c13382e30ed22a5414281a1065e1e5c30581b701c2070410b80bd122e004457a41b78536039c0db836497a7061c5e8c23504d52e365dc891b171a0aa44774bb789da039401e8bb681032ee448d808105662f42040cbb9123602045e7c7690f2d020648981871772246c04088eb032623bc42288f30f62023c046805700aa0e341c58319123e1a6c5e78635122e2f543518bd297ab0cbc1a589230fde1f5a5e9c34b12452f3e5dc891b0122023c038806f179e245c387834b0dc12f3e3718b898a1e1902040cbb91236061c4898bcf010223dc5c48bd191de2e360c988ea97131c542da82b31712240c2868bab171a0c645b8891e9713023c046875f171102065e78bb912362f4448b88eb01022ede28788fa898b0aa411a8266810306440c584ed0a0a144c48188ff11ce0ec401e83ef07e62edc262847701020a6c0724bd19772246c5d7850512052f3e5dc891b179a245c5d789030a1223ec31588ea979b18944754bc78e861d643078784977313b45dc88f7178e1d0c5e68bc90f152f3631488ea978f1d543ab87590eb6248c4878903178e2f243c68bcb8c16188442d4bc9853a23aa5e3c7ff122e1afc5e1c57d0fc52ee65dc8bc311d52f1635585e69787064c5e0c8ef177f0c64047808d177b0a941c64bb9811e023448f88eb03262ee4477875712460d2c152838a97770a843c64bb98e86023c04686290f161e1414687ed17112ede1d483c107dd2ed633687be976716d433783b30ba92e36029885f04ce09bc11d80bc953318d43cb489f8122023c33286671719216e54c89168103227c42d8081015a02cc5214bb1830206c25d7c75f0ec2248c4878bad8c6a2a625d5c50911f60ec447f4ba98e8616d433386210ba920164278804903b20740354ba7811e02341498b8711ed2e96058825895b702d456d4ba38eb21e2a5d0c1a10bcd2e7e149822b05ca28da54cc091011e2a625cec6bf0e1d203e407805097370244047860b0c422e325ccc19315092e5e2da8091011e199433389170e261afc30585e5121d2e5617787c09727124c5c8c0b50971200e14f87889003200c4004b8f878e131a5c5c08f011a29e43c587fb0fda0a345c54b8d8e26245a5c5c8f71713248c5c3c34b07152e1614b8a8a970702d412c4b818b6a2dfe3368b6896fb19a43de4b7b881223ea5b4c3b10ba9149e39f83a116d2149c3e34b798fee0ccc3ed4b778e4a1c545bac0b503260a5412d4b738b6a2dc633685d4864f0e5421f83ba864b0c9c02e832495770c7455d4b6f8942157a5b6c6c3035618025b5c16f0aba16a25b4ca65084d2bce1ed8af296cf113c031855d0d352d9628289ce96c7143c28289a896c3112c1dd4b5196a22d844a486251359) (ReplayFast.packedGroup 6 0x2a4431a87e50b1e13543038b0580722c1a530c767199a133c5828ccf14c200dc01c8ca986aa32a2667c6c706ae1f92582c505160933362c68a5e960b2c143e487670f2a1bd46634cb98ece142457d4b058ece133c66386c50d8e32e435f82e3199a0c6c6678b051195333e3b3807f0b1e1f9c567c14b02aa2b3a582cb05116d33366668133048e0c8c2be8767169933363b38cc70f8e1bd45504ccb86ba1f9a664c4a10a6d32e6114822b1971331e2be8c6c976302d40734b0591560a3c61888be89af1d4c3a889be899f130404780910e462fdc3e3890b0cca331c6368c2b0e22243c30588eb099e2fec47744cf80de228c3b38b050f26135c2678235050e2ec439f4cc78cca244c2da87670dea1e545d5808111fe1d3c2ee4cb99992298401b80391971298603f8a61198d3326459807f06ba331e2c787e6998b05542754cc38a6e14e41d08428998316cc2da89f6997f064c2eb484d8f6232f240dc84d103532f6115873097970e5421448219916247c655891b0a4e243c41089230ed62f2c3fc87e30d7e245a5e5cbcb1956246c391875b11fe32162788a789797243c4108923121632ac5e5891a9043243c645891f1956246c48587430e461d6c29f87ed0f4223fc2788821104f1d0c3c248218c1618846428916819301ac06488211092209a65dc22b04ad32e61aa828a996f1d842634cb5982e23ea655cb870aa632aa659c7630f292d763d18b5c99631e843de4caf8c1a1752655c91f0e46149c29f88ff0926024404685ad09da143c65588fa995b124c655c90b0e962f8a654c23d0515329e3a58c4885af0b5c39f4ca58d921f8a651c49318c532863a78b68993f1d943ca4c9d847a1cfa64dc74b11fd2d7633687bc8e471c8c48d852716b932663d08c40992b16cc3098c368e47240c39189230eae322c48f87410fda32543c28527012202342d6850311f6325e31988ea88b31fb43a08458992b1dd45c384a10a4e13b427280d311ce13fc47f4b8b978e243a391cb870aa6247c3a08723122e149c048808d11fe16b463684ed0a061afc47d890f0eb2186c5c54723970e154c3914c938f521f5a32cc65905c131f635286a3121e17144894b8181460452391c8ff18fa13b4293891f0a0623ec649890f0c5a1fe43a2890b1702244c64a8723124532563648c6c992718b43fc874518fa13b43ac8784992308d439f4c8f8b66323633b8b689917154c5c34c898d7e1dac3f14c87811e02341978c5095231d945484b178c1a1d7458b4c858f7a024404786650cda1c3435b8912990714043c24c81865e0a0a63fc5010f192e1e5c38c7d8a4e31ee048808d0b5931e631684fb14f131ae3b684e098c3109c3304b87920e149c29f8b8712062d74281891b11fe23ec630849518d6242a63bc7570f1531c619987d698db1db43f14c6b89da2f8a5c3c4ed120e14fc24d8b871236143c47f88fb1216318e3a78be2952f023c04682b3152d30d6008801509552e1e48384ed0a4e014c02b875b18c230d42b289230abe2e1c6368bc118e1312e2da85d6970f2e1c5edc76f0fc52e1e3ad84ed18c6144447d885b18960a345c388f70ffe2f6c48b4c4b91f6216c625481f903e01aa631c4ed11ce2f0460d84ed18c6245c6358615121e1dac5a64c6b9782312a631cbc10eb613b46068c6298971d6c3c54bdb8d3e1afc6258bda98cf18b43c24c3598c2241c2768c6712461eac6358ae718c21d6c27687f30fea1fb448b88f7123e30d4639c60b0f1530d6048808f011a1c4c61a87c50d3e0e24637c32f0fbd31ae633892318c213b4483808f011a14fc1468c6b11fe2f04473851111f631bc3fa88f7071a0c64477829711d531be24d875b096a131c1f58a7897830a7c14c8bc111ed319e6338c7318dd31d660888f698e70a34630875b09da2e1c47b829f18e3239c28888fb10b61e12637cc6718c231b62768ae698cf319c634cc69181a245c31788ea98cf241c24d84ed0a4e0a343b78b870fc623dc14f87ff11ce245c2888c6711f531ae02980570abd31a6630875b09da1e2a633c6bf18cb2e3c4874c638f1631863a1890a981b0244047860b1819317e24d84c898bb1aac3ea4c5b8e86175a42dc60b0c3618b442d890e976f004c0898bb696fb1e8c5be4c598f461f0262bc1870bad31563d287c098a7023c046834b18a30ab41c54b958f4e2e5256bc7a715ad313e17787c2989b1d0427c8ae698971afc35c890f0b76244a624c6770f79311e11b82da988b2cac1c54c43867e23ca620c2f90e9a1f025c3c08f011a2e1a61fc6a1187b16ec2f24c3b847a0b6261ccc190e7d2fee3a881931505149e5fd857d0a4d30de0c985da986b024404787109857024404786350e212fae3d48bea983b19942ea4bbf816a096a293c923183a2fec47f85610b2615cc48387ab177e246c3b387990f2a149c60288ef185623aa619c0b509fa0ec425b4c2b921e242c2d9860b032630ac48b863b150a23ea615c90f0d4a1d7415688f70fee1f52614c3b1144f13f425a45278ece1e5430580711146217c31c863511f6245c475890b1856199433389130b8a30cc114873f0a4e289c33081d711e608ac6144c338f321e54305863911f623ac4858c2b0cca1f24171828d185230c63a78c2f8326095a616c21706cd30ae6128193185330144774c258762176260fc1930bb12efe47f892317f6))) (q (ReplayFast.packedGroup 6 0x27a26d9c7c70f960c7451d41c1834207026d8c3b3096936be1718cba9b5b36b414e8293128536b64a3829712c136ae14b8788966b0b9459a4da98f5a1eac4c041cb8396197a6d3c58d0b1e003a6d2c46308da10326d1cd8b073e139a6d0c1d70d2d367e4fa8d9d8c5225726cdc207041606126ccc1ab0c11365e0eb8d270cb93656693865a9b2701f42348663146a07626c8c6370bfd363e3d387a3130d363623684690749362e01d803709cd362623683e49b0f1e943d189e0978b16ec3ae8bc49b0336046c2ca070cda27d26c1c153022936065038d7d13e92dc66608b709aff22bc4298d7d8b6a17526b5cd6b140219b44f74d7b804e00941354d798b9a08e439f4d778f4e1e844c74d7582ae036a6b9c5c70bfd35c6312862f13e135be134826f0472066a6b6c08b008935ae334867713d935a644a891b00c5359e06b82849acb1e943d389809ac708940f48d6183ba19726afc6010c120fec3224d5d80be04526adc03b007218226acc65b146a1a720ccc17903312ad63178ab49aaf0abc4934c8f83262a225fdc2af12692f5e135826903d6066a5dac6390f352cd6115828f185d29f621283a4946b196c0f186628333077c0cc48e383222a0a46fc74f14f9236e3ac8b3489ab1d3c26a48d78e96323a469c4ef182d233e3fe8a3491971e8c5da48c78e822a1a00bc891002d230e43e88c2917f21e445f48b790e222da44cc899118d22ee44a88ba9167227445948af911a22ba455c8751155229e43588a69147218c45148a191122282429c88510a5213e433884e909721b442548499102212242bc77317f501fe42f807e9077217c41d483190ba20c201ac023006900ae42a802a9033006440c404580460112021c0230085006e041801a8083020c020401b805a006a020c02d008101fe42b807e801f003c03f400d801a01fa005c00b00fd005e46b80169187230c00b48bf917e005a45bc8b7002d231e46f80169177236c00b48b391c6005a457c8d3002d22ae45d8016914f22bc00b48a3914e005a450c8cf002d214e4658016909f22ac00b484b9166005a424c8c7002d20ee45180169063228400b407580ea005a039c073002d00ee01d8016807300e400b4035806a005a015c02b002d2066429801680ef01dc00b4037806e005a028c83b00a1202642488088007212c0014815909e20c2028c81900a1204e40980509013205402840039012000a53dc5cd14f529f62da8a7c95fb1d7c5eb44d58c221352553c761154d1ca60468afc814b1c9439440a381460292647c617191d35563fc8a1e98430a646104bb789522eda51ac749146929be3d18a6e9a3f1d3468f4ceb825e33aa66ec75719b92de63d68b78976b1d245da40cb8d42032a543c757150d33a63068ce899c71dac56a4cdb8076336a5fdc23f19c52af61558abc972b1d345ca4aeb846e2baa5d9c61317f52db62e48b6c974f1d3c5d94a77851a2e9a10cc087043111e62e28a76834f00c40d3403f811211e200dc01b007d11ee044847a8083006c0204a698f4229a2539c7a114e5354e1598844969b1dbc5a64b6180522d821f2c03b07c90f7601d83dc87c300ec1f043e380760f8a1efc03b07bd0ee601483b8808b00d4022448f8122123a05ec025017902fe01280be844b023c1124223811e088a113c08f044d05ce0468172808700d40214a6d807629b206dc03701b5030601280c0833f009c0cf41b1807206c21ddc02907750ede01483b6877b00a41de419b804e066a0cec027033906660138198979710fc5e5432780520c9a6a8c0610659353e31087849a9b0cbc3eb4d4b87b618226a4c5ab0b4a05c428b4d47937635161e38565093632da6a1c6870f91350638584650e2534fe3a38a229a7b0cbc69b4d3b88461714365865a9a73108c2394d378f421f5a69ac3d50a061012579c77115e534ce2b287d496131dc45844d318aca26f2697c121070d34b63b187e49a57054c16d4d29891616aa57ec7c915fa1f2a693c6890d16018a692c1cf05b1206e1ed847280d7206c0354d2383c6076a690c5810fd130f61e38c3c9a3f02c418082589087047c12c481780a2210c40b4d1d8aca346e24d84c69a331cf416d4d178ec61e5a68ac5050f31344e286879899e70b8c6794d1182de0e22687c7a10f7d20164028002900f01444038834965b2cb416c4d0d83aa0b62685c0a904b1342618487c89a0f14543cf4d0589f21e2a0bfc17f02fa0b62681c5150f3534060ef82d899ff080c1704cfd83ae0b62271c73509c533ee2b084e099f30f342704b258eda2c9267bc4a10e7d2cd627a8b3499eb13d43c24cf38cee1efa678c57b09c133be24d89bc99db12343884c398342030c140469785c20b640928a4a8d2b1a540308696814b029461c4ceb82621f2a674c5b30eba1a942f34ce78c4a2fd2672c9ff0ebe2742671c1ad0515338602f805d0d310a2629a81ef024a2994031428185121cdc1404cdf8ade1f625e9c5c90ee62f4a66ec7f30f0d1ca639487d699b70d4c5364cd98ab615740314cd780be01841914ccd82b20d7a567c26b04ce04bc05e4abd8692033c1424a61930e0ba44ce44d58b662da2267ca61099e00dc01c8a95115d133e3b38ccd099e2af426a86c7198d13562678767199a1354567807e99ab1d3c25a4cd38762334601e83ee960f125463144d58ece333426786bf1912) (q (ReplayFast.packedGroup 6 0x255c4a4862d1ada28f44a68c231906249251ec95912ae25243168cf483e731ec4ad895712b222a443388eb11d20f9c76585611bd225342818b6b1c26253c2b4856b12a218844a581f312aa1a8c33386e91d7e2e9c51e4ecb92ae1eb46f4894d1ac63b2c3ea4ecd9b6615740f94ecb8eea140c43388eb0d3e1a944a983d50b8a18240d781ad1d4e2dac0f94ea78afe15ec4144de9929613c46a789509bcf02a425d4d6397d6255263dcd631bce358c6f48ea71ada1eb41158c7b1cee26d43188ecb13ae3ab44e389f103263b3450185b515093b364da86311236225471f89e50ad615a448c88d91126399e3d68e671d4728ac7388ea29ccf0bac7048e6710213b2e48d88950aca27942a989f1138e124c6d98dc314053b2604480870de11c8e04680910e4616aa75fc7ad06723a8a75ece2b032624226ffc17105560e1a483c08d0122241c2a985aa98f739dc63d89d713e2064c6ff89c69d5b0a54611893c9bff35b41158c231bfd31ee5f58e771406271c4da84ef09261eb43ea869f0d4a27ec5528ebc8a4f31ec04680910a4e16ba6f4ca0913660a5c6f44c2382e2141c6114d639d5a08ac6b185611d7e39dc44a891b141e3b244eb850316d627c46b8819303e62f9c5014e138aa6384a764c5610aca27942a989f1138e064c76485111bfd3b260c985a902e237fe6ff893c83e736cc702831b19b106fe0e181bf03e60862760c9c509e236aa6b1cebf1d4e1eb47608e77127a05c448d88950fb21f545f5832f0d3e1a9450182ab070e27ec2e2838b063a292c0fd8d629d8b014441f4e67876619e460f4de5926a399c4e787350e7a3792760cec11d893b1e2da8a5c9d8b0a5411589c7016a3b0e60589f09d830a5443d4ebf94120a5c3c3862913dd379e75f8eb510f626841998de69d7f3ad45048de913653abe75a8eb71d723aba75ec7730b8a3aee32285fe9d730ccc7594eb78f5a038c4cf4ead9d5a3ad614b828f13413ab6756887b13422cd44f84eb385ca30b2758c993166a26fa757c87b13413ab65048297133e0b9470389ee9d5713c44e24ea9816a12ea518c5031461379e4d082e51bcd3a9e5078e7714153a963b286350f353a8e35487d6966f08fc59b4ea185e219fe33f87be9d3f3a3c4b045bf8b7e068c2f34e9d872a10fc1db4e9b9b5a1e1a74cc3c707d93a5e24a84b49d230f047484e95972a146e115851b057d20ce177822b1d2504fe40b883305de08ac09f4e93852a2e0a0e3caef1ba104fe544813f038d3a4624e84c68587182c3b4879a838f0b0c0c481c69d1f0ccc5994bb58a2a2ed2746c3331bb30b946ec4e8b9b0614ea73dce7b0a693a262d885e69d0f12a4120873e9d0b280c2da89f09d0711dc33586e89d0308fc73fc5cd0e7d39f60a980a69cf7054c29d4e79835e182273bc29710f52cde0d4828285db08ac17648438eea034c59b8e2685db0bb44214ba584560bb45d24e75927a39ce2508e269ce30cec19c8a2a9cdf1a0c4714e6d91de002c007800d114d39ae2a18b949cd3034c3ba82849ccf24d44e789ad1c6627aa732c5b30c26176a09fc13f0125047611582ef172a1efc21c82eb1cca047415f4d1f84560bbc5ca87bf08720bac68f8e658a9e20244204e63801a213a730c00d1175397e33b8a829cbb1aac4fd4e5b855a303a72cc53f172920ae06980f6893f32ec17581058312290a04ac49f012a1322049c22b05d609644048093105604120a0c141057d395e22e806b172a152c2a682eb101d37b63b484a10a1a37b272ac499015e12e210ac67f042a1baa729c56d163d39463b286089c9f25c4352896c9c9b25bc35189709c9702cc0734e4987620fba723c637161139163b48db69c87125c24c88049c8305f40ec4e3f9c2e28ec5aa4e3d8926276a71dc2e504b138e660589f49c6f1d9c2868dca9c6b08fc12088b29c671dcc0698e2e9c631dd42508e2d035a13ac2c288289c5f142c1ea84e69c5b06b41ed88289c57020c04381c29c4f1dd46f64b5b96aa199470b8b5b0bb2175c1d885b51c4e28ec66089b11c5318e438e4e2790c621d428a8dcc9c4b14246e24e2386461f2a710c6a51335387e4f786a313d938764ce86a3133d386e2da89d29c3306845e24e178ab22d5a70ac87d1c22218a709c4a10511384615b8d138ece344a175c2eb031e32ea5adc6250c2638445ad8b5910c6222428a8a909c232d4449d89f91c1f14546e24e0d892e17043984e0b89261322704c22b05da02dc12c4829801e002c01c4815905220540e382c301260412703c19319750a263e587c7051214da702ca3b0f91380e2348bca9c031adc2ff4dff852a2efa6fec62b150937ee06980f49bf302d44924df7852e226a6fac0e3128d28963ba8a249be72434466881c9be318cc4d64def852e1e1a6f6c0d309c937ae0d281a3145937a63198786973f061c5cf4de792b237645044de58556378e06982849bc30ab44c84ddf9b56283a6eec9c317d627126edc493098d376610b828f06cd375e15b879e9bab1da43ca471d8ed21c726e9c46f07b9374619d83391039373e3b48dca9b8b1d946e24dcd8ed21e6415682af1255372e15787989b93030c14241038206290a6e3c2951975371631c87949b8716d43984dc1920e003c005800d109136fe6d589c69b7b0adc3cc4dbb93961d7c4dd4db993ea1d7c4e74db7855e1e5a6dac7ad0f66) (ReplayFast.packedGroup 6 0x37dc14b8333065e36ac3c384fb09e213fc30e8de5133112be24a851c838f271c14b8141038e381c4df4339934637fc49f41f384421c3a0e3c29706660cbc1718dab0f0e182c319861d11fe071c4d389c101ba13e42468043165e26ea0e3c92f1bfe264a0a0c1f30126255c17787ad0f7e19dc4a8413f8c42254208ec4ff1059024e0f9822b095e04fc19c88150126144c282811d10c20a5455c411d84560bbc0e3811d052a22944978931108e15bc420411d84560bbc0e3881705de08ac74988a5126215bc40440939d62347c08e8b950a9a1eb4572854b05de150c115814101260afa0a0c7ad02810476572811d1a3f323c4844cf58c32241e3528ec8902b0ce409f82ef045620542898505038e241c14a892f114a21844238dfa920f08ac17781c71572205c42382ef04563a4c4528dfa908f15b47498930902f08ac17781c70f5a24bc4dd85651a3d205619c82ef0f5a1efc33b8e5b0d0b0ccc4cc451b8666127e72d8992867304fc46a888f122a127c289893b138a0a5419c449f922a223c46a8561138a0ce41478295133e24ec0b88e590b510ce617787ad172a1efc2a5854d05d6205c4238339191e1a1219cc7ad0456383412c82ed815e127a08ec2ef0f5a2e5428d811c827f1eb419c8513102a1f6411582ef038e04fc14a88a510c2384c497413f84560bbc0e38ab9027d071e4728e9311f904fe3d682ef0f7e19f47508b9505da071c5ca8543027d071e3d688bd10ee071a40ac2ef045637a219cc7ad0fb2205419c8e8d1d450ce674683391cb623d219cc7ad05de1efc33e8b951d423a34483833905da071a483ce5b10dd0ce672d88b4827f0bbc5ca87ad0f7e3a8433482ed0cfa0ce409f48158f5a1f641998e5b133d153e1c381fd03ce0892257c1f3102a12bc73b889311b224642a789071bea0a5449e850713ae271c2b7856d10831eb45ca8ea10a9a152c42049079cee241c67a4df59cee241c48c88d911260bbc3d6822b023a3a4c404893d0ade141c4eb49079232236444982ef0456271c6fd856d1ce1210e749893c8a9f12bc73b891b0ac2153c14682951d6a24f4483856513ae3ab442187751c4e034c0228349068e129425184e911760f440064907895e39dc14a893d0ac2279473989d70ade15b448c88d911260bbc3d68b950f7e3a8433e89c70a9a210640889068a9f153c4208cf585de1eb474a4841895e39dc48c88d911260bbc3d6822b023a0504404c7ad1d7e395a2a7c4af1cee153c14a893d1232236444987ad172a3a84404891911b2224c2b089c71bea15b473989d68a9f153c257480993ca15a467a454f9cee0bac48c88d91126158417787ad04562e543df82ed0cfa20246e888410ad215b42a789e513ae3a4c73a4c8389da36aa257ca09138a2e5414b822b05de09642578daa902b07cc3d68eaf190613b440a8e669ce33a4c4eb85071279399e6d58a08990707cc64187ad102b1f6440a82971232236444989c71c271eb43ea86a71bf71eb45ca8ea11beb15342a58dd099eb151c2a48dd0902b1eb43ec881510f639ac4e348159bea33d440a4df590f6236240ac7ad0faa1a9c5f5833906762a240c482eb04560bbc12c8e7110f6271c704881499eb21ec48c4c8394123b044ea89c5052e0bbc11582591d2602a449d8b7582e20aac6fd48238c66231a0f9c1f31046256c6418b7509da144c282850f124a252c4a68949016a124c0db895096eb158415d8e5b128e2dd467a894f0aca252c4a682e50456096405a8e371249320e4ab87ad190637d26b1c291170533d61468c0e9907219c4758ecd1ac52dae249894a904707cc5b5882319ea158415d8c831cce14142878eb71c263a344ca4eb78aa61f1c3e58cd703de0c8c092812b0a7216ac22f848e9ccf320c2b082bb16ea399c758c28f1d470a546e64e679d4615a42b58eb11d7208ac55c88f5116a26643128e669d473ae44cb4e138aca3a344cb4c838456267c1728c830a2637a649d8e931389320e4cf856105762dd44f1856513aa0b9411589c51d2638dc49d4b758aa616a43e387cb025622060f783229047208c4404b5b87ea0e4c1db49078f5a3a8a440ce5b112e247446e87ad09da144c282850f127e27241c8c9d9072226da411c22b1906396c28985050a1e2d444118b6512622dd44dd48239cb6143c28984ed06c215842b2890710460a5449a8863125e24cc0c98b5a904722041158ab90f5a37744648909126a26fc1c889ac8ae3208c2b848819bd2064c6d7888117722782440cecd0f96154c4404de9910a3b344f64c838456396c2898505127627144ea82950aca278c2a987cb13de0b8c6184b6b83e62dac6414cf594163a344d14c838f5a3adc746886f11ea22d464184ed0a261414287892b132626544c88391807a124c05a829504561cc425d80e504b62e9417583ad072203140824c839d6e3a346e68eb71d1a2664115829503262efc4c94b6b83e62dac64189f31cb613b428985050a1e24fc4e489d906ca26da641ca3d190633d26eec19317cd33d65f589ed1362396c27685130a0a24e46ee836513a5320e51e87ad0fb2321c7668875110a396c27685130a0a218c43c887d06cb02d41b24c7b8faa2fac35289f696d7282c44889171d9a280451e89b313de2d440c985b5150a271251ec50f1cb507ce63d895912ae07cc6d68a1f12a107ce63d81f312b2)))) (q (q (ReplayFast.packedGroup 6 0xd2c56a485f911a227442f8007000a002411a88a7172622ec77e8f050012001c0028b93151622ea446cf050012001c0028b93117608d4453874704523c043f68899109e0a5c44687c9110a0b8c617488d8012001c0028b9311761994343888d110a312e3a3819318953c060048007000a2e4c45d8757046a3c044534f058012001c0028b9311762214781c62910cd3c060048007000a2e4c45d87470052008c78087890f0e13b427d860b115612342074f018012001c0028eff972622ec77ec29710cd3bee3a3889a9ddf05640a982dc9dd300240038005046a229c4388ee9113a3bbc77b4ef98b02297a77bc7371deb1f943f38ef38d8e1b14778c58300fd3bbe39b8eeb9dd61f8c52f86c71ddb0d7403f4eeb8b02160c1ad807e9dcf3b9c3f1485f8012001c0028b9311761cdc42f8029004a008c27684fb09fe13c445588631186123407d8b250afa101c0b38a6d0fc53ba60048007000a2e4c45d87570fea04744318ee909da13c441588c29dd300240038005172622ec3fa875705262bda773c6c70d8a01fa5c9cb931dad38ee2828b029c2b16dc2dc880084bf064c12f4b939c2a2e4c43c80b51c6e218a70ac009000e00144278ee710e22e4c2608e1510f21d4c114823d1c7621b2773cb931dcb141472d4e158012001c002828f052a385445b4ee38012001c0028635114232544274c498f423122415c025004620aa76ecedd11453b8617c82589db721d41d88e589727001c0028009046a229c43c8edb11462e4c44c874b0452213c74982ef1dbf08f44254edb855e3b6a760cec111093b6e2898ca38e6e1e625c9c73704520024003800517261f2c43c82e319461e6428988a3046a229c76d8edd852a219a76dc0b51db31d4c12c4eaf878e16ec7574ca397261f2c130805b00b208f41568322972721f429f8879194622145c984f3055e218a5c9c74f0012001c00282af1726228a651c87d10f214fc39b87990a1e21d444287370f3213b46514b9397263b5e11a886a9dab126c5c74ed38c021824768c63907b93b3e1a287e69d971844764c5b3145f0f1c5174bed97da1f8a761c677002d3b060048007000a30c44274eb987660eac5214eb78cee2212758c1730b36052c3f34eaf8d4228ba756c19518953a8e02f805d0d3528ce3a68a329d2b1d842654e678ec2399a73bc63b081d39d61e483cb145939c618f832100c5399e1e3861f0bd1396624984f31d51395e246840c9c270e4c1f24e07891a16ba700c2f904ad37ee5d989f49bef0b6c0f082e09beb051c2d34de9988e0b7c1028d229bcb1d2417c828f032636fa6efc6251af937763a88ddc9b7f175c6d9c72d04ad347e0a68172990f0d5416c4c838b7208b43984a41831a29025c3c5c51c010fa62d9860d0eba1a941f485e4967f0aa414143e98f421fbc352875d0faa116c1f480330fae2cfc0a2860d0b6619dc3a48ec90dd201ac41e85d508b610c401f43e98d4a18342d987ef0cee1d2437483e90ba92cfe0fb8ce8965f1d4c1778258908b0ac44224ae58eda163436987ea9493171c2e488ae893b116c0a28a2a878312741e084ca8a3702ac117825886730be4148874904aa095c05880ab0e5a08b42eb85db0d021a0c1d48a42836f16ec5244045836e050419c804505761ed4192832f1906225448d851b127a14442838171055635b44e3838b03ce087c1958133025e03c406780cd172a150c4f28847090a15d46a44847801a003c01b451b85de08ac74989c6808b050415d81b70f6a0ce4192852705de0cbc28d8045108d225e0b880fa9083182c463483382660caa40ac569163d127e28089a686730ce40db82ef06660cbc41988151086127c4d0433990820ce2423c93d126a210e14b8e06908313b46df479d8d6e180219cc333132606dc1778333065e146c40a83391c0d146e0a08527036e0374021851b052a323c4f888231359146e2468295191e27c44638af90c16187427c840d13d60f544e7449f9bfe24f219cc28d052e0e1c0b8893c838f121459f41b78666050411581c7036e268c4e4833905c6396c2898e93127d0e460c983b11cc90ce60db8333134627241568897123a237419787ad06720e1c0ae849f09da14142878390893f02d415687690f3a18ec4db84fd16a506de199822b036e0b8c24f8ae50a26146c749892a8a37144c1718c870a363a4c431451b863a0c6c66c8b1b0f8d127e0db83330f5a211c28d850511fe21e44c989bb16b21c746d98840836f0ccc3d6849f15ca13b428985050a1e210c4958995132202d424981b71331210e28785050a2613b41978c8710862214431836590fa0d9443a4843965e210c3e74b2f963605bc156838695cb0ccc1158e5b1b9a0a5405a8c0b1331127e24f850511fe21e44c989bb16b21c747668841937a18d44e1856518ba27020e3c1c709da21046ef82e3066608ac64189a1138e27c40c9891b112a3b3450185b51d2624f42888dfd13692ae6044808307e623e2430c5690fa9211e2ad8553170e21e455d899290830ccc197822b1906268442089c6908716841c4822119b120262b289ce838f0ccc19781410456071c40488951236283c4d0884105c62aec2ad848b0b5e05c442148419bfe24f405a82951d8501160b882ab0716079c1958133025e16bc07d848d008920b624585ae902f05c415580fa902b26646ff89349013) (q (ReplayFast.packedGroup 6 0x213c03f886d1ef221c47be8f75910a1d447ba4f5b807a3d6a7becf7d10d53dd659a88849e073dec435407f800a00240038849110a213c3098f7900b63c0c197835500fe0d4444e82231efa229c3a8819315061eac3ae86650fae1a7c3528add11213c0e00280590bc23dd408b8009000e3df478188a69efb0014004800706ca22147bdc2a91eed3c0e0048007000a213c1b28f2b110a09840c98f7b055e228c43c80b504aa0b8c16d4437910a217400c843707563c0c4074f7b910a002400380051eed3de644283650012001c00282ad1eef2f1c45d4f758eea0984003807901b23cca7b9c0d9051502c618080b104a93dc61f480169e2f3c5c0d84f6f9af621aa7b6c50f1e153dae0fe838a9e2f082c78b4f6189363d827b4c05b000e001406d827f00f205240d8838b0c6a089276dc009000a001c6bd88a710f222143a88edb0f31097e0c9825f0e5a2a127b3c14907153d961d485b70bb53c0e42a8019045e08b44004365800e001400483651e0622ea03fc35306a201fa7b1c88508ea123443a83b11d313d862b284c89ebf1214384445788ae11ea7aec60b0f193d6e1e183ee86cb221443c874f0012001c00287691af6229c3cc85130a1e14141b288a29eb309841aa87e505061f9c1058ef09eaf0d543f24f55866e2072571c7ab15c53c0e79588851e061e327a9cbc711093cae0048007000a3cac45f4f518a1a20aa795c007000a00241468d7b114e3cac7a7c8711e9b0a3c4334f2b9e56225477f828d000e00140048d7b1dba229a6bdc2611af53cae4338f4d110a002400380050c520a7453c88b70eae3caa7a6c885178e22243b9828d04c200240038005050a213c31482a114f2218c3ad80d311853d2e24984ca827714d4238865a827304e409d87d89e930bbc3df4f478556034c5744f4581a6141c57f4f4389e22b9a776c35b1dd93d061308009000e00143ff87f3116e22743b78b4d06963bc42c1857d0fca082c141828b0556036a79fc76900b229ac3f3820d0db60d742328f3d82e616b279dc209036129a63328a68804f098401280271e730aa41354383855605c41c14f3783420a2a79ac7a70f7d3cce0d8828a9e6309840128027054a09aa797c14506793cb61a587e49e570d2c44e4c7198e2228a794c6270f15115622a847a9e4f0c3c1364ef18b023bc278dc5530aee16a43f3814b02e53b9e0048007000a13fc278886311863c6c3b6857d1dcd3c963a288be98ab1d2c2a18c549e4712542a184b8831f0bd40c782569e4307541704f1f8f5e1cc278ec45b0bc93c6e28380250046059c06880f29e331fd427d87889e2f080c32e4f1583aa0d5c1704f1385f21fc41b34105831e0412788c6a319253c3e17c874d17053c1e31d8f069e1b1fbc5884eff8a263bfa785c63b0f3d3c26357806a8cff0bfc33f4f078052008c2468503081d17463a384bb04b617445454f058c162a2a77fc2b7112d3b6e0048007000a1414289850f10fa3b6c4514ef78012001c00288be912f009401188969dd3144c44b4edf8e6a1f8a75bc4f1117d391e2c187e69bbb18946ee4e23816a2cba5c9c34f0fcd2d063fc87410f0d2b561308025004e0c64136485f86060b62130c8670012001c0028b931176098400b885f10f21fcc44e87ff116e2d342be887d09e2001c0048005172622ec130801710be1ffc45b8f05046a3adc5c288a6911b0804112485f911a2b5443c823d046a217c0048007000a2e4c45d805b00b2008c72384f110c6230c6118e22911b21e40028009000e2e4c45d802500463b7c4318ad509da13c446180d31682223256ac009000e00145c988bb1e0a2b543c64edf8012001c0028b93117608d44538f050532391c3c6488d8e6e1cf4446485f8012001c002889910be3b7a577c56d15dd3b5e2bb87e690bf1e9c42f8009000e00145c988bb04c2005c3fc87410f7e0bbc76b4eb78012001c0028b9311761cdc3ab87590eb6227444488c3169a0d2c2c7858d0fca1b5403f4e478012001c0028b93117631c627f88be95ab001c0028009046a3bfc453488d8a0e139242fc009000e00141308eb7002d09c60ea865c84c300240038005172622ec39b885f04c222343ab8270911b217c1308737111a09c6138889c911b3ba44388009000e00145c988bb0fea098442f828d111a00240038005172622ec39d878715aa221443c860f0c4e13c444488ab1c8e230a130cee910e2217c146888d0012001c0028b931176098444e87570fea1e1c56a860b1e0e2214313848d11550b1e3d68c7084c3217c146888d0012001c0028b9311761afc45087591e12221430787871dd221c442f8009000e00145c988bb00b601643fd88990f923bdc13082c706453c260048005000e1afc4508b9311761d6444686f50dee2214307878b1e0f00240038005172622ec014802309da103c43c84fb10e922360048007000a2e4c44688ba9dd3217c774889d1e0e1b1c362807f069e3bda783c73704e309c43f24f018c521e2a625c62918953ba60048007000a2e4c45d87571dd2217c14688790e8a2214781878a9dd300240038005172622ec0148025004613b443c84fb09fe13c4455886311861234203817101e6137c2d64c2f8d6e391a56ac009000e00145c988bb0f1222363a1888490bf00240038005117e3ba4446889d10be00240038005172622ec39b87591112) (ReplayFast.packedGroup 6 0x18dc20440099506238c0044019832200260c58a42800f0634116825a800b001c00280090032016444e8025004e22ec3fa88b715aa229c44280231142183c3a185e3109e0a5c5d14027804e0024003800504be28f445b425f8ed2016444e8027004a1fdc44880298c760bda011c0270956009c0128f41112218dc00380050012006402c889d004a1fd445b8ad5114e009c01180291e822244246840f0a22228c14c88850e86097c3af85e31e02213a02cc059004e0bd4255c89504c3143c6e2405980321dbc013825f0982098402c8009000e001417a88950a1e373c72d8f1b1b1212ac240873f1dda173c3f287e70da23bc217ac76f004a002400380051e820bd444888b7169a0d2c41542f5804a1fd442a876f1139009e0038005001222fc43a80250012001c0028027117621743b7889d0fea0bd445b4863851a1e2a42ac0251e822154448485d804a00240038005004e22ec7a0889105ea21c442ac7f5113a3be47768ef490573bcc3f242f5800e0014004801915aa229c42788850012001c00280271176189c12f875b0bc62e12013c02710c6016e2898dce804f001c0028009004e229c44283b104be124c3a785e31d5100660128009000e001444c805b10e21fec44a80190a1e21e443688748033221400380050012009444c805b10e21fec44a82f50552229c4278193055e228c42e8855003220ac43a862b067121b60048007000a009444c805b10e21fec44a82f5109e0aa445382af11460a344428867816a3cda415c025000a001c004889900b621c43fd88950ffa2244014802301c90bd600280070012016c4388d7b114e3d3400380050012009444c805b10e21fec44a8d7b114e1da43f8889d1eb221b411582f91d8221e202dc005000e002444c8025110a016c44e87ed0fde225444882ad1dfe21e46bd884f1146229c14a80b51e6e3db4455405b86961dbc00280070012097c2f188851e62229c17a88bb0eb6016c146884f0c522a2a02dc34b0ede097c260826100b6016400282851eb20cac1c38dff0292036a17ac25f098209841568eff0e3a0a0c7b4828484bf002400380051186001c00280091056005c43388950a0a301445388790eea22143cc8e370f2a396c14688a30c1621c442780b505ea371412f887490cf3d04012482b9056219a435c0d9050920ae0048005000e21ac43e88bb105622740048005000e008c45b8c2311460a8444286290e86178c63b487d80120014003886b116e1dd41568eda90d71dd401288850012001c002882b113a1fd444a85051e0e3bdc60288750f2a1d3c45383b11dc520ae3ba8eeb1649178e0128009000e001427685e310c621ac45d887d118620ac15588710ffe1fd4448889d1dce3bda43ec009000e00144358eb7117521ae2f1886309da373a2f1c4ed0012001c00280dd10f213cc27e84ff118622ac44a85e31e0e0bd472d88b685eb00240038005002e00941b087f7113a15f45928a6b1e7e1b3c776407f86962c92012c009000e001403f802510d60bd415482a718e222ea17acf6f004b01fc2768025051a0bd443188971e9d0bd617a887d0012001c00284f3117d0bd677e8895051a002400380051ea23b72012c07f09da00a401280230012001c0028ef705ea22ec27d84ff09e222ac43188c301a61dd40798a2111120f54274859d080d28864428009000e001417a88bb109e18a43a88a2085eb219c03f84ed181e22140c98ef70ea201fc0048007000a0abc15688a310e213f427980b51156230c2f188a10c260bd473243658ede3d5a03fc8850012001c0028f2b06ca01fc43182af1e053dde2e286cd04e101fe1b28f2b110a0024003800500fe21ac1548f029eeb1b243f248258eb61ecc412407f800a0024003807f117d3d8e0a780da9ea715945f54f3d8dee16aa6f2c6251bc901fe44283651e560024003800500fe22dc1568f039176213c314878c80ff3cac05a88671e0622143a8807f09753cde315825e9e0722140c987510e5e096a03fc88506c20d9412380dd057201fc44487730012001c00283b1115618e417b45e38c7200a401183d50a12102a17bc50f0f290bd644282f51506095417b825a85eb0bd40ca825483770f7c275407f8012001c0028f3d109222fc4428009000e0014427836500fe064c781407f801200140038f37114622143a7807f10fa126c3b0884f0c263de443885b30bc23cac42e88550032399454283ab11563d4c44a850f1b1211d42468017042e2a9c7b181bb0de237ac2f180c509953d8e06385671c153cde4428009000e001479b83649e7b22140048007000a0d9443c8f37110a0024003800506ca3dec0048005000e228c03f887d109e3de41b288850572334c455850f1e79334e30983c719a53cf67bc88710012001c002884f06ca0ae403f887d110a184c2f08f63002e085c6c484750de21a7c352889d0aee29aa6c4c0590052008c004840707ca362403d8f3c9ec700a40118f631ced03962468e7680ff22140048007000a0d947958f7900fe12847ba889d0ae61dd47a28f7b0012001400388a30eea213c44288a70572141443c84e509c202d406183bf01ca2c5c01e88911e0e22aa79bc2af1eed10de79b85e685ef0bdc21b4f7580fe3dd43ba83550b0e1f9a7bac8850012001c002884f06ca3c0c7bc88711eea21b259ac751166901fe0048007000a))) (q (q (ReplayFast.packedGroup 6 0x209c3ab872312452dee47f890b099e246c07087590c1e2dec2934bcd84d6025c5264bab873e0f7a5cdc39f07c92e2e08982de80ab133c48d87410f6a16c4293890b1716171402a8913010219b45cd85d69717133c48d852709da242c0708b8a80ab015402b85c50d352e5e037806d00e2150c2bb8dc096f713b453c489f89ea2e3a267c4cf121519362a187bc899f193426789170a4e0244045805711fe2e7444f88fb0a1218ec5d5489f8a4e193448784ed1956024404685050b56240c2b08c168c9b193426789170a4e16c42e286351226020444f88ff0e9e175a326c60b0a4e02440458057173a1934487861111f614245d5464d899e245c61585f716f623aa267cbcd11fe2e5c267891f0cee243c32684d511f52eae603839f081119362878526899f2e5c48786e30a4e32ac02a80570f8e1a643268bab1246133c5354bab98d223bc65587cb061e23cc54b88f71756240c5cb890f0ec2038463e82c6972f2eac48185270b8a23fc3a78b969757149c2d888ff0e9e2eac48785c519352eae29388ff0e9e142447d8bab195616c45fe4c698a4e16c43a88c9b0b8a31a25fec5d511ae19945fe4c9b922602045f24c69921e32ac4758bb30cca19dc5fec7c7123d2ebe33b85d496e31d245b84b9d87320eea57ec74f0c4638c2410c1130a75131e10b8e3e81c3149c0708b9d12361714263890e899f1584276850f0e4632d447f44c79956024404684c681c3208448f8b9d123632ac3e3805500ae038434c44c791fe141428785130b56240c47d88e70ac2124c71d40e19042247c5ce891b19561f1c39980e11246131c37a879511fe2eb448784cf1206242c3a78bfd172d131e2938b9d1236208448f80e11246133c4818bad121e023c04887110c7623ec1e3860b0e661f8c2b08baf121613b45cb871b098d0386410891f173a246c4858cab0f8e19942d880910116015c57e85c7152230ac31a80810bee23fc1dd874f0812038447d4afd973a246c48987d10b620244047806f00e21b84388863b11f6303457e8902981b14142934b9d973a248c3f989170a4e208448f890b19161f1c332868701021d0c2d88091011e022c2eb85dd0c16183c31383a70e22243c47d85f700452e765ce89170ffe23dc608852718d21c8a5f6cc8b0f8d2e765ce890f1042247c6068bf71216322c3a187c70cca149c0408a82973b023c04886bf0e1e1994410891f17ee3034293890b0e8616c404085d690430244047805500ae1ed464d892317da171434d882112361fe45ce891690432fb42f088211216326c491806f00da01c4293850f0e46222427688ff11f6370424983b10a8633525f6c90f1936248c39985b11daa246c3fd875911ee149c3918ef511ce144447f88fb0c360f1c5f68723078e124c29384ed1def158465b4723920615f43914ef58eb2023c046806f00da01c447f834b07160a9473688eb0c3a308276ac90f1936248c048808d00de01b40388cab0a4e22242d585050a1e13b46e0856112063b5447d4c9b8b620244047808d00de01b403887a10fda1fbc3f8891b122e23dc64d8cab0a4e16ac27685050a1e158447f890311f6124c3af8ef51cda1cc4628822b18853bd6249873305661e5c31a8c648c0f1ccc3034ef38ee61cfa709c40d1c26103a778c33f1dda048c51c4eed854a09a2775c30f046e0b62773c76b1ee93b8e1438f3b05093b763ae8c929db7004c05e4ecd83ae1982753c26b04ce04bc7534ec186160c340314ea783de018a738c7eb0e66197233ec7bd0f8219f4179880e9cdf0ad40214ab58e861ffc55a4e3f8ffa1baa71dc4f7171d38c63338b689c5b113c09980629c0b37fc2ae8a6714860c443e44dff8f961f1c1898a429b6713ec5454da3912a0c843e54cd999b2176a6d0c7491cdd365e11083849b2b1b541a687e49b171d9c71d4d899af6268c3fa8a129af71fb43fd89a49ad3008400f85d89ab702846ba4d3391ce0034007800b1145349e39e873505060a1c0aa80da99b31c646d94c778d4225ba638c26b181f02745264005800a39c25f8c0051d4d211e002884697c300147024289800a0a225c2c0051c7d2d560028b5496cf00147164829800a20a25acc0051c612c6e0028d9695ab00146d04075800a01d2567c0051b2901ce0028072806f001401b4077800a01da01cc00500712aee0028d8a8077001401d4aa5800a356a53bc0051b451ca6002872894cf001466c4697800a1a5a527c0051a4d29360028ace949700145b34a43800a2c6a520c005157528ee0028b5894430014527489d800a299a031c00500c5225e0028a4a912b001451d4891800a2932444c091011a2fc2442c05700aa014c6b4888500e201b40378dc1093613b43a384c10122022c28b88e7016a2f8453b875b1e092216038806d00de370424d856109da1d6c552487d8266049c16e4879878e2c5a43ac6171d5d21c63d58d3290db049408a425f800a097a42ec0bd04d9178e002885d0bc60c6403a87c903d2089242ec3190f96001418c82a5071a20ec42e8e050bc61f24227869903da09bc0b880bc90bb001441d805d19b22c9a42ac319025a1f2a2f1c3190bc61a4c3e445e38632178c3e5482b82520e222f1c00510763362255c127022d0bd62e287730c11097e34f86a51ab622820c5c19b04d901663b88608804f0014766402587660eac5204023891a) (ReplayFast.packedGroup 6 0x1d245d748fb8ff2353a00fc62311f5006600f8018904b1fd44124025803e00926dfc0331ce92cbe1158b2e8283091c0a04dab8f5231726d0c0311bd5301e27d8c0699a713cc6694d998e8a3c626c9c22b1c45359e3a88dbe90871d0c4214cbb8ea6396265ac2971df532b64438df292071d7c4814cab85223c3a33fc74d0cfd326e3a48e5e831f0a3c0c74c838ea2320a64cc7a71d41325e3a88eac991b1d4c74948e38c26238a645c4711b252bd62dd8af494ef1ce453b4c878c263682586c76d16192d763a48b5c95fb16d457e4c7d8d563b72571c75f15c531d63a58f2298d31d7c7b04c678e8a3d0a003c751000d20563d58814893b00cc24e4c658fe23262629c7711c5d2ed63b28bb4988b1d4c72a4c438ea63822615c5c91b31306e3ba8d66982b17347664c138eea3d12608c23d190d303e1018e408a4f119c2934a498b8a2922606c053001a002c00788a0980319dc5ffc7fd0bb92ff63fe8dd897ef0a3c6474bed80a60034005800f116d2f261478c30968f2d1c5df4bc1813e3d8a5dfc0530016003c0068aa4960b014c5824829801a20a25d6c3090f952e5e152834b05052dee3a38daa96771dbc11e835505052c3e11a877501a60a9c1434ae78ea62efa555c235149a2f340088ee2952f1e9c3a68f4894ab1d043de492382f2066a48fc0a904dd246e0eb865c922f1284555490f802202fa485c01102ee293247fc015077523ee3a48c8c91ef0a7c63f48f38c421d0c5f348ef8336099a475c5b30bcd239e15780da913708d459f408d89420232444c1770335216e14e883a8cf719ec407483b8e86226a391c6a319cd149e1cd83de8287129439f40e38d0e1f1a029c05311fd03863a08784812318c43348bf4811b1dd464e40818aca2e3a038c6df0cb90156008811480a7020448f805300aa248c03887ed0a4e144c48d407180e2015449180530102247c3a585270a26144448d88fb0eae0232047c7d902861322046cc970f0901c6276852680df1d2c17e806d8a9a1f0202bc74b0a960eb425a405580aa1c8c02985270a2223ec2768081195a247a02ac081123e0244046853f172e16aa029c081123e023c07084c100a6149c02a891b0a2e1fe43f689171246015c48786370d7e33b202bc8e700a6020448f805512361fb449187fb11ee304407084f30e9630045d1405580a6149c070849311ce13cc040891f01220234655850f0b5623ec2b0805512461fbc48b883b18ca023c04887110e261adc02b40558ac2124c2798c5311ee1ff448b8bad18c9014e07088e70102247c3a58091011a149c029892300aa1d6c48d8cab0a1e16ac47d8b97092613cc071405580a6248c47380e109e6020448f874b00aa246c4018c7515cd0156029892301c2124c47384f30102247c3a58091011a01bc0368071195616ac4448561172e37043d284c901860152071c4b50762242a02acc5311ee310456b88ef11e60d5456c40538a4e0384040891f0122023c046875f0f42014c48b80e30b5615843ea869f0e22015441dc0e111ce13cc287863511f6242c4758cd3121d038e65580558a4e038426085171236014c48b8081123e1e843af88e709e61d2c047808d10062b9c3c288f7051a182c1c58ced065e1a7c53840538102247c07088e709e61d2c029885b1235014e3718081123e1e84070875f0a4e1d2c048808f011a32ac28785ab0ac2014c47b80550566311202ac75f00e201bc0368e6d011e0234156814118860e2a029c8e70ebe1e8447d85611622243c038806d00de014c7368291016a23ac79b890a80a715843af87d10982014c07188f280a701c4036859100aa014c11b8a750952129c5ff80bd1076295479c4a5782fa0b8252ac1771529244e253873e9207031c2b784c8910b12a452b485b98262b9a2fbc63108b300f414d8b0e81c3240c0708c0d1235038647380e109fe020448f872308b2248a2eec7a705d21efa267c73d094a2172070cc1311cd022e21285348103149c2768bed0cca022c48d84cf124603845e088e70a2223ec47f87450bba245c343890b01020ec431385d88bbb1d5c3f98c6681c3022c48d84cf12461d5c29384ed121603843a189030a063ca447d40e199161f2c045891b0a4e13b4485874301c2022c48d890b1916133c3e589230eae2fb4293874305c613b43c58c150c4223dc48b83090d0e23cc0408cba899f322c3e5808b12361c8c6458889012202342d5852709da23fc267851111f617746088bc911ed177642d8b3a899f246c47f874509da239c4428bc101c323bc18c8c1a81172fb4048808d191616ac2b0852709da14142878513120623fc47d84930116038463288fb12162eb448b88ff0cca1d3c52a40e191f61994485876311fe0ec42da891317ee245c31180550bb2061c4758c1f11de0aa411a8bd1181e1cfa045c52711fe1414481851311ce143c47d8bed0cca02440468c8b0b5615840368071124616445dc890b0e9e0ec402b8687122e188c2ea875f00de01b4038872701163964736408b952e0c3c47b88f30fee038a02bc90b07621d3c3328913010216d42ee40558a4e2dec48785c5121602042768057173a133c48d874301c216c4048808f01162ff4481875b180e23ec02a85d70c16188420489170bee1c4202ac055123e322c33287c6980f189c4134bfd921613b4267891b01c2130428188fb0c4e)) (q (ReplayFast.packedGroup 6 0x211c80c8077035a1724304846d0fc5406680b80cf16b21d5411a82a702d6378c80f884707ae406280fc1af203b0d6c14150199bc605ac80b80cf2032406e36986d51df940666f185c7202e033c5ac816b0eaa182413f81af1a42211a80bcde302d60a9c11a8755050e0a141ae8b05202b1b4c809c5810fc5403e6b680f8a01b12042398327080d369e6d384a309d5378e0b582a7046a1d643ad875513a2378c069835b06ba3034807900ca0230f44271500f8eb21d6c4e8858d0a0e138c2378edea01b1d643ad89d102d60a9c11a87551bc60d741ad8c0d0b1a40262838e2696b30a9c11a80b900222f5a0b5d009054e08d43ac87570eb61d544ed89ff1bc62c3c06981af035a402c01c84a5017238cc0538d6d02a203c45ac835f02d60462805c7570eb227fc3ad89db01a61d541ec900aa0130a9c11a87590eae1d6c3aa900913b627fc6f18b0f01a606bc0d6835316ce4034459900b8946402a806cb0f054e08d46f18353035e2d9c06984a52017141c2735009854e08d41aa8b3b050a378c06789d1035e20a4369858106aa1faa803c4930ebe1cc2802c1fd044921f6227887d071204b403181e305ba0b640a382450aa6045a43ec44f03d2018c093887d05b607ec12182250d0e076a801c65f0cb6060c0ec4a9f8c662a7a784c6b11e1113a61558ae889c7138c2744b318a2208d43ba8b0f01a6378c55e8b31160914862a18520a0030c5c18a80629fff06845874ffd8a6e14d4086841f00c53fee25384a911413fe615780429a4b0c446924d1f8b5e347c2d24ff78f621ebc4c04ff5853a25327f9c3190e6e099c3e48b2703da113c34c4ff18f961f1c34880049ba718046e986049fd71cd47f586c70d8a00347f7c34f1c8d3fb6021840683a7074c0064feb8e6a3b7c3f281590b020d340064fe98e7a065c18f826c9fcf1b543f24fe5860e0c140314fe38f9a3f86189831100c53f7e3d587d69fbb0cfc1414fdb929a0a744ca4e3b8aca38ea7ecc565113d3f5e0e682d89fab1d243a6896a9fa71aec35e800a9fa33f442e585cd109d3f4632d8661040e1aec7314fcf9f9e254430e89ea9f9f183c31489529c5b27cc314895a80a7014c7164e6f80a639ba753c0531d4d38160298e049bff014c6ff402780a6009a002c05300092fc60298bf0908f014c4234be180a62f82144c05305112d560298b5496cf014c5b34b5980a62d6258dc05316352b560298ad4959f014c567400d80a60032005c0530015003e029800e9b4f014c6d34cdb80a6336a533c05314cd1a5e0298696949f014c5274a4b80a6292a521c05314852d160298b449483014c5204a3b80a628ea510c05314412276029889c94db014c536406380a6018a44bc053112d225602988949123014c44844ab85be0b640a884aa9f9b18dc36083d30c053f2e02988290016003c006803b0c053f262d9860f0ba93f1e3ff87470526288a5f9c5b517e53f1602980050f9239860f6826c900b014c0078e60831f2014408822d031d3f0e3f28e2305153f063a68140888f16a42d68447091d3b060298ec09f7f07bc0f6826e9f7b02ec1588d6e9f7731544a74fb980a6225432e4e6380a6003c7314e2f80a61dcc14386051c5e18027dbc46b094214f448b8535024e3c027dac7f90ff6267a695c1591a553ece30985b3186f1d4461b4fb18482004454a82a9012e2f5a7d7cfad0952129c44c87a111653eb67d68a130f4a27a27d6c7a10f56279a7d5ca0b0f42283262dc18718b53ea6330865b040e07627d3c053001a002c007884a9f47014c6d18fa3063e299a7d2c65b0cbe173410281d89f47014c6d1855d17c13e8602985570ab200145f04da380a6368c3e34f9f933a1fd45014f9d9b12283a7cdc9790fea262a5c2c05317093e663b187989cfb1cec39c81571cf93e5e233839b084d3e5600a842103b53e4e06b828a9f23004c06d4f8f8daa1faa780c14f1e013e3609481729f17183c4b64f8983fe1c327c3c6ab12dd3e161ae835b1cd93e0e0b885ac9f03218c1c24f7f8b2e0e227bec22107193dee2b287de9ef315ec2bf8e6c9eeb014c38587090442122c5338a410f9d3dbe0aa80a68087014c0214f6989aa258a7b1c48f0b491f6e19787da9c1713cc7054f6187d225c27acc75d0fa93d460ee82229e9f014c2ce816f149e1c3a7a6c3bf196d3d2628284e09e8b06bc3004f43878e1aac58a4f418f422caa79fc4ef171d3cc62a18cb09e571e843ea4f298a862fba791c423084a0f723e9c4ef0ebe124c2d983c70c222e3c3e985e49e370f1c58a4f198c222c52787c44108513c1e4c1819312893c1629e8535024e0452781c9890cee260a780c09f02293bfe308860d13653bf6029800b108d32be2d98cae98ef25c463b896c9df70ee42284ef583a20b6276ec12f06593b56170817d03613b362d98bd89d5b06844754ea186b6397a749c58d1ceb1b3c3f14e5f8da21f9272ccbb312b5395610686da9c83014c006800f00162262718c40b081a11141dd4e2f82aa29b2711c20b1051382606c84e49053014c4144df396ee24ea6f5c039006e0a2a6efc67717650116123804491f71d2447d4dd98cce377a6ccc75d1b55326e3ab8d9896e3191c5b84c978c1a326a60dc671192d2bd63ae8af494ef1ccc53b46d98482306a303c0530246018a301c6070c051b5e36b807d0db1353e33b8e3e975f) (ReplayFast.packedGroup 6 0x1d6c4ed81430eee1d5408c80f30e420ae414381af035a2fc456988b28e431d5c3ac89ff0eb6276c3aa8721035a172442b8349068e00341ed877909d51c863ab81190eb227fc3ad89db0eaa22cc1ec84eb209e1d6c3ab89db06920d1c2bd800e81e71d5c3ac89ff0eb6276c3aa8e331ada03cc15582872016411a079c9a51b121ffc506850709ca139c079857b0afe0f640b6859d1166290c42b800d1b4e05ae0ff870e82331d5c3ac89ff0eb6276c3aa8011014e05ac7198d6d0a0e304c27284e701e6054c81b816d035e04641a88f9282d700443ab875913fe1d6c4ed81430eaa05ac3908f9302a20d1c00590370af64052390c7550eae050c3ad89db0eb227fc4a0877d12ee1c8427583d51372272c05a877b9e6e27d2390c1af00222fc20b5c77705720a141438151035e2fc447b41438eb21d5c3ad816b108e25044ed89ff02860f544dc895d0c6614044e5905313e9050e3ab88470eb6276c39081430eb227fc11a87550ef640f44598fe91f2540f60a1905502ae1d5c3ac884713fe171c3ad89db0ef6257411a87550af6003c0d782830c120a9434f903d207e26945068a0713ea1ffc82bc66719cd41563ab8759108e27fc3ad89db0e421dec0a182350eaa413e1458fe9835e2fc23bdc757108e1d6c4ed814302b21dec2bd8b048ef71d5c42381430e42392c3ac89ff0eb6276c0b58941046a1d5430486030e72171c30588b301ae139c143828d054a1dec50686371fd231fc4dc4fe99b12164c7f84e4b82b211c41068be58016003c45947799b4e1822390c7570eb2211c4ff85c9035a050c3ad89db046a1ddc3aa895d0ef22f944dc8e4b07b6137c1458159001a08140c2818713ea1c8454289ca9c9717240d68bd30c12369c42b8157207a19125f2c757108e1d6c4ed875913fe1de42e481ad028608d439087550e2a0f545e986090c6e11c44fa8a0d1b4e215c0ab8efd207e366c503818717c9369e2388159041a00323bcc60b0c662f4c1ea89b882871d5c0b5884712821d540a1875b13b61d644ff8da707b641444d2829f07aa26e42808779155225720b0c1611c95369e3bc81430eae1d6442389ff0eb6276c0b589410eaa40546d389a5053e3fa445985c7094613ac270827f09da41267ae86049fd31d5c0b588471282369c4d2829f0ef21d644ff875b13b62f4c3058fe9158a138a3bdc7770dc61dea7f4c7550eae1d6442389ff0b9206b4304869f1b4e26943bc81430eb6276c0aa9043207e283450389f50cce339c4ae4da7908e1d5c3aa82350eb6276c3ac89ff02860a941a49049141a3fa4317816b12820a843bc8da71395405606b84a509d53fa6423875712b91de63ab884712ba1d543ab88470eb6276c3ac89ff0286413c0b582350eee1de482a8739094a128c45981ad17a618247f48b270f8e269437a90149fd31ddc11a89db209e415425284a31166157453380bd1fd1415627584e102aa035c13c827f208640ac717877b8a0619123bcc8470eae27d43bd877902d6250482989caa0a30d2482850538eae1d644ff875b13b60f544dc803d077e3922828cb05046a0a941a38efd050d413e11a8a131b121fe41528349068e2834824904d87b6412e0069036a093410c2758287094a128c823c1ad1165410e06b827f207a2ac6815860882871d5c3ac884713fe1d6c4ed816b128208d43aa81432086035c8158ab10e7d411605680189563035c81580d912ba0a8411a84a3139622cc27f81ad17a60a0c304860b054a40f44d28ab11419410e42b84eb2083129425188b2828708d41ec90410516215c2fc81431165410611a80d709ba40ac39f503f8d9a1b2c77e503d8d821b0c77e5039934a40563ff8a0c9c8f1c4438481e90445378e3178da789fe1e325ddc58f01b20d7403c88570bfa369c27584a500e5211e423835d0eaa391a5a2c6bf0fd1211e3ac875b0eaa378c1ad884713a2405481948479bc60d6c1aa8847163205ac3aa857d17762f0c81b8da709c613ac28184a5114622dc81b84e309da0a7c5a2503787b20f6c005803a968b369c2758739094a2a9435f8b451562005a5e1c1ad0b9200343698d4a977715f43ac87551336261460689c11786245c275903713be129481c89fd0fc611945dd8fe914ce16ac3e5903b825605ca81cc7fb05d231525e1ca6d0eaa2f0a81bcda709d612944505033801e002c00688c2a0533f2c5df85ed0e7213aa7c6c7fb13f9378e11a8755108e0a2c6f18d21835e20a43698d209bc71d643ad8b2513a123de0d78b6709d5211e6f180d70eaa15f447b88470fc52eee7c6902d0b55211e36386c5108d11561f7845507e523de0b587592052378c5dd8503164a26bc4fc89370696266c3ff862d11ed2eee8148de302d61ddc5dd903307a2120431f9035808610325bec54316f940ce6f18efd20630d6c5924bbb8eb240a46f189af0eb227e44a9862d02d61d6449b8501164a0d2c4cd87ff177540a66f180d70eaa406c814902b0c120f6c26f8efd205f0d6c3f4502d826202f2815c5c90b8e00da814d01b1bc6035c13f81af108e16343f4502797ae409652680bd204701740cd50218c0206bc5a34de39bc6408c1ad9020a0471d6c3ac89d120361d543f250218b023bf280cc1e50449405e1a587e89bc71d543ad875913a2406c3f14b5986b63e3a0b5c2350eaa0a9c0b58b591bc6405c067901b203e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e14846c7410e8627ca845c7a10f5228125f9c74917e54226508895d13ea32d44bb4f9d9eba3e72843ca0318fa27ea842c7d72106209c72ece5d1405420e4f686ab13d5420631d83b8a0ff36b4633507d94062dc44f8507b84ce09b415380bca0e726dc8398a0aa0f327cc4fe895b1f6625d283bcddf12ed41d62e48a74a0e72764502887513f941c64fc83c7136541be4f68bc513d533963ae8ce4998333044f685bb13d541b65098a05178a27f2835ca0d0fe2267a3d1c7a10f46281a834c76119c9419e0798cb4a0cb15d400a906387720eec1ff84450b4941862ba8534a0bf282c5078a05175227ca82ec9bf138627145d489c6a0b7273c4ea8ba913a541663a4874b137d41561e38c3ea0a70ff41ff85a496171dac585425f84be1a943518a491141413e1468286a0971dc42734f719ee2214a824c44f0cb5411e0aa814f05c1410e4fe854313bd4106079860f11d540f612282e0a05313c42b989da9b130a343a280f30f0e1e2c6c484ff05622502045c4a70115406e27384e508da2eaa356c1a50d5a179a80ac57f0af62f960068be4a017111422585ae9fd30d1c1c54f27846e3c9a7c9c74f0ba92e8e3a18ba29f0b1aec35e8efc9ebb35ec4d087f114213ace5f784b5092a27325a5c48d16952bce2be87e8820703fc081475b8afa32223acc6651465050e06682b881e71d643ad81430eaa03cc5868eb30b022bca759c7550fc52c361ae85830fd51d663ad81430eb203cc3aa86d30daa40cc1ae87e701e61d6c0a187590daa1b4c2c1903282871d6407981430eaa211a392c58f0b1a2c340d787250e7608fc3bc86088e4b06bc145872509be30aa586c241001606bc7c948478afa31b435f8847161a2d343f38b9f1b5a0cbc1aa835b06ba3e147d38bc300162fb44278eb3002d211e5868b4d0fce31b45cf835b06ba1afc5e1800b108d392e5a6899a8eb3392c3ac875b13a203cc3aa8fe9164a2d341ad899b1eba1ffc4fc4fe98eb2392c0a1896d12a60a5c3ad89d101e61d545928b4d065e0d541ad899b130a3d7475989f89ee7034c28384e3164a31b41ae8a6c9ebb1f9c52f835d1819392e3ac875b13a215f40794e3581a633c6155828098ff1b1c3f24b9f86b60d740074b2f9b2624da579d03314530d6c3f2484797da1ffc00b477b816a25e459789a28ef30f6401d475781b2406a392c11905163e4c80d902b1bc600da15fc4ff09f624b208cc35d1ee503ce3ab895d02861d5c4bb875b13b61d644ff80f3208206b439e875502320a2c15f9037134a1364562898f05ca0a1c14689cb0e4a30c44fa42bf8eaa1d5c3ac89ff0eb6276c0799041035a1cf408c828b0e72182455884e3057e141c4a042bf8eb61d5c4ed81190eb227fc0799041035a1cf43aa82bf1372050c4bb89cb016a0a1c146877a857f1d6c3ab89db02321d644ff80f3208206b439e875505161ce43048ab10a06138a08cc7570eb6276c4e5814312ee034c4a0811912b903ce3ab875913fe1d6c4ed8755108e0afc06c80f3035e2d9c678882881e70afc3ab875913fe1d6c4ed80d3128203cc4dc83d515e613fc4e540f3857e1d5c3ac89ff0eb6276c0698941028625dc3bc89a501e61ddc3aa850114522bcc1ec8e3505720a0a579c7550eae1d6c4ed875913fe050c4bb80f30ef2269415f80d720560a4c8244a2981ae40ac149827d04f23d7471742bf8eaa1d6c3ab89db108e13943ac89ff09ce0f6471a8af3051605641ed814312ee1de44d2829314520afc4594a298b9200341a88205131e2e7c0c242bf865e1c9438a871f00160d444c782e504b228a415f4af38eae1d644ff875b13b6211c3aa84e5035e06b45f84ac587b6336c1a883532051211e0a1875712ee1de44d280f312ba13b41498757108e1d5c3ad850313b52ac66d38e4a908f2aa44dc477981e61d5c3ac89ff0eb6276c3aa884718fe1de40d781ad15622b14579882901b238e65f884ea958b1d5c3ac89ff12ba03cc4238c7f0eb6276c3aa860b0c6e26e456284ed0a02139c0698940958b050c3ab8fe912ed2ac60a1875712ee1d644ff877912ba0a5c0d680f3108e31fc3ad89db0eaa171c4598d9f01ae2ac23bcc0f3108e31fc0a1875712ee1d644ff875b13b61d543bc873b047e1814304860b0d821b0c4ae8be5052e0364558cac509cd1de663f87570eb227fc3ad89db0eaa405481e877917ca0d1c3618e3915620a2a3bcc7550eae1d644ff8c7f0eb6276c3bc82ab12820a343608fcd2016180a81ec5c90c121b04361800ca02b03641a4828a98ff1d5c0a189770eb227fc3ad89db0eaa0f641ea8e351372257414b8633202a1de41558c7ea06f0f6c1a48347209540563ab875913fe1d6c4ed83d5137218cc0a18977052e0f6471a8755035e2d9c55e8c7f98fe2502805c9b90c1631fa7f4c2970f19378e1ec8608908f1d5c50680f30eb227fc3ad89db0286272c4bb88471282257414c8de29c7309040d783471f251dee3bd895c91ef0cfc16d48479c661df66b68c2281e71d5c07980a90efa050c4bb895d0e4a1c5471c4779850e0a0c06c834720860f6c77e40f38eae03cc4ae47218ff22832079c7570eb6276c07980d31282050c4bb89cb02332ddc4fa40f38eae1d644ff875b13b61d54079873b1c6a0f6427584e70232182430284710eee15fc281800f0d86191208cc23f1fd103ce3ab875913fe) (q (ReplayFast.packedGroup 6 0x42fc410915b22ba457c3f08ab108e2003c8b190cf0cc20b243e651638d3e0ee403b889922c229cc40251618c7618e436f515f8cb6197c39c82d50a754576106878f00e9456e29a85390e720b543304d5d84fa3a2c6ae50f98e8e1d0c4b54fa593e2284450790f913f5357619390bf0396357488b8535191611c45ce80611f4935761938d5d001e14ec1dd873900c23ea20e5c20d03963e928acc7d91165455e45d8899116622fc46187ed190944c644291310a6945560058469104312a44104b8d8b762e32668c9b112aa27dc4e98cd11271227e3f689c913b227f44db8493113d447e2ba8be5001e002c88f8e40a2a715d48a8c00f00163ade75b9032a29f1b745df50c393162844861895881c303cc070514d934e13d44dd5145a28a26328a5c4f509e2269a8a4d13f13951c863908a13141e1fcc5055147931a284c8a2c14112e939367268976a28726143528988a0d741ac86a87fd134945064bf8fc112cd44fe4dc84ef13b544f6079878699a30f1c668513b846a2f341435139940e19a45064875938626ec4d389c110ea271289bc9951322266c43a899ea26b284c3ae89fca2672724507893f023a25d2898cbcb072a01da893cfd5224d3c1e783895e9f0f3e1c4b64f4393e2280c4da89d71e8627ea897c9f513b626e478d89fea25b0a945eb512b8d561f7a894c295191d449e4f9875112e92be60798af8a24b16143ba800f00162aea891c5990e1d41f63f6907ca233281435589fca1ff25c43fe8960a1a737944bc509b9306262c50f898884fb1f1c87f827d1d16426c86951058016005a869d11921a608f43b49123094e4412891c3b90c72173c89084a91ff622647b888b2a2431da464e509b9d1609f487f90d322320c9c85f90ed074e182c31d863507720ef4253800f00c214d42c2847103361c3c84d822297532ea445d511b864e221429a911b094e2264459911f8fda22ea869d119064e42fc197833f21a52ea645788531752005a869cf9d20b20e9c305911b0ac215d4005880501e6434a88ec29d1cc5446e193860b110a14d425384a1222e22fc45d9033220e321288cd059064e42fc1d3860b2232003c0058e41115e214c3368d7ea22b1fec64250ff86a209f2830cc8509f626a213ece8b04fa1f1c8304b49846a2d22830c327217e0fd4305911506be43fc6ae911720c143fe87683270a761cd439e84a709520ee401b803921fd44561939119074e357488a51198b1214d488bc4a7095201da88ad09f0a7614e4007800b160a390439c87350fc222bc429860916e13576007800b1aba0eea889c575001d007e4fa89cb140e26e45098a0d0b6a007a87fc28707fe43fa888c3730b5d443e43687cc84fb1f1c13e510d8e9e1d144f8510ba2161eb43d48986a217263c3d88a06a21327d45038a0d17522842883c0f3220e284287bc0f313f61d74508427d9d1643dc1a3827ca1c727cc870ca051416256c85ccddd12e91c863908a110fde2822834c099217109f619391010a7614d42bb807921de158419783a70c1609f431c90db0ae6339483490d521c541a688187d884fb440c193853b21de10041ff85350ac243b419783a70c16417c7ce827d0b5e04840b981151e02026407b82a720d2438407991078ebe275a13ec3ff064e14ec1fa877509ce027c13e8037220b0e6439f51039b1e26343d88a04a203129c2548074a1ff0ddc2d750fd939626e44ff88d313b543ee1718d6b0f7d43e61f48a08a1ef08340ff90ed0e1d43d64e48c8513b143ce4d884fb138543c60798e9aa1df0ee41de80131ab943b61fe8445077943ae222870ea1d332144e150e780be018419443f587ea0e4c1dc50e59426438e50587f7134543863ec9068a1bf266417c896a8e431fb439050dda1ba1d043a68972a1bb283c3a38974a1b727d450987491b0143663a885daa1a335ac86889f2a0cb07440c24e8b9d16419400a83bb077211141ff85a502b2435e1a8800ca1ab1fbc83550d38f461f646c050d1940a199c50550cf8e721f34165853aa19b03cc85e89f4a19727ac63e89eca11727e46ec89f69b03360450947a38f46422a842cf9d210943264a6885b132942f64ae885b13493a2e00a8011217a1ce41dd832700be3a2c29a50c79aee1eb44c650c5841a081432e50c3812625ca860c7410e96271a85ed06521820fd41ff8015074e0eec19390bf00be42f40308011001a0454106865b218614ec39a84a118564314602819ea18b1f1c6608187065e182c82c90c51aee422e8458a12a18b42142ed89f313ea1fb44f85085998241648425029a052272a843d087142142162ed8ce5137e273c4fa908509e2421a861c011022a15dc29c5059a0b227cc3a789c894bb27cc5058a5d1409430600a83b8a17b42f485fc15902a214e285ec011001a2c1408a82050a761cf40c250bb86ba0d6c00650b98246045285bc0f30f0942d650089ef1416255c3368c1ea16725b44b3896f10ea258a858c4a10eea1382857c6690dd542b607b80f9025202fa850c0f32142275a855c9c30b762702854c4a118d5429e80090a5854a099a851c97f092625f2850c0f30ec227ea84fc5890a7142765038a1316e227d284dcd53212341e48489099a12e424e6608fd52125425e4f689cf13d626b484ac3c715e9424e2ed8b7112de064c4aa5091942641a67ea8d8099cb41a467289daa11f) (ReplayFast.packedGroup 6 0x2e028bcc65d1c4645e436f51c18e7a1cd41458829238200e28bbd17713ae271c279893ca2ef45dc4dd84f9125d471635c87e8831f063c5154d2f824a34ba57bc0f315ed470639e873503520a2a8dbc73d1b364402415c12f105546965e591c50b121fa2884cbbf18562a927d4c75104b12b1e04b803688031d0c4df4153a36e2b1c0a9873909522d841dd83b921da0c9c02f806107fe196c3308fa9080237d62bc8df4880304540e984710a71054e0a991c10e422d84846860b234a15cc88391090c7a3e941ff840107760c9c02f853b1fa63c043c2878720520a3407b9177137e471c4e451d58cb6081c3305109a2122b1a8d2cb6123493dc60058e41181a00347b88be49f93002c7208c0d001a214c00b86771f91474e146838aa3a301e436f51b18cee2a5a884c5c51a762d841dd832700c2198473d81d31f512b1e0a983a723622d841dd83b921da0c9c1fa805f07fe12a425087350e72440c31f8df50ac215dc2bc85750e42441c8a7910118562b1c88451cf93e235f450151cda35a46828e5c3e9133d472652e87d4a38f27141f489c0a363054c0e591b0a38b11ac5e551b18c7e2d841dd832700be14ec73d8f01170246c28e1c575001947065b0832720c715dc29a4d0593ea1d0c50841539a0a054c39c8b6107760ee419380610cb619847d486bb20c6074a8dfc297118d46f61468280a0d317340e9865c82a72d840a9414385160a0c0a1803682a734140e58152a0c715e48294fd38a6a41a429d415387760c9c02f80610a6a14ec0a98d8317023c040088fd31f52197c3998c0f051534160e583a70c16465483187350e7a12842548b6107760ee4876832707fe18dc3e38d04a3771cf439a828b05060a9c6ad4d0580be37d48d385790aea46e468291a11176201415581a901b60a2a682c28d211a441c8d68f9d055634128dcc285050600dc0d48efc9beb14e46fa8114a0c7418c8dbcb610f8d41a60a99068a3631dcc39f85ef0515418e8ca860b20c60ee41ff83fd0c6e15cc8838b61211a0e9c8d391b11f3a16bc0b88d0520fa283a682c7ed12b6276449f82a11a0946c61d391b1236b27c48d9ca0316e2283a8d8c3a716c215e42ba8573234e441c5e583bb0a76018402f85612216360c83491990022066c8d8821f235146c687391ad051a09bc6d651af8d86466a8d6d08d0f0d46ae3ba84e6a3532b1c3874b738fda27c45b98a02a34f42346c051a5864e14d2831cb6120c51a163428982a3473a741db844b0a6946867ce919f931626841999086a33b064c4ba519587720ffc1fe9194a337087c3875199801604528cac57723272d842d25113990a273a82fd1670f822d74530500d8fae297652e86a50d4627da52ec9f90d56280213ec2b304d1072e0e59193073209f425391208f1f15d423943938ed21cfa16ac23723290b4e31d83b684fb072c8c9827d07320e542538661218a1e3c16a853d02b2297213ec27d0aa6072c8c984a7222609f422583bd08020ffc87682d307260e9c82f835520192ebe4f88a030b6a2eba866c77109c1403639090d1065e0d4419f90b1001e441c806869f219a27c45088a0312b2282439189a0a19b1e8c3eb90cca32f282c3ff89a2a2e726fc4e78c8513e1417e82f83570b12003a892c23d1de5432e0e7866085a70b4c2a9827c85a709f422583bd0c6e072c8c98395072643b48cb83ff094e004c1d3860b233214f42aa82d500c6291c16950859396276c8bb917285a70b4c16582d5067e1e8c84690f7065e3e7484390cb210a463c0c3907aa1974334660832f224a432c0ff81f1030e176a8ccc1cb23260e541c990ed232e09f41cc83a702b2417c862878f0d76003a82fc1590f4615d482f800ea32f0d5c1ac800f0b121b14239511382b2444a70dce1b139d4656121819ca2d31cec2e69168a24b0d4c8588585001a4492854c587215229b463650a98b0e42a2558c2371561464e5b0827ca323197433084230dbd463e8938e9aa31b055477e518b8d42131a8a0d14113b53a2e2538e8a99231dbc6484e8b8026109474551898fea1fcc4cf51878aaa018a8c2c9c909262762872c737047208ec55d506ba0d643928c1c97d139605044b2518180b62aaa8bfd17f139245cc4ec517f8fda276c8b989caa267449c3e09132a2fb04c4099826ca2f70ddc2d650a7846a429a8bcc18500e945de27f84f1126145d61538266a2e71d145f75163a2c645c67da8a090ffa26828b7c9c913b2321450751639346283c3ff8a0a99170a9c5e84a5d88e2003a0e5ca5d04fa458c29181cb02b2112c5b08b9d002a322c007512d846a44b28b6c15502a201cc12080a6a2d70bbc1748960a2d3029c039516793062b5c4cc516588960ef20b5c20d02d545762d886091981423684689f10e92283a745ce8b0a79444e03d8151179614f25d7c9f1141e2ebc5044a5d84fa154c52e50db938e27c44eb849319a9433e4df8a7913e1297613e844b077a2d848768327074e433c8b181592226440c82c853f0c16417c31d863921b6330452e8cc121a2440c82c87bd0fde17544f7508b92a6422c4f5505f83fe08348ae870f20bd45760ff820d20b214fc387915ca2c709f41938b6100263a2c253853ca2bf052c2d6515da1a21c843de50cf80263a2c25385770a793a2e09381510229357664288c295633b04136427d9aba09f4745832f064e))) (q (q (ReplayFast.packedGroup 6 0x914166807500e142268ce87869fa308f416d4defa1ba208473d8fd1117637bc45350658a760b443304b1584862c52831c157014d3c562c5824502263c548aa4e71844e066477390dd02a60fd47fe81cf0a6e044429a8423076e072c305863f14de43dc73882d9165a0b5437e81f09ce32214531830503d620b42e68ad51b360032537c6b91ce120b674d88ba83331f1c0cc83b720c6089c1d3860b20f241f48d34199a386054c7029063044e054c1fa8a6f1c0639ec8e183b72346090c0e5860b0c860ffc1fe882d05b205fc0cc818320c920b687b9127074e20b459e918f236520b6701853b21ee42243d1810d060a018c2b0882d06fe46a2537c3b720c643dc0a991a304860fd411381cb0c1646940e682d906220c1489390891d3625cc5018a0f134229bc4f851c3876e18fa8dec2d903a2470a8dbc6c7233541962ba9064a34b14d429b843f021a018a831c3f50396469483151a387ea054c11381cb0c1644c470188211cf622ec45380750e8e467407985770f0e1f1c88f519d806e00e48de517382220b82773c3f502a63b9c7fe4c37848a1cfa1dbc3f5076e054c5d4c5c522490ede1fa8153175218dc8d18e9d1cf6182c1138821186e0edc030819f22e530de1d388a710a622bc42785b5186d43ee87d82d8a32b11b4238860897530fd40a98227074e0eec1938061104239ec29a819f175245ce2ba91578486453e2e490651ff706ac0064ee786221f32422c1cd03090fd60a98227074e12a44228d01064e0fd460a8ee687eb1f1c1fa4ee7914e214c7fd8fb3109d0fd677384a9108a34041dc863b245e1b5c1fa832721da1cf40a981cb23be1e3c7b881d105c214bc8294ee7908a072c9084d5d93f21fbc4ff4d018c720ee2422c7c702a6211468091950776018411383b9033e128485083ff064e43b46ae91df1dcd446e8ce895a9dcf1cf439c91fb22ad357625484a10c1622ec45f807510a601cc46184f12236447c4134d018c7e21163e383bb00c2089c1dc819f0c6e0ffc1fa832721da12a425081530396182c68091070e42211460a8d5c908b12a439e87350e7234ec42291fb236d34ee03a807700e6453a680c1cb246d2ca650586a314252c560eb82e0956334045584a578ec234b41e3869f162917c64cc866d1339089e5b0822707fe0ee2113c15303960c9c59483a70c160eec1dc90ed07ea416403085f10c7618e44108b29046e48448ff91df245e339460a8cc10dae1e3c7b881d105b20c0c89c822714ba422c5d0820e908b172403d80790222479c36e82e102fa18222f8c3b914ae0eec030805f02a62ca482c81cb064e208411b91df1a7617c418182d9108a01d40ed4845846e0c0c16c882102f221122f8c637074e089c82985750be2213c45788531bb2005a2f8c2370b9200340d581d1041e0b842f8852f0e7d34ee0a981cb064e477c8ff83b90c6e2084594860b1a763b9c60a8f7720661c8488388bb117e13c48474b3d93e2254459e8998a2af00348328d9b03fa1c3a7e4c8bb00ea01dc0398fc894af0eec0308153165243b40e58327104208dc1d3860b23fe477c918915722e6295c39987390b9e14d40c0857523720a2c15391e0a2e7330482c8237030e066c0bc82d90606176c8b951bb9406267442d895494af182c0a981cb064e2ca441083bb23fe18fc1dc90ed2462455c02f823714ae381c181817120a60b6405e857504de0e0438782070dc1295e91891df23fe428441082370c163e7452b85350aea21746aec8bb1aba22fa52bc821046e1cd46f591ff046e16942978a57237545ce7ce9172a2af428460a9156a3bf04448ef5173a14245ca91cd10103b544e68358a1313fe28344ae89a5140e44e43508bf4a0cb419400651b78e6a44248db914ea46f1dac76b485d801a07440d48184908b08dc181884510b948ce60a8077246548d652e87a30fa948ce32d91d50dbd48c62bb85a4a1a7434c4af51e1a3c2036a917c07500ee01cc7b8522d87d2260a85ad0b512e148ae0d78282a44327d45098a0d12ba48844bb5077a0ee25720a9c15307720ffc72d815307720ffc1dd805f064e43b45b081cb0ed248945c0828523c23c0429c853b0aea12a48dc522987fe0acc58190530e6a1cdc7e9853b17ae00446c1522785de3232912c2af1a3d488e2898b02a44319dc60f521f93d6254c4cd8b3512d9325e4c18f07130a325c4c4521d93de486e4ab899f166a25c290cc7490bb9485e11a82a917a21cfc0bd8bd6a42b085c6a7521384da099c15a80bc97031cf429d8e7b170148463b18ed6a41f35dc3e0520d9aee1f048b5898f12be31944bc520b8f0e0a749015209932632144ca5207936e30f45025197819e3bf27dacfb5232d48163b787e694c31f043de8a610cd2262456b899ea4072534642894aa33f28ec8cf4e218f5a3a3c71087d4a40343e474d51ff894215cc29a51fd93fa27644db8b8d140947ee2ba85a4a3f325ec1998990a3ef20a477e8280a3eb38f425d51f384d60dec13651f1851a09ba8f7c4a9238147b64c4814112e147ae4c3814112dd47a604f8036a3cf1cd473d51e5930a0ccc4cd51e182ae47828f1c1e1030947860a785389c7b38f44e551df8af214e28eec5790a72051c2d551db82422e0209dc4230275086e10d81f0a2f3074c8bc51d992ee0a4c4d24e219c42267a8ebcbed1f4e3a3c5f251c7824a) (ReplayFast.packedGroup 6 0x1fbc502895b217227ca773c0711dce0b527a1c5d5212d3b9e2538ee69e2b33948e44ef585b207ec1c24ee787324482701c9b112aa25bc4e188671271086e7f2821b00c5360e6978d82913f1f1c03882d5113e0e5425385790c762dce877853a913f01c41ca83990af215d400791d50ae6072c16a92110c6a18ec2b08015074e182c44f8e03077a01840cd8b7321fa3b5c4db89c913fa234c4ec4ed78fe2264c4ca899b11a626425b9c59d19ca087c6a9870f0d3e2dca74ece7b135213f44984e7b89de13cc4964e79935a26fc27e89349ce319b45d94e03872a129c29d85790ae6484431a863b07320e9c30590ed0b5e1e4439f909d046e0b3c83c8b2d1aff1fc44cc8993132a266c52bc7d31321227e03885790aea003c16a8395094e14ec0868a57039648441cc91d50c6a15cc31d85610c16227c2ce859b077a01846bf8c05065a30ea6bfc7a319ca087c6bf4b73a0f24264897489f894e484431a85730c760e641d3860b21da16bc3c8873f046e424216ac071072a129c16a853485af43743c58b73141d0b560388395094e004c16a82d70a7639ec8874445913e111216bc2d7105a0b540388395094e004c0e5853b1cf6360c436857702422cb47ce4def938e124c4eb4d7f8e1e1a7c8d4912e85af15dc16b43fd8ed63f9a16bc071072a129c29d82d50026360c090805f0732089c6bf82d707fe0ff42d742d7874e423430585750ae6123c88385af09da1e1416b4deb854a09ba6bfc1cb00e20b541ca8399044e129c29d80131b06048402e8e7b10da3f4c00a83a70c162cb46bf863721ee42740cd91a1239a47c49004d7f80e20b5425383950a76004c6c1805f077934fe3b98e789a5703cc8d64b2d8aea0e2410f800e94a714c45088a090fee2682298d189207111164fd89b5138e234c4eb42d58f8e0b521dbc9650326252a16bca0313e2282433391ce85ab01c41ca8399044e129c29d810d1cf600540e583b7105a15dc7ce911f043e0b548d784450b3a3f941c442d58aee15cc8838015223e20b47ce821f0ac2182c876870f0d3e0b541da912f113e3d0a16ac82d223e3e7410f82d70396018c7f282d51f3a447c7f2821a876f15dc0388a53076d0b5616a82d88437072410d43b78a6201c41ca8399044e15841d3860b076d29be0c98bf294c741848474a5783f60b5a298c53100e2294e2538399224914c60388395094e14ec73d810d039614c411b8643076a018c76082d90392077400788a788c611c43874531a1ee01c41ca84a70a7639ec1cc8227021a00541d3860b0aea003c32183b500c606740e4821d03e23f941fad18f23690b5e0e4820721d6018a113c4a71cf604ec8ea800e80e30fd4038853520a63a72038c7c700e1066684b89f480e3054c16b83f50332380c29d810d00e2089c1dd83b900c20ffc72d832c887f1d8c66743b78f46427452e87d5226a1d744fb8b7113d50b5e0cc807107ea054c11381cb0f9a0b5c89891a504863f5a16bc3a71c06208473d82d70b12161c1db82431dea00321dbc60b115e229c44c88c30e9a10fc1db8016887f182c31d863510a622ac52b88a085af380c73d82d7087e090c8de443f9c0620841d3860b115e229c44c80170e9a0ede3348d7e85af380c73d83a70c1618ec31a82d704860b640e8800d0b0a424216bc635059b173c890419980e20fd40a981cb03320b5c44285350a6e3ff47738a6302220b440f582cd05a71d8c3f342cd887e0b4c2118153059a17348a79178859b10fc169842300ea0b341db865c85af1f1c0e582d7033201c490881cb02a633f41fa8327104241941dbc5c5245d0b5e8408070833301c41fa81530396209c3e68199110a14d47fe807500ee073c5969211059b458474e4199839601c490881990396054c413807107ea0b34410853b245e1d942e282d70cc10b362988e9d05b618e4122922e8333072c0a988270f9a01c40a9863b1d3a2084429884f0c6a22841d38227224e3254453407187ea054c0e5819900e20edc1668a531ffa3b9c182916294a71f1c416c5770e410b363e78721059a3b5c3f485350e6e195c16c43b780e206641fa815303960edc41685371ffa3b9c168830514de3e72416c1cb02a60fd40cc8071076e33f419388210a7639ec03a82d10cbe1f1c35c911e876f209c3e782cd110a3ff445d8899039e1fb453788b2859b209c16688211cf601d42bb911e859b209c29882db05ba09140ea865700e6294c88f407183320edc1fa8153044e072c3058e7119fa0b3441680710cb2208445d88a71142005c8ce8d3e80e30e9c832843f1fc233f486e80711e2a3f22416c3b7059a072c0a981991ce233f411383a7105a208445d88a70e8e1f3c7e4482d83320edc16681cb02a639c467e8227074e14c43e682db21ba09147e442cd859a072c0a981991ce233f41fa882c99fb30542988b14905b20b4399873b0cb220846f546598e7614c432c482d864e4192166c19902a6072c1668827848633f2166c3b70c860ffc738819907ea054c0e5860b059a1ccc39d82d905b634ac0ea81131176214c55d80f322a6209a166c3b70c860ffc738819907ea054c11381cb0c161f3416686b90cb614c452942cda1ba43dc6f7843f0a620b6c16e8245039e20b4031816f1c0d01c68328531162a04ec03882e1039e0754031812f059a418c8aa42cda1ee437484488ba80e3)) (q (ReplayFast.packedGroup 6 0x12847138938996b01bc7aa4b3d87661a042ea44c3858e260a1fac7a9196a43dc2618953167a182c3c387d9051a0a841978937046a39a41fa4b3d8c162cf2640c5531fe12cf62b087850f0e13b415089371ce60fd2261c7a9196a190c87b860b0d562cf464087d50ac2130c51d89470f0e0a7c492878509da39cc90544c38ac2423c2768af5077e130c858894c99031aac3d48787053a0a846408a3b12561f542b0878509da39cc9044c819b560a746408bc503662fcc8da4c81846a320457a908f0eea130c4ca4b3da1ee182c7ff8a3b16793ffe4a88cb521ee182c7ff5113889a086a7ffc9bf23ce0a8449a8bc51ffe444a8f8c1711695479e46389f2a39f0c243e751c3828e469e090817299f7123428185a4996b43e465a8a3b234d29c61978a70996b470c321860b21ee33ec4f6896f196a25528e6c48d0a0615cc0f991c98f1a169267dd0f719f6254c4b68cb513d532065e2878718fa06841468c8099f71aac3d190f719f6285c3ea84ed22ee15842468f8299f71aac250877515ea285c3ea83bf09da33ea8e1d08d234d127e06b83cd00750afe15f849f125d46f62b990e8a36b0a944ad90f505422cc449f51b3854a122c3838485200241441c251afa0a20a128d6c29d053e24928d4c9850d56261a8d3d0f71d37182c74d51a5a1f243c28d1c07b0af2330a8c8c54d0a96203a8c4c0cd006d43a687489d28bcb16f42f24f179e2e46240d49190a34313ac1fd84e4a33b149c8c7c5350a7a1554780480b9f062502218c80b107e10c28c4c17d1e2d456614b82a1124d10c61f783f1086211ea61cc32f1871194e16f8653104214ec39e84a705be0b6c0eb832f1f5e45628c3cffd0a721cf432982dea2ff0c140f182d894e70cbc539500d865e403247bc23d11ed45e609585aaa2df36b43c55161821a0cb28aac3a500e9454e2c48a5ea29f0c445105137865e324a898c5530f8d435e1a990d6a25f090c170820f022200325c5c2451715447e862815919e1447688e88b6a21f0efc0a950ef879a0e92875cc131255437625385370a6a043420d8062a1b714d429f87bca19f1e3429a50b5822622146fb878ca1171e34201507b867e30ea82ec30502fe2112201c5ab080616a2686c245117533c60058804973b1e347fe4a9f89f62a7a138c6bd04e12d6e8628d0c8f1b15448c346eb8a0e3e0a2f3c52709d506ee0078efd0375148e19f8cf087ff1e143c6874112b60a8449f42d592820a843c541cb83e6018a0a9c9fb15ea280a038c0710896086c29181cb04360b540a9876b0fcd0e56253800f022214f20a9c0710aa60b5403885e702a6112c25383950a7a049c0098115028e43b41de83ff0b59179e846807108962d6c10d82d50a7e0e9c3058327173a0ef41dd83ff0c6e129c8668721220e45bc2aa8063219636048688cb0843701c42a9821a87eb270464289d08437072c1fa9211043601c422583bd0776129c00983ff21da0c9c16a853d0aaa41ea10dc07108960fd459690590776129c8768b9d064e2d6c16a81cb074e182c29e85551e9204440318ce521961b5c239800f0392179c7eb821a8bcf1b5c8688cc120d6360452e908b0bce068410782110baa1bac4f743f580e2112c1dd84a700260ef41ff90ed064e0b5429e855520f6072c038844b0776129c16a83f5064e14f4088863f20ba003c36387e887eb01c422583bb094e0b542aa83270a7a004c1de83ff21da0fd483dc115028e16b21fad0f700e2112c2aa8063064e41645ce853f074e182c86590b507ea3e9439090d121ea32c46c043f5a16a01c42258b9d064e0b542aa806321960ef41ff90ed0a7e072c1d3860b07ea3f947c1822122ee0e1415290f720f645fc86d507ba2de424c86743f580e2112c5ce83270776155403190cb21ee004c0e583a70c163e741fa8ec1046e0b640ef907aa173268417c8972a16b01c42258b9d011942769059208a12f1cf42948df69e931d9c7a450918b460e22844ca0712de31944ce5085890a1e3a82ec6c50fd1416e01d803709c540e67f281cf104e06741108fe503e1148e31c83bc85ab0b540e5921105aa148c038844b165a154c2c98fc99cb641aa291c5730a453c564e289710ea647b2291c2d5039648442914ee79296270c4df8ddd12c92ebe3b08c3c8a4701c42a9852296e7135c4b2874f12d5148e5b982d500e2148c2b0844b074e182c5b0839920ca0ef482c91d50c7240e46c04b7385aa01c42258b2d8c760ef216ac0710aa60b52416c2070406016216bc9af09f6270216acee7074e182c2bb8573220e0b54416905d175e321482d42d58ae615dc88380710896155403185970b2a0b5483285791dce14fc0e583a70c160874387869f1e2a3e74596838b20020a34155917705ae2dca78ac5770f4615cc883908d0ac21f546c04ee785aa0e64038852323aa4192200d10d0802271a5b9d08514210b565b0807180e2129c1ca87c705aa14d244fc2af23c10b5616a81cb24223b9c44f8071072a0e6411382d520ca0e5425383a70c1643b45b983ff0c723c5483585af02de48a47e44f158ae6440c2b0860b1e2a42725b9c07916e53d0e6608f429f9348847e490b4a1030acc133489b8ed2226a83cc4710db941962ba8579001d418e11b873ea0c344dc4ce421b802a067432083b5043540e63d18f149fcf05c44a04fd7846e0c0c1598ef49f93) (ReplayFast.packedGroup 6 0x5c47f6416d82da15cc2228c81080201143fa90f70c16264c4ca84f122dd11160b68561080201143f690f70c163e744fe89c90ae615d42bc89d91c8213c4249821f088a32dc24683bf12b60d1c4318e9f12ea0a5c3c54e9f854a40041c5859b02e2010c889840690c7182c7c0416d9d3e28ec74f8c8110c601143fa8999133640e484387c70e0205b452150878c1612346d685a509da2e8a81cc6930f8d3e1624684030b4a051c28881729edf061c5424f41891601c4228870f02d6105c3704e9f808a1fb44f989fd1f3a218c305864312b6123420185a502e213b449f82a11745218e2a98e9f080201143f690f70c163e744e485730aea15e43c685970442276472084f1068e218c1c54e9f8c86154c02287ed21ee182c7ce89f3139215443c682211d3e14442d0893f184225d48008bbc9e5f004405e4e9f891a27f44ad860b1f0624fc15084ff1745398e60c8c369c870b1c4cc4d398aa637fa686c97f0456259a62ecc5d136133fe74f895e99fb02240418901078e0fc2664cfe5246d32d624591bc95ab0ec45b841f78d6a23ac0fb87d694c702f41374a458d060bc4687416d8f1a16942d5816d0242332428b48cb9196003248fc187123d232e35e90688f0b05c41c646538b96109451a45bf8d16293c086878d22f2461a24ec41f182909c612290b51ede002a0e5c13104dd063e531914d0f09054e00287ca808b054c022869314421a1c0e58dff233d054e0e590f7141e054c0e5818f141e423402287030cca27c4527898b0bba26844ac89fb02de116c18b8bbc831f072c50790f702a6072c022868b149e1a2487b864313f627c44ac908d04e20434305878d031e15cc24e8e6312e6064c5078c8721723ad4522449d846e3b0432942718ac2063e086878d211604ac8c34045839601140c7919f1c0a01120c7cf55008b072c87b8a0f008a054e0a989fb14061aac7954153938e27c45078a030cda42344ac89fb0c8643dc305818f134209c44c5815308b72ecc4b941539126236448c89fb14061aac3d085b3054a08d40a98bc50d5a16fc63e849d0342390c197814505061dd44eb8dbf04661cc2138c9fb12b216cc15d8a0313f6246446c81530d5a31f422d8f2e831f15843058271031e275a138c9fb13e2280c8468a0f190e16cc48c88d9112615b42b79087066a28ac46582fd2391063e281910f2161050e2e6824315a90116038827121ee190c0e589fb031e050c4b98a0f0f4242344ac87d9196a01144c54cb5891a46f47f287d50fb21a7c197870f240233f491b821f20ca3432641c48d0ae6140c8e68d390b5a1af40b48cf08287072c4ac89f112e6064c507908d13f6190c87b860b134242e475a8b35190e262c11e8a45094243ac3ba808d0b9a3d0445d8143022633fc0d84a45938e283c2d9891911b2224c4eb8493167a1e842d98cd919061cc412a83ab045e2912565c2452169063e2b08973141e1e84846895913e212348de818f240247ec35d86bd159633c44c5816905de100c5a5853f22652b2e7c29038831f271c4b98a0f0b66246446c88930c16268485c8eb51596275c2b6856f09262cf40c987a10b663364398825524420eac11780b7031d201619a8cb484e3072c84689f113f6190c87b880504e13e161a0834319e134e635d848307a234e2402c48d100a15e42ba8cf10d7a466a402c48d237a40048fd920104421aec35e8cf102d22ef2138c959134220141388e8f13152b2e2b98f84948f0d4c1a88cf084e312348de8ec1159609c42bc857519e2447c0ea85cd0b962e2c45d4805900a12248de4805941e271c2b08c871232224c138898b100a15342a58811066615843d0891911b211743eb86b5145615bc7c289d6900b262c174920e84e33b045658237148e2214045915b1176108c2e681d704e20b7c0888804948f1e340e78a4717160b7c45d852b182943ae2e5842521dd398e086830711ed36ae3ba8f46959708dc760923687eb0214043836a83970fd47aa81ca90b7002c7314787800a1f320e5c40121ee072c4df860b1b5632142b989ce8397216c20083f50c8643dc875895b0f42182c3c3894715960a3424691bd0faa1f6434f832f039648040b785790aea0e2c10f91f68f0f1e1c14f89251826482a875c85b08020fd432190f70c1612348de923f051a0a7415092290af215d491e90eb091a1f543ec869f065e072c2aa816f1c0e0e2c288821f1a6548a624691bd0c161e1487584ed245148fe20090f71595072e52781caa47b431c3d089a31c823f9435e821f06823d3c1c4523785b60b6408691e6a37b1a2403891bca3932cf4408485b87ea190c87b885b0ac2182c7c2920285f71a0c17d8d0e9f0b1234281877515fe03647c292370d16472291dc2a5046a1dd41e883cd20a21b648dc4a7d8b9629f291bc4a10eea42c427283d1079a035c834905a9fff0bf43e0485b9ffe158420083f50c8643dc305848d10b61e143c384ed054243ac91485510b4943ae4c990eb190a4322914c48d24023e0c2d686bb0d7a05a46995221834a1ad44755201891a47ec34581f2a3f7018c0b7908aa3cf073c03151bd8d12107c2a88450a36b00cc01885e89fff158420090f70c1636ac4df4f558aa6038a6d5c785190a13b427f89cf1ce624d2036c30100d90fd687b860b08020fd46d5492383be248a6d5c9c30f0a46f487484ed09fe)))) (q (q (ReplayFast.packedGroup 6 0x63c0229179969a458a7d0cfa1141e063c0228b4d22e141268248d5888b7428422d516f93262584573892aa29b154c895911f22b61cd42548bb90fce21b48a68e54a2b7154c144514d88d614e2899c12500c53a6e2a9840322561b3c3688e9b0a7244c632787c6a257154c76f8288942f03cc50b509d81e6427288fc07b00f21b6a889c60b216d3ede2378fb6a21f108c51a418f831e18fa090c12114c5179e3b787e7041a179a87cc0f324110ca644b81e1065143d60a5815501f143be8b387bd0f823c0c33b82e9133d3b0e005800d1d86214a824c41f209143ae07990f4a1cb017c2278a629f4301147d090e4a1d31b1c1a687e8a1cb1dbc84387e721170d7467850878ede0d6c3f34fa1808a3d3e3b791529d37051c090919897b7110429e4b5d8d721a1c7d087e2831f063c02285770b0f48143b7835d06b6454c678418f8b0e28ec02285870aee06ec079860b031e123484784ed1f0645da2c3c0f3008a182c2c381bb1d36421c5ae89bf1332273c88a89f296bb422c02285871d36421c20081bb17b6182c3218f4f0a7e42dc5ae90b5939213c44ec50a9921a33f447c508b808a06ec5ed80f30c1643a2843c163144237fa83ec00d001e214a82fc3552409161e02285870aee1bd62a986f49e3722ac78d8852a07327044dd8f1b134d1bd637a873505111bd63f186f50f8d161e5ed8045211a440c2bb85871e9e14fc82f8f858ede454c81c4f4f891a15dc20192310a223d3c39a853702423e127a7d1531d62017c0908cc28b0f01140dd818fa11a063a0ddc57709422c943b68f4f0b0e42a48a986c70a0606ea81cc76f0fc61f9c36385e786ba39022c3c58702aa054429e876d2342179a7f6c16f0b553a863b78ea09e6b45ac79a4fa19f4228843e3418f81e6182c0c742278b9610941134e9ba1f203cc74d4fe78cba1cec1704fa180ba1ae43998fb903c21f227cfc73704d13d3e2c38c6c94fb129c53e4bdb808a1ae42bb8bda9d3f16cc74f4f41912a156444887ca9d3f2a0c01285d49bd7073c5c54d898f5a1f52682c11300ed31ce3528c7299f322543e64c8393360a4c4b64c73858e262a558c31917712a9e7d08da29017075c0c244458e6e33e48724045808a18fa16ac9c507d227220b6c9d507d22762022c16d147601140b682d51a0a284487b860b205232048ec878a82db011416a8d05142243dc4ae816d0c1615d42bc8be5043e1114814878a888b0a844a08171068e474a16acaa7147631cc0228ab1131e284c4fa8a1105aa25dc177822b088a257216acaa70f1a08842a89001008a272c6828a1121ee182c321895d091a202c641817105a9320e4e58d8907192ac65588c73808a272c5538d05142243dc305864312ba100c246817110160b5261ec9ff17662572558c045154e15443c689cb04423f9455380451a0a284487b864312ba12344058c73051a0a847f3838c901713b427f880a954f05b45588bb902d92116121884482db3e7402289f5142243dc85e407184860b7a022d0f7008a05b44fd8071154e28ec2b089a10aa634e44c587ad0666038c8958f9e954f2a9c0388ab18aa644c4380c70122f2290a553cbb900e1116e5ec89d687f70ccc3ef4377840a0b6a038c16d13e227ec02290f7211a3e74507807106ee15842b989d707f626d446989c687f715cc3d089fb0c1625645588a030cda320c4c58c3d07f605c449e866d13ae1e8448c8893154e271a1fdc9fb0aea15e4678848d12b2087c70383fb068e3a7c22d4c3d85c614fc3e14ab192b212342bc857519e2087c65a86bd20021c3c4b9866517650dde0228f9d21ee05b44f8908d00e2190c50787a113f62464449860b12b2271c61e8a030cda320c4c5837713ae2ac40b8893d154f45dc481c4930b661cc46be8aa712062f1411983ab1b412ac64e3840321162d2c29f8315156224f2641c30308b530f64e38cb5200248044b986f50d761af46418cf113ae05a42018b4b0a7e2fe449e421b843e1af47a7407182da283c0228f9d13e227ec61e8a030cda01c42ba857919e2087c4ac8347070a0a9422d407182da30f44f88a0f138e01143058071136a0ec483e407182da27c45078c3d140619b44fd895908b605b40228f9d091a283c61e821b080605bc0b485a507f637ac1528071070937ae37e821f044233c4031841708e501c6022848d02da3e745078c3d13e201c410d85a507f6100c0b4816f06f20d1c6788f8100c63d0420b8dea9f030a9411a806114c611ac3878be983da3a9a531c53517d214e210dc95913e2280c33689fb0f1a088453185a102e205a4021845b0442123430582a5070a0d1c678910f080e086c1938deb8dea11ca531cbbd08b50dde4ac848d141e280c33689fb0a0616b40b4845b0a0648ec858407192b227ec5018a0f0cda182c0388403110a05c40b780bd08b62fcc0c38dea80e3283c501866d138e14fc2aa85510f1a088403889d706ee05c449e833f159602f45318ab197f225ca531c23715610dde19f838880e31e342aa8959091a27ec28185ad1f0605a422d8043046e01c40f1917f03da2e2c1bb8a6280e301c40f9840707a229b467881c905b130f60b680451f3a30f42ba857919e2087c35e8f4f068e0e2261ec04502da3e743218cb524021bf435d86bd19e205a41a48388946f446461e444583260a5c51b416d888a28ec0b648638b36) (q (ReplayFast.packedGroup 6 0x27f44c2804d13f2063c30590ff0ec642644b682ef12a6474c908832f0fc61a7c106920513ee19a42638e4aa40b1b3c6068b9313361ff461651d3851e392a04dc09b017943fe22b909912da013422b89fd1aba27ac22b89fd130a01348d889f8a1a717744cd50779dfa002c8564e99870e0e341a382249b93372474a4bfd952e25da5cccbb31295115e83b818f0ec64264893804d169a484419787e308ae27cc4ad89750bce2ecc36790d088af115c4f7898312a225ac5fe899888af2e6433b845721a6251222bc67708ae1ff487f8e439766251a5ccd21b1311235e34f9127240a0d741ad88d713de26b44e783c70ec230fc4f686cf173e42ec005885291af1a7c5cc8e4311ae25fc765897a91af115c46b87fd1321390e4ea8ec913652e664dd87612071115e33b8f34886733942198b991c8627d2219cd7719ca2754506888f122a27144f789b309de16cc1d885d5241a3a6434184330a9a3b1422b5077809a426483b8641147a063a83bd0770eba474c89a5077a0d6449c91391471072482c83b52279e2a28326c0cd8113e9482e1f48fc19f8225aa904ca0b0d4a284a903c9ef0d4a27d28e8c07b23a148164f989b71d922762900ca0b13e626dc50989d90d4a3b228fdc44f0d39474e5069077a0ee27d28e6c2b31f31472652e86a1140d46f60069104a343030c771519f806e2a528cccac717ad463e1d889b89b0341644e589b90762360284cc18f009a41f63208f438a1e3012721c7ef0d4a390c4c14e7186ba388c77e8a9497330fa44e588d7137120e641c898e94af002c83e4839a45a2622026c04d031e18ec8cc8f4312da063c4f5863b135e27041d889d1197624dc84c8057a43e2612026c18f009a20e402b89f50b6618ec4dc895d0c16272c7a18cd1173225da02bc0571392063c4f985b30c7626dc026860b1e86334488d8a848fa714fc9064057831e013431d8f4300ae1fc43e989991326295c4ca47d3831e18ec7a18cb50fa626fc4c189511ce242644b5913b12691f4e0c7863b1e86463c4bf897d0fa625ea8c7ccb50c7639c484c91031292269c4b1892d227708ac9135103a31e0bb63e9894b12ca44a44974057831e18ec0268f4320b220e4863875d2206220c46489ad121226fc4c18951139e124c2778cd112d608ac1778c8d126a42644cc828f0e62015c12c8c430b7a0bb2881c18f0c7601347a190590c1644ec8cc9103128a25f44bd897912be3c1c1d8828f05f23362881c63b220625244c88b3512c5440e8cd916b220646764a6899512ce0a3c1158c30a2070ec42d9860b00b6440c6698cbb1285466e4a58965166a264a8ccc04d031e18ec7a18cd18ed2301415481bb0a2612a42538cd1155544ee0c7863b1e861d746b6913b12fe25144be90a312f60f1c2778cd3099624a406182ad02e2144c07c513b8b66063c31d8f43196a182c738913b1292269c4b1822b05de064c5ca825d0966436289dd0992276463e4a689bb1262259c11582ef230f0a54618513b8b66182c8498dc70762440c6698adb1285440e4938b991249371e4a58965076e24bc1778dc6a1330ab431d8d6d02e2144c07c80fb0b5203342aa80bea12713bc27b892e9f0b0ec4542891f923e12ea7b7cf6f04cd39c615987690376429c91184a9094e33466938b6b82ee00e259fcb6b129928de11a9051237106ee15481ba8deb16cc54241bb9af208d490b873f1dc6172c56341998ed208d45e28c7d03420cbc59f404d831e18ec30586f5031e01340dd863b0c163d0c6728199146e27620cccce51ce206646728e9b07622b5450389d309de4264602851319a13a6e4e4899312fa272c78d8b7e9ce326e44c8897b1f422dfe3f882c692071fc44cc463d938626fc4a58e7112c901360dd818f0c76182c7a1863d12061bd46728a37009a25244d889b9135a19b4156876917e62ecc5e2818712c60684911913a809b330402683c71e363e1424984ef07623a540618ad9212518f60c7863b1e86182c31e8903935227644e989bb15aa273a31ec18f0c1618ec82c8cc10c7a182c0c7863b03763d0c5bf89030d3e3a6c6729207031e18ec3059187233225244d8866d17e62ecc0c390a712c53d0e3b3850509422bfc8ce84e096ff330482c834706923904006800b001e22fc455885316fe22ba481c1bb031e18ec30590591206440c4ed89a913b2274c4dd89cf0cda0ec47a151038ed214142508aff2162119c8c74f8193b61aac4e94903831e4164660863b0c1618f40dd84c119ca063c82c91030c76182c4818a379426281451b89b6920713046728e9b031e1214660863b0c163e044819186a33313046728cc10099461e260819892070ab43b4804d129226c44dc89a712061e3411081f303de0e340b885a1125a2c0c4b190838a7e2fe2481c66d12f623e443985a509da144c481892c9f03063c242807b0c76182c78d84931f0a3e8427783b118c614fc2d5816f06f2018c7c090929f0f3e1c4bb4fa193621aac4dc4f85a10627d278dc9c30d56272a74dc07b00be154420b8a628377063c3b187e30d8e1a7c8a981bb05a618ec305835d21762e7c606903300161d8478d46f5a0b2330431ec9f7233627f20c7c0450dea063c5ae8e9b0c791bd60c78045229a011437a818f808a063c7d091871f0a1fec8cc519b93d627045bf89aea3331dbc5a690870fce454c1ae8beca30f) (ReplayFast.packedGroup 6 0x4896005800f244948b6005800f001a22aa915c9951ac624c2912c00d117d48863d69006a4370b946b1520393463a3c509519d85ca467270bc2e50456358c59a892498e7079c3874289809a27ec90d8288963b119476f4289851201344c58b1d109b385c5aa4289809a27ec90d9203009a268485089d7138e31cc4f8855313160b9411584930ea627ec1448a09109a1fdc9108a0298e701344f892030aa601344c589a105ca08ac4eb89c709261d4c4fd90a1051228244268a0318e648865088f950d3e1b443678d6919e226d49108d631279488628881670b5131ce6398a08909b21344c5428984560a245e75203809a27ec901921b8b6627c290bc54d0971480e026898b163b283c3d3822b13ae271c249875321421cc2244c489163920163f888048013184c004467d993219f2423c771108d363e3c98d8ea3b71da490b4d099dfa476a55ac29d156929362508a4c8e4b0d6c39247c58f8a34227dec3171f793a363fb8e8c85f71fc417d51698eba45a2895c5cb22552a7e0798a9e8a43125429050d58dc643525eac77317a93a4e3b68e929de30c34778416382c6299c7f84ec98d921d8c3f185770b8a16043f28159160a39445df82050cc643142218f969ad3188c76448058f422012004cd6900113a7e3a88e9e8cfb1e9c33e45d181e617425e7c74f179d09c608982709beb477c6fa4db381e636ca8f7c75f1621363e156922494c3363c53051db9052413a8e4c29515cd3f0e3b78fc2968303cc5a04aef8ebe2bba431c59d10c528de1528a3687ff03cc1ff4ef586823bd282ec24320b943260799202a17b03cc8644f7181e642f2570c0f315c12b5e3f88ad6958b003c7b8487d8eea2b12392c6d50e491f163e2887ca38f1fc42ee4fc580c23f127dec05d1f7933663a88cd89eb7187c7ad4de9846e37a2049c247012528760798a1c98f303cc63c4d638ea6358a761c00f1d8539c61068e70948b1d245224fd786823f5a17dc74905f545a63099220967b1d2459e406d8e9a01b2895c73922d144560799114a11f03cc8474bbb894e47ba42ec23f10b917ee2fd8bba8d5b16ec3564bc38ede2f0a5acc76f16b12cc61538b308a431e942904f318e963cc247dc0f311f5301e0798c0690f703cc43d4d5581e63552610c0f31841111639e8444a1ab17848e44e8b8ee648aa0f9c69303e5022e745808a823b03cc08e4a318ee228c25eac5c917a9407e3b7901e82331db408c4ba38c1e2e8a5bac50716e93dce2be8f72990b03cc6424f8f8ed63e3a778c2351de120ee079883a96cf06bc5b34b7b81e62dea58dc5cd1635200e0798802a18f03cc545501581e61e2a3c4c0f30f1129e60798a78943f03cc50f4f958aee44aa5a4c2a516913d563e890d49d9b15f480a4d9580fa3e526adc76b1b290b3e16791c689b71f448634147828e476a1b6c4db1ab5014e0f7805285131ec43d68a0316ba2842072c085010e0db2026c04d01ca3b347aa8b850aa6115c5dc87c70512335c44a8735024a04ac3ca85390b56143c8d3c423091d45162218698893f1da428484e5093e13827aac0e50807154c22b8bb90f8e07bc70b8cd708060c8a766c0e51eaa039451d8c810aa62ee43e38cd7148604ac09285ab090a330a6ebca13226a45122f5c6190bd52fee5fd861f0c2e255a5fdc9b30c3225225c6c5ab234e14e25c1c61f1719235e172921a81cb235c0724b1794262c5c50540e581ca27244ec898d20b201345c18a13218e27644f989fd179e08ac9188974979f1d847664b8381ca27f44f9804d0ec61f8c34f87950a1e3b2c4db40e581ca235e3b38505009a1e52072c04d0e3a0392219c5131bad03960728bcf11ae27ac4f78b830a1e26b430b84329707260c4cc82e9009a1e7c9188bfa91af039402688d7130a20e44bf87630fc61a7c765897b0a1e2614659883891af039482c8b83245910ce0729059009a48c446b906b0865235e02692310ed2484446b87e2a4631da41548796a45b27e4600899aa43708ac6b14bcf81ca41644be89bf138a30044c940e5979e0ab4072519ba41625ea8b5d21b12d903960268ad1179e466c026876905520abc072898312be2514494920b05ee25ea072cbcf1ff20abc154919b22d627ac4e8896d12a624dc9058cbb135e0e9c28780e4a2d72f3c154916b23362e0c5fdcbfb12d62544914c22b19192e0e3b4804d0f2a2f3c154916b233646745e7850f05520abc82c919b051a1d845c1892712c6334c4a152278e261c4434586e0a3370ab44be89bf0552466a90dc937135e254c905c29510cd2d8e11587a705da3b344ed910316c50bb64d389bb05da272a902d1871299474e2e9825c979f01345e74b83a2d62e0a693c3b119752e0e1158b830f4e3b344984b6b930a25f44c1897b1e06135216ac2d5137d293611a84a9094e349c5b58a4ca1ff026409180bca133184c5f94cab845632aa619c991186624aa7dfc61f12a13da64b689651ed225aa391c983128a257c6ee89868e03273c4b3894d1bba274a22fc96b0cce25ba201c1250256330c29c845f0b55013602687230aa62ee43e3870103de385c66b83230d32049409585390b56108c201848e9c2f2ee42a98e171482299422491dd14c5373e28a8dce9c9726e471e8c628e47013422bc55317721f1c002844308924774872409b83da3efc04d8266831f199c391404d88ae))) (q (q (ReplayFast.packedGroup 6 0x393e0eb8f17182a19745348423041a1b7a721c1ed033d37b625084e10a4e14d26e8c1ef06592d6e0f58b5a8b0b08f43b38ded01a60abc734858521ae3b8a6e4cf4110e9371e58282869b1300dc01c82869b0714343b384a11bda034c04685851756139a6b4c7350f2d340e2d986111edd33fe21191170a7506663098198995327ac4cc895113e627b430c918a9903099416f4c7b932626fc4e289cb1386063c4a542d585aa270262ec7691d0e1ba401c919e97b30cd463e4b63a2a63902591c8291dfa32a256acdf703b529a63b4823d050517963b083c90bc928ee2c5891386b21f9a486cc191d0d221e019802f1d2921d63e3914f0f91218e2a68bdc872b10941ca47538ed208f476a828a8e331f643ea832f0d3e050a374c5cb12251a9e31d8d0289b710940eb807282db05b44e742d585aa272a26bc2b30ed2396c11a90510506166c7b591f681f701342bb897712ce25b405185750af215844b580fb12e2393c6b48a3d12c503ee4b2896712da033407d8e7b182e258a051c0a312be25e40268577131e25f44c285750ac2260c26b8c810aa61f1c4c486650d4a1fdc673894489af26144bf898d1072218c31d850f091a1e7c7378e128147136c26b899b0d4e028c4fe46a7938227ac3a7804d0aee27fc8e3866d19a227da26bc4db09ae028e2a987cb000a29946d1804d0af21da4154805b149a028a26bc04d0aee18f4672856109ae16cc4cc89f3248a27d231ec7a70f5a284a26bc04d0aee33942b084d720d6388431e403f8de219e401f467fa396266231ec04d0aee27d4506860d19a244e226bc63d009a15dc67285610ed20aa4918805b0c1618ec6688aab030e19fc26b91fd1dae2a1462e467f942627d44dc8ad5140d18f6026857719ca15844c989cb0f5a18f464089c5154e1fdc63d463d809a15dc6728cd11d35136e026857719ca2584026857712ee0ccc3d6856109b625d42a987df12ee3e1c0718e4e89b725843f88cfe87cb19945fa42ed85020a26141824101b5086e14483e5043626142d9898284371c642bb8ce50aea15e42b084db24820bb44ff89fd0c7a303410f82ad068e330410d838a8c7b35740a042eda482091c2d982ed147a48fc4e744db8aee33942ba8561048e136c2a98bb90f8e0b8c0f78cd7064604ac33f863d13f227fc4cd87f71c4118f62d989f5137e18f424785af0a263e042d98727133227bc3fb91ee8cff038c660463d93ea371c903899916f227ba26dc7270aee33942b084db13fe266c4fe91e51645136e2b0857719ca1c9c2d989f509af27cc3428b23133110e68e3899c87cb0a242bb85750af2158426b89c1130a136c21c89fd0aa62e145aa8a3b177227ac4fb89f903de290457e9145089a11241f289ae8873270467289850456091c1778439019a24dc646895288732614177875313fe1eb44868887119a27e46ae8a971b12483c036867f0fb210e43538dd089b7091c90f44d7851215dc67285750af2158426b897f131e3e9c31e84db0aa62e145aa8a3b1772260c8d481ef14823b2c8a2844d08920f944bd44db92fa1d4c7d390a312fe136c374897b078e13bc80382290ed20ab41a38dc88dd3136c4c6824701f63c344c4463d931e25f412389790c7a154c3e387cb03de0c8c09588630cca263c2878dc70b5e262423a87f70d4a260c30686e88c7b18f4431c8d312f518f64bc898d0fe2136c9218979131a29a459c44d7851215dc6728561045618f42a987c70f9607bc5b18b851476290426b910b228a1134224887507ca2f644d489d5139e2bf44e943e58aea143c2d7911106fa1e6439a88630a760f940098d8290eb396c287887496c7154c3e387cb05c633945b18e429f0308ac9154e438cca390c02d822b1ac62ecc70b89469c87264c4e589c50f5a0ccc35287de96c7154c3e582470f8e07bc191812b19ca1a1c8858b631b8e390c4ed89951f020fea721c8d3132226e47d083fa9b8f143c7034b639326272c78d83fa8c7b0a242bb85750af215841238e4305da18f44ec88d3147a26da07dc0cd0c7603ea31ec2470af215d42bb85611c860bb48938ce50c7a2d8c3d3822b17b22f3e4ed87ef13a92d8e3d382471c860bb4893822b19ca03345b1863b179e0bbc11582471b8e276c88189a89b8f234c4968c8d12912d8e3d3822b19ca03ec5b18bcf97b2273a5b1cce5048e2d8c415c2ad0f3d18f63d382470af215d42bb85611c860bb48938ce50c7a45046728bce8c7b1e9c1238e4305da449c11580cd0c7a273c6728bd881f7143c24680431c2503360b882b70a263c2c6b680fb01f2033477e80bf043e0d1c4154bcf84562f6231ec2ef045618f490289308c7b1e9c1158bce85db27249128dc7137e272c3f789c5043e18f48eb82ec9b8f27248938ce5230626fc10f8dc723af05c415b8fe88c7b087c31d8ced0d7a18f2721c247224e33949238e4313b6265492289d89c87475c72189f3120627d2926c50f1ba9390e8358e4313462cd44ad4e4391a6480c92587f113222ce43328e42a4972694924cb3512b9480e5f287f117d9475e67282472406234c79a91d70cca492459c8e21141a19dc4fa4b398c76123459c524993223a3c4dc4d639332358c49a52479326272c4e492458fe23a3a921cb11131149065c28cc0a47f234c4d64e5f869a397a051c53b014621b2785c2b70a2a3c2a91ec34d18fd) (ReplayFast.packedGroup 6 0x8dc18182b304d20cfc1de447fa1fe248c16f43bd860628e41c3817121fd029607d833f0149033624285750e2208841bc878d0b55029605280fb077a01f403c80cd08fd06a65a781a913590b460e882d1247214ea23fc769055a31ec5748acb01b50f8e70189ec870308843c685ab0a6a0e046b443bd81f61da411e82ad00b62ba41418bc11da90e7e2ba857921b903ee1cf80fa83533efc4f540fb81f606a4103820d041611fa0d4c0fb06a206a407d807d07c602942df85991baa182c1de8cc101f601e403e8769047a016c3cc821b051a398c6ba828b0342228c4ff89db1372399c4ae48a3a0de380c5e2916b1381227639b873303aa1a5a2dfc1a901f601f41f180a51c0a22741de807900fa38143b4823d00b6086c7318d750516080c0fe82d905c216fc38743bd83aa32d41de8b2d1fce044c451489d8e221c240fd821d077a3a8c34d8dd10886113416c8b8b0e761cf41219154877b1a2452783bd021a40f4451447f8ed208f462e43e197820b820d4c0fb06a2227407d807d07c60294565847f21da228c0528e050f462b2c07d807900fa41643b4823d00b63e8406d8bbb0516448410181a90b9e0e8c16c853505c614fc48189cb227e0f82481d0890f861f04336890288ff01e423f878d0392087438780531875227607d889d0149228e0a18a7d00e9227603c8e050ed208f402d83511596036c145820303fa0b64170870b0b7f04346e840fb81f60e7e11b876900b633441548a4d155644840bd8c1881f7029470280fb21b60e7c37d869f11460cbc672805b09b63e8486e846b171a14fc2aa81730b5a13b46bf89cb07c3392c4fa439f814a03ec702823d00b6136c86e848507c21c3c11181e700ba07741cf43e1890a381426d805b047a16fc751889d1ba20e7e0b982df0b5614ac294908522420e7c1f048a3814a03ec86d8acb11461bec68c847f0f1a425c3b4823d00b6448406d828b030206c2451c0a501f643ea23fc8a308fd2276691889d002a00341f09084a1f738145658769047a016c26d90ab21ba036c242828b08fe1c3c0d8805302fd03ee2b085750af203ea86dd231014a381402d8fa119ca136c86d832f21ba1214723869f1afe467a86ecd3310b6295c9169225241639b286dc4db047a1da456580db05161d4c0d88829021a05fc2428dd1065a079c3894d7f9afe34da855c22303ba079c16c4d1980f640943704c178f1a437207dd033245a489427780fa88ff16ac8e181730a6e04ac68c421b86da2eea07dd225206648b460b8c0c814b1ddc05280a38436013405185750af2135c07d40a588fe15d42bc8c7b01493a56094838c98f7396c19f82ad0b360e2c53481fd23ed029623f8575014a14942a9878d047a3a546fb46598c821e52052c47f0ac2339405290fd0cb241ac91a4659814a11fc2b090fd0f961f1c02d8313061e3f8422184491a3e13b432c88a118f642ac4c987f7138942ae60b900da2d627aa63dc9d50fee2652450c9b30fee264232cc8211aea0c3c2b090fd047a1da42bc8575114214ec165828505160a340d08bfb18f641bc7018bc522d5029611e876908fe15d43748dc91d2a029432c85cd104248ba450c4a709520db45dd90d71141029623f85790aea08f48908e870dd214bc0524d81856e05c428980f48f1f42ac51789a688ff1e3c23f416d82da2742473c93712760fa449a478f8c821c7223fc76910ea41648a0913920d633948c587a30dae360486d84a7095248bc80684a90f1e14cc294847e8f1f08f417081d102fa1d4c4738a6888ff129c1f084a9047a14e40868eff0f1e11fc03181cd21f5436e8c588751b021e8c8358ce5201a44848c58e6310ea1e8c11e914120d6436c917818303023176170828b18ba29a286dd0d120b20e8c86d518b847a21d48a0906b19ca1ba48a78739095248bc0eb918b065e3a5421186630d3e34dc8cfc9ff13b626e476589f48cff19fc4cd518b895248bc39c8b15104e043429992331ba20aa452686411c89453e11e86e91cfe48bc0898acb0a7a108c74a4eff8e7a46e48e08c5d855e2f02455c4a7222e3bfa451c5130b49228645788ab002e228446188b3078e185c57a40a58e7a41ac8a7832f21ae0d4462e8017117e226445b88b31b12097c73682af05f2029442d8c8d1145453e58a8eff806e47026c0c9ff1b023bfc4fa514193fa27cc77f920113f944e643a84daa04b0e540888acb162a01ca1cac07900f60e5226dc11100f208f41a9875305c237dc56582db019e1e3486e91e100e6136c0be91a31136017c19648758aa62ee443a8bad06263f842248a650b5616948ef851302e532a68688ca913dd37ee4ff895d1bf625da60ccbd70e7e30648124f6192da25dc4ba8f6112d51a7602f805d0d393c6e78d89c0a223222c46889111039440e44188c912122072803c03b006e13aa6e3c76701a60abc6e38e689ed70d7c8fb4c8193fa27cc2d98f6a86ef0ddc16f458589421d9c11b858505522aac8ed892321fe32027d0c9c9127e25d44f9895b241626da37ac1930de93e1e336896e9f03036477e4e7f848639fa7b5c61115093d0654a8b0515b13c5e5d9894497f72fec4fc89530c6226ba787c53d1e1e14da74dc9ff134a3a6c4fa439988160e647184f0d9bba254a76bcbeb13d93a6e506895d140e435482b445f88be25c274ac35106a62b1273dc1eb033d)) (q (ReplayFast.packedGroup 6 0x48b485782150fae2fac6538aef1d0607d40a2854d103907c603b833f1595073602680a30b8a21d486885c90b8e1ce43b2906b039a2edc03a8073002e22cc45b86dd04be3f2c3058bf510b5073643a804d014617142e485c70e72240c03b8113159614f4197846b08ce073430585ef1f621c020e6c7650c0609dc3cb40a3809a1d9405181cd0c6a1b0424285bf0e221c240f4878d0b56169429c85130702470a0e6c04d01460e5443a8885002a2a9429481f11a021a5419f81cc86df29344b841cd86de21447f281cc86df425c3c641f18486005402687650b0a1e5c3ca817702fa143c1dc86950c0e0dbc1ba81f105be1e34086885100c5181e2c281770b7e41743c68b4e8a532a944428243002a0134051839510ea2e2c68086950a52227c4288ec117b60aa429c826704d2065c3034851882e214244fc04d0146221455285291716182c250839510ea2f6c29c810d113e0cbc380c4db0e020ef472690d1179628344d28de512b92f2e83587011c9a43443d18a331c391c0638090e321a241ac3d18bcb141a2694263895c97971d7c3eb489f835a090c0088a69113e11846c741cd84860b6416d81cd021a14cc42880628a53090c3c68529039a0b7c0f581ad10892e2e442804d01461d940d68584954b33944424a4d938a24364f7893b12ae482c4d948a391462712481c3db1e912216051911722410e5666884230d96443c88b90ce814701343b280a30c6a0e54442801516da00340888f0f09421e5428783dd17a522160268765014618d462e8c9c881f167c3ca43958c6a1d9435b8b8704c62e7460b84a1081d098e0e7868b0cb9028e02680a3110a005448184a104c6243431c83dd149a00348ab8fd71cf60e52526c243002a004403c83430dba1ba2486c765121a103e3ca850f07b9098e48184a1110a090c00a80a3009a098c31c83dd081e0e548ab807902221b7416f817d1ca10e56121817702f20e54728440f85c621d405190d120b241ac3d187bf09b5098e4428243014601343b28263081e455c03c81110dba0b7c0be8600881f090c0bb81790c020e5660c82d884c7240c02687650942221400a80a3121a0f74287879b002221d482c83951d820c341318e6f0aa2121c8ab8df51796103a1cad0d105c60a343b2906b04861e8c73d915700f21b743a9832f0f7e0e52481cce5110922ae5f98a4c910b028c0268765195208f453a804c877b387c4fa42719bba2522051c04d0146435c13843959416256c61689a284e3409448140a390ea01343b280a3094e12a42508faf154a005c44c88b311861a7c3f7875f1a9a129c25480731155028e0268c370c72182c43a876501462e745c5848f00ba09c444280bf072a0ef4366903f1b024372442c8851bd6002c0298f76877b0e5434f86cd1c822fb4007885b1d86131c00b4395954a10946ac4271973a01740268b8b00f20e541de807304e2052c06085130b5930de43a804d0eca31740518c3718762b2c5cd8425001e1b346ac4c37809a1d9462e8395186e01ca5dbc113176e221268cc05f1aa11c0638089d49a1f0adc5da4cd188463342672c24320ea0132668c6cb14f532d61d885b51f252f6e235846717a92ede5ed8bb69953129c2548d3a98bb129c2548b9a98771b5c5828a6d0c01306610686dc977712a461b4b9b807200ec3024b8b846e29d25a7c58502fe3f94228846508c217fa596c00f001a401a562c5c70b92401a526cc251361060e4e589b9030625da44fc765035a2f5442b828308d6227a486c6050bfe082c36e490382861b3400648a38d46270a3a9c601035605f48b98fca8dd31d94728910902fa45ca36bc6051c4617fa2dfc46b08ce17fa2c2c60108de1812046c2b5150101360468577009a12fe1aa9210830b11842d6418393ea25749058940814b13bc66a40a380c215447fe408d8146141472d80a30ae601340468585014902362b984a11e9232e4293853d0a0a02346c18bab238612142d640a5814615cc02688750ece128428284e51e9202941e883cd030a1b5c731803b04861cfc0c18181208e3bf41a88243225e0b6417081e722c10616250914e814b028c2b9804d10ea449c83584a11e920efc28287671bda14fc0c287a321a21ef489a8a13223202920c2c0a30ae60134250876710ea453a052c9b713fa3c644f940a38eee028c0c28a3d01490616052850f030a18ec6ea4185897e061226dd06b142627cc50589a312b6063c50244bf9e860292166c2e31a1d0616166832f014a33941a9835100b6136c8358ac50aea061425f8e9a830b0d4c1a88ac520d608f43b4832f0dd2453c21185bf0e7212a488b82772466075c7218184897f434452e8d37097d16fe3b4914f08461ce488b8a7b1c9e1a7c33284bf1a6e37ea25fc9fd13e639644ba42cd814a33943b482cd00f2016c02184db20d616fc74d8a5d097e243406d44bf8b7e434403c807d0a1e08f43b48bbb051644840d08b9b0732182c25f8ca88b7f01e403e823d0ed2075437482e102263bfc73f807489b7143c2a987cb06263f842438d1e897f4384744899b13f2131c4a942cd8a1e08f43b4805b059a12fc562857509022b2c06d8753051604348e181b102fe0cb42d38181212e4482166c8751b9215d42bc90650436003416644bf8af2136a1dec57920490b463c6842905a103ee12284be814b1ddc05180fb014a) (ReplayFast.packedGroup 6 0x32e2bb8b4d019504566bf9014819722bc2bb8115019643043b787e322a645c4090853f14c10486232846b00f615dc84f81210b5504566c78577022a12843b68b250836119a08acd8f022a28ee2bb8b4d0b162fb208ac0cb115e363c2bb87fb0ede162c912800f10523bf40069033022a1cf4143828d18cd22be2bb905e90db003c005800d115d0d164a382a11255032e6c78577019612843b68b2518da106c23383551f6d032e065834510da3d3c2bb917890db032c6c7858b1c810d166c780cb068a1dbc2c58b631b910d162bb876b0a5e179c3f140cb9b1e15dc7ca85531aea1f9c6ea8a6d0196245c8ff846b1df9032e6ea8d751b1e15dc065834510da453477c8c0d244a40cc007800d0802295c27881150c1e1cf4684901490db154c7ca82cb1bfe1b6a1a2cdd50aee14bc644800b001e003400b87ff17da0d1442640cb9baa35d46c7857710da032c8a68ef9181a28ec91240cb90da37546c780cb0596303451dd03314ae13c45e342cb8aee35d43f385531f2a11ac84f82cb1771032e2bb83451baa154c7ca89bb138634e491289c1138a032c2358465134e2e3428885a490db37542a98d8f0aee14bc51d800b177221b429c8a65198537562bb8d750fce154c0a890bf14ca468a51dc52f1aea363c51d88b69b93282c4fe861521d5370e14e887a9b1f15dc8434d838aee3e546ba820d0fcd3606592820d18d935fe30e89569aeb1cd42bb915a9ae317744c54ccb8c3a405264cc60b2029162e3b7858b19952cb63638a288bf745f4909439b87360f7208ac00b1e1e3c140058115085104662fd8118883712840aa81510836245a233c00b1659076621187330e6a443c33184670022076233ecc99232219f2652c76b194935a67e790b69aa30d744594a218b922f5a0efc76f1616077c3f34345868a0c243f387c90e6e45fc5108bac9a771dbc4e287e714be077e1ae922483b7077c0ed4b9f86ba42ec5cf9104916708d406788b29a4700cc0178f4b1181340664288c0995332a44f74b9b827e28245cd89ee827f35c409f895899cb26d41d889f09953301c4d947b18f62370a064c02f019128a63b78a28993b22144d78c7b8c4e27aa46dc9bb1382236c4d34c5da33a259a421c94b05ca210a61bcb3512ad30ae64289c491031f2c44087c68c37186c4d7862d13f12fae4dd89c5134e3abc4e0441b883614f25e5cfcf22792efe35f86370c052eee4768ebd11d12ede7e790f0973718a44ab4b8b80a63982233c07b08463c1220dc46707363c3a08ac05f083601cc08a4b6d941625c41778988969f0a3489e4b23940a16d44f94ad592e218844b54acb8c7e2b160218408954b1d0c524c621216d23ce1a686d10fd1177e4db89d90bbe27ca461c97b13063b2c4bf48b78ede2c8a459c2a70509227e7c6899a8c37185430d89b2910b183c30d89ac91033384440485189da423a418ca0b0c4227ca410ca0313e219b4507481d8c4e18a44a44819832623ca3a9ca0913de25c483389568e03171c39f46e98d7e29aa34ac35b07f9181e11f90748b3317bc1434589851e2492297c589161503ee31a80fa8a5325ec4c486311289131e82c8aa716e512fe1d88d7c87731d2c8e342f78d9a198a168c4bf005503ee35f8fca80730d5c1fe402b809a00ac01c85c70b92171407d811102b207c207dc04d01f618d401c85c7005615cc2ba8e4524620bdc1cf83dd0d8608560d7860281f708540268039077217bc2e285c70e7600ac2b085730aea0b44089800b01f60dda168c5c90b8e230c459875f098d03ee089800b1f6214a41a88d1901f637dc16845298aa63f845328820898f17242e38a49002e22cc45b87f717d50ee602680390b8a17242e3802b0ae615d417b83dd07722c1460c860287730ee47e5860300ea080c07d43b9a0f2081c07d807485ef01343b282f683e301e4039824503e10e565b6800c807300ac2bc8038859f07740ed403980720856015857518f5028e3f78bea807300ac0268765007218d40e880a316da15e400640a3809a00e401585790eca18d40e88c3b042a2e6c00580a301f508563b2863503a2003c36181cd028a1c420e8c46d08e217fa01cc02b009a1d9401c8bbb042a0054121907519ee14bc0e8807902b22c5436e87531da21ba210ac04d0eca08545dd82cf094e372469d42cf842a00ac2bc82ce870328344fa862313710b3e6e4804d0eca2eec39f8d3b0aa62ee47f082cf083614ea10ac039005601343b291210e7a129c250852f042a074403c815905c22c540be86dd1da507463b2800d03a20b8461d820d0c7209de1ee8c2a842b448401c802b009a1d948808c5d0c1615e4832800b17da2efc720885b002e1a7c76184c683eb1f0433b90de83e32b5417041cd840207f430041458b321e52066c9f515fa26e2051c203040e180201cc02b009a1d948ca9121035a445a015c04d0eca028c39c85c70b92171401586350f2a143c2898039154603345db807500e64372066c0770d82033456540398eca18d43ca850f0a0a21d42e287a30b92171c39d8739028a2edc1ee902b007201d403988991166230c30192030ebe1a7c3eb832f0515051631a807d0d821214723402b90ea013405185c50f4617242e387390eca07340f88bb714922b1403a8073002e226440c802b106222cc45f8853109e40cc36e825f0fde1d7c3128fcb0c72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fb485b486d90b600d46788efd10520a744368bec8597216c01a8cf10c3a22ec007800d00160b2c53c88be8597216c01a8cf10c3a22ec77e882905962fb4425901510db0a3454042cb90b600d467888bb06c20a7416590c71cd90b2e5f6803519e2003c006800b0ff61ffc44c81630595097e12f8c88909f0034007800b006a33c445d8f250f11212e01a8cf1001e003400587410e8e22642f18e6c909300d4678862114ad1f763fc8e9a8fb73a6c720425f9122354201ac035109e2f9201ac00d001e002c12f8035002e1fdc3f78bed1132216c007800d0016214c2f18e6d006a005c013886c84bf1f6c819884f17ca1d7c6998bed001a002c0078035002e3bf4414876904be0b1c425823d05160cbc57187d70fba21243d0856110ea2262427c00f001a002c4278d3317da003c006800b10a620a477e88b7152a212c59a8e6c9a67396c77e85130a1e3d0486e4abb8f5639623edc5050fb52a061a582808fb70034007800b00763bf4271857d0fb6396c5f647db801e1d9c005800d157612846e08be50f5600d400b825f00763bf427185610fee1f6c8e040359dfa003c006882900162a54736803510a61c74305863b0c6a216c9168c0d032616cc54288be806b0034007800b15023bf44148a95007600d486e8a8d8a1e395a540c2af1502003c006800b0ed2362411e8f6a90db377443648bb917613b4006800f001600d477e88bf151a40cc2798d331d5e3d0483b4eaf801a002c00788bb117e2a3481984f3055e34ca730c4b104b5395e31d8e56951b22ec3b3800f09da002c0068a8d0f321e5482d8ecd1cc248b431d80170fee3aba730c00b001a13b400788bb0ece2aec39e8e60951b003c276800b001a22ec3b38a8d059632e4548922d181a13f4429885b1a660ec43cc82b51f6639b2757c2ad17d92a3600784ed0016003445d876715761cf4546922d1cc313f46e38d32951b003c276800b001a22ec3b38abb0942370482d8ecd0f56097c2b08efd10522a347ac8c0c917713b4007800d001633c407988bb002e3abc39a8eb720b612842b08dc11d9a1fcc12f8e609d5f3abc6784eb799e200348a84eaf89da0034007800b00763bf48d58eb6917733c445d84ed001a003c005803b006a3bf445f874509e213ec819922d20b629dc76683bb16c211348d58efd001e0034414800b1d5e44f43f687c711313abe39e8735209d29de2468406917722ec606800d001e002c53b80170c32213a53bca77245a13b4006800f001600ec30580351cad29de45d8c0d001e0034005861f109d22ee30584ed001a003c0058a77193e22ea53bc00b1052003477e800f007613b43058eb714ee1dc43024e9b8e82003c006800b15f2447485b800f001a002c74d8c0d0c3a213a74dc00f001a002c427800f00162dec7368773146d2fc602e81cf1f710e6628183d509c50e5e3b883d51c620e6400a83971ae61814518820b17e13a263b884df02ae1b5a0c8c1910bad384e11a82b311362b340d680969b4b384c03d8da51d0716942d68e6f825a05ca733c46f0819398e31490149cc31eac3ea4e598aca47ba727c177012f2f5c04b9026897f18ac25f4e4b939e1d3c4dd4e438aca376a71ece3d019633ba70fc3b11d6533be6778b5d1375380e4bc87f1131936166c28a129bf727744f3866d13c137d663a84bb1bdb26dc1d889f29bd727744de894f13c226ac6f2c5b51bab0ec43158f9299df2d746774dc99346150c4c94d8f8c6a48c20e6c1cd16bd360e31a8d818eca2a826bfc57f0a0a13926bacdf71dba0b6a6b8c7a90f56278233dc7ff143d19e633c867a9ac319946574d518f961a3c5334d39816a13f425d4d0981a642b2682c63913fe377c4fa4cc38af64042652c6271b6532263e487c70622299a5cfc74f1f092e768fa89ca971b28244fd81b714052d8e8008266808b032c0224b5d892a124c4e6447d890e101c5b085a688130f4c23e8408953327cc5058a0f0c42423a0b6c16d13b529864fa89cb08363e4a51dc46508e216b248bc22303f607fc16c458b8f921f1c2ad80048b0f150c65345778eca2a62297c54317f1119e4ca84f11325106e4e5918f13e9048667289c6819715dc065804d05a21d8c764921108061ba45ac852f0fc604842f38a3b0ffa2e7a0ecc98d13121ff44bc412181961d8c2bb87e3009a14bc5ac86e905a23b2420192110b16179c51d8b9f03be21b47d386690e961772065c577019607643b781210aee032c3f187e70da2422a090c0cb0aee04840ecc07d0d9e106c0ec87e28243032c09085770ede3a842c587e30d720b2a0a8c68b1ac21c2a090c577019632940a88587211a048423348af83d207bc1c444679d4228ea0a8c57709421db45928d8108ce05540a888ae82431ffc2bb8ca51d42162c0908c0c915f2bfc48b853d0a06149a2c3c57716ba35d46c187e70b0e0b2c457802717d922be2bb8f95154e35d46c186c90fce161c7368fc71819161e2a98f95226242fa20dc4230d9e15dc53d9117173a14f43298d048597003c8de4121859615dc090876f14460a4c14f841b2066259c6a889308837185464242cb8aee04843b7922506ba288c149829f12ca22cc49741218da240ba065c577019604842c38a088243032c50181210dc60b2c5078669211a15dc5a6905f134245c46b842cb8a5e15dc165914c8243032c6c7858b19e1) (q (ReplayFast.packedGroup 6 0x1a344e18eb70a1e14145f5471b8e363ade6028b728e37141402689bd09da26ec4e0850f134e1c6c1e3879313961d8c69dc6e31df22cb400b85831a751a363469058825304a474c468d8d1a2dcc00285e29d5f2aec4e2468d96e61a3482c4e9b8b06005a346c68d0b15091612280729d1311b40ab80169cfb1aec35e80169ceb1d3c2ed4e71846e0b7a737cf1712bd39b6307913c9cb31ce4718c65d08d619826a5c6cb1a95374e39c84a3094219743318443084d062e11b82a90316099a6a9c2371aa60c0c159818a9ac71294251807298330d447904be780f601f41af4a61941a27d4503866714c11e462c587910a262d343f187e71ce21b3c2328ce11d6216ac02980778ab601da5c5c9b3136e26b41f489ae958333843e4458f8b1e005a51bc4d516c920b616d917f024e018a3abc4f5211d1b5e3b4823505523b8c03c81550362226a298c4a7158101c60eb807086e70dcc81d447d941e28444d08ad7131506ae2e481ab1b36180223ac5c707b243342bd904b1d12433202cc4ed22ee358c15f882d094a128c39e87390ee201642718cc30afe005c8848e23041a0a2a02cd177105a128c2528073035a20b41b684ed22ee358c15f84750ee21ce425184a51c6218dc23e80430c161cf402c86d70a6228dc24087568a6340fc02184010a621d5c232913d002e30641468e8a96f324ec27f89c48eaf464c20346d781b245da23ec2bf1ac645dc416873909461294039857d08fa0e6223ac4a5094601cc39c86d7073211d423ec1ad0eae016223ac4a31c621294251807317aa1cf42528637171625640218a090c161b5c1cc84a30d3e2f9c5078b791342085c23e840708ea1bc223ec3bb16c2113423e87cd029240ea5f3c9f1142212844f28e57138d2e2e5048a110e421fdc4d08b7986322c9c3e4902d1716299a36bc4a5094601cc39e87390ee215ec2bf80170dae44243058637080227c43668d9b1412280c0c38be6905b0afc8bb87711ac613b427390cd0ac2055c20085730af615f46e98017205608d46c4882d1a7e182c31b869f0d9a3064745828d054a396450489f1138e28444f289a114061fdc3338b7913163cc47758a0e9cb314c489e4e578cee3cc2718c0431c61374e8bb877109da358c06b84e69b8307b40cd4d8983a21b5a638c73d18e1358e8bb83d5057f0afc49e89c709fa26d2630cc6113b935463b28aa29a671b3400b4d0b8686005a678c77900b2026c5824cc58952129c0394c618c42278a04dc159198901de670809b0d3101d63518a0880e701cc03b8075002d1c3635b85c50d121c3421e865a98bb1a24245870898673f941a18388981b13c480a4bed8a262a425f2c9c70a862792361c6c30d82005a28bc5ab0b52123428b4bbf8aca279a5c4ca41070d2ade1e98d908f3b17143ce4a57926225344d489bb2416273a461ca0f1e56284245fc9dd0c4a253a45dc9f30c4a256a0eec1dd044922de1538e6891331d0489e485b8c6644f2429c0170af63a0a425ce6f0b49212627c9014905318cc80a46278c4e40520fcc7d503f21f623eec0170b0239d23edc0b518e900ee3b1803b15451e4e2b28cb68bf70d7400b45e38f9615745f04131881e04c44a3440f848e2dcc17282570fba385c1db4131848e26640c9916e80af038c0b186870ab6157453385530f92079c0f083a30d3e1adc02b896d0262123420789630ece25ac3088a2f12cd04c60b185fb12ee097c4af802712c2038c2a9896912ca1a1c2ad855d0f92299c0f381e107461adc4b686bb0d7a489c3c9863b12d6258c0988c5d04eb15944694131802e009c7bc85ad02ce470c0a480c1225604c463040578d0e038c2ad855d0aa61f2453381e703c20e8c35d86bd0d6e17ec12f805704561da4157897d1252251420792270c76466c4c140578ed21a1c071855b0aba154c3e48a6703ce07841d186bb0d7a005c35b869f0bf60b8c29f8163051a097c013840f244e182c3c9863b0bc6198421383a10e7e0abc13a8d7f00ae230c3ed87dd9ac626fa3edd0391c2e30ca2f1c68701c6156c2ae85530f92299c0f381e107461aec35e840f002e0b8c0b18b731a16172c2e685e3004e39f42d6816723860524895440f8df6103a1d1c65f112e1c3c1d18485084d17ee0718a670d0e1f240f085530d721d8c77c87c70cba197c2ad85cb084d12ae3f284710fcd11fe1d8892c83c70aa4134418b88fe09a2098c7670946139204cc09905a2078a04cc30f0f921f2c2278237002204c45f080631bd202647e2413180ba04c40c541e3861e1f243e5844f046e12ac0f180630bf604c40bc818a8bc701dc03a807300690b2e6e9839d0c0900ee5c491cc802f0b2c52b400b801e002c006803b002e00d467888bb0fb90b2e2f18be5001a002c007803b002e2124436803519e222ec3ed403b8bc62f94006800f001600ec1658c0d105221b442d803519e222ec5df922d0c66214c3edc7432029178e42d803519e222ec006800f00161f6c3f687f511322fb442585e31cda0a5c7318852909f152c3398cb08fb700d467888bb0fb6216c01a8cf11176003c006800b109e2fb42f18b7b1cd9213e42d803519e20a7442742cb806a33c442d88b717da0a7430e88bb05962adc5f248b790b600d4678861d1176003c006800b109622dc44c85e31cda0a5c80a48b790960b2c5f2885b006a33c430e88bb10eb) (ReplayFast.packedGroup 6 0x26ac24a89a69df3277424a89be9c2f253c24a894a9bc324bc24a89329a4f39f43874c7f9e2e273a0e6c1cd13592da65b489be9863035431a804c96d325944c98d271295295e4b4849512c9219e52b89668b3f257c4be8983128a219c4bd40d58ed200a406a431d80f601e437040d58ed21e547828ff101aa144c18e440393ea492c4c7431d8306086e77c8c7f165a17ea06ac7690f2a14143b487950a2603520e6c96312f6252459a899081ab1da43cb828d1e0a1f2c1718ff10b3e1a1c521831d1bfe19941f181cd02620a3406a8963134e25ec70b8de081ab03545b4821a839b1da47828ff10b3e37fc3438403009a07341cf814503fe2d7a5b4cf2116d230c4693cb3512f92da64b4896712ca1d7c46f40d58b6a01dc214862b01aa2da44b24429928a08ac4a1421b924a252c4a68d27128507363b48e450b3e290c78287cb024a3fc46ff86910d0e100c2bc804d073e05142ba821b039a14ec2e384289e4324ac4b0920b13253c5e4b38f1712993c664cb833313013c5e4bf8b351329029e053807298ff31fc787ce9b0fcd3c162cf86930d0e292a76ec7af1db904c64b58983045604c277fc34f07113bf649589472416264206ac22b12fa482c494403781aa00da779cff7130e1ecc4f04edd80ee1cc22cfc7690b3d3b5e4e8856513bd202640489dc8b3f1f1c3e481330f2a156c03181e70b3e1c4a76ac6670c4a1fdc5fa4ecd92c62bf44b2477f888e017c0968f628dff0fac37f895d0fda1fcc3bf46ff8dfe46b44a383eb051a0d2c3c189570ff2256c18c8ec907091e0e11a834b0ede0a0c3c18e9b168a06c40bb8aaa8f071dbc1a58b19046a43a47698b370b3a46dc6e08bcc8f032cb438a46ff87d61bfc4a387fb0ffe1dfe4ad816312ad1bfe1f586ff12ba1fb43f9895b1c96255a37fc3eb02e21e043c1877f051a1bfc4ab87f912b60c6459387c9071a296e0f48a668dff05c47218e9b0dfe0d3c00b84850d8a16ac52d870f00a60e3252dc37114b51bfe0b88e431d362d2c4a4838b238a1fa45a289550d3e1bfc4a985bb1f0628bc283894c9c87087c1a6838a94b705c41c3834d069e005c24285810d8a16ac3f18c6d0a7e3e7c59f8a5b129520b64aa866d12a113a6227805310590fae4a182991b5a0a34766892502e2250c3a380f307d613a41c58387042203cc3a384e903ce089444690051c8625743b787e49c8703cc3a384e912ae05044a2823d06123a2c141895b12a6227430a86a5215e2552274c34b067e25740a0894487d724940b883eb165613a44a54b2b9de6299a274c92502e20fac29f894312b613a41c3833f172a2512274c95b124a05c47698b2b002e12141f580f300a613a4197834b06e225743878b898d3e34da274c2e312b624940b884e907152cae49283eb02e20d2476b83870716256c17184e983ce1e347dd43eb82e23b4c4a18b2b07d6005c1a480cf070e0e2c14081e7171214446b680f1025e0cac05f84e900221dcc0d84b8982e2381c80743eb92b605c43a38485158216bc2d5894909da141c2ba8581129a2cfc4a5894f12ba150c07984b51c860fac53c4b2b82e23b4c3a380f31dae005c24285af0b5613b42ba858108e2253c4ae87ab16562e2434891131ee92cae2b08b2a9d9b250c14c89251b5a05c414680f31d9a25743f687f312b6255c7698ed7002e121476a833f128a08ac7798a671dba16aa779c31b1ef93b764a58951090a15d4238894f03e6299c76e868711be255276ec7cf06e2229a76ac28d1b5a250c14c89251d9a25743f9895702e21fb476a895a9daf05c41a48ed59712156c34887c69da7087c7f44ed1950a094c25d4ecd82e20d2c764838a8e2b1dbc5a68fef0e293b263b7834b169a3fbc3f285810402005a725c17105620c641c68fbd0442290c5338400958305c428885ae88ff11fc4974ab18b8a3bca42ac2352149100618c87ce80ef01dc2004791842e1d3e14d8366898f1a7c44b40bd8d4a3a5203bc0770e9e02f44d68f4316e508ee1908ac0817b01dc3a78b7320b208ec37183e7098e26641598319004e3fcc5518b032446190411a8b491c26099c1a39019071a21542d080bd0f9e00446e044c780ee1d3c11d84c70fee1e42263c0770e9e131c3c8c9f516e641643b183e704761b8c15487990f2e190434a8e9b0f211c562c08016898f2dcc82c8099047601dc3a787151562277422b84c70ac23b5a558c0770e9e2dcc82c809915621a147648ae31c952ac603b8ec91c9613bc3a78b7320b208ec37182b306322ac44ee8abb13d61d94581851318d2030c11a8e13152a099c1a381ad203237041c685a10f9d3b2603b874f09822dcc5b28c049d2b1fdc163423b80ee1d3c11d89ee942b0c6452186930e063a546b7423ba0b2058c5b94239847208ec039471b81760a9c1344077942a01da0efc6350e3901de4e3871b00ee27146c78b7280ef1c6c03b89cb0d2a077c74dc5811d351a3687f826880ef01dc4c987f7138e1a344e186a30e2a0b1c4be905901322dca03bcec91376271c34689c30dc601dc4e586a30e361d9438a871720b22dcc18c8b031772144c4de85650fbe1d941978e129d93271c6c58b7280ef271c346905916e602341598319164e01dc5474ec3818631a238dc71b138d3ade83e923097d71da459285050afa0d743cc87e304f229b4271471b8e3627144a589c10c32))) (q (q (ReplayFast.packedGroup 6 0xe140fe901904cd2afe2278387070a04b40f48062955f03cc3148aae83031ccc39d828703023b8a426c0bb16911f160ff90188ef335b477447558c162eba380ca0b0f4a3eac06589e28db30adc7cc469996760d541698d2d0b0616047114607847a0abc3b4851501a622dc7718cc321ad17be2a189c48b330c846b744df8eca137a22bc0f314121d54506875d0ebe27e44ea845709bf0abc06984df0e7a2afc6b144df855e14347138a2507b6137c0ac85990e76371a26fc6d909bd16662868a2507b6389c0ac8dc714da08fc1208cf088af28343af89d501e6282428280f31412301422b836e89bf1de426f88568953056461d445792ae27bc4e280f31412115c4ea876113f218e4918897116ee24ec1578d0688af03cc50487550a121e6415482af1be625c2221ca0d1ec234144ae439f8d86180a1c0c50f152106ae3b282a9046a181c813873f0bde3ec2015c55300ae01343b280cb005606ac289879910ca0adc4404277941a01dc1c089f508363b1a066ca07019a28320d5c057019606ac13b802b110212a43e387cb03de45147e991da84ef06ac2548057009a1d94065802b16aa33843e58a4114ca14ec5c08f010e7e07463b282ad0b321c720d5c057009a1d94065802b08861a6422b8b5519c21f2c5938b811cf61cfc2538073035618e439f84a719ee21341cf85751b3609da0d5c057009a1d9434c8443019600ac22b8b5519c22e0439f84a700e61f2c5208449164e39ec0d581d123ba005a0e8c07b03a2439222bc057019600ac22b88808d33171c2e4807288af015c22b805f19c21e1a22bc443009a1d94065802b1702115c03984a70e01115e0268443019600ac5c087650b9233dc8f084570aea15e47a044438f8e015c221869903de1f2a36dc3d91ae50c8e09781eb04ca0c8a1abc35701960b4488543579de61f1440386db18220d5c636c3fd1d350d5e77987c5100e1b6c1ab8c1185a62c2c5ac8359002d201e6c3880714091b6e77987c50ec6015c04f435786ae3a6a04fc23d06aa417c3f28471223e1b6c7e1820718220b84189809f022d1f166b88a070f5e27a2252c1331ada143425282af1a110db64be892912f625149058982839b40344e041338a0a396c3b38aa1026615ec2bf836d0a0a1f1403b84a1094a128c6b1819f18da015c0c191c121ae0732636c641026615ec2bf836d09b212942518d630e721d9c8848da710ad19fe33f89a28eff150c906477b8326359a099c5050f8a358c0998ad10efe1dec86b83db1a7521764b089711daa25aa3bfc6351ac6141442b84dd01b22f543bf884b94761194425477b8c6a14145f3877f0b13052c223446192e2250c90a896a833f067c4958589124d067e0cf82950522251a0cfc9610536250a099c5050946118469d84e301b204cc3bf80570f8a14143b387990946118427180d91a7604cc3bf8183051a01dc2508d630e7231b402e819f10ba07363bd8b69039a37342cf8dd71ba62b5a6ebc97512b6482c4f94dcd9b9a24a2636c1730b5216b4245855e8eff111c3bf8172826714143b38799051a1f1403b84a10e7a04cc2d285a9090a470c81d87cb05b641ac6eb877b18da37fc2a18dd3126537fe03b89cb13821d748c14dd38a8625a46558980826714143b387950f8a1cf409981730b5a121432041338a7e15740968127026616b416d848518db01dc835920d1bad11861ef846100f63a0a3e2cd630f8a14142be8c6d217611bc69dc76709c609e43cc4c318b6632825d2c92d194224d250ac58d0d8a31b2403c7af13cd1f162be82d28ef7264c495877b12c11ec66b181d31ba51cae36786d1002d0ebe85d83db17a908164b88ecd12d5070e2e282051a7e0e6c17b40d584561ec202bc7c5142a015c3958c3101aa18d403b89bf137a27044b285b312fa1ecc11581c31c6e26ec175c7610e61070e02b87c512fa28544df80d5076e259431a89c1129618ec4d388fd10ee01dc71d83610ed2182c371892f038634ec4e541c3852a00f42d981c322d243641758ba504320ebc40347c59c760cfc3e28dfe942b38ec1568e5b01aa0c6450a84d30f9d38ee71d8de11c0a015c5b44e3b9cca1da402b872b1862035431a89bd1382016c4dd892f1a7638ec4e54dcd926a24946e68b35124d399602b80d50c76269a70bc9251a730ec469c4b2d89da12e2269c5a11655015e02b82ad01aa134c3e48a578f8e1c0e2ad8a4089a71a443818a410e520e3202bc0570ec62cb426987e714be17ea269c057165a3a6a02bc0d50c76015c702816303990e46269873e80af058c06a863b072238dc02b896b12a2266449a828f1c0a385c2cf4057872238dc06a863500ae295a63fd20b1265295e4b68953241624da02bc72b072238dc1d8807700ae250c69c892480af035431d83911c6e060c3b48f2114ae249c06a860b0e561d7463f88ad11da16cc282879900ae25bc5d3829b09fa00f41d88077097605847ad904498ff0ec403b8e64872330c406a863b0c6a182c1c88c7f12ee27d44ae89ff0836064c2d98e74872301dc4ee894f13be0e444b44c7f9c0a035431a872b0c7631fc2b2805b1e7e403270bc22b0522103a52bc3b11f651cae6188cef0e56295c6f0c50518091cae61880d50c763c1477c8e170e56182c0c98a851862385c6778e371bc20a5478b872f13263814207897c9e2f30c47728cee9e0b) (ReplayFast.packedGroup 6 0x2a1248fc88904dd177e146891e836735b41c88af118460e4457688211c5a03cc4ad89c913fa26dc2ef81b319012bc61c88af112b6268c14e828f10422bb44ba4af1872220b45838af113312c1e41683910cda2674578c29d051e208458f8aed8ed21c8a1c8caf1105a2a0414d85f115e22a044168295163e0a84410828d21a215dc1c88b0715d92c7e7c3896a87230d242bb8e5b0ed20e42578c28d21a2256c49f829505360a844ba89a31042363c3b48c0515e20d241c8cb0715561da411a819b111205ec54a839101b52c1e3b48d8f046a0184853819715f7025c7714af1927e256c14d89a321a20a544ba828d15e20c546cb4af192b624fc1508821052a25d4868828d1b1e2bb63b4889b11122aaa540c9390cda24d24c3d001070e0e140b7822100c525ee74d87e8920743441a58581168922c631b84830e1122be457814f002122be8f4814f022d21960b48efe90733e0c8db8e9a8d5b2c7c3598f1c8cb338bc14143c58d660f122fbc56b066e1f621a6c221115e1c4a08fc659023e1414602834c823f25f44bd897f09de428c03b811f17c6260a1a6c6ad12bd02361a68a9101190d36289897d023e02344948d8f0a0a0d322f6c5c51a0d167e15482350eca06b42cf411f823e25f22cfc283152a14a60aa80da823f0234130859f0a7e047c2948b27131914a64bd811f011a167c159898307621d949118d8f0a522a8c78181ab130631c40c385d8823f260c046859f023e14144bd80770a7e1d941d885f7107226342a18981094215cc48190cd07b217b411c8cf6907302344a28d8f1312368c6ec89868bef3604046411f92f625e44c189450b3e21944bf90a309de0ec404687650e4624a43bf8d8f131220e4054811f0bee23c4458818700320e3c11c8f3890cb14fc2a58541131a26046d1802a907301dc25d477f80ee02b425d47238a2621922cfc08d12be167c31c86ad80b60db2353c5130eca36f22cfc59f0e3a25e22cfc6a70a2624a432c895f0522167a353cc9f01191966130808c88630f54250857321990d361a6897e86fb1ab4144434d97f2257a144c4f7078e126c3b084cb153a031c21841d996060acc7f9408d8ed202340268981130a07641568a3d131e25f44bd82751a2a25fa0ecc76903b20134046898f130a26044be8077051225ec13a897f0a0a19644c7897917560d32144c98f12f22eac2878289069b015c4c68c050efd0a264948989107226347a1819f1e0e1c8c4af85e3016a2bc20ecce37011a263c4c2804d12fa0a244bc8bab1b521d744c0897f0aca09d44bd82af0ed21a9c6f9408d869a02344c681d90a1e1d8c5818afb192d0766026898112fa02344c685431ec60d343b1807700520764877434d869a2dac4c6808d9c0602321a6c97b12fa260c1a684ed09fa24a43b18dca869b01344c0897d00ae26342a18b0712f50a264c082b7131e373c4bd82751a2625fa046c08d043626244c18ecb1ab62614818834d00f201f44c386671e9e3b243b78a291c463dac57685970f960df41448a8095db2bb47374f6b82e20aac1c54f4f969a0232765c715011b2514046821b12f226244c5829d0ffe03cc84d408d9306023468fcd2d14d60d6c74d408d80ae1d8c34f8f6b19c23d3c44087cb000a02342248d1f0a1e1414758897b12fe16ac7658e9b0fc20ff44c24f4f9ed6292c02981ed1e9e13144af4f4f92fa14fc7a74f6b8f8e162c29f895f12fa3d3e02d8beb12522fe44bf4ef39e9e3bca7b1c98d0c7a032c6b24e038ede380a7adc4f112fd102e494829f143d0e5e28480430c720f541cb840a9eb318a485b40d18afe03441cc421b8ede086a7a9c6211909337e19b8cde8d531aa419a87d69e9f032c8854f0f845e02bc12d4e038fba3a847874bab86c2380c7cd87f700ae26222f6c5ed17553d2e03b84b90f862722098c19f026138063a68e009dc31d347704cbf8ea232fa04fc0cb013d103e1b0840e88b32fec22c467d8e9619f279fc077230538e66b18e38973b01dc5ce4e638e82398a792c2392331063e3fb818e983313ec53c484f8ebe3d4a38dc74b109d07c608781f0894708d438d4475894611d2438c75f10e1127e6b1849e970b032c81448b7847a3062120c235116d042e5c2802a817f08fc05f4073821601ca083c10700e5043e087807281af035c03940b9817201ca089c11300e5027604e8072817f090403940a1814201ca009c013017d045e00981168023004408b40db8022036a22cc953126e26bc4fc845913353c5e1ae8b049e0b282c4ad89a308b226da780c94f0a86252a76acdc9132d3b361e8850b09c53a1e03b87889cf73ed489e484b90961f8a73ac293138201dc4e28e658ffe288a3d8cbe706be08343d8411d823a24da72fc561099138ee3908e219d421c526ffc9e313ce1fbc4f44df38faa38848a14dd780b624ea6e9c0b509fa31d26e6c997092a264a01ac7631cbe1f8c3f386cf069e00d26b8c7631ade1f76750835d0fb935be3b182d30fca1b4474d4d3b8bee26aa684d04313811f161c687c5070d341e3b98e871d0201ca682ca13228e1d7c4ec4cf1939632144ed4bfd90f6254a31ec63d1aee26320e9cbfd131d003600681d305ed330e58a8da714f530ee21190d6848b090c1224baf802e1b2c5a34bad8a06330a5aac33f06122eb455f87c896772cec18a876f200a0a0a59dc76f0506)) (q (ReplayFast.packedGroup 6 0x18d43da84dd086619b402283e287771ed46b586bf1b0a052441084f515e10db6591882d07ce2a04905886d06da0b444048f2a872b20b40228aa8842b287459141499ad6199420a814902ab1b044584149882a35ac0a483cf02aa2a34707804282ab1ed441087b51ad60f3c3b986371ae61afc6c287ed0db62dac0228c7a829335ac20a863702aa05243618215002d05261ca804315021b6c5b587b51ad605247ea8b1f0776208427c8023074e2b6c59143bb951a35aa0a4c395150235ac36d8b6b0f6a01146c7882102920a9441985f082931ed46b58d8f10420e5454080bf02921b6c5b580450ee60a14241835d1af631321cacd6b0c6e2f4c05f839501720a9c5eb4395829202fc36d8b6b0f6a01143b98395050a0aac15785f110421fec63d439592060eea0aac0bf082a05246b586370ee619940aa848d072a0a9c15583bb051617f438443bb8f6a35ac7078821211a144424686370cca0f4c1a983ba87a71b0c7c48016877717c43fd816702b20d743e985a6872b1ed46b580bf1c1e20848468511091a0524022882d0c6e1dcc1428287120617e45828f171af612a40b383530b4e14fc8b386291131055620a8043150235ac33287b5091a05541ca88211672143c0058e77029a402c1dd43959ad6123431b8665072905566b5848d00862a043da86370cca055441083958e121b6c5b587b5008a35ac35f8d850fda31320aac48d0a1e2c1a0a4c6db16d61ed40228d6b0c6e19940a483d3079e05542f883951502010c41988211672143c2468e89160f464c73b48338ff631321cac773019e0e548c4415582920f4c06186db16d61ed46b586370cca240c3ab848d02d2055c2d587130b5a2d1411084ed1b0a1e3458341498db61ed40228d6b0c6e1dcc3328bd31722033c0a4815502ae00dc02185c71ae6181435f827b192e18dc546848d00460ed41c385170e26261c0f38fe51065325e3da8d8516d635ac2f887f1151a208463dcc6716452e466b586370cca1b0c30181af1162002a36dcd6b0c6e1dcc1ea8bd31722036436d4b919ad618dc1ea8bd31ac6140c8d54af18fda1ed40228af8910b1ed402246e9910a31ea34ac9eb0cda27da231cd8f17da2c7c591886d150103ee31a86950d7e1ba4671870906ba118c07d44dd9ad62bc431a84dc95e301dc59187b5009a37ec2a18ef900b62a044f58d6b055a3db420a8e7915e2361413a89cf1b162e4458f4af1855a2c8c5408d6b15e21a6458f886d023d2bc6152878290530114414882c8eaf1b0c7af875689bb13742198a81164635ac6c78b1f16d61ed4436808d05a214bc6fd491f855a2ba2436d13b105913766b58665123e0f6c3ab886d09ba1b641ec8771206e02fc14585f90e7d2b461a78b4489bb05a409a8d6b13da19cc33a8909110623243da8d6309a2128426e8feb15a216b42d48d851042122c2af811b024e203c0ad8f0914e5247e48f8bd31ac5247e3328d6b10da1dc427580d917a61b6e36186db01ad21b62bd857f0eaf1b0c005821f0e151b661ec83db0ee203641ca80d68bbf13ec59143918afe005a074c0a513da1a0c88840a58cea19b48814045808a1b644108391014a177c1208b6b21a22bc411a80e90ee62af41468e8b002e1b0c5668283035a46242e38ab7082a0f5c6b9875712f636123abc60b0fda1d5a2efd0d101d20e44022882d0db2208457880a5046a1dcc55e86c30cca0d2c8288d850fda22c420a8633164613ec84740e9814a1b645788391051a434433280e9161e090479d81770366034c11a85df06e2099a2efcd41114e3b3432140e98722011436c882115e2029411a828d1f9e325c55e90d1193e0d2c58c8283123e0c5444480e91da6177c43640e9963203a4645491f870e0e140748221123d327e0228b6b1a0e1b644108fcf193e3612683c0450db220842788b22992f1dbc3ba8c971b09327e3f6908e992f2dac3f68c85164532062888e06811f15bc0474b6b93a619b44e746d980b60e42052c045105a0a348688b1f052e20842bb804507222bc4868882d163e0a5c4108b231e161054708804d1bf633bc2a180a5139e27ac27783c70f26144c36c8d84814b19b41d880a513a52c8e4e1866d137d10564d8866d13590116578839121a22c8c4f9895b008a25d488d829710423c2c4db862b150a2722022d0d1051a0e445788aed1042281420a8d85008a2dac0678e41175705c47694b6b920638b4241877313fa38641404903868e0d2400b4483846a46ba0d9c77520a20902022c415036643441c88af115da20847168665008a120c5878ecd034211c4458906c890743444818b6a808b43440d98483082a36141c88af115da208433280c301a6240c4ec88b10e1201146fd90b518d12dae4ec90d1090636143d1828d15da20840798a050cca22c438489fd223201146fd8565178a06846378280920711c48f84415a1a20a341c88af1046a19943b7834b157a0a0c20a807d0bbf1b144bd44159c4639043f48e430b3a46da0d9c23515e20e4414681b30ee62af420a8a13203e240c00b441587222bc4868828d15da35b40d98c2313b208d43b98abd0d86208459186650bbe3a2c5668283002e030c0d6918907ae26dc41084f515e20a348688987082a4214583cc691bf5177e4db89d909ea08d43b98abd0d8638b44f98aed211a4144242870f06e227248c28ded0bbe) (ReplayFast.packedGroup 6 0x82c371889b18a22202175c2eb07760df44fc43fd96da1f0a1ddcd6f140216ec1e9850f0fa2141471e84ed136617845c785610fd21a7c5fd8a2e85d735bc287805719c60bac50289f71362270c25489ec85d70bac671851307a6047c06589df07fa25b402b8d0913fa35bc1ab8077082a266c17483bb0f8510564e0850f135e015c4fe87631546182c66089eb077632821fec05713fa2704297893685d7047c1e98d6f06ae1f442828e3d0a1e144c06585e1082a10fc15483fd045601dc2dd82ea87fb1d8445688ed12d2249c1fe8962887f17841e985050a26143c6b7841500ae1f4471e84ed0ec6032c68b860b08da10fc7d0896512c625ac254c08d09a911b644387610bc2091c7d08a6f2152277449a80ed1359105602b83d30a261d8c065841500ae256c4a589251e022fe44a1843f9556226c11a8e4f15b11056154894312b6253c4a5852f12490ff630f80ec87a735bc282850f135226ec1be89d101d20f4a1b6c43f06d90f4e6b7850513a60df44e885bb1376143c4d489d900ae0b4c4ea85930c2e1f1c3328ca116c90df61fe836d9d360b4a074c0e9146d00e660880391d3506964b89127057606941b6897312e225ac33b87d11ec225947988969086231e44b1436d92d6250c89384ed0a0a3d644b941a592d619dc08f8ee51e6905168938145023e1f4468281a50cee46c443488ad11da250c4b386251e6a396c27685130a1e2594493896309260ec4144c67d0baa12ec0568e14834b1f446dc8fc0828b1f4422b91ec81db00f41be408d8f6a0694410808d00b62a02046c0dd028a10546b587b5034a208431d808d0cca0a240768509091a2ce438480431cce1b82076c0ed0f6a0694410808d01ba051420a8d6b0c76123428780431b490a263da81a5104235ac3b18145005210520d2c0ed0be202343da87410ff60f4a0a6c7750afe38220a2c7b501d220842ef87b507ce023407488210dd203b42f887fb211d03a60a280e90a0a2daa0a2c0e916d60f9c60284a5028a389c15780d3144a35b407c846d029a328c6e34145980a2c7c3da81451bf62a046e98b22828b023402640e985122c7c1b6876907760f1c3b083e701da17c40468cc1028a1ed43918a81105a01140d4803d164601346fd81610952158c2b380e9034a17a2254c8d307750a261dd83e7011a35ac37187b5105a06a42548031034a016c540803d09ba27b448490951b0a032c1448dfa89bb03b42f88a9b0cda064c4888338895302341f381a907760f1c3b08cc10bd10db62778b2281db1ed4076836d1041118e2c6858e81db1d04076808d0f6a0f4e0228bca8777023434a40ed811a1ed41b6882101da2c7c0228fcf07a61ed41b688210fda36146b583bb043e3a6c0468fcf01da2c7c8f884a887771ed41b68821011a3f3c0768b1f0fda36146b5866515be0eec74d800b02d2118c3898643169612a65408c211645118e3da836d104235ac0468fcf008a03b458f848d07a710546d98b22877746dc363848d0c861c2a076c7b506da20843f68d851ad619941a582a50ede08d458c89870f060a0c030848b1ed6222441c80ed23e50e562788ba286db016c591808d1ad62a041ca863b082a20b41b68b1f09ba362c3368b6b19a627da1cac36d24622c7a1b6c4dd164635ac1568f6d082a482c41641f185a2047a0a4cccf1d361f8a07dc58315a102363da814901f636144168045077602340ef8d6a811b1ed407d8d85029220b4022808d07750516340867313d9026e3af8d1c811b1ed402280fb1b0a17c41b68d6b0cca363c31a8b1f01360234199870b04223c4a04dc1451ad618d41b6877302920f9c04d81f10b8e35cc1ce9124842b150c5ee41f18c6a0f745ea860308c606bc08f800b06a607c20a2cd6b0c6a0db43328f5e81f7026c5b581491ad619943da8145069603ec41085f10ff613d43da8394828b0db43b98d6b0cca08541e98635028a1c221e9c14901362dac3da882109ea4234414421586da1fa204dc36d0f6a085404d8af31b09026e04d83d90ee6085425480d9105a215c6b181491afe02fc06c8285051a0f4a254c21501360f6405f81490ee635ac3da8b6705160a0c36c828d0c6a2084411882c87a71ed41dd421581360f6c3da84a900160d746c283d3013640dc2f887b507b612a4005835d1b0a1fc40ac87730bf206b40228d6301b2139427687b51afe08522fcc09b206e17c43da83db0952002c1ae8d850fe2056406c83d9017e0db43b982870c020a3439c84e509da2a8410ac215104112a61b68d6b0cca1ed41ad81ff1b0a1c2c1e9cd6b0f6a0f4c31a882081370db43b98d6b0cca2f546b184a9013609fe5ea877301ae09fc2e386088137026c27584e70af6448c0ff8016895335ac1b6882d02921ed45798d85008a1dcc54983ba87a705243da83d28777208c410436d8ee635ac36086c306da2dac06c857f095213ac1dd8d631206215a254c36d16d60f6405f84a8877717c46b587b50d7e36141dd882102922c8c4428c9a89531ed46b586bf1b0a0eec41086c306da2dac06c869f0ee617f4539828a87a720b40228822877735ac361836d16d603640a483e70ee6137c6c781331afd0db63da8d6b0d7e36140a483e70776363c1e9836d0fe217c21b6cd6b0776363c58f87b50d7e36143af84c10d861a7c0a483e71ada0db40678513055e059c07c43d39ad6)))) (q (q (ReplayFast.packedGroup 6 0x3fea01ec03d00b629743e8801f246239341308a4c830b007c0c2871d1ea9061601e87d107c6115c78a83ef055a228c01e8dd70fa20f8c72680b505a206141f984ed18e90fce52e8765003e1e6a1f7c8a3007a375c3e883e31c9a387465582f913120b4462a818487c7007c918415f866e057c590403d94ba1d9400f8db700790dbe1df809a807b1a8c52e8765003e1e5c130828d05520f8a00fc03d003e00ac21c8185092a228a0c2c9e30d46278201ec43911461f441b78e4d08aa10e452e89550c7226c42978939007a13f43e883bd0762007c50087650c161a7c1f983ef0dce1b941df8ca10b6245740c281a1053606f470e81870632131222ac439114601dc3e88a5d077a18e400f802b0c161a8c2da888f122a375c4f189571366328427e803d076219c433784b508aa1514762452f887229743b2872286df10e452e86391146135c35189550fa20ef44d8920b12721d941b784dd856e29fa1b7c43906de387226bc05b12190dbe123843914ba18e426b805b06dd135e123843914ba18e43518955051e016c1f14439806a135a00fc4dd003e10e4351852f1366137406583bd21a2182c2da8ca1114510e628d84dd01960ef4868852f0c1628045028a070e92228c168811f0ac624e435384388ac70b4408f89b10762158c4aa89111116234401e84fd0512274c250857315663d22144c4fd0762124c3a4828889bb1374502803513c2281c500856313da1d2445185838a8631222b1c7ef0ac5137626e80351651137601a90d10a5e182c1de84dd0d4626cc3a48d7d0762271226ec52f137213741de45818ebe337a2b3c9dd1bba25a228dc56714ba146c01a90d48acf29742b3452f8c7229742978567806a2832297c63914ba14bc2b1c035140d14be31c8a5d0d42146e01a89fe89af283486a89ff0c72182c26b44dd941a2bf44e544d7940e0ef42da8a608957362c096401f8196283486a89ff0c7200ac00f44a9a41227f2236c99b13f2254c10b87f700b63d0c4b6819f13d611b42f1825f05c647941b3446d93f237744fb44618ece171411a8cf688bf117c1bb85370a7611a400b445f82222962112c34b055605c47b5838703ce08944468a2888b318cc1509014886b0eec8b144158bee01ac784886087771ed41bec03520d50b4e2b18567103d078e58a814319a2044469941cd846a078a0c2c69f0dce0704304416189fe4052098ce9b1226005a096ca0d142626941e389f4807315f46358185088d00d601a8d1f007204b435f86d50da60df474d801700f61622096cd1f007232cc09882d3041a04b436286fb22be005a098cd1f1d361b1c096c0391966190401acbeb1a3e04b401c8763019600d42b08e9b0da21b1c36a8357198204c465987990c1610540e6811f02c225a44b6845f12ce0eec24d88810b2a01dc5b485d51aae0e9c7fc84f31e9a101a20ac12d0ea2091c3b180390f320a34659860b1a3e00d474d86d10daa33041ab86c717d6032c20a819312a625344a7876109361cc40e68428882b1d442eb866521a232243e48daf023d00d668f80390ec6105401a8799005237143f3917b0902395220acd1f05a600e43b180291b8a35c401c87631caa447c02d884a87c308348c643d382962c921e3c74918010eee8688cc1224e0f1c1dd8974878f0f1c1e98f0d13ed0f4e2eb8bb32236233c4a343c7986e267a1ddc96118ee1182175d013161a28a400b41739bba2782096c12d026300e472d412d82620d6c74d8a6b02620d6c1ae80171d3600e451d84650b4a04b402d817282631d8c2558d2d00721d8c16981310b060abc7118ca3050504c60e68161026107363b183550d32417c3f28b25055e160c1dd416180723012074ca7517ae31c404e90231db500e6074803901db0d6c1ae8e9b1616005a074c50501da27444dd850f135235c40b080e913b10586282803905d6047c07689bb0a2624c41a5899502c2015c75b416192ce343490d40ed80720d6c74d876301da1f8c34f80571ae20d2c175811f00ee143c28984ed1d6e2fec1e381cd02c224b44c888d712c505860cf8a2f0e5a16ec2de88d11222222c49c895512de267401e82e50a3632ec0b08bf9086a04148e441cd8a1e03b402b8eb70a2607321e3c78f138103b601c835b06ba005c74d8d7106960bac19785050a1e144c276876314be047c3e88e3d019641cc5fd90a920c20ba407687fd078e24dc3c88952878f0f1c1b6c641246103b65fd89f913c624ec46a89b31402255c3b080ec85d70d5401cc5050a261d8c6b782eb00721f941b682d3223e0eee74d8581040e08f41f08fc285d70f4c6b787d10a0a38f4287851309da032c08f82eb077610541be846d078e25b449b829512a50f1e859876109521ed41ab82ef078e26c44d3892d0cd2150c05a8f4a878f1d8426e83c7187e1162254c9ab09ba12a2236c46d09ba135c3b083c70a5e30fc4e1452fa16630fc6c9893889bb1b8c5fd44d792da2cbc4e044a993be41544f0446d92c6269c6c9892c88b3270c49c896f2276255220ac37d082a0bac371850f0a26226c154823515b22f340c381770dae06c403e820b0fd2135c22c443f82d20e1c1c58315044910561e987610bc21f442828e3d0a2613b444d82a9046a2b640618bcd02ee06c41058e5f0fd10eee17586e31ade1414287837d20e60bac6b78d2d05a63a6c2c9859b0402) (q (ReplayFast.packedGroup 6 0x11c02491030be624740e081b903421b5a0dcc193010e020c0dc81bd051e0a5c14a862b11ea24644728f0b11f11b5e3ce87650ed62464490867b8c5246fa2f9c9090be6245433d802711ea1ffc3fb8587123119ee0e0867b12321d9436b828d0f2d1b5e7d185f3122a18945dd467b8be6245431287430cf623d489e86a185420a5c47288ed109a0c645f0467b8be624542fac29d0cf517ce0e0843d8b8a1adc343865d0cb61c2c384815103f610f41118a411a85108647682971d7907060e086a1084224640138fa300b6067a210c6a103820a343b985c5053a0a8414b88f511ca23b418c8b491f7a08d41338895157a248c21085f50be63ee2350c91d03820a343b98049009601940338069008e440c30586a112320a74150829711ea239447685e912421fb44288235157a05c43a485c50dae199433b89150c6e46cc7698d6d1f06005c40b842123291b5e2f489210fda1e8430587bd11fa150c4828c13190a2402350c049009601940338069008e440c3058087011218d401a8915019a19dc3f786f283831dcc024804b00ca019c03480472206182c04380890d42246431a8915038213b436b8fa3123a19dc581803520d61bca36bc60b177507860f08a668383182c043808303821a8448c86390c6a2454024804b00ca019c03480472206182c71588f90b8a021c041808915720fc42e983bf1ca21a7c37646d181b240fa350c049009601940338069008e440c3a1860b202a1a8448a86370d4f1a5447c46a18e8619ec66e88f50d3317a4490460989e223f22fac5c50c1240fc14344218b8a17d40d681af0172005c210865a8d2b13ec47e4617846a3bb2303c9f5019a28443038d9d0f6a185c847466d8b8a30ba2d1c1690b46349a334c2b10f09185e4e580cd14222e1427d84ff137247c44a0460793ea03345088a0d11f613b44e58b8509e213fc4ed8e731281180e0e782de8a03172c212822721961e32218c5030861116628084588bfb141c6f745f981e203d42888d6c8be3035c05345df8afa23cc2ef45e98ed61b2479645df8eda3a4c7f78016801743a43628f3d02d2002a2ecc9bf0a8627722dec8d9112628b22dbc9e50ff6265a175c76f05d5164e50187fb133909664978259052a252a12cc2ef0e9a08ac12c8a89048e323c6fc83b68b1f1fbc8d845898fde161e01a89208ac7087c0b887850716014c0b5452f9ac638ca255c235161e3cec734449f82c22502222c4ff15f1109e54f89b8802703040099189017e0a12203c0cd12ba0a5c5084403819a284217ac77301a60a2c42b81af05ea005a1c9c7731d16465c14242f58a0e358c0a6417b8b8a14143b387990e7e05ec13983d905e9024e4a78969012626020ddc0150b9a109a0bdc0bf072500f61308a3d20d60eec03b80cd009a0b540bd803d03761f543ae8403226906ee16a807709521a94201403d85aa033433f804d20d60eec03b805b13c6282c2a18ad7023e08dc203869f007a11143b3818b061a0aa455581bb12461ce444b444585aa01344f18dd7019a05b42798769055206ec6348c352341101e06684570fa905ee16a80cd147a19fc026906b077601dc0bd88d5111e24544ab89ef13c6282c4fc8613190e16cc2b585690a862cf48b4806b1ffe203a0bdc56105aa0334026850f00ee12ac222817b080e100e20189ea880f0b540668a3d009a41ac3ae86a507d227742a1867f00ee2b5c08f82a9093e181c4858d3d113505ee28784450ece28f44fe82a9093e14bc08f860700862aac485892302f6226c86b84db09020f44831818b080e39642268ec08a5f0aa44f9876705762c5c26d83bf09c2138c06980d912161ec444d44ab82da202476b856507d2279a201c7ef07d219dc8218cb087df240c70943bb9f5a0b4431e436d9a6226ea0f8c04d198a29d20e9c2ef03e1060e1a98016825b091439f40cd819a28340968a91030625dc4ff8077080625744fa841b1929060e602812d9396033450680571426100c27685051c7a04b402689e90a8627d420d8cd4825b100c28980cd141a363c0c140cd93ea1b8c066895d025a284c12f80271f46047c4d28b3512ed04b64ae86e3025a0eec0e98d8b12ee064c33b8403137218c461289ca83a71b8c09683bb080635b40e982b70836452477480a91739074e371812d0776074c6a984030305074e4a0895d023e074c894897683a71b8c201836d0dc603342e280e8825b100c4dc895d0c6219dc1f787491242238429789cb0836074c71e9149194e15342a5812d128217543bf85b700321762074c2a9046a167c074412d8dc61ed41f7852f1396329c2a189e9009a047c353812c83a7047c3da86e30956074a297c3ef13960b442c389e888db05a461943ef8f6a0fba201c50f080630144bb4443912e01c2201c26113fe493431d844308da033412f840288db257450689f51bbe284a221c247249a18ec0668261004e110c50943ef87de35da213c65d0cc211ac21340bd87e6493431c811f243a0a346e7846d0eba02f44cc894712c2064c115916e8a37366c36f445585b20d4c1a88016887301f403c859087e718ec92643ef85a23eb2066c0cd139509de06380c5145903360668a0713ea09dc50683ef12ee281c333863918790fbe5038afd1e8626e2066d24d0199007e01e80350a361d9400f8db704c248c40c143e38e72358c2ff860107b6) (ReplayFast.packedGroup 6 0x22601d89190ff21d040328067009201a4023804b014a288c656408780762464041891d0ff21d040328067009201a4023804b014a32b414e8a2281070194033804900d2011c025803b1232440c04185f511e9020e0418085964e0c64533855b0f9207b4853408380ca019c0248069008e012c0528cad0076246430e84208077161c042891d00ae2454044803b01ca248201dc085123a0294043806500ce01240348047009632b402b89150c3200ec47680831cb50396042891d010e0194033804900d2011c02580a5195a015c48a86191cb6039404188ec81cb0194033804900d2011c02580a5195a1d7404388f9010a24740138d8b22222e0c480408991ea1b5c0328067009201a4023804b014a32b4042891d00ae33d448a40878a1e00d44908085123a02940328067009201a4023804b195a440c2d98057122a1a9430c808701121bc43fb88f5004e44440ec8667197e23b2042c0e5122a16240328067009201a4023804b014a32b430c8087011200d449086a50de1020e0528083010a13b4854850d11ca23f414a8bb081cb039447a806500ce01240348047009602946568085036a23b40dc81c111f2187c8548e1111ca23f405a8b52838318ec38e41b989da396a0dac0e511ea0194033804900d2011c02580a5195a1c7472d860b0c7613b447c8d8b19f90396052866d0d4e23b407288fd009a241462a829b11ca0a3433680a505c60d8c17484c511e206d41aa892115c624042558177161d039635388ed0cda029407283f505c60ba419788f1036b08dc262889b02ee06c403e820308a9029605288ed036a23d40dc89190382015c353891c838306e448c81b511ea245436b81b9056224620dcc0a50dca23b20dac0a511da1b9c02480690096019c02380650382444413581b5122a007c0438089037109ae13581b5836a029436d88ec84d72454318826111f106e613586ec814b08d405241b5814a067448c828d0e6e0124034804b00ce011c03281c122221e5c2bb9103122a007c33386de833b0a5c11a88ec814b0124034804b00ce011c03281c1222202940c391030b6a067448c81b5122a199c51f41b58092012c032806700d2011c881819d123218a421081b5123a0124025806500ce01a40239103033a246431480a5030e06e471585f311ea0a8472588e483730124025806500ce01a402391030c521d0c89e829d054223d44728435216d06d6024804b00ca019c03480472206067448c8629014a061c0e08bf322210676024804b00ca019c0348047220602940c3819d1c5618943158915070223e20cec04900d2012c033804700ca07048889103010e02240ce860b0c6a245400f86670dd90676024804b00ca019c03480472206067431281b5122a06e46c788ec833b0a340528187010e020c0de81a107de17242e3819d1e4a2a521f7c28d0eca1e6c2768083011218142c283bf07e223e45da88e5052a0a6c47683ef11e91ba603b913c81f701dc43d40a581f623b405286e792321b9614b86e1809201a40258067008e019488181930c5238aa052c04900d2012c033804700ca070488880a5123a015c48a826b0382029448e8057003e2454043808904c223e431886ec8dbf021c044860b0dd90ac648a81c10561029607d88ed009201a40258067008e01940e09111014a1b8435388f50dbe021c04486db122a007c37746e1852a016c47246df8b12245436f828d0aed1b7e2c489150db718d4041808508660e0447288f911fa02d427e80e68d4f0be414780e50cdb1fc42c340a580d2019c032804b008e029207dc0fb123219b46c789150b12247435388f50daf1fdc2c346a786324202336c0fb123207041588d8f12290ac602480690096019c023806522221b8c00f808701121bbc135c667121103ee02480690096019c02380650382444407d826b01521a9c48e9103011a18a42da86d70be61fb43fc88f51242245436d88e505622d8c33688fd194223e236dc083010a0a8407346d78092012c032806700d2011c88186a7123a1d0407d8f588d4f09ac05480fb0106021434a86a70be623d418c82670562039c47246a78d2a03ec74346998e863d6234ac28d053a099c18c88f484d709ac47282a101f60124034804b00ce011c0328aaf220509ae13588f5053a17cc13682e301c917ce3fd85f3123909ae158826a8cdb05c42888487158216b42b18e9a81f703ec14e82a111ea239421ac6090d2a240459888f881f70124034804b00ce011c03280fb1076440a07dc609120213b421a891d0fda1fe43fd8921122a23d407d86bf0afa3b7c874904d18d510d63bb85f311ea0c6421a82668be71ffc0b18914886b0ac402c41cd811a1ef20e0c7730be624740e086d7086a07343368d5112321d0485b89190d4e13b448c85c511fa0164278890107aa2c240688d89207e138a336c1cd0dae07043368d51123119b63148908839b07042f986d7086a247447a81cd12321d0414e887b122a44f431988f90cda240463388fc839b1d9447a81c1039a0a3414d879b0a2623920e6c6d711ea07042f98435123a03941fa82e305d20cbc47881cd1c8a43fc6234435923a1a6447a84350ff6363c48c46999aa224643f686988daf17cc48e808700d2019c032804b008e022402486d7122a440c33b86250de61fbc34c84348db334bc45746d791da01a403380650096))) (q (q (ReplayFast.packedGroup 6 0x1da426e477f8f6a3eb41aa8d648ecf08dc42f41a78c4a20bc0d3476594821f3a294cf05127d08fe11f85288ec702fc06b8ee28ec3248c331475192de1d444f6474d8b8a1b2c3314737939e2654396c94d031e274a37dc92d0c46375a300c0bf04f6029a2fdc7730c010d6e1ad85fa8de717343304075803e01d2378cec106ed1bbe7e783fe8ddb28444fa904113fd01d603a8a028dcf1d7475682868ceb3314089853a8ce719d433986088dcb0acc7b6803c8dc319b430446df93de015c4f945bd80d61822169c9570fde256a01dc03b0b7900b6016803b05a509de016803b04ed0a2601d802d05111056016803b08290cf6016803b067919e601d8678820b00ec01681048db700b401d8eb88cfb00ec33e40c98076032236bc03b005a3a7a2b8c03b005a15c2353c02d00762012081c02d0076040a350c02d00763c2200cc02d00760062012c02d00760092004c03b005a002219cc02d00760ce234ac03b1b7d000e01680028cdb00b44004631805a00ec5154625805a00ec40f406b807600b403540518076014230fc03b1025186601d88108c1300ec40745f5807636822f9ce7d159d0fa64a9895107d2255a2f7c1670a2603e43cf86fb02ae16b22f5c81d1be225422ecc9590bb227c20b5c70f02d6088a2f0c51115891766501909913f514a61438529050516263b786b91d421f744bd4587952a226c02d85288a171dc46a58d32872305c428583911c0d0ac61588f62805f285401743f591fe066a0fdc3191d320fd409b41dd83f607722c2ceab13a904fe3bb9015027e255c55789ee8a1b17bc4f144cd9cae273a210c0770842253443d89d4884301dc633913d129618bc4e243f5871a07a474c4391891a3e0c2b1829f8af60e420fec171190106ce3168cdc805f43a400b402d915200b446c802f0c522322019c773157a1b0c810402f8066238445e8077005a236401788c11a0213c480a87f30fda1fd4150829711aa237445a88a51c9622b2017c02d11b200bc466877103fa0a8414b829d114a22b445a80d303662c3c03e83db035a38e20fec02f119a00cc47088bd00ee00b446c8cdd153e405489e88d5117213b427f87f50c6e229445a8171091a34d423a8b611c0d00ce01988c1005e23340fe83f5117107f601988c1115207f44568421053e22f2210c02d11b2133414e834b11690fd62be8a3107322d646b180d917850a7e0168a9f11b107f601988c1005a236401788cd048e211a019c8bd005a2364079842080630224112402d805e23340168261117100b601688c1117a00d4470875f07e900b601788cd005a00cc4648e25117207f445288a90c5600c445e41fd805e137c466403189fa3922017c02f0b0a00c44648613115100c68da85b3119100be03b802f1182236401888e1164a236401888e103fa00bc460876d06ba0d6c2318a5f002d07f601888e1005e230446a81fd114a0a7c03f88b4853f0a7c73241fd806223840178f73118100c601788c10a1a00c40fe88a91ada332c14e8c23116910d62bd900883fb00c401788c10a1a142c0fe8ccb115100c62868435005e23040698bad0b0e005c0b3857f169600c445445878a1a00bc46084ed086a07f40698bad0b0e44f43f987f511aa22d4481821f1ed5161e30e88a8886b22e427d88bc83fb0a3401788c101a62eb40fe81670afe03e42d683f909c507f601788c1002e10d41208dad1c6a07f47b5443592062c1445a8b0f0869143645288a90542332c27f88bc899b0a84266403180622352194c89703ae0ca2018c75d006200cc28645858eba00d4470450d8d4a17aa266c24111491086260850c805f1084462849b0ec200bc019858511b213342b280350199108621088d90b0b1d8426088bd0a1b13c46914435852622b2210c5e100990fd626084ef1a450fc685a901487df18dc5af81ff19c50d8e2768ac9057d0b2e154873d0e6a1ce40748afa83872f9c1af820d03850ac66b287b313cd09ae8a589a909f626ea101c1d7039e043c084841d00c507d603d845481fb03f425741c193c6015c4f241b59f2e35620cecbbf13b105260988ed5119e1762098c1f5196102963a4854b1b6101963b58064810701dc511406981e61a7c5808f3c80cf1ce416540658292333c3628130809713a43e4404980e6018a023c7ed0f1100ee474803b123206744808609033a240401d8919036a0a84472829d11ea0a3404180f300ca019c0248069008e012c0528cad02e207048888b8311f2144410187f30fda245448e8b2b1c0d080e0328067009201a4023804b014a32b401d89190c3a29e447e41c1807624640da829d11ea0194033804900d2011c02580a5195a18740e0802701c224720e0c03b123206d414e88f501061fb4350891c833b00ec48c81b50542239414b88ed033a0a34041806500ce0124034804700960294656861d161e12ac0bb8695123a1d043f690b7007624640da82a111ca0a7447a8297086a23b20dac08300ca019c0248069008e012c0528cad0076246430e81c1036a231c48e41d9847a3f720e0c08300ca019c0248069008e012c0528cad0076246430e89150fe6241a0dac1b502c623b20dcc235063242920dac03b0dc22462041c083122a086c49040e589622b0a044c2a50f062d345d58e9a810f1dbc11a8b968107020c48e8921010e23d4371803b12320224150822511c9) (ReplayFast.packedGroup 6 0x27cc50588bb12b606d40ce832301260f9c1dd8077142644d44fe84a9028200fe2d986ad22d21f543eb856b067a01ac6738217107a00fa0dac035033a0cb42848fc8833b0cb401a819d009a18e428781b5105641aa0dac19d05a200d450989d90ebe0cb403b803d228d06760da80351426024c4ec8a0b065a27244f987691176067449f84f3056e27f4254850f055a328c76186e6856f0cb471481b4833b06740da80351416284c4f982b7068733a44fe42b79a1e0cb20cec1a1065a14540da82b7006a284c0ce89d90ebe0eec3b48bb5194612a46378282836b00d4509819d13b20df44d180350126284c3af832d07761da474788710fb2263434f84a9003e0cbc11e87190c72171401e83431e8a0f3c0da8b471a32043c16d43438ed21a7c42c801e867317dc0fc8630865b0d0c57689c9006a0cb404984951bda26dc03b893f09fa0ce4754897486730dec6c78b510702061c19c8ee50a510ce611a837b055226dc4e4893f09fa00d41968093092a37b403b8338870300d44db832d01260aa44e4893f09fa12546f680771bce2f421bdc035065a024c50989b7139224fc27e89fd1a8a37844ec432d865a0d0e02d8fa0865b01346c78a0b139237b403b89f312b60cb42308dd914090cb602682a9046a27246f689b700ee27648c284ef065a0ce62cf8de717ad0cb601a8d6d055208d40268d8f05a21da4289922309b617140f881ad050643d40e143298846005a192cb011c4d0c8e218804c82ef05dc0d84147811a2a5a045c239011614c40a3838685130494457425d815e02dc37042119b6a36a44c741c18c4244f20ddc9e5132e1fd410d89e8833318dc35f83ef1c8d05ce7d688071eae1dfc44e897a82d700d404941238b9a0ca2049c093117e1e7c4f140938246047c4a789dd0eee024c0e089e702e6265c0b58bf712d105ae4de809313c6363c4ef83f3135605ac4ee82350552340a0b9c777012607044f1816b13ba1da44de817312d2362c58182b31b1e1b9467784ed13be26ac2d98b9e82e7024c4f181730702277a0b9c093129e27740c989bd13c616cc1568f6d150a26aa049c16b019a27743b486e302e6024c3fb8dff132e178c4f085b50332362c58182b309da143c4de8cef173e26aa0ccc16b0bc6159c4f041738246047c066875f139a14140b989690376279c72d819905ca265a0b9c0cd0ebe27343ae89df09be24cc0b5894f1b1613141cb8997030e34ea049c09302d6277433b866713ce178c4f040938dc6048c066876900ee024c0b98723126505ce09180cd0dc601dc049825d042205ca12ec6e302d603344a789dd147a00f44cb85e3031e27820b9c1731399084609180cd0dc63784049417393ba26f44d5816b0246047c43f828913ce178c6f5416b8246047c4ee876910fe05ac0b989e704221c8c5518d8b1266182c4de86e5139a26ac12e89e31bfe19dc144425d93ba05ac3b48211137a05cc37289ab1b1627343918933129e363c66989de842325a40b989e70376278c091811f0456253c4ee81930e9205ac1718a8904ba0a3414a80a91eda1de449941bb8246047c066858f13b905ce0b5894f13ba1ddc0e08319004e05ca0b5c2e302d6066609180cd1e32265c4a787770382016c10b87f70e9e24ca0b5c12305c60c9411a82a902d60c8c0f58bd711123014282858682d7265c06689e70fe2048c78c894f029e278c616829b15da24ca0a7c2a90ed2363c8c0412386ae03344ee879113ce06640918969029e08444cb87f1119e278c519866503760d4c1a88e7d002e1214639816a837708444cb83570f22279c4ee80cd0fe2048c4b488cf13c628cc332823d029e34640cc8769065a131c19c8063039e37dc1d181bb115e1af479943398f22279c0668211132e1fc40cc894f13ba0d5c0918969119e278c3cf8a330cca053c19684c707e626ac0c9887f024a2c5445b81b114d20abc19c8932865b08f40f390ab065a049445b4211829e0b8c4a789dd024625a40c9879113ce1da4182821113c622fc33b8d67051a0a5449981d9067e40147b54211829e0c1c7f2812312d206643b4821106860dec2198c5d163618d410f81b103b110ce7b68d6d1356253c4ee8e7d0bde24cc90589bc86871a24245870f1cfa05a462842119fca1a241a1834106e239f43878485091611b400b414f8866253c091896903321e444f38357019a09944cb87f1051e0be45198665029e0cbc1a983511cfa005c242870f04220d9a0a7c23d0ed2209c16c82db039e075448b84c703620a2c0a78e7d15ba005a263c6350d6e1c2a132c76904c910ce09189690f22279c1ab89dd0ed2278c467899704cb0ab4574833f0db223da091c2a9024504b618684c71c7d048e0cc82370ed2048c5eb8d791a2a30d2091c199022e0c343b4826515da3b6c638812d0b8a2aaa08bc23704d2099c4918e7103ea43fc0918011022e02e20ccc7911bf610cc4b48199132e1b946f54199886625a44ee89e10f2237ec4f380cd129e1fc40cc89df1b1e278c00f8ce688671e444f089e7129e27743cb89e30f3e29ba1c0c94f13ba0e0431a89ab137a10cc63f479f929e2774315861313560e044ef479793ba37744a74791929e27743bb81c10132097c0b9c17312d10d5e06683571f5a097c6d44199929e06644ee45678ace253a3c7cc6501991e0e3af87f10f4219cc35087d489bb)) (q (ReplayFast.packedGroup 6 0x1e485f843e82a304143b48aa30c16488c15980db007a00d4066874b011a22ac0c382cd00af09bc13380570471051e06d8105007a1da40a3850500b605440b5804d05a22bfc2b984a1023e43345a8846107b208e40bd808d020a00f4455818705522f320bdc08d0e9626645ff89ee82a3150c08280db00b61ed401a83bb0e96315487782e30315051e06d8035019a051c4ea8995139e054433b814f9e6205aa0a3c0db007a1d2c0a7805b13de26cc74e83b1028e05262868eb2828f036c0a7899f006a03343af8105007a0134168811f028e0ccc0a4414f820a0aa411a80db007a00d40668769029e0cbc14280c302f605ac02682d102a21a140a391f916a2267433b8cb482f700d4066803d0e9605ec2778583135905ee01a8c6901990546082803d0e960134168811f028e02345ff414f806a03343af8ae302d60b4401e804d020a05240a3cd6d055200d40a380e90a2602f20a4c0db0f6a00d41dd80cd030a1f5a0a3c235038607c40d6889a828b24ac27e899082571ce480d41298ed21c8c6c7814f046a04aa06dc0db0ed204143918d8f025214140a78235055204ae0bb8a950b0e025a094cc050209036e0828de100f201f43b481050e4608d41548f4101b6025a07cc65d1ea21c3a05ec167019e03e2058c74b017a042c0c98129016a0a5425e800704aa3c3c05882ff0db504a60c9874b017a24b423f862b183e12f45428f650d061a042dc825c820b00f43a587b500b604140b58495025204ac098c9351cf202d46fa412b8252041402d816b0a8600f401a80cd172a319462a811f05c6099477e4129820a05ac2a1849500b600f43a58124820b04a401e874b0ed201341688a910c6a047c282871d020a023479a4129807a00d406687b5025204ac168811f028a14142528573034a42c41ec85ed028d04ae0b5854300b600f43da803507760334098890d0256329c72d893517f22d92098c54312d6329c4b8412b8e961ed40a4890c8253016c01e8035019a1d2c3da804d02d6239c5c58f61092a02d427e8df4824b25ac4b18c29124d04162e286b70f3a2e1c0a88c0f1e4611e201ec7690052041408f87b5006a033401e8129064605ac092822b05de39ac3f782d300b6323449d41298f6a00d401e8105023e033409281290fde0b4c89d8dd6825305140664105947a0412092c03504c23d82082c035019a1ed41f98f55007a0b440b58543077604944b88105133d04963a585430261041601a878e818b1da4156833f04ca0a141418307115e2c5445b81b0817b008400e84bc813343fc03840938e4a118a02bcedb00ba04a2015c92f126a16cc5d2401f833a02f40628099033e041401a80cd0fee047c199801f02f6259c0158ae3012500ae1b080570aa601340158bb90f8e335c44a8125025606d400685ab234e14e2006ccc50b8a15d42bc852d001906d629d84250bd905ee3b485050f32016c0998aa112d600d40668057128619040a6818f12de2ac42e2817b04e6142a00fc11f1f4600ac6028505006a024c02b801f019a1fdc74a88710e5a36e2082c19f006a031404c811f033a015c4b88fa31bc2015c0158093003e115c06683330f5a04120cfc0c50132047c115824706c2016c0cf840e8217385c4a441059ef6275204cc035033a097c04c80c5017a033402b810b036a041410241b580ae097c04c8ee71389042e02b801f06c226cc4d889ad1142415c4a44105806a067405e81051912199412f8057003e031402d80cd02161b7c3fb8bf512a1042e644866504be01dc1d8810b1afa24e2085d20b194216d44aa410580ae2d42062c19d017a015c062825f191219940828991133e26744cc8623056d0416168830904c903160ce80bd036a3b940ce80bd023e06d41388077033a02f419680350216024c01380cd00b636e44b589350dbe26b444189cf101227b44df822b016a254414a8e0b018a096c62183570b820414335837a865b00d4085809300b6033402b87691606362c15984ed19de26b44e7808103720cb44f5427184e21da46c58aa316060acc02d805703721904196c1fb0b3e16846e0840084e309c44b280271386015c4e28ddd129509c603b802700b6015c1388939127611fc37d8ec684e3015c013832d1366258c13889b0865b00d40858093092a01dc02b8027076213f47548205840a25ba0dac11f00b624ac0da802b17722664553899305c6258405a822b033e3ea20dac1b5065a26621bdc541075a11dc208843a865b3e8c196899c836b016c0da899086af08ac910432d80ae267c4c886230cce0ade2da8ca1132506d64b0892b00ee37344c98d39133102f602d819d0ed2143c3cc828d006a098402683570126033402b8f431cb602f44ab8947128625444a989250fee1d744a580b5036902f6287819d1cb63d0c3b48799006a033405e80571e860adc4b8826113f20dec4f742b780ae0cb42878e5b1e86098401a80cd056e27dc4ce89ed12de1d443ae87f723d60dee5d9833d8cca3222196c50f1cb63d0c3b48799006a033412f80bc856f143c72d8f43006a033402b82b70d46217215bc261056e37744f542b7806a03342878e5b00ae1d746ee89990fee0adc08f807702810ade01a80cd0fee1da428787950d46182c1f28c88833b0cb41f9819c836b18342d986ad19d21aa42fb8007034d06760ce832d1c4a0cb401a803d12ea) (ReplayFast.packedGroup 6 0x27941a589e9059a279c0ff88410e210b360ff81f112d205ac4f281b3059a278c3878711015a290c305816f0b5e0b4e27690c6859b0d2c4f4816b13ca1fcc0e1c1f1038506ce1a589e90366240a102c3411a1506ce0b589e503e225a43a384850902278c0d989aa83ff05ac4f281f112d21d1c0ff8371040a0b4c1a78017090a12044f189ab0c5a0b344f387f922790b4e4f4820502d627940f889690e8e0b4c24687070e0a253c2f58f75237e279a169c16b13ca278c6308cdc840b0dc40b589e5040a278c4ee82cd1aaa279a166c7cb14b61f220e1c1c312d108161bc81ff129e0b3474d89e913ba05ac4f281f112d219ec4f380ad040a16ba166c94f06f20dd40b589e503e225a42d685ab09da134c4f3901713d209963f68b7a84b7212449941f184ca278c0f8825b03be05ac4f288c7059705ac4f2894f0c52277215bc9dd0c1e277a15ac6810c310ace319894e84fb2f5413f8e3884e743fc47b42718ed6356c7f78f2d0da6005a132c25b02d627943fc81df0e8206d212dc9e70372279c0138a8f164e07b45254239959a3bc44578a38840b13b455741df840a077c4de420583a605ac4f287f90fda16dc4f181f1811227a20efc1d3035607c40ef89dc83e73afc035867c83e305ac4f284f109f613fc4e689ab166224ca0efc16b13ca1d047ac894e835705ac4f281ab132d074e4b4816b13ca074614b894e813f1dbc7018f57013e1f9c36a8e9a83871d1c0dac87b129d04a60948d6483570a744a741a993ba032c4fa419f8486202a0c5cd6309d50616330865d23a211ac711417b8f6a007a0bac00d003d05ce11a8ab082a3171483141498eda2854667801708c6244a0a3c0770f7e1f0c7ae80cb17c905168d683448263253c065895c82531ed47d68d870d7205ca085c503021504960b882a706060cfc1c3410b8eea0f5431b8bd308ea358c06b84e6820b00f400f40b1854a122c2428903130d02b60f98a6681170ca432f403d801a00d44df804d137a00f42a38549019a27044c987f110ee1e844a59169190e182402bc75d0bee2054035403d806a03340068c65132500ae01a80cd09da14146a3400d8e9600d4066803d00ae1fc4006808d005626444cc899d097e251a015c0b1001a023401a80cd00ae1fbc01e871d0056041431a8f6880571c7415680ad0a2600ac3b482350166022c094807d068e2cdc04b84828167167c16581aa816302b42898035019a015c3f7803d149a02c42a1816b03be0132058c02b015a144c123803d0162144c3978cef03a6124c59f8b65230e24c2058c86701622fe449a40ad801a023401e87b50e961da4581810b02d602cc66081a91ed2137405640b3806a033401e80570fde1da458180b2821700d4066803d00ae1fbc3b48b03021500ae01a80cd00ae1fbc01e85051b1600ac085c04d01672a44082402b9b161414006808d006a033402b87f10fde00f4015896312e225ac0a38a9109aa4032015c03d1b161414006808d006a033402b87ef0f6a1d2c01581050c6a20aa056c495026232fc6508948805705ac6c581a909ba403424a802b016a37d473c8bb30215022e0268b5d006a015c01e805b179e3a7401a80cd00ae1fbc01e804d1aba41c43c9816a801b00d406680570fde00f43a58769011604945818d8b09da02b46c785c5136627bc00683b1029102b60928d8b0ed22c0c1598723007a1d2c026816b0a8602b44d68b65181202a411a912d121608fa056c04d02d604946c58b5d0ed200f458184ed0e460514439892d135e25242a1874b0f6a321c6fa84b5015202b405986db02ea44b20a2c04d02d6150c6c58769160613b43a58e1e824b1da402b8723006a03343f8803d0f6a3d544c88999028a363c1d8804d1b9a3b5466a408b806a033402b87f10fde00f4082808b03520494289814709ba26444cc89470dea266a0a3c7691b7a2582092c74b006a033401e80570fde0414045804d02d6150c24a8125006a033401e87b50e96015c3f78105011601340b58495201a150c3f88131028e24b44c88949052a064c573804d02a1051e1d88147192a24920a8c2290456031408f4147876201340b58495144d041626b89708117022c2bb40db8b7e0e6a045c2ad006a033402b87f1007a26444cc8947055e3c8202bc03d0ed2041406d80570116144c15a879b028e17143204147820a022c15a80570e7602340a3804d029f17242e380b91441051e01a814f0199022e02b873b01b6041404585c50b9206140b582d1023e051c0bd82b3012e07420a3c03d00ae022c0c2816b05a2047c2e2814701b602342d8874b02a217541d889b317fe26420c2c0570116171404680351e6203320a3c0db007a2d42045c0db007a2d44026816b020a0aa42a18035019a036c01e87b51716015c39d85b107761d2c62a81cd05c617342e582691ede2b1c4f58a950eba481c5d040578ed204140a38d8b2446036c3da80350776033402b8db90116013400681851a9a384a045c1051b16273c3b4922301b627bc01e87b5006a03343a5816b157627ac0b589cf09263a746fa80a90b3e44b202bc769020a051c01e8d8b2446036c01a80cd00ae05ac67785431d3a1d2c798867717c626ca02bc14701b604140a8800d809a0b443b48b0324460acc00680570f8a05bc2cd808b04fa3cbc0f8400d862a400418b878d083e2e0439f800d14c6))))) (q (q (q (ReplayFast.packedGroup 6 0x3400587a50b8a02846c786b704c618d44b28f450bfe088c3868f970eb2196a050c19d0f4a00344e280e90145024601a80cd02f6067400987f105a200a4040800d1b7626ec1b6800b0f4a01dc15780910142271405189bf19e6045a051c00d12ca233c4df40a18ed23a9431a84ed170e0efc68d4091855e00d4066817b033a004c3f8876905a200a404081ff001a26ec00587a5047a3b8c06791890b961cfc1d080911cfa098c32d819b0cca1a245198ea712c902460ce800d138203343f88eae80270b44014817b033a003411e8993018a1da41688029010207fc0bd819d001a264c1568ae90122462411e85cb0e7e0e8455e833f047215dc5da903f1ada196c34e80131dd102463b4817b033a00344c982ad15d2076419f82d1005202040ff823d178222dc17081b1156215dc05081dd1ece3e42040c035005205ec0ce800d05a208f43b4808113260ab419f8f47018e08e40999121156207c2040c03502f6067400683610a0a080416a817b033a0d842828201047a0034014808100b627144a582a90586085c55885c502a231c44df89230cee04b2040c36112ca041426f8e2502662ac2014c03502f60674006894b019a00a4051808106c2141410080911c4a0b52100c00d1522301401e8964812300344d389c3138a228c048408182f60674014800d0101031e0ce800d1c4a32e416a40a3819a00343f880819dca264a014c0cd02f6067400682d1001633bc4dd80290fe21fbc4c989c50e3a396c51e863509da269c04089c080530b440bd819d001a36ec4dd80cd06da270c01489650422028c4e2402985a2002c0bd819d019a00341b682011376270c014884f138900a6168800b02f6067400687690052016c4d3892f212631a4168800b033a152400688770ed2030c063825b123e372212dc7a50f0628ca108c7690052269c4e18d8f2462270478d875484031e9403b81cc83ff30d474041f19cfe172c3b141df823e262a0e8c41308221b82087c5cd123503be06980ef1ac6215c43e8bd481df034c11e87711c4e13ac1ec887d1cd20a2c42b80ef0c02043c5b341c3835a2f5c6b18ad3017106ee120835b01a6163476641b3846e1dbc153835509462c4c457828482d708bc001402f8eda00bc91e8462805f1db45c9802e80d30a9411a8282801705ac4f2800b132e01a43ff89bd0e8a370c4a741518eea08d42e281511ac606b40eb8d4b08a901a603481b2836b12342818e828367278c005816b037627944de8745059644f20ccc48d033106ae11e845505120b82034c1ab001706cc03482d30016278c0b589e5036a27a43f981b300d211c42b0869f01e6070c21c86dd0faa084412f8fac8387074400589e302d627940da89e90fe601a40d981f112d21d1c14f820103862d3c1c541d18016278c0b589e5036a27a43f981f112d21d1c0b88933053244f40e1c8bf13c506d6034800b13c606cc0b589e503e225a43a3857d1d36273436a89df0c2a06d412d81b300d23a6c10087e11ed506d60d980691d3608043f081f112d205ac4f2828d05320b341c5406980d22d344f44129855608f41c940698016278c0b589e50fe607c44b4874703a206d2005c1b302d627940f889690e8e070c37b82ef13ce077c159853f00d2002c2d589e903fe2a1a034c1b300d227a43638e9a80d306cc0e182ef13ce0acc29f812903be05ac4f281f112d21d1c3f6806903fe44f2177c6f70df21a445218a410aba05bc1c485ab05a7083415bc15908e2005a159c1b303861be40b589e505661fb44f486c70d8a3a6c00b800b00a62192159c129038619940b589e503e225a43a387bc83ff06cc0b589e502d21b0c15b41c3836607c44b4816b13ca070c4d5894f052e07fc4f382b30c3a277c4de86bf0d8627a40b487ed05a647c41b18a1c85a705ac4f281ff13ce06cc4a782b30c3a277c35f89e90fda04a434f80f316010ace0ff89e702d627940f88969038626ac4a78297091a231c86389e909da20e44de84ff126507fe0f88969038626ac4a7848d03fe1f3c56082e3061224cc4c09229137907fe0b589e503e225a40e189ab129e0a5c24681b314ce26f418d82210e26182c86384ff09e224cc4e6817123e207fc1c442039a521d920ffc20d053d070e0f8896902d627944a789bd052e2a7a0d9c9dd129e080c0ff89e703be070c4f181b303e225a40b589e5155e19ec4f48af312f6273410f84f9059a0e22101c1ff13ce070c4f181b303e225a4101848d13560acc0ef816b13ca431c46384f513d22bcc4e642b38386278c101848d135605ac15989e484070b8c101866513ba253c0ff89e703be05ac4f281f112d218a43bd42cd82e224ca101c1c313c607fc4f381df036605ac4f287090e1e182c10f897b118e27a20ffc9dd0366070c4f181d304060b340ff859d0e0a0e22166c2030386278c0d9816b13ca02b43e78a4302de0e1c2d7828d09da2abc4a742038386278c0b589e503e225a4520855b09161a44384870f0c160dfc4a785af052e0b4a0e9c1d31482156c24586910b560dfc38741d383a607fc52187051a2107fe2458f750eca1c1c84841d3815a1f3c7f68a42838705ac4f281d103861fcc17589e883a307c40e941c382d6070c4f2404983aa073c10180170832365402441b382d627940f8896903a206cc1a582cd13ce27a40ff816b13ca318446341ff82d6) (q (ReplayFast.packedGroup 6 0x3452942af801a1762156c00d1d090aa60068e3a8527003423e428f801a145a144c00d11850a0e00682be80b3003402c4261801a2e32090c00d0241096e0068ce484b300345654243801a1d4a11cc00d1041089e0068a468427003422d4211801a42e2103c00d22c508060068d4883ff003439041f1801a43da0f1c00d1f49076e00691068357003484d41a9801a44320cfc00d22ed067600691ba831300348b84187801a430a0c1c00d214105ee0068f9c82f3003475d4175801a3ad20afc00d1abd057600682b8829f00344ac413b801a224a099c00d134104c60068a02825f0034504412d801a283a091c00d1369047e00689d6822f00344e34105801a25ca074c00d1279037e00689fa81b700344f840cd801a1912063c00d0c7d031600686428167003450c40a78f122f1c149896a812b126c04a851c8143036c2ff408b8c2632fa026c7fb1131012600787c0805300a403c807d06aa08f406583651f86081c0d5403d906200d60068d2a805700348bb8af880533a6c82f4013801a43ac507400f801e201c06587a2801f0034393871f001e002c7d682b10f4a283c009869f0e561b2435c835913fa1c0430a823d0ede10dc0078fad00161e94009872b0d9e055c2f3401f8cba012432d4013801e0ac41b28fac801f032c31e8013001e091408981d70b9a007c3318c3b0d2d007e065863d0026003c08981d7003e14ac01486f2803f032c31e8013022239f43808035001e044c2e68245021a1464393801f005600f4332864f0a6a369c23881e30a36061c51f403d8b9a127409d8063002e2d6c6cd402b819600ac01ac00d08061e84507402b801a128428c801f019618f400981111cfa1c04390862100561e84875402b801a146400f80cb0c7a004c0888e7d0e021884250872119e100a600680cb0c7a004c0888e7d0d3e003c089803d23f61e840f68029034206b4376400f819618f400981110a32007c01584031b3a00d4007908f001a172c0658721182e39f41314035801a032c01584030a3218f4009801f142604342928227149e1c8438086070ae626944ed8ab5026100ae3d08013007a005401a401f93e61e840d4400f801a032c31e80130222003c3298e7d0e4210942538535007a1e8420189f50c0e3dc2007c0cb0c7a305c00680cb0c7a004c0868063094e10942e581110a4a089c527844d1b1a003c0ea82f71f4a2e143d0802a80270134065863d048a004c16f8071039e33143c6845e80270284065863d011602cc00680cb00261e8431e80a101163e7406280cb00261e8420180a10c7a029c8ec80c7060a1e3400f40a78196028431e83030165004e06580a7014218f400980b386163b04186841f024602ca053c0a1019618f4045c3051fca107c53d80b280270284065863d048a22dc0638cc50026029c0978d751ba20b241a9808a80270034065863d0142031c45b8a0f231200dc06b893f002e276467f84f90025031e53d8c3b16290286065863d048a028421186550cae193c17090c503050316065840312ee27d46ce8ae08143032c31e80a10a7a14e466281d70de6014c03840a1819618f412280a1198602ce3c686748143073c6fb82df041a07bc3308739056e14f2026c0cb0c7a109425385310a761e3432984710b96073c86581ef05ba3bbc106800e807b032c31e810d0a5600f408985cb009a2b3c824404d819618f401e81130b9614ac088804d001e08348ea844f00a608f491b404d801a032c31e803d0226283c0888e7d106227cc2e5852b021a1c9c38b846f14fa0e9c2258063183a432a01ec52b019618f4088810d1426090c0eb85cd14f61bcc73e844f00a6282c031923713e607b442281a1160a33441a14013807a032c31e8013022614ac53d40138aaa032c31e801303ae17342214013998a004c065863d116e005a01ec0cb0c7a172c212804d021a04442f9800d019600f2026c531019618f402686530f1901363c690650a02073c0f7820d05b900f63908a98806b0034065863d022604345078227149e1c84418908f019618f408984250057003450791ff2169007e6628cff0a76081420f8425048a3322009c4230aea14f2006c769002600f49118d8b0142004c00f800d007a1da45818035009a2704015800a802700f426e81750026047c00f896504b226fa01ac03502ea269a01ac035249a098431d817b033a003416a40ab8196002a051c05d01761662050c0b32461024639d814e80b705741b5403d803e003402d803d1325016e009811f006a033400f800d1326252c02d8965020a3a344e2809117da24ba048c01f001a004c08f89931296016c4b28035019a3a344e283f3134e0ccc174828f06ce084c1b4822b020a21dc3d3815f1b0636ec4dd845d1c023b8427b8625031202ac06f83c10005016e00f800d1296004c08f899305d200d4066833315da24bc14d80a1003e016c282820080b7007c006894b1326024414d805b125d024600f800d1296004c08f899305d200d406683330122363c0504091803e00344c989bb006a004c08f80cd0666013404840a1985a2712048cae3001502060bc81da807b00d400f87f1019900a62e6819e802705ec0ce800d00260284014803d12c900a605080910ed20b44014808103fe08f41548afa807b06741b0803c8143024401a80cd02f6067400987f106c21da416880290102) (ReplayFast.packedGroup 6 0xd6c59241f98a06048a0f3c2bf16fd079608983f2815b02b411c41c98afe13442d34135817e1cfa07fc14f166a04ca056c6650f8e199429f80ad090a08e41d18a670ab6157403b8117092a03fc36081550e1e036c090812303ce07940a7813502b3294408f41358ee6045c03e829f10360f6c5ed84111ac60d3c21a84eb01d23b6c13d920b04de041207fc2390746045c24a807714ce04c410d84030f52037c0f885bb1c0a077c07f831f197a041207fc6650f9208e207ec7a907f502b607f85950ac214fc05681330262199403b811701fa0eec2be829f0afe1ebc24a84030472299c10e870f0d3e1b0c06f81f10b76080207ec21b026202b409980ff0ac201dc0e487af04061dcc08b811f0926165429f86650806076c20a813502b207e453382ad1e3e03f40ef8333045608cc118810511661f7c0cf869f0d621abc384803b0c6e3a4409141f982621ebc03b80ad026607e409641c98a7e02ac1d181d30806076c0e4420380ee03fc2ca85610a7e02b40998183040602ac1d181d30392100a101c13101be16ec0c18117023e124c03b8561015a04cc33287af0436100c20a82bf00f20c74387822304033c7c07e83fb03bd0176030805d0825072609687f10fa22b5c0ef823d044e37dc088801703920874144869f057e06bc10741f98fe21d7c09d856504020bf433981f906e108063f88c5881ff045c100811f092601dc29f80ad026604c409d823901b60ab410d83a314ce19bc338840303b61ebc2b28f1f01fa077c19980ff0fbd03f611481310f5e089c07e8df68403045c03b80ad026604c409d86650472036c10d83a30ab619bc33884030f5e103c00a81f11c0a058c0ef8105066608ac16241eb82460a0c6314015822e0e8c24a8a6700ee14fc085812122ca005405f81eb20120a0c25a41eb8e72358c3e481ad03d6478a00ac0150b8e0f646b183a4818b138c1ce83de815b045c0628665015a1f3c11c40ad818a08e4394823914ce08841d184950a7e031403b80ad07122ef41c68903020a0aac24280e90b5a02d459641d387420eb403140c586120804056866504722904101848b02d205c4166837f0b4a074c38985030d860312100c0ad0cca09d42428309040216ac11c91f1059a0dfc520848903a6414c235845086131c0c11c4275822e02b413a905f0112077c184810484eb09d40828319047109d6201811f015a0c240ef8fe504ea03a4841843084eb122c09481711696037c2d5812304ea0e82184c24705c6240c05682bb045610dc18480e902e20aac7b58ed30442005c19580cf1a5e056a21bc2e31482122c2ad85ab02e203a4184cc8d029d02b6098866504720ab410d84030f5201dc0b18117020a10dc08f81db092602b41848cbd03bd02b63e78a670b2e1654056822108e2240c1c44437853e0d1c10f8a571efe1f3a219c0c318bd10c633291cf047110b608883c502d20fcc1bc828e885712141e085aa884b04441e282db0e7a0fca211c301016e3b62162c4951c1a1cc42e1864b02060b1208cc21118a9024e0498118883f0dec20243eb98fa04c21f1c3eb07c50b3e16381de82ff0cfc16c81d91dea0e140bf82ce87c70f8c03140819ce20ddc04041f580f202040fa426d861e3bac57590ff124609b21e4d20b029d070e11a8773054e09041048b0f01a633340e143af8f921f1c1f18a40820305d40a740ff8f521abc35886490a3e040407f85bc84ff0f246ed418b98ce2702049c35b0da61dbc04983db075e09fc0c5420b826204bc33380da81db03b41054419854e024208cc76f01262b943f58f8f0232005a07dc0fb043625c2183c08d2431082e3b58c6d0fcd03ee0828943041636b44b087ff01f501ae035867885db32144b3420b8f020c1c03b810506961dbc03f89670832405414682eb1d921c547f78f6b04160bb220cc10509f2089449344178ee617240d6865884132c3c104824086eb0a941ba41a9892a06a200fc10f003d027e1aa809e869f1dc41a743158ee20c5220ac5190b21104e28c855e8023146400844118a3210b2207c5190855002e29d800a880b14d400543f38a6e002a089c11300150fae2ac800a821b043400541118222002a1f2c53300150f8e2ab800a878b15e400543c18aea002a1ddc57300150eb62aa800a8747154c00543a18aa2002a1cdc42300150e5e20b800a87031094005437d883e002a1bdccc500150de6250800a80931ed40244375846a2cea19cc7ab06710dce03c843e86e31ea420a436d8eba1ab2047c75f011d06a60d48df486d7062487741b396e62eda02bc7ab00ad00ce31b80328197032c0d9425d8eea1d8a00ec01d04b90da615384aa84ef17842024001800209da1b2c75d07890d8e3d585f686c31fdc35443598b8a2eba010c0210db50d5e85e811e8253240c094409f9c0a027a1a7c5c71bc50d162e2850a80cf1cd40334343847a1152196c2a509050ca639a83e28647014c55f431b8ee63d1218bc6c1156d0c562e28d4a85530aa4103430d96f204ba183cad502090c16233813285ef227c06f42ef9906037a170d0b502590b7e879813081271dac04942dd9b3e100a169ca1b022d0b4637f814e859b052c1b942cb87d6053a164c76f20390b0e29c800a828f14f400540a796e6029a006c00d028d0afe0068e5c857300345cd403b801a00ea15bc00d0bf90ace00685928563))) (q (q (ReplayFast.packedGroup 6 0x5c5d6848107a2034c239832704b101ae1ea8bd51a7e358c14f8a3080cf267c221806185720ac4374405b85ea1a3c039401f856201d40ed8067003e04cc09781df1d2a007c08f806703b6004409786a501be171434f813303be0ccc1588ae30746016c080810500c20c84251814f053603a202dc12f056204cc0ef8e8f0ac20ccc57186a50d3e0e8c00880df0b8a04bc0998005056201dc3b98187029e05cc10b837b17aa06b42fd815f07ee016c2d3401f856201ac4df801f139d01ae158806b0182267a035c2b100d627547fa8a1e80d70ae41588c2b190a01aa030c895044601843c3406b8872287a033c25f00230014008806700d6043a075c379146101ae03582b101d60ae48d240eb81e60ac408480eb133a267c0798f11065e09040a28a1e81d703ac0ae86a301e60b1c788832f0482102a075c0f313120b1c52e83d50d3e26240798ef307be15845188bd51ac5019e158806700eb03bc201406783b600441588067026601d4167406783b60044158806701d61884084c999077a130a075c0772139020687c829d21910046008840300d70ac403b83d9141a27d40e084028023004415882b904864694099810902610046002806b002207c452e812b056203ac040813081d703ac4f6815d81e60672075c0f302b90206788832f02a100461878237191233840088f2704ce107c07580d1175a314c8ab8d6280233224670830f046e02040f681f5228a10ec008819a82570cf4095415da26e054611b843e8257322415c8ce1025627bc50085b518b604ba095c30f046e3c9c13382a7083d01ae035810f056201dc09589d5139e1884878412b856210d4095907f137d04ae15886212349043e0998131080604bc084c18f01b5019e158806680d70c3c11b81db056201ac201812f030a0cbc775826d124645d2035c2b100d603be4e58a0d13ea3d4c4ed406b856201ac4cf899901830c14552406b8562019c15c8737190a26fc55a894a80cf27144ea801f85723212002c437022e04bc2018123026604ec21882b116a2036c0338005065e0cdc19983350eea077c11e8d2514ce0bd422787ab003e07c406f86a51862199403584ed0506034c192812b051605f46b1406b892a1eac5888c630ad21514035400580ce10dc06d811704b604bc201813308620ac403b800503e2037c35280c1058e077c6b0807281831a947ef407387460de421d82f507760fcc1c483810622073c08880170226091416c820d20d1001621b80db022e04cc039800503be0414172822b1792053a002c067086e04bc0998431056203040b98d63035a2c3c07480ef05c600142ad814f042e083c1b340ef9ac61f34533855d032e133a060c43100ce1dc42e2868f112a299c0b98d63035a033418a86050bf60a2426c84d1068a05942d340738862019c21b8151003f171411e80a100e605747bb810f003e0a7c6b182db01de3f8418980c1083a17c2050c77106a2089c36583db04fa0c52033c43701b604bc2018123026610c4158811f00ce0cbc19981df081e17143b981e500e621c434f865b019a0282039c7730b8a08f444a8891104e0b6c16c810900e619440ea801707ae05e2033c4370246047c06d812f0806103c21b811f08060ac4571843700ee0ac4218840303b6047c1668187019a05cc1bd81ad00cd0b3657181e58b8a0e8c0f282cd078a0f045f88223002e0c4c08681d506ee198c1c0824482a30c3c0a842f594ce0eec1bc843b07e60df4086806282bb1b2c10182f502b9113e11e830f04da128c67c42cd8d9a1b2c1668449878a005a0f2c3a30b8a0b345f881e4859b1b34365801702220b0c1be864f1fc5088e44a82cc83cb0e8c111837d07023f8403181e5021a01c2221c29d12ad088e53d8222886310dc218443b87760e8c1bc8404886f2d4421b82b10876110c4c886e9053a2522221c2b118f110fe120826c8877264c3748439853a252a21bc2b11952271221ad07f138910c606d8131024604bc57e8116883f3cbc87f8de883cb0dec0f2416b845a05aa20ec5cb083a196a18ec31d022239f220ac96312ce25b4208c49b1fb1103e43c80de830b3c44098417d82fa06121fdcbdb0e990f7e7478e1d0fa9063e0c7814e87b3269414e895c847f06b411f421d822e125476e415989aa048a09bc0ad1bc9005632380ad022e04dc06f80db002a18dc0a780fd9bca048a00ac647026e037c1d18117092a299c34980770ab614fc07e8595091a12140918121081e00540ac40fd8c8e0f640ef813701be299c349855b07461c4c38482210d3e1b04099840f01fa087414f801481fb1f4408f81db01f90f665338693191104de3ae85bb0746045c24a80770f521cc453386931c0a299c0ef822b026e04121cece0503bd0e364ae8aaf13e907be3e387cb03de10141f98a6522650e261cd840486e302b4098812301b6379408b435b8b9a23ba1a7c3a103a64004110868b0b460e32195c37d0cc10c7e181827b1eee081400b8111188d0c7608683191636044a18cc3810b96196a184c683032a175a13dc5c50d9609ea166c65b06fa018a162c54308550a5e09085d4851311242474285989e077a13dc39b0cb509d60e9837b048f0e6c1e084048417091c14b82ca815b02b410540fd8aca03f211cc0770a8a12d2111c3a3083d083e14d82950266100408242038eea3a2c7c082848403) (ReplayFast.packedGroup 6 0x5cc4b589bf092a13fc05a8165184217ac08589cf01360efc5ef802282e7040c021862902e62abc276819f09fe042c4b283b7138216d457a90d9077e0e9c53b417382060a0c557415d82ba04ba0afc15f026105967e7878a81ff064c31485b501fe431a0afc0df0b7608720aecddd0261056664e8a8a82a70a5c06d415185322e8a0a0c02f000904fe0b483490715021600283af0d26290c1f18b5680970014042804b000a01dc07d820b00fe08940cf813e8257240c101411b841205dc58740f992060e4a060c92f0532259204fc381028d012e0028027009603044e584ff128213ec4dc895d09e2276c0028b3112ee27d45068819140d012e03b8005013e012c0b882ab1846034c6b68bad12063dac2a78e348097030404f800502361c0c2ae812b01f20cfc11e804a825700145a482a500b23b6c797825c8237030418687f30572046c081913c823700145a481b9054a07ec2008dc102de3cba07cc103061a1fcc0798f3f01f213fc0a08926813f030400280f3033e16140b882ab0fe607ec5aa8f3f09e2027c4b34103a2b20b2a07fce61155903e63f980f303550396213895c8197082c80a40c1818227d4506862100ee03544bb84072029030615c80c113de1fcc50b40c180ee032c06a80c081c7101c5d140c192e2082c06040d5810a0012065c7f3149103065578956813f05044bf4093857227bc50087431af900b60c68256800b001401680fb00ee024c08b80db013e086c70180ed03be3bcc05982ad0456084c0028e03015a03b410d82eb223e045c2be8f730402119465081f91d05024e002802d01f636b410d80ed0166431c06083051cea13c44e88fc713a901ae2f5901480b72abc4a5402d80b6036c04980cb01be16cc00280ab00d6077c3d98117092a04cc09d807702c6162c7d180c1025e1994098811f0306053c657873111c608c411987b3076600b4198823304620eac33683b30f6600b43048103038a0b9c16040cb81da001204ecdd50245024e02d80db013a001408b858b164a331c8188665046a024c7b9820106ba037c23288530a060562053cafd0245027611a800502c6162c7d180ed0476029c533805303da3f1413382a71e5e3b6c2e7809d1921029e00280ed02c6016c08b80db1f46162c33280df0156135409180c704761dbc08f849502a61134243827701aa0efc77b405b80b6029c060c4ed000a2c947b9820120620d74141848110a5029e02d800500ee0c140b180ed014e13c44ea89d11fb63992053c9bf1376252c55a89c480d708d4002830f06aa032c136405b81e6001403b81630b1619947d1823b00b601ac053876f05d608d4076911f016603043ff899d133613544c89015051a06dc0d082c91d36005c24080d514ce156c5f440d58b4a16ac2888eb0818300140b1805b01da02cc03b899f202a0a7416840a793321ffc4f7406b938a1ffc4c9405b82c6016c03589be80b7016c035c2b914f1016e55289c4803f16d43388190800b016c00f81df003e001406d816301fe041200fc00502c6007c4fa89a512ee016c07c401f800a007c0b1806b014e030402d80d51332266c4bc89611b5a16cc307822b128e064c0728aac81ab0014060816301a9030600280e3003d029e002816302360304002811b02c601dc053411b800a007c0b18077087a36b464c406b82c601dc4c987f51b5a26fc0358e6d138101ae4df816312ca264c035884312f9007e00f89a5000a27d4702898f02c649244bb402d8756008400181030a8a00b4257410f8cca290c2ea811b0041042627884fb13b6042c4dc401f800a1b8c00f805b021221bc4c9899d1332266c4bc860f02c625846d68db3174e306c62190c70c3213fc40688350036251c0c981be814f1fd40534109800a058c00f80d58fea06ca053c789014e0bba060c999133636b45d1401f800a007c08580c101aa264c4cc89611b5a32944c840d5821601dc3fa85eb21e10306002801f0216381403b85eb0386051402c9014803f00140608e0501e601dc00f8109132626744cc896112f2125406a41098182381403b81091b5a12543fa8ef301e6319c70d8d0d0e6104264be8825137503061d180c102c636b4084894713320c1455741099c0a04ac0b18dad0fea05440879067021105463fa896b12ce250c3148c848257058c4df897d10862592087cc67139d0426633894c81f349244c740e38d0e1adc2e280e30cb903be4c9899901462642071c0e303c2178a060c379077607ba051c4fb0c4d02667c5896a80e701dc5e5406b8b8a1adc3438f7704c6299c3e78fe1091603e2033c9db072a27fa030c357139d016e7028004807f04441e283f2803f058c002401194462ff2002c061025e100c09980050022007c158806b03e2037c35282cf01b601ac06f85b3022e04bc15c83e700ee0aec02d87ab092a019c08287310f561a9401f8ce9045a1eac1b1881506c2069a033c23d00d61dd4281830f02a201cc1138cdb0af62eb427080d304f2358c04c826880c30014008801f05720ac4030828d00ce264c6d6806b142e13fc49580d301462c3c1b48181112a05f2033c06100ce001400f801105620a746d683d900d6254c07986a501820b1c4a240c180b61eac538815080eb0de41dd84e080d701ac03a86cd053d01d603586d1073101ae2e2806a80e705440398351053d01ce0a8835306a2)) (q (ReplayFast.packedGroup 6 0x1400c805b20b20fc202dc20b01f5007e0868a4f0639006600c89f5002a007c7e78005013227ca023c3bb19f5006600f8015008e327400c805b00ce1fb44dc84fb01c5019e0029059002a007c0238c9d00cd016e4ff89af0fda306200cc005193a26dc27d8018808f00547e7800520b2007c02d8047041601ac89e40998416231a035c17702f5019e105913c808f001400f820b002a416403580670c1e27444ff84f1008d019e463806680d7007c1058005002a27f41708ba280b7007c00a806b00b61fb404c860f0239026608188c680b7001449f800509fe016a035c9ff1282183c610405b82a227f200fc005002a25d44bb80990fda007c60c8962803f25dc00a8099003e001404c897712ea016c0bb8dad118d016e4bb8005124e13fc4ba87ed0132423a00fc00512ea1fb41764015800a003c82c801f025a041408b801501561624032805a802b007c08b8105002a01ac04e8005001e141c3b8812d01a635b40518c230a8605ec620813280d7001400f8117023e026c27781230c6e04b400a877300d6171435b80c1170e0c6c1e78b47017e2af40bd811880d70014007801f020a036c00a814f025a416405680d5191e077c03582110019026e002801f022e041400a90590136034409080050d6e047c249812d020e379c0754107800a003c096817b026628cc62086650a86009a075cd6d092605c41558ed301e2033c00b84b50a7e0b12068c09b003e047c06884028137001400f810501b6005482c80ad055a026c06a8123029e18ac0a940d5800a003c096814f02ea07f4035853f0509026e00f80ad020a036c00a809b06e2053a04dc005025a053c64781df00d604cc0bd8005001e28cc096406b83fa0aac094833f0646055200fc015003e026c35f806b198e09aa035c0fb0136082c035409b8d7e162431b8511091a0fbc38887091d3607a452585a4803f007c4b289cb000a026a068c7730d6e1714060836f1b21009e13d831907ba02fc5ea802681831dcc35b85c50c6e36443ce83cf035a02fc013c37b1561007e0028015003e009c27d80c1013a26dc4d689b90fda419c4a440c1800a13c417089cf13b61fb4833894c804f007c105802681470eec1bc84e4804f028c013406b800a416403540a3800a4164023838c804f007c1058026803f00544bb801f09e213ec4b38963013b034431b8e330d860ca200fc00512ea1fb44b5869912850056002800f20b2005405580fb0b12019400f812d022e016e05681df0a86313a00fc015013a007c4df80c100b5027635f8cc7033d007e05580650b1203ec24a801f011a040c04e89351272312c492409d9b2630844c186291289007e00289f3127e263414c80b50456174200ac01f01d2045c00a810b024604141e480da813727243f689bf0117419c4a54085877603aa00fc01502160a0c002810b20b2040c0354015800a005400f8133025a036c082811701d20be414880b51806053a00fc005033e36b482c817b0f1100560028773033e416400a812d01b6041408b80e9023e02d40a7801f052a3cdc2e286b702460c5c6c88637091a240c1e7879d06361c240d68359149e00dc083816902b608541e2401f800a0ab408b811f01d202d406d812d033e4164021814f052a3cdc0918637091a022c38887090442087c525869b003e11340ef8409047a0cfc00b82150109022e0cf86c3069205a43ed83c5051e0d340e94085822210b46fb81d2804f00144f98aaf12b500560cf8103002a009c1c6404b93ea398c4ae4027820600140cf802713e609944a84027800a067c557895b0fda2bda00ac19f12d6040c5578942801f003c002c0d5002a03cc02580e9010a009c00a8005044a07c2042c00504e20054079804b01d2076c0028c2316ea35b42978ceb121d012e00a80f3022e00540798105029e2ddc06d402782c600540798105000a053c10d81f103b6042c08b8d6d0246308c074920b01b500060008c688033082c8634015802a00640138077000a3e8c15c82ad015a036c62b81b8804f058c00a4019802a058c0254015800a009c00a804b01b604140ae814e802b0014013801901b60ab409880ad022e04140a780050116100c00a8085052a03a40fe809c8117053c00282710116037a042c131029e001400a839d003f064c1158dfd15ce048c0fe80e8803302145b980050032007c105810f013625744a5814104e2028c4a6410f8032007c1058b73000a26fc4fa814104e2273c051c4f102c9026e00c801f0416026c00287811395026e314801f218e13fc0bc821b1281007e07d897680332dcc002809b02e200644a882cb12960aac59581fd0146252200cc005013605c400c896b137e082c1558b2b03fa2a7c4d640199c0a001404d817116e600644e1896f04160aac59581fd014626c200cc629000a026c0b88b7302f20a341058ed3165625944af817303fa12546b6896318460ec420a87730472237c1d8800503fa05c4114823104662af400b84850b5611a42da8005003e2e9c2ed810f00321d941c78efa82f300140b88aaf09da0aac7698b2b03fa16a414f826a82ef0aac1c84173800a05c44b282ab09f62cac0fe89628137040c04d89511286252c492849509fe02d42e88e050851026e0818b73013627b44e189390c52058204dce0502062dcc04d892f124e24d4494822b01fd026e081804316e6) (ReplayFast.packedGroup 6 0x140ff40eb800a078a073c00521cd038e002817a80df003c03740d5801e2bba068c0051d45032e0078e52817f003c65340b7801e1cc205ac00516dd02be007851c814b003c3ef409b800a04b204cc0051345023e002893e811700144e4406d800a282a035c00513f9019e0028a1280b700144db4051800a2762027c00513e5010600787bc807b003c3e1403b800a256a01ac683056900b646389f4804b00143078034803700142c485e9040d0066002883b12b500562f58898800f1adc24686370e11000e002800f20b2000c003812d01b6041408b812f0cee00540f180ab0a86006a00ac005000e04b4001801503fe09c40c44015800a003c00380db025a000c0978677022e416400a864d0155005600182b9000a001c06d8003025e045c0829059000a100c09686771e620014007812d0cee163c3df81df05c600140968015029e29bc0984007800a000c0038965137e27244e287f90115001e0028003000e416415c80051b5a39ea00acba906f6209c0eb83fb21ad001e002800f0006416400380ab002a27cc4f787f91c0643443264015800e03ec1058005001e000c00c8007015603ec82c80150a8635544fc8ba30b0a15f43b685df1d9e43441fe4015800a005450582a9140a37744ad401984e2001a00ac0050079001e002800700064164105801513de27d415c8cdc802b001c00180151aaa283433d8956802b00140ff803c800f001400181ff12ee0014001897112d625d400384ff09e2249c4b38dab034a257a003c00511f625d2001c019020a045c0018025000e048c14184ef023e1df40804007804a00640828101000a001c0128019022e041406d801520b2053c007828d01be16cc14a80e90722084a003c025003204140808019020a009408b8015000a08ac0ef833f04960924397848d051a04b482c814f052a03a456091f102e2158c1918387000e3f941d38441005a3054157402d8362076429187330e6a3a241d29188804b001401280190006036c08b810520b200ec258802c8077001400a801901b6037c0829059192a053a016cc0b029d00960028019002a037c06d9059000600740828025001e001406f802d022e12b40968a83049a1f0a016c005045a08bc08b84b1025a1a0c2e9802106020952012c10501be16cc86c8193029d001e5a181fc8007001400c80db002a037c2d98117020a4164003812302421844012803b00063b442488493092a047c1dd9009005900ee2c480ad09a9000e00280df0c2216cc096813b0dc6100c0208499092e013c542818d000601440ca803b0a96187a028c3011f51013e00286e3027604b42018041092a124c08f83bb092202d407482b71c4d010630885b318c6108c2ea84bb0a961a0c0578365150a063402840258c2216cc01282490bb5009608b872f09761844128824f19b1001e002800f0032045c082812d20b2001c05585890a8602b400dc0290509001e00280150032037c08b810501b641642018007051a009400d84910926125408f85030eea0eec0a680750146389c1e683d101d2035c00b8291166e0d1c099401b800a16cc082812d003a0c24002800f025a045c05283e7020a1b8c00d84bb097214fc020821123a60032020c1fd005b03a414a814e803700142d9812d027602dc05a80af04a6186486c880d106a20dc2598021003631941519169034608640de402581be00740028249045e08b42d98117025a176c012806b00410096002872f0496485c09640078032005406f80db022e001c00ec613029d001e002840303e2037c08280db025a416400e8025005a05ec020800705fe065412b4041800a108c0964007800a04b40278495077647c467d80e90a7e02d4003803b8932008425b402d800a0414096805b000a04b42d98b3d020a010409d803b0422019c24c84970c3e00b40014067801e309a020c00f00d900ee002800f07ce16cc096813b06da019c59e8619101a18c409c817701d202d457380e703260102012c00520b2036c082801d025a1cbc116822f007605ec0bb80e9016a12ec90b8021004a0bfc12a403b800a041406d812d0076016e34182ff032a359a01dc00501b641640828403003a001482c80db020a00ec099812d18ca14fc2a1804680770014007822f045a1cbc096817701d202d425d806d0041007600280df025a047c249803b02f6007402d84230dae1a0c027c05b0dae013c3dc802c80b702bc62287bb1f51013e36b80210f6e12d200ec005025a04ec116822f00b60eac0b5801d009e01ae34186d6803b0ecc1d5861f003a218a01dc00f023e124c20181f101be16cc729808f00ce084c249813b045a08bc34a803b09960eac65d80c880cf003c0fb405b892632ec07481fd0a7e3352028c0510c1220fc336847b07520f0c1f64019800a00644df8015138227244b2805b00ce272c2c4808d1731019e002860f118e272202dc20b12c90066002800f01e6005482c80190156162424a8cc100b61cc407d822b0052260a02dc0150032016c03382831ee609aa033c0fb041603ec079815880b700547e780050032162402d808d0156150c07d90591842019c03581491ee6003c627892880d7003c00284ed0b12023424680ab033e29543fd8305158220e402e8a4a80cf032c07d405b800a00642c480fb002a41644fe8a050c1e016c0338149131a08ac07f895a80cf)))) (q (q (ReplayFast.packedGroup 6 0xf20b2c00302e2059405d84330bf105d60018011051a05cc27881fd000a05c45a585610a223b4c05880f30cca01140b5900b0882376c1df82770dfa400a0b9c1fd02e22d2c769813f0f0a005c02988a682df07f429f817116961584008874101e61fb46588005051a05c47698665008a05ac2208f2b0d3e400a0b5c003000a08d4800898702ca0d6c48180bb1c62248c137416980220a34093814781e202740cf814682bb000c093805f046a087c110811d03a6018c147804b06fe005c1cb868d0585051e7e78092824f000c05881711da604742d583a103a640041108668823b0f04224409d80220a3401680f10fda027408a828302b90456001802d0086140c0c0923b14ee0454002844b200205941fa81ca822b000c2818181247600b40218a770eea33ec0e3829f12062cdc4c383b504b903c64ae82a11281027601681ab05061fb40ae40938e8221d2034c147080a049c56740158e8235a2008c01500d20274078805100220404036811d011e13e403b81a28023027400a80f100a200440498271033103c6008809d00d203c4138810081e302743ad80108127016c27a809281df05c404580f1015204e204ec015013a013c0838aaf00750276034801501f600440858174812701dc313804e80d301dc00a8069033a01b2034c01500d2016c01d807710b501a600a80110c6e022c6338051013a061a01cc6a1192500be141803904d500ae0b48002802b005401587410bd622643fd80ee802b0454046802b005e00543fc89b313de27141d88092805f01a401587410bd64054017826a82d30a941a5808706e6348206bc54901ad01ce00182a5046a105c1bd8773159a3a2c5e083f3078a01ca0acc003054a08d43b88287159a13ac1a48b66822b00440158741022a2d4489e801b803603ea0abc9cb08363ca44ed41158b1201a60158069002b00ac00a40e58006090458781ad160a02e48b640698fda0392026c003054a08d4034827b01f100ae01582b9005601340c48898809b0044138804c80d3000c15282350ee609ec481832d00d23a2c1018bc1035a027e00b837b006e055c04f40d98ee608fa026c02b01f60ae444c402b802200ac0cc804c80f33d6c4be404d800600ac0718011009a000c008802b046a1dcc071848d0c6e106428882a702ee105c03c81671166033c66680f50b4e02e429f83cf170e02340ac402b802209c401540d18c6e1b0c3ab8ced01a2087c1108063002e1134204404b82d20f14147402b8022042c012819f00561fb4025402b804a042c01540739d123622026c05915f100ce0018637046a0a9420b87730b8a2e1c18b8177079e00dc1964025800608d420c803280230044012808f01b201b4035861500ee05840454025804a0364008806b023a0404039401181b21d0408a8189032605bc06c811503121d040b58011022a03644fc861d009905be06c8115031210840be8024822b04543fc80d902de2d0430a82d3088a24da08ac0d902de1d044fc830d022900e60b8857d0a0e00e43758b1d088d05be012811d8062000a026c04d133d0366012811d00d6036401d819b011e05bc02d807708b105be01d817302dd066e08e806b004a013c7b98107174505f60dd800282df067c03b8cca82d724944a589470ff6200a08ec741004a162404680d902d605bc307811d21a626120b7c589011a1d044c189990ff617720b5c02501b21d040b5816f02e60a0c80a41738afa05f20b7c741033e40520b5c02501b21d0489e90150ff63dcc182414d92f244544be40d98006022401240d785e600f2051cbad1609020e4e084ff126d01ce041806c80ab01ec1e080550585017e00182a500be05bc1d689870856240a016c00316621df2012c025009e01ac307802d00ee066a012c0250fda27d44ff860f005a276c03b80d8804b00b401289cf18ce26fa012c02d004a05ca016c00300ee00b4035804f0116183c03980e301f60a940c68161011d01d600181ab054a05aa039c02d0351011e03a8047075a293a016c02d01c601ca03ac3790eea140c0a68075014639f41e883cd20d2035a016cfcf005a3f3c0d888c713fd06c60018fcf054a01dc01280fb0fda063424f89ca8357000c1bc87750a06053491d807482d70d3c0b541a980ee01ac736804e834f0dec01f41a58c5e00ea007c00f022d0656798811681ab065406a81f2834700ec317901480bb0cec02e419d90f600ea0cdc1072029065e1bc83bb201100fe01f8247002d06562b7833b1665064e30d913c83230bcc2a4920e831b0e443be417d891a06d41e9817c82ef1b0c0bb418b86a621aa0c3c48d0a060f5481a41858c3a249206ccc0d1395031603d857f029a0364062418182d212340bec57f0a0616b20bdc0e318a905e630e803a82ef1dcc81040e581ca272a0bac05b01162a7c01d4173831627420b6c53f02d71dd41bc83bb048e1014293838109d6036446580d680bb15ac599400f801e1932002c00500b905960028412812b003c04a400d801e00320b1c0050d39057600286ee82b7003c0e64159801e2952022c00500890556007836c82a7003c2c04151800a19fa0a4c005052505060028b8a827300140d4412d800a4612094c00502d9047600282f6823300148fd410f800a0b52083c00505c1041600782128207003c1b54013800a004a080c005040d03fe00283fe81f7) (q (ReplayFast.packedGroup 6 0x36c08b84950a86017408a802d001207ac08b402b8056002c018803d00ba23dc093817f21fe0202015c01f0012077c08b80df01b616cc03b840303e20174093802b026202b415f814f0c2600ec08f819f092602542b7856d178a17942fa8233020900ee00480db022e06ac07e402b80ba049c052805f0162293c03a804b02ba027200fc0090275004604d800980a2004400481a500d90026015800900ca007c008c02b00a2002415c806500a200ac00882dd0fda016401d814515f100ae004802900a200ac0bc806a805700ec0718011028a2be4028802b0022018427f818480a300240148051003f0044047808b0076007a028c0110e82014444c80110076051201fc07b007a3f4416c810d23cd00ee0048031002209cc04b401f8132038c401400b801600ec00f40198b8a006401e8071016a00fc27481d300c6081200fc03d003e180c005407180620dec0eb8071104e0f943a6820480fb017402d4067822218dc7e6839f22ae0f3c08940618022020a028c7ed139625040788160806f00c483d8923012500661a081d50145004600c82b900a2004400c8101190a00dc008801902020182028c037002200640808067084100de0cb85070032002401e802f006e1dd403e8e6901a602bc0c58d6d06aa2c1407b829f0152138c1ed810f00a213ec09c4019801200a400c400386b6000a05ac31f000502c61a78002815f082400140a58162000a051c7670005025e30b8002810f021c001409390aa000a048c32d00050226120800280b3016400140819f3e000a03ecb0f000501ee760800280f33bc4001405d854a000a02ac0bb0005013e11a8002808b09bc001403d846e000a01dc30b000500c61818002805f0a9c001402b929618744e0400b83a6002a00cc01101c600ac027803b003100ae018801101c600bc00880e30bd635b40158a1700061dcc15384ed04d602f458780d3041200f2015c003054e17ac004823701e600ac28383690eea39a4069820903160cbc14f84e30a4e29b450b8d3714f60b5c35582de807b06b45b38e38806300440718009006200dc015cfcf002200ac50b403780060a9c11b8b0f0eea39a4069818b014500ae03b80af1795002e00182370015001e33280070119002e00f802b001500c600186370ee610640bb8353116500be4fa89b9180e272a005c37b001600fc1be86f08057000c00f81d700e21734760868906550046001812500130044015814500560024055801100ee00ec01780670a86040a017c011005600ec03b8009015603cc2c4804500ce3dcc7ed80af005e17ac0a68a170ff60acc43789990b6a00c2017c011005600247b98fdb0156019c2c48045007601dc0798199005e3f3c66087fb0566053443780318a86125406b803d016e0bc41198231057a0744290402f80060044015806700121dbc11a828d02fa3f6c642860b1f9e02440bb831706ba0e4a015c0030012004401880a5005617ac044802f00a900ae0018009002200c41a580a500860a34044802b06e60dd415c8055018e0e143fc900101c2121c276819f24761032018c00300620022017c7f9005e285a009c003046a00da004c0030022004c1ec8145001201740e180110012004c15c80fb0101019e21c899280bb00ec0a8829d07d1004e001800901f6004415c801301e2019c02c8a1680ab24ec15089568027002415c80fb005a33c40168009057203ec02e8012809b01341cd806302c6046402a827480bb002415c80fb00ba285a031c6cb073628d202ec00300f60044146823501f200b4135848100f200242c284ed08a601f40b8807701f603cc049806310ee0172031c4f10999017603b81911d7e01740f98631137e00d40314093823a169c29f815b19621994026407b801201ec016812880f7043c15c80fb1909019e05288e705420fa2031ca45196206442a3861880a305044dc4015800605c44c3806307c202ec2fc4009802200540048051028a02bc01d874107b2038c07980b50006106411a8773051a18dc288831702ee105c1c98167019e0cbc07a80b9079e2e242ff40518006005411a800900220a340a280379cd208245878be7199a06b46b180d30ee62b4c072401580ee0024008828d00b6005403380f113960094093810902ad0056001800900220a3402d805101b2016402180a50fda0054011c0030ee600cc068807b06920cb44c38037076a0f3c011405180120044146805b004a049c1358d6d0bd6024c0288c69018603ba02dc003046a063402d86c107b615ec5ea8d63012e056205ac5eb216d016e0018235025500562f580fe801300240718011051a051402d80af002a00ea057cfdb09e210e4182405b800608d408d87750412090406985071916099c14f835f029643d427284e30176039c06283f9016a072201dc099053a00ea004c0110012016c052c08f054200ea04ece7d149e1c3a04ac4c911d630e4052405b801201ac008828d012a016c033802d024e1044028409580060374033806b01e600ec0278b3123e207f40938051020e04b42b0853f153a02546349169019204f405740098022051c0b4809d00120592049c26b012505961358c9d0e82055c13587410fda29e446d400982d202740b8874100220a340798b4b03fa158429f816f13fe263c4ae89db13ea272c278827f02ea0594217818105e6025400441818e82) (ReplayFast.packedGroup 5 0x2240508012800b002400a800502450056008805d009e000431b8025082e010c011400d8a8601dc020400580120034098800501b6007408b400d8022002408b80030a86125403b8001006635b40908e97097a13b402c80a9102d00160088009000202b401981210246045c001854300ee0014005c11f09de2fba002c07d0001000e004814f00160dc400480ab0806005409980e30006047c0ed811702a6002c09880db000a00e4008801f05f601bc38d8608800b0024008801f065e02ac20180150266038c0008117001600140ef80ad0262036c03b82fb001a056c38d86a705c614fc22983431fa210944918067035e005a005c009002200540998003000202ac07180db001603040ef80210cca4862010c0010d6e009a00ecde5029d000e00480010216048c0a780db022e000c000837907761dc42e286b700d20e0409a401580220024000805d00be016c052812701b205740a78043027e02740118370800b0024008830701b500060048011000200140998589015a00a40ef82e9001900163c0800180120054002800101be07c4004811f0806038c438800900ee036c20180e30266004417d86b30d6a0084020804905fa0072010c011003e15242a386190012047c2b28338803b0024008801f023e00d40a98630800b002406f84030002038c00a8133000a002c098811f02a6032c00e8bd90c6100760048011022e01dc00e815b0022007c2a5854d0c310076008800902660bec06d401580120004071813301be036c03b8403002a053c08b801f002216cc3098543167a45a4643802100220bf4024401580121304002800101c604cc06f80db0b66100c005801502620cdc19a8d990ae200740aa40158012037c00583ea800b0024002814f00ee000400a80da8043015c3044015822e0024071813303be05240048011003e037c30985b308062cf408f9169190e153430c80150ade15b431840158012100c0f88e8e800b002400880770002005409981df000a011c08b840307722b5c332816c802b004400481170266077c174817a800b0024008840303e2079a000c0370001000e09b81308003002401580df0806077c08b814f005a047c2b288d30246005400180090806047c2b280df01b6045c24a85b300ee07c4074819f04fe32dc1e59169016e08c4000400380ba1234560817323e2001400140158012004406f80db0c26045c03b81f1026202b40af82330462321c5b880d70041000e02e804f000639f435d86f9157a033c1a480150e660a042208c0f0cc1000e02e804f0076293c191805300aa240c001804508d21d8201dc05d02e23b4c0b58441200500b601580090022))) (q (q (ReplayFast.packedGroup 4 0x1dc0058001000a0024008800301b619dc00d8403032a00140048007003204cc0068227000a1b2c1cd8a7b001d00360008009000600440a782170572036c006869f1a9d0036002803f074200f42e28697028607540d34007800a000400480110006100c06d86770036045c79880050002000c0048011022e036c00380cd03be100c33b80770036005405f853f001a000400285c5009e0174026890301f201ca00ac0050b8a1dc41bc804f0e7d001e0008003001200440028403022e036c33b801b000e3cc400a4007800600240038010802b004c00080050b8a013c3b9805d009a240c07c80911d1603645e0809e80270214002400f800a17140318274801b471c09940078266001c06d400580020024008800301d602ac06d867700ee0014080800e800f0f1c0ef400580020024002800d030602cc003808703420982006c07f0009002e00780aa800f3884002c001001203aa001c001001204ba000c0110012045c001854300ee002c09181210002047c2778e96800300440048003000a001c08b854300ee00043ad840301c632c2005c007000a000c000800b0332038a005c0110012003408b40078022002400281170006150c03b8001015a03b4003812302420054009800a802b002400881170006150c03b800100b23a5a009c009005e) (ReplayFast.packedGroup 2 0x17400681d9035a0cfc03c803120f623dc0ee892302260e0c76d8044801b0024000800b0022003420180fb0329003600481df022e003400080090006004400f840301f6047c0ed80d4801b00240018007022e036c00980a6800f001c00481308017001c0468010800f000400280090006004406d86770036)) (q (ReplayFast.packedGroup 1 0x402001c0070022000c004800d00ee2df408b400d8156002e00480070006002c09980db031e100a005c00100160044004840301f6065400280010ee6) (ReplayFast.packedGroup 0 0x2800104e2002a000c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477971 : (runProg 6 (evenMask 217) (s2477971,get4 s2477971 0) p2477971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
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
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  intro h84 h91 h106 h112 h114 h122 h125 h128 h181
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u166 := (R Z3671 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2477971 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3317,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1146 71),Z4158,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1841,Z2642⟩,⟨⟨Z315,Z3922,Z315,Z315⟩,(R u91 Z1369 91),(R u112 Z2042 112),Z2770⟩,⟨⟨Z596,Z3995,Z596,Z596⟩,Z1500,Z2243,Z2897⟩,⟨⟨(R u65 Z834 65),Z4081,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1630,(R u112 Z2416 112),Z3070⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3386,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1204,Z1890,Z2658⟩,⟨⟨(R u65 Z409 65),Z3941,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1395,(R u121 Z2102 121),Z2807⟩,⟨⟨(R u70 Z661 70),Z4013,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1526,(R Z2301 u173 173),(R u57 Z2920 57)⟩,⟨⟨Z898,Z4099,Z898,Z898⟩,(R u65 Z1684 65),(R u112 Z2474 112),(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z164,Z3746,Z164,Z164⟩,(R u121 (R u91 Z1258 91) 121),(R u70 Z1940 70),(R (R Z2696 u84 84) u114 114)⟩,⟨⟨(R Z473 u106 106),Z3959,(R Z473 u106 106),(R Z473 u106 106)⟩,(R Z1452 u157 157),Z2170,Z2838⟩,⟨⟨(R u7 Z701 7),Z4031,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1562,Z2334,(R u57 Z2947 57)⟩,⟨⟨(R Z976 u148 148),(R Z4117 u106 106),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1748,(R u57 Z2505 57),(R Z3181 u190 190)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3903,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1296,(R u71 Z1991 71),(R Z2751 u125 125)⟩,⟨⟨Z532,Z3977,Z532,Z532⟩,(R Z1480 u125 125),Z2217,Z2858⟩,⟨⟨Z751,Z4050,Z751,Z751⟩,Z1587,Z2382,(R u57 Z3013 57)⟩,⟨⟨(R u70 Z1091 70),Z4135,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1796,Z2594,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1153 71),Z4162,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1848,Z2646⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3928,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u91 Z1373 91),Z2049,Z2782⟩,⟨⟨Z609,(R Z4001 u114 114),Z609,Z609⟩,Z1511,Z2257,(R Z2906 u128 128)⟩,⟨⟨Z847,Z4086,Z847,Z847⟩,(R Z1637 u128 128),Z2422,(R Z3075 u188 188)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3443,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1216,(R Z1901 u69 69),Z2662⟩,⟨⟨Z421,(R Z3945 u84 84),Z421,Z421⟩,(R u91 Z1405 91),(R u121 Z2109 121),Z2815⟩,⟨⟨(R u70 Z670 70),Z4018,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1531,Z2309,(R u57 Z2925 57)⟩,⟨⟨(R u91 Z935 91),Z4103,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1696,(R (R u112 Z2484 112) u128 128),(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3823,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1271,(R u70 Z1947 70),Z2703⟩,⟨⟨(R Z495 u27 27),(R Z3965 u114 114),(R Z495 u27 27),(R Z495 u27 27)⟩,Z1456,(R Z2193 u171 171),Z2843⟩,⟨⟨(R u71 Z717 71),(R Z4036 u84 84),(R u71 Z717 71),(R u71 Z717 71)⟩,(R u91 Z1566 91),Z2339,(R u57 Z2951 57)⟩,⟨⟨Z1032,(R Z4121 u106 106),Z1032,Z1032⟩,Z1760,(R u121 Z2529 121),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3907,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1318 u122 122),(R u71 Z1999 71),Z2755⟩,⟨⟨Z554,(R Z3981 u84 84),Z554,Z554⟩,Z1485,Z2221,(R Z2880 u184 184)⟩,⟨⟨(R u112 Z775 112),Z4054,(R u112 Z775 112),(R u112 Z775 112)⟩,(R Z1610 u160 160),Z2396,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u70 Z1099 70),Z4139,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1800,(R Z2618 u179 179),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3373,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1163,Z4166,Z1163,Z1163⟩,Z1860,Z2650⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3932,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1387,Z2064,Z2793⟩,⟨⟨Z622,Z4005,Z622,Z622⟩,Z1516,(R u112 Z2267 112),(R Z2910 u128 128)⟩,⟨⟨Z858,Z4090,Z858,Z858⟩,(R u1 Z1650 1),Z2434,Z3086⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3519,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1234 57),(R u6 Z1918 6),Z2666⟩,⟨⟨Z433,Z3951,Z433,Z433⟩,Z1413,Z2132,Z2821⟩,⟨⟨(R u70 Z677 70),Z4022,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1536,Z2317,(R (R u57 Z2929 57) u185 185)⟩,⟨⟨(R Z947 u84 84),Z4108,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1707,Z2488,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3895,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1277,Z1952,Z2730⟩,⟨⟨Z507,Z3969,Z507,Z507⟩,Z1462,Z2198,Z2847⟩,⟨⟨(R u71 Z726 71),(R (R Z4041 u84 84) u114 114),(R u71 Z726 71),(R u71 Z726 71)⟩,(R u91 Z1571 91),(R u112 Z2357 112),(R u57 Z2955 57)⟩,⟨⟨Z1041,Z4126,Z1041,Z1041⟩,Z1777,Z2557,Z3211⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3914,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u91 Z1349 91),(R u71 Z2004 71),Z2760⟩,⟨⟨Z574,Z3987,Z574,Z574⟩,Z1490,Z2226,(R Z2884 u184 184)⟩,⟨⟨(R u112 Z784 112),Z4059,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1615,(R Z2404 u48 48),(R u121 Z3039 121)⟩,⟨⟨Z1105,(R Z4150 u114 114),Z1105,Z1105⟩,(R Z1824 u164 164),Z2625,Z3268⟩⟩⟩,⟨⟨⟨⟨Z35,Z3380,Z35,Z35⟩,Z1187,Z1881,Z2654⟩,⟨⟨(R u65 Z399 65),Z3936,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1391,(R u57 Z2074 57),(R Z2802 u114 114)⟩,⟨⟨(R Z630 u69 69),Z4009,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1520,Z2276,(R u57 Z2916 57)⟩,⟨⟨(R Z892 u84 84),(R Z4095 u114 114),(R Z892 u84 84),(R Z892 u84 84)⟩,(R u65 Z1676 65),(R u112 Z2466 112),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3610,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u121 Z1251 121),(R u6 Z1925 6),Z2681⟩,⟨⟨Z450,Z3955,Z450,Z450⟩,(R Z1427 u84 84),(R Z2140 u170 170),Z2834⟩,⟨⟨(R u7 Z694 7),Z4027,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1549,(R Z2326 u125 125),(R u121 Z2942 121)⟩,⟨⟨(R Z972 u148 148),Z4112,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R Z1743 u106 106) u114 114),(R u57 Z2497 57),Z3173⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3899,(R u70 Z274 70),(R u70 Z274 70)⟩,(R Z1292 u154 154),(R u7 Z1968 7),Z2745⟩,⟨⟨(R u91 Z519 91),Z3973,(R u91 Z519 91),(R u91 Z519 91)⟩,(R Z1476 u125 125),Z2207,Z2854⟩,⟨⟨(R u71 Z732 71),(R Z4045 u84 84),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1576,Z2365,(R u57 Z3001 57)⟩,⟨⟨(R Z1051 u69 69),Z4130,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1786,(R Z2564 u178 178),(R Z3234 u191 191)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3918 u106 106),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u91 Z1354 91),(R Z2033 u48 48),Z2765⟩,⟨⟨Z578,Z3991,Z578,Z578⟩,Z1494,Z2233,Z2889⟩,⟨⟨(R u65 Z824 65),Z4077,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1621,(R u112 Z2412 112),Z3057⟩,⟨⟨(R u7 Z1130 7),Z4154,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1832,Z2636,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3318,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u71 Z1148 71),Z4159,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1842,Z2643⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3925 u114 114),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u91 Z1370 91),Z2043,Z2771⟩,⟨⟨Z599,Z3996,Z599,Z599⟩,Z1508,(R u112 Z2254 112),Z2898⟩,⟨⟨(R u65 Z837 65),(R Z4083 u114 114),(R u65 Z837 65),(R u65 Z837 65)⟩,Z1634,(R u112 Z2418 112),Z3071⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3390,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1210 u84 84),Z1892,Z2659⟩,⟨⟨(R u65 Z411 65),Z3942,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1400 u27 27),(R u121 Z2104 121),Z2808⟩,⟨⟨(R u70 Z664 70),Z4014,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1528,Z2304,(R u57 Z2921 57)⟩,⟨⟨Z902,Z4100,Z902,Z902⟩,(R u65 Z1685 65),(R u112 Z2476 112),(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3756,(R Z188 u84 84),(R Z188 u84 84)⟩,(R u121 Z1260 121),(R u70 Z1941 70),(R (R Z2697 u84 84) u114 114)⟩,⟨⟨Z474,Z3960,Z474,Z474⟩,(R Z1453 u157 157),Z2175,Z2839⟩,⟨⟨(R u7 Z703 7),(R Z4032 u84 84),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1563,Z2335,(R u57 Z2948 57)⟩,⟨⟨(R Z977 u148 148),(R Z4118 u106 106),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1749,(R u57 Z2506 57),(R Z3183 u190 190)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3904,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1306,(R u71 Z1993 71),(R Z2752 u125 125)⟩,⟨⟨Z537,Z3978,Z537,Z537⟩,Z1481,Z2218,Z2859⟩,⟨⟨(R Z763 u48 48),Z4051,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1588,Z2393,(R u121 Z3026 121)⟩,⟨⟨(R u70 Z1093 70),Z4136,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1797,Z2613,(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z1155 71),Z4163,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1849,Z2647⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3929,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u91 Z1374 91),(R u112 Z2051 112),Z2783⟩,⟨⟨Z612,(R Z4002 u114 114),Z612,Z612⟩,Z1512,Z2258,(R Z2907 u128 128)⟩,⟨⟨Z849,Z4087,Z849,Z849⟩,(R Z1638 u128 128),Z2424,(R Z3076 u188 188)⟩⟩,⟨⟨⟨Z88,Z3446,Z88,Z88⟩,(R u57 Z1223 57),(R Z1902 u69 69),Z2663⟩,⟨⟨Z424,(R Z3946 u84 84),Z424,Z424⟩,(R u91 Z1407 91),(R Z2112 u106 106),Z2817⟩,⟨⟨(R u70 Z673 70),Z4019,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1532,Z2311,(R u57 Z2926 57)⟩,⟨⟨Z937,Z4104,Z937,Z937⟩,Z1701,(R (R u112 Z2485 112) u128 128),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3854,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1272,(R u70 Z1949 70),Z2707⟩,⟨⟨(R Z500 u27 27),(R Z3966 u114 114),(R Z500 u27 27),(R Z500 u27 27)⟩,Z1457,(R Z2194 u171 171),Z2844⟩,⟨⟨(R u71 Z720 71),(R (R Z4037 u84 84) u106 106),(R u71 Z720 71),(R u71 Z720 71)⟩,(R u91 Z1567 91),Z2346,(R u57 Z2952 57)⟩,⟨⟨Z1034,(R Z4122 u106 106),Z1034,Z1034⟩,Z1763,(R u121 Z2531 121),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3908,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1319 u122 122),(R u71 Z2000 71),Z2756⟩,⟨⟨Z556,(R Z3982 u84 84),Z556,Z556⟩,Z1486,Z2222,(R Z2881 u184 184)⟩,⟨⟨Z777,(R Z4056 u114 114),Z777,Z777⟩,(R Z1612 u160 160),Z2398,(R u121 Z3036 121)⟩,⟨⟨(R u70 Z1100 70),(R Z4147 u114 114),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1802,(R Z2619 u179 179),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3375,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1168,Z4167,Z1168,Z1168⟩,Z1869,Z2651⟩,⟨⟨(R u1 Z373 1),Z3933,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1388,(R u57 Z2067 57),Z2794⟩,⟨⟨Z625,Z4006,Z625,Z625⟩,Z1517,(R u112 Z2268 112),(R Z2911 u128 128)⟩,⟨⟨Z860,(R Z4091 u106 106),Z860,Z860⟩,(R u65 Z1670 65),(R u112 Z2462 112),Z3098⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3524,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1235 57),(R u6 Z1921 6),Z2667⟩,⟨⟨Z434,Z3952,Z434,Z434⟩,Z1414,Z2135,Z2823⟩,⟨⟨(R u70 Z679 70),Z4023,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1538,Z2320,(R u121 Z2936 121)⟩,⟨⟨Z953,Z4109,Z953,Z953⟩,Z1710,(R u57 Z2490 57),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3896,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1283,Z1958,Z2736⟩,⟨⟨(R u91 Z510 91),Z3970,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1466,Z2200,Z2849⟩,⟨⟨(R u71 Z727 71),(R Z4042 u84 84),(R u71 Z727 71),(R u71 Z727 71)⟩,(R u91 Z1572 91),(R u112 Z2358 112),(R u57 Z2956 57)⟩,⟨⟨Z1043,Z4127,Z1043,Z1043⟩,Z1778,Z2560,Z3219⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3915,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u91 Z1350 91),Z2005,Z2761⟩,⟨⟨Z575,Z3988,Z575,Z575⟩,Z1491,Z2227,(R Z2885 u184 184)⟩,⟨⟨Z786,Z4060,Z786,Z786⟩,Z1616,(R u112 Z2409 112),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u7 Z1116 7),(R Z4151 u114 114),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1825 u164 164),Z2626,Z3269⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3382,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1191,Z1883,Z2655⟩,⟨⟨(R u65 Z402 65),Z3937,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1392,(R u57 Z2076 57),(R Z2804 u114 114)⟩,⟨⟨Z633,Z4010,Z633,Z633⟩,Z1522,Z2280,(R u57 Z2917 57)⟩,⟨⟨(R (R Z894 u84 84) u114 114),Z4096,(R (R Z894 u84 84) u114 114),(R (R Z894 u84 84) u114 114)⟩,(R u65 Z1679 65),(R u112 Z2468 112),(R Z3102 u122 122)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3613,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1252 121),(R Z1926 u166 166),Z2690⟩,⟨⟨Z459,Z3956,Z459,Z459⟩,Z1428,(R Z2141 u170 170),Z2835⟩,⟨⟨(R u7 Z695 7),Z4028,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1550,(R Z2327 u125 125),(R u121 Z2943 121)⟩,⟨⟨(R Z973 u148 148),(R Z4113 u106 106),(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1744 u106 106) u114 114),(R u57 Z2499 57),Z3174⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3900,(R u70 Z275 70),(R u70 Z275 70)⟩,(R Z1293 u154 154),(R u7 Z1976 7),(R Z2747 u125 125)⟩,⟨⟨Z522,Z3974,Z522,Z522⟩,(R Z1477 u125 125),Z2209,Z2855⟩,⟨⟨Z735,(R Z4046 u84 84),Z735,Z735⟩,(R u91 Z1578 91),(R u112 Z2369 112),(R u57 Z3002 57)⟩,⟨⟨(R Z1053 u69 69),Z4131,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1789,(R Z2565 u178 178),(R Z3235 u191 191)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3919,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u91 Z1356 91),(R Z2035 u48 48),Z2766⟩,⟨⟨Z579,Z3992,Z579,Z579⟩,Z1496,Z2237,Z2891⟩,⟨⟨(R u65 Z828 65),Z4078,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1624,(R u112 Z2413 112),Z3058⟩,⟨⟨(R u71 Z1139 71),Z4155,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1833,Z2638,Z3277⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3319,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1150 71),Z4160,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1846,Z2644⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3926 u114 114),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u91 Z1371 91),(R u112 Z2045 112),Z2776⟩,⟨⟨(R Z602 u5 5),Z3997,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1509,(R u112 Z2255 112),Z2901⟩,⟨⟨Z840,Z4084,Z840,Z840⟩,(R Z1635 u128 128),Z2419,(R Z3073 u188 188)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3422,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1212 u84 84),Z1895,Z2660⟩,⟨⟨(R u65 Z412 65),Z3943,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u91 Z1402 91),(R u121 Z2106 121),Z2811⟩,⟨⟨(R u70 Z667 70),(R Z4015 u84 84),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1529,Z2306,(R u57 Z2922 57)⟩,⟨⟨Z905,Z4101,Z905,Z905⟩,Z1687,(R (R u112 Z2482 112) u128 128),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3757,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u121 Z1261 121),(R u70 Z1944 70),(R (R Z2699 u84 84) u114 114)⟩,⟨⟨Z478,Z3961,Z478,Z478⟩,(R Z1454 u157 157),Z2190,Z2840⟩,⟨⟨(R u7 Z706 7),(R Z4034 u84 84),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1564,Z2336,(R u57 Z2949 57)⟩,⟨⟨Z1019,(R Z4119 u106 106),Z1019,Z1019⟩,Z1752,(R u121 Z2525 121),Z3204⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3905 u84 84),(R u7 Z285 7),(R u7 Z285 7)⟩,Z1312,(R u71 Z1994 71),Z2753⟩,⟨⟨(R Z551 u140 140),Z3979,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1482,Z2219,Z2862⟩,⟨⟨(R u112 Z769 112),(R Z4052 u106 106),(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1608 u160 160),Z2394,(R u121 Z3027 121)⟩,⟨⟨(R u70 Z1095 70),Z4137,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1798,(R Z2615 u179 179),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1156 71),Z4164,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1850,Z2648⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3930,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1375,(R u112 Z2054 112),Z2787⟩,⟨⟨Z616,Z4003,Z616,Z616⟩,Z1513,Z2259,Z2908⟩,⟨⟨Z854,Z4088,Z854,Z854⟩,(R Z1639 u128 128),Z2425,(R Z3077 u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3469,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 Z1225 57),(R Z1903 u69 69),Z2664⟩,⟨⟨Z425,Z3947,Z425,Z425⟩,(R u91 Z1408 91),Z2128,Z2819⟩,⟨⟨(R u70 Z674 70),Z4020,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1533,Z2313,(R u57 Z2927 57)⟩,⟨⟨(R u91 Z939 91),(R Z4106 u114 114),(R u91 Z939 91),(R u91 Z939 91)⟩,Z1704,(R (R u112 Z2486 112) u128 128),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3866,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1274,(R u70 Z1950 70),Z2727⟩,⟨⟨(R u91 Z503 91),Z3967,(R u91 Z503 91),(R u91 Z503 91)⟩,Z1459,(R Z2196 u171 171),Z2845⟩,⟨⟨(R u71 Z721 71),(R Z4038 u84 84),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1569,Z2348,(R u57 Z2953 57)⟩,⟨⟨Z1035,Z4123,Z1035,Z1035⟩,Z1774,(R u121 Z2532 121),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3912,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1320 u122 122),(R u71 Z2002 71),Z2758⟩,⟨⟨Z557,Z3983,Z557,Z557⟩,Z1487,Z2223,(R Z2882 u184 184)⟩,⟨⟨(R u112 Z778 112),Z4057,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1613 u160 160),Z2399,(R u121 Z3037 121)⟩,⟨⟨(R u70 Z1102 70),(R Z4148 u114 114),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1820 u164 164),Z2623,Z3265⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3376,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1176,Z1879,Z2652⟩,⟨⟨(R u1 Z379 1),Z3934,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1389,(R u57 Z2070 57),(R Z2800 u114 114)⟩,⟨⟨(R Z627 u69 69),Z4007,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1518,Z2269,(R u57 Z2914 57)⟩,⟨⟨Z863,Z4092,Z863,Z863⟩,(R u65 Z1673 65),(R u112 Z2463 112),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3546,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u121 (R u91 Z1246 91) 121),(R u6 Z1923 6),Z2678⟩,⟨⟨Z437,Z3953,Z437,Z437⟩,Z1417,(R Z2138 u170 170),Z2824⟩,⟨⟨Z686,(R Z4025 u114 114),Z686,Z686⟩,Z1543,(R Z2323 u125 125),(R u121 Z2937 121)⟩,⟨⟨Z960,Z4110,Z960,Z960⟩,Z1720,(R u57 Z2493 57),Z3158⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3897,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1290 u154 154),(R u7 Z1965 7),Z2738⟩,⟨⟨(R u91 Z512 91),Z3971,(R u91 Z512 91),(R u91 Z512 91)⟩,Z1468,Z2201,Z2850⟩,⟨⟨(R u71 Z729 71),(R Z4043 u84 84),(R u71 Z729 71),(R u71 Z729 71)⟩,(R u91 Z1573 91),(R u112 Z2359 112),Z2999⟩,⟨⟨Z1045,Z4128,Z1045,Z1045⟩,Z1780,(R Z2562 u178 178),(R Z3232 u191 191)⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3916,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u91 Z1351 91),Z2011,Z2762⟩,⟨⟨Z576,Z3989,Z576,Z576⟩,Z1492,Z2231,Z2886⟩,⟨⟨Z792,Z4061,Z792,Z792⟩,Z1618,(R u112 Z2410 112),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u7 Z1118 7),(R Z4152 u114 114),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1828,Z2627,Z3271⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3384,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1193,Z1884,Z2656⟩,⟨⟨(R u65 Z403 65),Z3938,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1393,(R u57 Z2078 57),(R Z2805 u114 114)⟩,⟨⟨(R u6 Z642 6),Z4011,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1523,(R Z2299 u173 173),(R u57 Z2918 57)⟩,⟨⟨(R (R Z895 u84 84) u114 114),Z4097,(R (R Z895 u84 84) u114 114),(R (R Z895 u84 84) u114 114)⟩,(R u65 Z1681 65),(R u112 Z2470 112),(R Z3103 u128 128)⟩⟩,⟨⟨⟨Z161,Z3689,Z161,Z161⟩,(R u121 (R u91 Z1255 91) 121),(R u70 Z1935 70),(R Z2694 u114 114)⟩,⟨⟨(R Z469 u106 106),(R Z3957 u106 106),(R Z469 u106 106),(R Z469 u106 106)⟩,Z1434,(R Z2142 u170 170),Z2836⟩,⟨⟨(R u7 Z697 7),Z4029,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1555 u27 27),(R Z2328 u125 125),(R u121 Z2944 121)⟩,⟨⟨(R Z974 u148 148),(R Z4114 u106 106),(R Z974 u148 148),(R Z974 u148 148)⟩,(R (R Z1745 u106 106) u114 114),(R u57 Z2502 57),(R Z3179 u190 190)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3901,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1294 u154 154),(R u7 Z1978 7),(R Z2748 u125 125)⟩,⟨⟨Z527,Z3975,Z527,Z527⟩,(R Z1478 u125 125),Z2211,Z2856⟩,⟨⟨Z739,(R Z4047 u84 84),Z739,Z739⟩,(R u91 Z1579 91),(R u112 Z2371 112),(R u57 Z3010 57)⟩,⟨⟨(R u70 Z1086 70),(R Z4133 u114 114),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1794,(R Z2566 u178 178),(R Z3236 u191 191)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3920,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u91 Z1360 91),Z2038,Z2767⟩,⟨⟨Z580,(R Z3993 u106 106),Z580,Z580⟩,Z1497,Z2238,Z2892⟩,⟨⟨(R u65 Z830 65),(R Z4079 u106 106),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1625,(R u112 Z2414 112),Z3059⟩,⟨⟨(R u71 Z1142 71),Z4156,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1837,Z2639,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3320,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1152 71),Z4161,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1847,Z2645⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3927,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u91 Z1372 91),(R u112 Z2048 112),Z2781⟩,⟨⟨Z607,Z3998,Z607,Z607⟩,Z1510,(R u112 Z2256 112),Z2904⟩,⟨⟨Z845,Z4085,Z845,Z845⟩,(R Z1636 u128 128),Z2420,(R Z3074 u188 188)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3427,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1215 u84 84),(R Z1900 u69 69),Z2661⟩,⟨⟨Z417,Z3944,Z417,Z417⟩,(R u91 Z1404 91),(R u121 Z2107 121),Z2814⟩,⟨⟨(R u70 Z668 70),Z4016,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1530,Z2307,(R u57 Z2923 57)⟩,⟨⟨(R Z919 u27 27),(R Z4102 u106 106),(R Z919 u27 27),(R Z919 u27 27)⟩,Z1693,(R u112 Z2483 112),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3816,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1269,(R u70 Z1946 70),Z2700⟩,⟨⟨Z481,Z3962,Z481,Z481⟩,Z1455,(R Z2191 u171 171),Z2841⟩,⟨⟨(R u71 Z714 71),(R Z4035 u84 84),(R u71 Z714 71),(R u71 Z714 71)⟩,(R u91 Z1565 91),Z2337,(R u57 Z2950 57)⟩,⟨⟨(R Z1027 u5 5),(R Z4120 u106 106),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1754,(R u121 Z2528 121),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3906 u84 84),(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1317 u122 122),(R u71 Z1997 71),Z2754⟩,⟨⟨(R Z553 u140 140),Z3980,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1484,Z2220,Z2869⟩,⟨⟨(R u112 Z772 112),Z4053,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1609 u160 160),Z2395,(R u121 Z3028 121)⟩,⟨⟨(R u70 Z1097 70),Z4138,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1799,(R Z2616 u179 179),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3372,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1158,Z4165,Z1158,Z1158⟩,Z1851,Z2649⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3931,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1386,Z2060,Z2788⟩,⟨⟨Z618,Z4004,Z618,Z618⟩,Z1514,(R u112 Z2266 112),(R Z2909 u128 128)⟩,⟨⟨Z856,Z4089,Z856,Z856⟩,Z1640,Z2427,(R Z3078 u188 188)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3501,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1226 57),Z1905,Z2665⟩,⟨⟨Z431,Z3948,Z431,Z431⟩,(R u91 Z1411 91),Z2130,Z2820⟩,⟨⟨(R u70 Z676 70),(R Z4021 u106 106),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1534,Z2315,(R u57 Z2928 57)⟩,⟨⟨(R u91 Z942 91),Z4107,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1705,(R (R u112 Z2487 112) u128 128),(R u57 Z3122 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3868,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1275,(R u70 Z1951 70),Z2729⟩,⟨⟨(R u91 Z506 91),Z3968,(R u91 Z506 91),(R u91 Z506 91)⟩,Z1460,Z2197,Z2846⟩,⟨⟨(R u71 Z723 71),(R Z4039 u84 84),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1570,(R Z2351 u48 48),(R u57 Z2954 57)⟩,⟨⟨Z1039,(R Z4125 u114 114),Z1039,Z1039⟩,Z1775,(R Z2537 u114 114),(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3913,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1321 u122 122),(R u71 Z2003 71),Z2759⟩,⟨⟨Z569,Z3984,Z569,Z569⟩,Z1488,Z2225,(R Z2883 u184 184)⟩,⟨⟨(R u112 Z781 112),Z4058,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1614,Z2401,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u70 Z1103 70),(R Z4149 u114 114),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1823 u164 164),Z2624,Z3266⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3378,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1181,Z1880,Z2653⟩,⟨⟨(R u65 Z396 65),Z3935,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1390,(R u57 Z2072 57),(R Z2801 u114 114)⟩,⟨⟨(R Z628 u69 69),Z4008,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1519,(R Z2273 u106 106),(R u57 Z2915 57)⟩,⟨⟨Z876,Z4093,Z876,Z876⟩,(R u65 Z1675 65),(R u112 Z2465 112),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3582,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u121 Z1249 121),(R u6 Z1924 6),Z2679⟩,⟨⟨Z440,Z3954,Z440,Z440⟩,Z1420,(R Z2139 u170 170),Z2833⟩,⟨⟨(R u7 Z691 7),Z4026,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1544,(R Z2325 u125 125),(R u121 Z2938 121)⟩,⟨⟨Z963,Z4111,Z963,Z963⟩,(R Z1742 u114 114),(R u57 Z2496 57),Z3172⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3898,(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1291 u154 154),(R u7 Z1967 7),Z2742⟩,⟨⟨(R u91 Z516 91),Z3972,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1471,Z2203,Z2853⟩,⟨⟨(R u71 Z730 71),(R Z4044 u84 84),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1575,Z2363,(R u57 Z3000 57)⟩,⟨⟨Z1048,Z4129,Z1048,Z1048⟩,Z1784,(R Z2563 u178 178),(R Z3233 u191 191)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3917 u106 106),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u91 Z1353 91),Z2023,Z2764⟩,⟨⟨Z577,Z3990,Z577,Z577⟩,Z1493,Z2232,Z2888⟩,⟨⟨(R u65 Z821 65),Z4062,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1619,(R u112 Z2411 112),Z3052⟩,⟨⟨(R u7 Z1127 7),Z4153,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1831,Z2632,Z3273⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3385,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1198,Z1886,Z2657⟩,⟨⟨(R u65 Z405 65),Z3940,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1394,(R u57 Z2080 57),Z2806⟩,⟨⟨(R u6 Z651 6),Z4012,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1525,(R Z2300 u173 173),(R u57 Z2919 57)⟩,⟨⟨(R (R Z897 u84 84) u114 114),Z4098,(R (R Z897 u84 84) u114 114),(R (R Z897 u84 84) u114 114)⟩,(R u65 Z1682 65),(R u112 Z2472 112),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨⟨Z163,Z3696,Z163,Z163⟩,(R u121 (R u91 Z1257 91) 121),(R u70 Z1938 70),(R (R Z2695 u84 84) u114 114)⟩,⟨⟨(R Z472 u106 106),(R Z3958 u106 106),(R Z472 u106 106),(R Z472 u106 106)⟩,(R Z1451 u157 157),(R Z2143 u170 170),Z2837⟩,⟨⟨(R u7 Z700 7),Z4030,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u91 Z1561 91),Z2329,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R Z975 u148 148),(R (R Z4116 u106 106) u114 114),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1746,(R u57 Z2503 57),(R Z3180 u190 190)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3902,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1295 u154 154),(R u71 Z1988 71),(R Z2750 u125 125)⟩,⟨⟨Z528,Z3976,Z528,Z528⟩,(R Z1479 u125 125),Z2214,Z2857⟩,⟨⟨Z745,Z4049,Z745,Z745⟩,Z1584,(R Z2380 u106 106),(R u57 Z3011 57)⟩,⟨⟨(R u70 Z1089 70),Z4134,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1795,(R Z2567 u178 178),(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3921,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u91 Z1365 91),(R u112 Z2039 112),Z2768⟩,⟨⟨Z590,(R Z3994 u106 106),Z590,Z590⟩,Z1499,Z2239,Z2895⟩,⟨⟨(R u65 Z832 65),Z4080,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1627,(R u112 Z2415 112),Z3065⟩,⟨⟨(R u71 Z1144 71),Z4157,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1839,Z2641,Z3282⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477971 ok2477971)
