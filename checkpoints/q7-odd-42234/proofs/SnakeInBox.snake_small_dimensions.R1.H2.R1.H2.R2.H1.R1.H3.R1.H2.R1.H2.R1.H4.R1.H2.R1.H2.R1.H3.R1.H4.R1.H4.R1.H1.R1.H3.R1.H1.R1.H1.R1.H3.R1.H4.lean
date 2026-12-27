import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2172568 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 14630469716) (lf 127005875298467) (lf 127005875298467)) (lf 46734412161093) (lf 131407277777063)) (node (node (lf 1302663) (lf 10201636888) (lf 1302663) (lf 1302663)) (lf 3288719399) (lf 120410282221763) (lf 132507192058031)) (node (node (lf 10330428900450345598984) (lf 1966087) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279136297) (lf 186923151433796) (lf 8523735103)) (node (node (lf 53328528793625) (lf 128654135607336) (lf 53328528793625) (lf 53328528793625)) (lf 106115691405487) (lf 52232909938719) (lf 3162391))) (node (node (node (lf 172037) (lf 3342687) (lf 172037) (lf 172037)) (node (lf 128104447402149) (lf 123159932829786) (lf 128104447402149) (lf 128104447402149)) (lf 47834057990211) (lf 66527500738601)) (node (node (lf 1204243) (lf 14362386518) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 7315628109) (lf 141303419363565)) (node (node (lf 10404368998033204142098) (lf 12885426193) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105565532897432) (lf 123709622509769) (lf 70927023808577)) (node (node (lf 7084274890716363292816) (lf 983092) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9371810785588751483038) (lf 140202699612367) (lf 3359011))) (node (node (node (lf 79790579942186610048679940) (lf 3195245) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736874783114616866) (lf 983140) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 7896134315035445444742) (lf 130307900137643)) (node (node (lf 83417800140907063963435012) (lf 17046741118) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8855234388183685070992) (lf 5302214727) (lf 9445818464107210014896)) (node (node (lf 6241394717) (lf 15704342545) (lf 6241394717) (lf 6241394717)) (lf 35738222026805) (lf 122060556427466) (lf 3195139)) (node (node (lf 29140078338083) (lf 109963645616186) (lf 29140078338083) (lf 29140078338083)) (lf 106115691421857) (lf 12987084341976450695200) (lf 3391797))) (node (node (node (lf 1417349) (lf 3187075) (lf 1417349) (lf 1417349)) (lf 7315267629) (lf 128107668906183) (lf 16175177933)) (node (node (lf 100615985504407) (lf 13422362631) (lf 100615985504407) (lf 100615985504407)) (lf 105015777091735) (lf 53331750395977) (lf 1702429935492874298)) (node (node (lf 4228128799) (lf 123155503644696) (lf 4228128799) (lf 4228128799)) (lf 864795044787617948) (lf 123709890977949) (lf 3195149)) (node (node (lf 56628003282983) (lf 12885721152) (lf 56628003282983) (lf 56628003282983)) (lf 9445602264933327044768) (lf 9445746397716005191840) (lf 3408193)))) (node (node (node (node (lf 1204357) (lf 3473749) (lf 1204357) (lf 1204357)) (node (lf 8486322024707362447494) (lf 15704342612) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 97926090784102505085681668) (lf 130857454854310)) (node (node (lf 1695903) (lf 1089588) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 129206509461699) (lf 131407411994831)) (node (node (lf 101715094462601) (lf 17046683655) (lf 101715094462601) (lf 101715094462601)) (lf 66524816023605) (lf 1761367) (lf 141304358887647)) (node (node (lf 53330676293657) (lf 12214255668) (lf 53330676293657) (lf 53330676293657)) (lf 106115691372703) (lf 123710025195735) (lf 3326231))) (node (node (node (lf 1220741) (lf 3514795) (lf 1220741) (lf 1220741)) (node (lf 128105521160357) (lf 16107913306) (lf 128105521160357) (lf 128105521160357)) (lf 98530627489893313900199942) (lf 132506789404841)) (node (node (lf 10134659219) (lf 15033475168) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 15906480331) (lf 132507192074449)) (node (node (lf 120407194837147) (lf 688145) (lf 120407194837147) (lf 120407194837147)) (lf 4228358203) (lf 123159866687688) (lf 17249067233)) (node (node (lf 1335331) (lf 109963377180726) (lf 1335331) (lf 1335331)) (lf 35738356260913) (lf 9371954918371161194702) (lf 3162407))) (node (node (node (lf 6198790635083801870468) (lf 3285391) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 129204227498147) (lf 15436021862) (lf 129204227498147) (lf 129204227498147)) (lf 1646665) (lf 1071986469458493610)) (node (node (lf 30238247673875) (lf 10200743943) (lf 30238247673875) (lf 30238247673875)) (lf 33538661720085) (lf 14027448523) (lf 9445818463007429755056)) (node (node (lf 10805813403) (lf 983057) (lf 10805813403) (lf 10805813403)) (lf 33539064504349) (lf 120960977551514) (lf 3350935)) (node (node (lf 55528894308389) (lf 123157785346106) (lf 55528894308389) (lf 55528894308389)) (lf 141300197744817) (lf 123710025212121) (lf 3359031))) (node (node (node (lf 1679533) (lf 3309947) (lf 1679533) (lf 1679533)) (lf 11879686315) (lf 128106595131529) (lf 69826438324327)) (node (node (lf 118208171532435) (lf 14362001415) (lf 118208171532435) (lf 118208171532435)) (lf 104465954168982) (lf 123709085573321) (lf 17248919773)) (node (node (lf 10805829787) (lf 10201530392) (lf 10805829787) (lf 10805829787)) (lf 35738356244511) (lf 15101304989) (lf 3326221)) (node (node (lf 56628540137507) (lf 12885884992) (lf 56628540137507) (lf 56628540137507)) (lf 5033746499) (lf 1603340847951945796) (lf 3391811)))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1335431) (lf 1335431)) (node (lf 57727112241189) (lf 119861129461846) (lf 57727112241189) (lf 57727112241189)) (lf 112163408068740) (lf 130857387475110)) (node (node (lf 139273) (lf 12483338298) (lf 139273) (lf 139273)) (lf 11879702695) (lf 1053955576194228418) (lf 140203773452495)) (node (node (lf 119309428072601) (lf 11274616849) (lf 119309428072601) (lf 119309428072601)) (lf 66524816023593) (lf 188022327394326) (lf 140754603065566)) (node (node (lf 106113677910173) (lf 688180) (lf 106113677910173) (lf 106113677910173)) (lf 105015911309487) (lf 123710025162959) (lf 3522841))) (node (node (node (lf 73735) (lf 3506533) (lf 73735) (lf 73735)) (node (lf 8560081976655523119240) (lf 126458870415456) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 127007083520195) (lf 131957033582760)) (node (node (lf 1220629) (lf 15436128358) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 14832738501) (lf 141303419347177)) (node (node (lf 102815008776339) (lf 14630469649) (lf 102815008776339) (lf 102815008776339)) (lf 103916399583387) (lf 1794139) (lf 141304358772929)) (node (node (lf 1306066984232058915) (lf 123157516910646) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 96716463925156082222497824) (lf 9371954918370892693662) (lf 3457321))) (node (node (node (lf 368657) (lf 3375481) (lf 368657) (lf 368657)) (node (lf 129205167055019) (lf 139653681234026) (lf 129205167055019) (lf 129205167055019)) (lf 12101424440460528091144) (lf 59930565189709)) (node (node (lf 30238650327059) (lf 425991) (lf 30238650327059) (lf 30238650327059)) (lf 11363464596172608667668) (lf 13893198023) (lf 206716307046456)) (node (node (lf 10805813397) (lf 92369177608216) (lf 10805813397) (lf 10805813397)) (lf 11658617006051033448476) (lf 51133398294605) (lf 3514795)) (node (node (lf 95119098552483) (lf 16107651130) (lf 95119098552483) (lf 95119098552483)) (lf 106115557105825) (lf 141302345490641) (lf 3506487))) (node (node (node (lf 647185) (lf 3441023) (lf 647185) (lf 647185)) (lf 11879686309) (lf 8560226109437932765320) (lf 69826438291503)) (node (node (lf 7895918115861830975622) (lf 15033171975) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1515577) (lf 132505178579145) (lf 1941693)) (node (node (lf 10671579287) (lf 102265856147496) (lf 10671579287) (lf 10671579287)) (lf 69823350956087) (lf 69825498701915) (lf 3260687)) (node (node (lf 96218610196643) (lf 123158724870216) (lf 96218610196643) (lf 96218610196643)) (lf 13624729795) (lf 1892455) (lf 3227975)))) (node (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678582308) (lf 128657222615126) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56629748359235) (lf 57731273498665)) (node (node (lf 1187977) (lf 13422862408) (lf 1187977) (lf 1187977)) (lf 12819226795) (lf 6241787981) (lf 8855513644349823500462)) (node (node (lf 7969822186296669536392) (lf 12214255633) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288719513) (lf 122060287959190) (lf 1153061708313116862)) (node (node (lf 106113677893785) (lf 819252) (lf 106113677893785) (lf 106113677893785)) (lf 140200551866527) (lf 140202833862815) (lf 3178785))) (node (node (node (lf 1122439) (lf 3457383) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 139653010145376) (lf 1400875) (lf 1400875)) (lf 118211393151171) (lf 7449976939)) (node (node (lf 29139004497941) (lf 1966213) (lf 29139004497941) (lf 29139004497941)) (lf 132503030833321) (lf 1695823) (lf 141303419314385)) (node (node (lf 837756402579759250) (lf 819217) (lf 837756402579759250) (lf 837756402579759250)) (lf 855787295844155546) (lf 122610379350219) (lf 141303419248833)) (node (node (lf 93469629776035) (lf 16107618358) (lf 93469629776035) (lf 93469629776035)) (lf 96718788228421268019740704) (lf 70925010329693) (lf 3211569))) (node (node (node (lf 1286289) (lf 3473785) (lf 1286289) (lf 1286289)) (lf 1417261) (lf 128106595147973) (lf 132507057873101)) (node (node (lf 84022336846697872777953286) (lf 12482723847) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1396149973103861782) (lf 16040714439) (lf 1040443)) (node (node (lf 14832607389) (lf 105563317338136) (lf 14832607389) (lf 14832607389)) (lf 12685107373) (lf 12839366271999406604316) (lf 3211529)) (node (node (lf 1368103) (lf 12885590080) (lf 1368103) (lf 1368103)) (lf 7121298999747529801888) (lf 123709890961569) (lf 3277117))) (node (node (node (lf 9961593105864873607174) (lf 1187845) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 15906349229) (lf 1663051) (lf 132507192090831)) (node (node (lf 13745439023113) (lf 15435874311) (lf 13745439023113) (lf 13745439023113)) (lf 66524279136309) (lf 8855446076609906966672) (lf 2089087)) (node (node (lf 14966579351) (lf 119858042454056) (lf 14966579351) (lf 14966579351)) (lf 69823216705591) (lf 53332690001951) (lf 3522835)) (node (node (lf 127005338443943) (lf 16107765832) (lf 127005338443943) (lf 127005338443943)) (lf 55530236715075) (lf 1612345848116068390) (lf 3408201))))) (node (node (node (node (node (lf 548883) (lf 3342673) (lf 548883) (lf 548883)) (node (lf 127005875364007) (lf 15033172052) (lf 127005875364007) (lf 127005875364007)) (lf 55530505183301) (lf 128108608413863)) (node (node (lf 1433735) (lf 11274616837) (lf 1433735) (lf 1433735)) (lf 4228259887) (lf 129206375243971) (lf 140203907735759)) (node (node (lf 10330428900450345582600) (lf 1966215) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279136281) (lf 186923151433748) (lf 8523604031)) (node (node (lf 53330676293663) (lf 16107503656) (lf 53330676293663) (lf 53330676293663)) (lf 106115691405471) (lf 69825364418639) (lf 3211543))) (node (node (node (lf 303109) (lf 3408225) (lf 303109) (lf 303109)) (node (lf 128104984289447) (lf 14630551642) (lf 128104984289447) (lf 128104984289447)) (lf 56630151012419) (lf 57731139051561)) (node (node (lf 1543675923) (lf 14630469637) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715651750) (lf 14027432139) (lf 132507192107217)) (node (node (lf 10404369013426501156891) (lf 12886089792) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 101717040758936) (lf 123709622509721) (lf 70927023611969)) (node (node (lf 8264866511433774596240) (lf 17046683700) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9371810785588483047582) (lf 140202699612319) (lf 3391779))) (node (node (node (lf 79791760533807327459983364) (lf 3309933) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 17046683748) (lf 102816082665643) (lf 102816082665643)) (lf 8486430125394151096454) (lf 131407411765419)) (node (node (lf 85771907383428) (lf 1187847) (lf 85771907383428) (lf 85771907383428)) (lf 8855301943827497320592) (lf 6375989319) (lf 8892402629997261095088)) (node (node (lf 4093878293) (lf 15704662122) (lf 4093878293) (lf 4093878293)) (lf 35738222026797) (lf 999920078253801626) (lf 3219847)) (node (node (lf 55528894275619) (lf 12482936890) (lf 55528894275619) (lf 55528894275619)) (lf 106115691389105) (lf 106390194929471084095471648) (lf 3473717))) (node (node (node (lf 1679493) (lf 3195259) (lf 1679493) (lf 1679493)) (lf 4094009381) (lf 119310502125705) (lf 16175177901)) (node (node (lf 118208171548823) (lf 13422878792) (lf 118208171548823) (lf 118208171548823)) (lf 101717107859607) (lf 12396576851988690042896) (lf 2105581)) (node (node (lf 4228112407) (lf 126454038577176) (lf 4228112407) (lf 4228112407)) (lf 1564735) (lf 14832853197) (lf 3244301)) (node (node (lf 56628540153895) (lf 126456722931776) (lf 56628540153895) (lf 56628540153895)) (lf 9445602263833815416992) (lf 9445746397716005126304) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3490133) (lf 1335429) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1966164) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 112713432342723) (lf 1071984270166769830)) (node (node (lf 1695919) (lf 12214255621) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 129207314800843) (lf 131407411994799)) (node (node (lf 119307280507017) (lf 17046757502) (lf 119307280507017) (lf 119307280507017)) (lf 31339638497305) (lf 52232641372183) (lf 141304358887615)) (node (node (lf 87045020344130017658339344) (lf 12482723892) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200686117047) (lf 123710025195727) (lf 3375385))) (node (node (node (lf 1351813) (lf 3375461) (lf 1351813) (lf 1351813)) (node (lf 128105521225897) (lf 14630715482) (lf 128105521225897) (lf 128105521225897)) (lf 98531217785703672605851654) (lf 128108608430249)) (node (node (lf 10403094675) (lf 819205) (lf 10403094675) (lf 10403094675)) (lf 11215841098488869093392) (lf 14027432133) (lf 132507192074417)) (node (node (lf 102814874558611) (lf 1187924) (lf 102814874558611) (lf 102814874558611)) (lf 11584834534455803985946) (lf 123159866687640) (lf 17249067201)) (node (node (lf 2617548835) (lf 12214501430) (lf 2617548835) (lf 2617548835)) (lf 35738356260897) (lf 8265145767599913156766) (lf 3211559))) (node (node (node (lf 7379382255801213173892) (lf 3309935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 129205167038635) (lf 139653412798566) (lf 129205167038635) (lf 129205167038635)) (lf 44535120453701) (lf 129758144315562)) (node (node (lf 47830433718291) (lf 10201653272) (lf 47830433718291) (lf 47830433718291)) (lf 1387141674337476644) (lf 14027448519) (lf 206716776947816)) (node (node (lf 10537361557) (lf 1187960) (lf 10537361557) (lf 10537361557)) (lf 35738221977645) (lf 122060489179290) (lf 3416479)) (node (node (lf 55528894341157) (lf 12483067962) (lf 55528894341157) (lf 55528894341157)) (lf 141300197744801) (lf 141302345490653) (lf 3408183))) (node (node (node (lf 918828892453732484) (lf 3416479) (lf 918828892453732484) (lf 918828892453732484)) (lf 11611234469) (lf 128107668971721) (lf 61030076833871)) (node (node (lf 118209782145171) (lf 14362402902) (lf 118209782145171) (lf 118209782145171)) (lf 101167352037526) (lf 132505178595529) (lf 17248919741)) (node (node (lf 10805829783) (lf 139648178307096) (lf 10805829783) (lf 10805829783)) (lf 69823350956091) (lf 1008927827197264028) (lf 3162383)) (node (node (lf 56628540203047) (lf 139650862661696) (lf 56628540203047) (lf 56628540203047)) (lf 1450199766641705027) (lf 1603340847951945764) (lf 3342661)))) (node (node (node (node (lf 1597575) (lf 3473751) (lf 1597575) (lf 1597575)) (node (lf 26940786663433) (lf 123159664394326) (lf 26940786663433) (lf 26940786663433)) (lf 112163609419908) (lf 1908841)) (node (node (lf 270353) (lf 12885426181) (lf 270353) (lf 270353)) (lf 12819243183) (lf 1679437) (lf 140203773452463)) (node (node (lf 6789122479188201341064) (lf 11275477032) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023577) (lf 1540282755446259734) (lf 140754603065534)) (node (node (lf 106113677910169) (lf 14362001460) (lf 106113677910169) (lf 106113677910169)) (lf 105015911309471) (lf 140202833862871) (lf 3162395))) (node (node (node (lf 188423) (lf 3539301) (lf 188423) (lf 188423)) (node (lf 8560118005452542083208) (lf 128657893703776) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 118211393167559) (lf 128108541313192)) (node (node (lf 29138736029715) (lf 15704342533) (lf 29138736029715) (lf 29138736029715)) (lf 132503030849705) (lf 15906480325) (lf 132507057856721)) (node (node (lf 120407194820755) (lf 14630920282) (lf 120407194820755) (lf 120407194820755)) (lf 105015911211163) (lf 6376104027) (lf 17248952545)) (node (node (lf 11208532131) (lf 12214632502) (lf 11208532131) (lf 11208532131)) (lf 96718788228421268288241712) (lf 9371950412022486253726) (lf 3522857))) (node (node (node (lf 630801) (lf 3408249) (lf 630801) (lf 630801)) (node (lf 129205167022243) (lf 1966200) (lf 129205167022243) (lf 129205167022243)) (lf 12101532526851584983048) (lf 59930565189677)) (node (node (lf 47830836371475) (lf 1105972) (lf 47830836371475) (lf 47830836371475)) (lf 1499191) (lf 14966972619) (lf 1693423836756508728)) (node (node (lf 12684894365) (lf 10200973336) (lf 12684894365) (lf 12684894365)) (lf 106115557187757) (lf 51133398294557) (lf 3547567)) (node (node (lf 92370051022980) (lf 12483231802) (lf 92370051022980) (lf 92370051022980)) (lf 141300197728433) (lf 123710025113761) (lf 3522871))) (node (node (node (lf 385055) (lf 1105925) (lf 385055) (lf 385055)) (lf 12685025453) (lf 8560262138234951729288) (lf 13503516619794991923246)) (node (node (lf 7896026205551422750854) (lf 15033491552) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953558581) (lf 132506252353741) (lf 1810621)) (node (node (lf 12819095707) (lf 105564391079976) (lf 12819095707) (lf 12819095707)) (lf 69823350956079) (lf 53332690034719) (lf 3293455)) (node (node (lf 100616656707747) (lf 13422592072) (lf 100616656707747) (lf 100616656707747)) (lf 111063963566275) (lf 61029808136231) (lf 3260743)))) (node (node (node (node (lf 873787397950718084) (lf 3277149) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 89464347826474012186542088) (lf 16107880534) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 47834058006599) (lf 66527500755017)) (node (node (lf 1319057) (lf 688133) (lf 1319057) (lf 1319057)) (lf 16040452267) (lf 7315529805) (lf 9372026984762097385646)) (node (node (lf 7969822190145161576584) (lf 12215001142) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107875993) (lf 118761685827734) (lf 140203706269886)) (node (node (lf 123705863938201) (lf 15435874356) (lf 123705863938201) (lf 123705863938201)) (lf 140200551833775) (lf 122610245099727) (lf 3211553))) (node (node (node (lf 1237127) (lf 3539303) (lf 1237127) (lf 1237127)) (node (lf 25841543503907) (lf 15435874404) (lf 25841543503907) (lf 25841543503907)) (lf 127007486173379) (lf 7449960491)) (node (node (lf 46731190542357) (lf 983045) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607917) (lf 5436465223) (lf 141303419314353)) (node (node (lf 981871590655615122) (lf 1187940) (lf 981871590655615122) (lf 981871590655615122)) (lf 103366643761306) (lf 122610379350171) (lf 1157564758318907584)) (node (node (lf 1351717) (lf 12214796342) (lf 1351717) (lf 1351717)) (lf 96718788228420168508112928) (lf 53332690051105) (lf 3260721))) (node (node (node (lf 1417361) (lf 3506553) (lf 1417361) (lf 1417361)) (lf 3288703019) (lf 119311039013063) (lf 132507057873069)) (node (node (lf 84023517438318590189256710) (lf 12483354682) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1396146674501730326) (lf 16040845519) (lf 876635)) (node (node (lf 8117414157133615939732) (lf 10201235480) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12685107357) (lf 12839352759550854397980) (lf 3227913)) (node (node (lf 30239321546787) (lf 117660629778496) (lf 30239321546787) (lf 30239321546787)) (lf 9445602264933595545776) (lf 123709890896033) (lf 3309885))) (node (node (node (lf 1302673) (lf 1089553) (lf 1302673) (lf 1302673)) (lf 8707709976289488486564) (lf 12175328513094859710530) (lf 132507192090799)) (node (node (lf 18143619768329) (lf 15436144742) (lf 18143619768329) (lf 18143619768329)) (lf 35737953558569) (lf 8855446076609906933904) (lf 8658083951)) (node (node (lf 14966841503) (lf 123156577386536) (lf 14966841503) (lf 14966841503)) (lf 69823216672815) (lf 69825498701903) (lf 3195157)) (node (node (lf 127005875314855) (lf 13422755912) (lf 127005875314855) (lf 127005875314855)) (lf 46734412128323) (lf 13208364209916567142438) (lf 3457353))))) (node (node (node (node (node (lf 548899) (lf 3375445) (lf 548899) (lf 548899)) (node (lf 6715398561535624495238) (lf 819284) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55531042054213) (lf 131407143297191)) (node (node (lf 1695879) (lf 11275378728) (lf 1695879) (lf 1695879)) (lf 7449485359) (lf 129207314784459) (lf 140203907735727)) (node (node (lf 101715631349911) (lf 983047) (lf 101715631349911) (lf 101715631349911)) (lf 35737953542185) (lf 186922681532436) (lf 69826438225983)) (node (node (lf 35736342732825) (lf 11275272232) (lf 35736342732825) (lf 35736342732825)) (lf 140200686117051) (lf 69825364418591) (lf 3227927))) (node (node (node (lf 565253) (lf 3440993) (lf 565253) (lf 565253)) (node (lf 128105521160359) (lf 126458467762266) (lf 128105521160359) (lf 128105521160359)) (lf 56630687883331) (lf 66527500509225)) (node (node (lf 1812127763) (lf 14630821978) (lf 1812127763) (lf 1812127763)) (lf 1450033) (lf 13758980293) (lf 132507192107185)) (node (node (lf 87421711769747) (lf 13422362641) (lf 87421711769747) (lf 87421711769747)) (lf 105565532782744) (lf 119311441666201) (lf 70926620958785)) (node (node (lf 8265006124671624773776) (lf 102266795671606) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9371806279240076607646) (lf 140202699579599) (lf 3195173))) (node (node (node (lf 79791760605864921497911300) (lf 3342701) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204361732267) (lf 128658296356966) (lf 129204361732267) (lf 129204361732267)) (lf 8486466157489772093574) (lf 130857723322570)) (node (node (lf 85772108734596) (lf 1105937) (lf 85772108734596) (lf 85772108734596)) (lf 8855301943827497287824) (lf 7449731143) (lf 9445818464107209818288)) (node (node (lf 6241361941) (lf 1966097) (lf 6241361941) (lf 6241361941)) (lf 35738222026781) (lf 122060556427418) (lf 3227907)) (node (node (lf 29140078370853) (lf 117660227125306) (lf 29140078370853) (lf 29140078370853)) (lf 141300197744825) (lf 12987084341976450596896) (lf 3506485))) (node (node (node (lf 1417373) (lf 3219847) (lf 1417373) (lf 1417373)) (lf 7315234853) (lf 128107132035269) (lf 1080994218401956012)) (node (node (lf 118209782161559) (lf 688135) (lf 118209782161559) (lf 118209782161559)) (lf 105015642742935) (lf 12396644407632502292496) (lf 2105565)) (node (node (lf 6375596055) (lf 128653061865496) (lf 6375596055) (lf 6375596055)) (lf 35738356244535) (lf 14832853149) (lf 3260685)) (node (node (lf 30239724199971) (lf 128655746220096) (lf 30239724199971) (lf 30239724199971)) (lf 1597507) (lf 9445746397715736690848) (lf 3522881)))) (node (node (node (node (lf 1597573) (lf 3539285) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 983124) (lf 1384489) (lf 1384489)) (lf 918844288368394372) (lf 127558852591782)) (node (node (lf 927837191354318982) (lf 12214902838) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449600047) (lf 129207314768067) (lf 140203773485263)) (node (node (lf 119309428007063) (lf 10200743953) (lf 119309428007063) (lf 119309428007063)) (lf 66524279119913) (lf 188022797295686) (lf 141304358756543)) (node (node (lf 87046200935750735069642768) (lf 12885426228) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200686117039) (lf 140202833862875) (lf 3408153))) (node (node (node (lf 1613957) (lf 3391845) (lf 1613957) (lf 1613957)) (node (lf 6789194545579406164104) (lf 139652607492186) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 98531217821735768159698950) (lf 132506789159081)) (node (node (lf 10403111059) (lf 1089636) (lf 10403111059) (lf 10403111059)) (lf 97318524526761) (lf 14832771277) (lf 141303419363537)) (node (node (lf 120407060603027) (lf 14362001425) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559979) (lf 119311374549144) (lf 141304358904033)) (node (node (lf 2885984291) (lf 117659958689846) (lf 2885984291) (lf 2885984291)) (lf 70922862583869) (lf 9371954918371161194654) (lf 3227943))) (node (node (node (lf 7379454313395251101828) (lf 3482023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082649251) (lf 16108044394) (lf 102816082649251) (lf 102816082649251)) (lf 44535120437257) (lf 130857655943338)) (node (node (lf 47830836387863) (lf 11274616839) (lf 47830836387863) (lf 47830836387863)) (lf 1387141674337476628) (lf 14966989007) (lf 1693423836756508728)) (node (node (lf 12684861595) (lf 17046683665) (lf 12684861595) (lf 12684861595)) (lf 35738221977629) (lf 1810525) (lf 3449251)) (node (node (lf 88253503491431971867082756) (lf 126456320278586) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 106115557171377) (lf 141302345490649) (lf 3424567))) (node (node (node (lf 253969) (lf 3359103) (lf 253969) (lf 253969)) (lf 12684992683) (lf 8560262142083443769540) (lf 61030076833839)) (node (node (lf 118209782210711) (lf 14630469639) (lf 118209782210711) (lf 118209782210711)) (lf 855785096552431766) (lf 132506252353743) (lf 17248788669)) (node (node (lf 12819112095) (lf 11274715176) (lf 12819112095) (lf 12819112095)) (lf 35738356211759) (lf 1826911) (lf 3211535)) (node (node (lf 88858040197222780681601030) (lf 13422461000) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 13356277955) (lf 1603338648727093284) (lf 3162439)))) (node (node (node (node (lf 1335443) (lf 3490135) (lf 1335443) (lf 1335443)) (node (lf 57727649128487) (lf 14362116182) (lf 57727649128487) (lf 57727649128487)) (lf 1630279) (lf 66527500755045)) (node (node (lf 401425) (lf 12885991488) (lf 401425) (lf 401425)) (lf 16040468655) (lf 5436448843) (lf 9372026984762366017742)) (node (node (lf 7969714099905612644488) (lf 426001) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279021593) (lf 122609976533143) (lf 140754602934462)) (node (node (lf 123705863954585) (lf 14630469684) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866551) (lf 123710025162911) (lf 3195163))) (node (node (node (lf 319495) (lf 3359079) (lf 319495) (lf 319495)) (node (lf 8560118009301034123400) (lf 16107962464) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 127007486189767) (lf 131957033337000)) (node (node (lf 46731190509587) (lf 15704563818) (lf 46731190509587) (lf 46731190509587)) (lf 132504104607919) (lf 15906611405) (lf 132507057856689)) (node (node (lf 120409073901723) (lf 15033171985) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637226) (lf 6241869851) (lf 17248952513)) (node (node (lf 11476967587) (lf 126456051843126) (lf 11476967587) (lf 11476967587)) (lf 96718788228421268288241696) (lf 1843297) (lf 3162411))) (node (node (node (lf 630829) (lf 3424633) (lf 630829) (lf 630829)) (node (lf 837765199746654370) (lf 17047617662) (lf 837765199746654370) (lf 837765199746654370)) (lf 12101532530700077023240) (lf 1639370194860736556)) (node (node (lf 47832446984211) (lf 12214255623) (lf 47832446984211) (lf 47832446984211)) (lf 34638307581975) (lf 16040714443) (lf 1040491)) (node (node (lf 14832378013) (lf 100065759117336) (lf 14832378013) (lf 14832378013)) (lf 106115557187741) (lf 53332555767885) (lf 3383707)) (node (node (lf 94569074278532) (lf 139650460008506) (lf 94569074278532) (lf 94569074278532)) (lf 141300197695665) (lf 141302345490593) (lf 3391803))) (node (node (node (lf 647199) (lf 1089543) (lf 647199) (lf 647199)) (lf 12684992677) (lf 8560262142083443769480) (lf 132507192090855)) (node (node (lf 1253401) (lf 819207) (lf 1253401) (lf 1253401)) (lf 31339772813353) (lf 132506252353737) (lf 15906611389)) (node (node (lf 14966579355) (lf 11274977320) (lf 14966579355) (lf 14966579355)) (lf 69823350956063) (lf 53332690001999) (lf 3326223)) (node (node (lf 127004935774371) (lf 126457259802696) (lf 127004935774371) (lf 127004935774371)) (lf 1613893) (lf 1612349146718330950) (lf 3342663)))) (node (node (node (node (lf 1089541) (lf 3342685) (lf 1089541) (lf 1089541)) (node (lf 89464347826477860678565896) (lf 14362280022) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 56630151028807) (lf 66527500754985)) (node (node (lf 1450129) (lf 1089620) (lf 1450129) (lf 1450129)) (lf 12819226791) (lf 6241755205) (lf 9372022478413690945710)) (node (node (lf 7969822190145161560200) (lf 12482723857) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288604825) (lf 999917878962077846) (lf 2105473)) (node (node (lf 123708011454621) (lf 15704342580) (lf 123708011454621) (lf 123708011454621)) (lf 140200551833759) (lf 140202699612375) (lf 3244321))) (node (node (node (lf 1368199) (lf 3391851) (lf 1368199) (lf 1368199)) (node (lf 58827831861283) (lf 15704342628) (lf 58827831861283) (lf 58827831861283)) (lf 127008023044291) (lf 13355938164705535279146)) (node (node (lf 46732801155093) (lf 1089656) (lf 46732801155093) (lf 46732801155093)) (lf 132504104607913) (lf 6376005711) (lf 132506789224625)) (node (node (lf 1286173) (lf 15435874321) (lf 1286173) (lf 1286173)) (lf 104466155389082) (lf 121510733373595) (lf 3162371)) (node (node (lf 29139809902627) (lf 139650191573046) (lf 29139809902627) (lf 29139809902627)) (lf 106115691421881) (lf 53332555735073) (lf 3309873))) (node (node (node (lf 1679505) (lf 3539321) (lf 1679505) (lf 1679505)) (lf 3288703013) (lf 128107132035271) (lf 15906726093)) (node (node (lf 100615582834835) (lf 12885426183) (lf 100615582834835) (lf 100615582834835)) (lf 11437260579666835849238) (lf 8781650092566125297862) (lf 876603)) (node (node (lf 1302559) (lf 117657945423896) (lf 1302559) (lf 1302559)) (lf 12953559213) (lf 123709890977997) (lf 3260681)) (node (node (lf 56627600613411) (lf 119859653066816) (lf 56627600613411) (lf 56627600613411)) (lf 9445602264933595545760) (lf 9445746397716005191888) (lf 3350935))) (node (node (node (lf 1433745) (lf 1187973) (lf 1433745) (lf 1433745)) (lf 1433647) (lf 120410416455883) (lf 140203907735783)) (node (node (lf 10330428900450345598996) (lf 15704342535) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35737953558553) (lf 8855446076609772716176) (lf 70927023726687)) (node (node (lf 8191210140627843104918) (lf 11275108392) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 69823216672799) (lf 69825498701855) (lf 3227925)) (node (node (lf 100617059360931) (lf 139651399532616) (lf 100617059360931) (lf 100617059360931)) (lf 55530505150531) (lf 1612349146650951718) (lf 3195211))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3391829) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8486285992611741450374) (lf 15435874388) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55531042086981) (lf 130857454854342)) (node (node (lf 1433759) (lf 425989) (lf 1433759) (lf 1433759)) (lf 3154468903) (lf 120410416439491) (lf 140203773485287)) (node (node (lf 119307817394327) (lf 1106040) (lf 119307817394327) (lf 119307817394327)) (lf 35737953542169) (lf 1531274456545656852) (lf 14093889002892771967038)) (node (node (lf 53330676293661) (lf 139649252048936) (lf 53330676293661) (lf 53330676293661)) (lf 106115691372719) (lf 105785658228184424664121374) (lf 3277079))) (node (node (node (lf 1122437) (lf 3490145) (lf 1122437) (lf 1122437)) (node (lf 128104984289445) (lf 128657491050586) (lf 128104984289445) (lf 128104984289445)) (lf 56630687948871) (lf 132506789404873)) (node (node (lf 1234000593027235859) (lf 15033171973) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 35737416622121) (lf 14832738507) (lf 141303419363561)) (node (node (lf 102815008792731) (lf 13422960712) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 123709622395033) (lf 17249067249)) (node (node (lf 8265006124671624741008) (lf 105565330604086) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1581121) (lf 140202699579551) (lf 3227941))) (node (node (node (lf 110512261243017) (lf 3211631) (lf 110512261243017) (lf 110512261243017)) (node (lf 102815948431523) (lf 16108011622) (lf 102815948431523) (lf 102815948431523)) (lf 8486466157489704943750) (lf 130857723322538)) (node (node (lf 1237015) (lf 1187975) (lf 1237015) (lf 1237015)) (lf 31339638464533) (lf 7449862223) (lf 9445818464106941382832)) (node (node (lf 6241624093) (lf 1966225) (lf 6241624093) (lf 6241624093)) (lf 33539064504365) (lf 999920078253801626) (lf 3326211)) (node (node (lf 55528357437477) (lf 119859250413626) (lf 55528357437477) (lf 55528357437477)) (lf 106115691323553) (lf 12987084341976316379168) (lf 3522869))) (node (node (node (lf 1679517) (lf 3277179) (lf 1679517) (lf 1679517)) (lf 7315365933) (lf 128107668906181) (lf 1957999)) (node (node (lf 100615985488019) (lf 1106004) (lf 100615985488019) (lf 100615985488019)) (lf 104465954168998) (lf 114912858317001) (lf 2105533)) (node (node (lf 6375858207) (lf 16107372568) (lf 6375858207) (lf 6375858207)) (lf 35738356244527) (lf 15101305037) (lf 3293453)) (node (node (lf 56628003266595) (lf 16107700288) (lf 56628003266595) (lf 56628003266595)) (lf 4765294659) (lf 9445746396616225063072) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (node (lf 26940786663461) (lf 17046683732) (lf 26940786663461) (lf 26940786663461)) (lf 109964384813188) (lf 1071984270166769830)) (node (node (lf 1187857) (lf 12482723845) (lf 1187857) (lf 1187857)) (lf 11879702699) (lf 981897982156300482) (lf 140203773485231)) (node (node (lf 119309428007061) (lf 10201735192) (lf 119309428007061) (lf 119309428007061)) (lf 66524279119897) (lf 188022797295638) (lf 140203773386943)) (node (node (lf 87046201075363972919820304) (lf 13422362676) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 140200686117023) (lf 123710025195679) (lf 3490073))) (node (node (node (lf 1105927) (lf 3457381) (lf 1105927) (lf 1105927)) (node (lf 8560118009301034123428) (lf 15033204832) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 118210990497987) (lf 131957033582792)) (node (node (lf 84672462880915) (lf 15435874309) (lf 84672462880915) (lf 84672462880915)) (lf 132503030849709) (lf 15906513101) (lf 141303419363505)) (node (node (lf 120409073885339) (lf 14362484822) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 123159866572952) (lf 141304358904001)) (node (node (lf 2886000675) (lf 119858981978166) (lf 2886000675) (lf 2886000675)) (lf 35738221944865) (lf 9371954918371161129118) (lf 3309863))) (node (node (node (lf 237585) (lf 3252619) (lf 237585) (lf 237585)) (node (lf 129204361715875) (lf 15704457322) (lf 129204361715875) (lf 129204361715875)) (lf 12101532530700077023300) (lf 1941613)) (node (node (lf 47832447000599) (lf 11275395112) (lf 47832447000599) (lf 47832447000599)) (lf 1387139475112755220) (lf 16040730831) (lf 206716776947768)) (node (node (lf 14832345243) (lf 17046839422) (lf 14832345243) (lf 14832345243)) (lf 11658630518499585654812) (lf 53332555817045) (lf 3482023)) (node (node (lf 88255274378863047984037892) (lf 128655343566906) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557171361) (lf 123710025179297) (lf 3473719))) (node (node (node (lf 385041) (lf 3383707) (lf 385041) (lf 385041)) (lf 15906218155) (lf 7969930299079227113608) (lf 69826438291535)) (node (node (lf 6715326495144419672198) (lf 14630838362) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 104465886920854) (lf 123709085556937) (lf 1941725)) (node (node (lf 14966595743) (lf 100066832859176) (lf 14966595743) (lf 14966595743)) (lf 35738356211743) (lf 53332690034775) (lf 3244303)) (node (node (lf 88859811084653856798556166) (lf 119860189937736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 13624713411) (lf 13134568226422339960868) (lf 3211591)))) (node (node (node (node (lf 1597587) (lf 3539287) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 126458199326806) (lf 26940786647049) (lf 26940786647049)) (lf 47833655337027) (lf 57731273498697)) (node (node (lf 663569) (lf 13422362629) (lf 663569) (lf 663569)) (lf 11745452199) (lf 5436448837) (lf 9372026984762366017710)) (node (node (lf 7969822190145161576596) (lf 1187892) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719529) (lf 122060287959238) (lf 1153061708313116862)) (node (node (lf 123708011454623) (lf 15033172020) (lf 123708011454623) (lf 123708011454623)) (lf 140200551866543) (lf 140202833862863) (lf 3277083))) (node (node (node (lf 581639) (lf 3424615) (lf 581639) (lf 581639)) (node (lf 8560118009301034107016) (lf 15033368672) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 127008023060679) (lf 1925227)) (node (node (lf 46732801122323) (lf 1966085) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766697) (lf 8707854109071898132676) (lf 132507057660081)) (node (node (lf 120409073868947) (lf 15033573472) (lf 120409073868947) (lf 120409073868947)) (lf 104466222637210) (lf 12765570287955624935450) (lf 17248821441)) (node (node (lf 11476983971) (lf 128655075131446) (lf 11476983971) (lf 11476983971)) (lf 96718788228421268288176160) (lf 53332690051153) (lf 3178801))) (node (node (node (lf 9887797121271134814212) (lf 3449251) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053937981860438178) (lf 17046683768) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12101532530700077006856) (lf 16175177963)) (node (node (lf 47832447049751) (lf 12214919222) (lf 47832447049751) (lf 47832447049751)) (lf 1396149973103861798) (lf 14966972615) (lf 1040475)) (node (node (lf 12684861589) (lf 102264782405656) (lf 12684861589) (lf 12684861589)) (lf 12953559227) (lf 53332555767837) (lf 3178761)) (node (node (lf 94569275629700) (lf 109964048269376) (lf 94569275629700) (lf 94569275629700)) (lf 141300197630113) (lf 141302345474265) (lf 3178813))) (node (node (node (lf 647215) (lf 1106053) (lf 647215) (lf 647215)) (lf 15906218149) (lf 8560262142083443753096) (lf 140203907735787)) (node (node (lf 18143619768341) (lf 1106020) (lf 18143619768341) (lf 18143619768341)) (lf 31339772813337) (lf 8265082710607389065360) (lf 140753327849660)) (node (node (lf 12819095703) (lf 117659019165736) (lf 12819095703) (lf 12819095703)) (lf 34638576148527) (lf 69825498701911) (lf 3391763)) (node (node (lf 100617059377319) (lf 128656283091016) (lf 100617059377319) (lf 100617059377319)) (lf 46734143692867) (lf 1612349146718330918) (lf 3375433)))) (node (node (node (node (lf 73733) (lf 3318163) (lf 73733) (lf 73733)) (node (lf 101716168335525) (lf 139652339056726) (lf 101716168335525) (lf 101716168335525)) (lf 56630687899719) (lf 66527500738633)) (node (node (lf 1712273) (lf 14362001413) (lf 1712273) (lf 1712273)) (lf 16040452263) (lf 7315497029) (lf 132507192107241)) (node (node (lf 1269787) (lf 12483436602) (lf 1269787) (lf 1269787)) (lf 105565532897448) (lf 122060220711062) (lf 70927023808609)) (node (node (lf 123708011454617) (lf 1966132) (lf 123708011454617) (lf 123708011454617)) (lf 7084410014100092207262) (lf 122610245099679) (lf 3277089))) (node (node (node (lf 1630343) (lf 3178861) (lf 1630343) (lf 1630343)) (node (lf 10994520702001000833058) (lf 1966180) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127008023109831) (lf 131407546245323)) (node (node (lf 46732801187861) (lf 17046683653) (lf 46732801187861) (lf 46732801187861)) (lf 7084346957107568115856) (lf 7449747535) (lf 9445818464107210014928)) (node (node (lf 2214830101) (lf 15436226662) (lf 2214830101) (lf 2214830101)) (lf 1548349) (lf 122610245001371) (lf 3187075)) (node (node (lf 55528088969251) (lf 105565599039546) (lf 55528088969251) (lf 55528088969251)) (lf 106115691421873) (lf 12987084341976450695248) (lf 3375413))) (node (node (node (lf 1286277) (lf 3162491) (lf 1286277) (lf 1286277)) (lf 4094042157) (lf 114912455614601) (lf 15906726061)) (node (node (lf 118207768879251) (lf 12886007872) (lf 118207768879251) (lf 118207768879251)) (lf 105015777091751) (lf 1712209) (lf 745531)) (node (node (lf 2214846487) (lf 119856968712216) (lf 2214846487) (lf 2214846487)) (lf 12953559197) (lf 15101305051) (lf 3178765)) (node (node (lf 30239724216359) (lf 123158187999296) (lf 30239724216359) (lf 30239724216359)) (lf 9445602264933595480224) (lf 8302034753247350751392) (lf 3375425))) (node (node (node (lf 1695889) (lf 10200743941) (lf 1695889) (lf 1695889)) (lf 3288719403) (lf 129206509478091) (lf 132507192058063)) (node (node (lf 10330428896601853558792) (lf 15704580202) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 66524816023607) (lf 51132995510293) (lf 8523735135)) (node (node (lf 1318945) (lf 126455112319016) (lf 1318945) (lf 1318945)) (lf 106115691405495) (lf 69825364451415) (lf 3277077)) (node (node (lf 127005338427555) (lf 14362001492) (lf 127005338427555) (lf 127005338427555)) (lf 55531042021443) (lf 131407277777095) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p2172568 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d3a3fdc84d0ff51d3e22987fb0e9e21643654a6d870e29b41764b9d8e3a22ec0118021173a221a5d0c67f0c0d2e7e0118021173b2c6c3674b9b882a18425ccc1d905ad2bae012801f0c362baa5cbcb2d172b2c4c4294b939626141a5c8c1d905d52e3e3aa8b8d901e14325c5c755106a17e25c4c4f50cea1afa58cc02300422c625c3c86f101d2dfe45d8b7f17052e165b788aa9707008c010888716ab0b3c3e2875110162d525bec0230042221c16787c10e96214c367872116fa224a5c0c41f0be92dfe187888696fb1c7436c86d70daa1c7c44788a3116622dc453835716f7195c2af86f696f31d4c42e47758e96201c5aa474980f21d243ba4b77906a21bc3fb4823900e21ac4114b75882a147a5b9c13706791ece3a987b296e310dc28d4b6f804a008c2f64b6d8cc21b225a7c661169d2dae20f85f896d30dfc1744b6783f618225b2c5a516c71a443884b61886e181a5afc1d905dd2d7614e808c8e9b1d3441247e196b61f823ebc7d7069d2d6e43587c096b3148428c4b578c361b425aacb2d11352d4e2c4851896a321ac4164b4f8cc601aa5a6c85b169720a43c747df8f9221bc3ef4b498e9a21525a3c17b07460a6419d479390c21e4a5a2c85510ae1f8a5a1c17b07452d062c987148f2b21943ca4b3990f221cc38987150b4e169459c4ab195620e2c1bf88bf0db2223a558c87910e62cd444786d90dba1b7c45f88b311461cac38987150d1e2ac259fc735116d2cf615e83e096772a5c2fb47b18e9e1ec259cc08d0d0a22da59bc59b0916152a59ac357066d2cce33e8712966322bc597c1fb05d52cb601280210a092cae1c582e896532a0c3df4b278b3e147a592c7210d9d2c8e333860896431d4c3e34b1f8cfa1c4258ec35d00d52c6e429886b16331f041674b178ea2202a417c505101320bc4268808962b20a43e24b1390d6201a3e1cab70f852c4636c88be961f21bc4364b0d8bea2c2e56e88509613009401185ed160f2b2c3684b058b3a147a581c41d0be92c063fd884d10b12bfe1b182ee95fb21b43aa88510d9d1eb642787ac95f70e2c1774af98c4e2bde33e860e95eb008c01082ce95e7109c28684c70be92bc621b860c95df1dbc576c84f0fe12bae20f845295d310542fa4ae78ff61d3c42c86d095cb19f43634ae38da22b8656487c095bf0bd40f182cf0bf21efc56ec86f10692b6e20285ec94d713645354ad984a61932562c2a1152719fc0464a758cea1932535c2a1011929a65498a330daa28e45348ac5152628cc36d8a210daa28e4479893715620e5c5348a6b0e2529a65498a330daa28e453488f3126e1b6c5108ab10d0a28d2534ca75152628cc36a8a390db6288449b88f314d22b3456bc4d50a8129a65498a330daa28e4534871495ab090c19c4acd87320e5c0464a75952628cc36d8a210ac624dc454856500d60d644798acd066a0cdc121813514ea0232569c41507ea0fca566ca9314661b6c51089370daa28e44798399072e02345588acc95a31a0c567c7270e212b3636a8a3914d21c443418a34959720b4564c86b10a52b1e06b80d515292b0e3e78a97909a20e254ac1e903d629ce539800695272a4c5618a3895272a4c54b825104a6092c49b88f311521b5c54a8a21091a122c242801b011a01ac09b856515812b0e54b8a930c86094449b88f315860e6404684d3158b29a43884ac3952e2a4c3218a690e252b0619b8abf82f6151255ec1370a892aee1c1833695730ffc2f44ab78e9e20ba55ac0cf05b12abe20285009553078c16b4aa78a1e140c54ecaa9101d2a4e54b8251049624dc47988a915262a7451c86d7144204d4097808d14fe01ac322856309b6150254eca93152e0ccc5574a93954e24dc4798a9d0a96288436b8a9314712a8e372871095270cdc1cc8a930e221b8c3224a9d954e2a5c1258aa314421b5c51c8ab3153a1912559c70f066d2a8e49b88a90a922a8c2b2806a9563168c2d0808c954f2a9c51c8a97065a2abe5558a34955b1d2c3e082cc95571c9c33b871295531d544024a89800e072c5444aa7952e0cc4125893711521b5c510835b00d62a8e2b185489533158c0354a97952e0cec4798937153228e45518a930c8e22a45504aa5872e0cf2551ca9914722a5c1cc833c95430d6c53f4a99952e24dc4548a9906762a561ad8a949533192c53f835b06752a5e49b88f311522a640a68a97026a2a7c5498a39152a29fc3254a9f8c8e193413c84a900d52a5e54c814d126e22a453f8a9695330cd454c8647153b195c51a4a9b853a06e254cc173126e23cc45482a1011a1a3426a8a390c961b5c510812f14fd2a5e51086d71472191c33b8a34952b24dc45486d714420d64242806a95271a3c346808c8edb1db43a1c0570e861d82548c73f016e2a3e39e8006951b12343254a8b800e2a2602b873d10c21d7a543c2d7150b2144541c86f0f912a063b588610ffd29fe32f865d00d529f62458a7b8b42150253cc4370a2d29de24383f294eb1b5436d8a391442168453a84d50a96150419986e50e2929d6388871b0dca0ccc2a24a7380f21d04432876c94e31db403c4a6f87de1912536c1f7011a026404d890f0636046a535c72914d31c9c51a4a6781ca146a532c43703f61832531c2ff0d9d298618489a694bf0c444b74a5d94b6269c184898894b70be417f898c94b3294c51f8615148d) (ReplayFast.packedGroup 6 0x20d43e0882d17b6253c5ef8bcb12252f8e0ec85f697bf185404f809d00f601640e485eb0c9e251c39386c50dee199c2fb81d903c6246c5eb891f072a0cdc38a82ef015a14ec09d4bd786120d041654bcb97b6253c48b894b174a248c184893b17a22f4c49f86150da2214c3a5882d1256027c04e8bd70cce251c39386c50d8e193c3168bca97af2f8c5ed894f122e252c5d28923061224ec5e88bd3127e185436888530e9620b440388510eaa20d4495809d013217dc2fa81d9082a2f940dd8231045a2f9c5ef8bd717d3249c316894697bf02740ec8099127624ac5d2892317a22f4c49f894b0c2a245c18486d110a61d2c416841517ca06ec116823117be2f6c4a788510eaa20d440787c9118621e4047807f00fa147c4978af3083e1094493862d0d321c44394852b0636246c56382d897cf0434170832097cb027c04c85ed15b60fd449389470c5a11c25f1cbdb129e245c4a58ba512460c2449d8bd117a624fc30a86d110a61d2c416880710a21d5441a892b013e027404c8be30bee17d40ec89470e4e2f9411886c90376193c2f54bdf97b6253c48b894b174a248c184893b17a22f4c49f86150da2214c3a5880710a21d5441a880f128624ac04e809900fe01f402d836317c617dc2fa81d90dba2f7c48f891b066a0b5412b81b5046208b41908be50d3218bc38d85250ada143c4974be58c5a1c9c4938bd70e292f8e333871317c31c9c4a34bdf86c62f6c4a7891712962e94491830912762f445e9893f0c2a1b4442d87510f1e214c3a587c11256027404c807f00fa0bbc17380c7021a243c05e80fd03120eac49b82d10e5206ec38a87130462172434c8bdd8d3e1bda5edc6d512852f4e4a18bd30c26251c5728bd98daa253a572c09f013a1c9c5724bd3927624ac48b894b0612027404c86d110a2214c3aa874b0f92203c4168bd3037607244898bd9046218a44a34bd980fa016c0ec81f503f6095c48d82d706c60d9419a891e97a7027c04e809915b617ac2f689270c9e0fd44a38bcf0d9211c43938733082a10dc4a78937125e15dc2864bd1922e252c5d28923127624ac04f809d0dce1bc45d88bd110a61d2c4168bd3128e2f3c3644bd38dce1bc45e9809f013a01fc03e869d0d8a251a5e9c94b122e2e944918309067e016c02c83610dce1bc45d88bd110a61d2c3e088510eaa20d440787c90de6250c4618879011e231c43e8bd3127e2f641b1832d065e0e5448d82d905ae0b3416586db018e076405881bb126602bc0dc8545003616741f2892f15e62b1a5eccbd3127e252c48b893b12562e944918309067e1b9c3788bb117a2214c3a587c1100e21443aa8835013e027403f807d0e2a1c4c33386990bee17d436481d917ae249c31689130392078c168891b017a0b9c177810d121d2f5e202841f125e16742c98933126e153c2804bd39296245c49d8ba512460c2419f805b00b20d8437386f117622f44429874b0f821bcc4a1807f00ba0b2c36d81c91266244c5e9832f0a8a1524387858d0b3a124429483f117ab18ac3034bd3978e1c4a5e8c3090da12e964a18ba506ae1b7448f475f8ebe015a5e3c67d128d2ec604f809d0c262ec25d2c943174a2f1a5e7c6130c4e18a44938913179b072456d4ba58daa1b745d2894e97972ee44934bc9813e027432789470d9219f430985f5127d2f1e04e809b178b0f7c39a89469787027404d82f105f22f061ec837f12352efe18786ce977b08d40fd891a977702f42814bb98c3e10142f44a8f86c60cd239fc73f151d2ede20f850c976b2eb448d4baf975e216a5d9c64f17631b244a34baf962e140a5d6c38b07c12e961c2891e974702f41664ba187de12942084b9d862e2e5e0fd8234963b0d7c58e4b83862e0b9a5bfc43f17412de625a8b558ad201aa59fc4b108212ce634086c69663146422d851e963705ac0bb83de9533159454c4b1989aa13243634719871a1a1438c4af58d0613ac3634aeb87161c52564c31d033e046a3a7c8bb0e9e220c5ce8b82958b10d43034ab195ea221a43fc87f113529b656486d0914f2c6c36948978d022a4a3bac6270c111d3e45d80c71562225c3a7889f14da0bc444382f911162cc445d8aeb0eea1fe243fcb970da11d3e5588897167e22ec5bf887f0e9e148c44d88a7174a29b4443830905f2224c4458ac517461d2c4298b390d9529b645d8ab1112e221c58c874b10a61b4430f88aa8e9f22ec5bf80c710f221cc3a7888716aa2e0c18482f91126222c28d851909ae1654536808c8f8f1f1c5bc86cc96ab2d54443474f9562225c59f88bb018e229c5d2888717060c2417c88931116146c20a8b2f115e1d3c59cc71f117e0e2c59c4ba591762dfc43f82f1063a221c5d2889296230af41ed4ab1910e22ec5bf887f1562226c596880b0ea21f140638b550a4e229c403874b10a62eac4498af505f2222c5b4888f05d20e2c5884bab86122e9e39286ce9563221c5aa88bb16fe21fc02380c7003a046c08c81511136030c59680ab10161d443e28ba71126067c5584ba78046008418482ce956322ec5d3889315ea0be4558888a97532b2c3654ba7914e22ec39288bb06122e7a5aac02300420bc45aa4ba58e4a2e7a5d1c80716592e761868886967f22ec4438b9d06122cfc4494ac59176031c43c88730c26186c45b88af03f61824176838915891d3e30d8025003e)) (q (ReplayFast.packedGroup 6 0x1c1c2be857b0bea17dc281850107ce028c54a45ff925e30cc4a38c6b129e175c2af89370e3e246c2e485ff0a2e147c0638c6d18e931e64a785d70abe24dc38f8c1f0c261b2c428886f0f920b6463bc2f9122d31d63728c791276245c49f8c0305f22fca3e9c7e70fa517fe2eb855f126e31ac4a7871f128e10542ff8c74961b2c346014c33925e251c2e48c330a3e146463b86e518f3027c04e86ef105a19d43624c77882a31ac4a785d70abe24dc38f894718eb24fc3728c63183e184c6284c33925e31ac4a7894701ca243c61984150bfe24fc37286ef18c6313c5d88b0d0da117fe04f809d0dca1bbc36285ff0d9130ce49780e50bae157c4a385c90a2e14bc6198627187231ce33a882c986724bc63589471866184c3728c1e986715342eb892f18d6253c495855f126e1c7c072890f18661b2a635c9470bae17242af872718321f1458f89370e2224fc3338c6b12461c943658859109a20e42fa8415105a145a635c7110cce1c541c5891b18b21b4442c8851109a21bc41c87c90bea31ac20a80c70a3d31c648780e5123531b61b1891b013a026c1bc8371123e248c1ab83d9021a31b2637c31d07b131b603d88c701de02b419b4c6b8e561c5462c836305b1175e2e4809f0136016402e85d70ad6302c2f24b1f8e4e2c7a634c41f18cf14342fa8c65952e204a631c09f013a199c33486c50cae250a60fc09f013a01f403f8c39183e1b22600c09d01363002630c115121d317e05882f1023931763658b15972a1402405c80b162a0b32536c50114da201a3a5c0cf05fa30741b8874b05b1316e16c8ac705ad31661788bcb122d1dbe3b7807898af313c5d7891698ab107c2884c53883e314658686ca8baf24cc2eb86d7129d313e1878916989b031c08945d7989a24cc2eb85c90e22251c33b86db1285313602c805d0ad51f1604f809d0c261f125dec315177a244a625c72b15d5312654286ce904f20a44134c07802e04dc6034c4788de249a622c0c705b1310e32184909883031c2894c3d872a1c4a61dc6130d9530be34d8644975b027404d872b175930561b182d697b3105460a486d8cce1c4a37ac1c90bd5172602e80590b921bd42c9859d0ad51bd62b6805d00b2253c61789370ad614e429d894717b230ec62086f48eab07242f646f5813a027c32b86c50cce30f430986f30dea21b44a5875510a21b2a620cc3d187f195c3538644987b195c04f809d1872199c33a86c9127e1c74376894b0dea21b43aa8851180624ea37ac7070db20d8c37a4bd997b2250a61dc71f129530e604f809d0d8e1ba43614c378c9e17a2577caef00f130d605e82ce9863078c2fb47cd90ae1f3241bc87110ae20da617c94f0b921624616c6d7126530a632b8946983f195c34e4c1b81ca0c6408d4baf817a2ebc3684aa781ca046a3a8c3130d9d172603f807b0b9230b42d846f5866e247a2e4c5c90dea20b43728c1e8e97205441487d08b97107c202850d153a14022e4c92b0a9a026c04c85c90b9630a43a8894b12462ed455388530e96201c28180b1022a30c44874aa78d9e1c84553894e976b026c04c82f10626046c4874aa7813e02743688613128e1f16363867d127e185449d47518dea30bc495892f129630a42b6854d013a026c60d890f186a2ed448b80bd154e140c067880b12361d441c587c507be0cfc1664c3580fe01ec616c55f0b651bd6617892b125e252c614856d0a9a01fc03d89370b6230b44918c1b121e2ed437a8c3390a61d2c4038503186302f448b4bb5813a026c178830317691bd604f809d01361b4430989470d8e1b2438786f507bd306e04f809b0132046c08a831d05e202c44898503100a201c3aa874b101e214c28686d1082a184c3128c1a985b026c04c8725185930be495894b185215b42a6809b013201fc03d871d0b9624dc2d8872b124630b63a6890f0236045417880b118572ebc367474d8626062436785c10e9a2152614c92b0ada15346158937129624bc063809f01360264553850f0162203c3aa8917100a214405e85011756243c1fa8923023a0c741788c289857031c495892f0ada153404f809d013602642e589171296143c553880f016202f43aa890f100a214408e850105e20fd436886cf0c2611dc49386250c36244c4a3893f063a1b1c491867d0e42253a614c6d11226184c3128477124d309e3688c258a1e308e5c38850984318943684c1f9832251a60ec0cf0a1d306e23a89268f7f1efc1664c19813e027433b86570d89305e19f82ca982b199c2fa47bf970e1efa0c0c1810b892ef604e809905e20c0c5de4c13975217aa608cacb0bd5303e1008610981b08043064c0b8e66251a604c4910a81301e248854a8fcb027404c86130c4208dc48947538ea61f92602c6690be9300e30a86ca98030d8c1bc83df06ae247a5ffc6690bed2ff617886ce97f708040dc43f987f2105c2294bf9819e2fde1b282d897eb078c2fc4bf3950a0b62328c651080e17a210bc21702052fc63e4886f0f152ece04f809d17652fbe17882da97db061405c80fc97d7001c3d5874190ca1d025f3c09f013218ac21b847097cb061c3b6c76d00f12f7e067851097a7098c12e83ba97a3060c1b783b89797027404d830905f22ed44914ba5817a141241ac341076920b64a5891712762e94491830917a22f4c49f86150da2214442987550e96) (q (ReplayFast.packedGroup 6 0x199c3348a0914160af43168cbf8cae1b023f8c7f1197b1b44428886f101e32f23a0c741000d329665283de997b1c542b68c1c8fe3239c49587f113fd32ee20a851c997307643064cb785060a0416b4cb584a20cd2659c33f01620b32658c0ab0296030a657c1b503a932b60db8334965308dc11a81bb03b20b2c59482da9957199c38d4ca9984a1b2a653c1e90bed323664e8c8c994b324419b4ca389c62a0654080789943094c19a4c9f89ea1b2264ec73514151fc638987150b4a1fc43428a0a9937167438d4c9182d205240d14b6b96d617e2647cb4d02012dae58586ca95eb2bd45064b3b857a282a57ac317191e2bd44ff831705ce07ec50381d916d627b430d86cb10b2213441c8c91062e0b9c0ec81fb140e2da407688e7125607dc0468b3b141e17dc473889d062e0b9c0f98b6901d6006c49581f701da02340fd8a070cd2282c50484891933195c3224b6b862e0b9c0fd8a0719160c5c17381fb140e2bd44ff81d90d96216442688390bee199c5b54c9589120fca5b5c8e712560c5c17381f716d203b40468a0b057a18b427587350d8d2cee2d28c9495eb0c5c17381f716d2239c4958b3b141e2bd438e87130e2a136c0bc808c95eb2cec507831705ce07ec50381d916d2031c57a89ed0c36107c64086cb0ada216438d884d0cce20e42fd4af59676283c18b82e703ee2da4473892b16d6184c505872f057a0f8457a816b01192dae59d8a0f062e0b9c0fd8a0703b22da406386cb10b22144426886f1072203c5b58c958e36324633385f696d715b42874b3b862e0b9c0fd8a07125622746478b3b0cce19a45058a0913222dac30d89ed192232545df895a96d70c5c64782e703f6281c0ec86cb10b2213441c8c9516d627b264ac31716d2323c59d866714160af4063862d192e32545014c978e7213d43634c9590a221bc4078c938aee143a648c62d062e0b9c0f982bd008e08dc644824b03a9323e38e8c8d94160af41ab83da96770c5c17381fb140e2cec645c61514092cee17381d90d962cec42c4c89867a0cd40a68a9e8fdb21843f64c8783f60b9a642c1fb1705320e10082ee9903186c20f86cb1846144a63fc39314d531f63678ae105952d562b38b5498f7153c2b8874c98f315d42e284bb0a1931de033806906c131d630a86cd18db2c2c2fc4c5f871203841744c39895e13da5edc2fb16bb0d9416b4adf807a2d72566c685072e1c4a403c2b30d0a1b1a3f8c08d159a1fc23ffc39d0fe3169c38a45ff839217fc37a47c1920e02323b0c8610ed517fe3e182ca84770fbc248418b9276172411d893f0316184c4a38b1f1872253c33a8bda831717244a585d70abe24dc49f87610bfe24ac284809f0132153462e818b07ea1014295892708ee1dee31389468ec31c7c3ff894e831724fc2ff85d71256157c49b894b0a9a1b2c62e885310aa21441fa8407080a0ffc435885710de201c3e08825101e140c0c5857715be253a0c5c0b1124e03d449f88c3013e026c04c808f10f2143428785bf0b82105406380a30976057c09f8471022610ac31582f10fde1fc44898865109e1d843bd879d00ae03040c58c59838a30061a582ca95bf17243ffcb1f128d08ee2ff85d7125614242af8937129624ec2e488c3011e21e42a6861515be14ac07a823b0ffe300c62e885310b221441ff886b109a21bc4038839101e140c2fa8af30bf21444286828b158e028c2bc8bad80f203643b888490f0d1ffe4a5871d0e3e253c62c89468477175c2ff85090abe15342e4894b126e2b7c294852b1276185449584150476203c43788510d961c9438f8923175a253a11dc5ff082a175c284855f0a9a17244a5893715be14a4295893b0c2a24ac04f80991802248c3928c0318ba214c1fa840710d611c440385030476253c39ec9470e4e316211dc94b12761c94601885510ae2094429886b0f46109421380f50aee143c2df85c10146060c0c389470892230c04788790c5a138c48987ff10022184432873d0ed61d843bd800700f2015c06081dd038608ec0d84c018bae17fc284855f0a9a17244a5893715be14a4295893b0c2a17c4495809f013602645d6894f0e3e15dc6018c5d0a1e214c1fa80c710d611c440385030162044c18c831d123630043184bad9276252c30a85f1013e027404d80990e56315c368885310a221ac43788070f92140c62f850101620fd42388631063a0f840898bad06c6031c16c891a98bf1cac62ccc191059315e3958c58971b140440485ec95bf24ec30a892b013a026c04c807b00b221f402e8b8d129e31b438e87251246315c4878c5f15be311c2088ba1002e152c09c838506ae0f7a56fcadf018e144262fc811101e21ac437880710a2140c62f86d095bf026c04c8115023602c418c831d1236245c56f891298db18542f885091186027c04c808f00f60164463887900fe300c62e885910a20fd420283ff109a21bc62389271072203c2378af30bf2144422381d9018e2b1c00b83f11236152c09c8c6b872a0bba5c6c6150e3e15dc6018c5d10a20fd44378c4717192b0e56182d6988f027c04c8415083e311a631c6870e2117fe2ff894a95bf072456f4c458c321d52619c3631889307e3348c309803253c2eb855f126e1c7c4958c770d9e215442b887110b2213441c885310d6201c49f88c3011e21e42a687351802307c6318c790c26) (ReplayFast.packedGroup 6 0x22344354869915221a2433c8bd10cd2196460886490c722d443148619132218242fc88910bd213e440884e909322c44244841915a2102414c8851051207e448881e9033229440c48c786fe2cd2046c87d0119205643e88148ffb21ec3fe4039804e00e2017c875005d1f7600e87dc912f00ac6464877851e225a026c0270099012601380488097009c02540438122010a020c091008101160488044808700c4021404180620102022c0310089023643b808c8027004c046401180220232007c00f0119006e481801a918b23ac00d487391ce006a437c8df003521ae46b801a90d323cc00d4867920e006a432c90b0035218e47f801a90c3238c00d485f91a6006a427c8cb0035212647d801a908323dc00d4829919e006a40fc8db00352066477801a902b231c00d47fd918a006a041c08300350206040801a807f00fc00d403d807a006a01cc039003500be017801a8fbb21cc00d4085810a006a01dc03b0035015e3ee8056800f1f7400347898fba1e2203cc81f00f11d9642487648e8f21243a347f390921fca3ddc8490f751d76424875c8e8b213c3a247a7909e1e9a3c2c84f0f091df6427877c8eb7213c3ad477990ca1de23f4c86510811f9e43287fc8f4b21943d2477790c21dda3dac8610f691ea643087a88f0321843c043eb90d60faa0d8c86b0361029e43580a68fab21ac40c47a390d61f523b8c86f0ee11da63f387688f231f9c3c847a190522052370c8670dc11de643186e08eef217c370477390d21b821f5c7e907d506c63d181b08ee31e840d840a78eee029a3b4c779014d01e63b980788ecb1dc403c40578ed2015a3b1c76300ad1d1e3b28056800f1d1c00347458e8a001a5e4c66717912b1e0198ac6952b00d454a4baf861e2eba3a6c7250e992fb61838bec98ff00fc63f4c5f8632317a64ec6190de91f1639387c499231cbc38c4bcb85e22f2a5cfc2f9173d036e01980da85570254155418d812606320e6c0230399073e01181ce81b300cc06c41ef806a07ba0f6c03503d910a601b8428885b00dc216442b806e10aa204c0250811010e00f80428083007c02044e5812e1392271c09709c5011600f8044818300840604c8d84d632ba44bc09d112d30e604f8c3898331c9c60c4b3f805a2cfa27dc09f09f5111e01f8446888300fc2204445807e1112221c03f0885103e016840e809b00e402644fd813e13f227bc09f09ed13e604f84f8818700a406142c1813a0b0215fc09d057d0b1604e82c48343026c0d041a78136069a024c0390091012e01c804a8347026c0d14a6b807e29aa077c03b01dd03c601d80f0841300f41044205807a0812079c03b01e5031601480c48587027416141d78056075a0d2c09b0349082e01e820a840f00f41034411805a1042206c02d0819104e016841283ab00ac0ea41d38056074a5d0c09b19212ad60148cb08477129411d495b805a2e8244bc2690585215e0c4830707691f26023811a817302e4473892b07020e0c0468c9d0f92282c15e88970c5232343634855887e1842426c5e30bba067c29647c9993a02e41c28a0f11ce24ac1c08383011a282c15e87c9141a1c7c50184ed109a195c57a484d91ce24ac362895b15e920e60ce83e28f93282c50380b906fe26ac1c28a0f06c6281450689910c2a0be4366885910aa2144426885710de20e443887c905b2031c66585f50e0e1054285856d1569332e50380b9070a283c473892b07020e0c04686670cd2282436b86571402122c3224cc983320f8a663c4db099a1b1a662c6c1099e1b22660c48b0d12191265ec04708e9322e24584dc956b147c4ff418f85ee2ad205cc0b9031e282c33e867515ea283a5eac4370a3d2cee023811c8173281c05c8c8b1419063e05c818f13da283430f8a04831f2cec5ea8353125622741aa806b193a02e4309818e97ab2cec64e80b90c262f52320c6410a91329609a8336907b21ac41e4c9f82920f720c7c18f14153236265860697ab0f6c18e892b194a325c5054b2982d20cda3f8c175066d02e605c8c9d12562274646831d14160af41ab83df194a06743f88af58daa2822549c4f30bc5256e33d86790119203e32c865b00d51fc653f86f716aa1e3e12583348ec31d8403c40b9993a2bd44d58a0d141e1e3c5018b4113fe02e4178831d197a256a05cca0d017227b464e8a0f0f1e280c5a089ff15ea26ac473892b113a282c15e83db07c20cfc0cf899112b6012c17c86d1019e2ca443688590c522134503883917011e3e64e892b0b6a282c15e835707b60c74652476b84de095a3b3c5f305ad0a36146828b05ad12be02b881f0ecd0df62bf850c831f1b0425786c681732bd44d583a7041a24a444d88e508923234178831d141a256c4c88c9d0fe2283c54980cf0da2214442d886f10521f24407878f05b20dec1be8c1d0aee160c03c87710ed62124430879f0eae011407f81010172063a549cc8d063a32745ea8a070c56282c15e88e712560d5c1ef8cc709ea325c0cb8b3915252f564ff8bd515ea26ac64682f1141a0c744ad8c9d0fe2283c495889d14160af43168cc10e3e280c6628c9e9983256c3f88a0f06ae331c2908cc0998f24ac6524cc586ae2d3c661c19d07bd33063668859109a20e42fa84150dae28042c4851697ab2bd44d58c8d05e2283418e895b193a1fc450786671982281c21b8bd49983)))) (q (q (ReplayFast.packedGroup 6 0x11407f4e05911a38146fc4e0b8b321c52702c00d0016002443382f9071e017c014802700c6381444081931c0e1c542cc85a302f2044c18e8829115a15ac31081c90da2214c5a88b5b0bd60b2c3278e09867e1bda703c00d001600246ff4e05801a002c0048867071e380417c800d001600242b68c1d0f42216c36888b90cfa2124701c6151159380638a8dff8e5e006a6fccdf9001a00240058685003537f61c28dfb86ae0cd26fcc08d0016003400486830035343e1b48d0e9b93031c0728dc89bef15342814df58e521c426f9c497093214020a0cdf1076a050409f85029be3051c0a185029bdf149428c4ded83b20184013802b04fa077c0f582c3110a22c43158230995f0c746574deb8d2602326f4c1f7070e0bb2600c1cb1801379e12886469bcb0dc416b4de389fe0b3a6f0c6cf10cd377e1c58b329bbb0c346edc1c9160e17aa6e5c0270056372a6ecc4f508ed304631081c918221b326ebc59715a137560148027032a05dc0894dd38e261c546e8c6850d0616640464dcf818e37360bf81129b970af411b4dc98a1e22826e3c6850d0602326e2c56d189623026e1c7130b4e16941c6808c9b830af400d47bf817a1efc60e4dbf8db222426decd3b0396070c6ddc0bf1b73101c6dbc3ff151536d660e8a9d177536ce0148027032603840894db182de06926d7c1cb0bd531962888c650bf129ce212842714e536b62a78bba955b0fb4223428785b22ab43e5423f866e09b419e41af850e06bc11f4dab82de06826d4ca690dbe27226d3ca69139121a649b8011001e21a26d2c5450a960564253806a9513070c5444d9f806e1d0c6cf4da38b4a1a4438d4da182e203ba6cfc4c302ce29c26cec2d905120b6a6cdc4170a21366605982cc9b2f18843664d958022004c01d4d93833e04726c8c41b0a19340e1868d029b1f19d43044d8d812e024422b89249b1713cc2f34d8985761b126c3c0bd177e361657082cc969b2d3407e4d83817a03fa6c0c0b70e8935fe22c83ed0819346e05e8d1a9afb00c401a88f50392086a6bdcd19039224e26bcc19f06320f722e4cd790136027c2e485e69837067c2918c1a9af3026c04f85e49aef00dc01985109aeb157c2c485e09ae7015c4014a91868e0d241678a910ebd35c6186830513d129e62908a789adf06241dc4d6d83ba17da6b5c3ef094a10326b4c75b0ec5359e08f854a9acb105c2864d63830e05142e04d618146036a185c30b17451f8618387e09abf046408d815103493576063850e9ab7191437485409ab335642a048578682215a5cdc1d9173535660ba85488f3f1d943cf4d578b8a12642e04d55840618426a7cd4f0d9d35366a689a69aa718740f18d51950e1b326a7c85b104e33826a6c7351371352e4ac873512cd352625184f69a8f100422b4d45922e003c009801110bd350e0b3857514e1350630c85ec9a7f00444144b9f8022219a445cb9f111534f6051850e814b02942874d3b816e140a69cc4c50a1934c63b08d3114e1342668486d9134502d63b08a7119f230ac280840707fe1d7c05a87409a6f10142294d358c4e2d82699c40518b934c63af83fb0e8134be21b86109a5b19a45194d2b99f22eea691c1b704a9342668486d91a46295a694c0bf016e1d7c3b1873f0eb6349e0ee8d258086086a691c6d9130e0c34367885316b60d1c1a48b51129a22fc36e8a43196207242f585ed080e21123f0c3410fc134864f583651379202e40585029a3f03945b8c52516e13476100843f1a09346e20285049a33024404a821c850b0a1414582189a2b1b3c4298b131a29345e3b08a710ebe33e420385069a2b1d843b78a710ebe33e41fd87451a2702dc61543fb87f61402260c2d9051a130406d47e1817a215c3f082cc9a2309243234d0f868234360c183b486930d24685c0bf0599342636c8a0e9a0f05bc1ef4d058026003c01e4d03839218843e3c7c7059517be0e485ee9a03134c11d4cdd8aa2337267fc4370c4e33f633a860699f7125c2e34cf98aae15543a14cf7861a0d1a677c55519dd188e3118ada908b195402b884499eb24f447c876c99e7039428c4cf183c207745394cef89c216fa676c0e505d133ae3658a52868f0d1c0e282ca99d3208c2804b8f971e2142673c41f13f1339626c844099c7195c4cf484b909619ca670c09701261712499c9330026003c00888188f0b1b6436f8a2c89831e143b74007806e130421580070fe9337e2aa8cdd880e140266dc9950ade264a66cccd906220c244b64cd992e60c344c6496f92de0c04186898892df25b417c896e91af0d0446b4cd78db21b5c4e34cd399a63354510857f142533562b885771421334e51c8a1f0ade28b2668c5a50b4e004a667c4cd09ae11d2666c2531911332e0ba813a9963290c3108986995f05bc0d14c8d85360a7c0dc4b3583fe1842584c80f0c89242e04584d30c9a09bc12a49078c4e181a481c03f0076146a27dc4cd09f523fe26b844691f70dac1bc89a691ef05d409c45ad930e292c5fa89bc8b5316b404485a891e7021404085b091df05e407848eb82f203ca026c0990099239e4af80cf135d238e134864691bf019c09c48db807e00f430848d7860a234e0e482ca919f12341f9426f8c8a09bc32648cb838e17aa2ffc6190bfd231630a8b08803722e400d48a591422312439c89d10e521be44a886e90d7) (ReplayFast.packedGroup 6 0xfdc201810501c61e2c2f244038a4621f40148027022a14740ca8a6a87ef03ec4408009001a002c6ea8dc70035084e1288aa4838b227444685090b6a03ec4408df9112a0bcc006800b0012219c10985271132100c460879f0da2214c428885d16b62a0c3a98d0b08360fdc1b68cb7116a06343cd879d0eb6071245ac00d001600241dc83b10e3a0d0445c88b5103d106e179836f01ae0b621fbcdf9112a2234179889d001a002c00488670a1203ec44082130a4e100c460879f0da221445c388590ff6226443d887507ee29c420d850d097a113c6a3c40511590fde6fc8895111a0bcc44e800d00160024433850901f622041098527080623043cf86d110a62d6c6858851170e21643fd889910f621d400e81c50eae1d6c3b0841b0a1a144425e80d5089e10041fb87630e820d2c0e082ca9a170d3468541c58da2214c5898b5110f600740e2834b0e86100428282c90bda22b23cfc899001a184c30d88b1117219f430384410b2e1cb438841c58da2214c42c8b5b0ff60b3416580b710f621d400e81c50e8206f40e080411a8d071643d801d07ee105c280844f08a612640e28040842321d400e82d50356084210ac2a503b2009c0158613042a08c444247998d9e2d141da440381f62204109852711322274006800b0012219c44685b51bf22254179887b10ea1c841b886cf10a6214442e8b1315062e1c3a982d90282035c2c18403076a0ecc0c68cb70f3d100e4468df9112a0bcc39086cf10a22e1c2c1885315062c4c1b8885d0ea6050416c80d716a221ec43a801d0696100c53887430802141416488ad0c3e2b6a2c1c5831b21100e6fc88950696223417987210d9e214c4288b0f15062c4c1b8885d0ea6050416c80d701aa0b5c42c87fb01f621ec43a801d196e0a340f283b90e0e063428587990f361cfc3a188ad07f6187c2014d478e8637cc6a34d9b82fe0452604cc23176d20d6179836510691ede14d808d0d1a095a2a8c7b705550fe644685091bf22254179800d0016002406380f302e20b640bb8365075b0cdc40f4213915a37e407d88810a12084c18f800d00160024433889500c2017c2a883ad0e3a1c8445c88c1116a22441b08c091c2d0eb644e888d1bf2225417986cf10a62d441fc85ed075a101444c43ad801a002c00483ad00351546006800b0012187c45c83ad10c10fe64468df9112a0bcc44e86cf10a6070c0e588590ff62c4c5a8820d01f621ec43a801d11720eb444c8405155e2ee428284a1017e02dc3b1875b0e8a01041fc43ad805a009c3168dd8842700a40138009023204740b580f28423366c3a040fb9bf2225444682f3001a002c0048867042622a4108854d075a382c44e80bd0ea2216c5a580fb06c60dc41d588c101fa1ca40678b41114903ee456888d113a02f46fc889505e60034005800910ce084c45482110a9a0eb43a8885316b60b3c0e48885038621743a98851150621643fd8b131c160d341a580f5064221ec43a8027003a00ac16c82d7018e033c06481d9114a08cc1168613054a0ee407d8e2d103215446db85049c5b16245a9851f0a42105469b88989c17003400580091b0e21ca1d6c89500c2017c38e8721117223041d68361116b375c566808d0732382a1d6c00d0016002460486f71032195c36d88b484230034005800910ce22346fc80f50642225417980270056227405e8baf1856140c3098805101a2a0c59082cd059e0eb416b81d9042208cc4424c098b1a157c00680630dee1c4432b868318111e2e267808c84270034005800910ce22346fc80f506422254179802700561c940c48bbf10a2216c42e8a8316961d4c3c582d707720764152822d1052084c71681028f170024005800d10ce22346fc889506c60dc4460878b0e9a15b4621c7150f1b1c9c00d478b8012002c006888d1bf222541b2881f06e223041b7836d06c6219c39282f310f621d400e80630a9a22743c58d870a9e15542ab88a5067e0d2c40c87430b3a0cd453885410e3612e4621478b911a033c6fc889503120bcc43d801d017a03f43c6878b16262d6c5418b8717760b3416c8d9d0a1e14442aa85571b3f0d2c6cf4e3381fa05fc2f04df99bf222f25f8c0ff17e20b6a311c1c90c4538c66e5801a9bf337e44444e19840a18426fcce19111a37e471841c5838a1d0a718c00d0016002441488ad064e0be40e486210da2214c5a88b5b1c620b3c71782ca9c6307245a885ea9c5f050c1d3887b003a099c1a787db095e127c2f64e2d817a21ca715c335052e095a201c4030932113a713cc230a213876016802709ea148423b4df9911a0be470c8df911820034005800906ae387442788b90e6a227405e8e271c5615342af88a90e3e30aa226c103089a138a715c6f70cae38a636a88b49c4f003400580091c4b1b5c40c4e23817a21ec00e8baf0a0a051c24e8e21869e387e3a387d89c3b00340058009063a006c70c8357004e002c01582bd1b962c4411686290702082a588c7351621386e58985049b2700a40138d929c3337e46ffcdbf118137e66fc8dff0e56003400580090e260e141c6838f112202342d08e178dbe206270acaed0855370e3958dc29c27183c4584dff9bf237fa702c0d70a1d37fe0058009001a37fc3884df99112003400580091bf20e3c70288a50b4e3802707c1351c1e152a708c5a31c01383e321833c9c1b)) (q (ReplayFast.packedGroup 6 0x714454800d001600244338df9112a1c9417986cf10b6209c4288b87150603ec440889d0c1e083418f878d17d60db40ef82d697d737e444a888d05e6073c45081c511521c94367885316b6316468588511506106c42d882716260024006800b06c2207c43d8875003a29c468a8cf90e86076c6f982d705b62a942df478d8052009c2ba8c791b9e143a307c1cf038a14a444e888d114222a4006800b0012219c6fc88950e4a0bcc367885b104e21445c38a8306c2207c442878d06da0b5c0ec81eb1bda22c4307856d163d1e364428df9112a223417981cf11420714454800d0016002443387250d9e214c5ad889d1a1614a44288a83083621743a9885b104e2e1c1b0881f00c2009c015878d05b20b5c06a81d91a8e2fac0d581e9059622c419f862b0462183c2b68b1f10ee0b0c1cb83348c1f18ac28684151886183c1cc879e97d71b3c4288b8710f621d400e8d150aea1434539842117d607ba6a3c34b0596097612e83b28f1b073c0e28529089237e444a888d05e62284454800d0016002443387250d9e22744288a830836216c4138b8710b22a5c1b0881f10f621d400e83630fe6035416a8aa50a1a1054621884914e61e3438986671c06329a621c8a9005a009c006800b00c60024315847109be16fc2a788191886168c2d0879f011a32ae0fc860e98871c6c58f869109f12a961b187250d9e216454b8061001a002c004856d0ade142c40c8aa511621c6c3cf86930d0e04d412b833c954b32ac2fe47f39bf2225444682f3039e22840e288a90e4a1b3c4298b5b1a162144541841b10ba1d4c5c38b1310f621d400e82db0a1e14442b78d430aea1e543b7812315da10b43db850107ce2a5421547b790f600742dd8cf906961da65e982ca8ebb21ec00e82cd0eba140a216c0b70ed10fe60bf81a502da0eb60b483ac86c30034005800910e610b445e8df900c2017c1938361112a0d044468365039e22840e288a901f622041798029004e1c94367879910a205fc54183f9022910b66fc8895038a22a421687a5975622f2216cdf9112a2234179834110a62d6c16581cf11420d944288a8305ae06ac0ec841b1a1621743a98b87038a22a443d8875004e0034005801d001200ac43385290e4a0ecc152825d196e083c68a88850aea08c4286862b084e21220e7c1c5115237e444a888d05e60034005800910ce1c94367885d0ea6073c4488365068220d40bf8aa4839f2234006800b001203ec44087b710ce37e444a81c511521c940e7889d05e61b3c4298b130a4a226421681351032153c6a38500885b37e444a888d05e603ec44081c5039e038c44e800d001600243db886711521c94367885316b6342c42e875310b6209c4288a8310b21fec5898525113205742848029004e1fcc1b1817b073205b416c82d71182044c18f86d7041a20642a2854d1a261e941a5842c8fe7073c6fc8895111a0cdc19f87f306e223042d3878d0e291fce6fc80fb038a073c44e8895111a0bcc006800b0012219c45487250d9e214c5ad82cd016e0b2c42e875310a22a0c0ae850910f600741d682d9076605fc06d825d0f4a33e43c1478d801a002c004878c875b37e444a888d05e600340058009076a20d419f83ac8f6f37e407d8881038a073c071805f004e00a408a8db10a31073e006800b001221cc6fc8895111a073c4608371038a22a4391805f034a142407d888105e600a4013800d0016002443386cf10a62164428885b10ba2d445898b5b0ff62a0c41387531a160b6416b80c7022a044c292831f1132083445684050c3e2b6c28282c9039602dc1da818308591d761a58cf8839f073c45c43f784a20cf20e7cdf9112a07144548215039e1694046805f034a1c9c6e38acd0e2622441b183411549085639288bc839f1edc6fc81c500be0694621833f07ee22f46fc8895069a0d2c07d8881113a0714454888d05e621ec0148027003a073c367885910a21fec54182d905ae031c10a81150226149418f8899041a147c20a88ad080a113c22984e108a335a402041cf8a12071445480fb110222346fc889505e621ec0148027003a1b3c429885910a2216c42e8b1316b61fec54188270ea60b6416b83b9018e060c08a81130a4a0c7c44c820d085a000405b8d130a0a0b3c2aa84050ec61e9c0e7442d90f621d400e80db0f061e1c67c87430eba1fcc2708cef08020fec020874108a207a4261842c988737e40e2805f034a00340058009154a0d8c6214aa58a12071445480fb111a37e444a82f310f60034005801d00122a9416c8867113a1b3c429885d16b61d4c16582cd076a0ecc3d2825d0146060c67c878301b52a96006800b001222d63e9885d1bc11e960e288a91bf2225444682f3076a060c1d9850901f622040148027001a002c00480c7022a044c292831f10ce226444e820d0d9e344c429885101b62d6c541878305960b5c3d2825d0356085469981ce8f6f1c7445c8dc70e211e7e3488dea87ef37e444a888d00c20034005800906c60d9440f83350f6e1c6a0e2c3f711820024006800b038a22943cf85891c491e7e6fc8895111a0fdc46083710012003400582f30f3e031c16c87d310ba2c94433487d852e191a3cfc0fb11020024006800b038a22943cec5230a311e2e39088bc88070a841d143f781f62204004800d0016071445285230b261ca438887150542) (q (ReplayFast.packedGroup 6 0x38c4444487d853e21f2718c8ad080a350c3698e1d90a637fe5898ba49bd70edc6cf80609bb322f41db800d001600246ec8e311109376644488991a8622b430f86d310a62d446ec8009001a002c4568899080a21ca6ecc75511592e4626f82a50d850ede006800b00120edc00d43fb89be11c21dbcdd9112222540058009001a217c1a08867115a22746a18061076e21845c883fb1bd60ba4173885316b6235c1668885017a07dc6ff888087f7224444a800b0012003442f834107f6219c4568d43004e00ac1b186cf1a0621744428753046e385e15283b28ed31da40304b9187f60034005800910ce350c016802709d611c420a8433086a228442486cf18462e426ecc3fb005a009c006800b0012217c6ec88a5076e218470e88a91c2e1e7c275843308e1385e006800b0012219c44e88951a8601846f582e910b62d2c70b479f80c20e4c1c8808c876f0fec006800b0012219c44e88951a8622b403080270056187c20286d310a621745a887531bf2221411981fb046e21241528adb1c3602f41648881076e1e7a6ecc00b00120034015885f07f6219c456889d1a86018401386cf10a621445a88b871bb2226430f8df9110a08cc0fd8849083e2e426ecc00d001600244338d430d9e21445c383fb00c2376420a85111722031c45882e905d6080c21a8393011937662848061005a00a4013847108e613d4275852b1bb222a408980c701c23724649808d0ada230434283910e352e466a188ad00c2144463a80c7172138d60ec82329c5b15fc2874e259926228270bc061001a002c00480c701ca1d344274e0b831203f26ffc0e101190fee4448d43001a002c00488670c261b4c42c87fb0f62214c5ad8b1316a222b444e889510ea007445c8dff110a18b43148899109210142f48adb04ca070c70d80b7017a02fc705849b09420fec22b873f1c271d5c0204e0b90f621d400e87430ebe1d64701c73f008210642294dff8c2622b4006800b001207246fc88610c4e21246a084071a530ffc45681c910f621d400e82cf18b202f46944df9979a22b26f6c7270e2937ae6a188ad00c21b4c60186211162321c4424de18ade143a6ecc06100be041c0d2816d05d1350e6a188bc9bab23046e7c0611b9b0dfc6df479f915a185c03082e905ce031c07281d91142107c632440180161e7c2004db789b602326cdc48b1ad319e43224d439a860bc44568061004e00ac60188b11ad222140fd8c3b046535a645686210d95350e6b48d43112935a64288b8705e20184006800b001235a442f830d110a366c6cfc38b06fe37fa6cdc00d0012002c588801a9ad335a444082f11b270d5c44880610db22304625838b05d215b46e44d69861e22226a1c3091111313607285230a350ede0308029004e0d8c1728dcd076d0fe603080271836364c29383f89887149c6c94beb8a822a9626d8644916b1a342d0871a911b0a4c16147f38e361a9c38a47b7863203945b447a581ca148c5a9478d872a1c6a3b4c39b073a02323aec29d040d1d360c4860f817a03f2200c29f040d0eb639783ac87f322640148027114214b4294841f033e313428843ad87161c4a144c0bd109d0a06144828107650186030888886c3214c108cb13155d073e0c4874d038b171c25e84e281f71284280406186c222346fc8895042223041b88061038a22a439183f90fc62d243d2406186c201840e788a1038a22a410888c10aee37e444a888d06e21c8c07d888100be00a401387d10f9a1e843f1850f018e0eb408a4361838a22a46fc889506c21e940308df9112a223410888c106e20714454872301f62204179805f0052009c428885d15061d4c16c80c702260eb60bf83ad03490d860e788a1038a22a410888c10aee37e444a888d06e21c8c179800d001600243078867063e1b3c4288b0f15062e1c38382d70cce143420084150be60d84458822b0c15183e0e288a9042223046fc8895111a0dc417981d905ae1f4c42e87a480c337e444a888d042223041b881c511521c8c179800d0016002403081d9116a0b5a030c75d02da03ec4408027005205dc08980871bf222540e281cf1142223410888c106e222a42bb872305e60184006800b0012183c15f822b10ce1b3c4288b0f15062e1c38382d70a1a199c2f984151c25183e3ae816d01f62204013802902ee045430781128ebb37e40e281cf042203ec440805f0052009c00481a501e60e8c08a811305260a74307c3610803073c0e2852886c3073c45081c51152084446085771bf2225444683710e460bcc013800d001600240158867063e1b3c11888510c562c3c5418b8710921c1c16b85f30a190846004800d001621cc004800d00160d846fc8895038a22a44338725111a073c45082f30d9e2144541885d0ea6183c1fc878d170e214c5ad8b1310f621d400e8d0b0ed20b6c28785110fe6350c3ae87b7016e140410884011b3e0b2a3b4c1cf11420024006800b06c2207c6fc8895038a22a44338725111a0bcc3678851150621743a9860f07f20d8c3c6841b10b6209c5c3885316b603ec440887b10ea017c0148027003a031c16a8115154a05fc0d2816918f2170419b8a71067e1da467c43f9911a071407d88811bf22254179805f0052009c16c80c707f204523c6c88d01f622046fc889505e600a4013836d196e36741dc80c71b35183e44681cf1142) (ReplayFast.packedGroup 6 0x234456861f080a217c014884f061e02f4368802b972a1412014c00b0012003442f88a910ce22e4456861f0052009c0cf8113005620a41868b07030900ae00e871d00c2009c01582bd045a0b941f04185915a0034005800910ce187c5e6408d803a003400580090e4a1c7c4378c431181018e05e840080bf0024006800b114a017c454801d00c6085444a40638012003400588a51172017c454801d00c2219c38f88c11896169c6e38dc280bf0034005800900360184006800b0012017c4378d9f00160034004805f10de01840318885062e0af400e871d07c205fc17480c7004e219c6e586131836213c42f889d061e1b4405e8b4c80c70034004800b00be219c00680090016009c030886f1836213c18a88ad0c421b44429885f113a2d6c0e48c3480bf007402f878b1181017e00e871d1682375c3b4401d9b8a23047148009001a002c4568061076e0074440885f063620a40e48319112a219c6a186210da6214c5ad8bd7103e0614458805f05be1e7c34486110c1210d42688c990c69017e004800d001622b403083b7003a220442f831b1052072418c889510ce350c31086d310a62d6c5eb881f16a20614458805f00c6193c6608dc90dea02326e4c68b1bcd1bd6030801d11020034004800b1a860edc18c889510ce22b418d88290c421b4c4298b5b10be07245eb881f026a0cdc19f8c7c80c722b431086f480bf0024006800b115a01841db801d1102217c18d882903920c6444a88671a861884369885316b62f5c40f81851162017c0318dc9066e04ec044848f114222e26e4c009001a002c03083b7003a22044338d43115a0c6c41486210da6214c5ad885f0392305a6e2c009001a002c4568061076e0074440885f063620a40e48319112a219c6a186210da6214c5ad8bd7103e06144588395117236663938b3297db1a1c38948a78e4e1c4a444c85316a22ee200ec88900120034005801d10e5228632b887b8cea191243ac17101e120be35185e28c4718a45b3401d915a0edc6a18061001a002c00480bd003a21bc18b88671052032e31081c9114d007605e88ad1a8600746df8b5b10a6032a00ec3a701ea0edc00e820d06491006202882f0c4500760c288b11a86032c429885b16960072065c00d001600244338d430d9d007644280bd115a21ec0168027001a002c00e800916b60b3c68581c31c36101c20283ff0e86218406587590c5622940228437020611cc0c4852111510616004800d001601841db88a110be100444a88670636213c44e88ad1a860834601885310b62d2c5ad80bd1b7e361c1a0881f1a1606144528c2b1c360184456887b003a101c20287430e8e1d6440d80450206062445485590dae23042c983950e521c520c2c8ad1a86100444a800b0012003403083b71142217c4338c0310a62d6c18d884f113a02f46df885d0ea6216c5a58851170e216454b8b130c2a083443d8875003a2bcc2828407080a0ffc16781c301960d340a08bed030a36641dd80cd0e820a0c53840cb90f621d400e875f0e861cfc3ac80cb1c1936fe1a581cb05a136de2b7850c9b67110c28f4d93818e0bba694c2a9038e0862448c02d004e2242450c8bd115a003400580091052217c0e48619080222546a18c031822214c42c8b5116b61ec444e8d411bf2127c694489188de11cc27a86308bff0d042ff4401915a0edc6a18061001a002c00483a706320c5c433885f109e20a430a8c0303923044429885916a22c4c5ad8a970802229444888a11181332e07682ee91230184006800b00120e2c448859d1c01224645681c91a82127c45681c91a82018443d887500be00740048c4b1b86332c33388c70bea35b4448889d07ce2a42200c8ad001a002c00483b700c2219c42f8d43062e20a460881c91806214c5a88b5b0c2a0c642848d931182100440c86df18fa38bc167440180c20e2c006800b00123844030838b001203c417784011c0e1c4a6c9c8ad001a002c00483b700c2219c60183a710be0c644278615062e20a40e48d431822214c58988a19a86003400580090db231f41338e2310e521f63168dca87f321f410343b7876e310c4608dbf001a002c00483b710ce350c62188c10d9e21445c388a110b62d2c429806106fe2da4463835702e20fe45d083dd0e6a006a6bcc62d0035310e030838b189635e40bc82e887f3002458983b707f20184621852101e22da46df4c43876e1cdc00680090016213c42f83f91a8601846218dcf05d2031c44e80bd1bee38ca621c0611b9a0184016802700120ba417380f10a2a1644237808d0ba60a441f048a187f20edc0308db31af2310c4504d7980c20e2c625872b05ce1c4c14f8db6914322a41db80611182375417480c701ca38921fcc3b71a8601840148027001a002c00488991bb2184c43386d310a22e1c44e8deb11420fe445485291c62220408c80c71b92324c6e243f9913a22b444c8405001a002c00488671a86376430986d310a62c4c6f588a10a0215344288b87076e018401480271c720fe40cf88b10226031c6e4856d1896230471688191b2601846d9805f001235e471dc1390a8935e6030837f190e35e439c86349c7322744568899080a0034005800910ce350c6ec86130da6214c5898505109e02f44444e3784aa191a6f5c899113a3764309800d0016002443380611bd60ba4072884f1c63))))) (q (q (q (ReplayFast.packedGroup 6 0x24fc333894b128e246c57e891305f6172449b87230c421b344298b51013e027403e807b00fe3514608864f0d862f3c4954dc58b9224dc48d8afd12260bec1b8872303c6252c54386ce9a872a0c16b4afd95fa252a69cc09d013208dc0d98234981706cc0ea4afd8b9224dc48d8723128e2bf433382ff0d9e2144541885316b6302c49f8669128601ec03e807f12361b5c49983710df20e9c1d186570c8a191c24680590db20b6448f80c704a620546a280af19660cda02cc07b00b234e400a8253027134e603e805b102a04dc12a4c2d87e2110a614c09f013a195c3614c0b813e027431486c70dc61b0a57ec9471236172449b872312960bfc57e8be392360bfc1b8807d0df201ec1d383a30b9224dc391807f0e0e1b5436c86d70ada250c48f89330316195c2a08545091a04dc40a82530c8e0cd46a28675067e24fc30a86cd080221640dd8a9717c606e22bfc57f176d02a604d809900b2047408d80a901852ec617f82dc904306dc19e45878e9220842c3473d817a0b42263c4c71a71172660585c88baf12342a045c98bae1724614882c8baf252c2eb86f70e7a2ec44a7872112460d5c36c891e8e7b1cf42e44bb1929e175c04f809b0bc615b42e4809d17621b2c42c8851152e2c3c5c38c2d0b1224bc416850f018e251c36286670cea1c1c49f83630bee076416a8d42985b30b44a74dc38dae24ca6dec0bd121d175e2af85d698e32d9c4894bb585fe2ed41898c709b4b249c6cac61f080a34726c3c30f1b0d350e177891a9a5709841d94d25828e0b32112c2ef044a0ba268ec6cb159617b2678c1370675031608780c4991330243654c61827e311e6b984e28c4b2004271421b8ada15bc67840f9826e1522030c0610c2618946958927191224ec3658853162624ac063840518c2245a030cd2b124e3224623893f0c4a031c68e86cf10a22e1c42c87fb0f62214c589893b0316187c692892b018e230c04d8099011e21e4202850d0a02141420a84170162051469e8115121e033c07c891b08ae126430681d903f6244c030821a98c3026c04c8505016202f46304d1d8136026468e46259a56249c623893f1912142404e809b013201ec6a18da50d961b3c31282f1177a244c4878235023a046c0fd8d949b4b01f403d807f184a15fc2bb8d251266157c49b4d9f823a046c6cac0a901e5350e3098c89031634946544d2b988e24fc3bd809f0132017423a847707da10425c7cb8f0d9d349604f809b0ada15dc2ef89369a3b0bc408d8bbd121d34165c38bb6988f062c68289370aee311c682cc0b0b91311e644893b180621445c3885316261be4284807b00fe24dc2d8807d00f601fc495850d188e0fd44ad85010a9e33c62a08932955b11d45568476999b111c1f8864499131c7438f85c9126d310e15e86c08eaf0d7c3e341bf90a22a0c16d80d5019e0b5c0b18859152e1ec42fb841f051a29cc3b081bf0eae34923aec2eb0eba0ba260dc2530c952a6e31f8277153622625e6c3970d1e1c6a5cacadd0be92de625a815900d52d560a4813a969f18a45a6c1f90c112c761c7871496131cac550c693153f0e343894a9992360044007801310d52a2e39a82bd0d91208e05f89031046140a544c90f0022004c007884e94ff0bcc16b4903830e155c2e048f387ce1432004c0091b4923be0048d9491b7002468e48c18012341245ec0091999020e00480829173002447948b180122c22040c009010100ee004803a810b0024042403d801200f2456c009120500fe004803e9153002446d489d80122d5244cc0091911203e004880e912b00245bc489180122d3a442c009163922060048a9880d70024035487d80122a7a3e3c00914fd1f160048aa0808b02f40c48dbf020634ac3ac80448f3f1f144a3478b9b7a140a3b4c14d02711bd60aa81a288030be43e343b78aee16fa16fc40707fe2a22144c009007a00fc30986151092085633a860a80bf018402f808d04290a1628884c30a1d017e2f588cb00bd08566788a71043209843a1408d83c20a142fb4061838e017e0df8a8a805b07241674029862e0dfc643402783860b3a00ec38b001b0c5c176400b819e03f2004c00900160034030801d0052023446088670e4222e44378027062e21f2013c00b0012003404688c1003a219c42f80290e3e22a445680271092185402f8829061a1b4442c8851152e2e1c0168891082a17d437e850c805b002c004800d011a230400e886710be22b401388490c2a0c34368885303922d6c38f88a90052149c44e8c35109d009e45e808d118200a445c8627004e19d4714402780160024006808d11820074390886f10be1c7c4548029004e00b445c84f508ee149c427830f115a1c7464b86bf057a193c41481858c42376a046c01d0e3a0184006800b001202340c288a910ce1c9445c8ddf10dd02360468185917a018400e871d001a002c0048215117221bc625838b03090236030805f0a12007438e800d0016002445488670e4a023445c886f06320c5c625838b11de1c4c1778685040d00a6006800b001221cc44c88ad001a002c00488670c3e1014030802905e21b444298b130a0a085443783190512217a10ac01d11721c743908725118208544544029803a0034005800910ce22e438e808d115200a444a8721118208566eb87691ba506166e8871280530034005800910ce) (ReplayFast.packedGroup 6 0x1f403d807f1296351405d885316b60164309861500b624fc4878bbd1286016402d890f06d6246c4a589470c3e249c30a893f0c42244c30980bb10a22a0c04f809d013206ec3f2823103b22fbc067892f16c210dc33a882d08e901664a5807f00fa01ec6a280590c1e244a02cc6d9123e01fc03e807b1a8a252c10b890f061e02ec4288a8310a62d6c02c8923013a026c1ab8815123629945e280bb10a22a0c03f807d00f635144a5830f0316214c5ad8b5100b2248c04e809906c60f1416b86f703b2193c4958c3503762ee45f4823094cb01fc03e807b1a8a0d5c40a891b013a026c04c83d906c60b5c0ec822d0376250e61a892a902b027404d831706fe0f6210bc0591246027404d86d9123e0d5c40a8913063a085c5e0481580fe01f403d8d451296183e36c891f00b2248c1ab8bc3125602ec4298b5b0b9224dc38f808f10f2072460882cb059e347413380bf089b127c7104217929601fc03e807b1a8a0be402c892301762144541885316b6172449b871f013a026c04c821703760724489822d03b20b5c16d8363018e0f6465981128803031c5974217813a026c04c8401059e0cfc05883d91866044a05dc07f00fa01ec6a2894b0b9224dc38f8bbf121e1b2c02dc94b00b2248c02d86130c42244c18e860f0fc90186078875c80b3172449b80bb125e15dc391894b00c224fc30a86cb10b6209c02c866f0ce2251c3338669128630a442c87b110a22e1c10b88150b8a170404788790a1a2edc2f9892709c618b4400892b1226113467c48158c2a172449b88c3011e21e40c381830ec21d7c28685f3083e249c3168913089b0c4469442178c2a172449b892b0aaa073e2038c5c8177172449b87231296018449f86150d96216c413885316a220544878189039e17a405d849d19f502ee2e489370e46252c030893f0c2a1b2c42e8753102a243c189818910a62d440e785eb17a6216c5a580590ce219bc461808f10f202ec2be870500f21d841dc83b50f7a1d7c1558143042d02ee2e489370e46252c030893f0c2a1b2c42e8753102a243c189818910a62d440e785eb17a602ec42d882700b219bc04788790b8a11343a1880109c61124297444d80c224fc2e489370e46252c30a86cb10a62d440e785e9102a243c189885b104e2d2c02c86710cde230c0478a65150206242e28d63089929962e489370e46252c030893f0c2a1b2c42d882714c9073e2e489370e46252c030893f0c2a1b2c42d8827102a243c0c4831310ba1d4c02c86710cde19a4461808f15fa2f9c32a81cf107e1d84532c57d120624aa05dc5c9126e1c8c4a58061127e1854365885b104e20544878189062621743a98b4b00b219c4337866914ca031c07e80bb15fa2ed45f3c26104ce0eea5dac5c9126e1c8c461808f0caa073c41f8d630afa1d8257ec4a10936171a0e7c08f10f2211205dc3130b9224dc0c486150d9621743a9885b104e214c5a8808f10f217ac2f48bd31256101427f80bb080e35cc0e74a658b9224dc391894b00c224fc40a890f06262bf402c86691286251c33383a70a36105463a81d90cae30a403f8645185a18b419282ea902b0164030893f0cd2252c57e85c9126e1c8c0728a65176a2052532cafd01ca252c030893f0c2a14946398926902b1854365885316b62d4404d8099011e01f403d887900fe045408d80b1063635146df8913039230446a082d10e9b127c1a6884480c30184497894b14ca2bf402c8667102a172449b87230d96216c5a58bb5125601f403d807f1a8a1d3428d8437124e2f9c6388dbc979f097c1554a6580c224bc4a58afd00b2199c40a8a65124e2f3c48780e518e724ac638c4050b9224dc39186cb10a62c4c28284050b9224dc3918afd0136026403e807b00fe02c4089831b1a8a244c5fdc1c91a392f9e20285c9126e1c8c015c02b0d952f3e030892f14ca172407a852e94cb01643338d35128d01864a3894b00c2172428480590cce2994313852894cb30a441648158c261884638405995fa01641b5c61306d624bc4a586210c2a0184489893f128e31cc5b3436b86d6252a307cd3903a90dae30986210c2a187c489893f14ca249a02ccafd0b9224dc39186f91186023c03e807b10f201fc307836306d60dd41b9891f12961b2c429885116b62e1c5e785090aee32a42d886d7018e1b54499818b0a1a250c2a28541026e123440a80590352320c19a893f067e3514539830901460b325e7c5c9126e1c8c57e860f06c6252c3658859152e216c5a583a700fa01ec03f892f12563514184874d05de0ba40ec85f7127e07ec48983250392347c6d2474d8b9224dc06380e50e9a243a307c94b179e24fc57e85c9126e1c8c03e807b00fe1b2c42c885110b62a5c5878b4b0bea1c1c20a856d0aee24bc28f80c701ca243c4958d4503120c4c3074bcf95fa172449b872300fa01ec03f818b179e244c0fd894b0d96214458786d50e0e1b644a186d70ada15dc48f8933125e15142a08137091a24ac4ad8059102a2f9c0dc8927037636525e7c5c9126e1c8c57e820d179e21c45a4894b17c70c446cb4bcf8316172449b872300fa01ec02d807f0daa1c1c36c89430dae15b448f89330a8a150409b848d03ae205402c8bfa95fb172449b872312362bf448982fb179e252c6cb8851161e2f8c4a3483b85f618640f185f710761f4c6f24bcf9b8a)) (q (ReplayFast.packedGroup 6 0x268c36b89950abe31cc36a899d0c8e0a646a28bbd1965352639986be957f04bc19d4a9b97d22144587893f13460d8c60886d7132a15dc38386d90daa199c4c5899d1a722afc323864d0de22a6c19d4abf85320ccc55f8d449a730164377888119f7092c3234c7199f634e4292895319f614845f48859152e26846a2817b02ee147c5988415086e11844cd8c710cce17d430a899898e326846388997182224fc4d18be906c61b544ce885d0ea6267c32b86bf0d861cd41528d6f131933ee69c8d4502f633ea69cc299054224fc4d186d5133a31cc3234d238c2a266a67dc1770a3133d6334899c925718b44954c7186260c0c4c683891311315e181898897d331c462b899b127e268c5f4899e99c705ec659c1730a892ef60bd8bbc98e331c4639c93f1346267c32b8be698af304462b89a098e3268460886cb0d9e267c3098c7318e226843048607053a132c6a28cb307122d9c66c4cb3927e268c4d0898914b60e0c5e04c7b8e72310a639c9a118221b3c36586130d7e1b0c1e48a5b19b226245b38c719336315e6018998927f24fc62b85a1132a30cc49f8c5709a61c3c671864498af24fc0bd8d4505321c3c62b899d19c6191a62bc93f02f635141cb8c56927f26846398c591312306452d893f0e221c9c4cf493f934231c44cd89990c2a30443668851170e2a0c42c8a9718e631644c48363122a221c4688667054217d46a2841502ee147c4c98af3127d31ce568899e98e32c7c4cf4c59873a0e6c6a24c2d8b2e30a63418710982330444d1871d185a30a438882a1133e19dc568899d1a8a0e6462bc6dd131530a64cf8c2d1852268460889a3185a05ec38e898d0e4a265c6eb858d1a8a265456686df131530b660889a30e3a1c5438984db185a267a627c62d0d91309e17382ef05e2031c6134c338db62672157c2af0d8930b634286771a8a26742d186db132930a660889a3071e0e141c6898b1a8a2b442d086df132930661c7838d1a89304638e89a10e3e1c844cf8997131a2dee5f28b7a97df0aec1f14b7b8daa1b5c4ce8b7b13292fa633a8be78daa26725f2c35717812f8602c86ef1b1222725e9c0590d821afc15d84f3113a221437b40e981d202025e5c4c91a912f260bc817b05d12f1e13482be978b07dc5c14bc382f6182430384d70b912a6e02c8137025e04d42458485091a3514035885f049e2a6c32382a1191a09d419a4a9b80b21234242812f026e01ac54d808297831b644c54bbd8b1635125dac66910752ece2538490974715bc2df4b4f85e62fda591c9cb039225c2583c54b0a82053c09c4ae9815a04e2572c0590e2a24dc38848ef80b2003c4774adf8992128c27c4ac583ee0b9a540c0bd060e382a0d3c1a5034e0544023811891330164128889894e70e6c4a54a658b4a253e346871092971a3c389494785421a624a1c5a50866145a49fc42518b524ee23984750956104249bc17714d524be02382369257011c11a4927853e11de02c8476924701642d38cd10022003c54c803d00760bba34bc6531b5d1a5634a808b0d2d0b7e01182de923f00dc539491b8df2342248bc61b18d1244e1868c108f7f0bdc3df45ff915e33d2182c3050bfd243e1828c5887d31864465400787d2001a485c4db1215230e3908c7a91831a045a748798d0e184243ac3171bd121be14b8d22905b13446164815815a3682406c0590022003c00988488f3f0164008800f002621ba3aacac50c1d1cf605688748c1f01640078013002222a22e4c05915bd11de00888c080b3016449d441d8f2220321a8c37905ad086e17982ca842f060c5f2418b872a0b9a054c0170271027e22785b7176d02761b88a7e80bb0764591405980b2253c5f0805c8133387c1a8408f95d211ba03fc2530c8d01764a58059129e1e7c4a5805d128d01f60f982e680f70054061405d80b2253c04f809d00fa01ec03f805d127e2b9433e86290d8a244c3278ddd1a89017639e885310b221445a88a97170e023c49385f100b2253c60c818b013e027404c807d00f601fc02e882d1a8a02a420a821b085e17d4208866708ee1b14316864f0c1d02a604f809908ea11bc31683f50eaa244a047c73d10ba1d4c42c8a9710a62c4c5a88059129e30640c58217121e172449b88c3013e0274047807d00f621e403f882d125635140548bb915b607245e581cb0386193c48986f70d8a0c7418d833f0cce2f24491891b0bee10743928281016a060c1b783b48e7b01644a785c9126e1b443658c570e4a248a10bc73d156e216410b893f1296185462786d08fcb14fc19b4283876a0eec14182aa8ef719dc3978775870a1c4a39ec18b1256251c02c894f042e24fc4a58c4f0c2a1b444298b5b1832027c04c8775124e1cf42f4882d07ea11dc3168913193a245a39ec059129e1c9c03e807b00fe193c5d986f70c5a0cfc4898d4503921cf23bac92b128e01644a78727042e24fc4a58c4f0c2a1b444298b5b00fa01ec03f8bb90c9e1bdc19f8ba31a89183e64e8912843710542e4893700fa01ec03f892f088e14341f8821a842f085c493877b042e249c02c894f01ea2f1c2e4809f013201743038b61086214ac208847686d71cac1cf4217928e01644a7872700b2253c4a5867d042e027c04e86c70d8a18a43278913062a2c1c5dc892a842f187c4a540bb835617aa04dc38b1705016e33e877480b3) (q (ReplayFast.packedGroup 6 0x103c033846708d200541b186130a8215242cd858b065e282c37b80c315361c7439d83cb078a0e9c1bf811d1a97352c6ff818e9d5700642d0854108fa10420c7c7cb10a61b2c4dd8969031e2872754c35b00d53a9e17882f905d62a62752ca9505ad3a8e0358ea1890a22c274fc29d07453a760b880ad01e53a6e30a85f716161b325abc30f16ad3a560f0866d0bed39a60088e689b171ce46c54aef85621fe61c383e089fb0af43148234889f1bdc0348a5713fa290c202861f1346153426f84f709fa133426582110ff2214c2278e950da22bbc5254e958c3e1b44723841f061e26f450f896b01ca147a577c6f705e2295c74a898715de3a664f5830913453a5652b830d13452bbe25682bd0c520f8c66285db09ed06fe440835d0aca157c463837f026a0f6c1ef83190345058e0f18859152e17dc2628851150606fc16d82d7051a10a40b18aee9ce71a1c38d4e658b4a169c54c4e5d8a2e146421f80e311dd11460c3818908a1393e21b8e4e9c9b169c2d2847699a31cbc3894ccb81ba0c92659c175067a0ea413682568a2b32cc2d28cd10e1a1c24491820305de332c28a8b3499a332cc2d285a719a203ac0078e49873634fa668ccb30b4a169c66887130736183a668ccb30b4e1a4c33e8cd11cba006a659ccb31c923a52659c0151cca32cc1cd839d1cbd32ce732871b0c0a32ca724ce490e3639346418e730a3d39261cd839d0e16397472f860f010a392474bc2e50c213a565b287150e223a1c1cd839d0cfa3974749c00f00353a4609a880c9d1f0394291851d16821c441ce8a6a9d1b0c641764e8b8d0a229a744c1f705dd3a1e1cd839d00253a160fb82ec9d07165c6fa4e818c52006a724c0130872392273fc39d01ce0bba6fcc6911bf12bc60fd8af09cfb14541774e7b873a03841764e79891a1912739c43d007d39360768e4c9997332c1778cb31c9a39cc01d4ccb873a332a73bc43f18fe0e441c9860e9ceb03b41c482ee9ce710f43084e7186fe0cda736c1fb062e18a47364e6f910a1bda736c7f1190939ae14986c49cd3003c00988649ccf136c0bd82a100210aa612e82a904393996075851e9cc719fc34088ee8f4f1e9c3b14e61891a373272fc43d087e003c01f4e5d8402004434888549cb7004c007801111493966392879e9caf003c72ac0110035394e4ed8725142539463418926858708d411982710585393e315860a9c9b1a4434988ee9c97013429481189c93334428f4d698b1e35a26dacdb5019e30d43df85570aaa2a040e58e209c8f185417c86d09c8b0c645b44e438c522a2a720c38f0e2538fe38f891a9c7b19a448b4e279c4e1b2a358c6bb0d6209ea71cc5450a8204bc242806a9c6709bc437478f86b21e3a718c729168138be717895905fe2552717c3130606269a6d5c5e71b561772716c6dd0db6271a672c60919ca1832024c04908dd093e12780108e1f0f0438785e29c531a4c389435586aa0d4c0354e2586b60d640354d2b86fe0b9a17dc2671a550976131825c83b70bec0ed8de49c470ccc6de4e1f8cf219ec0074e1b8c8a192c14d867910551d5e3ab897d0c3a28ea3abc6150c4225fa02cc0590ead2de602c8b788013016400448db80b2236a45ec059117922c602c88b080230164008400f80b2003a009c0590025334602c8cd098ff016463f489d80b22272407c059101d225602c889491230164448488580b22212440c0591101012602c8048809701640254a6b80b229aa035c05900d521f602c887c8f8f01643e347c580b21f12708c059066a0cdc125812f00d5383616582cf0bda050c24f87629c1718540e585eb1c0f099c1654e018c4e19fc6fcc4350c1537de02c8477001e004c008803f0c1537ae33e805b0c0e10d42e44de98c2a17a2553c31b154d379e13a81d49bbb0c6c6764ddb8e5a2d025cfc05900262e7a3e0c0590b42168c3e04dd9921e1d0a69fc713124e0bba623ca5506e2279a590c5bf1ac6311a49bc0590f8e191a419c5170a3e1494077482f80b201ac44084810a81151e02c835b06b20cbc0358881090a151a350c6a1105d20ae02c80131a7d1fc602c82eb0c1a24dc30447d789aa1ece2a58b050a8218660a78ae8875305ec3f8425f85ea078c30c81c90bda20ac4198add15061ecc59085f70bf20b5c16d808d04320b2c16784c502c6097c1d481430ec21f5a6eac017002a104403481d4906f1c1c41b85f69ba71b5c5144dd19456373e36b8a569b9b192c322829b04a9372e02c8011001e004c40f4dc786ca371617f8c5a9b7b0a6412a4daf93ca1c845274da5937e368639089d29ae713441f8848e9adf006424482569ad30164242806b0ac204a42a24af18c562bc2659c0eb05dd2fa6349871a95d305c45744bbd8daa268a54dca9b177a24fc4d186d7132a122c5f34bbd933e2ef454d893f13461b546b4899c977b24fc4d18bbd00b21bbc49f89a30a921b6436a898b133a04bc3e34bbd8dae265254dca9b131e26445f48853162626645578d6f0c9e32cc4c8893f134615342a78bbd132932ce6598d6f93222a6c4c78be910a62d444d08bb9133132ce6598995132e24fc4d1864f0abe2ef66718d4505420a645de4cb3927e31ce36b89a298e3187c202844e977b191c5f34a9b98e2264c6398a9b132e24fc4d186d7132a0a846a28bbd02e6157c2a24c7398e2264c54d8997127e) (ReplayFast.packedGroup 6 0x2a6c06181d304f60f1c08a8f03031e2c4c2808a0a9bff100c74f8610858b0d641c8837f058a37fa791cf230a2d3b4e1cb80130b421a4426e46b1872e1684009451d93660be44cc40619e660fbc485811711020184170c24b0c950186485811711020d642b2855f0962104c316862708d2119c7778f3307da0fbc00c83f50d7601841c08f190026136c0e9854b06661ac2030c3591da6184c79c851d0746006400b8393034a030c170832500c13ce614c8293072239ac13d871d03763ce45208a57149e261452489bb176a27a279ccebd1a3a3ad2358c6b104f639ac3558f3789ba004a769c3970732004c2d0868309b91036316840c8d7705ec769451d8d760e8c0bb817b0a391aee1c985170b36004435d4f358b3a145a799cb3f022d3cc676c824b0c8e192c245869a9e5f31744394f2d8666152a795c17711dd3c5e78b8a529e530c046a94f15802e123478a4f2794aa28d439189e6971b2e3452a4f258e42279a2b0c56100d53c8e0bd859b0b92004c15086109e37022478d4f2185421c42783cf071e3f342462e89c29e3b06e40414f1798ba282a58bc4db0025242e58b81171e2e14e4789817b167e006448580129e2f3c5c08b4e6b854239aa78dc08b07493b4e04481730476152a58bc11707ea256c59f80171da6152c3098b171de93c6615d8ef6971b279c3908a52962f05ec440854d0b42004c743829905260e34379827b03762a6c5308b17141a2e345204b178da2214c5a88b130bda14045024ab7940a3174520483190622adc58b88590d9614045064f1792b62cfc00b8f158a963b4e0a781730271082617f86cc822f082408b895b0c960ccc2a44209822e08244ad8ed31e263c5448585409e2b256c77c4f1385421912591cabd16461502788c00f09a603e2787c865114a218c4308e3d10913c1e4e98eff8db2295a772c9c5183a255a170c11505c20472767c6d913a1352e68489d499eb1b544f24c8181160e7a591c23b07de021255acb23131522e667a899a8e9726f417c89a28d77166c009800f1159175605680f08797119425584f6822f3b3c4ad85411dc21c342ea8ed304120d8c1fa86130d76282c3a583a706fe3bfc39b83cb1536152409b8ab51172004c2cd8e9d1902045c233852899031c746a548b9881e22e423388ac8e971504770870d1da61cec2c5874a8d773b3c4ad85411dc21c3438e856d0baa3b4c10487350d4e1aec39983a31dca0f9400985490b360ccc197812f156a069454d8c81081618b40358dff83a609ea640ceed06c60fd430984130a52124c7838c811e1621443658dff149e3c364fd8a1d0cd231a2785cb871e131b5475fc9f71d7e2912640c8bf13d6295c50f8a4b13fa0c246c68c809e0f184c3148611009a0b9408a88370daa27dc4c08a09147a3b9e03189649dcb256c20784670a9204dc45688b89dc33b8437b474b80263a4a2eacecf12b63b4c776820906c6022c150829d07020e5c1c885490a8204dc197856d01060f9437b8ab5153618445308eb314aa1cec772862f0b9a175474e84690daa045450c89e5136e1d2c4b24eb38e3a15b477683f50c261ccc2d88bf3018e1d3c28d84670826124c76a8d8d8d9a214c42c885110b62d445ad87fb161e209c6c68efb1dce1c1c36a8eb3141227942f481cb1e0b342c4224efb8066290c5078a51147227ac68e86971206070c3af873f014600aa530ca6113760bcc4f44a6194b629825f9cefb0daa293c5f989b69df7295c4de8bf397e61b2a767cecf1df63bd2781ca5514a63c0638f8a349c7f27445298e3f14693bfe1e283bd0ded3bf639a8ef7077e1bda77dc95b1da629ec77cc54911bf004c00788df08213bde39a86c49d9f256c2a485411d9e3bd677a86d90daa273a77ac9d51de71b745284ecf810e0e3438680a98dee31dc0a680a9082102ae0558ece9de3103c209801711bd3bbe23284ab08253bb622c83ed081d3af668e8a429ccf09340dc4dab872e0e6400842099d7a082400c83f50822256c207806700d212ac233846908b215040bd8e6700222cd40bd801107220e5c1c0824d0b9215b460d801506c6184c06181b90376075c114862d1dca16c407981191b561c7452a8ee71dd23bae4f48a1d13761d2c4b44ee99c5e1b32773c85310a22d4458785ed1d661c1a772c5890a921cec771c32f0ded3b8619785489dbf1b545264edd930e2f8c4f54edb93a6270c6c389569db30a8414c86469d7b0064208895b00ce3af276bc7390d893b5675b8a569d7b3af4769c17b02e6150a75ec0151d793b461ce839b00213b3e0a581389d9b1f845054ecb8232046c0a880c29d9328c44e689e31336215c4b147e193a2279c4cf8a350fc2259a763ca531d8b1b2c761c8531626282c4cf8ba512cd3b0623384590a2d3afe5db8a1884130824044895b002a006420880671d7b04e42a44ebb8392260275cc96f0d993ade36a8a4e9d6728f43348a3a9d6333643694dff8d962922104cdff00320fd4309841112b6103c03484ab0c4e18b410448379d62268a104cc1b011615242a083330ada168426d820903ae06e2104c36303b208241bf82bf0d8a1c7454d8eb11d6620dc75ac6d5147920de41b866913022fec5274eb3949225fc5fd8a3a9d63295c4c38bfb14853abe52a8a1b0aee28d2756c50d19cf339c5234eab943a15dc51b4dff9d5600641fa841112b6)))) (q (q (ReplayFast.packedGroup 6 0x2a471c824b0a8a04d42a0848b0c0201841fa8613066a2af41a98275045622f464680108457219c42f8841109220a475881c91ad508a605487bf045208ec38e822b1a02356437b835906ae103c777862d03ae3dac04584db057e1b1211dc2291e6608ea452c6cb1e16214211dc23b07ea184c232c8371d6e116636a8a3d133a2fec4c042a383763daa115c0a90f7e01844524229847602a43df860100c218c4317869508ca08a438e86f706b20d5c7c08f2712b63d442c5854900220cc40f882a3044e06e2114c6010c6208ec05487bf00c2184c452856d1a02356411486f7066a32b444b8e670b36162c52a873b170626e407986cb1d6d03ce079885910a22a5c5878b8714361c1c28786d505aa17dc52242298152018430087bf047622946808549025e005431786131ab2030c1ab8331067e15b422c846908ce1a5431883f5045606940f9884f0b36146c008881503e22cec1148e6683e707cc1738229037108ae00a80c30ada184c2c585890022063c0f88e9d054608ac76581a1109d22967c0824706b20cd211dc8a5015208ec09a87bf00c22c8c2d08e8b00212c8e0308f38914b02a411d812f026a1efc00a860100c20fd430986310c5e119c23484591e6a3ce42b685a10b1a00441268335067e37f40d280c3031e3a744278115182229847a58a52909f3a744cf8f3b022a3d2476186cc8f7f02a45918d0101f2218c3df86d510c91efe05480611646340407c885f1efa15240978085007200ec6ac856d0b3a163445287270dee34fc19f8357081e21cc061886b0f7e0694233884e9f0315042a284a5025e01aa7bfc9b706e227927becb231a023de607c801a90f700ec01e82f105f20bb44354601815201843008cc11b9221ec7bc825300223dee09a833c90f7189c314887a9ef302a400d895b01f118063008627081d3dde26b84db0c21180605480610822103c4ad8eed00ce01a423384690c5603e46ac85410186075c300801b1eee282c2c584db0c22303c656833f06ae0694793831f023a267c7bc8a4f1b0e25927bcc6d514a93dde73381ff002118062d0801b1cce18044544f758f7e21aa7b9c94d1212290c4c389a304be26f27b8c86710be21045fd882884430884151484d8e7221327b7c9e306e226d2427c115109d3db6129833c9ed700447338c8d05221b120fec01103fa399a5daca0712ea27645048bb51355311e62389b89ccf399c0084f69949e27944db83710f313d9e3228f470d353d9646c891d139625c44e6825f13493d8e10182e69ec3339c50d4c2f9e8e2fac6174f5f93c60d944da4f5d98ba27625edc1e317b5027e50786cb10a22e1c42c87fb143e317420f809e9eb72c2c5c04f0f8022003c7874d0588ee23bc17648059496283c4fe8a1f0a0a34144024f5985f2267a7abc0ad0075348669089d49eab3aac52b4f518b1e3d442a14f5382b601aa7a8c1690bc53d3e15b83de97d7122c5f5400d807600f40064aa589162a927a0c0891e82167c2a24f4d9e7e163c7a085449e7f122c2c585409e3b191c4938f1d0d3508ee2a285490b4208ea5d2ca31170227c24b0ca03132e2e944b0412d801e04b479f4dd99bb229c264fc14d193d3bae0fe82ee93db281c4ff8bb713d93b96032812d0106095276dc0bd00553b1e67089349d3f0f6c1ef831d17411e9e76d898a839b1e9c0e64e3f93ce0d944dc41458056051462e48a98c1e2cd445440a9967e02a40448d59047612142084d859b0a1b32199c3331dd6295a199c33310a23ba2199cb8706661b6450f8b17937a30744b543339dca2692054c0a9167e256c74f854081532cfc58b80a90b1a3bd2054cb3f162e0ccc03086131c7e18bc318846708d210444ad80670a9202ac77a8ae9027215b41fa85a10b3a0b140c78dd51d8e1c7460886f701521c4c19f82b1053e08b4178831d1e963d264dd8a1d1e9228327a5cec30da13b1e763872b05621bdc389833f053e08b418e8ec51376287450689a11e931efc4b44ec7834a3b1a71fcf490666103c3158e3f14a93d2659f8b170666168411d854901560fd43098411081e237c033846708d22c2457480a9034a1c74763c1151d8d3d1e322829b0c95255617c830f12a93d1636c89ca9e7f3cfc0354f438db2273274fcb3f0822256c03380691d3d3d06043869b1c313cfe34782450c8d063e0c785d583ee0b9c177831b0ba93cf634981f90c213ce638d8f390a813cee530899e9e73135411d4f338c5a103a199cb3f066610444ad80670a8215246ac86451c3e23da791c9bf06e2269277cc24f0c8d3b4e124864a9d3f152447b80151b99386609481331c3201aa665c2ef05ce332c01d4d6b95963502055c5410156152243dcd6b10f618ca70ccd1101010cce1998ef4815705d40554dff884a143258bc95b0a81242e36c89d28d77272c55a85ec8667018459f87f31d16256c2d185a11df10b160078138831f11dc08bc8ef05dd03ce5238669149901864858f3300c20fbc3258ed914de0ccc2a5817b162d018608b84b1082611a42338eef00c23ccc1f683ef121615341fa86130d7622042af856501e618c41628dff01723c0c0c74dff9e4e3c5a162c395070a2a6c5308a0b14da294a079c0190c2618ac7698f2301e616c4505808b09b6063c793837f1c31063e62e8a5281e73c8c76983590032005c1b186130a960ccc16280f31bfe) (ReplayFast.packedGroup 6 0x158226eced909b91a56416851e89bb19ec44c4487802623bc6d942af86fe3a32055c3810155090e0de81dd0ee108862438012815321ac42488671e5220a2030c2af0152153403083f50c2608841214459802604d42a542438152157c08a84b10a9a0fd430984130c4e3c0c78b411581520abc2a6806107ea184c08a82218fe61c5438e8f16822b256c05484b108220abc2a5855f0aca220400b854d00c20fd43098221027205a408a86311e2e1c742ea88851e9d04564ad80a909621044157854b002e1594110813902d2021c2af8d7f0826119c28b8ae9110200642a6806107ea184c3168ef5187e29bc54686ab04da0f7c08a85d51e3e3d52110c95b015212c420882af0a9622047778d7f00c20d641708135048618c434a84dd00260ab4110424392b602a42588411055e152c09a888105c20d64193855f08263bbc6bf854d00c20fd4309862d04860cd41348459037e0f6c17888311822097c4278f731495097e48289491492261412f8a40909f1c7c5368a02906320c44278ab718ba13342f644598baa20dc4188459109d102e36a840a909f29244c28a41188a2682121c6a704860cd23f2c8fb1a411efe5cf80111e5d176e2ed83de8e13293c62e8a088487090c79b440b8aee28620e9c355049632840e982bb06aa09ea1e5c35506710abe15780a90abe1594440840b096201841e5871d0e123c0c2d085a31c52004a384c63114a61c747808a550b42168c00982ad081a180644283df195e0f6a234ca53081b28d439289e6879702a4157854d07ea184c78b433386b22b52157c2af01522204199853b00c21032157c0a90abe220420585a10b461c9c1e580130d0a0aba206c23f1de9097e12f89ba8667102c00c8017015214e42b684b100c2184c5378a8d154a3d1c1f683ef0026168c0bc816f081a37341368269022a3d9c209862b06661c741ef85d4866715341fa8f06822b37340328613187e19d41ef84130186175423384690c5a045410382ef06651036125888088172cfc0544247848e0cf21f7c59b0b3e004a1f6c58b0b1e004a1f2c335051e0f6a079c9f7130226747738a0881570ad41ef40a981520fbc2a080a907da0fbc00b806107ea184c2b680f30a9235640ab80ab11ee1da40a486f70e3a3bc4233846907ca3bd42d0859d0e561c2446f840d0c22080c205440d8c2618c40c7840b9d3a213c4cf811513a23b141a089e887cb1c9c77a40f381520fb41f780610a92356409781571dde03cc38e86f706b20d5c035840b081a168438980130d260f92206c40d171911967928a54881b17542328629081911962ea861308ca18ca2eac4a514ae27a43918a36894b1294390871f13bd129651c872513d5119638e856d0b16162400982b30d8a199c2328a4913f631a450e44658fca36bc39089d713b638f44f140f381520fbc2a4812f002e030c6ac856d07da006403083f50c2603cc2d0859d0b1a004c74583e50d262c2479e86111b6218d40e982970522080c23384690816213c252806a87cb3a2c3178631081601ac1ac82ad0dee1c2411040f381520fbc0ab80f304773b7c52a40f3815203cc03483ef1dde055c6ac83ed00320184232862907ca08ec340861105221b9c362423b86ae1b9c11d44cd932207244ba440d8e6610321f2c6f70d4e38ac30840f381520fbc2a4812f02ae35642b683ed07ca006403083f50c2601ac209825906b2112437b83350486004c25c84db0b36162c2668a0b1e2e1cec52a8a530d9603cc429885110b617c4315861116262e1c413820514363b1c596850f018e1434722842b12c233e43f740f38c62184c365885101e62e1c4dc8a1b1aba0892266c62708cb02a41f7854902ae35641f2806107ea184c23284930956102c31984cd067e0d5c3df80130baa16c476a88a51d12377406386cb10b62d2c3008a0f1346361c4b548a58ada2974366885310b62d4441388a5129a22fc4848a51141e290c4d189eb14723af4481869703861d8c6c08d84914b297436a899d116627944db83711b1a2fca2eac2b30ada1ccc2c486c50baa199c76a8a5d0d9a21445c38ebf0daa1f964fe8a4b122e287a3dfc56d0b36162c3df8a4f14ae3c3452447bf914a27f4525809f1471133605484650816124c03483ef02ae152408f8d590032018437b833504ae022c76a87330b621cd43198613099a08946ee80c70d96216c5a58601141e268c4f58a39150225aa300c6d5133a28244f28a3315022592266c7330e6a15b41f283f50c262974366885310b621745a88827099a1b544a688bf1212283c52189a313d628e475e8efb12061a5c0e18763085a1d12266c735133a29444f289b706e23aca232c0a907de055c1fa8613082618b423244a5867e09ea207c9bb06e227a2110c243044209ea206c23b0d021b1414886108477004c15f82288457090c19a4229899a136c36241579ab22fac7a38012815302a41148157081a1c7437b4157845202a4030822b0476055c11d8061015208a4115840f1ef2018405487e5045508ee11d80a9081a08a2207cc1b0a7e3db2206c353094a389211dc2290dee10442528c3e82af0d4c25283530a7e3db419e824b04a201ac0ab801b04763c421a9c5490662192a11dc179015d08ae1148601015201842a085451c721294245824b0456103419a824b026a2af413a8f1d026a2f3472a422b8452)) (q (ReplayFast.packedGroup 6 0x97c75b483b91020aec0df47d192061f2e2df8743097620042e1440f8abe1ccc27a85e30dee17740a985270a8a04d40d0425f8c6601846e6808d04be1cd444286f71b36220448d8e0c84bf02344858633011a2fd40308dcd08920c9c4d0840f0f9628dc12f8d6b02f60e446cd88308f97163c2c58c8a881f023431980611b9a26841938bf50892343451b825f1aa635aa12fc9851ae229040e489e9141a29244a488bb1376103c12f81e3107629fc203866f0f961f445ad8827059e243c27f8b2097eb15b46868f5517ea01846e68dfd0e6a221437b8d09110238360e989d29bfb15b46868f5500c210bc6d88d0913a536c669f8359049633c44338ca11a22354c19d8135080535ee45e8e7910cd354e1c983911062122c33c8f2d0c91322e26e883083a730fc0e9418180ae1d0c401818098d319bc21385f4830329c4271818098c3138c2df4c3f87020e0c4184bf58cf213ac2198c8a8b8729c427181830b8510be246842e95fb262c489897087db0d5470840b5812602541dc408d98d218dc309808d127a22bc4bf8a3b140e02d451886cb10a62c4c5ad8cdf13360724186891318fa099c60f40b58cae157c39986f713360cfc681408d816a31a431984490c26195c0308dcd011a22ac49c8a0507da28bc36c89cb03c21fa671286570dee1a9c7088d9b187e1aac6ae8ce31df21234788884083c31b2c42d882710b22a5c4298b130a9a31742df849718c207821f6c65700c237342af873309ea343437b858f0b16221457e867b1c3e0fb40088840811b195c0308dcd0c262fd4046897512f61b2c4298b130db2337c4b8896d0fd225cc4428e111b361aac1c18883801e20aa3f4c6cb10b6209c4298b5b16a2244446688830cae18dc48183091c1612bc42186551bd217ac16f80a1016e344c166854d067e38446cd86ab19c620aa046cbf50cae01846e686370892184c36c808d1252226c4e18991099a1d3418689d9110a38441b1837f1aa626aa3a6c91306222f8c4298b5116b60b2c487874d1a8102366d386570c6e1b2c429885910b62d445898b5b152e209c5b78cdf1d8e02343f4854d03c216fc630c66f097617d23f4cdb116de33644c68e0b0392307c48941e18a9a220428185c10b7e0964630408d8d96216454b81e11afe214c5898cdf16a22dbc42d88270db218dc188808d12061fa41b18d7a9b9b195c24284f10ac612da6d8c7351cdd35ee4c58d6b9c221e3c7544bf58cae184c2af873309ea343437b855d0b1e162c4428eb110b2214454b8b0f15fa199c33d8e1f124e1c1c2fb83ed002220ac1b181e3199621aa57ec6c50c8e0a3c13982be95db058c5fa483f80ce3a823f4c851161e1b6442e87530e0e32bc3378cb4816b31a4319856d1ad602d43f48d0913991fa632b8d3f04960d646cd86ab1d220cea05ac56d016a1fa468489708fd3195c69f824b06b233c46cd86ab067604d441540b58c261fa405a86cc8fd315b41868a9b1a1220fc4c540b58c26216454b81e11afe214c5a8856d1a1a18dc05a8929140615ec2be8a710fd234244c884cd1386244c6a08d3f093e096432a483f8f1e34fa0e3c85b104e214c5a8818915fa171c24b8de8816b21643d886131af6184c42c8a9703c235fc4298b510ada343422480b504b2071c6a083ff107e15dc2bd857d0ede2bb42148db0907f342469f89c8816b184c42c8a971afe214c5a88b6f0ada343432b8449016a34244cb89c9107e34fc3338cfa9b4f1b646d34db38f1e22022aec65900c2157261bc4e30b8d02d642c8a9703c235fc4298b5116de2c4c2bb857b0afa02d461b876e83c3078433885f69b631bfc2fa4caf90ba1d4c4298b51195d363625085e8914b01ac0ce88a49b03092c035455d8cb212142ae84b69aff00dc01a85f89af724541868d7a9ad715b46348d5d1a12272a6aec6571a7e092c1ac8a8d19e221046508d9b09ba0cec0b980109a7f220471c4d0d8cae157c39984f50dee21242ee81530a4e15142a08169090a22140d04d01890a12da61bcaed03b9045630983f5186e045265ac743013234345384caf85f60fa205ac57d0169077600281dd085217e2634c6130daa250447e88b3147a29144ce898112260724186864f0d9a214c5a88b5b0bda127c504808d13ca1cd460f825919ee22044e78c4586ae1bda60fc30d0caa210c25780bf059d20fe0e4830d0d9a214c5a885ed07fe216454b8b5b122635b47058c1e811b072418686cd10a62d442f68913093e216454b87b1011a21743a98b5b188a19bc41f837505f63c1241fc30d0ec220fc7058654988b072418686cd10a62d442f683ff10b22a5c5ad89131ada243c60fce0d1b020b3a168c0bf069a0b425f9c527179b05a45cfc14903411fae27a85210bb9102602b88f30fd6102259fcce30b912cee36c89c29647037401d44618a3e118428c4ad5931e0be44d44ac393220be44d544e58e92200c2724aa5861a0c544a944e588a6115424b84e486f329245278985134226ec4e982f5183e078c1bc8ac2881f103c52b4a6f9e222af250ec5a11851258619b853b0fe5245e34186c491f73b640bd883091ef12341f9864509b23d9a46fcc1b04a606e42458647053e1a6a217c42f07e5213e09a823f109d22962b08848909f002419b48498bc611ac2f04831801e2e7a414c5611c711dc6177886a8d573b6465a45618aba) (q (ReplayFast.packedGroup 6 0x1bc427980611cd612dc29f833d05360a3c36241f183a601240f8852d86ae242a0f8c1d3009202342ea81f112150de635486b883e329044d0855f13d20cfc30983591c4a0d6c55e86f1105e00242a08a0d081e219c198832f026a11f431989fb002207c40f981b9080a26ec0dd85ed0f86086a0e9c049011a1c7429681d306f2031475b43798c26158c44085650abe14e429d86ef057608a42ae85cf108620c435983790c5a180427b8e6a908705ec68346b390620e1c1ef83db06321bd22e7cf4711f6341c418455d987e0cda0e9c04903a6242a1f6c6f7121e22420e9c049011a1c742968eb70cae03146cd8d3f07da158c0e9425f8abe1bdc359825f112114b638e85d50abe1bdc32b8bd8879f2afc097835385320cda12fc55f1c510126046871f0092369a062c6571b3628dc37b85491ab20d4c7a3835f05890126452856d04be023438e86130b12162c2c789ed1a1a30442ae8b93067e22141af86f109e6018425b8481009218cc78782bd1cd61b144938b83018a067c1e7804b12aa08b40dd8322818b0af46c583e1063a14b2024c58909e6018425b848111fe14fc19f858f0b1615b4309862d03ae01240628a0512ea1334186832395c60b2a062cd8b0a4e18b42798061096e120419f86130b9e1b1442183e1018a249c1918c271429173e19f82b5077e0f3400780111512396c6828f74818b13cc03084b70902184c36288430d3a323406280828093173c0cf8048818b362c1f082f1018a1b44057885310a2031c5ad8b870a1e234c4bb4b93811a1c7412f89ed0aba22942c486f70d6a1acc448819d0bce0f8c1ef8b93064618cc645852c864718b4293832297270dfc77a455d8aba195c73749ed84be02345ec8e9d13d92296046871f114a369a51bc657090a39ba452c25f011a1c7451b884d8a8a150468688a5172620b437b8357110a0d7c57484f30a3e2132452cd0d0d72229433086f706ae3bd2686c66306ba1bda51bc25f011a1c7451b86b917b31b546d74b938d6638ac44846b98aba195c03586b90ded28de38e86630dee0d644f6c6d91b491aa633186f706b201942a28ae904da175c6868d9b0c8e110c354867b0a3e178c2ee82c5032a14b2421c4f300c212dc76b8e6b08fa1a7235cc14d0a89097e046871f04bd0d86009886884bf157c6d341a186c2391a083cb57017a2e4c429408d84be3adc12f808d020e3ad431686130d9615b442886b910b6209c5c3885316a21b545b7894114123afc6ca8bb90b1209940d0410784be3ad412f81071de920fe36a8a448cab3b6c02041a1946633bc32a82111086155c25741078c260234316825f13da18b430986b9020e1b2c36a885316a22dbc4a08a33141236545dc8265107e155c2aa8844820f1ccc48788910a8a1bdc09a833f06ae389419784f30bc617740bf81a1020e089452e86d51ed127b62a686cb1d6a20fe4298b130d721b545578a088fd31d646a946b98daa27da12fc25f0fd2242c32b806107de20fc2428d0101f21ae43548ee11af520fe32b8e251c22366c47d47e9811a097c48583ed9c7234fa12fcdb1011a097c1f68f450cae01841f787e900ce01a468086a91d450fbe440853905c10fb631686131aba0fb44fa8f43115e24f431b86131d3a28c4365885310b62d445898827140e33bc75043ed8c6e18b4106861307da1b64447891d1382270c36584051b2a214c0a28c5d16a239845dc43ed8c26357432b80611d3a1b2c429885910a2216c42e8b5116262d6c54b8b0f170e209c3a98d7f1d8e0fb44f6859f1bfa28dc41f867b1c3e0fbc4394a3780ce12145ec80f910e520fe322848d10e63c441288e2519e10fb674e8da70c262dbc32b863719be3a841f6870706c628dc35386f706a612146b543ed8cce19bc338883f0cae35ac322817b091612346fe84f71dfa0fb2750caaf17722b6c2ab8e3c87db05ec4c783ed10c2275c7058d0b1e221d0c1c887b914e226a41558bd0946f35ac3c78a369d3b195c399855d1d1b389437b4d5d8cae153444085390d96214c58982e11d39097e6d8808d1aba184c31686371d121b2c429885b16a2209c5b78ec70db2369c12f89c1138610145dc8d9519de3a3212fc62d04bd3a7636c8e7993822abc4e14db18cae15b473c8e9d1d56157c399855d0bae1bdc4428db112153a7673c856d0cae02343168e9d0bae15142a08485105a3a843538e191bfa219c056851e9d43150424285450bae195c37b8885029a147c6d88ae89d3b15b4440890b1c730ae432b8b2106b238e273cc08d1cf215b46aecd5d1e893a461a08309076539e6309862d1cf13a360a28e3c9d13195c316855f0e66157437b8d9b04be15140a6806b04da21f4354867b0bc605a41624e798ada1b2c4298b1316a218dc5b7825f0db227044e1891d080a36545578bb9028a39862508e3d84ca211212fc657164234fc1ac82b90496092412f8cf110e5115604b8091125a107c22a43ed931e0c2456a89d706fe0fb21f5c41907d512fe26284bf18e11576279855c9c73092c678824910cd38ae2b08e298bc605242a24dfd9b3637f40084e0d803239826fec67b1df12f6624683f317b222c2124c1d1049209ea6a9c04108ad322e18e819f07c52fd62428c1a964312346cd84dd08b128de0338ea284bf09ec67881bb03a23654430408d811a097c32b8eb6921f04bc2a2425f811a) (ReplayFast.packedGroup 6 0x8b4237889715be13e426786488233089c51a899f120222dc4a284490c26199c3378671023211ac23385250d96282c7578a1b10a621440f08b5116262e1c66f8c930db2274411e864f0f8e304c6f4813d03960b7c3a180d314e108f668088f70c8e2fac44b8e110d56237c1c18e92823319c43378667044e28d44cf831d008e184c08c823d0f8e066408d80c70d9621445418b871926286c5538701013e26e211ec61300c21b2c47b8c2f0c8e2fac42c8adf090a225c54b846f082a33342fc8f4103b2093c116801b0562003a08cc901128a1124309854d1102282c32f8d110d960184429885110b62c4c5c388270232031c6498a1b085e037c00d41198232046c058817f0a0e17042e384070afa328a113c31d008e157c39b819f0a4e2b244248d750b16163c6cf8aef11dd056e0048edf0012294c0ad81d300121bc410dcc2f1d9e1214712421183423894767415b83a600240ad873b0dee1f1c76781f1825e190455f415b83a600243188613148e279c4cf83090d9a214c5a88b1316b6045410881f100ce086c32785eb1bd2072c767819b027a22dc4a285b50a6204bc0ad80b11416101c0838502843723dc5f586d91e9a274446f86ab1d2507c63e38c2f0db212144e8806b049607c413d4211933e184c0dd8897044e2f5c2f589d10c9e33c4546801b157e09245fa806a83e7278c184899a83a700240e98ece83e3197c43b82ad126e192c26a869a83a7220432f85631e6235aa0d0c4ef1a01041e02b881d0ab1027e17c82d88093117428b40098c2601245258a57148600242b6809f0c5a27f40d082bd0e6a283c4d181d30b12166c2cf8e6903ba27540f888530da22d5c17881070e9507c651c89fd117e25345a88bb90c9e07c4249865109ee294433d8ef683e32d4458986dd1d4107761ab83811d3e0cda0e9c9fd141e10145258a1f100a2edc40887a116a2216c56d82c70da1068602489eb013e18b44fe820d001215b45218a4b14ae242445f894d0c26283c20281a1147217546ca86cb10a6216442d8b510ff6209c5dc890319de09943af87630eb6268c0e1802b016e02f470141a18ada162474c8a1f18121b4204fc0491486292c52b8909117e25343098633130e112404f8735141e07c44d1409f8092295c0048633013e17546a5804913d6295c0048633013e28e44c383110c2617543668a0f1486292c4298b51022a2d6c45f894d134620dc0e48913093e074c31b81a1183e0d8c65741d394ae261c30983110d9a214c5ad821103b906866e68d6a813f11244c3856d1486292c30987330b12162c2c784f51346287c734830d0da2214c5a881a1193a27ac32782b51dae39ac5078927184e027a0d0c58b0b1e39a44d187330abe2d445ad8c9d11ae193c4ea855d0ded041e1c38ced12d500260248a431496295c0048735141e074c0f9862d057a27f420281a1020e031477a41bf8e6a1bdc1f181991121041e4d189fd057a283c39a854d11021bcc3778107089e25ac78c831d16220f8c73581931cd219e477a41a19346283c39a835707da15340df81a1137907ce0248a570012283c4d187351486292c48488bf129a184c3198987089207c60e4830d0da2214c4288b5116b632742f6864f080e0ffc04f81f113aa0d1c5488c1f047a090a0f8c35706fe1bdc19a888104d206fa04fca43130e0724525885316a217b41ff8859152e242445f894d013d074e00487350abe21320b1c405020d027e4de81630b5900260248a430012074c04f871d0baa0de477a409f8092290c04f8009067e295c4d18d03130e184c74c86cd10a618b44fe8b1316a222fc4a68a0f1dea18dc7448a3903e2155475041d394ae15342af85d503e1002604f833f009227ac52b8a4b0c260d64712835b110220bc33089a31d322af4030886503a61c742ea84f3081e002425b863306620cbc09a847d03e63dac36889bd0376214c5ad821a83a73894330835b06b220bc4408abd10ca2fd40308a571d3227ac5218a0f07d628e41ad8359105e220455e88651c4a198439984f3081e002425b89fd026a11f41518d94813f01244f58a4314ae292c309825f147217540e984790a8a15045078e991a960fac31686570bae366c24289fd105a1bdc202809f0d4e147c3238e1915d2093c7724479809217545218a570a9a07c2168c75f0e861d844008183186d07c650789d513d6268c1a081f083a7097c2ea8049147227ac52b8a4b03a60b4474c83eb9346184c5218a5114ae1b344298b510d2e2d6c48488bf129a283c32881dd0aae1d7c108862d13fa10146ca81c3005602dc2a0873f08f20faa108c9a31486261c41b81c91bc5077652b8a510c261b344298b51148619444d1869710b6209c42c8a970f622d6c5898909117e25341088d3b03b9097e399825e85a3012452889eb1486292c52b8909117e2534309854d1102157c507825914721754365885310b2216c5a88b5b0f622a5c413865113463a64689821103bb27f43168987106e072474a83ff0a5a0b443af874300be1fb439f88010b8615e40ee452d8cd617d426187d083a7195c0e98b211102023429e81371da621920f8c61313463a64366885316262d6c55782cb13fa0724316898683a72af42eb886504a6328419d8173025e203c6fe408d84960cea024c049011a07c40e9852d0e3a17542c5858f1062242c2aec55f1c4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfac4e5421b8012017c10d825f8b1a1cbc12f855f110a37d43f984f30e1d086e004805f0e5e086c1f5c38506ae25845ee87128437002402f872f058e074c50e821b07d6168c1f483ed871a3a2a1f5cc910fe60e3c1f4c6dd1b950f1636e89c4845b1cbc30987f30e220e3c1e2421b8c261b2c4288b8710b21fec4298b5b162625044598a0914660fac4e7899d0c5a337c4c08913039233dc60f41f18d0a2a7a054c0d70ed9017e004821b058e08b40e98613015215b42d085a30b1a1b2c429885910a2216c5ad8a97170e209c76381f1089218b41f6805f147625f44f08a2f142a266474a850f15e60fa42a68acd1e221026008801310810fa6502890311ea22ac55b85c10b7e057c24b8dd880bf16342b683ed19b21b2c4298b5b0b46168402f854d159a3c446a28011002620ac0e488731bc63dc202fccd90d96216c4138ec710a22e1c42c8a9710a62d441f4887f00be23e44cd8a0713c628c440686970ca209f43e8850c80bf336443f86cb10b6209c7638851170e216454b87b110a62c4c5a88d7f08121944287850318ba2bcc69e83ff14d217042df813f02be138c02f880112da1a5c3a1440993b2280c4c884cd12ea17042df86971a82061c24b840887d3285c4ff8a13113e23a44ed89770ca2240c74a83e90a5a0b421f6c6cb10b6209c7638a3d148a267445989e5130207243a641f18c26002410d80a90d9621445c38859152e168c2d082c7045a0f145668713002207c2054c22d04360fb431680090fe60d8c1cb8395073228740078011002602a21f6c00904360b1c11686130d96216454b87f3073228741e2871087d728f45228a33141227dc50c8ebf083e101463885b70e110b1e2ce83eb058d0fa632983e88663005c248422d83a6002410d822d0b1a09662af8346845b00240e98331089218b412c856d0b3a184c365885316b60fb466c86cb10b6209c7638851170e216454b885316b62d444e5888f11b227344e789bf139227144e1822d12e2262c35d89030ca22bcc3298e95005a13fc16843ed87da1b7451e43ed8dba26744f2898103922f5a12cc00904362b4419883eb03a60d1c44082590c5a184c365885316b61c443f986670d0a0d8c1f686dd133a27944c088d714790fb666c86cb10ba1d4c4288b8710b22a5c4298b13111e23644e6891d139e26fc4e489c51b96270c4b8898b028205745798e951ada34521f5c1e108c228743f986851e550cc6004821b0c261b2c4288b8703a60b1c198856d1d7e1b744e689c5176e270211ec8810cc608f21e2c6670d0a2034008800f0026396c5c088608663002410d86130d96214c58981d3068e153419843798112022c341839f0e2d0d1e50e87110fe61a7c34286f718ee1504671822109210cc619886dd147a282455789f6866339e44e542c78b3a078450e87f30d0a0a8c24342af8d0a0ab61cd8712854716740bb81730a96118434a41d38cae074a136c19d0bc5093e18e83e084870e5c45e8082845b2bf44e542119dca04e20e9c21103a618b40048677043608b450e87110e26168c6fe823d0dee191c1368dbc847b22042b182b909ee1b12116c0090b1a157c1bc42278cee1c420abc48d02ad086e39380088423074c316800915561c9c33b8613072e0e646fe86cb10a22e1c0f841d3801218cc10d82270cee1cbc0e98dfd045a38341d68a1d0e260d8c1c68210845b19dc39781d31bfa362427583ad0e260d8c1c680130421089e3bd80088437002433b86131d62214c5ad821b044e2204555864719c637f46de42278c263ac44298b5b043618cc03080090e4e37344408e8c8437002433b80651a22086c3938a1d0e221c4c2d182270a721bdc136887c844f3c4c6a280130f3e003c6e58e1b11ae210210dc0090cee33ea108c00f015107c61cc81e10e2228742b686b1001e396c4068bb710c107862ce871083a70e3c2d1871683430e646d58013001e21ca024c70d1c46152a004c009009229520ccc0b705bd01660af818c80930124004862f14a611947808edf00b20662024c009009228fa0ccc7370abe01840d08e6e811f1f1c2b2808e822b17ac16f85e88093002476f80090092016602c87c71d9e023e3e281f080b3220432f8ede8093002476f8061001218bc0e98115001218bc318806103a6012404788f71d9e2fac4428e1107060162047c08f022b121408a8d00811f066410888f717d6111c76788f71e9a2fac37b8e110d563cc40088a6f1a7e00e42e685d108dd01260e980090c5e18c4024808f090a30ba047c061085e3d045f58ecf00b3221437b8e110d560f142e48f31002229bc01c808e8093002431781d300b201240ccc73b04361bda024c061085e06842c485211e9a15145cf80490bbd056e4c5830f12ad052e1258cf080b3002402c8a5282330a5c0db820a80b3002402c8a46811f075411682b107921a6c6b58e3680b30024318862f02b63b7c047888500b2158c2428061096e04562738f66811f22dc4a282270c26046404785250d963abc50d885910a232a45ca8425084e1b6454b80c713a217dc0ec8ac7055e26e2047c119044e28d418e80470c26023c32e87c70332047408d814b018e1b2c429885910a22d4454b8b87022a17d46498415143611bc59b84f8811f184c03081e10d9630bc42c8adf152e023a0f0c56311020adc3658859152e17dc2fa81d9082a) (ReplayFast.packedGroup 6 0x247a43bc31b1d09103e4e9840f1dfe294c3e086dd149e21a62278e8a90cf273c4308dca90cb1b1c61c86c090c30e344a5484d977625aa41bc00f002620da424c00f002600444304837802221ca417cd3b022920ae29381950bc1208e29384f5197913c62788b6c901f02fc281440f94a6274c77f8227081d071e39281c688a323bc22848058e6e2dea00fc093003d1f960bd87e48c2f185c5c044a98d0e07845f68b650e22169c2e486110c1e0a643268ed9095235ca183c2d901ae03547524045860e01123f9c0b519690606670818085ef0bdc6da478b804a1e2a1b4c72506d1077615881dc88a311dc75343e587020f9200fc01f08a11f960438cb28faf1ce45f047d18b4a248a3e2c55710451f0e2b2890e8f7f153c5d147b38b3a1eca3b4c73917a51d363138dea818b1cd406242438d1e090a277c59909dd1cee78a85d68e330c5c57747178c2a1b42387c5931d1d1c2e10188da8e130c9c3f246f38e6a3432370c58d1be91aee0458d6e8d7305a45aa427984f22de2359c31d125d1ac63af8d150e7e15e46ff436986d2060c3cc46a9817e155c28143bb812602541dd46a783061702332c6651c1600040698d148d3f0dcc33887068d37185466f8e0b15e61d7c3b086958cda07ac2fb421b8e4e086c6f646658c2a337c320ce0b108a04521fdc41507f518fe25486648c331b2466284f68c0306b438d42fd85fa2fe22efc41509be11b22e7c1bb1c6914b61ce8e5a893b003c0098b070a5a019c2538e3a88df1b54519442f9432324c5194409801e21021bcc29d0415097e20289fc845b003c204412d9172268a054c00901521c74116822704b204b43174259844e294c113837913ce08442c3868f0d1a11ba116c22d0c6210bc054871d00120964116861304be173c66c86d1093a17464e48725137d12764288a830dba12722e7c71915a237b42e1c38f08cf004400780131b961b74431422d845a18b412043798e4a28d2116c22d0c5d0d1e38885c30e2908b6116842e847b2b44418422d801202a438e825904be08b411e8a31058f1c944f1425f8e3a119c2e78ad11bda1c941ce8e8710d108f600480a90e3a0964163822d047a394a116c71d0e3208b45688ded071e2a6211ec00901521c7412c8613068e0de411e866714ba1b4442c8a97174a2e0439289d6845b1c74163861318222b4417c86d1161608b212cc25f04b1173e57584670fe628742e6c39d0f3d0bd617a89a08b8713344a345ad8a8218642a545878e561c52054c0a900be294a0ccc0bf03310a1e06a80b7050d157636e89808aa327244e1898b137e2a044ab452d89aa124224eca4513ca26dc5ed898088c337d42af87290a8213544a387148653216c5a582c5946a282c4f3899f1502259a054c05f01520902151c9e505fe26da120c9d103a31b7452641ad81123202099c39b0e3502a602f863100be002431780a90e5204b62af88491bea1a3434782c50a8902a602f862f0012184c09686670d1a1a3c054872b18960a8c365871510a621644288363071e24fc5a88b5b152e2a0c5c38927001e004400988ef101a21a46e58e5b15323a9c3fe884110e600bc3ee8e9b194e07ac04f8e0b0692035c5798d1481530024096868f0d1a017c317820d0c6e184c0d685450bae150408f84850c7e190c24e8a5d0a5a0ca40548ce302661b9c38a4133825204cc03581d1010102a6366885d0ea621445c38a8310b22a5c42987a316b62c4c5a88d45048202a2194c461065223ba296c6130d9a214c37c85310a59127624e8927001e23bc3b482ef0e161bda24ecce302e208920d6c0090d1e1a3402f862f0c26153444086e50dde1bcc15187150d960d8c49f8f1510a62164428885d0aa22c4c5ad87a3152e2a0c5c3875314ba2744558849d03591546365885316b62c4c38a839d18b23b44007879f0aba372a24ece9106822f5c15281bb04f608e43218d67065508463958710825b0024388871b0dca1b8c6ad85450bae29f46718647090a04b477c821084ff12746c642498612279a120c79f06ca2a62054cab1015227844f188dd1242269c4ec89df13b61e7c0d68e0b05b22bcc13e8cf9048102a61a08e91015209fc19541ad93c2278c46e8921134e09244ec40a9956202d42c3825d035a26644cd88d1132e26444c9898919be2bcc0a080a905b1090606b8a70835b09747488341065606b412087b50aa109264ed8f5d15e609222c3c0b517ae26644cd88d11322264c4c48d1d15e60ffc6e2455d97ae1efc42087fd005e1f743c588728ab3279c1a0899e8a5b2d6c5898b511396223c4e6891d1392270c4c589bf0dc20c2466f8e0b1a161d1a0c6c79b031913be3988b1c89cf004c72a44cd89b21f5a24bc4331e6909be245826e85470a8c38a44879d0e0e7472b42a385420a8c2308a6b0fae23ba23ec16d02ee046a194c54502e21182124c3ff0f160be463e832918b5088e34c871a83a307440dc8223049111e615b83d888df0e3c235c0131cad119e1cd87f2858b05a40a482c488bb05942c341d3894e152a02fc00900be11740e987c108cb0e5c74541d38e4e1c541cb839903a5117602f800908ba1fcc74587c088bb017c00489d3085e1f04207844f8cae3b62217c009044e274c207c6dd149d089e393822687d7203c6cd421b873a0e6c0e9ca1d1061017e00481d300be086c51e872f0dba)) (q (ReplayFast.packedGroup 6 0x138e02f821313a10ce64f384e30a621be42b6859d04fa017c31b8213081e1b2c4288b8710b6209c7638339150622dc50d8a47137238fc213842505fe0c1a2aec037146226c421384251b8d138e2b6859d00be084c5fa840e867323644e689c5134a1434287842701ae05563bc8a7081e7017c4348a5300be03cc365861315c62f72079c05f0b3a1a3c109856d10a22a0c5c389e713a22a7c20a88791aaa076471f89b905fe2b6202fc05f071a03cc3428cd081e7017c12080618e560e341ab833505361c4a02fc0610b3a03cc02f833902aa103c27189ff138a276c50b86850e4e0ab44c98a5d135a0d0436783651b0e214c4288f2912ba2d6c541855d008e2f5c53f82b311ed138e0798155081e0184342827d0ada1c9c1568a5d0d9e21442718b87116625044f28a45139e26744db850f06ca035443e44e38ada01840798155081e1c9c19883390892168c2d0885310a2216c4138ec70a5214ec271863f8dba26fa271cb870a1a1094213850f018e35dc5898b2d15062d4413e84e31316371c724898889c7240c36e84e3139514ee36e89c88a531b744e644e38c2a194434b80570e86200c53884e3048510c64f989f50c3e28ea19cc06101e6017c34285a10e4e21941498e8a8663282418fc6dd13850556232806081e701842d180f30e9a3a2a0a8c6dd13c903ce030833908ca03cc1cd8e8a81e710c429d831f02a21b740794151809a167429485a30b42367c0d2814902a2019c0aa8e4b0a920cc4475453b93a6272c27dc9c1156a3652218ca0d13b2270c502899112ea0d0468143398c522d320ffc6cb10a22e1c756406194a616740ff8061089215b419c41b1884e2c4c3e2841b01aa247c53881b103820fce67c8743079f37cc2df433994b209040c0c6cb10b6209c7638851170e2a0c42c8a9710a62d6c5898b5104fa0e5c5058901116e28d450d8a4d13ce267c51f8a47153e1aa466f850f15e60c2434b87cb0302031c3af802d12ce1d844c18877083626e20ffc24114a60e5c34980610b3a168c2d0856d0672184c4cf81ff08622dcc14b860b082a28d44f38a9f18462eaa19cc69300c211242ce827d0ada1b2c429885110b62d445898b5b170e209c7638a0b120222dc51a8a4d13ce267c51f8a9f19be1aa41848697082a1f2c0168333130500b60e4802d09fe3472199c62b19550186030824084572ee451f40618b3a0184333869314a629643658a4710b22a5c5c14061872e0ccc030822a8667220429d8332845716742b68a5314b218fa030c061072e1c4c54886e7066901862d185a10b3a0184564862e80c30e5c38984fb0456018419c84b70a7e1b9c1a943399c4a0f3a115c3970e261bac1158137066d08ae1cb87130dd6020c19c822b07e50ce630983970b3a15b4097854906720fc414b861114a618fe3658851170e3ab450d43f38c2616742b6806b0c7e12cc1f9841514a62fd63658851170e2a7a5f8c10112191bd637a83de97db07ec6fc49a7934e152a5f5c3990e352f86023823097bb33643674bd387363baa5ddc31b008e252a556c04715592ece3108982974b0c841174a6194c229744d04ba392aa315c4a949a789a20fc449147c9863a1f2209cc0670902020409c422b872e08aa005ca351436267c4b389e7177e0c3c0c4885b1696002c07e8d9313710f3e1e789a6973f175c2a2844302e22c12509ca130c2e28ba5caca970bf12e4e30d8c8893e7185430d89f297073d842fa4b7b98062b2c6f44b79857208dc13b86c2849b00441268dab06692db6580845687b338bc367421f856e0f6410f827a96cb1cbc5504b4d8d262d3251bca3700252d560c98c6e966b061c1da46018d221802590c73d05dd24be2d085a300251bb649789270dd92bf62d085a308d52bbe2d08b6295c71a2c5a647f18fe2321a56cc2d7137112c609a839909612b2600c801108821a4c59a41ff802236ac34981fe88631a4c04184310c0d2b161cb8be88963021c11f44138962104a55fc26904ad2ade26b84db0c0d2a7e2868a1a847f08fc19e4295852a0a443044a91852e0a6c304484d909a283a540c24b0cb6191a0e9c13703a62af253bc48b0d122b620e9c1d3180d29be50185c914d6182251bc43b14ed28560098011007508860458089044215020ffc60903fe06dc7bd8df694071834493860693db1354268860692fb100c4be83a281e703cc51e49e984ee07524d3c22b00d525f614986c688b3021c044845892c70e1438a4791856a0e1c3c84961916623f44a0876c915722ac47a89390ed900ee01f803b0a3d252e15981f704690d4e1a9833a928f1b2435f8295057d23de0ec81bb046113e628b8519105a23da255c47508e612ac27c493f93b20bcc4c8492f88ee0b0a491c54b17661512457c8af127a28c44f18963008a266a487c391158923fe4dc899f05e70bcc16c48fb817a2fc247bc8150a95075e13a81d68ddb0a5411a40f98dda389424280f8807b00ec01e82ea8f230f841ed815303450bde60e8811102e2d6c3c882f68c9b11dc4778c6b15310126024864c847f08fc12b48df884a17d246dc5a311a70e6438a424383061712109c243026e084a204c3971b560e64009840891730e5c1cc879e88b3123422c48a5873211aa121c68f04a2090c246864c83430e5c0d0489f872e1a3c44c487f83320b2a43eca83170e106c53f850d03d2) (q (ReplayFast.packedGroup 6 0x214c5898b2d10b22a5c5a8869503622484538898d03a227820d8c6cf10a22e1c01681c110a62c4c596885d0ea62a0c42c8a97036217dc46f81ff1bda0d8c05a830683ff2c4c1938531128a29c45638a950f2a267c3548123085906c63338acf128a267c3678851170e00b40e0885316262cb442e875310b6209c5418859152e2d6c35481ff0c7606c40f482d51a8e34520d8cb13165a17e428581b0850b291c39388db15a220320d0c05f14160c7c6f68ad1034100b6213802c801703c402f800b0e561c545b183850b8506a666f88090ca1060601b80330a2223a2005c00b00be2c7c12040998ec21cfc06a8284805b15d4286401f806e00cc71388e88017017c58f80f1003e0b4c3c683950d22193409a833d047e06dc64180e11416294c4cf8967017a002a00fc1810732017c58f80f107e603c402f8b1f03020d8c1cc801f141611241938413128a240445b8a3514a6279c52689b9147e260c45281a917c6188425c885310ba2d4458987530ca2050404c862117c6214c5a8865110b6209c4288a8316b61a5c53f802d03be0b4204cc0990ca6097612e8c1281331fcc04c82a70765104e078862b0ea90fce348846a803f06041b1805f163e282c4f38a3514a628fc4fc899f14ba101430f8d9517563c5c01581c903960b2442c85550f321fec2de801f08ad0ce6202802a84431c44110808503ea184426883218dca1502110c221082628da14cca53176628fa0c0c05f0e361a440e98b1f01e2213c34884e6826728fc30f89f881e303c402f82a914a503c6078808b00be0aa40c0868f01e604cc14c8a5907e6326c1b1829d05261cec19089e713721b2c17f885115060b640638b050a32110c29287e0864302a450389d913560bfc1048f2910a225d454182d9018e2c1428c84430a4a118c19082348533017c15481810d1e2fa438882990dc6191a109c9c913620d944ef4181848203c61cb805f01e2021c04581810552084c3c6892703160bbc17880c70d9e216c5a58a1b01ca0b12109c33900be0aa40c08a5d0d9e216454b83f3072e326c333808b00be084c0e98ac5010e29642fa8415160a145c41980ef137218bc085810d18621bb44c143f380be03c41548a1a8673017c56282a9148d07fe71385f305b5074632886970d521d0a0e0c5791c0906a617f8a5e81e306a402f82a901e2279c4e880f303a106a602f82a901e2279c0c0c3970b0d03c619c81a901e2103c13e805f0df214c452c86cb10a621445898a83170e2cb46bb81810d1e04cc0c78945148e27444dc82ff16ba000c0e0850c800715d41b28dc7000604820c7c6cb10a22e1c6bb885316262cb45418859152e28c449a89c90aba14347138af308b9060612080f194a60ce41cb8213074e14240d4827d010e022c52c86cb10a621644288b5116262a5c5c38b2d1aee0fcc333892705362dcc0c081ff0bea105452684e303160bbc19e80f1031e043408486310956339a271c3a714ba1b2c42c8a9710a62d445898b2d10a22e1c6bb81ff16b628d42bc8945137228fc1a1899e83ff24f45228a3b0ca207fa1f9c39706cf017c38d43438d521a6a0ffca45146228ec4cd85790aea1a5c354876c830314240ff844903010ce602f8a0b05531a14567425b85fe1b4c42c8851152e2a0c46f8dc6838310942138ac70a1d06a602f8b1f1612279c349805f17d20a740438ac50672070458f836707e6294c2ba857907360d8c13e8531035202844dc81218aea15e417f8ba710a6214442e8b130f462a0c5c38753165a35dc0a080b50eca1d843cb812113a20b5c12d82fd05521d7a12dc3430766096c19542a98eca1dfc5d3885316b62c4c02a8555185634c406081ab17ad06a604585090d260a741cd83630be209f404380830c2229bc0d48ac9082a184c2248e270e9e26e4365885d0ea6214454188590f62214c589803305fe03540678141016a01e4538876f0f5e1d6c02182d703de0aa467c8d308673005c19c861087e7017c58f8be9053a1a4c043808b0c2229bc20a86130a1a1e8442d8cea86cf017c58f8a3486730fc458341c180be2c7c505405f80be16842d181c1101a1f04008892f001e1ff43ee802f06c223bc23b859d1cb620dc2b6833905a619346e58d4506ce2bec3cf43678f8a2eac184834110a6214442d885d06d2361c5898b5b170e209c3a982cd0a1e143405b8427175a03641b387831a8e0fca19cc5a10b4620dc2ce8e5b002224bc00787fd0fba00bc2b68a991a8a0be4367885310b221445a88b1316b62a5c5c386a90a1e035406b822d0c2a337c34d86408383017c49785a30b42003c008801b037b19f430740cd80662eb202fc05f019a03ce3958860819b017c43480f314b2282c02f82130b3a03cc207827d0ada1b2c429885110b62d6c5c388271d8e0ce4169839b09c615644ef89db11ba224c4f1898d0a1a143c2138415018e2f4c3a686eb019a29c45d6891f175e30d40e08cf8819b1b2c4288b870a1e031c4298b130d5214342138bb71126237442d882710b21ec45ad827d02be03346ab895910ee25cc67b87430d621d640de8d268ab3017c19c856d042616742078bf51436105401b839b05a61b2c42d88271d8e21743a98851170e09f428780c717a628d452384270dd61d344cf85591a1e361c5d6474d85e23a1466c46eb8d9621445c380a11a7a020c01583f5119d) (ReplayFast.packedGroup 6 0x3be06f800b0112000c02f80ef021610cc5828833102a2af42a586e509aa0782085c52f09f103be005800301de149424b40ef80be002c0018ad101be29644dc86cb10a22a0c077836302162c14063809f133d042e02f84d909a20c8438840ef8016000c02f8ad101be29643658859152e18bc08480f11936199c26c8a470bee2c1428b8c3103b2042c08682c31305037e00580031b4610fc3488b051d2e000c02f800b087e2c14577872b011203c430080df01de1b9455e418f927e26aa06fc43f0a2e2c143488ad10112037c29282210c6a181a005c05f000603c409080a9001606e439d818f02ee2c1422181ff082a0e741c7822714b20f6442e875303a2199c0e941d18006017c078812103722a8c67141b98006326c333805f0152161c0c7822701e2048452c821301da2c1420a86cb10a6216442d8b1316b62a5c5a581b903a211240ff82e905de0c940ec820d0bf622bc51d4213831e02a402f822714b2000c2c380f10242084c59380c701c60ca47744213831e02a402f822714b2000c64d86670b0e03c40058121082a07440ff8ee910ba1d4c0e941ff81c637ba0e9c1d318a23d7c76441d393962c344e641d1831e02a4001805f0e2a03c409086e5173d06e62fa8a06831f017c07880030152048473984a90dca338a0aac2d30a2902a602f800301e20484054814b82ee05cc4d38b048153017c6f680a9048104860078a14801734fc32f824b06b233c4546800b194200ea054c00301e2017c0e981d11429002e1cc8dab002600ea001c00b00be000c024c22714a5007e5898b5b10fe1402001c00b00061a3402f848b1ab61c42001c00b00be089c50d800b0006017c0788227090e002c02f822701e2000c00f8a590d96214c42d8b4b10b22a5c5ad8049024202a438a814b02aa111c0c781b9044e28fa0dcc6671896089c30b85f703b239fc1778081018e038429585510b5a2b7c321895b037211b40dd89d717ae263a0c7c0f11cad055637285d68297017c078801f03fd048602f80f1044e121c38d401f9ce61a1c1ce860e8007002c09086870cce017c113804901e22964365885310b221445898a9715062e1c0c78b2d0006161c1b1838f0e76306454c800f00220d8440682f9013e0b5c3fe802d11be2b1a001c00b00be089c090868714b203c4024818f003e199c31b86f90a6226e44f386cb10a62c4c596814b02aa21445c381c110ba1d4c17f8365016a000a0aac6cb10a22e1c0e08a8310b22a5c48e89cd137e00b446f81551b89063e3658859152e1a1c333889b125223944e189ab106e281c2fa842704b627641c7858682430d9c0c7812100be002c11389b90016017c113821113ce14c437c80490016017c108822714b2052c078839f0d9621743a9801f02ba0d8c31b82ff016a2744001c003148d07fe1138a4682971b2c4288a83029628c2090c00b031e017c1b380490e760d8c11389b900be084411389e705fe1b3c4288a8302422e64304412185fe1b3c4288b871506017c1138531146a27445ae82d903b20354308841508821434315812103be260a0c7c05f0016089c505400385fe1b2c4288b87005a214c5898b2d1506055416b825b03d617cc001850c82ab0d941b681548297277c109818f05fe07fa024c00b01e2017c024826f10620e647078bea8093002c078805f029609bc0248e5b07320a12137c68d04de1c42142c8b50e36383c72d414b85a60e5445a878f1ad619344408485026a150a024c00b050a1a34333805f044e03c402483270c6e1be42988a590d96007c42c8851152e2e1c0a58399058a20320a5c05f01e2012419386370df214c438a82a702960b161b08a99001e004c008802d03821ff42fb81eb02a90a9e406814b88b204d47b680811a7e03e40a5428580be002c38d8711050a09be245826e850b017c11380f1114909be53d8d3f0dd2092c32440499ce61a1c1cc87110c1e122c53b826f009108f635981b30415088e7ac89b881331d8c3af8745013203546ce421b8c7e27920ffc1eb05ad074625881350032248a005c0f100be002c3958109048206863888715071e2b4424e41098e56258a005c05f0342002c10d8a5280170684078805f021207440058a1b1bda2b4429641d193ce37b456885cc821329346f68ad1073a3b44743800f10c5002e00581a100be07fc56882410342017c00581ff15a228d40e8878d0cce1364267899f1756216442d8a97169629641ca8b810bee27e40ec818b05de031c162831b02120434318847483ff017c07881ff044637b41ce83e88447121c11141ff8f1a0e546f6869883a303c402f8a45050a14a20d8c26b04ad0686078805f0342103c529872711b608f20d0c00b00be068450488b311fa25045198a1913ca26dc52682a3148a1b3c4ce885310a22d445898b5b15062e1c354802d0362273c5ae8b4f147a07ac33241b194122674367885316261aa45ad8b51148a250445986f90a620c9c0e88cdf1c161ddc3af41a181e2017c0d08a1b078a1c9c46d8ad11cb5068600581b103421b744d241a1834214ec2948a5d0d9e214c42c885116a22c4c5ad8a97170e2cb40c081c10dba24744c5863f1a161a6c4e541b181e2017c0d889b90e4e236c5688a988363297402f80f100160a140d08a690d9e21445c381810362185452c81d19bda2b4420441b18d9e21445c3802d0382)))) (q (q (ReplayFast.packedGroup 6 0x3c008801d1cd2033c36c881f103200fc23b822d056203bc01c821508d500e601c836110620074734871f0d9e2144587885316b6004c008800f00120c84383856d1a7e0adc1624321803a0d8c70884850cba158c0628c2e858b0b1443942b1803a1b5473442a98ada15dc0908e5a845b007473480110026003c01f84770cce08b40778669101a11ac314860a845b00747348013001e004406786d9103e206433380130022003c00d8d390189003600e8e6900260044007800d06fe1b6440f40cf8562007601c88310022004c007803f08ee007423582a9101a1854116401d91de11dc00e8a991062033c36882f91a89033e23b80390022004c007803f019e203400d82a9857a2be439786290cfa2192067c03906422a240098011001e033c4248d7905510c864298b13000624cc1b080110026003c4398dad1a890aa62f888ef08ee00740098011001e37040d040cf90a62c4c001893300720d840088013001e21cc2a78501080a08b201cc22d019e396c190880d0072212441880130022003c1548523151221cc20282d11a890aa60678e5b00260aa2168ce1d16ad00e60088013001e00fc01c8521003608c627a862d08e9033e0098011001e006c6a280cf0c5220340098011001e20c43168849083e184c15e82d11cd2000c49988ef08ee007454c873105f21b444288b870dbe2f7c40f8a8906ae322a067c2bd05a239a44778477003a2a6439888310022004c007803f007208d4118831d1a8a2a24067832b10920ca457b880c865713d44f486c8865331546118b5685a320c40098011001e00e423b82d110920c84406846b0c36107c15e8329046a0bc418b831d0da2351454c8a8910b221440678a9715062e1c04f85f50e0a144a194c2d1109220c4190880d0c3611ac0af89330afe1e8442d86d108a22012190c0110026003c01f84771d021832168c0110026003c01f803908d60af439c84f50c5a11c416886c885ab0af43168c9685a312cc20842158c520852162c0130022003c01c8477046a08c4178831d0376351461a8a8885870e2c17642b18dae39a2154c00f002222b2153c36314fd0a56032824b126d00ee01d8e5a8513004c008800f10821e7c54c883110e6000c734856d05fe2e9c4288b0f0daa03bc5418de510a62c4c66f83710e0e0a3442d8827120621743a98b5b16a20044009800f0ffa1f74017846b051235146a3875f0e8621143d487b90bd2304c05d891303de0aac0cc866f17a2345a142c35707aa1bda13bc37105b21c1c063856d197602a2137cc250d9d097e17f8ba684b7145c55b8a0302f2146a12ccb711a6a038c731424f800626bc4ee8a29144e19dc1d6424d9262000c4a64241937a000c4d7423d9c0223ba11cc33b066a05cc20142279a421c24791422191ce284210fc4f3128d084e4d7837113b9084638482d683ff0a5459c41e1883a040a0eacc4711fe279a0e9c6d50dae289a0e8c3e7085107064f68490837305e40b041518a0a283a061c047063a054415e84fd0d6611dc0c981b900ca09dc1358275043e0f8c23e81770226030c6ea81c10c0a116c5bc41c188e21ab448341b9808e0af418e84fd0d6607d40ea41a1863a011c11e823482c316ac00185b082bf000c004415183f20ac411a414b8ade214c428885b16262e1c41385011b6e16fc1fa83fa82730b7c282411f83de1eac3d7874100f215d4210850c821b37c4166410b8382287a079c16102be0b62024cb49174d002e507825f1485000e00580030b1a01244a780f28213196c47186c081e7002c02480030b1a089c079871508d60424001408f811e151c37b40ef8026003c00888628017012408580ef0006163408f810d08c2375c00980110015043608580030b1a1c542af86e1021a1a6400987c311223b8c491411f8216000c2c68aef163e11aa086c0030b1a157c56b86e08217000c2c687150213157c67140f38006163437082a10e2903c67908b4081df000c2c686e105521a4c23040a98bea2c2c104406186121b3a024c72900070184024800304b216842d180a915fa195c06286770a72191206fc2f91c8e214c4288b5116262d6c5c38e0b0d52337c01681c10ed90186024800301e621a4234404980061c74024859d0e221c54150814b0242133450e838508d1017e0c9824e80930124001871d00be037c0308c910341037e02f80490b42168c03083ed08cd0186024824080bf000c024840f0ba2017c392815080bf14ec51940498092017c08483570b42168c030824d125e08b4418864d106e003c1b08e5b101a1ff43ee802f10c6217c17c8e4710a621644288b5116262d6c54b8b870d52070434d405f80061c7423480df11b6287402f871481bf000c23485a10b461194054c8311cb20d82024c0030e3a2bbc46d8049161204241c2892f001e0044599801a80931c74024871300bf0e5c45c88310e4a0d82024c6930cfa1034418400b801e248c583800f02721242001c00300be0124001805f01522b4452940038016000c02f8ad101be1a342458a65166e29f445a826f04221ecc08f86e906c610fc3248a5904721b2c42987a313a2279c4cf83410655037e005800300be2b4406f80ef189603c4266834719360d8c19084d1160a039476640f180be03bc00583950f1a1c5426a832081df037c005800300be2b4404480f101de13341a3836b1935) (ReplayFast.packedGroup 6 0xe2c1d6868303720ba2204c19f0807149c2f343fd8e6e1bda1fdca6514e61ffc00743f79326336c2bb80031345091e0bd816082db165c0b6423f89b605820b6c599001d039e0bc800e803318a416281fb0032268c11f82f1062e0fdc17780c714ae27ac3068609082a0ac40b680ed02e205e40738a1f19ca019c77989d50a221e8442d8bab0d9e28e438e84f50bc6091c44e43f7858a07ec314860d0c1231fc77a423f83f618a43f840198c5207ec30686090562230400c82c514a208fc36e89d4847f31fc1778171047d0fce33c867b001d0fc66b48d5882db05b40b582ee87df1d041fe874287d318b411843e78c8e135432543d58d1221521e2c17b001d0e8e1c883f686d7022404583a082e70cec19a817307450d9e5a88b13105d0d862d3800e868f1b6c526432b8bae2af4033432184a60cea136c73904d900ee1c7838d00750a9e0ec82a6856f2adc501413387060cd2092c68b001d03e61c1800e810b04cc365408380d615ac15b8c8a8103147c28c84370a5d019e04080850106003a01fc6570cea18a401f86c105660ae435f86470c8a128c264806b001e363c303886f1ae638941d487c2807f0cac51c82c5137a18a433a8a570e6a195c4f586470c8a23046c7860713da07640fa83f1007e003c033806910de04c437382ff066e2e9c1b18a8680cf18a432b86750c8e19146c7860703ea23044f6800f00ce076416289bd14ae1cd44f582ff064201ac14a89d518922d72033c3f1007e019c03281251ae621bc2b280f915810cf633a86590d86128c322432b8e6619d4314832b0c110cb632c84f30d7d0cae19582b90c5219d432b889d0c8e191435f86f710de128c712432b8c5219d465f432986aa0e0c1ef43218e3a295c52a86750c52195c32386450d7e042462184a3094a227437b8e2510de363a180c19f0a4e1f22162c1fb0c52363a160ca1f109a2a7458b42b18d0219fc00742a98e6e22141ee42898cfe1cbc631877b09a63ddc7198a7484cf10d4483423197c22e92116c2690581085633e8d34837b149c0238230835b1b6436f81a793d6000c4ee414387360e745f6800e8243011c67980e5154e05bc0d341178c3e1b2a01ece650b4e169401e4111806600d416d88d481e30c7459e40ef801e165c4a740cf94e62994718801b873a003a009c1ad0e26136c38a40118b2603c2007c011001e004c00d8009803a39a400481bd1019023e004880d0022004c007803f0cea22a201cc2cf0596050c1338e20805f31f42f58d1d059e050c133844c803b033c004880d00260044007801d0cea006a00ec01d0013004c0078011007a21ac23b800906c6045a004c013001e004401e886b106200e4441803b0f3e0c4430e802f1cd21c843698851161e17c447786d501de1b5c36c8819103e002472d875d024222b42b687070cce11ac32b83ef0c8a121429f83251c4a0cec088810f04963d4a004c8310072220c01d879f062218740178e690e421b4c4288b8710b22a5c0048bb70dfe2e02004c0110026003c2848039110620c430e802f1cd200ec3cf83110e421b4c36c881f0dae20644288b0f0daa03bc424800906c205842bb87070cce0a5469f40098be200bc0078011002639a436b881900121b6440f803900761b54077855f08d6195c39984f50dee0d644a3403d906200e4441803b0f3e0c4430e802f1cd21c8436988511506078c6f2403b805e39a401c8883106218746a2830d0da221644288a97150600ec54c8c310e022aa201dc00f0022004c0178e6911de11dc36c881f06fe0bba017c039110620c430e803b0da200bc429403b8072220c41888ef0026004423b800f062200ec3cf402f96a2004c008800f108220c400189330072220c30e87fd0fba00bc4398d45061a1b440e488591a822b6c36f8a9707fe207c576864c80770bc418082c310d500e6009800f002200ec40f80391cd2000c36f8932807700e4734800312660044009800f0db603bc00d80030e4e195c33b87130c8e1914196848f094e1bda01cc0130022003c00d8289007a2144587803b06c2003437c88ef0026004423b800f0e660ac410a82a90cce1a7436c8039045a207c2b686d71032157c04742a980760d8401e885d0ea620c4006879f0e421be410a86d501de195c6a2830905510a2601e885d0ea62144587803b06c220c4006879f0e421be416982ff06e20e8c14486d501de11ac32b822d0cce0aa66e187330abe002437b86c1067e385a116c0130022003c36c8039103e15b436b822d10310a260098011001e085400d422d8f1e20a210ac0110026003c01f8477042a033e36a80ee807b20c4006879f0e42033a01dc831001a1e7c39080cf10a22a0c1168701001a1e7c418803d05fe0b5c16986d501de003c00880130dae20641548b870e4200fc23b846b042a20342f982890a1a00ea01ec6d501de003c00880130dae2064116870110621be4006879f0e420aa442e875310b6209c333803f08ee21ac308800908d6195c01e82f106362a240c483b917221712158caff10d508b600682a910621e7c390803910e22d24067ca63106200343cf872111de004c0088477001e21ac1758bfd106100e6418879f0e4223bc009801108ee003c383836306e21dc200ec60f1019003641880130022003c6a2801d05f20034435401d803a39a40098011001e1b6440f83570026)) (q (ReplayFast.packedGroup 6 0x22141ae8485045a3d1c6e541398e6e18dc27784cc81df195c4e840cf93a2029e22e86770cae2aac76c8459073d0046273854d111e247446c85b5060203bc16789c5080a13fc4e086cb10a62c4c5ad898b0022255c3d3815b186a051c1318139020e1b5c29a89d5014e1ca406780c9134900461b58cd713aa1ca42c9801114ca20ac6e5436b9316000c2c4846d13a90c062738ba904fd0b3e2738637111e24741678d950d9605144298b511c7a17a2167c0ef138a15344e0898b09ce3b6c4ab836b0a420b3c4ea8cd70b1235d45a9854503362ba2167c5210b2638c46fa882b14d6145a077c4e7111e247446c85b50d96214c4288b51170e03bc0a2802b0bda17a413281070ebe1b5c29989d50a1a34f4394841513162ad40e1873f1aca10944e089cd1e7a18ac26740ef8a9a101427f89c1131603bc18682f90612056c4b889a5137e149c0cf8737060217842f3871902f213a422840ef89ce1b2c4298b5b1626247446c84fd021a0b3c36b85330272275413780d501de269227ec6cf10a62c4c5ad810d16a2223c48e85b5138e000c77a89cb09ce073c27e81070396378c68e44fd8d9e214c0018ef516b6157c4e584e713aa2c4c086891d11b2140c6898c5d003e0b7c19f8c130c9e0eb437b41cf84fe073a273c6130c2a187c4e889cd13821ccc32b8b88821b02fc086446d8db2272c23685210a4627044ab861f080a3b6a236ccd70abe15142368ae902920eb42f0446d96a6335a1d6c6d906d71ccc4e8427783f60bba006c2bd09ea18b416a86c90cc6224444a826d033a136c42183df05420032106c59f1b95023e4e489a51386272c4e9898b13a2023c4b88ab50c420c3436888531626337c354820d0e3a174438f89d500060abc1c58aeb09ce11b2106c30d0c421b444298c1316b6223c48e8e07108a18dc716809b80063bd2047c9d1138627244e9898b1396023c4ea80030e4e271c2a7809b041a26fc2e88ba71856214c05e8b1312ae2abc4e084fd0c5a011c0a589c4841b0abc1d6831707162bac34182e902f2003204dc98b02b60c244df83ad18be394404d408f93a227244e9898b13961c7c106815b061226fc15e8e6d139a300c36b8851138e2e1c0af808f04ee37744e2420d93a6272438f89d10d9e21445c3820d062e1cd415e8e6d0dae271c0af808f138a09dc6ee82e907b60f84076835f034509de39a838707121b5400489cf0cae3312047c6d7138e0c5c64986d5018e273c43a82e90cae0e246cd808e841b274c4e189c90e3e1b3c42d8b4b10a62d6c589820d1316272c447891d137e0dac4e282770636255c68d804484ef274c4e1871f0d9e21445c38c93018e15dc4298b131316272c3548b0f10b22a5c5ad8b51123a236459789cd0c2a2bcc36a869f04ed0dae4298b1313a6272438f86f91386262c4e584fd0c3e10142808edb0a9a153c4ab89c7063603946ee82eb06d62cfa27ec9bf10b62d2c4298b5b162608344e4888f123a2704022895709f30c6c292812089cf1f4422344e3816e0b3a077c72901de29cc26ac16d0e291336433868d1d05004e58f86291666004c26643ef8bd617a40e183ee89a3148c679444b889614020f0c1e10a0509de462866484231c8413b413b85a60842095c6751161019e0958066826304c403340eb81d6019a09bc13700cd02860508066802f005c09d4015802a04ea255c54f0d4d0fc62c08e0484d312ac4c440ef94e60e74077422d8ac20fc20abcb150d9d02b61bf8dfb118e0d5c1f283db07ba327c116826900d62da403e80ad00ce095c35c865d1b66055a03ac5090b6a15bc03a8eae899f1a1c22c875486f70dec146870680eb000c514407380e601d433944cd82f629ba259ca311a5a28e2258c2b10c1512ae4c68371134512a60708b2e894b10f4303449d93ca1b544f54497977a26721ccc399001d12460e98a510db628b2247c5a51851121e346868f001d11b64e389c312ae36b44c5445b9bae006c22d446b8bb21042233c5671109119615a8ef688c701a4032856b0de5118604480870d3911766eb845b055e006a057c0af00cd116e745816d1bd91166389817b0e2111361c783de8877053c19b44359c5a273c36f8a26884f1c541c7800e881b067c39c83e28587021c3c842a9856a0e341f0418b871e30b400740dd85e225b44b78cd9061e2544154897b01ba103438f80e5130e260c1618c4b07da393206ec44d12f2037436f897081bb33644b7837f1bf60aa44bd896f19b20dfc178896d061e25446768977089a25e44c180dd03163d8c62f8e4505ce003c15880c70402378443d87a10876216c61d8606831711344bc84350316094c213418b92de1134178818a886b0944213418b92f2081c0c58434889b25b4187895119b225bc17880031a1225c41bf844d01bb0374174444d800625bc66c896d1a1225c41bf898308b2116c738812f112211344c080030daa261a1e9c6c307a61afa22dc00319b234241ab897088b3000c4b78cd91a1225c44c1873510751136650815710f5111e3958c4b18be10a611f8712855325b41878cd912de0bc4154873913050aa64c18951033e0aa4208c42911390aa60cf84110552003c27685e30b16165c4bc84358dae261a214c35d17dd109e36d898088271bdc1df82288553067c1c482a90ace13cc5e485e288230ad43fc440d92f61c7c4c389831896) (q (ReplayFast.packedGroup 6 0x243417c8919096a164448882bd05e201c4037806d00a6024c027809700a217144128b490ac2249402385210bfe300c49c4561822e24e225ac07100de01b4029804f012e01442b68c4b129a1c7c2bb892d12520394679851f0a4a22ac20a892518e22c0408b43ef8ac2246417c8914855313cc39c82a9071e05b400785e3096a0fba2b0c561121a0c3c48a4561928a245418489210b22244439c80f10ac20dfc4a686d9123916760638bf083c3024404989290a9e07822ccc54f0b8d11564968455083e2e2c3fb45978a9a1bda2c8c91512920c34028807100a601bc027806d115607243108d190f622164147c6210da1042633a86570c8e191436086bf02120a3c26484a3057e003c442806b0dee053c55d811c876302540498365076107160e285c08a5714ac52a458d8f7a0aaa117c317045d161e0cf840d09da33143638cc704f21a82077c2bd0e7203ba277c73110c21cc42c084ef0d1a003a2c0c7130e220e340b6446d8e5a11b22bfc36319a111b627783f310c211b22b9c6291885158618682f9061e244448c890d057a0e2c077455d8d96214c5898d3b18ba1aa46dc4559826e0cea2a3c3a902f912ae2b984aa845f07ec117454389fe0b3229fc67b0c8e0914751453b8fbe2d7229cc50107ea16fc2ef850c84730cd411c8173053a182229ac33507260e4400745338116021c2d9452d8e262f0c388452b9962185401f8a4a8a5314a41a985450a92134c0074529826a2b02290c62b172d13563988aa109a9069e2b78577034d146e20f89d68a2b15bc6f080f70b81144e0b683988a0f0a8479544fd8e261c441cb816c89d3257c05e8a0087330e6438a44e78bf20a2c2fa43618b4a0d82267c739057a133627a8c4e89331cb4566846d82da1c4222fc38319491146275800e889b16442ca800e886b18a40fd860a84cf19fc133441d872612c20bbc1fb1c02189c6438b2f02ee003c158829312960ccc22f86c287df1cbc48b43d78b3e166c00743ad8d82331434e439f8db628f20f0c0bd03c10c0618d8300856f146c28b80e3056d0dae25684f6860303945974247870e0e24007422d8c4e13ac35f42178e5e19f43ba4017802e05c400a40179eae05c400b4211832e1132106c2b9189d01762df85c10936085a02ac9d300ba27044e189cb0c3e10141088c5d045a01544ea8003041a271a116c05d1382274c4e1898b139608440e58d9480ab236448e888f00ba27044e989c3048e262c4e5861f080a0844365885316a221643fd8c5d1db600ac05b805517721b54422405580aa128424c83ef0bde1fa2108c9d3045a08444ea422d938601744e089cb080a274c30f898b000608b44e382f90da2214c5898501041b153c10642479316274c02e89c1048e187c4e542479396274c02e89c11386101411680bf05f21b444298b1316b6349428342438e5e19dc38987110c8a134c01d42318632103208ec6751b1e0424437408f8c520af462186c30e722f2a02ec05d0c2611244e9888f123a23644c589cb138604744e68011011e274416982471c8e18b47b2885912e20ffc54b8aec823b017431389d080bb04744ea8003138e01744e689d3111e247446c822d1316272c4e182470c2a1b444298b5116262d6c36d8e0b002204344e4854f19be21141b3411d823a274c108c71f041b00444e4400d8de2003208ec11d138a01744e689d3111e247446c801106d62724047898b1396270c4e3824701be1b3c001885113aa2c3c541857706f5047602e89cd13a6223c48e88d90486275400889c9011e1c7c123820d074e272c30a86cd10a62d445898b5b1316270c70581cf005e1aa425781bb156a1f6c1a787a7059a1494359831d008e02c405b801f023a04542a683d707a2193c37b420d80ba27341218011011e0b4c11389bf13a627544e4871f0892272c10685251386255c4e986150412216c5a5885316b62c4c447891d13163ca4022420d93a601744e6824313aa004404789bf13921c7c4e586150412214458786d5139e1b5c4e38a8305a6089c12382110cce274432b898b0c8e366c53f809f1e52225c0ec80c712e208c428c828f041903c60cf873901e10b3e32b8d4884870b3c18085930a2e14641218ae486030b3c4a18003138e0c041b5c08f1392274c447891d11b2262c4e589c305f2391c30a854f10a631746158d1316a22d6c36d8407017e1902180c08f05a6274c38e85d106022742167c003138e274c290852513862724047895705a60b3c38e85d113a2123c180c3ed007b00ec01e8714859f274c181854f185602f44c5405d93a2017467f809a80bb004402e4247848e274a131c5030a0234ec6dd405d80ba275411689c513a6272438f857713a2098c4288b870a1a105467e809a84c7274c367824785f2262a02ec22d00ba27443978b650cfa39043aa405d938a274c02e80110ba1017616989d3137e0bfc3678851161e2a0c5c3809b0022272412389d5044e37942bb805d0e0d091e0018687138e181c20a8db684871cb44e8422d8022023a0adc4d3048d051e2be824281ff141420e80fe8273335c4ea40ef833e0c641f040cf8c5a201a008c0110137026c21a4011827200444ea8729019d00461d680ef19ae157c4e98139137e368448e88d90dee262c19f89cb0612270c2738d850d9a004400f8852827303bc39b813913aa335c2af8f3f0dee) (ReplayFast.packedGroup 6 0x13452486570486374439a865700b61bdc2b283eb0a7e003c22f840e809b1cd432b80510cea191402686f7094e018c66088810abe13dc6c440638cae19d43228735009a1bdc2538051011e261432389fb148226845068d730c22018c0db829712d2081462f8831091213245918d891c8a21ba026c0510cea195c322808f009a261432389fb14821cd44d08a0d06ae22141ae835f10de120c23f84a30d8a184415a83cd07a2018c2208255001e25a403d80e30225014633a805080b722141ab89d300b6019e36f8a2a80b7158c06240538c5a310a028c7350c4e195c6218108809f219426586c680930d8472e401392921644488807100de01b4029804f00a2012445580670c26187c30a8925127a2514009893500b61c742e18725129a248433e8b1f16660af422c8cc70b91016e009893500a2014c036806f00e2013c45580670c2a24f430f892507de0244049805b125a10dc36785ad10b615b45a585170a3e14942ce401380a2014c036806f00e2013c45580670c3e24944a284f5009216444888615127a07d40fc861302021ccc0068921012e1afc32b86610ed602d4009852d0471004e028805300da01bc038804f1156019c4a287330b22244430f8925001a248430a893d00920764080891907de24740098b5d129a1f3439087e3012902d602481d9020224641f7833f1c4a03a204bc05100a601b40378071009e22ac03389450c2a24f433e8675012d019e4a2806700a2014c036806f00e2013c45580b512421c9449a8103096903a648e853b076102d6028805300da01bc038804f115601242c88911057a03a44a6824d000602d449a892908c616842a78915124a2ebc316890d18161aca05ac0e9129a019c38e8049016a0a740c540b58b222444033871d01d2253405a892500a2014c036806f00e2013c02481d916662d0422a85fe81d3019c028805300da01bc038804f1156170c25a406780a2014c036806f00e2013c03389610daa0fbc366885115062514033809b10ba1d4c4a680e9124216ac1b181190cfa078208cc04907de0eec19f810102320cd2074c94d00a2014c036806f00e2013c455804903b20fbc3978217070a17fc4368e9a80cf25141f7805100a601b40378071009e22ac3668851150601240ec81011232019c2ff8e9b0cce03a44908191123a0d4416b857f129906461f7804903b2040436688511506246460a805100a601b40378071009e22ac1f7804903b2019c2ff8e9b0cce040445e8899041503a61f7804903b2019c08081190d9a21743a98851150624645ae83bb0b56247419f8a8e80cf25141f786cd10ba1d4c4288a830cea019c490809503c22532033c04903b2040448c83ef00ce24741a882d7129a0d8c3978b3280cf16444888629057a0cf467e8675009207d40fc8a8106aa01ac13c893500b624b42528e5f00ce0e0c0c880e90a8d09e639c819d0d8e0ca413c41e18092164448881f903b2040448c83ef182a0124389871b0e5239340f0893485ab13cc721427989da003a108c7670e0d0256080891907de025404983710771025e04b8960809324e402484b483c324b402dc5a30b5901264a2805100e2014c037804f00da16444888049127a18ac6c7896100b6025e36a894c8093012404b8935128a040e2e1894d0e3a1644488807100de01b4029804f00a2126448e8513016b18b427a880702da0b5426782bd0d06003c0cb821104f2178a04bc5c3049a0fbc2c889110e4a24844a285b103c22452024c1031242171c49a85a7020624842e389350092093442d88271252024c04b85988093040448c83ef06e202d402487e28b8f248408089190b8e25341b885ab0c2a24e22e3c9450e6601c4037806d00a6013c0288499123a144e05386dd12c112663968499159a1a0c2894103928a0fbc2c889110122024c2d8890d12521b3c42d8b4b020602f448a45b1857a16c22e1c71d0b22244438f8721126a24844a2800d801a133a2d9c661110916ae080891907de16aa2d8c31d125516ae1048b450169050e033806a82030fbc04a8093020224842d886cf10b621745a5875307720d8c0a185911222024404982e705de0c6c2ce4143928a01b4037805100e2013c0298591122207ec2ff81d907de16c43678859152e050c399845d129a24a445586151d362ffc33389410b560b3e31684f5059d16c60a1810112421c74390894d08ba25120a1c93502022484392891507de164448880950122024c36785ad10b621742d18b4b0ea624b41dc83631bba050a0f0c1e1121916b61f78d4e8b571684492410180a2014c036806f00e2013c4558101126a1cdc2c88911062e251415e85ab0cc2224444288388b57164448884cf096b24942d08928828716ac48641018b2224441f781010da21b3c38b86130c3e1c7438f893d128a24944a68143166504061f780910126025c428885b170e2d2c41384b5018e040448680e5125a3784126871f0aee171225ac59112220c5c25a8b2b129912d642d871f104e024c04b85ad121a12d42e245ad969624541f78091012616ae08180bd1251169e39283ef0d9d168e2b78577049916861f78091012e101430f8b6d0da1158630f86d087df0fbc490830912290fbe4a283ef126a164448882bd122a0c3c17c890d12321cd42b0871f129a2bac1c583ed0e26017c1b0823e8ac30fbc49a8915061e))))) (q (q (q (ReplayFast.packedGroup 6 0x322a12ec61505f6097210fc6d5130101a6034821e85ef191c5e386c482370654070811a85eb2b342478361073105360a68016821302dc05f8108809f0af4314804f0c0d0b8e1c7805e83eb2a0c0fa42df93e2284c51841398f0a04e216ec43919290b564eb872113f9032e18680ca84e305a40b8811a846b08cc138823482df333c0dc816102de046a163c71d14562774390845d14590ade5998a2882b71c4c0ad8644856b04043d681ec853b22141fe407580ea28d20b5c16b05d101d603a8a1a852f01e42c6427985c602ba00dc39b003509d6265851e84d72f044d14263949e267417c89b684ab295c5218e9b149509361358a8d04ea14d42ac848b1da5090e4b7898505ea26ea11cca25045f2edc4f74217869a2cd2084c109012100c607f8090802700c4009855c80bb00c4009805c842b004c0188262841700c40098366805f004c01742058062004c6dc411f8062004c08f4039802600e20e6c0130399026601880130131007e0098031003d037e018801301bd07e600982f683eb004c18340cd802603320f0c0131089077e01880130685066600980310331041e0098106822b004c0188114808b004c02241a78026307a0c8c013006213920c5c03100260b7a0c0c01300621e2a0bbc013123d05ce0098cf8824b00c40098d148243004c0188d16823300c400984c0822300c43a2410980621cfa081c031002629c2080c03100261dba07fc01300621d8207ac03100261d22074c03100261d9203cc031002601e2062c0130e8d02d600984ae80af004c02b409780261d8a049c0130e850246009875e811f277c0d389da80f71b1473582be80e328c41638a4880930f5409240338e5e123c019403b8db2015201bc1df03d625fa01ac54f185500ce648800e806324144728035121200dc464803111ba0c4c39086cf10b62d2c01988d0806324040388905006e23240188bbf11a100c601d88f90092233447a803711922394482885910a21fec5418b8700620604470843700f62354181811080f70af4314822f062e05dc60689e880e323944828037119201244668035121200ec47c871d0e3e24044788629057a0034470804b173a235418188f50c3e2b9c01840378092233401a8909120a00ec47c803700f61c7438f8721120223c446e82bd1916221433082d4806f239442c87fb007623e402488cd10a22e1c0c0809511c223d4018c905006200dc038407b9202241403d88e1012e1b2a03dc03b11f201244668629120a011c367807b11ba0af44688b9d0121012602489050c4223d2024c90500920c344684049920a1b4442c87b11afa2342019c0310066360a01ac8d1006a233404788e9120a00ec47c830d009205540884049806a2334482830d011e23a401d88f90fa62174610809311c100d604788e911ca241401d88f9006a00c401988d100922384578809511aa23244aa88fa8093012448280978c3e23d2024c04911e2239400188ed0a9e2414468808f11d200ec47c8baf11920c0446a82f90da22a140884049807623e4024862912010126472808f11d2234401d88f90b2629e447089050092232418780968093148c5a68048812f00c401980bd01fe101447a40958c5610dc29282b681270854480408f920a023c46a80970a1224140c087a110b6205c3e9803b11f200d401986cf05ba1c741b18b331201023e284890503021e8442d808f0d9e1c7404988f108ba2402049c71d120a00ec47c8ba711ba377c480408f8a12241404780950126237204ac38b007623e44828c85119a0c5422388c8811f00ec47c807b11ba0e2c26a407b81262412038c61f1a6d01be38987111db20d8201dc90500de2424480803b00e223a403d808f11fa000c36d88ec8077241446e803b01270c24468403b91ba00ec4648905012623c45d38859152e025446a80b5119a18746bf40b580e223a427c88e10c3635fa04ac85115060252049c8dd00762324482890100e223a4037890900f600d401980370b261c3c24c88d511b20d945d887cf152e02d201dc905012600ec46e80e9018a23c2074c03100661c940c48c8f0d9d031603888e9120a01bc48489011bb624140378909120201c44748363018a23541ce839b06c22b4400740c5920a00ec46e809301ea00d401982d305ba1f4c42e80c511e21c941ec40c5806624140378909012600d416e87cf152e01c447480370b2602d66fa86670bf900ee03888e900de2424480803b016a0fb41b040b5920201bc6f689088077240403888e900de242401d85a515a1023e33b808e81270c3c468408f94ca00ec389406f811e235403780930f9e025404bc2f911a10256019803505b5024e01a80371729023e04a88e10c3600d401b808f11e21c7c5b5408f80e223a40478092812b01c44748093012a023e3d2808e812b024c03888e90a4a299c2198095119a0c6c6ee824702410256049807111d20254178831119da091c46e40939192024c4668315012b187401a803718da1b42049c8c911a2024c03d8035006e1c7c390890111e2237400688e10c3631b45ab4093861e00d401b8c7511e901ee482871d01262a5c42c807a812724140378d7e81230be446a408f8dae23b203dcc0311e901c64828035006600dc632806f8c2a23d2036c62703fd018e1fb899680b7094c1258131024e120c0354051810e022429a8172809b) (ReplayFast.packedGroup 6 0x742b680cf10a22c3c5418b870a1a0b5c20a821103b2184451240cf81062774515806d164a28b2036c08313ba28ac0ae89af05fe01b44f7832910a22e1c0808a1100da28a439680e70ada2ccc11c406d82ba26bc515808313ba0bfc514872d02da13d4067806d12f228940f1817910a22a0c5ae817682f328ac0b68a290e5a13d40368a25019e25e430e808313ba05744d782ff0da105de24c89c682bb28a4396816d003a0ab208fc18514561b3c5c7826f10a210540638a830c0e184411281d9013a26ba080c08313ba28ac2c98a2d0e421134073801d132a01844e388990daa289a073ca2901ce0a4c00e808313ba05743868397138e288c08089ef09ea033c03686c512f22894327830513290406515801d01ce057438685931422288c1cb89c7073626bc04189dd05fe0a4c13e83630ada228c224861f0da2214c4288b5115062e1c5fb80d701aa040408f89790c5208e208fc08313ba271c4298b5b11ae2652080cd650d82193c08f81111b2204020aec0e7145a113c0e940ef8db2271a073c17b003a05b44998a2d09a628a436a8c99144d028e51586210c2a25e421a8a24803b136c077801d145a05b43428a28803b007451489790106277451583110e42199c2b688a30146288c6cb885910a2074c54b8b0f0cea19ec1f989950e0e2804512844d02ba032c1b98d6d0bea284405b8176814725e451586211445007666b808313ba28ac39086670ada00744d782130e0e21c45a480e703a6028c51286751451039e515808313ba1c8410440a394561854511401d81062774515872109b6199c0ce81d301ce028c511801d144a3a6c0bc8b5e833b020c4ee81859456058e18489948107020c51440ef85420f12041c18501061a8c35287390cc222444428569033a0f7c2f182a102f6136c00740839456265404189ef099e25e418684f50e7203bc37b8409067e257c500830b16b6214c1478a2281df28ac4ca808313de133c4bc830d09ea1ce42a6889d14020d7415d86c90c26189c51286d1132a28ac0c2866710b22a5c5d78c3112be08c44d74083932a28ac511861f01de020c4bc81c914022b6c5658c20810703bc5118323144a28ac39c899501061bdc19f816301e2257c5ab885316b613a416641638e72288c1918a2501061bdc1ab829d057a0614150836506de0a5c1de82a902f60e92041c995145615340418a0102c6257a1b7c1850542065c1f9800f0d0612421b2c73908ba0dfc66b8a2c81df1ce44ca8a2b05f20c3418789af12f2257c077819f0106091c20982968647061433a867d09210a5e39c8a930539083e0a18644830b288c1078a29052e1ce4191818506ca174c35b83de830b0c8c5148739041e28ac4ca87d70dee193c448819d07ba0f7c17882bd030a25e2191ca290e7228ac4ca833f110a13cc33083d30d8a184c15e8979061a072419142978e720a5c442856709e619842f183d10d890a5e39c829706ca224435b8cc286cb13cc39c8769053a1af42ed42978e721f5c37b826d1121050e128824b00b6003c23f86bb0285083e5158995041e0be4186830f135e25e44af8247052e28a2041c7370ad222742b3835d01050a5e39b82bd09da3b5c2d98302841f0d94107836f14520a5c76b436f86de22142798a2886df28a45008737145613d44f783150ed21bdc309854d0da2214c5898aaf144503e61c080f886cb1cc42c0420f841e28a435e86b70ed1083e514820f052605b41df83c90fae1bdc14bc6570921083e1e383c30792179423585e283571b3c515414d86de040a08fc0bb05ad039e14d829f07460cd40a682ee8147136c0fd868b01ce0bba030c327027228a41938a2b061201842b6811f1442164c1f78a1080c328a41a0832714560c241fe83ed135e0d94030885310a2217414b80f316b62a0c3a98bd7059a2d745fb8d4707660a0410780a301ee06aa030c06114550ff651583090d9e21743a9883507da26ba1f7c6cf052f271c429885d0ea621445418b5b068228ac18483fd0ada04e41f68b1f07de26bc5128a2106ca03cc19e8f290aea351c14b83b287df271c39983a7014e0fba1fec9c7074e047c36c8a21145a1ccc117c0a70135047e4e3822f023e1b641a88a2c845f28ac39283090a1208bc3674369812a2892117ca2b0e4a271c1a0830910a6214442e8b5b15061d4c5eb82cd0db2343c5168351135e0d945ae8bf71a8e0ecc42b820f0502028c0d5c0db05561eec3c3411f94561c941a089af06ca0bfc1d388a314222eac1b4885310a221745ad8a83170e1d4c5eb82cd16ba0ecc0dd8d3d03b206ac1078281054a25e408f83e9045d0d4639383510e2619dc04d4351932a006c1b18a2b0e4e11745108725138e0c241a08bab10ba1d4c1d982a506a2195c1f7c6dd144d0fb66f68ad100350d561ca88a7072a16d46f681b9872a1a0c11f81b902ea0d521f5c3950ada37b21e6ca2b0c4218544bc82c514490eee16c83ab03890ec6525800314490e7651180031485059e06b82d902ce09ba1ccc251001d0d9e2148aea86a308a456840678baa11a438e806706a20d0e17a834286ab1f9441082ee86a3293c00186db14550d0e32b867702b61c42033c9d30baa000c033433d83d60db416b40f390ba1d4c4288a8306de03cc1da43298da2187c51143158c9e288c30f88890da10636049818c860f0c746644303857a)) (q (ReplayFast.packedGroup 6 0x288c0148851170e216454b885316b62c4c5a883091146144428681650ada0fac58f89af03be2892080c01713ba28ac00e8a210e4a265403089c714521c9c17a8a11140200dc5138a23005221445c38a8310b22a5c4298b5b16262d4418488a3082a0d544d7841b03be28946cc82a715f103de049862480bb16fc28684bb00b903be30a83090e4a009c0e180bb1c16358c68e849f03c1033e0728cf30a3e10f473b8ced05de320c087827902621c2a041c433001d010e55781c500860ebc10e405b8e4a240c08a40378e4e0d0a014ca2b003a288400b8bab13b9005e00b8a25003a288451580290e3a1c7c0808a2d1452027c01e8b33071e0584144809a8053005c5128029006e28440248a2b132a00745118a290e6a016c2d782b1010625e41868d970c42072448988530c9e2d4411685ed01ee27ba041c2bd0c52331a02dc735002e2894014803714220124516805b057a210c1ab80ee80b7005c5128029006e28440248d09138e0d5c1d4404996120d8201bc029002e289400e85090b521cac01b8363056d00de5158995003a005c51280290a1216a404189af05f21b3c4288a8305ae076401b838f1eee058201bc01d002e28940148509019e16a2014c017144a28ac4ca809f145a012401b830d005225e201bca291456005c51280371422027c02d8b8f082a12440248017144a027c16286750cae32646848c0f0c8e271c0a188c6809300dc5088017144a027c516805b145626544d782f90db21b3c4e38851150628a4024836307062e3c16b82b11735012600b8a25013e28b436c89c706ae37ec19b81d31942050c4504037802e289404f8a2d009226bc36c89c7006e1242024ca2b132a005c512809f145a00a44bc8d09138e1edc0244029802e28940148cd680b7005c512801d144228ac2b6809f145a1c7c00b8a250ada027c02d8490813f1cac5848b63084d016e2b68017144a007402d812519a5016e2b68017144a0494516811f00b626bc4e3809f123504963958c62823f15b4516803719ad027e0fd83d5048e321202dc017144a00745108cd50ada26545158037135e00a43db8979009313a40658a22806f0d5c00b8a251456265417c8037009210fc21e805a80930be428f80c70d9e214454182db03b218440248171066d016e6508337066a04c41288932806f0d8c07c8689087e0f5430381d90c26354200bca2b132a007451088a3006e280402d8101002e0d8c1c2837f01f228b44d784b905f23ca4367897910a621445a88b1316b62c3c54186d5013e0b5c51380c703d207ac08f857d0d5204947058a22823f03e41b187071ba6199c39a82bd0cae3bdc1148274802f28a400b805b020228ac6018a22802f016c01b8033145a1cd41ab8a2b10b22a5c36a8a270cae328437b8a23066e0cd40a786150286005c322866707e617d41d48b7480b7016c515801d144200dc514803d145a1c7c6698a11132a228c1b1837f01f226bc25c82f90d9e2e3c428842503e9016e00e8037145200f41ab805b066e0cd42488ca107e6050c64c405b806e0d5c19b805b003a00dc514803d08c61cd41ab8169024e0f7c1ee889100d60a1425386450921016e515801d144200dc514803d145a1c7c6698735142228041ab85f10cce118432b8ca10dee288c19b83350a9a185402d813118ba2b4c633403d8e6a0d5c1c2803d1bd903ce1ab872b070a258c01ec713047e05d45594037940200745108a2b144618544ca89c7074e00dc3658e470e3e28b436e824e806f288c01b8405003a28845158615132a228c4298b5115b6072c079803d0eb205cc62e40f390a22e1c4298b13003a28840808a110a0216e45db403d8c2a214c5a88adb0392101432a861510a62d4456d81c303962ee442c87fb1626101422b8453093610640848504806f28ac4ca89c7144600745108a01007a335c516872b142238b451389ef0be20e9c4518a29049e195c33b82f901be391c0298377006e2a1a01ece2d144e04e439580f314ca218401e4101803a2884515871f145228b4019c72f006607c41b040338e5e2c7401940f7880a2802079c72b07f5020e04189dd0716033e39582b68107020c6cc8a2881070e541a88a2880570fd4015401d810628a400e89af058e28044ee85b51456228c399845d145a0674067885303a61b544ca8a23079a039e5ad8d0b16262d440e780e701e6140c0c0801f18260d2c0f040f389fe36fc08340e798ba17b40e58106819f00744d78a2901060b1c0d5406d81da147a00ec9951456020c4ee8a29003a1c743908a2d093208ba00eca2b0106277417f8a29140216d44518061138e1ccc5118499145a0dc400e89ef062a187c2028b2510a621745ad87531a8e01b42cb8c5c803b020c4ee8061138e1264516837114461ccc51582ff05a6280400e88a309ea1b3c429885110ba2c4c5ad8a830ea60bcc6a380c716b2088429385dd0a9a22743778215041a076c4bc40a381fe384c0c8406d90a22a0c179885d0ea6214c5ad833f1c4a0ed416680f3092603dc09f818c803b020c4ee8a2b02c605744d7808313ba28ac0368a2d0e4228a40808a1101ce00742b680cf10a22e1c5118a01132a2e3c20a80a302ee27bc11c8405023e2fec4bc41779452020c0368a2d0e660404299801d09ea1b545138657059e0bda0aec06d145a020c4ee837114560bfc39081011422) (q (ReplayFast.packedGroup 6 0x161a099c1590875042630a8c12804300840844051826601420c8c7370821030e31580c2804b00941024023804607320c6cedd14ad06161c38bc483031c943a8403d893200f2006c737001905fe2a78aae82fb2df445d414384a6050a0bdc88b117505e616a89fa82ef14ac52b416f8e4e117201fc06f007d05a60f98a4882bf0a8c527415395aa27ea0a5c51d148105265618a0c82731d2c52b41139d32295a070ccb114ad037646288ba811303744c2401d85e2298466c898d061e25642548a6119b2279c1588622800704e4184800313cd006e023862b02d1000e5308cd902720c2400189e3058a188c33e849c800704e4184800302720c2400e801b13b604e4184830f12b23364530817902b5006e04481390612006c5c989d6803b04e4184801b0be20c3c4ac8cd914c20bc4416801d09ae1114047890f1bba05ec0ad4037855e0d8200ec03702720c2466c8a6107da3a6400e808f835a26fa00ec6d513ca195c60d86d7002e0cac440824d0039022600d85f10ada04e4184808f14c20c3c4ac80e519b2147c4168415006e277c4eb861b0d96216454b83ed1d3230142b889e5002e195c0af85411102158c15c86e50c3100de12481388053150400b401b82720c2466c801b0c5a279a00dccd914c204e4184830f12b213e40b781f70036031c07088ef05ca00a438e85d508d21a0c389402982961e844f0885b1805006e09c830913ce006c09c8cd914c200dc2758309061e256427c89db008e0bc404489d9011e05dc429885116262e1c0d6850d137e105423883f50a0214142a680290162005c08981a50292054c29441779806278201bc1390612000e2ea8469000600dc03786db13c9006e0b78cd914c207dc23b8cd914c204e4184830f003625620b7c13906120c3c4ac82f114c2336417589e71776011c11981bb09f2031c07088ef09d6052c40887a116a2216c4f08615180617ac38e85d50c9e1a0c35f414b811e143c4ed413999b22984178898d0626254c0be8993029605bc0bb898f008e04e43158b2f02d2252c11e417782fa05dc4c9417d99b229844c6831312a62a6c6ee417b82f6135c23b417999b229840fb80e50a3e39341eb8e990dae005a0bbc997131a1c9428480631726266c0bb8851022e26620bbccd914c20bc45c384010a1d052e4c689970e4a336453081d903f607cc0a5898f0c36107c5b5414b99b229840fd814b131905be53083090626254c07082f11cf60bb41848a61072609aa0a5c31312a604e60a5899e8237152c00b40098c5a2eec02381770012277c27c85d513b605bc04789e11806214442d8b87104e046c26f84eb0b8a003c0bf80e108fa09c40be411b808e18b409c8475011210546208d5e801318b45dd8047023613d44118733030200220a5ca6119b218b45dd804703e60bc40a58179023613d441187331a8a060626c84d70d7e2de444a85dc82f326341788a6119b207cc0a581771d321c84023862d132e13e41fb899302de051c429885110b62c4c5c388270daa26744c886d70a1a14e400b84150a9a175c49d41778c5a2eec023845b09f205bc1f6414b931a3364023862d0a4e14944cb899313221c940bb89a3000600dc2a7814b028d05de5f385251326263429389970e4a018c5308cd90c5a2eec1788bc1028e1b5c4288017170e143c06386571b36003c1c982e882d307ec2908235111a321a0b1c4d1089a07dc0ad415d8a3e132c598844282b7039418d82ea828f1b3c60183091331029e12f89b480df195c39380a70cee2b3c037815a827f187c69940a788da1cb424c80a6827318b4556409f841e191a00dc089013e006c1c9813193d61b644df409f86360ba2024c049013d043e0018036820306d40d8402993b2153c4ef401d86b2092c0804017944628a4515801713ba2654014885316b60494589801d1442043c66f8a00824b0c24600410f821e27bc00e8a21002e27745158725132a0c24014885316b6216c413885d0ea600dc516811f0daa2d2c4288b871626228c0f08091016a015c48987bd100620744bc8125027e257c098813906ea084c1d580ff09f231e4508413f831201142ad81c482730074510801713ba28ac3928995061200a44298b5b10b6209c42e8753006e28b408f88a3012227bc098813901ee051c07f4139806e28b44ca802910a22e1c5878a2b003a288400b89dd0e4a15ec38384c70cde0da45084131806e12445168995005221445878a2b003a288400b89dd0e4a04c44d782c509f22894669869e826300dc5168995005221445418b0f1456005c4ee8309003a2884392837b067a0da4669412592f218b44ca802910ba1d4c4288a8310a62d6c515801713ba0c2400e8a210e4a0b2c14181bb0312257c023812507660a941558237196e0c6c4d74125802e277400e8a210312257c0c18037092228b44ca802910b22a5c1098373058a0f3427c80ff144a31a4508411f869a085c16687031ac5043e01b8a2d0daa2654014885316262d4400b89dd145600745108725114601845004101857209ea030c6a919be2ee46ca826503c100de4ca802910a62c4c5a8801713ba28ac00e8a210e4a01844e388a3144628a4393803714020bd45138a1119be043c08089ef0c3e10146ca84170d2e14140e18108821f005c4ee8a2b003a2884392899500c2271c514872705ea28445008037144e) (ReplayFast.packedGroup 6 0x5e4139c6d7041b1b6c52840e7828a050407388bf13d6283c5218a1f137a294417f86cf10a621644288b5116262d6c54b8a83170e026c1068a4b13461854579841b0ca21a5434b810d0061083631384f50e66099c0ff800f0db605e2073c09b093a09cc09c86cf0dae214c5a881450b6a08343ab8eb5170a2ed436a80e7092d08360a0862d09ea1ccc0da817912fa09d40e5800f056613c43638e25041909d62ee85e317e607ca139c011042705140a0862709ea1ccc13381ff001e1b5c0bcc1b5042505162da8145027205e413988bf13d6283c521800b14a2268c30f8a6d0da2214c5a88b5b0d2e1944685827484e71c8424e4145827216d4367885316a209cc45f8a0f13fa290c0058a51134604fc30f86970ca2051413ac6db020d09ce24e813904e316d4367885316b61b5c36a8497156227dc5048a3d0c3e039a136cbaf12d5059e0dd8516826f059c32f813684d70ee45e783b4828309ac52a40c1897612f45c7405993aa27ac45f8227137a050417e80d50126025c3cd877d0dbe016408388350182140a135c01114a609ac4f340fb893e03ea135c23b0c6e2e342da88b7141628fc4cf82490d9e214c36b822914b2039a129c1cb001d006e00d89b8826f06d40648167037607cc0a481ab06b2092c09a800f026e0cd41508ef8845306d41148253039a072c14a81f5001e0d6c097835284c71e0407f836d01b1059e44e81bb02ce0322129c68b0d12094c0e6800e845306d412982950451094e3458689049f003c09a81f280231b6400840d78b0a035c13741f58f8e07d2114c1b50452059e0d281ab1c4a01ac112812f064103f60b3828d049903260dd822880cf019c4f08725145d02ce05980c901f9093603c884a818b17046ab80c4802f069404f801680370c6c00d424986120022123c6df002109161f988b1126e1224122800e848715bc2b88a1e848312cc16f41a193d60c444c3414d86da0532062c55b018a206a0a4c1b1005104e60a4810f027105260a48a610342013436d8262827329840d08149009a04e211bc1ab0c8905661c18b5481e318a415e80f118f6056415885070b2a1e7209cc237027108d611a80f0847b1cd41e08f1b074a1bdc1b58e6a81c7064c07141e387ce092c17080f903c60f2a11cc5570aaa0d3c06287d883eb07d432242378daa098a111c645150207d60d2806a813f04d41f9809e8187030c02941498292088a0d9c737036a1bda0a4c24302920be453082f103662a6c58841b382920be405189a317ca29820a9c2bd11221cd40a941a18446294a071c0e30a4a1f220a9c35f060d05264dd8223036626ec5d1824314c20bc415e8149137a1cbc171830707b60e340078683021e10340df88911dee12b40fa414993762e8c17881b314c2090c15e8149037d052e0d280288293052c4dd81a102a62e8c17881b314c2090c15e840d13621c7c08b8853162615340d08153155e052211ac739110a0d7c1ab889108ce13cc78d8e6b078a0a5a0d9ca6106ae269436f86d9048106864dd822314c2090c4dd8ba305e218b42d88047057a08dc0d98de713d208d2061c5b10c5a0af414f81a10cfe030a11ac5b1008e0af4316823703660e9c6a68b1107c6014c1bc8193056108ce097801684630c34044422f81f20cda116ce25066d08a60da8028844b04dc0f941058e6613d47358225099a1b1414f8104844b1ccc27a8e6b05660a44082c4f50e660bbc1738325020a100a0b8c17105dd088600782b11aa9087673e8d548117022c276867f0d8a1afc1398629057d086e276826c842704d40e681f28383046c0f984a70381083e0cd81f2841b0a6c19a408783e2021a104c49b0942127c67483b683731c9c1f681b9187904061bf83351a560f941ed8cad157d021e0ed806a80a3021c0808050840b1cd415e81dd075907de460839104060c9417341bd8e6a31120cac73506ae065472186f70cfe0daa0d6c52f0a2d066e0e981ad001d065639a857282df061c0c1803082cb1b6c527416393ca1c9451940a5897610ac3f787f50fce1e2406c80a50a6e1b6c24a847a806f1c9c01b83ec819b19ac58140a3933e043c0378c32803b187c19c4009931a000c5308cd9061e2564004816313b500260018a6119b200744f1898d061e25644f382f10146275c29380088147000c53089e702de000c4c6830f12b2279c5308a5b1ae200744f18cd9037a07dc4f580a306fa081440940a38006298452d898d1ae20c3c00e89e313ce33644ac81bd03ee27ac38e861b0b6a0bc40da89d9040a204c5db8c550b0615b40b286fd018e028c13e80cd032a178c26f89e10c2e2ddc63840cd836a003c27685e30336224437b81f305d20cbc1d040a3814603343fb800115ba0ad42fd420593d62a5c4f086fb0c2d07de30d86cb10b2214454b8b8703ee27ac30d8bb718aa160c0b285f909ce0ad400080cc83ef01bc24c821a837b105462681bd0a36276a04fc07f013d00f6019803c83eb14c42b540158a62005200bc549002d07ce2a28016826f04dc00b41f18aca005a0f1c53d002d04a60948016825f04bc00b4135826a005a0efc481002d076e2b1801683a7167c00b41cd8b1e005a0e5c58b002d06ee2c48016836b157c00b41b18916005a0d6c59b002d06ae2468016834b121400b40dd81ba077a08fc723023d007e00f880a833b0e2c1b341598e72)))) (q (q (ReplayFast.packedGroup 6 0x3ee04080c70aa1033e067808103ee03b4158800f1a6a10fc0d640e78ca2039a077c40b00f503ae36a8a1880f700246d3401b8036294a018c1db0295006e4f3801b047618dc0048a550baa000c03d8a3514b21b344298b51170a21743a9885b104e21445878b5b141628fc523899f1d3600c4284808512061a7c38380ef039e0dc470580b503c21ebc04ec91303d902166288b5b16262d442bd81cf00c2047c705809303c21fbc0e88de88063282c3668851161e216454b807514361a7c634803080f7002452a801b133e282c33385d50476000c51a8a590d9a214c5a88b85147e291c36b866f0ce200c436c807b13a100c6366885b104e21445c3885316b62c4c5a8807514362edc4818cdf1c1603dc018401b8036279a03dc29503ea07c41ad812f03e60d4c0cd406d82f6221a018c16f0b89006e03d80090baa00c44388b4903021b2c12f808512ce006c14c403180f6282c51f88b7047618dc0048a550baa027407d803110a621444cf8b5116262a0c089806d00c227e2036c43701d61a2c34486d7033601b40074113933e22dc62381d50e0e031c030856d17aa27e207dc5d514aa282c45b863700ea286c3838363188e000c4cf8ba704de1f1442980c716262d6c1778cdf024a07ec0f089131305027603d8a0b147e22dc11d8637001229542ea866701f600c44298b511626027407589f900c2267a075cd2f16c210dc10182011a3e259c461819b0a3e3b0407680eb05ba003a04ec0090baa01ec505803110ba1d4c42d882710a22a0c42c87fb10a6199c51f88b7047617c431b8a55188e3cec04e81d905161844697841513f231c425f811309c2093417d857d1206078204ec9b914aa02744cf411396a208aa07dc66700f6282c45b823b0be218dc0048a550baa01d450d80fb02821b2c089885910a2216c10487b1170e209c2868903000610540f0861104ca09840ec81fb0432260a0a0c61316ce0a62089c667141628fc45b85f10d96214c42c885110b62d4458987b1170e209c66f850d098e240c20a86110c0e07640fd89830c6a0c442248d2901261fbc55c842a81f726e479d825f171e21442628a8301f901ee0048a3480631b3c04287511e76347c4b340098012295c00881410012295c13e8ed5001300240188141148605dc4d18113141e27ac45f86570c6e1ccc368885316262d6c0a289d50692049403d80fb03c105160a080090062044c52181770da2214c5ad8b131346283c4f588bf0cae18dc399827b19ba022c03d8105824a078203dcb5b16a217ac2f4820b0332153470482cc8063050408e800981360024521807b149618545288a0f0226268c38b885316a22c4c5ad86510d2e1b6c0a089a30226283c4f588bf006216d4082800b0a02342c083407b8012290c4f580310282006407081a1130e1b444298b5b00f6275446b89a280f70504018800914a21b6c03d412d8da229b4429854d16b6305c37b40098dae0022073c6970121022e2a9880e801300c40a08733036a00240dd81f309a22f342f184f3013606d439980591d190026004809a80d31b3c0a38168801306d40a0808b00621ccc02c86f71c4a041403480e713ca27844f1800913b6275c33486151eb61c5a034c63300d104160da873300b21bdc71284f302f209d40e58105001d039e39084f303ae05141248169132604b40738c53131d075e31684cd04ea1afc15981cb0d3905163908270811700c40a0809b0dae01ee39981b502f20ac431180590dee0d64712808b03ae13cc03481fd044201ec3018eed1996077c25b405982f206d444886f1025e0d4c12981f2806305040188a5700b2047613e801080b33b54018c1410062051409c811d00b207fc4f589bd1496084c13cc6df13a9084e52189a30c2a283c45f86570c6e1ccc26e844d0426031c368885310a22d445ad8a831c16342c17983630f1e22743f586f713fa38945dc849303c1084e5078b590a3227f4005852305a225aa0ffc1410062059c08ec141028a04e432b80310e6619d40ff8cff0c8e015408e86290022290c4c389eb134627f446b8ae10ac1051604d80310282084c52881450db60162109c1410062084c0b3c6d700b1039e691899880b31ccc0da81bb019207cc3f5882d02ce147c29188148063039c09c86370062089c02c88bf13d6283c5218a1f137a27544d1834102ee0a1c368885316a22d6c00f8d0b024a045413f81e080b30044018c0590282039c09c81ff04f6304436b88bf13d6283c5218a1f137a292c0bb871710a621644288b5116262d6c54b8a83170e382c66e8d0b15e6106c19e803080b3039c09c85b50d9e214c428885d16a22c4c5ad8a830ea609e4113801113d6283c5218a1f137a268c6a382f302ee073c02c42798282039c09c82790d9e21445c38a8310b22a5c4298b5b16262d4413d8285117e27ac5078a43143e26f452589a302ee0fc419e81cf15e604347058030850b0504073827d8dae09ee32b8733036a005c74642798282039c09c81ff0d9e214c5ad801113d600fc52189d51346235c4c341ff8cea195c3998dc91502227437b8e2509e60cb431482f681cf07fc0738c11027209e445f89eb141e290c50f89bd14a2292c30a871710a621644288b5116b62a5c5418b871c1619446858af30d2a106c018427997b2039a0ffc09b028b05140a0862709ea1ccc13381ff001e) (q (ReplayFast.packedGroup 6 0x281c4c8818f1552097419e8217004a031410887070306062428686670cde046411b807f0141009630a885d0ea6214c5a8856d0af615dc2be802501d2124c13f81c70f0e389406d811b064206ac050402b8012175400186cf10a22e1c5418b0f10a62c4c5a8801b000a009c59d822700da18dc6d386d9134a272c4c5800700c2271467f89c0804f001400d86570cea19140d28237013e372403f82231c4a0cdc5a181f1044900962bd857d0225008619d81f103b6360200cc555079d001e2bb80d70e0e2e3c263828d04220932000c00101b5001676a801b0012175402d89eb1472290c002818d04be300c003400580b6294436d8004800f26f400c8a4a800b216c413885316a2016c50780091472290c52889eb117e006c2ea80571206000c4d18005149618543288697016a024c3de80070086261c00e896b004226f427c815b13fa07645dc863904a900864c3885d0ea6216454b869505562f44081866b019a314465389fd082a108c3168525008e00840158472803b216c5a5885316b62c4c05e801d0089001e507885316a222fc42d88271206185407387810ca21a5c4288b8710b22a5c5ad8b13143e09bc5db802d13fa03dc2e28183031205bc02180dd12d619b44c389bd01b2011c74d862d0636173c271400580b6268c0048003141e27ac51c885b104e175402b89031696214c5ad8b13148622fc00d8005000e187c31080a6800f283c52188531626337c45f8b5b024a024c3ac80b50f7a21743a988590ff6010c4c38019137a001c4b58041012a27f40058aaf1b2a007422b82c90b7a0a0a003c85b1696214c5ad8189016630d40c58eda800b17c402d89a30012000c50789eb1472216c41385d500ae240c5a58851170e2a0c4298b5b1626290c52888bf0036287c66f86dd04de2e3c4ea8415024a02443f680250c26038430f8621003227f402289bd0216001c00281c3085631f463c83ab197229fa003c0d510a62d6c09280910f6a024c20a88510dba17c4004800310ba1d4c5c38a83107a2c4c00d85d50132085400384210a9a040c1318cb7051a29fc1d981d9035e0cfc258860b0c7a014432783e90d5e1bda012ca0f1486214c5898cdf10b6209c48188bf16b6287c09280910fda2e3c13785f110a22e1c5a88043130e00644de810b183a009400281c3004e347456d8c1309fe10ac03b805c804b287c06a88bf10a62d6c0928093012221743a98851170e2a0c5898a0f0132009421081511a3a040c13182c9050229fa02bc85d0ea6216c5a58859152e214c5ad8b1316a2016c50780091472290c52889eb117e175402b8a4b0c2a194436e8003092e1aa434b80e7016a024c02187bd0eb2261c04289fd008a25ac0318a1f09f226f434a82ab17a203fc33584c30151018e4298b510c2a2c4c35480e70f261a5c328809710b22a5c42e857900c6048c33684e71d36237c28581e7085a0442031c85b104e21445c38579005a03d4081816f100605cc0e2405790a62d4402d8a4314a2002451c8a0f13d622fc00d85d500c6006407081a1130e01ec4d1804390a62c4c66f885b104e21643d886a90196072402b8097017a347463e88030eb6010a031c05b141e002451c8a4310a62c4c66f885b104e21643d88b5b13d622fc00d85d5137a0bfc03184970d52049402b809710061d6c06786210196072405e8d1d18fa010e27f8042819f216c5a5885316b62c4c45f8085014f27f4022825912d5021642c87fb10a62c4c30f8405155e3b6c2db8d5280c7016c4f589bd05fe283c0048a391486214c5898cdf10ba1d4c4288b8715062d6c45f85d5143e042c2ba80630d520494048809301fe053465b8a7f077207942dd821480f7194c465405b8dae016a034c85b104e214c589854f02fe318202dccf500f600242ea80691d6a0024042807b15ea1754237885b104e240c5a5885316b62c4c5a880a70daa22cc522861500b6073c4ce8061024a27dc0f08c9d043e011427c896480b700242ea8851161e021403d8af508de1b54522869f0c2a22cc42d882712062e1c4298b5b16262d4450c842f005a337c4ce812503c22584069805a814f2bd42ea80cf01de029c12f89b2819f214c428885b10ba2c4c5878a83104e1d4c04d8a690daa240c4598a3d02be3dfc4db8a4519be1c1c12e837b0cde3ca405a80fa80f7127475a807b0012047c042807b15ea03f400d80090db2045c36a89cf019e074c0cd82b104060e4410e4117810a00242ea885b104e240c4288b8710a62d6c5898b5100362cb436a8a19013610bc28680c719be10544ce8061024a27dc0f08627122626040fd841d04ed03f600d80090baa03f40a0811704be0f6412c89a8828303f400485d510a6214442d8b5116262d6c5878a83104e240c36a88b302be3dfc4db87070cce267466f81251bca01840f081d913ee244c727898081fb17c400485d501fa047e0018ba681fb21445878a83170e1b5450c815f1efe26dc2868707098a03f2077ca2f146217546014085893a3ad400485d500f603bc0018af5174e21743a9885b104e214c2bb86ff0daa22cc4ce8a450c2a0212089c07901f705bc3de826a814f300c05340ef893a3ad4077807b0ada006c00485d500062bd45d3885310a2216c5a88b1315062d2c36c80fb00da1b544ce8f7f136e0b6403080c713ee096404040fb819e03ec1808d1f09f5) (ReplayFast.packedGroup 6 0x1160008197036a07cc14b81291121010e18b830100962e5a020c0010092295c0168eb7006b000439a86750cae15ca015c10f00560592017c001062e0d5c1bf88c7121e01f46fd8ba108f2095a016ca53000b00140878347000a0004395810f004600ac07986df13a100ae2778000804729944308361084d001652a8edf000a1b644e886d70045009e000837f1bf50096072802501c621d404140258a4a299a011c00106fe231c3c78dfb04a2050c09a812f001e1f1c035864509b600c2002cecf1dbe28fc00288b7064e3c0c00083a70272267c36b800705323ae44c1885303922d445ad802e80132dbc00083a70daa125c75d802e800f00041ab802300121aac012819b075208fc003829503e900960a4824e8037145c28c882d102a046a003c00106ae01940978233000e06c400d40098046000437187c703ba002411981b1001d008e00081f103b61f1c035824b03c5007e00081850899007655280888033000439b80f90f1e37ec44e8018800b29540028017047500660048398802f1b5c09b8010800b295411d800500021cdc00b8ecf00020d5c1bf88c7015a37ec6508319062e09441038b20802f296409c86d110a62d445c28b5b162616d40008a0b147e267c5238e0b0dae004408683570366193c2f4820b080e041a001c0030001001652a86d5149a1b5c002400980020d5c1c186f7066e049c3e3400584523b3a001c1cd006207cc14e81290f8d00060018a530002043c001806f02c9000e0048023000600644f340038002043c0018a3f00de0e7a001c01d0046000c00b80090002028c087801908d2001200cc00100de00dc0dc809a800b00144298b1319ba022c5968b5b14b228d42a78d130a02062c36d8018803b008c0048001141601bc01b8a0903720c7a00bc01d000200242f880230006028c087801700de00dc0134017800611a44f386cf10a62c4c42d882710a21f545c385f105a6043c51a84ab02aa005a00ec0090002282c393806f0cfa30f419840098046000400e800300de11a400489e7021e028c0378a3f0d9e216c4138da90956214c589854f1a2636b40458b5b16a22144036863719ba018400f81250122024c3c08801004a142406d89b915060eea012c6cf10a62c4c66e854f10b6209c03a8a1b00d203042df401d8056008c00080a3021e0074001800510a22a0c4298b13004a2cb46d486db004e27944db8a3d14320cf406f40058d9e0014033402b8002043c015801d803a026a015c5f10046000c00080a3021e0094013cda90db6153c45989e502c628f450c813f1856055c6898ba70ade02fc20383ff0316216c5c78c7d104e0d2c3df809701823852012c6db1411008e000810f0046091c394889f09fa05b44698486803b00741a340238002043c1a384990135007639382f480370ea40b040179436153c28085030ade36dc6f087bf0a2a23cc22580a4801301bc50540058e2e01c2000c0011b9e00240008005002e000c2ea86cf10a62c4c5078a391346153c2808035011627ac45f8b5b0c6e290c0bb8cdd033200660828c12802f1b5c000c0050036000452b80170026242a00bc00114ae242c00d80050cae005c002801b0cae027c00c822d1db22d0a00cc657013e389404680068003001400d8001002604c400d80050002004c31b80090baa006445f8a0f1472290c4ea81770d96214c5a88b1316b6000c4d181251a160d0416680b7022a337c0f0401980360014000803b0027195c04f8013002f076c00b40138746389419b833b0726092c007806b036207c41194007806207cc0f8806a8003001431b80090baa000445f89eb141e28e452189bd02ee0bfc12f885310a221745a88b1316b62a0c3a980071496004c11389d504ba04ec5ed81e9003a00641a081cf003e150c0f08b7a8033337c00c401d830e0d141da401980460784084401384be214c5ad8b1316a20bfc0bb88bf0c6e0c9c4d186a91c161dcc0e780b4800f001400d80090baa00fc0138d4a8003001431b80090baa00ac00082271676023c00186cf10ba1d4c4288b8715062c3c4298b1316a201b46d386d9134a272c4c589cd000e0b5c16c8aa90c2a097466f86a9067a07a400e81e100261c1c6f4811509fe19bc0688120800300ac00485d500061b3c4298b5b16262d4403680050c6e0c9c00089d913be27844c689e30c2a382c01781cf0d52070c0f080131bd208e42a14001805600242ea80030d9e216c413885316b62c4c5a8806d000a18dc53480010e021c0c7b7837306e209a44d589b30d52382c00c86151d36024c0f080bb0f560272000c00914d2001400d8657013e00ac2ea80030d9e21743a9885316b62c4c5a8806d0c6e0094000802d1366262430a8cdf04ba1aa40f08de90416150c2a6833f09ba07cc5a18336805b001400d8657013e00242ea86cf10ba1d4c4288b8715062c3c31b800715520b6419e80c7003a1c1c333823700fe02bc0588c2b0a9a089400b8e25168e0cda00ec57b0afa03a403c87870f7a09ac0c485bb1ac230aa000c6cf10ba1d4c4288b8715062c3c4298b5b162601b451d89b51336337c00382d705b21aa46a3809303c21e0c3d5884712260074016870706f601cc00081ee805b15b42be81f31ac215346154025801229a4002801b0cae027c01585d500061b3c42e875310b6209c4288b8715062c3c0368a051356))) (q (ReplayFast.packedGroup 6 0x26007810f001a04e40038001074e004c0048a43117e268c4c380e1141e294436881c90dba06a44298b5116b60042004c00d000e003c08780130e3e342475a80070012188410f400982721c7c367885316b62d440038008802b003c08780139b4e28e2007c0050002003c6d48001001a04e400383a70dae290c45f89a3130e0384507828f0392153c4298a6d002e2d445ad8407064e004601c85ea801b00040168735000e003400f80370026006c1ab837f118e009c3db80111742225c00e80ab07be0aec12b8cad1cea399c00a8133037a193c35a8b7f0eae1b444298b5118e61b5c5218987193a292a00fc001005a1cd4009801b06ae0dfc463802700920c6439e8ba105de02ac1ef81b70576095a00dc09b00270004016800700de195c009801706ae0dfc4638027037a32840a1814f193204ac1f983f902e1005e36b8278802700b432b806f000218dc0068735000e004c02a8d09182208c436c8a43117e28e4507898701c20724147812d10a6101c5a88b1316b61aa467b81e10bd50036000802d0e6a0134527801714ae00dc0068c4a8023000439a835706fe231c024812f026a0c6444881a3037a0f7c15d8086801b067436e8175118e274a003c025005a0004003802900360034015820c801b0004006804d08da00fc0088042803700b40038003001700bc04d400780520004016800b000e287c007c03d00de026a003c02d0052006c003800f0002007c015c03d0135007e00d802d0052001c106800f80021cd4005806f007e195c50789a3148628e4525854f04860b042e580c313f9001e00d8029000200b415e8735021e0e7452b88bf147226f409c89a3141e001c528809b03ba003c00f80331495007e06f86151c8e2c2c34a4007821e00b450789a3147222fc52b803f000e05dc1d889d50da2037c42881eb06ee350a00dc029005a00ac00f802d0036026a00fc001057a1cd4026806f003e283c4d18a4314720fcc2a781770712017c136402b805a006c04d8001062e0af439a801f07e60e245e483db00622212014c02d005200ac36b802f80020d5c02c81b2805700ac04d401180021cd40084029805a00a40158001057a1cd4005809b03ba00bc50b800f006719fc133804e801f00041ab804701f22ca4007402f800200b400b802500561be4014809b01720d5c1938139057a20fc3148a690daa125c0be85770e3e28f44db8b8f03f210544b2860702b20ac2014c6d7005617c400b800b004a1be40168139005221644288a97170e026c019862d005e03aa019c00106ae0af439a820511221bbc119812f163208ba017c5f10df209042bb8f08805300a4367402b805a04740154019803206f427686790fad000e0008657036a06cc379800306be0fcc0fa402b8dae001c01d40298e2e1c7c5174025805a006c04d802d00020c5c15e8735003e0fcc1c4816b07c1007e020865700020af439a86c500a62f2c64c401b80020c5c1ab837f1621005e000802d009a3ada008c19f046a0c0a005c011005a00ac00087350036054c00f8025002e295c507800b086200cc52b800102721b444298b130a0215340de809a802f007c57a8017000200b439a801b02a600940148011003e00bc019c7b7013500be6d38eb50e3e10c409c86d110a62d445c28b1300561b5424b806113ed00a600f8eb6804b0094061401f8036005c008802d0056000402680290862007c0178a39148627f4507817f1626214c36881390f6e09e2017c02d0022005c00d86d7003f00a4000831d02a600ac15e8735000e007c0cd8031110a06fc18383e31622021c0c9823d048a0fcc072815d1ded006e00b8011005a00ac00083a7003600a4017864f112204f40198a511472295c45f89a31486283c4b58a4b061e02f430a871710a62d445ad820b0d2e0b3436e8238806700b40158011002e006c014802f1122198c00087350dae021c01d8001025e0774107402f80020af4316873509e2221402983ad0dee118415086f48053000415e862d0e6a13c4442865700a62a2c1f98b1b10862cc200dc011005a00ac00d804314ad006e00b852f002200b401986d70036000439a8317005e0b0c0cd85190a2e20b4014811b03e22ba200dc011002e000401687350036066c0ee809a8067005c2978011005a1b5c00f819b0a32145c00d80ed105a0fcc64c401f8cae000433d8f471796119200bc02d002e00040cf8153063a148c0c88d8b0539005e0168001001a004401580170086007a015c0330001007e0158a56802f005c0168001001a004415e8735008a0c5c00f80350dae06d406481f3105a147c0c2804915d2086c007404980020d5c08040458022059c0164017805a00040068011009a11b400b8043934627f4507800b12d60b4452540418002195c15e8735062e061401a83f3001e13b477b4035832e0e241f04011802200b43148001057a1cd401a8095086e13c4442804105621b1c199845080832c6c4218080806b0044000802d006a01040a981950135010600082bd0c52010c01a80490a5e09cc01a86291182096c0cd843d010220540e04011800201240208a0f01720042020c001009201040228a42808300b4000800d0096010415e8629008604e40248045134627f4005896b1c3a1582025c00102a60c740784045805a18a44608b7f089a003c36b8044808f00041ab80f907bd) (q (ReplayFast.packedGroup 2 0x91a002c0050002001c087872b0012008c07986df13a50026087800502c9001e0028001000e013452940079daa001600080050e6a003409c8007001e043c00486370cae005400880551a12304438f8a43117e261c0708a0f051e214c5ad8cf716a207240968407034e17aa008c65700020d5c04f80210379) (ReplayFast.packedGroup 1 0x5a001c0028003048e000432b8018800f001400586d7000a000436d8a51007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2172568 : (runProg 6 (evenMask 217) (s2172568,get4 s2172568 0) p2172568).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h56 h58 h59 h61 h122 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u114 := (R u126 (R u122 (R u121 Z2977 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2172568 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z939,(R Z4114 u106 106),Z939,Z939⟩,Z1704,Z2627⟩,⟨⟨(R u71 Z308 71),Z3904,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1116 7),Z1883,Z2839⟩,⟨⟨(R Z552 u44 44),(R Z3971 u56 56),(R Z552 u44 44),(R Z552 u44 44)⟩,Z1384,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u61 Z3226 61)⟩,⟨⟨Z746,Z4043,Z746,Z746⟩,Z1562,Z2395,Z3422⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3757,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z981,Z4132,Z981,Z981⟩,Z1757,Z2662⟩,⟨⟨Z368,Z3920,Z368,Z368⟩,(R u71 Z1156 71),(R u6 Z1925 6),Z2887⟩,⟨⟨(R Z602 u5 5),Z3989,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1424 u90 90) u124 124),Z2254,Z3271⟩,⟨⟨Z786,(R (R Z4060 u90 90) u124 124),Z786,Z786⟩,Z1584,Z2422,Z3477⟩⟩,⟨⟨⟨Z162,Z3811,Z162,Z162⟩,⟨(R Z1027 u5 5),(R (R Z4150 u114 114) u124 124),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1794,Z2736⟩,⟨⟨Z442,Z3938,Z442,Z442⟩,Z1212,(R u7 Z1971 7),Z2907⟩,⟨⟨(R u6 Z648 6),Z4005,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1482,(R (R Z2323 u105 105) u125 125),Z3319⟩,⟨⟨Z850,Z4078,Z850,Z850⟩,Z1616,(R Z2458 u44 44),Z3564⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3866,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1073 6),Z1833,(R u126 Z2793 126)⟩,⟨⟨Z506,Z3955,Z506,Z506⟩,Z1354,Z2022,(R (R u61 Z3129 61) u62 62)⟩,⟨⟨(R u7 Z694 7),Z4024,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1528 u90 90),Z2359,Z3373⟩,⟨⟨Z905,(R Z4095 u114 114),Z905,Z905⟩,Z1638,Z2484,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3712,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z949,(R Z4118 u106 106),Z949,Z949⟩,Z1715,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u71 Z312 71),(R Z3908 u90 90),(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1127 7),Z1890,Z2844⟩,⟨⟨Z561,Z3977,Z561,Z561⟩,Z1388,Z2170,Z3245⟩,⟨⟨Z758,(R Z4048 u90 90),Z758,Z758⟩,Z1566,Z2409,Z3430⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3763,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z992,(R Z4136 u56 56),Z992,Z992⟩,Z1768,Z2680⟩,⟨⟨(R u65 Z396 65),Z3924,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1174,(R u70 Z1941 70),Z2891⟩,⟨⟨Z610,(R Z3993 u106 106),Z610,Z610⟩,(R u61 Z1432 61),(R (R Z2270 u106 106) u124 124),(R u126 Z3293 126)⟩,⟨⟨Z792,Z4065,Z792,Z792⟩,Z1589,Z2429,Z3498⟩⟩,⟨⟨⟨Z188,Z3823,Z188,Z188⟩,⟨Z1037,(R Z4155 u124 124),Z1037,Z1037⟩,Z1799,(R Z2750 u125 125)⟩,⟨⟨Z477,Z3943,Z477,Z477⟩,Z1286,(R u71 Z1988 71),Z2911⟩,⟨⟨(R u70 Z661 70),(R Z4009 u124 124),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1487,(R (R Z2327 u105 105) u125 125),Z3328⟩,⟨⟨Z860,Z4082,Z860,Z860⟩,Z1622,Z2462,Z3572⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3871,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1086 70),Z1841,Z2817⟩,⟨⟨Z513,Z3959,Z513,Z513⟩,(R (R Z1371 u89 89) u123 123),Z2042,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z714 71),(R Z4029 u124 124),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1537,(R u126 Z2371 126),Z3380⟩,⟨⟨Z913,(R Z4099 u124 124),Z913,Z913⟩,(R u1 Z1653 1),(R (R Z2562 u49 49) u58 58),Z3623⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z955,Z4123,Z955,Z955⟩,(R (R Z1744 u106 106) u114 114),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3912,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1142 71),(R Z1901 u69 69),Z2849⟩,⟨⟨Z572,Z3981,Z572,Z572⟩,Z1393,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z768,(R (R Z4052 u90 90) u106 106),Z768,Z768⟩,Z1571,Z2413,Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3782,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1000,Z4141,Z1000,Z1000⟩,Z1775,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨Z421,Z3928,Z421,Z421⟩,Z1194,(R u70 Z1949 70),Z2896⟩,⟨⟨Z618,Z3997,Z618,Z618⟩,Z1462,Z2276,Z3300⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4069,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1608,Z2433,Z3512⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3858,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1045,Z4161,Z1045,Z1045⟩,(R Z1821 u44 44),Z2759⟩,⟨⟨Z486,(R Z3947 u90 90),Z486,Z486⟩,(R Z1295 u58 58),(R u71 Z1997 71),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨(R u70 Z670 70),Z4015,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1506 u62 62),Z2334,Z3337⟩,⟨⟨Z872,(R Z4086 u56 56),Z872,Z872⟩,Z1627,Z2469,Z3578⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3883,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1095 70),Z1848,Z2824⟩,⟨⟨Z522,Z3963,Z522,Z522⟩,Z1375,Z2049,(R u126 (R u122 Z3202 122) 126)⟩,⟨⟨(R u71 Z723 71),Z4034,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1541,Z2385,Z3386⟩,⟨⟨Z925,Z4105,Z925,Z925⟩,(R u65 Z1679 65),Z2594,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z973,Z4127,Z973,Z973⟩,Z1749,Z2651⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3916,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1150 71),(R u6 Z1920 6),Z2855⟩,⟨⟨Z577,Z3985,Z577,Z577⟩,Z1407,(R (R Z2219 u105 105) u123 123),(R Z3262 u123 123)⟩,⟨⟨Z777,(R (R Z4056 u90 90) u114 114),Z777,Z777⟩,Z1576,Z2418,Z3469⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3789,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1004,Z4146,Z1004,Z1004⟩,Z1783,(R u61 Z2702 61)⟩,⟨⟨Z433,(R Z3932 u56 56),Z433,Z433⟩,Z1202,Z1958,Z2902⟩,⟨⟨(R Z627 u69 69),(R Z4001 u114 114),(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1478 u125 125),Z2304,Z3310⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4073 u56 56),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1612,Z2438,Z3546⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3862,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1057,Z1828,Z2782⟩,⟨⟨Z495,Z3951,Z495,Z495⟩,(R (R Z1345 u25 25) u59 59),(R u71 Z2003 71),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u70 Z679 70),Z4019,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u126 Z1516 126),(R Z2353 u62 62),Z3352⟩,⟨⟨Z898,(R Z4091 u106 106),Z898,Z898⟩,Z1634,Z2474,Z3602⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3900,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1103 70),Z1852,Z2835⟩,⟨⟨Z529,Z3967,Z529,Z529⟩,Z1379,Z2061,Z3211⟩,⟨⟨(R u71 Z730 71),Z4039,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1547,Z2389,Z3410⟩,⟨⟨Z931,(R Z4109 u56 56),Z931,Z931⟩,Z1696,(R (R Z2618 u49 49) u59 59),Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z942,(R Z4115 u106 106),Z942,Z942⟩,Z1705,Z2630⟩,⟨⟨(R u71 Z309 71),Z3905,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1118 7),Z1884,Z2840⟩,⟨⟨(R Z553 u44 44),(R Z3972 u56 56),(R Z553 u44 44),(R Z553 u44 44)⟩,Z1385,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u61 Z3227 61)⟩,⟨⟨Z749,(R Z4044 u56 56),Z749,Z749⟩,Z1563,Z2399,Z3424⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3759,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z984,(R Z4133 u114 114),Z984,Z984⟩,Z1758,Z2663⟩,⟨⟨(R u1 Z370 1),Z3921,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1158,(R u70 Z1935 70),Z2888⟩,⟨⟨(R Z604 u5 5),Z3990,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R Z1425 u90 90) u124 124),Z2256,Z3274⟩,⟨⟨Z787,(R Z4062 u90 90),Z787,Z787⟩,Z1585,Z2424,Z3479⟩⟩,⟨⟨⟨Z163,Z3816,Z163,Z163⟩,⟨Z1032,(R Z4152 u114 114),Z1032,Z1032⟩,Z1795,Z2742⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3940,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,Z1213,(R u7 Z1976 7),Z2908⟩,⟨⟨(R u6 Z650 6),Z4006,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1483,(R Z2324 u105 105),Z3320⟩,⟨⟨Z854,(R Z4079 u106 106),Z854,Z854⟩,Z1618,Z2459,Z3568⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3867,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1074 6),Z1834,(R u126 Z2794 126)⟩,⟨⟨Z507,Z3956,Z507,Z507⟩,Z1356,(R Z2034 u56 56),(R u126 (R u122 Z3195 122) 126)⟩,⟨⟨(R u7 Z703 7),Z4026,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1534,(R u126 Z2363 126),Z3375⟩,⟨⟨Z907,Z4096,Z907,Z907⟩,Z1639,Z2485,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3713,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,(R (R Z4119 u56 56) u106 106),Z950,Z950⟩,Z1720,(R Z2643 u113 113)⟩,⟨⟨(R u71 Z313 71),Z3909,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1129 7),Z1892,Z2845⟩,⟨⟨Z562,Z3978,Z562,Z562⟩,Z1389,Z2188,Z3246⟩,⟨⟨Z760,(R Z4049 u90 90),Z760,Z760⟩,Z1567,Z2410,Z3432⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3775,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z995,(R Z4137 u124 124),Z995,Z995⟩,Z1769,Z2683⟩,⟨⟨(R u65 Z399 65),(R Z3925 u114 114),(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1186 u56 56),(R u70 Z1944 70),Z2892⟩,⟨⟨Z612,(R Z3994 u106 106),Z612,Z612⟩,(R Z1449 u25 25),(R (R Z2272 u106 106) u124 124),(R u126 Z3294 126)⟩,⟨⟨(R u1 Z795 1),(R Z4066 u106 106),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1590,Z2430,Z3500⟩⟩,⟨⟨⟨Z189,Z3824,Z189,Z189⟩,⟨Z1039,Z4157,Z1039,Z1039⟩,Z1800,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z478,Z3944,Z478,Z478⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z1991 71),(R (R (R Z3073 u44 44) u58 58) u59 59)⟩,⟨⟨(R u70 Z664 70),(R Z4010 u124 124),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1492,(R (R Z2328 u105 105) u125 125),Z3331⟩,⟨⟨Z863,(R Z4083 u114 114),Z863,Z863⟩,Z1623,Z2464,Z3574⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3875,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1089 70),Z1842,Z2818⟩,⟨⟨Z516,Z3960,Z516,Z516⟩,(R (R Z1372 u89 89) u123 123),Z2043,(R u126 Z3199 126)⟩,⟨⟨(R u71 Z717 71),Z4031,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1538,(R Z2377 u106 106),Z3382⟩,⟨⟨Z916,Z4101,Z916,Z916⟩,(R (R Z1661 u41 41) u49 49),(R (R Z2563 u49 49) u58 58),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3721,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z957,Z4124,Z957,Z957⟩,(R (R Z1745 u106 106) u114 114),Z2647⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3913,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1144 71),Z1905,Z2850⟩,⟨⟨Z574,Z3982,Z574,Z574⟩,Z1394,(R (R Z2195 u44 44) u59 59),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z771,(R Z4053 u90 90),Z771,Z771⟩,Z1572,Z2414,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3783,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1001,Z4142,Z1001,Z1001⟩,Z1777,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨Z424,Z3929,Z424,Z424⟩,Z1196,(R u70 Z1950 70),Z2897⟩,⟨⟨Z619,Z3998,Z619,Z619⟩,Z1468,(R u61 Z2279 61),(R u126 Z3304 126)⟩,⟨⟨(R u65 Z821 65),(R Z4070 u114 114),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1609,Z2434,Z3515⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3859,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1048,(R (R Z4162 u56 56) u124 124),Z1048,Z1048⟩,(R Z1823 u44 44),Z2760⟩,⟨⟨Z487,(R Z3948 u90 90),Z487,Z487⟩,Z1322,(R u71 Z1999 71),(R (R Z3078 u44 44) u58 58)⟩,⟨⟨(R u70 Z673 70),(R Z4016 u90 90),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1509,Z2336,Z3339⟩,⟨⟨(R (R Z895 u90 90) u114 114),(R Z4087 u124 124),(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1628,Z2470,Z3579⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3896,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1097 70),Z1849,(R Z2829 u56 56)⟩,⟨⟨Z526,Z3964,Z526,Z526⟩,Z1376,Z2051,(R u126 (R u122 Z3203 122) 126)⟩,⟨⟨(R u71 Z726 71),Z4035,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1543,Z2386,Z3388⟩,⟨⟨Z926,(R Z4106 u114 114),Z926,Z926⟩,(R (R Z1687 u105 105) u113 113),Z2613,Z3647⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3746,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z975,(R Z4128 u56 56),Z975,Z975⟩,Z1751,Z2655⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3917 u106 106),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1152 71),(R u6 Z1921 6),Z2857⟩,⟨⟨Z578,Z3986,Z578,Z578⟩,Z1409,(R (R Z2220 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z778,(R Z4057 u90 90),Z778,Z778⟩,Z1578,Z2419,Z3470⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3792,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1005,(R Z4147 u114 114),Z1005,Z1005⟩,Z1784,(R u61 Z2715 61)⟩,⟨⟨Z434,(R Z3933 u124 124),Z434,Z434⟩,Z1204,(R u7 Z1965 7),Z2903⟩,⟨⟨(R Z628 u69 69),(R Z4002 u114 114),(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1479 u89 89) u125 125),Z2306,(R Z3315 u124 124)⟩,⟨⟨Z845,(R Z4074 u124 124),Z845,Z845⟩,Z1613,Z2439,Z3548⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3863,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1060 6),Z1830,Z2783⟩,⟨⟨Z496,Z3952,Z496,Z496⟩,(R (R Z1346 u25 25) u59 59),(R u71 Z2004 71),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z682,(R Z4021 u106 106),Z682,Z682⟩,(R u126 Z1517 126),(R Z2354 u62 62),Z3353⟩,⟨⟨Z900,Z4092,Z900,Z900⟩,Z1635,Z2476,Z3603⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3901,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1105,(R Z1875 u5 5),Z2836⟩,⟨⟨Z532,Z3968,Z532,Z532⟩,Z1380,Z2062,(R u61 Z3213 61)⟩,⟨⟨(R u71 Z732 71),Z4040,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1552,Z2390,Z3413⟩,⟨⟨Z933,(R Z4110 u124 124),Z933,Z933⟩,Z1698,(R Z2619 u59 59),Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3707,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z945,(R (R Z4116 u106 106) u114 114),Z945,Z945⟩,Z1707,Z2639⟩,⟨⟨(R u71 Z310 71),Z3906,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1120 7),Z1886,Z2841⟩,⟨⟨Z559,(R Z3973 u124 124),Z559,Z559⟩,Z1386,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3231⟩,⟨⟨Z751,(R Z4045 u124 124),Z751,Z751⟩,Z1564,Z2401,Z3425⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3760,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z986,Z4134,Z986,Z986⟩,Z1760,Z2667⟩,⟨⟨(R u1 Z379 1),Z3922,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1163,(R u70 Z1938 70),Z2889⟩,⟨⟨Z607,Z3991,Z607,Z607⟩,(R (R Z1427 u90 90) u124 124),Z2258,Z3283⟩,⟨⟨Z789,Z4063,Z789,Z789⟩,Z1586,Z2425,Z3489⟩⟩,⟨⟨⟨Z164,Z3817,Z164,Z164⟩,⟨Z1034,Z4153,Z1034,Z1034⟩,Z1797,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3941,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,Z1214,(R u7 Z1977 7),Z2909⟩,⟨⟨(R u6 Z651 6),(R Z4007 u56 56),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1484,(R (R Z2325 u105 105) u125 125),Z3321⟩,⟨⟨Z856,Z4080,Z856,Z856⟩,Z1620,(R Z2460 u44 44),Z3569⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3868,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1076 6),Z1837,(R Z2802 u114 114)⟩,⟨⟨Z510,(R Z3957 u106 106),Z510,Z510⟩,Z1365,(R Z2035 u56 56),(R u126 (R u122 Z3196 122) 126)⟩,⟨⟨(R u7 Z704 7),Z4027,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1535,(R u126 Z2365 126),Z3376⟩,⟨⟨Z909,Z4097,Z909,Z909⟩,Z1640,Z2486,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3715,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,(R (R Z4120 u106 106) u124 124),Z951,Z951⟩,(R Z1742 u114 114),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3910,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1130 7),Z1895,Z2846⟩,⟨⟨Z563,Z3979,Z563,Z563⟩,Z1390,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3247⟩,⟨⟨Z761,(R Z4050 u90 90),Z761,Z761⟩,Z1569,Z2411,Z3433⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3776,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z998,Z4139,Z998,Z998⟩,Z1772,Z2692⟩,⟨⟨(R u65 Z405 65),(R Z3926 u114 114),(R u65 Z405 65),(R u65 Z405 65)⟩,Z1190,(R u70 Z1946 70),Z2893⟩,⟨⟨Z613,Z3995,Z613,Z613⟩,Z1456,(R (R Z2273 u106 106) u124 124),Z3298⟩,⟨⟨(R u1 Z798 1),Z4067,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1591,Z2431,Z3501⟩⟩,⟨⟨⟨Z190,Z3830,Z190,Z190⟩,⟨Z1041,(R Z4158 u56 56),Z1041,Z1041⟩,Z1812,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z481,Z3945,Z481,Z481⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z1993 71),(R (R Z3074 u58 58) u59 59)⟩,⟨⟨(R u70 Z667 70),Z4013,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1493,Z2329,Z3333⟩,⟨⟨Z866,Z4084,Z866,Z866⟩,Z1624,Z2467,Z3575⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3880,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1091 70),Z1846,Z2819⟩,⟨⟨Z519,Z3961,Z519,Z519⟩,(R Z1373 u123 123),Z2045,(R u126 Z3200 126)⟩,⟨⟨(R u71 Z720 71),(R Z4032 u90 90),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1539,Z2382,Z3384⟩,⟨⟨Z919,(R Z4102 u106 106),Z919,Z919⟩,(R u65 Z1670 65),(R (R Z2565 u49 49) u58 58),Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3722,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,(R Z4125 u114 114),Z958,Z958⟩,Z1746,Z2649⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3914,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1146 71),(R u6 Z1909 6),Z2853⟩,⟨⟨Z575,(R Z3983 u90 90),Z575,Z575⟩,Z1395,Z2214,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z772,(R Z4054 u90 90),Z772,Z772⟩,Z1573,Z2415,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3784,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1002,(R Z4143 u56 56),Z1002,Z1002⟩,Z1778,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨Z428,Z3930,Z428,Z428⟩,Z1198,(R u70 Z1951 70),Z2898⟩,⟨⟨Z622,Z3999,Z622,Z622⟩,(R (R Z1476 u89 89) u125 125),(R u61 Z2286 61),(R u126 Z3305 126)⟩,⟨⟨(R u65 Z824 65),Z4071,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1610,Z2435,Z3517⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3860,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1051 u69 69),(R Z4164 u56 56),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1824 u44 44),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z490,Z3949,Z490,Z490⟩,Z1339,(R u71 Z2000 71),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R u70 Z674 70),Z4017,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1510,Z2340,Z3341⟩,⟨⟨(R (R Z896 u90 90) u114 114),Z4089,(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1631,Z2471,Z3591⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3897,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1100 70),Z1850,Z2833⟩,⟨⟨Z527,(R Z3965 u114 114),Z527,Z527⟩,Z1377,Z2054,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z727 71),(R Z4037 u106 106),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1544,Z2387,Z3390⟩,⟨⟨Z928,Z4107,Z928,Z928⟩,Z1693,(R (R Z2615 u49 49) u59 59),Z3651⟩⟩⟩,⟨⟨⟨⟨Z35,Z3749,Z35,Z35⟩,⟨Z977,(R Z4129 u124 124),Z977,Z977⟩,Z1752,Z2656⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z3918 u106 106),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1153 71),(R u6 Z1923 6),Z2858⟩,⟨⟨Z579,Z3987,Z579,Z579⟩,Z1418,(R Z2221 u123 123),Z3264⟩,⟨⟨Z781,(R Z4058 u90 90),Z781,Z781⟩,Z1579,Z2420,Z3471⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3803,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1022,(R Z4148 u114 114),Z1022,Z1022⟩,Z1786,(R Z2723 u49 49)⟩,⟨⟨Z437,(R Z3934 u124 124),Z437,Z437⟩,Z1207,(R u7 Z1967 7),Z2904⟩,⟨⟨Z633,Z4003,Z633,Z633⟩,(R (R Z1480 u89 89) u125 125),Z2311,Z3317⟩,⟨⟨Z847,Z4076,Z847,Z847⟩,Z1614,Z2450,Z3550⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3864,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1069 6),Z1831,(R u126 Z2787 126)⟩,⟨⟨Z503,Z3953,Z503,Z503⟩,(R Z1347 u59 59),Z2005,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z686,Z4022,Z686,Z686⟩,(R u126 Z1522 126),Z2357,Z3355⟩,⟨⟨Z902,Z4093,Z902,Z902⟩,Z1636,Z2482,Z3613⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3902,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1110,Z1880,Z2837⟩,⟨⟨(R Z550 u44 44),Z3969,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1381,Z2063,Z3219⟩,⟨⟨Z735,(R Z4041 u114 114),Z735,Z735⟩,Z1553,Z2392,Z3415⟩,⟨⟨Z935,Z4112,Z935,Z935⟩,Z1699,(R (R Z2620 u49 49) u59 59),Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3708,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z947,(R Z4117 u106 106),Z947,Z947⟩,Z1710,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u71 Z311 71),(R Z3907 u90 90),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1122 7),Z1889,Z2843⟩,⟨⟨Z560,(R Z3974 u124 124),Z560,Z560⟩,Z1387,(R (R Z2143 u44 44) u58 58),(R Z3236 u59 59)⟩,⟨⟨Z755,Z4047,Z755,Z755⟩,Z1565,Z2406,Z3427⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3762,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z990,Z4135,Z990,Z990⟩,Z1763,Z2679⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3923,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1168,(R u70 Z1940 70),Z2890⟩,⟨⟨Z609,Z3992,Z609,Z609⟩,Z1428,Z2267,(R u126 Z3292 126)⟩,⟨⟨Z790,Z4064,Z790,Z790⟩,Z1587,Z2427,Z3491⟩⟩,⟨⟨⟨Z187,Z3820,Z187,Z187⟩,⟨Z1035,(R Z4154 u56 56),Z1035,Z1035⟩,Z1798,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z474,Z3942,Z474,Z474⟩,Z1283,(R u7 Z1978 7),Z2910⟩,⟨⟨(R u6 Z653 6),(R Z4008 u56 56),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1486,(R Z2326 u125 125),Z3327⟩,⟨⟨Z858,Z4081,Z858,Z858⟩,Z1621,(R Z2461 u44 44),Z3570⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3870,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1077 6),Z1839,Z2806⟩,⟨⟨Z512,(R Z3958 u106 106),Z512,Z512⟩,(R (R Z1370 u89 89) u123 123),Z2038,(R u126 (R u122 Z3197 122) 126)⟩,⟨⟨(R u7 Z706 7),(R Z4028 u56 56),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1536,(R u126 Z2369 126),Z3378⟩,⟨⟨Z911,(R Z4098 u56 56),Z911,Z911⟩,(R u1 Z1644 1),Z2487,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,(R Z4122 u106 106),Z952,Z952⟩,(R (R Z1743 u106 106) u114 114),(R Z2645 u123 123)⟩,⟨⟨Z315,Z3911,Z315,Z315⟩,(R u71 Z1139 71),(R Z1900 u69 69),Z2847⟩,⟨⟨Z569,Z3980,Z569,Z569⟩,Z1391,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3257⟩,⟨⟨Z763,(R Z4051 u90 90),Z763,Z763⟩,Z1570,Z2412,Z3437⟩⟩,⟨⟨⟨Z88,Z3780,Z88,Z88⟩,⟨Z999,(R Z4140 u114 114),Z999,Z999⟩,Z1774,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3927,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1193,(R u70 Z1947 70),Z2894⟩,⟨⟨Z616,Z3996,Z616,Z616⟩,Z1457,(R (R Z2275 u106 106) u124 124),Z3299⟩,⟨⟨(R u1 Z804 1),Z4068,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1601,Z2432,Z3505⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3854,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z1043,(R Z4159 u124 124),Z1043,Z1043⟩,(R Z1820 u44 44),Z2753⟩,⟨⟨Z484,Z3946,Z484,Z484⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z1994 71),(R (R (R Z3075 u44 44) u58 58) u59 59)⟩,⟨⟨(R u70 Z668 70),Z4014,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1505 u62 62),Z2330,Z3335⟩,⟨⟨Z868,Z4085,Z868,Z868⟩,Z1625,Z2468,Z3577⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3881,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1093 70),Z1847,Z2823⟩,⟨⟨Z521,Z3962,Z521,Z521⟩,(R (R Z1374 u89 89) u123 123),Z2048,(R u126 (R u122 Z3201 122) 126)⟩,⟨⟨(R u71 Z721 71),Z4033,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1540,Z2383,Z3385⟩,⟨⟨Z921,Z4104,Z921,Z921⟩,(R u65 Z1673 65),(R Z2567 u58 58),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3724,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z963,Z4126,Z963,Z963⟩,Z1748,Z2650⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3915,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1148 71),(R u6 Z1918 6),Z2854⟩,⟨⟨Z576,(R Z3984 u90 90),Z576,Z576⟩,Z1406,(R (R Z2217 u105 105) u123 123),(R Z3261 u125 125)⟩,⟨⟨Z775,(R Z4055 u90 90),Z775,Z775⟩,Z1575,Z2416,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3787,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1003,(R Z4144 u124 124),Z1003,Z1003⟩,Z1780,Z2700⟩,⟨⟨Z431,(R Z3931 u56 56),Z431,Z431⟩,Z1200,Z1952,Z2901⟩,⟨⟨Z625,Z4000,Z625,Z625⟩,(R (R Z1477 u89 89) u125 125),(R Z2298 u41 41),(R u126 Z3306 126)⟩,⟨⟨(R u65 Z830 65),Z4072,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1611,Z2437,Z3545⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3861,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1053 u69 69),(R Z4166 u124 124),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1825 u44 44),(R u126 Z2781 126)⟩,⟨⟨Z493,Z3950,Z493,Z493⟩,(R (R Z1344 u25 25) u59 59),(R u71 Z2002 71),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R u70 Z676 70),Z4018,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u126 Z1511 126),Z2342,Z3351⟩,⟨⟨(R (R Z897 u90 90) u114 114),Z4090,(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1633,Z2473,Z3598⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3898,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1102 70),Z1851,Z2834⟩,⟨⟨Z528,(R Z3966 u114 114),Z528,Z528⟩,Z1378,Z2059,(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨(R u71 Z729 71),Z4038,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1545,Z2388,Z3403⟩,⟨⟨Z929,Z4108,Z929,Z929⟩,Z1695,(R (R Z2616 u49 49) u59 59),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3756,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z979,Z4131,Z979,Z979⟩,Z1754,Z2661⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3919,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1155 71),(R u6 Z1924 6),Z2886⟩,⟨⟨Z580,Z3988,Z580,Z580⟩,(R (R Z1423 u90 90) u124 124),(R (R Z2222 u105 105) u123 123),Z3270⟩,⟨⟨Z784,(R (R Z4059 u56 56) u90 90),Z784,Z784⟩,Z1581,Z2421,Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3810,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1025 u5 5),(R (R Z4149 u56 56) u114 114),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1789,Z2729⟩,⟨⟨Z440,Z3937,Z440,Z440⟩,Z1210,(R u7 Z1968 7),Z2906⟩,⟨⟨(R u6 Z644 6),Z4004,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1481,Z2317,Z3318⟩,⟨⟨Z849,Z4077,Z849,Z849⟩,Z1615,(R Z2456 u44 44),Z3563⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3865,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1071 6),Z1832,(R u126 Z2788 126)⟩,⟨⟨Z504,Z3954,Z504,Z504⟩,Z1353,Z2011,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨(R u7 Z691 7),Z4023,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u126 Z1523 126),(R u126 Z2358 126),Z3372⟩,⟨⟨Z903,Z4094,Z903,Z903⟩,Z1637,Z2483,Z3614⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3903,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1113 7),Z1881,Z2838⟩,⟨⟨(R Z551 u44 44),Z3970,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1382,Z2135,(R u61 Z3225 61)⟩,⟨⟨Z739,Z4042,Z739,Z739⟩,Z1561,Z2394,Z3417⟩,⟨⟨Z937,(R Z4113 u106 106),Z937,Z937⟩,Z1701,Z2626,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2172568 ok2172568)
