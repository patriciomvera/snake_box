import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2294952 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136351925076026) (lf 155653) (lf 155653)) (lf 16040468655) (lf 1540282755446358086) (lf 1153058410180837560)) (node (lf 10403094675) (lf 68723570860061) (lf 68725987057741) (lf 3252619)) (node (lf 120409073901723) (lf 47833655337027) (lf 123710025113761) (lf 3408201)) (node (lf 11476967587) (lf 7449731143) (lf 1957999) (lf 14630469637))) (node (node (node (lf 565253) (lf 136353669906516) (lf 565253) (lf 565253)) (lf 1974449) (lf 136904298930391) (lf 208915598770236)) (node (lf 954848892909928580) (lf 12819325111) (lf 139103322218701) (lf 3244303)) (node (lf 12684861595) (lf 12101532526851584983048) (lf 16040648871) (lf 3375457)) (node (lf 11879637157) (lf 62127843418185) (lf 140203907735727) (lf 14362402902))) (node (node (node (lf 237573) (lf 128657893703776) (lf 237573) (lf 237573)) (lf 104465886920854) (lf 8265118743802991411352) (lf 210015244501054)) (node (lf 7895918115861830975622) (lf 17248542909) (lf 69825364451415) (lf 3178785)) (node (lf 4228112407) (lf 120410282221763) (lf 138004616011947) (lf 3375481)) (node (lf 129204227498147) (lf 8855446076609772716176) (lf 13577312605488242360368) (lf 15033573472))) (node (node (lf 139273) (lf 33539064487963) (lf 9224371956933029675162) (lf 141304358904033)) (node (lf 7969822190145161576584) (lf 13624713411) (lf 140202699612375) (lf 3211577)) (node (lf 10625473221738958618640) (lf 7315628109) (lf 16175177963) (lf 3383707)) (node (lf 15906218155) (lf 14698569923) (lf 2007251) (lf 13423263816)))) (node (node (node (node (lf 9518817198302440767492) (lf 117661166649416) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226791) (lf 122610110881991) (lf 16980599019)) (node (lf 1220629) (lf 12685107357) (lf 105180088500219139439820828) (lf 3449251)) (node (lf 1286173) (lf 118211393167559) (lf 9445746397716005126304) (lf 3391829)) (node (lf 1315075282931302404) (lf 14966989007) (lf 69826572574767) (lf 15704342533))) (node (node (node (lf 1613957) (lf 123159664394326) (lf 1613957) (lf 1613957)) (lf 4094058517) (lf 136903762043033) (lf 141304224653533)) (node (lf 10256777031044682629126) (lf 12819292335) (lf 8265136760400524181660) (lf 3178773)) (node (lf 14832378013) (lf 119311039013063) (lf 1622182) (lf 3514795)) (node (lf 12416589989) (lf 123709085573325) (lf 140203773485263) (lf 15704342535))) (node (node (node (lf 1679533) (lf 139653010145376) (lf 1679533) (lf 1679533)) (lf 1515703) (lf 1794139) (lf 140204578824415)) (node (lf 1253401) (lf 17248526513) (lf 69825364418591) (lf 3227941)) (node (lf 10805829783) (lf 129206509461699) (lf 1071986469458493610) (lf 3473785)) (node (lf 129205167022243) (lf 5704933395) (lf 132507191877809) (lf 102264782405656))) (node (node (lf 1187977) (lf 105015911211163) (lf 1810525) (lf 17249050873)) (node (lf 50031738740763) (lf 1613893) (lf 140202699579599) (lf 3391803)) (node (lf 10805829785) (lf 15906480331) (lf 15906726093) (lf 57349)) (node (lf 12684992677) (lf 1531274456545771588) (lf 2040053) (lf 15033876576)))) (node (node (node (node (lf 1335443) (lf 131954818023496) (lf 1335443) (lf 1335443)) (lf 1369121227842879504) (lf 972895731106496662) (lf 17114816731)) (node (lf 5704458261) (lf 16980091053) (lf 121510733455565) (lf 3178765)) (node (lf 2214830101) (lf 14430036163) (lf 7181459491) (lf 3408215)) (node (lf 12282290339) (lf 16040714443) (lf 16175194347) (lf 16644087928))) (node (node (node (lf 1122439) (lf 138552827412566) (lf 1122439) (lf 1122439)) (lf 1387139474911428628) (lf 136903762026697) (lf 9445872513900345000124)) (node (lf 100615985504407) (lf 17114325151) (lf 53332690034775) (lf 3227927)) (node (lf 8117414157133615939732) (lf 972891882211819656) (lf 61030211084363) (lf 3309935)) (node (lf 96768164659336) (lf 123709085556937) (lf 9372026984762365821102) (lf 16644104312))) (node (node (node (lf 9961593105864873607174) (lf 139653681234026) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16711622839) (lf 12765561280206010400794) (lf 1153061709118423230)) (node (lf 31338296188951) (lf 1153025970829394080) (lf 140202833862875) (lf 3309867)) (node (lf 12819095707) (lf 1053955576194228418) (lf 68727060930667) (lf 3375485)) (node (lf 3020251173) (lf 6107586579) (lf 1085498367919390896) (lf 119856968712216))) (node (node (lf 1204243) (lf 9224227824150619963546) (lf 51133398294605) (lf 17249018081)) (node (lf 87421711769747) (lf 13490495683) (lf 9371954918370892693662) (lf 3211583)) (node (lf 123705863938201) (lf 14832738501) (lf 16980517101) (lf 10200743941)) (node (lf 1433647) (lf 119311307415701) (lf 2007253) (lf 16912924796)))) (node (node (node (node (lf 1089541) (lf 119860995244116) (lf 1089541) (lf 1089541)) (lf 16174686383) (lf 119311441764553) (lf 16846119099)) (node (lf 117108257235091) (lf 69823216705583) (lf 139103053766813) (lf 3293453)) (node (lf 6241361941) (lf 44535120453701) (lf 16376496292) (lf 3391835)) (node (lf 1499303) (lf 1712209) (lf 17114734831) (lf 17046741118))) (node (node (node (lf 9739988966106397196292) (lf 131956025983066) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 104465954168998) (lf 123709622395033) (lf 2089087)) (node (lf 118208171532435) (lf 140200551833775) (lf 69825498701911) (lf 3162395)) (node (lf 6375612447) (lf 12175328513094859710530) (lf 61030076801067) (lf 3359091)) (node (lf 1400875) (lf 8265082710607389065360) (lf 62129856913489) (lf 1490961))) (node (node (node (lf 1433759) (lf 138555109113976) (lf 1433759) (lf 1433759)) (lf 16711622809) (lf 122610245066907) (lf 141304359002353)) (node (lf 10330428900450345582600) (lf 5570601027) (lf 123710025162911) (lf 3375413)) (node (lf 14966841503) (lf 5436448837) (lf 68726792478765) (lf 3473789)) (node (lf 7315234853) (lf 14295916691) (lf 811091) (lf 136349643374616))) (node (node (lf 3422740499) (lf 4094124077) (lf 68725718605853) (lf 3187075)) (node (lf 120407060603027) (lf 14295834821) (lf 1585320401457348688) (lf 3178821)) (node (lf 2885984291) (lf 5436465223) (lf 139104396091565) (lf 13422362629)) (node (lf 7449600047) (lf 9002984002601856041108) (lf 25233924152) (lf 117660227125306))))) (node (node (node (node (node (lf 286727) (lf 138550948364346) (lf 286727) (lf 286727)) (lf 11745452199) (lf 1540282755446358038) (lf 136905573990584)) (node (lf 14161191059) (lf 8389107757) (lf 68725987057693) (lf 3326211)) (node (lf 120409073868947) (lf 47834058006599) (lf 9445746397716005191888) (lf 3457353)) (node (lf 11476983971) (lf 7449862223) (lf 69826572574827) (lf 14630821978))) (node (node (node (lf 1122437) (lf 138552693194836) (lf 1122437) (lf 1122437)) (lf 483379) (lf 123709622509721) (lf 208915598639164)) (node (lf 954848893111279748) (lf 12819325103) (lf 139103322218653) (lf 3260687)) (node (lf 14832345243) (lf 12101532530700077006856) (lf 1949894) (lf 3408225)) (node (lf 12416508069) (lf 62128917192781) (lf 17114718443) (lf 14630838362))) (node (node (node (lf 9887797121271134814212) (lf 131956428636256) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1515577) (lf 9150562459341049888920) (lf 1720444884026638398)) (node (lf 7896026202252887867526) (lf 17248542897) (lf 69825364451407) (lf 3211553)) (node (lf 6375596055) (lf 129206375243971) (lf 130307900137643) (lf 3408249)) (node (lf 129205167038635) (lf 1728595) (lf 141303419363565) (lf 15704342545))) (node (node (lf 270353) (lf 11584834534455804051498) (lf 9224371956933029609626) (lf 17249067249)) (node (lf 7969822190145161560200) (lf 13624729795) (lf 122610245099679) (lf 3227961)) (node (lf 10625756950164884652048) (lf 14027432139) (lf 132507057873101) (lf 3408255)) (node (lf 11879686309) (lf 14698569875) (lf 2056403) (lf 14228570196)))) (node (node (node (node (lf 1204359) (lf 119860189937736) (lf 1204359) (lf 1204359)) (lf 16040452263) (lf 122609976533143) (lf 16980599003)) (node (lf 1677893651) (lf 16980091067) (lf 123709890978005) (lf 3514795)) (node (lf 2214830107) (lf 13893181639) (lf 9445746397715736690848) (lf 3424597)) (node (lf 1351843) (lf 16040730831) (lf 69826438324303) (lf 16107044869))) (node (node (node (lf 73735) (lf 128657222615126) (lf 73735) (lf 73735)) (lf 4094107669) (lf 123709622493385) (lf 141304224522429)) (node (lf 87421443301523) (lf 12819292319) (lf 9298154428528259072156) (lf 3227925)) (node (lf 12684861589) (lf 119310502125705) (lf 15973531814) (lf 3457387)) (node (lf 11879620745) (lf 123709085573321) (lf 140203773485231) (lf 16107044871))) (node (node (node (lf 918828892453732484) (lf 131957099724906) (lf 918828892453732484) (lf 918828892453732484)) (lf 12416639129) (lf 51133398278171) (lf 140204578824383)) (node (lf 18143619768341) (lf 855787295642878112) (lf 105784551419033653416149022) (lf 3309861)) (node (lf 12819112095) (lf 129207314800843) (lf 1126029664986939562) (lf 3506553)) (node (lf 837765199746654370) (lf 6107619411) (lf 141303419347153) (lf 109961363914776))) (node (node (lf 1319057) (lf 855787295844155546) (lf 53332555817045) (lf 17249050865)) (node (lf 50031738707987) (lf 46734143692867) (lf 140202699579551) (lf 3440955)) (node (lf 123705863954585) (lf 14027432133) (lf 15906726061) (lf 1105925)) (node (lf 15906218149) (lf 1531274456545771540) (lf 16712114389) (lf 15704965226)))) (node (node (node (node (lf 1597587) (lf 136352864600136) (lf 1597587) (lf 1597587)) (lf 1369155862660481040) (lf 999917878962077846) (lf 17114816699)) (node (lf 5704491029) (lf 16980091037) (lf 139103053766869) (lf 3195149)) (node (lf 4093911069) (lf 14430101703) (lf 16443613349) (lf 3424599)) (node (lf 1368227) (lf 14966972615) (lf 140203907735787) (lf 16912449541))) (node (node (node (lf 1237127) (lf 139652339056726) (lf 1237127) (lf 1237127)) (lf 1387141673934684180) (lf 119311307448473) (lf 9445872513899808129212)) (node (lf 118208171548823) (lf 140200551866551) (lf 53332690034767) (lf 3277079)) (node (lf 1302559) (lf 972891882211803272) (lf 59930565173323) (lf 3375473)) (node (lf 101166211170440) (lf 132505178579145) (lf 1974385) (lf 16912449543))) (node (node (node (lf 1302663) (lf 136355548954736) (lf 1302663) (lf 1302663)) (lf 136901614297241) (lf 12765570287405265141786) (lf 1153061708313116862)) (node (lf 31338296188949) (lf 1153025970560958624) (lf 123710025195679) (lf 3178801)) (node (lf 14966579355) (lf 1053962173398221003) (lf 62129722712141) (lf 3391869)) (node (lf 7315234859) (lf 14430150867) (lf 9445818464107209818288) (lf 123155503644696))) (node (node (lf 1812111379) (lf 1126003273486385306) (lf 68725718605909) (lf 17248952545)) (node (lf 102815008792731) (lf 13758931139) (lf 9371950412022486253726) (lf 3277119)) (node (lf 15100813469) (lf 15906480325) (lf 16175177933) (lf 1490949)) (node (lf 3288719403) (lf 9003002018649834406084) (lf 2039929) (lf 17047142526)))) (node (node (node (node (lf 73733) (lf 123159530176596) (lf 73733) (lf 73733)) (lf 16174686383) (lf 136903762043093) (lf 9372081034554964132026)) (node (lf 117108525670547) (lf 69823216705567) (lf 123709890928845) (lf 3326221)) (node (lf 6241624093) (lf 57729259987013) (lf 15839297700) (lf 3277149)) (node (lf 11745419427) (lf 62127843434569) (lf 16175194319) (lf 1490951))) (node (node (node (lf 9740205138888510980100) (lf 136354072559706) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 104465954168982) (lf 136904298930329) (lf 69826438225983)) (node (lf 118209782145171) (lf 140200551833759) (lf 53332690001951) (lf 3195163)) (node (lf 2080595991) (lf 113813212455107) (lf 13355938164705535475786) (lf 3391859)) (node (lf 58827831877675) (lf 8855378520966094717072) (lf 13577312605488510992464) (lf 1491089))) (node (node (node (lf 1695903) (lf 139654620758136) (lf 1695903) (lf 1695903)) (lf 16711622809) (lf 120410684874907) (lf 17249067261)) (node (lf 6789122479188201341064) (lf 6644342851) (lf 140202833862863) (lf 3391797)) (node (lf 8191210140627843104918) (lf 6241787981) (lf 68727060930637) (lf 3506557)) (node (lf 7315365933) (lf 14698602707) (lf 679987) (lf 138548666662936))) (node (node (lf 5570224147) (lf 4094124061) (lf 53332555767885) (lf 3195139)) (node (lf 120409073885339) (lf 14295867589) (lf 1585320401457348640) (lf 3342661)) (node (lf 6644080675) (lf 6376005711) (lf 16980484301) (lf 14227767301)) (node (lf 11879702699) (lf 9003002017000365523092) (lf 136905641107641) (lf 123157785346106))))) (node (node (node (node (node (lf 286739) (lf 139650460008506) (lf 286739) (lf 286739)) (lf 12819226795) (lf 1540278906820018198) (lf 140754200232120)) (node (lf 10403111059) (lf 8389107741) (lf 68725718556749) (lf 3350935)) (node (lf 837756402579759250) (lf 12027628456416746422278) (lf 8302034753247350751392) (lf 3342667)) (node (lf 93469629776035) (lf 14027448523) (lf 62129856929839) (lf 15033171973))) (node (node (node (lf 1220741) (lf 139652204838996) (lf 1220741) (lf 1220741)) (lf 417827) (lf 136903762043081) (lf 1711436585126035516)) (node (lf 1237015) (lf 12819325087) (lf 139103053717709) (lf 3293455)) (node (lf 10805813397) (lf 114912455614661) (lf 1949862) (lf 3440993)) (node (lf 11208532105) (lf 62128917192777) (lf 16040943823) (lf 15033171975))) (node (node (node (lf 1417373) (lf 136354475212896) (lf 1417373) (lf 1417373)) (lf 8120639513) (lf 9150593986187843141784) (lf 1720444884026638398)) (node (lf 7896026205551489900678) (lf 12685090977) (lf 69825364451359) (lf 3244321)) (node (lf 6375858207) (lf 129207314784459) (lf 1126030764565946570) (lf 3424633)) (node (lf 129204361715875) (lf 5839167571) (lf 132507192107217) (lf 16912449553))) (node (node (lf 401425) (lf 11584834534455804051482) (lf 9224362949183415074970) (lf 17249067233)) (node (lf 1269787) (lf 14161633475) (lf 140202699612367) (lf 3277113)) (node (lf 10805829789) (lf 13758980293) (lf 132507057873069) (lf 3441023)) (node (lf 12685025453) (lf 1744981) (lf 16779215058) (lf 14362787926)))) (node (node (node (node (lf 1335431) (lf 123158724870216) (lf 1335431) (lf 1335431)) (lf 16040583343) (lf 999917878962176198) (lf 16980598971)) (node (lf 5704425491) (lf 139100906021037) (lf 123709890977997) (lf 3383707)) (node (lf 4093878299) (lf 14430052551) (lf 9445746396616225063072) (lf 3490133)) (node (lf 11611185315) (lf 13893198023) (lf 69826438324271) (lf 16107217008))) (node (node (node (lf 188423) (lf 131955757547606) (lf 188423) (lf 188423)) (lf 1387141674337452068) (lf 136904298930389) (lf 9445872513900345131228)) (node (lf 100615582834835) (lf 17114325175) (lf 9298167940976408625308) (lf 3277077)) (node (lf 14832345237) (lf 936859236700815496) (lf 66528037642313) (lf 3342701)) (node (lf 12416491657) (lf 132505178595529) (lf 17114718415) (lf 16107233392))) (node (node (node (lf 385055) (lf 136355146301546) (lf 385055) (lf 385055)) (lf 16711622839) (lf 12765570287955625001034) (lf 1153061709118554334)) (node (lf 13745439023113) (lf 1153025970829459632) (lf 123710025195735) (lf 3162411)) (node (lf 14966595743) (lf 129207314768067) (lf 1126030764498567338) (lf 3187075)) (node (lf 1053937981860438178) (lf 5839151171) (lf 1153054011731837136) (lf 116558433779736))) (node (node (lf 1450129) (lf 1126004373065261226) (lf 53332555817037) (lf 17249050849)) (node (lf 10404224882845128286226) (lf 46734412161093) (lf 8265145767599913156766) (lf 3522875)) (node (lf 15100813471) (lf 14832771277) (lf 139104127639757) (lf 139269)) (node (lf 15906349229) (lf 1531270608053633044) (lf 2072821) (lf 16107618416)))) (node (node (node (node (lf 1597603) (lf 139651399532616) (lf 1597603) (lf 1597603)) (lf 11879702701) (lf 999917328870719638) (lf 16846250203)) (node (lf 83418980732527781374738436) (lf 1135011022429847708) (lf 121510733455517) (lf 3244301)) (node (lf 6241394717) (lf 7896134315035445444742) (lf 15906414757) (lf 3490135)) (node (lf 12282355879) (lf 16040714439) (lf 132507192090831) (lf 16912523388))) (node (node (node (lf 1368199) (lf 123159932829786) (lf 1368199) (lf 1368199)) (lf 1387141674337337364) (lf 136903762026649) (lf 9335178535360133824700)) (node (lf 118209782161559) (lf 140200551866543) (lf 69825498701915) (lf 3408153)) (node (lf 2214846487) (lf 1663051) (lf 59930565173291) (lf 3457393)) (node (lf 101166882275464) (lf 132506252353741) (lf 62129856946281) (lf 16912539772))) (node (node (node (lf 1433735) (lf 138554572243056) (lf 1433735) (lf 1433735)) (lf 1515673) (lf 121510733373595) (lf 1148555359906676926)) (node (lf 10330428900450345598996) (lf 1153024871049330848) (lf 123710025162959) (lf 3211569)) (node (lf 12819095703) (lf 1679437) (lf 62129722712109) (lf 3416479)) (node (lf 3288703013) (lf 14698586323) (lf 1153054011731607728) (lf 128653061865496))) (node (node (lf 5570207763) (lf 1126004372998013082) (lf 51133398294557) (lf 9482770506747171700960)) (node (lf 120407194837147) (lf 14295802051) (lf 1843297) (lf 3350935)) (node (lf 15100813465) (lf 15906611405) (lf 16175177901) (lf 1491077)) (node (lf 4228259887) (lf 8117540287063797563540) (lf 25233924200) (lf 109963645616186)))) (node (node (node (node (lf 172037) (lf 128657088397396) (lf 172037) (lf 172037)) (lf 1450157) (lf 119311441764505) (lf 2072701)) (node (lf 117108525703317) (lf 1432179320012783646) (lf 139103322218709) (lf 3162383)) (node (lf 10805813403) (lf 57729796874311) (lf 16376168612) (lf 3211615)) (node (lf 12282290339) (lf 62128917192783) (lf 16175194287) (lf 1491079))) (node (node (node (lf 13490135177) (lf 138553095848026) (lf 13490135177) (lf 13490135177)) (lf 101167352037526) (lf 136903761928345) (lf 210015244632158)) (node (lf 118209782210711) (lf 9371806279240076607646) (lf 69825498701903) (lf 3244315)) (node (lf 4228112411) (lf 120410416455883) (lf 138004750246123) (lf 3424627)) (node (lf 58827831894059) (lf 8855446076609906966672) (lf 13577312605488510992432) (lf 14630920282))) (node (node (node (lf 1695919) (lf 139654889193596) (lf 1695919) (lf 1695919)) (lf 1531963) (lf 9224371956933029675210) (lf 141304358969585)) (node (lf 7969822190145161576596) (lf 6644359235) (lf 140202833862815) (lf 3424565)) (node (lf 1318945) (lf 7315529805) (lf 68727060930605) (lf 3539325)) (node (lf 11611234469) (lf 14430134467) (lf 203416228479026) (lf 139648178307096))) (node (node (lf 5570256915) (lf 8389107771) (lf 68725987057749) (lf 3219847)) (node (lf 102815008776339) (lf 7822338331541218279556) (lf 1585320401457250336) (lf 3162439)) (node (lf 6644129827) (lf 7449747535) (lf 16980484269) (lf 14362001413)) (node (lf 11879702695) (lf 9003002018649834291348) (lf 140754200461528) (lf 128655343566906))))) (node (node (node (node (node (lf 548883) (lf 116561655005256) (lf 548883) (lf 548883)) (lf 16040452267) (lf 1540282755446259734) (lf 17114833147)) (node (lf 945840594210685075) (lf 12685107373) (lf 68725718556701) (lf 3416479)) (node (lf 981886983952629915) (lf 13490512067) (lf 9445746397716005191840) (lf 3375445)) (node (lf 1351717) (lf 14027448519) (lf 69826572574799) (lf 15033475168))) (node (node (node (lf 1351813) (lf 119861129461846) (lf 1351813) (lf 1351813)) (lf 417811) (lf 119311441666201) (lf 141304224719085)) (node (lf 10256524826167014998022) (lf 17114325179) (lf 139103053717661) (lf 3326223)) (node (lf 12684894365) (lf 119310502125765) (lf 15973531814) (lf 3490145)) (node (lf 12416589991) (lf 114912858317001) (lf 16040943791) (lf 15033491552))) (node (node (node (lf 1679517) (lf 138553498501216) (lf 1679517) (lf 1679517)) (lf 171531867463704) (lf 9150593986187708924056) (lf 141304358756543)) (node (lf 7896026205551422750854) (lf 17248526521) (lf 69825364418639) (lf 3277089)) (node (lf 10805829787) (lf 120410416439491) (lf 1126030764565946538) (lf 3449251)) (node (lf 129205167055019) (lf 6107603027) (lf 141303419363537) (lf 12215058456))) (node (node (lf 663569) (lf 11584825526706189451290) (lf 9224371956382669815962) (lf 141304224751857)) (node (lf 50031738724379) (lf 945866985711370435) (lf 140202699612319) (lf 3359035)) (node (lf 123705863954589) (lf 14832738507) (lf 16980484331) (lf 3506559)) (node (lf 15906250925) (lf 51132995624981) (lf 16980582645) (lf 14631223386)))) (node (node (node (node (lf 1597575) (lf 128656283091016) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 999917878962176150) (lf 17114816747)) (node (lf 1946361877) (lf 139100906021021) (lf 123709890977949) (lf 3227913)) (node (lf 6241361947) (lf 13893165251) (lf 7181459523) (lf 3359063)) (node (lf 1417381) (lf 14966972619) (lf 13503521126143666798638) (lf 16643981317))) (node (node (node (lf 581639) (lf 136353804124246) (lf 581639) (lf 581639)) (lf 1387141674337452052) (lf 123709622493337) (lf 9445872513900345131196)) (node (lf 118207768879251) (lf 17114325167) (lf 1826911) (lf 3211543)) (node (lf 14832607389) (lf 972888033719779464) (lf 1925227) (lf 3285391)) (node (lf 101166882275492) (lf 132506252353743) (lf 17114718383) (lf 16643981319))) (node (node (node (lf 647215) (lf 138554169589866) (lf 647215) (lf 647215)) (lf 12416639129) (lf 12765570287955625000986) (lf 1153061709118554302)) (node (lf 31337759301653) (lf 1153025970829459616) (lf 123710025195727) (lf 3244331)) (node (lf 10671579287) (lf 981897982156300482) (lf 1941613) (lf 3219847)) (node (lf 1417261) (lf 6107586627) (lf 1153054011731837104) (lf 117657945423896))) (node (node (lf 1712273) (lf 1126004373065261210) (lf 68725987057755) (lf 17249018097)) (node (lf 10404368998033204142098) (lf 11953832472922519257092) (lf 9371954918371161129118) (lf 3162431)) (node (lf 10805813401) (lf 15906513101) (lf 139104127639725) (lf 1187845)) (node (lf 8707709976289488486564) (lf 1531274456545656852) (lf 16980549845) (lf 16644489336)))) (node (node (node (node (lf 873787397950718084) (lf 117661971955796) (lf 873787397950718084) (lf 873787397950718084)) (lf 1450159) (lf 123709622509781) (lf 16846250171)) (node (lf 86321931657363) (lf 1564735) (lf 139103053766861) (lf 3260685)) (node (lf 4093878293) (lf 1646665) (lf 16376496324) (lf 3359067)) (node (lf 1433767) (lf 16040845519) (lf 132507192090799) (lf 17046683653))) (node (node (node (lf 1630343) (lf 128657491050586) (lf 1630343) (lf 1630343)) (lf 855785096552431766) (lf 136904298930377) (lf 9445872510601273245884)) (node (lf 100615985488019) (lf 140200551866527) (lf 53332690034719) (lf 3490073)) (node (lf 4228128799) (lf 58829979623499) (lf 61030076801099) (lf 3482023)) (node (lf 101166882259080) (lf 132506252353737) (lf 62129856946257) (lf 17046757502))) (node (node (node (lf 1695879) (lf 139654083887216) (lf 1695879) (lf 1695879)) (lf 2039993) (lf 122610245066955) (lf 141304359002361)) (node (lf 10330428896601853558792) (lf 4765294659) (lf 140202833862871) (lf 3309873)) (node (lf 14966579351) (lf 7315497035) (lf 68726792478797) (lf 3441021)) (node (lf 7315267629) (lf 14295916739) (lf 1153054011597390000) (lf 131951596797976))) (node (node (lf 1812127763) (lf 1548349) (lf 68725718605901) (lf 3162371)) (node (lf 102814874558611) (lf 13758963909) (lf 53332689952801) (lf 3547567)) (node (lf 8264866511433774596240) (lf 1695823) (lf 139104396091597) (lf 12482723845)) (node (lf 4228243499) (lf 9003002018649834406036) (lf 206716307046456) (lf 116560715481146)))) (node (node (node (node (lf 303109) (lf 131955623329876) (lf 303109) (lf 303109)) (lf 16174686381) (lf 123709622509769) (lf 208915598770268)) (node (lf 702645114753925252) (lf 1432213954964701214) (lf 123709890928797) (lf 3211535)) (node (lf 10537361557) (lf 12101424440460528091144) (lf 134156257886372) (lf 3318163)) (node (lf 12282355879) (lf 53331750395977) (lf 140203907735759) (lf 14227767303))) (node (node (node (lf 7379382255801213173892) (lf 139652607492186) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 855785096552431766) (lf 9150593986187843240136) (lf 210015244632126)) (node (lf 6715326495144419672198) (lf 12819341489) (lf 69825498701855) (lf 3277083)) (node (lf 6375596059) (lf 129206509478091) (lf 131407546245323) (lf 3252619)) (node (lf 10994736874783114616866) (lf 8855446076609906933904) (lf 13577312605488510795824) (lf 15033171985))) (node (node (lf 927837191354318982) (lf 34638710399003) (lf 8191345281055680184474) (lf 17249067257)) (node (lf 7969822186296669536392) (lf 13356277955) (lf 122610245099727) (lf 3506485)) (node (lf 53328528793625) (lf 7315497029) (lf 13429734148749316948012) (lf 3359103)) (node (lf 12684992683) (lf 14430134419) (lf 2056437) (lf 12483739706))) (node (node (lf 10134659219) (lf 68723570860077) (lf 53332555767837) (lf 3227907)) (node (lf 120407194820755) (lf 1630279) (lf 1585320401323032608) (lf 3342663)) (node (lf 11208532131) (lf 7449731147) (lf 9298240007368015970476) (lf 14362386518)) (node (lf 12819243183) (lf 1761367) (lf 140754200461496) (lf 131953878499386))))))
set_option maxRecDepth 524288 in
private def p2294952 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x64068831f0bd2090c2ff431f863e108420d84250f0a1dec3bc8021003a19a433787930f1611f41d2890d07dd0c7e010801d0ce219a432f87850f261e5c18f877b08fa0fbc38486870e4613ec25784b512350c7e12185eb0c0500663be8001014a190c300842108361e143bd831f052e00642fd823b0ee5006600c870d0d161b7c3b9824d11c113de451877680331dbc010801d00320fbc234847d08d61e4c3c0860b0c6218b414982910add0fb62ed83ec863f0c7c3cb88e30ee50c7e210878508361dec2128779003e007400d831f0bce17ec47787930e121c2c386847d0d0e1a2434586b50eae1b7c06c8623112a057413b8777059e0a843b9431f8042007400d86810dd60fbc38387090d1a1a1c3af87010c8212bc27b84b5063e1e0417f83db08291bae00f801d08d211f423587930f02182c318827705161ddc11a82230dba099434486ea8d03008400e801b01b21ad4343870907de11a423e846b0f261e04305863104ee1a02300c6430efa029430087728c871df40528021003a006c33886690cbe19bc3c287930f2e1e2c490841b084a1dec3bc847d074a0fbc38486870e021c8c18f84f905fe12bc25a86430829248e30a85e4924317a4301824d0ee5247e0818274923b15cc025491b8c86103a455c4bd0c89190e1ed8780800322ac00086430f1d24662bb85d6922315cc2eb48f38db60924470c8a3121e1dda2bcc5770af100063b980a500020a5c479486390c61b72000c77311560294488824300022382485c47d121623da48ac8630e15000605288ab00021dcc4888243122a22e248bc2430e0e17fc2f588f70ef5245648882430ce219a433787850f261e2c25c86410ebe1a3439084fd09f60e9423e87790ef6244e2f584310c05244600d801d01b21a0435a86870db60934487877704c22282487c2a1047524262c088f9833214923b4c7850f2e1aee25c8640800322ac0008643848a190a33ec3950ba9190e00e801b11f104ee27480a98b5a1932020c30d0a450006020813b00021da43b980a90d5e19f435d80ed11560294321829704be1a04121823a8ed722c43904681803e007400d80d9046a241c35a460184a21802321c78f008204ec00087690ee602a4357867d0d7603bc07686b10d021a843be88ab014a008400e89090486190c300842108361e143bd846b07de1c2434387230ed6238647087968ed712d427d46018ede1dac30042098412017a486c70b09fe1db634487248c871db43b486710cd2197c33787850f261e5c3c584b508de13ec390868d0ebe190c2c3858900a1242e38686230d161d6a484c01d0036036435a86870db6228a300c6010bc2103c208823d04760e4c10482ab00bd0df61be863c920f1d5436d4903899a103a2bcc579009523e62fc80d90e961ade39486b691d70c3420848d58d121d1235cc74d0d710e0e32083830c7d23463a786ba915704ec05280d111aa1dcc0ae88eb0f0a234414b82ad0f2e12e447c878f11561e4c320875f0d1a1b64481490591de17fa481c2a10eee007c44a48f98972241a468c773120a1dcc00f801d0bf21d0c34386db11a208d413b8249059d23463b9878511a217e43a0868d0ebe0394020800111f21ddc07686bb0cfa1bc448187970972190431e81f90539240e309823b058e09ba47cc9030f25234607288d104461ddc14588f891d71dcc020876d000213d40b186c10cf21ae407680ef11d60ab43cb84c11212242c3c748fb803e23ec44a490b8ce2007c00e822311f608c2484c2ad0f2e0a5c483c5f911661902482c8f30f1d0e0620083810c79240e00f88cf112924062c3863c91ff088416948fd85fe160429148fb8dbe1a2c38688f70ef617ac21685fc91ef008400e88f691f3183413748f7878a0fb247ac4df0696119a479c24d047523c612b85fe91df008400e85eb0bce1dec3c988ed88fa0fba475c773118b066446248e98eaa1d4a473c6710bf9235646a88df8f1e029446f877291cb17ac20d860291c70934470c2ad0475237e12888dd833208f246dc5eb0836095c30148d98cbe17fa46ac0d102760104000876901521abc33e86bb11aa03b246bc4b50c81235611188d091a7092411fc2ad047d234600f801d0462233e46486da919b138c20a48cb8e12232634388c78e8617e2460c3d511812316124823e91870d3423348c18916118245fc221036922f6148804a917722cc2fc48b98bd217fa45bc70d0e521b7a45ac7550e1122ce3a088b18ec21d7a457c4e1082922b623786229157179c33488a9849a17fa453c68d0dcd229632d862c9147088c450c01f003a08c244cc30d1131227e2b386090c5d227638987470ec9226e33785fe91330f4c20c8410910f221c36d4897861a14a244ac22304fa08b21b9c51d0a320dcc2ba804a9127147428c837305f922361ca888c912316bc1ca805e911f07242a6488d841a017a32ec65d0c99222e32d864c9113196c32848878eaa1d0a442c0910fa5220e0c3851e91030a9c32a487f856e13ac32a487d8206118243dc70f0d1a1c1a43cc497009521de2a3854d03da0da402548758d3e21ce021867d0d2519de33b800890e30d342a5486f8012010c33b874d0d2121b62be804a8adf15ec025456d8ade15b4025486b8696139422e48698bde18d2433c30d0819219634f805090c71a243ab4861832614a242fc1990a51) (ReplayFast.packedGroup 6 0x14234bc6a300a1010e34d80428d2b1a5402146838d2e010a004c683001119fe33f8008911f185c44748778c2e21da448c5e90a2d21fe1f1893090d7185c1364305849625e2109c03711210196032821282c3018c0b0416380c6058a04ac01d0129084603282108313007c0c440a7805a029a177c02f0609008601082ee878318544354039803600e201dc01b00750efe30785e480df01bc4bb43bd80de0efa18ac03706290eee309887e877301bc1e0417780de0ee2050c06f0779027e03783ba804b009404f403f804a0282018c031007d01ae0358176911b00dc44640bf806602fa060c0330181031601980c4818700cc06140c78066031a17ec02905f9028e01280a290e31854438414780d6051a4cac025132925c61b2897093a700f407045038a12140c0ba844293a305bc16a49cf872e0e242ea49cd8b9e0e2c2eb49cb869616942a2499b93360a843f1476b807a0cc239bc92f0ed613f2395c7370e5527260d2832c938f00f407149b78bbe23c245dc8bb125d1b763a386dc8e9f0474167469f870e148a349c9bb0b16014434f874f0d2626dc2ac8557008527162b4854506ca145a3a9c5f90ea61d0a4e1c12304dd27060a9826e937f0f2c40b49bd876a14222b2c5630aca012a34ec69d00a126ee24189b9850a188a4dbc6210c3e0a141418481008526d625f8640811f023c142822e9367046411749b1830209b234cc0430e3e1a624d7c4c1135b0f2c20049ab8eae23542fb49a98aa218824d3c46f103122e612b88b8934b173c1b785d49347053416949a182e60b4233dc67b0011267e2378952933b071c136499b92361f8a470c5ed11c126661d3899786160cb24cac081023e02824c9c03d01b526460c1826c931f153c28c47338e6616f24c6c46f0c3d262e36c86208ea71d543a9862087630ec42824989839209b24c3c4e10ca9051e0a3811d02ed26161e58818923b0bdc28b487784ea09b409088768aeb15d448e46fd8e9a1bf24c1c199047126060ce824092ff1d5c39284830c46044c27d497d894e1294025497b8942128c02542c7858e0b0411c4979855602c411d4893912600a428e497786de0ee239dc73b0bb925d60c58518841300d4104497384461f7a172c46108c60b941a8469d8e9a1a724b8c2e106a11ace02880a70d461cbc359422d844608b2159c2b30481256632b895892df187c48a83e88e171d1c385496d8bd217924aac41912a925ae2f885e492d3198c3264967855a1952491c3db124525961ed85e492b71d544ad49638b4619324b0c8b30c79257e0c9852492bb0a5c11c495b8ea6187a4acc6070c991cd639b8734924f17d4373c6e707d11a9e0c385188d431a9c31e406d8d420142034c06d00d2249a343c52d0d0e254a3a2c7470e8a19e24abc29705951e5e32d87968e4f1ca4393495587a6219a4a9c5510c3d24c600981031261254612182ca929f09f4311475f8d0a1c82399c75f0ec21cca4a6c6d90c45252e30f86d90c79252630b85e4928f13ec31188e90e4525162c0863c92870ba42b38516928314b449f876d0be924fe1d284f8927b0244465c8cb07d51db63b687448d171a2c499493b88d2142249cc3c507d124de2c1863c926b0f8c0824933878a0faa498c35108cd24be25c863c925b0f1423e83eb122a1892495c6130c9d24a6306826c8cf71d3c33d487590ea0142348c6910085249e48287ba924b16042e84921855a246e0cc88ec922f0f1447ac09107d519e612285f88cef19e433b46898eae1a243a285f88d0f1a1c3a947318c2a0f6c47a458f80a2163c352871f0e6124461ea8460921f08c41198243121b09dc16a490b876a2442482c249033206d245ec2931179240e1b7836b0a2d23ee0cd852891e71674477c19b0a4923b6124823891c32384471c4a10af618b2470c86d0c5a18bc25188bc8e130c4c38448df8b3a175246ec8dd0af615f443c804b052618c246ec62d0c5e0a4443c48c984461f7c30987f2914705240aa82d090f3126443c487b8b3e0eb42ea4797855a181c328470d84aa1c323bcc4390a151dbe18585228e1f166429146db814a1b6c121870e8de708842eb46878d0e1d0c2fa46db814a1bcc46f86db0ee51da60cb81b504021492389c76511aa17d2381c7370e051c3e46e87728e1b05d407047098b36148a36dc5f90e861a1c36d88e08e03153c28b46f3800209543b846eb896213ea373c8b50e851b7e30f86d991621d4235ac5e90c051a9e44e84008d1b1d1c389468b90f61002342c7610e1d180621486028adf159c31a437d80a20a74351872f0de5000605280010f1e1dcc12288c911e50dee1bd837c81a3008400e88ec8033014434286a6800300643b98001014a15bc12180d10c02243c48b87770d1a1b9c11185ff0bce08ec3c982970c8709f413246018486007c00e86430c0219c4334865f0cde243c3c287930f2e1e2c3bb84b9044609f448582330ef61b6c21886870ef21c8c340c3a509f9190e12185eb04761dec14b88f70e0e1a34338865f0ebe1da2300c2430c0515be00c8773000202942b7824d121e1ddc30085e70f26190c47d87848c87093448787770446007c00e82310dbe1a2c38689048c031dcc05280010ade22a22fdc3cb0962113a2b7c7730cd209343c9890f0eee007c111827d112a1b6434686e704ca0a5c11d431f87b6240a00cc77d014a)) (q (ReplayFast.packedGroup 6 0xb5c4fb4023804628ba510c023144121b6011886c9463008c518431980460c6216ec02305b9276601189d8913f008c44f478d80461e3202ac02300a91cfe011873e8eab008c3aa40538046014a019c0230065015e0118056806b008c01a4037804600da4bec02312f915d6011857492f7008c4bd4877804621da2b2c0230ac915e6011857891bb008c46e472f80461cba45ec023117921e6011887886e7008c1b9404b8046012a2b6c0230ad929be097812304e129b6260863c94d70d941a7473980461ce2534c1dd0395299e25c84f894cb0924150898290c7218c44a4a398c2e169c51c4a638b46193a530c5c50a11297e1e584c108052976260864094b70f2c25884028eeb11f449c431f855a260a0b1c45d072e151209cc163004f04dc09c86408047009c3ba8023049206640d940b5816a108c18f4a5980b2030252bc4730c4529561e3847307d5294e364818894a3160c31f4a4f8c1a18c2526c671117127e64fc8620949701cc076455d85061572344c6890c3d29261ea83fa948f179c522c66911e1290e242861e9483095c30248b7878e22da351c6a30e9619e251fc65f11e122de04888b6947b1a6c3a049b5853626d2455c58711550d6e258893e86b30d641ad89388d43131c3504a3b84fa1d4a51cc1c70a8d28de0ba82d2946b05640a9827094670a9c32f86509413105c5044a318ad615a402547c18ac217320efc26f03be09d237ac7c1001a002c37a4a2f8bc2177c2308467025e0d9c0254a2d844a177245bc27d08e608bc45b83ea945713a42d686549453053c05f43cd879a0c042024a27833209440d94a258116089c11749e58cde2792511c03d065d2886006800f0065287e2c88524943b0bec28b402580fe009250dc21f0ba5221e0488679110e08ba50cc17903a206fa350c58706061a8250bc17b031128562f88a108ebb1d44376844c8d4b1a943ae4a1382ea141a508c3d509160fda507c2e3071a0c52506c4a30c61282e14c8a078b1218fa436c57b10d900a62f68a070ace009c014851e94130f4c1fb402f805e00b42024a078c121ef4149872e940b09dc1674a038856122c1ea89dc90cf107c4334a0184fe0e7c34884810ab6187a1cfc4830502188a0afc3a5127e0e7c27e848302bd09fe13f855d8aba18824ffc68d0e162384065893293fb0be42f88516880f101c4a7456f8d1e1a520bec6090add035e0be80d693f710f435a486390c6253a4fcc863045d27de1e6840093eb1be434b84fc93e70f14200415f82be21d2363c6c708b927c61f185e48f4313ec27c813502c20e8c3d049ef874a24fc08a84fc87430e842a985ba8d8f054c232469782c21a5c36349ed833e14aa4f5c11f010200924d9c66b0fd909ee111827a8adf17b42b7427b84f626ca4f4c27f0c42074c13149e785360a6443249a786c605da468c47d134d1b6623784b5129e1b64320471b91a203ba244c4890d061c6a030c00d00c1101e3ad872709f50e7e240839e80f7101c200807b014d0dee439837b10c927962f488a893c7087c2eb437b897a24c41bd84810f4613f206bc535037d000600e801b0002035a4f0c2f90a35277e41083d50be20fda4eec5f105f20fca4edc2f507e50f261e4808d07d50e062638380926312f449849d98c1618c4317857d10f1275e25c88e093ab060c0e54979878a20ca475c42711d525de16d871492c30f2404688ca92630dec27c48e1878a100a44fc00f001600d243fc56b0a3d0e3e1c7897090df164429147bd8bda227a1e8c3d10cfd0c662f783188f6f143c1e787148f6b25842fb446d88da0e7e1cf84f88f63240c0bb47ad90960e944074021878a1d943b3870b0d1a00842ee47a7872a0c5237ec3d705ea0b9a37dc29b053221d2075c0eb10dd1be6033806309f90c6630486fd094e12942b682dd917a18ba01dc7bd001e002c006803a80431c9c20082dd09f1002601080090df50b7616e837907d20c641ac86f8821704d403b810b01d91bf6304862d0c620a4c2b646f980421be437e82ee8f4705843d0c6830d8d1e7623589328f331e643ce8835098220a23cec4b50972209a3ccc849106612c441f4795908a11bc41d479189d213ac007478d839221da3c3c84908de20fa3c1c14d00d51dfe103820b03091d860cd852a8eab15942a240c582ae03123a6c7ed126e1faa3a3c05909e11cfe02b805309e11cf61eb85e484770fe409683f2817702ec11d473b84fa188239cc037006a14aa0f0c54503c21532397c66d11c11ca630c887e802f1e3400b471f8efe1ce238cc7750e5d1c5e3ca87288deb1e1c38f40618f221c6202fc7990e2d00ee3c186f48063008c018402b80c200aa01cc061007500ae0158038807700ac01d400f801e017a006c00d00bd002e005805e802f1eb400b47398f42005a397c79d002d1ca63da80168e3f1e9c00b47198f62005a38bc7b7002d1bd63d1801680ab015400b405380a6005a01bc037002d00d601a801680af015c00b40338066005a021c6f50085002637a800880a31c7c02846978e5e1a5a341c72f0d0519fe39f867e8dc71cfc37146c98e7e1b22358c73f0d611aae39f86aa8d1f1cfc34746ef8e9a1bba366c74d0d9917763a385dc8e2b1d5439d46f78eaa1c62374c7550dd11a6e3b0869a8ddb1d8438b46a58dee1bb2351c7290e29177639e85dc8d371ce42ee40518d4a) (ReplayFast.packedGroup 6 0x2b325b2c36505c20bf23b8cadf023d0006000877090a321442a8885696c70b7c18a40178016005a082c3e107c6015a040c08102092d2e4108859105e0f145a54b6187c20f8c02a4b5f88120c525aec5510e750ad615a82b70019117e10682050a8d047e22f85e308c5041608f81048c87088c32140df81be0384092803e96b70f143f24b59903e0f144164b578c1622f431a4b5590ae20b425c884296a72d4c4194b4b9696214a5a9c8490eea20925a5c84d10422d2c4224b51905e12e44224b4f8e2619025a6c28b0c6906460c88184969711f44b74b4982aa053c13a4085829e02140634a8d808e012414a4a0d8c2a0f84546487d87c621f2397c66d141a1cba02fc00d00bd2d1e10b82a905a51de61db8778968b0f2c2588400968710ac57d4b3b8b462cea09dc13b0fe12d062d18040967f062c4494b3d8b5e29e259dc60f0ca903ae07380ea9133255444c84eb09d2288258ec27d0e761a9413240ed8d7203b2452cb1d11490aee23588f4846f093c15d80b1816208da59cc311006d2c8e05e8b22966f2a0c2944b358a1a135404f42a1854209ba56bc249123706642e9cad7123507fe0ff85d280bf002c007805e9667169c2d28a2096631b2434a479189d602f415d8059130214843c8841507be014a597c5990cc6194a596c31106262cae00580368e3f003c005800d0e3d261e30889869653012c17d83f2964f011c092809f0a092c961c38314964716b42d78a208f231e441ee841486130c242094af589a62bd257dc5f115f52c862f1854d03c22752060c0c1032200d2555c5e7155505ae0b582bb0162056a473c42d11cd1e9e29287a70a512c7e0e2800c963b18c4149886c963716bc3274b1985120a1c02543d187a60f4429483d70a4a0e5418a83d90e3e2c5e2f08b1585f2062c28e43d187a60f641eb81930e3d09a61348afe80d301a41e84a7b80d229ea011c069004521b6034886c946301a4518431980d20c62014c06900510b7603482dc93b301a44ec478d80d21e323aac0690ea90036034800c801701a4005400f80d2003a3c8c0690f2125f6034897c8aeb01a42ba497b80d225ea2b2c0690ac915e6034857891bb01a446e472f80d21cba45ec069117921e60348878842701a4109437380d20dca018c06900612236034888c809701a4025456d80d215b2589c5ed0bd2216251ec3c5147a17e2588c59b0616149a248c069092a124402543f987a610741fc406180d2003c0304b0f8c2a1512586c06912fa15fa585c5070a160db404f49c58bda18244e24a6180d215b42a345c38b86298256bc069047a14a456b852496130e44583c3db08ce22bc22e8b0582462b7a4e0c15913812c0e034849b093e012a580c54b0a8a081c0e540c38186056a57fc20503952bf60348571123a0b7257dc06905f2277428b851d04760dd40f5804a95f30e34171834e95ef00541a481cc95eb01a41a2804b091e03d42304af38b5e195256fc14f15bd292e28385cb0a091146228844d027e292a578c21f05a902e605c805295df055404349a7870a269a576c0ab00a52bae4ff84fa95d3064c0d9419f833e14922c7c8b10dda190431e844d03f20dfc2c74ae786ce0d42572c4b109f12b8e233845d02460412570c04509592b7e0428104944301a40058a2091a3234440d847310692b7656c846708ba048c1b684ac95b30e141b180a090ef01a40e3887685730ae456c4adb89d216a43264ad98b56193a38bc069001a003c005871695af05544464ad5807a06da541c20b113f01a444f4241806a00cc1204887848a221a50ec5f114391e8637c87a094ef0a1453b433b86762a0a45bc223116d1a5e0318696943b15cc50e4ad38b3a29e24e5c6151395035e0e980d693ab080c4ea4a69830229a2514c08514512b463b78acc959f01a42d68213041214a2566c0690016003c006873895971fc42f387ee841301a4104489f801a227a527c28b149d2b262f882f907f52b1e46a8636958b197c45c4ac3896a11bc27c4ac1916a24e2554c1f515512afe25c8936957b17b43164901897a2402452c60711491a2623e868893f309f44fc4abb84b6180a55cc6130bc92ade2f3862c956b07242a348af87b622ba559c19104712ac6008803e955f253431f4aad88fa187a4adc4b9078a11f44ad8400955718342f24aa98b121702553c61512d52a9632081410805256e4ad87108b6b1c1c45a870b11621d0c3ab863d0bea16d430f4aa3890e188a550c48505da0fa254fc61704dd2a76226861f066a153c2a24a9b855a19421c0c68511620e0254cc3e3020618642304a978c2e151254ac61f15270ba43804a91878e2a3e239893c951b0d3422e46378a5a17d2319c6370bbe18ca1f6c245110e02441f6496f8aa225ba545c47d12a52a264588900950f0c542914a8581c6038403f80c6950715a41798545072a0b9a540c2210b9d298e3078a6294ff185c0e4854a83eb07d450342818c3e188c2ad82810d2129f614480fb02610f461ba812f00950f3e1e783d094f71834318862d051e15e253cc1970a4929de13e8283053a1bbc348413b8c0e196c09d8a730e3213ac53ac2b10ca129ce32d86070f7716bc157864e8e331eec006800b001e1c62379c66b0de529c61db86730a1928be2928523060e067401b49f780861cb42af43a3874611ec53340c1847208f40aa80c085af))) (q (q (ReplayFast.packedGroup 6 0x2a645ed876107c2094a4b6c61912d92e56420882b12b6213a59bc035006e14a2527c5e70cd2293a52cc00f001a2dca1a3c05d00b60f841a3845c94732a642d28a0d0f1a015a517c87d17b628e40078981801a094e01b8252841714a4291820b0b611d863c685a70019094e59b876083371864292819b03062e545664239945e06744c082390b62094c52c4bf98a522a0c2914365862a0d944494bf787220e342914bd18c322a6422e83e117822f425e6c525072a14a21b2cbc10a510b9608f82e506ca2f3248fc619123d2fd630c8204934326842ba498b931619025f9c21504812fc60e18a310a952fbe0f5851706d2012a559cab30fc907ae28e81eb0a2d2f6e5ed810110fa2dac0294bdb80b2016c5ed425b84b61ad25f6c2a70ca12fae04882328f87082c2a647898f121ea43e1887497d30dd42bf4b73806e00cc20a489b84ae226a59fc61900b601640808053167e07341b38b9e843310943014195843206540da4205840a09ca53dc66716e629ec24c857881b3024406c4be784b61802051c12d01452b9e2338ae708c12f960c7851a97c7063c28c468b878a1a2a5f0c047008a15fa5efcb7515591c6611280088567227c51082b30e3109a62a6810504d12f760ef81cc96e718645b94bb3856e04045b5805909ce2f6c5d94abb887a2aea5edc34d167d2a5623e88b511d22a543ba49d78eca1a344eb4bb98ce6086c2b085970b9d268e33782570442273c2788159134501be2ea806f0b9d2e8648b87dc86df0dbc0504b4d843a063c56a491985ee012a23fc3b31231024e049847f07d52bbe04983ea8d271634349428184fe0a02471c61915dd0a8e30682a2868318641a0487d8c3221f2270c61109c10ae630782b88e5f17b4336872f11c622f2302c43d0c092bbe0818aee8547085c151477187b61dc2544c60d169922063098880898f131c5444b27825a2c9a57ec5ed15f90b762f682dc96ff134c5bf48ed855623b222fc61708bd2cfe30c8ba0960f005459f4af58c2a2bd2572c46b15c913862708b0693f3088c4fc4a11885e28420a5c61502952e4e26e8bb88047177c0114b778c2e2dda5bdc22316f505ae26e816a8e5f17b439742bb878e0aea5a3c249168d2c361ba8b0c95b7183c56d4a618c1229822bdc60b0af5237630588dc9313185c4c44b6b8c2e2e4a5afc5ed16d52bde1c98b5e94d7017457b40298cda00a24ecc5ed13b10b861708a6a80d307b40344ad584aa2b5225dc3c511ea13e427f84bb02c12f66049847f12652f5e2b385ed0a312c3e2b08b0e97ab01cc0df4bd38ace2f2628b8bc90a312f461f08892979f175c4e68176979b0da428b4bcb86e2145a48ac94f122a245a5e4cb65178f2e0c534854a978b096c4fd460584b218125e1c99501b5005e0068016978305fc01a41e983c607a4168457b8af6125c55e4b0588ba2c1423341ef831e07ba5dfc61111152ef615782b100c12eee3f188f50f8d2ee63328a7496ff28c429f848f01ea047a584c611072a2c2243fc18f10fd2db64a78b6d16fd052e1a581e081c3052c0aa80e0976f08741654463808e0dd42314bb5855e194a5d9c611056e014c43ec3e310f92ec61b38466975f05cc2844bad84aa0b4a0b1c34d02c5191e057803284d31844323826908cd037e01e8255084e037a5d5c0811491284604e8a1081830f6c0604b8587321702060c3e107c60302151c28b05462e14137493580ea0252102c20504dd118e22e893508c52ace1e287e28deb003c37a424196320a8c16840bb84922acc05d824080cf088c3fd406380ce018c27f4aa396322a8a5d4c61f0e762e325d3c25502ea0b52577c87d15de002a5d2c2a3054a0182551c61504de09b407d81c300950a161428aa28ef319cc0ba8778890f121c2428690815b02b40194883920e23a439d88950a9e220a5d1c27d0446098a150cb1905412446248891096e72dcc55e46df8dbe18fa1a0c3e108c2117407d8341009521f6081887d03be09bc233849116de04bc1b384ac8047077c011826e80c3002c0304a6f87c20f8c029499d94de12b222fc45f13392dbe2468b6e961f0d2c2ca8b0e972f0a8c5cb42838506188a1a3c347001d2b860248ae09437286c0254ba187c2003c0808466900f206c1d28806973f2c6413848dd8bce23725cec4cf09a6003a5cdc7e9173311f43f14b9784360b420b1c3e10d8e058c5c1800e972b040413a4733926e160c399405580aa015c0298b668a0719cc2814b919722207a5c9c1c904e9116622c82748e8f01743a347718ee2103a5c8c85508fa210a5c7c5510b7923361ed88cc971b200c3fd847d0fed2d465a8885a92f325e441241638c2a058a5c5c09d07ed058e1a5816283cb079414a4b898c2a0d2c267845c970f099c3dfc2630b7704f407741d78b82075c2dd41bf84ce09940fb81be8e9f04843a7477f8efe2d8237cc6f90f7d2e1616682d104aa051a3b0cacd0ec21ce203fc07f00652e0e2a282070a952e0612287c696ff253c3ff452b8b5e065c2954b7d872225c25bdc27d04cd020622e846502a602025bcc8b112892dde0e1854a96eb1fac2a887ec96e721e414689d896e30f1449348dd8cd223725b7c48f00952da602d8b6896db254c3fe4b6b8c22196c46e41ff841a07fa5b4c05d05792d76400884d10b22d744294b1d84462c72428c80510ba214439d4b678b62) (ReplayFast.packedGroup 6 0x6745978add130e008c12984e1119a10345be80b3029e111c2308ae117d214a419681a50a35094e1bc800909ce0f6c00581dd033a25fc597830d0fd21fac3f687f108fa1a1c3f041dd87b618440aa8151134622ba0cec3790c222222005c00b14b1008e00483db09ce0de4129819d0046052e004837909ce0f6c129819d130e1dfc308814b02022b9c230801515c22cfa0cec2b7056a003c5b9402386f2139c00489870296040401186110ca20f6c230862908ce2df457383410c5609c40ee851e8297288410988ae801300240ce8281069616a4308814b080b15344ea8524860b03bc0bc8266850300242738379060909fe13f848705010c1659d85a3115109e62d48bbe84db16a4440419d86f20024273819c84d30de43e0419d8c222cec2d182b70c9a2b341a5826d029609a2004c77f09ce0de43088b5f00122114410882f10b211f40ce88010fde259c2d68061122a0c143ec419d8c222d7c1bc82a700121dfc273878d0caa2d2c2d682e900c204040ce4009924200220ddc2370fa50026004898116be06ec30883790f1a1fa423e8b6d0eae1c2c34688d50bf21f943f684e706f218dc3f0840504f216b40654405848611f41e2877512660ba40448b810c221e343bf8169007a264c052840505fe2184196820d15b909e639f8ad0837700244c0837916be22042d687e50c220de4153878d09ce1fa43f5847d078a1fb44b782e9033a0404065c00f019506760118a330a2e07ac5f44009930218441bc878d16be139c2248831108e1b0454d89670b5a1c5c099819d1006215442787b30f261f140048245046e1f6a004c2230bf228f43a1850f0a2222d448386e900122f6423d81bb011a08bc1188279058f1a643658188833b0ab4308810110fa081c0ce82c68d832d7c3f841bb8cee19fc34886bd037609e41acc0ef04cd00262fc8743116a2f643a5872712c224e433b86c109760d641d280089467008c172498186f21dfc5af8823103a25fc3bf86110f1a207c2a8899b0fee28ec12282370f9925fe3bf87e290fb184408082b704dd1f0632d861117d908de42f819911f208dc109473f8e7e257c106434190f20d02394c373031e012a273c3790c2221f2272c5930f810de659e84e509ce1ca4065c00b130100b601686b2805f11f41e287430e821d2c46a88b50d0a1c9c4bf893313e6238401784f909f60de40654127859a0b4c58c81ed024e0a52065c13501961a5a403c807103d28be40d88e11051268e4d18466942715d45f249d380b60d2c57149b1831e06ba4d1c38d05c62b9a4cec25513a50b9e18382e6932307ec5344971855e16ac329496d976601824b4c5f10a31253632d8318925b06e45c345bb8b76099a492c42f1425247e1cc892491e70b3c0f282d291e32cb429148e38be20efa454c2b11599223e5fb89710a2e2f845f7473f80b61cfa43ec2af15e51e362cc89688eff18441ea896a8ec32c141a88ae7008e2b7a39fc6110caa054457384670e730b8c291465d8b321972394c4e509ce003a21ac43504b502061ea808107ed174e30884e50151140632f861109ce29d2187c5a714f10ace18a8bf884a3066412885d28337169c2a640378c3200dc0cd84e71465066e01b86190cbe0a9c5198b1b09ca0aca02ac5ad061e148a01bc0550336134c01b84e31345090602c8206840323cc006419b806e19bc02a834717f2066c27884091481066e1a3819b001a08020cdc59d0436237c4d28501048100de02a8037020205640cd8b6b14de066c2f4894888b3253431e419b80aa00dc0ac810100b21864103805900b616c40cd403780aa11644b683e107c60f6c01b873f04da13c201bc4cf040a2fe43b084cf006e080222cc0550c320d1c5b38205040611644b645658fca2acc200434787260e5c291420797ba09d201bc6190b4e071c2a6891f069a00da100c4d3173a002c59b41fd840207f429242038406081c2924325904a2e84419405580aa25b42f0867111e10bce2f481ea858b0c9428242538c32040c1298a9880af14842e8405580aa015c0c98bcc84db0d2c2d2888e80af01545fb8055020a09b430c845d08ce2b8407d81030096015c179830f05cd09b60828aaa84a72ec4394405580aa08e61528204841b0f841f18b36840b2fe4104888d0a49063610288e2818708342d840558c32015406183db0e1208e447985e5001a040401140c380aa063443e80c30b362f34291830f0326015a061c18d10fa1864337823911e60034080802304de22a42ff8259058a030a11cc66f031a21f411c8b3707c2094c5708b3f17f2003c183821b0b3a01ba129c61908ba11840808bf905c600da11cc87d0c322f6c51785910aca2b3439c80fb16c2230a0c6c5e714f5015602a83db12d9015630c8a4710fa01540c6805d15c217a45e6823917d2146428b817f06e207344ce42398b4a1e34291830f0e71063602a8a4715c221f430c818d17d217a428c851704160b7c1b88037163226c20c6ca47145e15a455140558c322a640c68a39068e015430c8347153217a45e68bf7178226445e8851d05ee2c620c6c96d07c22a641298055149e0f0c2f0861906ca0b94105819b178a08e407d82ff0b621dfc103818d04da012c13b82f70fda145c2a78b95104a20cc424885d0fba02444964b95972a1fc44d487570e162e6c5dd4b95972a2072129c96d149e)) (q (ReplayFast.packedGroup 6 0x15362a3854d06d20d3a1efc3df07ba2cda32ec159019513ae27580ca8cab12d44a5464581362cda318c28b125118465068a99166d18161f088c284e7185c0e482728bfb11bc3ae898c8bb319cc5d745d387b20f5c58b8b368b8f0c440d0c40d09aa10440d0840c8b632c0c5944149829214122d4c3df07ba218459b459d868e2fe22bdc5a50b4e032a2b1c525179a16c22afc7e708d61fa229dc58310a514ce11081ae8937164402380490ac617441b1849a8a27185407a84648937126c28985488a432c6415282d08a27275450f45018332287a278c82108e620ea276c59d0b36032a221c5090a0e0edc22144e7958e1d92270c30d0a5622621fec66d117a0b3a1fac3f50bc20ff2268c05d00b6128e2d28ad08937185c3aa41e5859e0b4c3a781e4890f1664020447b94ba227452f446393aa153211ec8f90176066442f888d02aa08f2223c533089910f63078009087a151c2a28aff00922be221ec60f001215a42b58af915fe1532205c491175507e631e81f90c81100612a88fe851f17a446c42258c1a089443684a3051e18c21f8c7f314da1f921e0c5670c120ece55e82dd8a2e0dc416e43b188d205f21bcc56d0c690dae095863086cb0be42f881eb12f90d0602281c314c10c9e1b583710a110c2624d83b08403209423e885c815f02cc057820100650686205815717f102ee42f8311017505462f889da822f23a445a83c714ae187c1f481db022e0d7c34880430e5a08a40a881a10e29054645a83e906be0f240a8867685ef12e425882ef8fe600243f342e58c1e1512171c73917ee2a1a161c78710b90afe1f083e3166e064c3d342bd97361fc215bc4b90d7622744f9426992f2002415b8269102d0ade1348984856b07f446f42b391a220f4423846b10450a3626a8308844b1834317862d051a25ea0d0c50f0abd0546112855f0a221c52070c32705fa0c541f88a0880bf0b8c5fb8350803327543e1400780321bfc1e288e108021acc00382ee80a72d3448c400f807a09543b480530866109c21c800e80a70cc407083071655003e007803585620812007cb4d04a600f4140805704aa1da40078acd02d20554152815902a2014c06d81a1010602ac044804b04f20bdc28d832d0a3a28c417f85df15ce0ad2007cb4d04a600f414082b30c0a015c12a876901860adc19682e905ee012c01a81b503660afc0d087bd054a266c5d287170dea1c7c007805f08fa1dd425c85b4806b227c0558034856f094c12a803d0a4222340da81b3054a08740d0425391f2217c155888c83430acc01e8281052e015c12a8769057a05a40aa815902a2036c0448053012e012c13c829505ee0b5419681a105fe0adc2ef85130a4a16040618b01068a1e6416188b50fc6094c3f442c38ec619143f942b785ee145c5f78a3106ea047c15ac799056a1d8c3a687f2856b1e6445a88e910a21fa43a682530eca205c40c868d16890ace02b803d04aa1da416181b515aa227c07082b1087a10e433a818f04f202ac5e08281860e0bc419642798bda012c436891c80af00f412a8769044222fc56a889f031e00f41108255117e2b5402b8169009602ac5e0830705e20cb413c802305aa055409580da84f3171c29140ab84aa025c0554057808e0ecc17b857500ae0cb2138c4ed001213c2136c16f138d094e134825307d509a61e383c5104d094e468846b1079077602e8059042e06d410482ca815702ac0b4899281170914113808b0461053e2f588e68017103c059800a8297095c35a40618e761f7a00bc9f91001003e0078016801301842e986110012134403086511726081207fc5570ab21a5205ec55b148501863328008804705a45d640098c220de400480230b46197c32640238c2200242f489650046002427380bd0a022b441098bf8804718441bc80090cba02f43bf80090bd2139c030802307c20f8c1b240238efe002401185e9111e0de4308845d08ce2b845f480f51796012a05ec65f0ba5018600782b2804700241bc86110cae256432880a90b46008c0a885e713b215ec172806905b9008e011800906f2184432b80a917f1008e004837912b2168c3088657015219442f3821303ba05442fe89a307c20c5419381eb10f20b92004c4e706f20024011814b029e03fc134806104a622bc05e87ee84d30f6c3bf861100b616a41a587310782274c07c84ad08c61512129c0ff004600241bc8b3b06262ef207fc0ff0012052c12983790501094e004831301ff00241bc84e7004601840ee89870b021dfc410814f0296184407f88af09c202cc3ec8335109a211442c847d0f1a214c54585510eae1d64385872b0a76176447a40ff80120de4273802300c207744c38581109a21143bf8821029e21640a583db0c221e34290830d0622214c409876115ce2a2c2a883a5081e03fc3ac844716721cd42df820f04aa062c0d7414f86f2094c13c814f04a7052c00483790c22094c584888a84a7008c1bc80090c22139c03081dd1111052e01184e706f209a40a5826d12d9052e1348379110216b40a5402380120de4129827100460a06584852284e3008c0048611054e28aa129c023062600220cec2e907dd053e1bc84e7029e0022011c37909ce0024011814f87b6002c1588b3a80470de400484e707b6002c0ee898700462c8c3c888d2804700241ed83790efe1844273800b03ba) (q (ReplayFast.packedGroup 6 0x89c0468230838b136c328419f8e761a945d1419b8bc60bc4173418d95ae1fba0c2c5df0316064c28c85410309059e01980f1016d03f621783f701fa02620a8c41915f5049607c8240823b0f543c3410587ba171a081c5a305c903f61eb815080e30f5c03840f781ee2cda078c0f1166d03e607e8b36812f025c59b409981322cda05fc103166d020e0418b3680e30f6459b403f80e22cda009c013007d004600880be818f004406340df849a08f2055c7cd0fa2295c3ed409b878e11c4176892680cf127c50481250ea9003600683d5154d00362b3800d000e026c055806710b2200442288210fb211f448a882f0fde02ee12980ba80cf003405585e90296019c491844080cf159c006814b0ad6001c06f854f0156019c18780cb01f210943f88b9905ee187c3ad87270eae1f8c3f28aeb0f8d03e60cc88ec80cf1fec42380670fa6206c39d827d01221d5c4fc86dd04862fac35a87e9030e08f442f8a270656110206fc615069616942318bcc8157026c2b3861501be216458980aa81bf159c06480090ac200340038a310212153c5d487570eb61c2c36e872701be215c42d88051092080441285e904b62aec4198b53102a0ba41d2851d0976061c36288950dc6091a06fc00d0c2a037c07c884481bf153c2b38007001a15845d4875b0e4e1d4445880c91462042406f88210fee207c3cf85e904b62aec40b8807136a282c25c84c713e9037e2a78567000e00342b08ba90eb61c9c3a888a70eb21cd40648a310212041442987af1002047440987ef0332037a0b2c30f0945047623e83a5127e13fc25f84bd0d2e162414c85bf03e62e8a082c61501f317a4055c25b15760afc2f2409b801200342b385610be619d40038a310136217442388031046088c3f8885f11f20c3c1ca80cb01561f6c12981650492281444340ab90be0bfc0cc824f047a20c415b82970161026e00680070a9e026c3fb87fb0d12090c48d87de8137153c2b38007001a2ea43ab88d5013602ac51d85f50cf22e0429681990f96037e18788ed094502ae0048567001a026c2a7800717521d6c393875111621d5c46a8a31147617d4121852d12361fcc121891b0fd22e6c5058931136a090c064810912361f843cd84d1007a1a5c3b4840701960bdc05580b301bd026e2b3854f000e00342b08ba90eae235433c87d70fda094c0cc8bcd061e02c4065408796de1854360401981f22cda006c00d0a7e257c00c400d803215ac0038615010e101400c85a516fe0032043c1c5033500662b58b6f000e185451880190be20f545018a111712041459b80f9013611944608a1514122bd429f8af7019627b40628086820b0f542f88615069a0bd42054019820a15ac5b780070c2a28c40b38b3707c228341a68b9d095e133423280190b4e048408e852711f20bfc003856b0c2a0d340cd8aff0fde07ec4a885f90e821a142b241678ace15ac5b780070c2a28c42a783e301f211845c48465095e1334269853f01962fe40cf82ff0fe21f943f189f30e2223a403041058c2a17a44f8856b16de18540828b37141a0d345ce82030335041608285e9000e185451880f50bca116c0c685a516422f32082c5e90ad62dbc518810507b60a8408f834b0a7e0b8c292852311de10dc0bf800d0a3a059c16242a18c2a134c2678457031b032c58f819a820b15ac5b7861508ca2e2457a853f11de032a003c007067600da003c105000e134c2678a3101f6032c2b48b1917e9001e08284af0ad2153c0c6833b000e21144108aad0ea222c4004885b0c820a5c5514007867606342b38105146215a400382a08c0b29943f942a1801212bc2a782a10fe619043b188e9057a187a003ca3101f6185414b8605031a153c310875711aa158451881050ace063419d899b0212153c14b84af0c2218843ab87510eb61a3445887270c7a16040034611801217e412185b993061fca003c6790c7a07e400387ab10862e4427d8931004e1a5a003c6f90c6e161c003847d0bea16e427c40078cf21e9440680411052001c517460584ee09ba0c6c567146215a40c6433b8be20f544a442a181f61854150418d81f6185415087f0820b28c407d8569020a2c6413941058c2a28c407d86050ad6159c3088105166e01a409683e3031904163088619020a0d2c23381230206012c19d8b368bb70f1437385f88947128c065428d883e0a321bac5db07d5079e1ba82cf059a04a40f3804a8eff0ffc27a84b10efe2d52115c22b0c45001e0a08006805f1d0401788b103f11e3656b87ec8227044c08d84fa8f0f027424a83f68eff002441c465588de19523bac0e910e905660ac82048edb13b429342f78fd20bdc3f247618622148a209c0cb0166104a3aec05b02da13645854755966a141a3a7c193112d1cfe25088bc8bcf1f941e587e6816f021c59b4033816e00ca16ec5e705b90b560ba867305a91ce631b876d0d011cc638b864e85230a444bd472d8b022aba148c29115e10de630483788e5719b4319425b8852096a33ec9d7157d199e3048bd285bb0b7433389b685bb199c2b882dd156d136e26d867c8e3f181c3974717872e09c233ec4dd01950c5618a8b250cf91bfe1c98157019502c612780b08deb00543d342e18b9a173c1d782e1132215222cbc01500222f0428c45958b2a165c06546c195ea1b1a359c3df0bc919de2a383910a95) (ReplayFast.packedGroup 6 0xec00c884d02f7183c33285a3046d033601d86650572136c066860f12c505ae307866515b603ae5c980ca819b00ec15c84db120e09f411188e903fa03ac0f2822f011222540c388a10cca002420386e9109620dc3d4873b0c4615741b0846904f60b5c0b586950be20fd451283251412203c38a882b0a5a17e40bd87490e8219fc381868501990ae6483827d044623a401d81fd01d6079444a88a10012101c37482b9109620dc3d4873b0c4615741b0827b079d0ae6157803b0cca298a0f2c6650486091431181e509b60abc10b82d302ea1f5415c8b8083cb11a41228665001205ac3078a9b17021f9c4928a570fc505ae23482d7124a1f52075c03b0cca07f4474827d0c3a09744d480eb048609143f687d7055a05d412581e5059e2d1c10e816b052a136c065832b025e0e2c28440eb84fa23a44d48907112a07f400488390f161eac20388e904fa1cec311847901d603fa216c8e90e760f942ac827d0c460d8427a8407120e088c450889504f6122407f86c901d61086001818881d70d8420386e904fa088c07583250e2903ae288855901d508161668a8d024d07f60fe803b11d209f42a786250b3211a41768575040a2b4c26d42058cc2194c10285d885872b4c0654205875e08120fec599007619842e685cf075e07f417680ca846f193c32682af09b5039e00c878f0f5e101c3748ba30c8606f407387748377088412481b68077002400c890711d209f430e873b0c46153c15987950be20b0c0dd82370aa220e42428009048a1f9c3e88221055a2a044e680230b4200ea11bc8e9001206ec41a89bb003209f431187950c3a0acc41b860f084208dc3c085f111d209f4311873b06c2153c20386e9120e088c44a822f1106076403a82fb05ea1a441a786b91259108600488e904fa188c0dd883513761e0400c87950e760d84203890704461c54210814f1129108600482368377002400c88e904fa188c3ca88ad037609f447488ad0f0a1e9431184790e760d8420386e9120e088c44a81d9079f1a541e6c325029e1c52075c6e90f6e14d4075432588960f3c0bc8b7a858709f447486230e76241c1618895030e187400482b30be2263a161c27d11d20b0c4568623001200643ca81bb848a06ec3f442c3801223a413e862300321e541618237848a1f9c11b87d0858723a4004883513761e0430e827d0c460acc2f883e50e760d842a784070dd2241c1118895045e076434c86950d221b4435586b90cc620e44d4883705b6183c512888305f60bd4496834e81d703ac133414f83b22cc450b4019829e002400c81b984a21fca0a7c27d0032053c56281b882b30d1c0ac41b991d222d430e883f058610b4210843b104a11cc19241838372060c4ae8262829f17a448388e90c06090c39d88950a9e1a9a00cc4bb029e006426484bb0bd623a439d854f0d4e0064474827d0c4611a439d854f115a12ec4838223045a08cc04483cd0486244c2f58a4905f619bc1108bce879b27943f340d3809a03ba00cc4c7079a12ec13e89070bd623a439d854f0a32061c116824311ca1ad41118233003a10143118483115a0d841f284070dd226a42ae8a010d061b3435682db01a600641288b74803317ac28b82f50f4e0bec0cc87e705ee1f8400c83a515ee13f42918b790e41131e12887e88977241c474827d0446097425d8a4d098e134426485e9108626a439d88410a9e185428b8519030e2f1c1198b65178a2212268c47d129d13264f287e8898f09443f144bb91d2293430e82b3129d128e2f880890d4e08ca242c6a71129101e56b87b887eb17c417c842b07ea11a4203851e85b30b644bb44718cda0c62231c9ab0c3d0dd62a7861e845308a41ba439d873a12cc27c445b8c8e02da1e4c6050791006630a80190a31115e56b87f288831b1c138845c886f145c0f5857e882306640d742c38586188c42e440b841a04bc0958513069a02da1e4c94f10090e8e00a834e8033062c0c7804b0032244216bc83708e62072010c7670e4e1d94346870b127223dc1d182d707921c64010400d8c2a00345e444078a9e18921a7c5470a960e441a7440584ae244a190c9f315821c42147c2570642160447c828f0fe50f3612887ec86430c8448487ec8643160c12887ea860312e453384fb0b6e27fc3ab8aac838b19943dd81c485b702540028bd4819b0c0416d83cd019a0c821ebc619006e0f542f585e4846b233c11a428388de0a0a13ac61904e90986475842707ad045e23c869481db11cc08b4063896211bc3a187410e9623a434287270c46076c031407989d213aa031c6f70796100c08984fb00c61c54227813500f21a4413080ec880319cc11083b70bad0f8e23c89b887bb2c0c492439382da19cc2e483b50a410bb626e83dc8437198c176821a871b0e4c1c6845c87c300c445f43dd85622cba10dc4ed0196086c2e743d98b5210441ebc40d01661672057c311062602ba1cac43914e10d7e2648aa485530aa415580ca8677087c025432b89b6194a176c6630b321a7c2e642e58cc61664153892a858b105c189840c857f05d43398400856f13b456842a1952a1c8a12dc2e91121092e0ba824b05a5093e17d88bc849b15b41a28b568483242c2f68571117a1464319818f12f508c62fc874311d212142ed835f0c3d089e25f802709f507ee56b87de822f22d408b8a5483e7))))) (q (q (q (ReplayFast.packedGroup 6 0x23a001c01d003e23a439d827d0c460d840ec8407000601d404a86830dca1ab406489070446053c123822f0e2a0f9c49a40958032017442986e9120e09f430e822304ba0424241810f04f6211413282430ce605d414b88f280eb00740c386e9120e23a413e82230c4601d404a8483021e09ec13282970442021c056409591d21cec13e862306c200740ec801f080e1ba411186830d2a1afc3648421013e023c002817904c6099c14d80ee811f0074474873b03b209f43118361080e007c163407591d21cec13e862306c2000c00e801f00ba101c11187ab013e20e403a8843011e0f94142814f0e2a1fb405a8b58811f0174421883911d21cec13e854f120e088c40f842f0946285203ac05d0c3a23a439d827d0c46007427a80d31721000e00e801f00ba006420386e9120e23a413e82230006214c3d587d70e76188c04f8245110e023c51281d906c21a0c34a84890d7e1b2433c81890e8205e44588267136a03ba001c8e904fa000c03a8095015622b43d2809e815723a413e86230e760d8400e81d9003e101c374890704461f4441a8245011e289433c868301821a5204ac00300ea23a413e86230e76153c00e8187116a112428d82e9015625a4474873b04fa188c1b0801d03b2007c20386e9120e088c40d87cd012a26ec1228a250cf203fc34180c18e821b2435f88b1031226d418240ab88fa0fb43e940958f9a23a439d827d0c460d8400e81d9003e017420389070446091404789f680eb23a400c80030e7600742a78187108a134441082210fde09240db89e10061000e00c8003012a187412e87ef0ce6092403a4003812a241c474827d0c3a097431180ab04f6000a055c673048601d45c040038446101c00e801f11d209f4311873b06c2053c38a81d90d321b4427a86e9120e08bc1f38489013e112c001879f085a06fa04fc01d11d21cec0ec827d0c460d8400f8407019a045a04ac67311d21cec2a782211399021e1248410806705d401982d480eb088415482d3040a05b420080cb00620652039c08d02ea0b541548033875e27342ea89cf00d2170a00ec907044609f4119801d045a017420386e911d21cec3118361023201d4019868313ee1afc3568087048a1c5429a826304ce04f403980cf01dd021e00c87ef04460064474827d0e76241c119854f013e08b412180870fb20244410819913fa0f82043c0c911d209f4311873b06c2241c1118233003a0464203803310e61b84123822c8067241c111827d046623a431181190e7608b437481d313d2099c09e8073006611cc5f580ef0d7a1b8c1238907044609f447486230dd21cec4f4803317d611f41f282970ab2073c04f822d0486187405680950fa61f540558b0f01822ee404380ca812b0a5c046847d0a022102019c907044609f411986e911d21cec0e9826700e603944f4813d052e156431181190a9e027c044822d0486187406b8245012a1aa435c80ef089222b401980ad8fd20afc5c0403380661f34159808d844219cc125403384ba17c404685190a2e062c17a80b7015a00cc3e987d50b2a19cc17040d7813e23a439d80190ab2213428087ee80eb241c111827d046623a431181190e7608b400c84070dd20f0c1f3807501ae15640e989e904ce04f422580ef0d7a1aac04a8245109a2084553883a81af01d41f3811906c2007434186ad012a09140c640cf94ae025204fc05d0f190236038818b0306064202ec03b0032101c374890711d209f4111873b0c4626a42ae854f06c202341f2805d089211e406b822d0466007404488730d061a6435686d105b6091406787af10b61e542f889fd013e204c41783cb0d42279c23d40d7811a23a439d80d38a9e061c4b4405d80ba097430e88e9003216cc39d854f04fa188c234808d07ca0d842ae89a9080e1ba448382230f1e20ec5ae85f113fa1464251818713be08cc08c86830d32122435686d109ea0b6c0648923088902364748407003205ac3c7803b104209fc36686b9050a216c073827d0c461cec37489070446071411983e7011a034c38a80d704c905ae073805d91d2157413e89a90c461ba40b581c5021e2dec02e817914a61b3a0e2c01f11d21cec13e862306c215744d484070dd2088c3418699029e1afc36586d10e2a062402e807d02f21efa069c8e9050a09f4311873b0dd2088c1f3808d0e2a03bc09e80d282d723a413e803b0c461cec1b0855d1352101c3748907044608b41198243048a007408c86830d321afc35686d105b60f9c046871501a60a5c2dc80d785320a6c06b835881a72e8c32180d301ad039e474827d0032188c39d83610aba26a420386e9120e088c2248a5708f213c43bd879f0d061a6434a86ad0da203341168233048a0b6a066c8e904fa188c23c873b06c2101c37482230799017613e822304ca2dec0fb8a18807700ec00c80cd00ba177c0e2405d8032033402e8243063e1fba02ec01903fa0334429803b0cca002448388e904fa088c117808900ba135c04f86250aa221344b8816a813f11a450484f080bb241c13e8223045e022444a801903fa03344298009107600ec33286e911d207942a8862508d211dc27881c50bc60fdc1fd842b013e0ae402e837706560a5c5d181d101cd0ae63328bbd16c614ac195409f8cca16bc32485ad019605b42848327013d071633281c5046e16b45de41e5819a) (ReplayFast.packedGroup 6 0x168c30780090ec2148c292830f08120c4c0c98b3b019615341dd8aff00922be40f0400383a604340e98211001a1f8c00184050fc1000e00687e30b66070452687e904321f9417b83170062081c10f87f304ae1da4003893f03c6000c00c40078c3a11a42378019000e0f5c06740078b020a3c2918615141e0e3422040038e461c8400188b103f624bc00a828f0196001c4e5421f83a628fa10cc1d311b61f8c0068211948a1fc20e9c5f30bd62b2c00687e2838310d412c85f30fc6003456587f113f61f840e086570fe618043f288dd001a29343f487f105ba1fb43f3855f03c60d6a0e0c2590fc600342f98acb0bfd06e63988a9a82ff087c290405180a21b5a0a5c25513a1051e3a587270e8222c4113413d84422e9a073c67304422684540405d83f2088a01cc61717e10036526800c806f057406e400d958a003201ac31306222bdc01a8652801b09442f4889b07ca052c26380390032003401b85e9037211f430e888f051e017425781c101ce145c1798701086e2fa41ba8be10dbe047c3ac8771052e1cd421487e10fda051c1d285bf041e095c54682ca81cf01740e083e5098e00e400c803703f617a423e82e9129e2f9c3ab870b07de02443e3405d87ca052c263803900320034147803703f606e423e827d08b1003601b85e9001900e601c87650e161d8c1e384c708fa0fa423e88e90c3e153c12d4039898e052c07381b9096a0f1c2f483e508fa18f42c085230a4a0bfc01c817f00ba06e425a81f90c7a19041e3847d131a17f44ad87570ea21d6c1bf86ed0e4e113c09e81cf0b0206e425a83c70ee61f843f2893f0ec20fa4108803f05d614dc51681d281cf06e425a83c708fa1c1c38586ed0eae187c0738622821b226c3f640e783b6113c086854f089a0d5c19a86410c7a07e4073813d0b0214c41bf81fb152e1e220a5c5e911362f142f484c70372052c21281c1062e1fb423e87c70fca008454a8275125d03e607c826e83c71c94390868d116226bc47e8a6c8383094417b410784a6210a069c22101a6148a011c2b1004502665c0823481030f4c18c894d08e2107404c810712fa1294249862b01020f4c30481c316ee0d3c57c834904c21032083c31907a602642f78a89010102662f7825e81030f4c2f78609010221a412783f2810302042f78609094e0704083873d0131041e12a83d307f205ac08382f508b5047604e81e2810317bc3048493023a093404041c1894a25f4249860903820e8a0f1c25504d906d60d981e30369037e2c381ce803317a445c865f0cd219bc33881b9107a20e441a801910320acc12b80df062e2f1410c87d1104e1e6448b80210c7a22d413ac7230601037e06f88b90cbe19c43cc88270cd200641598819106a19bc41c883d0bd2202c150893e81bf037c3f34019917219c432f814b08361e6400c81fb14ca1f9a00cc8b90cbe06e4334883d00321d8c31e858111f21f9a0c7c5670be22f5c28b818f05f625f445e817c84cf21b4132c8bd0e55098e257811f0f31098651a84ee84bf18a45c5856c84a71dfc416424b87a6081e0c0807083ef103c59380248303064c37a4125851e04920b1c5d31591046e08d81f6824b14ec42640158202016c1ea86190be20a9400a81df04ea124448886c702ae058c1a8812506d2060428c41638c32040413781df068a2dac205804a802b186400a800710e2058c0e18490802b0054152810100b2186410340bf8c32083405f8464848f21144178b510962002441d42418c8e103a119c4a512fa22f42be862e845f07140c8422d880e27da087c4070f450086087802081db043c20380ec8447043c203837c805b101c0164211821e101c2c74205880e29da0afc10f080e057a0fec407021e1bea0fbc40709110796087840706f50766087869683a7043c33d41d1821e19fa0e7c10f080e2192036c10f080e01b20e2c407021e1a72028c10f080e01420dfc4070d31010e20380428377101c34a4195880e21ca0c8c4070d21060e203810f0d2505e65818a0882d705a405980dc829f0f1c23588ca8233135426c80ca822f05d41ca403b87a600ea087cad70f3502c60cc88f904a602c427640ff861a109c1ec40ef8bda0f02073c44f04be1902072c1c9038603e407983430095035e0b48aed1339033e0fd80cf0ec600643f840d380de0e1c2ea40cf85ee18f2066c2f70ac900e628e82df1125006e203801b0ade00e2060c3df061a098205ac5e10b2e0f7a055c2210481027e110890a811f0ebc065408d893a10ac2e989dc80eb2c4402b407381ee012a02eca9307d100ee26a82c4803f07d4108401d843a012a002c05d011a00ec001801d003e101c37488e904fa088c42488ad0e76188c0ec83610d061afc03a808f000a05e42dd405d8076017400188570442006442d867300e600740c3803b00ba000c42b827d11d2241c111822f013e02ac01881bb0fe502ae01d805d0006215c13e88e9003a061c4838223045e027c40a80890ce60884046801f080e1ba445a817504aa0afc01981af052e08245d1815502f2074406e8189085e108c365882504d22a8434c409f8112088456a87dd01220fd44124095893e17c41b94073848609143f980730fb9023601d805d0006215c00c885b0dd2241c474827d0446188c1cf810f04f6212413282450fe60a5c04687dc80eb00743748ba302f2)) (q (ReplayFast.packedGroup 6 0x125c061427589c6030a136c4d3018509ae26780c284cb13340614263891e030a130c48d0185097e24580c284b70d2c061425989be030a12bc33d0185094e1a680c284a30d14061420d841a030a127c3db018509361ea80c2848f182c061423f8c32030a11dc615018500ce3398032825f04bc4e140e185be038211bc5510e6501ce30b8072846b17b433342338cda0a42118c5f10b610476219811c83cf01a40f3422f8b361dba113c04917e5089630b8ab4843f17b4112421985e2288a108c4ed11f1081e31b89410e721d0c3a0874b0906120447488b10e4e15740fc802703c9047e08f80c28407119c06141eb93fa0be421985f10ba608ec2ba40178fe22e6c30f40038006005a0f1c003048d0636001818c83b7000c22141d38006140a0e6c003087d070600188448373000c3f741b1800619d20d6c00310b106ae00184448353000c41741a5800620820d1c0030fb105460d88255006103de07b85f68013002433184e48013183c2c985610a8a00241b1815080e7151c0398544828f051c05441998012030a001c2510005059e1cb838b0a09058e474898c82a32be42914149854e2cea0a3ca7300f102a6303865b14e602a209ac5ed0c0e196c11981298bda181c32d88a4824b1204089c1d909fd04362a289a70ba102a632882b10152032a07bc0050e8503c62f88ab881d7066430382ad0cb608fc0ab81b881cb0124023842f160617c428283630b6229fc03840d38ce626f413240ab8ce602aa039c1c703860394065833f14d601ca00ec66d117a0ff416681730039033e00288c6818b10bc0ba803d023a0c240da804a81872b5c3f340bf8bf21d041c08231045d029e12a809701b502660a382b1159d01ae3a7830d07be1052012c5f113fa153c2e981511686029c0128567146201ac061864502c6026414b81130b462ae421e85228133030c4fe8025146203ac2b0856705f2174c57d8431168617c428e80990cea02fa061c9fd004a15842e982f905ce14fc09a40bf814e19140b181290275026601285d311c501ae01285d313fa17c447c853d0bc9009605382f90ba62bec2198431168605442f8851d030e07ac4fe854f018a2c340b1808913d60094067864500fe2ae45f7827904c6115c03588c5017e09dc061809910b1030e3108751116218f40928b810ea502fe069826a80d7174c57d843105f217c40f589fd018a2c340b180a7019e191413c802517de02fc5a18ab908ae054421989eb04c6153c14b86410eca1d8c46a88e900d6030c47c87f10c3e03c43ca406b8ba6054457d84310be200940678ab91686031417c81eb13fa2c340b180a70c8a09e422b8bef086627ac13182970cea012c28e854f00b60c2c4cc806b10be06b40d587f1121a262a067c2f90be2031428e8307019e0694294402593fa17c417c81eb018a2c340b180a70ba603dc086802501ee05642e98afb08660be44fe85f103d60314586816313d62fbc13c811f0c36192c0a3ca7905622b4209ac5f105f2147418380cf034a149a012c0f713fa17c417c81eb018a2c340b180a70ba60094086c04717c21914305810d05cd00962e98afb08660be44fe85f103d60314586816313d610c45a181510a3a2fbc13c8025052a23140038134802f17e400b413b859e06a416841358c3619d408f87470f06158c0d182ce822711a424a87990fe2187c3a888b10c821fca062c0c501ef174c4b540f1970217e2062c9fd0aea03ac2e98afb05f215c450e80a7086605442f881eb01a62b4c15b80f702260c1c32280f102ce058c05b8495018a0554597861a822717c417c851d13fa148c29485c5139103de30c810d05ce191407b80b702aa09aa086cbf706a503ae095806902c5034e10181cc819f174c5a182f913fa0a04173838506dd029e2f88b1480ef062c5744067808e105c033405582ae052201fc74b0e4e051c4988222805b071c06540198a9e15d430f898d00c202740b7846914fa1f9a003c007003210cc2158419005a1d043e380030cf21fba016c7e90fd600b43f680090f8e1f9c3f580030fde00fc3f8899f0e8a1d5a01fc65b0bde181c17c89fd03d62c34436836b02c500b601687f10c0e196457e402d8fd21f9400187ef00121f9c37682f70bce1f1c3b9846f089a0cdc0318678803300b400c84170b321984176822115a6148c18a8055019500b600c87e1000e1fac00187ef0fda14b401687f10aa217d43a188e9006a184c0304035806a199411b40358b5a16bc075402d8e3e00663f080070fd6000c3f48019088a00b43f680030fde00243f3813b08de1a1a016c003003211143318599006a148a00cc0070fd6107406482f70012179c3f287e90fc21f9c00c87430e921d043a586f70e6a1a143938a5b168a0bfc181802d0e1e1fb2016c46d00061fbc3b9852d074a27bc3408135005a01dc229833510c21bf401f402d814e00b4357858503ae0652031c7430dee23a4237898d088e018a00cc0030fde1f8431b87ed002b198c2cc80d2800f001c2178433083a1fa417b8015129a1fc200ac0090fca1f8429787e700061fbc3b9800d0fda0054392868d168a0bfc437401588de11b427c80150eae1a3446a8b45063a17d200ac00d08de263431181db022608b2006c46f1281001e0bd87e90f8e00243f380030fde168c00384e10fca148c17f86a31689001e0bd8003088a) (q (ReplayFast.packedGroup 6 0x16042c386171312088c09981410196026415b8a5f0fc61f941e8842f01090266179820d00e7096c135829880e306e43f885b3170209dc58c86210a9e2dd430b80710fc6295c0cc82510fe625142a24071963217c4217807305f601c40c5851e80af06e400387e10a5a015c2fa40858be208c404e817880e70a1c144823080af05140dc8b8102ea1fc414b877304861d0c47480050aba1f7c02b87f3053e066433286f107c60b3c0ca83551631015e3f8874311d215743a088b1000a051402b81f5003e0a7437786d280af18ec31c87f10e8600143ef87490e6a23a40a284af03722e040ba8297000e1f8429685b3048616f42e0854f16ea0e6c30b822303e2015c16582771632188c07284690fc6295c1288a7f05b5015e1cc87f10e8600143ef8741116223a40dc8b8102ea015c032c277059224ec31140578c2e262402b80cb0b4a01cc137405781f201541f882be80ab108c0824051897e12f431d85c103ae07d4028801e80a7094414c40478ce622f4149828b0af21cfc1da8b6903fe197406940278cda06e45c08175000e108c06d875d0a0e0ea406584af042e019414b8b4e804309dc234823300d21fc439685ce801f160c2de400783722e0402a80ff05ee1f94007827700ae1fb43f480070fe60c5c1228b4d004a1f8c00987f1057a16d422c894700422f642c48587004e0762009c29304f1003e0dc8b810132011c02b800703722e0402a87e9007a090c07f87e5169a014c03b80250096266413c80130362003c167404783722e0401e824303ba02140dc8b81023a1f8c02b87ed00aa1fa400387f3007a090c07f80770fca004c1408097014e011c0528aed0cfa032c3f58b3304b608ec2a2408583722e0401e82430a9e01dc0dc8b8100aa1fa408e8057007a03fc3f282f71566004c1408097014e011c0528085080604c4388828f11d2005a02bc1b9170200f41218221036e02842ba8515018a052c2e5899700ad03160dc8b8100aa07ac12180a10ae2153c00b87570d1a15d40b787e30256271c4c98427014a2d6c3f282f70805028603a8221018e174203ac59b00ad001e0dc8b810486001c11080750cc6008c43d8a83134a08245408571024d001e0dc8b81000e02660b78169007a090c5a6805300961da415940078332011c0038b4d025204b413c40078332015402380070fd206643f8846f01121fb43f18995078e0fac3858757129e188c4a987df04ee1fac04c8a9e808f01543f48243138e264c2198427014a1f8c3f282f708d6296c02387110fe222d4474822b1265015607f80550a5200f421c824302ea2a140d9818b060e035a02ac243018a00f421c81b900aa0eac0cb80cb03260cbc17880d680ab2e0412180550142031621c8175007a03fc0c9830701ae2a1202ac439007a05d4071870d01fe1da40da833106662a1406d86ff00aa0314096837105520bca06dc66d12f61432050c4390ed5011e02381b917021f8c0508399002613e4392868d11aa27cc2fa831b0fc2031e1d680568143011c17481b917021f8c12180830fda25043f0803d065a0bfc4f9868b0d1a022439284fb02ba264c185876900ee0a0415840838cd6088437985770af222f40a5404783722e043f18b7112720c8438388b505fe1a1439188e109f202941cc831d0fc200f419681b9170200f41218077060900de07d80c280271f8c5c084f504860e6456c803700b605a405083bd008e0db401e80c702ae054c4ce80db06522ac40098083039a1c945728199018608ec10541cd970213d401b816900b60ef401e824307322b64050836d018e055c02c87e3078a1c2c18140c78fc62e041ff80c7014a021408f8ae50ebe296a063c7e30486036c1848089132a1c9408f870b0f3900de27a8ad907321f8c3f68b8104860ffc063830107120b9c0e687e1077218dc1b6874b0e4e2b940cc811f0fe6265425c80370e710c263f1824315ca06643f984b914ce13f4234815d1786047a180c4f5077a0b9e17387e2818f0ffc063830085cf13d456c8399170200f4121807706020c14173430187fe13d4052808505ee2384346872515ca13e4106846906020af2182c03d05e2029c02942e7807a1da427a82e70bc2145c182836e85cf00f403b876909ea2b641cc8b4d078a0b9c053804b06da240c1d385df01960c0c0b488b501b61c8c4ca8ae501850c1602d838b15a10c0e27a8ad9019602840b4836d1206036c2ef85e1011226541f5846b01850c0612380c2800f174c0038afa85f308e413742f581ea056a179c26104c6012a175c673075e0e442ec8a1a813f19cc04f41db8ce608fc080826d02da0a5412781da85c30ebc1358508857f08fc15f42df972e032a16ec673044205b44858520814f05bc05342db841a0a620a8c22102a214ca162c28f05890b5e12785e4859b15542a98190858f17c411f85e4858b09ec02542bf820209ba12cc27504b2032a15cc2470c5e18b413d88bc856f11cc1e388e90dee2a72159c99901950056243801485632bb406541638cca0abc10b8065848628dc5c0406387961d0c031855702c5007e00f8064805f12e40174073844a01ca01cc04500710ab622484f28553112425542a1889212a214dc44906a5030e23280c285331174061429588c2030a148c49501850a3e24c80c284ff115406140f581ea030a07dc0fb0185040608080c284f7) (ReplayFast.packedGroup 6 0x9c2029c60900a60a54147804a80a7182413d8052816723dc3be40af878e11d4577405b820209b414a4011883e010418685290342082c1ef80b500b60a34008857d10da25ec0b88166815b093c132840c814f093c43340338c1215b401940a581f609ca04bc5ed048e0b5a03dc07b0b46025c1dd822511e10276125896a813303ec04c83fb07e602740d540a194da18f425a88288133030c1c78294812f040c2d182e2812712dc0e7408384b60a6203fc67700fd0206123872e80ff070c5bb823904fe2e7a03ec613006901ee30981c70b56151a03bc423001501d603a85490a8a177c30b818517c60c3c0e5407580ee2d942f8807517c62c0a03bc51b03160c3c02a82e280eb10bc2f8824b07ee2f8c04e823080df062c0c981ae80ab108c08c83df00aa0902032c21d050e070c0f7403982ea00e411c8065050e2eda032c61702ea0bcc03282511632008c02540658c2e2e0c53f80cb041a09b414c40398c2e096c01c8a7f0131013e02784ca80af162406f404792ea1aca01ec709058500ce0198544804305d4010403384a2012a005c119001500ae03a8a80804310e401040278c7a247c27c4017844215e43358016804703ec1398131041a025c12980c2804300f44e3899d00ee01fc1838218803b08740f68ba680331784583820c802f0a4c0a54007848606e45c08245003a1fb411080070fe6066400486630fd6008c10d854f0ae215d42b9812702120a5c15382af0fbe032c1bb859f0baa0e6400b80330fd1005e3f8846f131a1d6c0cf8b1d0e4e06f40748112800f00743f68221000e1dcc01387f1004213d400b80190b0217441cc89a700560b0c0bb87b100b204cc24d836d143a177c2f087eb0a46060c17f87570eb61a3439380cd1586096414c402b802e00743f68221003216040234019802e001c0dc8021004e1fc400e87ed04422e04121802b00320a5c31f8763000a1f7c11c82a509da011e34f85d0805706e45c0816902ba00743f682c3002e008427a801d0fda08842cd87090ba21f9417b83990e6d006627a87f104420b2c01582f70e120062015c27709ea18f422c8763173600143ef8a1d1631006627a84af05ee12d41278ad3019602cc0ad840f082a040407a841d06222a3402582fd17c9005e01081b9004e1fc400e87ed1702153c2ba816f002e1d4445880190fca1c2456980cb016600ac31f8655052e096417a402b803a1fb40dc80270fe200845c080190fca1c242b087eb0aea05bc084854f0442090c01582cb052e08e4023401983722e0400e87ed004e008400b8751116215d40b78221048624bc35d802b12ad005e2a784f50fe2006400b40478b1a162c4b987df00c209f436c819f163a1d444c58539027e1a6c0e7807d0e3500ae12181b91702001c00e87ed0c72009c01084f50aea15cc2c0802b0ac21fac2c6858b02de04242a787f1048a09dc160812b02420a2431087df0eae1d443ad868d11aa22c439385f5136a076403686b1008e1c242918a79015e032c06e840902b5011e00387e10372008427a82450fca0bdc27e831d00f500ae1108127029601bc1448b68804306e401387f1003a1fb41108b8104861fa405681750ce60b5404f8297163200844b987df000a1d8c320863f095e160428389251502108c2a78561156601840cf87eb0eae14e42ee40278c7200743f68221000e06e45c08243136617b42b88083139a009c3f480ad02ea011c16a402789ea1ec200ec0070fc206e400e86370e8222c401587f30c8206e412280070fc2007401387e900561fcc02487f10bda18dc3a088b114a21fac46b874b0e4e1d0c45a83a5170212bc17b824f01021f8c0328469051e09ec27f8057009604440ce887e80cb08ec0be829904a222f202bc4bf11560e9427f8a0703b101260dc86370e8222c4455874b0e4e1d0c47483a50ee601c44dd855d0c7e12fc2c4812503c900ae0dc80070fc2009c3f486370e961c9c3a188e9074a09143b9819900561fc4237800d137615744c684ff096e156c087402b833206e400387e1004e1fa431b874b0e4e1d2439a8743116a0e9429682450ee604a409a86070cb611a43f1893f09fe026c1e384af096e024c326810f0b02075a013c1b9170205d400387e10a5a090c01387f302c61c7c3f885f509b619943a1874911d2001439a87df054e0b3c169832b041e01942c08b84804f007400387e1037214b45c080270fe200ac528863f0c821fac2c084af00921d0c00287df0c2e015c3f284c105c606040f0820d05e60a6202bc4230ec214940c983df048101262fa81b8805706e400384e70fc1009e0dc801d000e1f8429680290fd61c4c528401d800e1f840dc852d0b66090c14b805700561c7c3978029003a1fcc12387eb009212842c180270bea22cc1f8402b80ae17b400387e1037214b412287e90c6e0e943a487410e961cd438188b10e4e02844a0868108d2045409b816102521b143f9868f126e00ac3f58943064502863f48297095e01443f986071111015e00387e1037214b412287730fe2015c3f48637074a1d0c3a4874111d2001439a88b113761574038814500a21fcc14f81990de226342ad819480e306e43b9800d040e0bba02bc1b90fe20a5c00387e10a5a2e04121817500ae17d43a1874111d2001445886850fbe01c41678bb70596199410782170fe608dc31e81f90fd6)))) (q (q (ReplayFast.packedGroup 6 0x17e43a186f7116a0f1c0a7822907d2114416c83388007004c0014015916a02cc07640098e86001405187fa8007000c33180150012023c0d480af0332078c2cc82e50a4607ec17f80050e2226b2004c0090006198c047400995ae020400a80030012066417280170bf1005600a800305da00f200ac0150005009e05887f70f920f1c49e40178e86241c00284f70ff61ff43fc80118962018a001c0450fe6005c12e80450006009c01580110372011e04680470bf213043a088b10d0a0e041af805d14b9004600b809f0021011e04681a9014e1f3c5478816808b011c00840038022000c16e80178022011c0dc80270bf21d0404088b10e8623a4008867300560fc42c08a810a9e0182001c025004e004401584ed0ce628742f88017049608843948a810baa127c0b9854f075e032c1568045032e292c4b9876d02a203840c383fb01120154001808080ab1d0c483890e804f00ac0088087007a015401381a5034602bc45b82dd03f5009e008802b007a0b7401e805f0b66021c01380cf0bf21ddc03587f680ab017c02c870900ee01542f08b06810f1c24161841707a619cc0b684d90a0e103c581809502aa07a202fc16d0ce60edc26c841f0a1500ae0158011008e06e2015c0110132017c04380a5054a00aa052c67309da02a40b980b6810f19cc0528175010e02a405f826102fe0bca05fc10104da074c08f839305c502a633984ed015202de2ba85cd0b9e0ed419d40a98ce6098c14482e105bd027e339809f163204f202fc23f143a093412f805f1632016c11c84ed01cd02960528709049e0994033823f15a6032c080805b0406098c1798b651425029612782c68133004404c80270ce60edc11782b5019605b4136850904c60bcc2ba89e28133231c00280470fbd021e339877902ea045c135826d05e6089c065407f8be203f202fc25f049a0ebc13585d9053215d412b82ea8023004402f80af0382069423e807f14ca06e203fc221015e07ec4318187010e06e202fc011004a005c0dc4011802202a42fc8743000a1fec53287e880230044014cad70101009e00b8080802300a42fc874311d2009c00883c8806f181440240278bf21d2c39387411162088403f803704ba266c23e8689005e153c5698027095e028411f8709049e08e4065810104060a540978367014900de2fc8ad7017d00a611085f1143a0094394824b002e1fcc2fc8025143a17c403f8291016e030c11f80fb006e026414a805f0051030e2fc80bf8e8600143ef40b78b2202da055c0ab000a1fda05cc20304b60be2051c7f7014600bc3fc403f8e8222c425a846f11ae07e401f40b78ac208ec08640b5849a097c02d80730af6032c11c887680e708ec039401180220802058c011171902be00881ac8157004441140a98022211a053c0111061029600884ac81470044401402d877600b4435407f896a01fa047c59905da08842ea8ad3011d01f603e87fc81431fe453287e481371ff453287ea812f156c23b84628107185c082830f0232032c20780b903922d2202dc23f00b5020600887f080ff1d2c393874111621d0c474898d08de153c013404582e60112018c243063e001a00bc017016200c2036c5f90e821a14458835f017d01ae076874280d30994127840e80cf0994053404585120112023c673044209240238210805708fc08081db03be0bca00bc2211209004600880ab002215c437985ed12ea19ac0778221139a2a0415c806708fe005c45e829b0c5e18cc2f183650542028c276819b0246228c05b40178cd6005c015401180220632033c66b0ae227342f687b0808f05b415582d2808b08e4168401180221c7c0228007002202a425781350c72051c1348a73025211a42f6865b033205641a380cb029a011c0f3806905a204ec0d3851d0a520ba417f85f90e861d0445a868507d226b440b40478bda196c30383b2808b09243cb814701d5004656b80110fe500ce022830d005309d42ce401395ae001a008cad70022011c00385f90e8222c401440118022011c00380670bf21d0c3a086f71162063c2b385ed17c601ac01982c5046a004c0be406b8ace182425a80a1011a16042a289c5066a22f41d8844c808f019c02380070bf21d044588097096a1d32023c5670c1217b4023406780221fa2029c3a500a100ce145860d00650116127874f00d6059451480b904a6080a019c06d00fe019c2f0845f00a609644e08717008a0d04019405381060a5408080ca808b019c2f0828b0c12011407d803700a6096c05a407f80da019c2f086090c4e15b41518081006e096c06540678516019c1bc80a5041901b6304828f04f615b402581c300fd019e14586090c6a0de401b825b0a8608e4318402980220bdc3a6401195ae00443f9402184aa0082008cad701861cbc123866d043e00a4033801112e6001c3f687730bf21d0c3a48741116a241c39a88b10fc61d341e380af0986131438a87df141601b40e287eb0fc2160c3db8a510a220b340e881f30a5a026c2de81d503f9030e56b87ed0e5e091c01480c30eca235400385f881871d3426080c3105502361e389be8103182414582a50c6609bc079856c80cf2b5c24e85ef0cda02041e9841707e6023417d806704cd031601d841707a625540fb4081810211c43f687eb000e17e43a088b10fe6030e2c183f0812712cc04940b59382) (ReplayFast.packedGroup 5 0x6640048ad7000e00542fc87730e8600140068011002e1fec3e98a910082206a006c00115ae001c00485f90e8600140cc800d0ff61f4c548802f103500360018ad7000e002400080150bf21d0c00288e9116a1dcc0cc846f0c4609dc0198027054e184c515802b001a267c15d881d0b4600b2019c003033211bc2f883d3005e0efc5b6402f87a603c200ac0070332000c01285f90e861d043a588b511d21bdc00286850e4e00bc01987ed002a1f4c548881a80672d045ba402f931a187c239881a802f17e43a188e90aba06641f1874b0e4e1d0434280050dee11bc4c6899f0a9e156c00b81910d7200f2004c001033203240048ad7000e00cc3b985f9002200bc3f440418c260272008c0030e8623a41f1874b0e4e210c4088107105a0a0c4c6846d002208b2019cad700120324000805b0fd2003600180070bf21d0c474855d03320f8c3a58727000a1dcc237898d133e156c0ca800d03e2013403c810f09fe0e943d681490fe90036049800d0fc100be0cc85f90e8623a41f1874b0e4e1d04342800508de0a0c4c6854f133e005c2588a5b0db61e8200bc82b00f61fe2004c0010332000c00b8007004a00bc2fc87430e821d2c45a88e90dee001400486850e4e00543f4402f81820104186842711f616b403c8412802f2484000401587c611bc141898d0c46267c1ce855b002a03443bd40158086064438286b9002e00f440b4009802a207a000c0130066002402287e90bf21d2c35b80010e8222c43a188e908ae00bc012805b0aba2404024874b0e4e1d0445882f70fc207e40af402f805e115a022c0330bf21d0c002804508ad01263e587cf0972081a017c7e5005e1f8a004c0330bf21d0c22b8005008a032400480510e8222c43a487350fc214b402440518066000c2fc84570e8600143f6804594ca23e405087fb0b0222ea004cad70fd200cc2fc874308ae0094004899b000a00bc0504033806600fe121823d000d00ce22b80510bf202ec3b9805d00061d0c474855d0e961c9c3a088b10e921cd400280bb0fd21f7c3e389bb120200fc12780330fc214b41d28aa902be12fc02981cf14a20654022809a806708fc05d802500662f7c4cd405188ae17e407f80bb0e921d0439a88b100ba014402fc52d0fc1014607f80c900931fa43f083a500e20144024405d8176016e00187ec80b307d4102404f8ee6013c02ac55d017a0a140ca404f828a1bc438e804f053900e602d80730195008e11f825502ea00e42b58a3105e60a24011404b837e06ec365818901160742022c61706aa120458c861f0a9e0d7403284f9009612bc07d80b8807b17ec52d810b0dd500ae076881e802f)) (q (ReplayFast.packedGroup 4 0x11a40f88038802b14b427a83e5016a2dd43f584630ea6160c1d0811a8023000456b800909ea0c5c01287730bf21d0c3a0874b11d222c435b855d0186266c02a80bd050a1b0c00d813901b21f1a005cad70fe6001c000802115ae00240058773001f017c2fb80970e861d043f288e911621a141e5855d07c60fc41af819500ad002e004800100422b5c001800b019e1dcc2fc87430e921d04474873511621f7c4cd855d00aa008c02f800d8daa007c5ba800f0fd5002e010824b04be060403f40098006033c3ff8a650fd9001e01f80bb00ba002c00387f30002000c3b987c715221f8c012841700760f4c3f0852d0bee025c06187430e921d0404188e90e6a22c45ba87eb0c42160c49b8a51171e131402c40078002002c0038067017601741ff87f30ee6000427a805f0bf21d0c00288e90fbe266c02a85f90e8222c43a188e9050a1b0c09c871d000a1d2c35b87c701220354004804f02860e0c265400b801a017405d8001001603fc12a84230fc21f8c29683c708e6232c343846301121fac2a7816b0af601d2005c001084600ec1e980850016085412a8197136100360008423049e02b403483110626191c0058255042e01ba004c6c30bee1d2c35b8741116204e43da8b4f01aa050402b400784ca000c12f85f1018a2822000c0290002) (q (ReplayFast.packedGroup 3 0x1c00080350c2605ec0cc8005118e000c47480ab08e62db2002c0070332000401a8613004a0024001800b001a0f2c2ef866502f618e459e8ad709b6232400785f90ee61d0c4748907000a1c542ae83e316da1f2403e850f0a2211dc025400f87ba00745f1400d90121fe429680f6801700d42f1866509ae105c01d840d0eba032c1098bb48013000c06787fe800f00a400980070bf21d0c0028036800f002c003800300122b5c00680250ee6003c3f6400d8012033c02340098012000456b8011018617e43a188e90aba1d0445887490e6a22d43b980030fca1f843e3852d002a00644cd8ab300aa0a1448b806d001a) (ReplayFast.packedGroup 0 0x63400380310052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2294952 : (runProg 6 (evenMask 217) (s2294952,get4 s2294952 0) p2294952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h26 h27 h44 h58 h59 h61 h64 h84 h89 h96 h114 h115 h123
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u90 := (R u26 Z1269 26)
  have u32 := (R u96 Z1587 96)
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u116 := (R u115 (R u114 (R u84 Z2677 84) 114) 115)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2294952 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4087,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u71 Z1146 71),(R (R Z2191 u44 44) u59 59),(R Z3101 u123 123)⟩,⟨(R u65 Z399 65),Z1491,Z2343,Z3322⟩,⟨Z622,Z1748,Z2470,Z3653⟩,⟨(R u65 Z824 65),(R u7 Z1977 7),Z2806,Z3921⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4120,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u96 (R u84 Z1207 84) 96),Z2255,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R Z472 u90 90),(R u96 Z1561 96),Z2369,Z3385⟩,⟨(R u70 Z667 70),(R Z1823 u44 44),(R u115 Z2639 115),Z3758⟩,⟨(R u84 Z978 84),Z2023,Z2841,Z3960⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4142,(R u6 Z258 6),(R u6 Z258 6)⟩,(R (R Z1374 u89 89) u123 123),Z2271,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z522,(R u96 Z1617 96),Z2394,Z3469⟩,⟨(R u7 Z703 7),Z1883,Z2735,Z3858⟩,⟨Z1037,Z2063,(R Z2884 u64 64),Z4000⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z1434,Z2325,Z3298⟩,⟨Z578,(R u65 Z1673 65),Z2420,Z3582⟩,⟨(R Z760 u32 32),(R u6 Z1925 6),(R u114 Z2780 114),Z3881⟩,⟨(R u70 Z1093 70),(R u121 Z2107 121),(R u121 Z2933 121),(R Z4065 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4103,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1153 71),Z2201,(R u121 Z3136 121)⟩,⟨Z421,(R u96 Z1510 96),Z2351,Z3333⟩,⟨Z633,Z1777,Z2485,Z3708⟩,⟨(R (R Z868 u20 20) u50 50),(R u71 Z1993 71),Z2815,Z3929⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4124,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u26 Z1275 26),Z2259,Z3198⟩,⟨(R Z500 u27 27),(R u96 Z1565 96),Z2377,Z3412⟩,⟨(R u70 Z674 70),Z1830,(R (R (R u115 (R Z2644 u113 113) 115) u116 116) u123 123),Z3763⟩,⟨(R u84 Z988 84),Z2039,Z2846,Z3969⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4146,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u96 (R u84 Z1406 84) 96),Z2276,Z3251⟩,⟨Z527,(R u96 Z1628 96),Z2401,Z3491⟩,⟨(R u71 Z717 71),Z1890,(R Z2749 u113 113),Z3862⟩,⟨Z1048,(R u57 Z2074 57),Z2895,Z4018⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1468,Z2329,(R u96 Z3303 96)⟩,⟨Z596,Z1693,Z2425,Z3591⟩,⟨(R u96 Z771 96),(R u70 Z1941 70),(R u114 Z2785 114),Z3895⟩,⟨(R u70 Z1100 70),(R (R Z2138 u44 44) u58 58),(R u121 (R u114 Z2974 114) 121),(R Z4069 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4109,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1184 u20 20) u32 32),(R Z2220 u123 123),(R u121 Z3143 121)⟩,⟨(R u26 Z437 26),(R u96 Z1522 96),Z2360,Z3372⟩,⟨(R u6 Z644 6),(R u115 Z1786 115),(R u57 Z2506 57),Z3718⟩,⟨(R u84 Z926 84),(R u71 Z2000 71),(R u115 Z2833 115),Z3934⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4130,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R u26 Z1293 26) u58 58),Z2263,Z3207⟩,⟨Z506,(R u96 Z1570 96),Z2383,Z3425⟩,⟨Z682,(R Z1850 u116 116),Z2703,Z3824⟩,⟨(R (R u84 Z1000 84) u116 116),Z2048,Z2856,Z3974⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4161,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u84 Z1410 84),(R Z2301 u61 61),(R Z3260 u123 123)⟩,⟨Z533,(R u96 Z1637 96),Z2411,Z3524⟩,⟨(R u71 Z726 71),(R Z1901 u69 69),Z2755,Z3873⟩,⟨(R u6 Z1063 6),(R u57 Z2083 57),(R Z2908 u116 116),Z4023⟩⟩,⟨⟨Z368,Z1478,Z2334,(R u96 Z3309 96)⟩,⟨Z607,(R u114 Z1722 114),Z2433,Z3608⟩,⟨Z778,(R u70 Z1949 70),(R u114 Z2790 114),Z3903⟩,⟨Z1110,Z2158,(R u121 (R u114 Z2980 114) 121),(R Z4075 u27 27)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4114,Z35,Z35⟩,(R u84 Z1196 84),Z2251,(R u121 Z3150 121)⟩,⟨Z451,Z1549,Z2365,Z3378⟩,⟨(R u6 Z651 6),Z1800,(R (R u114 (R Z2589 u113 113) 114) u116 116),Z3735⟩,⟨(R u115 (R u84 Z933 84) 115),Z2011,(R u115 Z2837 115),Z3938⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4136,(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R Z1370 u89 89) u123 123),Z2267,Z3211⟩,⟨Z513,Z1578,Z2388,Z3441⟩,⟨(R u7 Z695 7),(R Z1875 u5 5),Z2713,Z3833⟩,⟨Z1004,Z2059,Z2865,(R Z3985 u27 27)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4165,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u96 Z1420 96),Z2315,Z3292⟩,⟨(R Z553 u44 44),(R u1 Z1649 1),Z2415,Z3563⟩,⟨(R u71 Z732 71),(R u6 Z1918 6),Z2762,Z3877⟩,⟨(R u6 Z1076 6),(R u121 Z2100 121),(R u57 Z2926 57),Z4029⟩⟩,⟨⟨(R u1 Z382 1),(R u26 Z1486 26),Z2339,Z3318⟩,⟨Z613,(R u114 Z1733 114),(R (R Z2456 u44 44) u64 64),Z3632⟩,⟨(R u1 Z798 1),(R u7 Z1965 7),Z2794,Z3915⟩,⟨(R u7 Z1130 7),Z2167,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4088,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u71 Z1148 71),(R (R Z2193 u44 44) u59 59),(R (R Z3102 u116 116) u123 123)⟩,⟨(R u65 Z403 65),(R u26 Z1499 26),Z2345,Z3327⟩,⟨Z625,Z1751,Z2482,Z3656⟩,⟨(R u65 Z830 65),(R u7 Z1978 7),Z2808,Z3922⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4121,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u57 (R u26 Z1223 26) 57),Z2256,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R Z473 u90 90),(R u96 Z1562 96),Z2371,Z3386⟩,⟨(R u70 Z668 70),(R Z1825 u44 44),(R (R (R u115 (R Z2641 u113 113) 115) u116 116) u123 123),Z3759⟩,⟨(R u84 Z979 84),Z2025,(R u115 Z2843 115),Z3962⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4143,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1375,Z2273,(R (R Z3235 u61 61) u64 64)⟩,⟨Z524,(R u96 Z1622 96),Z2396,Z3470⟩,⟨(R u7 Z704 7),Z1884,Z2736,Z3859⟩,⟨Z1039,Z2064,Z2887,Z4005⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1450 u61 61),Z2326,(R u96 Z3299 96)⟩,⟨Z579,(R u65 Z1679 65),Z2421,Z3583⟩,⟨(R Z763 u32 32),(R u70 Z1935 70),Z2782,Z3882⟩,⟨(R u70 Z1095 70),(R u121 Z2109 121),(R u121 Z2940 121),(R Z4066 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1155 71),Z2214,(R u121 Z3137 121)⟩,⟨(R u26 Z424 26),(R u96 Z1511 96),Z2356,Z3337⟩,⟨(R u6 Z635 6),(R u115 Z1778 115),Z2486,Z3710⟩,⟨(R u114 (R u84 Z875 84) 114),(R u71 Z1994 71),Z2820,Z3931⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4127,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u26 Z1281 26),Z2260,Z3200⟩,⟨Z501,(R u96 Z1566 96),Z2380,Z3415⟩,⟨(R u70 Z676 70),Z1834,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3806⟩,⟨(R u84 Z989 84),Z2042,Z2847,Z3971⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4158,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u96 Z1407 96),Z2283,Z3252⟩,⟨Z528,(R u96 Z1634 96),Z2404,Z3495⟩,⟨(R u71 Z720 71),Z1892,(R Z2751 u113 113),Z3863⟩,⟨(R Z1051 u69 69),(R u57 Z2076 57),Z2899,Z4020⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z1475 u89 89),Z2330,(R u96 Z3305 96)⟩,⟨Z599,Z1695,Z2427,Z3593⟩,⟨Z772,(R u70 Z1944 70),(R u114 Z2786 114),Z3896⟩,⟨(R u70 Z1102 70),(R (R Z2140 u44 44) u58 58),(R u121 Z2975 121),(R Z4072 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4110,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1189 u20 20) u32 32),(R Z2221 u123 123),(R u121 Z3144 121)⟩,⟨(R u26 Z440 26),(R u96 Z1523 96),Z2361,Z3373⟩,⟨(R u6 Z647 6),(R u115 Z1789 115),(R u114 Z2585 114),Z3719⟩,⟨(R u115 (R u84 Z928 84) 115),(R u71 Z2002 71),Z2834,Z3935⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4131,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R u26 Z1294 26) u58 58),Z2264,Z3208⟩,⟨Z507,Z1573,Z2384,Z3427⟩,⟨Z686,(R Z1851 u116 116),Z2706,Z3826⟩,⟨(R (R u84 Z1001 84) u116 116),Z2049,Z2859,Z3975⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4162,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1411,(R Z2302 u61 61),(R Z3262 u123 123)⟩,⟨Z539,(R u96 Z1638 96),Z2412,Z3545⟩,⟨(R u71 Z727 71),(R Z1902 u69 69),Z2756,Z3874⟩,⟨(R u6 Z1067 6),(R u121 Z2093 121),Z2909,Z4024⟩⟩,⟨⟨(R u1 Z373 1),(R Z1479 u89 89),Z2335,(R u96 Z3310 96)⟩,⟨Z609,(R u114 Z1725 114),Z2434,Z3610⟩,⟨(R u96 Z781 96),(R u70 Z1950 70),(R u114 Z2791 114),(R Z3909 u27 27)⟩,⟨(R u7 Z1113 7),Z2164,Z3052,(R Z4076 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4115,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u96 Z1198 96),Z2252,Z3155⟩,⟨Z454,Z1550,Z2366,Z3380⟩,⟨(R u6 Z653 6),Z1802,(R (R u114 (R Z2590 u113 113) 114) u116 116),Z3746⟩,⟨(R u115 Z937 115),Z2017,(R u115 Z2838 115),(R Z3949 u27 27)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4137,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R Z1371 u89 89) u123 123),Z2268,Z3231⟩,⟨Z516,Z1579,Z2389,Z3443⟩,⟨(R u7 Z697 7),Z1879,(R Z2721 u61 61),Z3835⟩,⟨Z1013,Z2060,(R Z2880 u64 64),(R Z3986 u27 27)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4166,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u84 Z1421 84),Z2320,(R u96 Z3294 96)⟩,⟨Z574,(R u1 Z1650 1),Z2416,Z3564⟩,⟨Z735,(R u6 Z1920 6),Z2767,Z3878⟩,⟨(R u6 Z1077 6),(R u121 Z2102 121),(R u57 Z2928 57),Z4030⟩⟩,⟨⟨(R u1 Z383 1),(R u26 Z1487 26),Z2340,Z3319⟩,⟨Z616,(R u114 Z1736 114),(R (R Z2458 u44 44) u64 64),Z3641⟩,⟨(R u1 Z802 1),(R u7 Z1967 7),(R u114 Z2796 114),Z3917⟩,⟨(R u71 Z1139 71),Z2168,Z3094,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4089,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1150 71),(R (R Z2194 u44 44) u59 59),(R (R Z3103 u116 116) u123 123)⟩,⟨(R u65 Z405 65),(R u26 Z1500 26),Z2346,Z3328⟩,⟨(R Z627 u69 69),(R Z1769 u51 51),Z2483,Z3670⟩,⟨(R (R Z840 u89 89) u113 113),(R u71 Z1988 71),Z2810,Z3923⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4122,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u57 (R u26 Z1225 26) 57),Z2257,(R (R Z3183 u58 58) u61 61)⟩,⟨Z474,(R u96 Z1563 96),Z2372,Z3388⟩,⟨(R u70 Z670 70),Z1826,(R (R (R u115 (R Z2642 u113 113) 115) u116 116) u123 123),Z3760⟩,⟨(R u84 Z980 84),Z2028,(R u115 Z2844 115),Z3963⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4144,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u26 Z1391 26),Z2274,(R (R Z3236 u59 59) u64 64)⟩,⟨Z525,(R u96 Z1625 96),Z2398,Z3471⟩,⟨(R u7 Z706 7),Z1886,(R Z2747 u113 113),Z3860⟩,⟨Z1043,(R u57 Z2067 57),Z2888,Z4011⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1451 u61 61),Z2327,(R u96 Z3300 96)⟩,⟨Z580,(R u65 Z1684 65),Z2422,Z3585⟩,⟨(R u96 Z768 96),(R u70 Z1938 70),Z2783,Z3883⟩,⟨(R u70 Z1097 70),Z2117,(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u123 123),(R Z4067 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4105,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1156 71),(R Z2217 u123 123),(R u121 Z3138 121)⟩,⟨(R u26 Z431 26),Z1516,Z2357,Z3341⟩,⟨(R u6 Z641 6),(R u115 Z1780 115),Z2487,Z3713⟩,⟨(R u114 Z878 114),(R u71 Z1997 71),Z2821,Z3932⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4128,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R u26 Z1291 26) u58 58),Z2261,Z3205⟩,⟨Z503,(R u96 Z1567 96),Z2381,Z3417⟩,⟨(R u70 Z677 70),(R Z1848 u116 116),Z2664,Z3817⟩,⟨(R u84 Z991 84),Z2043,(R u115 Z2849 115),Z3972⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4159,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u96 Z1408 96),(R Z2297 u61 61),(R Z3258 u123 123)⟩,⟨Z529,(R u96 Z1635 96),Z2409,Z3517⟩,⟨(R u71 Z721 71),Z1895,(R Z2752 u113 113),Z3866⟩,⟨(R Z1053 u69 69),(R u57 Z2078 57),(R Z2906 u116 116),Z4021⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z1476 u89 89),Z2331,(R u96 Z3306 96)⟩,⟨(R Z601 u5 5),Z1704,Z2430,Z3596⟩,⟨(R u96 Z775 96),(R u70 Z1946 70),Z2787,Z3899⟩,⟨(R u70 Z1103 70),(R (R Z2141 u44 44) u58 58),(R u121 (R u114 Z2977 114) 121),(R Z4073 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4112,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u96 Z1191 96),(R Z2222 u123 123),(R u121 Z3148 121)⟩,⟨Z443,(R Z1532 u90 90),Z2362,Z3375⟩,⟨(R u6 Z648 6),Z1794,(R u114 Z2586 114),Z3722⟩,⟨(R u84 Z929 84),(R u71 Z2003 71),Z2835,Z3936⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4132,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R u26 Z1295 26) u58 58),Z2265,Z3209⟩,⟨Z510,Z1575,Z2385,Z3433⟩,⟨(R u7 Z691 7),Z1852,Z2707,Z3829⟩,⟨(R (R u84 Z1002 84) u116 116),Z2051,Z2860,Z3976⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4163,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u96 (R u84 Z1418 84) 96),Z2311,(R Z3263 u123 123)⟩,⟨(R Z550 u44 44),(R u96 Z1639 96),Z2413,Z3546⟩,⟨(R u71 Z729 71),Z1905,Z2757,Z3875⟩,⟨(R u6 Z1069 6),(R u121 Z2096 121),(R Z2910 u116 116),Z4027⟩⟩,⟨⟨(R u1 Z377 1),(R Z1480 u89 89),Z2336,Z3311⟩,⟨Z610,(R u114 Z1727 114),Z2435,Z3613⟩,⟨(R u96 Z784 96),(R u70 Z1951 70),(R u114 Z2792 114),(R Z3910 u27 27)⟩,⟨(R u7 Z1118 7),Z2165,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4118,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u96 (R u84 Z1200 84) 96),Z2253,Z3158⟩,⟨Z460,(R (R Z1555 u27 27) u32 32),Z2367,Z3382⟩,⟨(R u70 Z661 70),Z1805,(R (R u114 (R Z2591 u113 113) 114) u116 116),Z3752⟩,⟨(R u115 Z939 115),Z2019,(R u115 Z2839 115),(R Z3950 u27 27)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4138,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z1372 u89 89) u123 123),Z2269,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z519,Z1586,Z2390,Z3445⟩,⟨(R u7 Z700 7),Z1880,Z2728,Z3837⟩,⟨Z1019,Z2061,(R Z2881 u64 64),Z3998⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4167,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1428,Z2323,Z3295⟩,⟨Z576,(R u1 Z1656 1),Z2418,Z3566⟩,⟨Z739,(R u6 Z1921 6),Z2768,Z3879⟩,⟨(R u70 Z1089 70),(R u121 Z2104 121),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4031⟩⟩,⟨⟨(R u1 Z386 1),(R u26 Z1488 26),Z2341,Z3320⟩,⟨Z618,Z1741,(R (R Z2460 u44 44) u64 64),Z3642⟩,⟨(R u1 Z811 1),(R u7 Z1968 7),(R u114 Z2797 114),Z3919⟩,⟨(R u71 Z1142 71),Z2169,(R (R Z3099 u116 116) u123 123),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4102,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1152 71),(R (R Z2195 u44 44) u59 59),(R u121 Z3132 121)⟩,⟨(R Z417 u89 89),(R u96 Z1509 96),Z2348,Z3331⟩,⟨(R Z630 u69 69),(R u115 Z1775 115),Z2484,Z3707⟩,⟨Z845,(R u71 Z1991 71),Z2814,Z3924⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4123,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u57 (R u26 Z1226 26) 57),Z2258,Z3195⟩,⟨(R Z495 u27 27),(R u96 Z1564 96),Z2374,Z3390⟩,⟨(R u70 Z673 70),Z1827,(R (R u115 (R Z2643 u113 113) 115) u116 116),Z3762⟩,⟨(R u84 Z982 84),Z2038,(R u115 Z2845 115),Z3964⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4145,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R (R Z1400 u20 20) u27 27) u32 32),Z2275,Z3247⟩,⟨Z526,(R u96 Z1626 96),Z2399,Z3472⟩,⟨(R u71 Z714 71),Z1889,(R Z2748 u113 113),Z3861⟩,⟨Z1045,(R u57 Z2070 57),Z2893,(R Z4017 u27 27)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z1453 u61 61),Z2328,Z3301⟩,⟨Z590,(R Z1687 u113 113),Z2424,Z3589⟩,⟨Z769,(R u70 Z1940 70),(R u114 Z2784 114),Z3885⟩,⟨(R u70 Z1099 70),Z2124,(R u121 Z2973 121),(R Z4068 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4108,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1163,(R Z2219 u123 123),(R u121 Z3142 121)⟩,⟨(R u26 Z433 26),Z1517,Z2359,Z3353⟩,⟨(R u6 Z642 6),(R u115 Z1784 115),(R u57 Z2505 57),Z3716⟩,⟨(R u114 (R u84 Z884 84) 114),(R u71 Z1999 71),(R Z2829 u51 51),Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4129,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R u26 Z1292 26) u58 58),Z2262,Z3206⟩,⟨Z504,(R u96 Z1569 96),Z2382,Z3424⟩,⟨(R u70 Z679 70),(R Z1849 u116 116),Z2700,Z3823⟩,⟨(R (R u84 Z999 84) u116 116),Z2045,(R u115 Z2850 115),Z3973⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4160,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u84 Z1409 84),(R Z2299 u61 61),(R Z3259 u123 123)⟩,⟨Z530,(R u96 Z1636 96),Z2410,Z3521⟩,⟨(R u71 Z723 71),(R Z1900 u69 69),Z2753,Z3868⟩,⟨Z1057,(R u57 Z2081 57),(R Z2907 u116 116),Z4022⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z1477 u89 89),Z2332,(R u96 Z3308 96)⟩,⟨(R Z602 u5 5),(R Z1716 u50 50),Z2432,Z3606⟩,⟨(R u96 Z777 96),(R u70 Z1947 70),Z2788,Z3900⟩,⟨Z1105,(R (R Z2143 u44 44) u58 58),(R u121 Z2978 121),(R Z4074 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4113,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u96 (R u84 Z1194 84) 96),Z2250,(R u121 Z3149 121)⟩,⟨Z448,Z1534,Z2363,Z3376⟩,⟨(R u6 Z650 6),Z1799,(R (R u114 (R Z2588 u113 113) 114) u116 116),Z3733⟩,⟨(R u115 (R u84 Z931 84) 115),(R u71 Z2004 71),Z2836,Z3937⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4135,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1369 u89 89),Z2266,Z3210⟩,⟨Z512,Z1576,Z2386,Z3437⟩,⟨(R u7 Z694 7),Z1860,Z2712,Z3830⟩,⟨(R (R u84 Z1003 84) u116 116),Z2054,Z2862,Z3978⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4164,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u96 (R u84 Z1419 84) 96),Z2313,Z3291⟩,⟨(R Z551 u44 44),(R u1 Z1644 1),Z2414,Z3550⟩,⟨(R u71 Z730 71),(R u6 Z1915 6),Z2761,Z3876⟩,⟨(R u6 Z1073 6),(R u121 Z2098 121),(R Z2911 u116 116),Z4028⟩⟩,⟨⟨(R u1 Z379 1),Z1481,Z2337,Z3317⟩,⟨Z612,(R u114 Z1731 114),Z2444,Z3620⟩,⟨Z787,Z1958,Z2793,Z3911⟩,⟨(R u7 Z1124 7),Z2166,(R (R (R Z3074 u58 58) u59 59) u64 64),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4119,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u96 Z1204 96),Z2254,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R Z468 u90 90),(R (R Z1557 u27 27) u32 32),Z2368,Z3384⟩,⟨(R u70 Z664 70),(R Z1821 u44 44),(R u114 (R Z2592 u113 113) 114),Z3756⟩,⟨(R u115 Z942 115),Z2022,Z2840,Z3957⟩⟩,⟨⟨⟨Z189,Z4139,Z189,Z189⟩,(R Z1373 u123 123),Z2270,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z521,(R u96 Z1615 96),Z2392,Z3446⟩,⟨(R u7 Z701 7),Z1881,Z2729,Z3854⟩,⟨(R Z1027 u5 5),Z2062,(R Z2883 u64 64),Z3999⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z1431,Z2324,(R u96 Z3297 96)⟩,⟨Z577,(R u65 Z1670 65),Z2419,Z3569⟩,⟨Z746,(R u6 Z1924 6),(R Z2776 u50 50),Z3880⟩,⟨(R u70 Z1091 70),(R u121 Z2106 121),(R u121 Z2931 121),(R Z4063 u27 27)⟩⟩,⟨⟨(R u65 Z396 65),Z1490,Z2342,Z3321⟩,⟨Z619,Z1746,(R (R Z2461 u44 44) u64 64),Z3651⟩,⟨(R u65 Z821 65),(R u7 Z1974 7),Z2803,Z3920⟩,⟨(R u71 Z1144 71),Z2170,(R (R Z3100 u116 116) u123 123),Z4086⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2294952 ok2294952)
