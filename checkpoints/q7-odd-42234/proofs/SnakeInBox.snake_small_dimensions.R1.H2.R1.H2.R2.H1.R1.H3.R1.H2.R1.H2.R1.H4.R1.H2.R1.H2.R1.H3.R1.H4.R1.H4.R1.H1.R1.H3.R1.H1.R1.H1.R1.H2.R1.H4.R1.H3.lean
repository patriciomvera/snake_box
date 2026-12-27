import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2458785 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 123158187999296) (lf 286739) (lf 286739)) (lf 1369121227842879528) (lf 15101206735) (lf 1925307)) (node (lf 118209782210711) (lf 106115288703145) (lf 68725718605853) (lf 3244301)) (node (lf 12953329823) (lf 106115691405487) (lf 123710025212113) (lf 3408193)) (node (lf 26940786663461) (lf 14430036163) (lf 16712016041) (lf 3506557))) (node (node (node (lf 1679533) (lf 138552693194836) (lf 1679533) (lf 1679533)) (lf 1482805) (lf 46734814781461) (lf 1720445434923434078)) (node (lf 10404224882845128286226) (lf 11584825526706189451290) (lf 139103322218653) (lf 3227927)) (node (lf 11476967587) (lf 96718788228421268288241696) (lf 6913024035) (lf 3391829)) (node (lf 8560118009301034107016) (lf 127557309087880) (lf 68726792478797) (lf 125355600674856))) (node (node (node (lf 10134659219) (lf 139652607492186) (lf 10134659219) (lf 10134659219)) (lf 11437260579666835947542) (lf 12617996332616565440534) (lf 70926620958785)) (node (lf 10537361557) (lf 68723570810925) (lf 69825364451415) (lf 3326247)) (node (lf 125906229436579) (lf 9445602264933595480224) (lf 129757943210148) (lf 3359079)) (node (lf 11879686315) (lf 7315628109) (lf 69826438291535) (lf 128654940913716))) (node (node (node (lf 14295474325) (lf 136354877866086) (lf 14295474325) (lf 14295474325)) (lf 66524816023607) (lf 12765570287955625001034) (lf 3195139)) (node (lf 6375858207) (lf 9298010295745849426076) (lf 122610245099679) (lf 3391797)) (node (lf 96218610196643) (lf 13758931139) (lf 127558852591782) (lf 3539315)) (node (lf 7449468971) (lf 7449862223) (lf 1693423836756508728) (lf 139650191573046)))) (node (node (node (node (lf 1335443) (lf 1572928) (lf 1335443) (lf 1335443)) (lf 97318457409704) (lf 5704933443) (lf 1711438235534458972)) (node (lf 12416376981) (lf 136901614280873) (lf 68725718556749) (lf 3162383)) (node (lf 15100813469) (lf 140200686117039) (lf 1153045214564942032) (lf 3195205)) (node (lf 57728185999397) (lf 15503909063) (lf 59930565173323) (lf 3408255))) (node (node (node (lf 1433759) (lf 125358687682646) (lf 1433759) (lf 1433759)) (lf 11363464596172608782372) (lf 121510330671253) (lf 141304358756543)) (node (lf 837756402579759250) (lf 35738222026805) (lf 9298167940976811344028) (lf 3244315)) (node (lf 55528088969251) (lf 106115691389089) (lf 1876069) (lf 3440987)) (node (lf 96218878664867) (lf 58829979639883) (lf 13429720636300764741676) (lf 136350717116456))) (node (node (node (lf 1220629) (lf 1835104) (lf 1220629) (lf 1220629)) (lf 101717107859607) (lf 14430027926) (lf 141304358772929)) (node (lf 12684894365) (lf 103916399665325) (lf 105784551419033653416149022) (lf 3162411)) (node (lf 125906229502117) (lf 5570617411) (lf 1892455) (lf 3391851)) (node (lf 12685025453) (lf 14832738507) (lf 131407411994799) (lf 139650057355316))) (node (node (node (lf 1237015) (lf 136355146301546) (lf 1237015) (lf 1237015)) (lf 66524279119913) (lf 14967087323) (lf 3293443)) (node (lf 12819112095) (lf 69823350956091) (lf 8265145767599913156766) (lf 3359031)) (node (lf 127005338443943) (lf 125908377182403) (lf 57731273498665) (lf 3424633)) (node (lf 11879702699) (lf 14966989007) (lf 17181909176) (lf 119859250413626)))) (node (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 3959857203) (lf 5839151123) (lf 17249050861)) (node (lf 101165137297544) (lf 16711688377) (lf 123709890978005) (lf 3293455)) (node (lf 2617548835) (lf 140200551833775) (lf 1153045214564843680) (lf 3227975)) (node (lf 89464347826474012186542088) (lf 15637995717) (lf 58830516477995) (lf 98967321215016))) (node (node (node (lf 1543675923) (lf 138552827412566) (lf 1543675923) (lf 1543675923)) (lf 11363464596172608667668) (lf 120960574849172) (lf 70927023841377)) (node (lf 4093878299) (lf 68723570860085) (lf 1826911) (lf 3211553)) (node (lf 55528894308389) (lf 141300197728441) (lf 13134568226422340206628) (lf 3490145)) (node (lf 4094009387) (lf 1053955576194228418) (lf 1135037413930598604) (lf 102266661453876))) (node (node (node (lf 1243022086335799314) (lf 126459138850916) (lf 1243022086335799314) (lf 1243022086335799314)) (lf 101167352037526) (lf 8120885333) (lf 141303956119745)) (node (lf 14832607389) (lf 139101174472885) (lf 123710025195679) (lf 3309867)) (node (lf 1368103) (lf 13624713411) (lf 13208364209916567371846) (lf 3285391)) (node (lf 15906349229) (lf 15906480325) (lf 1076488969238724782) (lf 119858981978166))) (node (node (node (lf 1252047977422446610) (lf 2064508) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 12416639157) (lf 999920078253801626) (lf 3547567)) (node (lf 12819095703) (lf 69823350956063) (lf 9371950412022486253726) (lf 3359035)) (node (lf 127005875298467) (lf 125908377247941) (lf 15638257893) (lf 3539321)) (node (lf 16040452267) (lf 16040714443) (lf 2089213) (lf 128655343566906)))) (node (node (node (node (lf 630813) (lf 126458065109076) (lf 630813) (lf 630813)) (lf 3691405331) (lf 1744981) (lf 1153060608667254972)) (node (lf 50031738724379) (lf 34638710399003) (lf 123709890928845) (lf 3227925)) (node (lf 6644097059) (lf 9371810785588751483038) (lf 6778806339) (lf 3490127)) (node (lf 128105521160359) (lf 15637979273) (lf 1941613) (lf 116559507521576))) (node (node (node (lf 1812127763) (lf 128657491050586) (lf 1812127763) (lf 1812127763)) (lf 103366241058964) (lf 5839151175) (lf 70927023611969)) (node (lf 4093878293) (lf 35738221977629) (lf 53332690034719) (lf 3162407)) (node (lf 99517145063587) (lf 141300197630113) (lf 130307766132901) (lf 3375461)) (node (lf 4094009381) (lf 5167996997) (lf 69826438324327) (lf 119858847760436))) (node (node (node (lf 14295408787) (lf 138553766936676) (lf 14295408787) (lf 14295408787)) (lf 35737953558581) (lf 52233044189211) (lf 1157564759124213952)) (node (lf 2080595991) (lf 139100905971869) (lf 140202833862863) (lf 3260721)) (node (lf 56628540153895) (lf 55531042086981) (lf 131407277777063) (lf 3359091)) (node (lf 3288719399) (lf 6376005711) (lf 679987) (lf 128655075131446))) (node (node (node (lf 12282224791) (lf 139654889193596) (lf 12282224791) (lf 12282224791)) (lf 136902151184567) (lf 68725987057755) (lf 3227913)) (node (lf 53330676293663) (lf 69823216672815) (lf 6510338081) (lf 3277117)) (node (lf 1035927981128999074) (lf 56630687948871) (lf 15638257833) (lf 3391869)) (node (lf 8781505959783715651750) (lf 8781650092566125297862) (lf 2089195) (lf 139650460008506))))) (node (node (node (node (node (lf 548883) (lf 125357211287616) (lf 548883) (lf 548883)) (lf 1369129474381430828) (lf 15101206733) (lf 1794235)) (node (lf 963870386419851410) (lf 12953526453) (lf 68725987057749) (lf 3260685)) (node (lf 15100813471) (lf 106115691372719) (lf 141302345490653) (lf 3440961)) (node (lf 31338833174565) (lf 15503777987) (lf 1117020816129425576) (lf 3539325))) (node (node (node (lf 13691617436) (lf 139652204838996) (lf 13691617436) (lf 13691617436)) (lf 33538930286643) (lf 6241820693) (lf 1720445434923434046)) (node (lf 10404368998033204142098) (lf 11584834533905444192282) (lf 139103053717709) (lf 3277079)) (node (lf 93469629776035) (lf 96718788228420168508112928) (lf 7181459523) (lf 3424599)) (node (lf 58827831877675) (lf 127557309071496) (lf 68726792478765) (lf 126455112319016))) (node (node (node (lf 10403094675) (lf 125359358771296) (lf 10403094675) (lf 10403094675)) (lf 11437233557518980268054) (lf 122609976533143) (lf 141304359002361)) (node (lf 12684861595) (lf 68723570810909) (lf 69825364451407) (lf 3375401)) (node (lf 99517413531813) (lf 9445602264933327044768) (lf 127558718357668) (lf 3408231)) (node (lf 11611234469) (lf 100344827939109294114947140) (lf 69826438291503) (lf 1474612))) (node (node (node (lf 14295670933) (lf 138553901154406) (lf 14295670933) (lf 14295670933)) (lf 66524279136297) (lf 12765570287955625000986) (lf 3219847)) (node (lf 86441664369572614550798358) (lf 1564735) (lf 140202699579599) (lf 3424565)) (node (lf 100616656707747) (lf 14295802051) (lf 130857387475110) (lf 3252619)) (node (lf 4228243495) (lf 100949364644900102929465414) (lf 141303956185273) (lf 105565599039546)))) (node (node (node (node (lf 1597587) (lf 136352327729216) (lf 1597587) (lf 1597587)) (lf 105564995961004) (lf 5704933395) (lf 1711438235534458940)) (node (lf 10805747849) (lf 16711622837) (lf 68725718556701) (lf 3211535)) (node (lf 123708011454621) (lf 105015911309487) (lf 1013431976714698912) (lf 3227973)) (node (lf 89462576903014139050622984) (lf 127008023044291) (lf 59930565173291) (lf 3441023))) (node (node (node (lf 1695903) (lf 128657222615126) (lf 1695903) (lf 1695903)) (lf 11363464596172608782356) (lf 14765695172) (lf 1153061708313116862)) (node (lf 981871590655615122) (lf 68723839311931) (lf 9298167940976811278492) (lf 3277083)) (node (lf 55528894275619) (lf 141300197744825) (lf 59930430972003) (lf 3277149)) (node (lf 1053944579064430763) (lf 58829979607107) (lf 13429788191944845393964) (lf 138549740404776))) (node (node (node (lf 29139004465171) (lf 136354475212896) (lf 29139004465171) (lf 29139004465171)) (lf 105015642742935) (lf 122060220711062) (lf 141304224751841)) (node (lf 14832378013) (lf 103916399665309) (lf 123710025195735) (lf 3195179)) (node (lf 1026915284316102818) (lf 5570650179) (lf 57731273482279) (lf 3457387)) (node (lf 15906250925) (lf 14027432133) (lf 140203773452495) (lf 102266795671606))) (node (node (node (lf 47832446984211) (lf 138554169589866) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023593) (lf 14832853147) (lf 3350935)) (node (lf 14966595743) (lf 35738356211743) (lf 9371954918371161194654) (lf 3408183)) (node (lf 127005875314855) (lf 14295867589) (lf 66527500754985) (lf 3449251)) (node (lf 11879702695) (lf 16040730831) (lf 16712007864) (lf 123157785346106)))) (node (node (node (node (lf 2162697) (lf 119860995244116) (lf 2162697) (lf 2162697)) (lf 3557187619) (lf 6107586627) (lf 16980484317)) (node (lf 101165808402568) (lf 16711622825) (lf 121510733455565) (lf 3326223)) (node (lf 2885984291) (lf 140200551833759) (lf 1153045214430625952) (lf 3195211)) (node (lf 89464347826477860678582280) (lf 15638077639) (lf 13355938164705535475786) (lf 100066832859176))) (node (node (node (lf 1812111379) (lf 139652339056726) (lf 1812111379) (lf 1812111379)) (lf 103366442524836) (lf 120960574849172) (lf 70927023841345)) (node (lf 6241361947) (lf 68723570860077) (lf 53332690034775) (lf 3457315)) (node (lf 55528894341157) (lf 141300197728433) (lf 13134550210374361710628) (lf 3514795)) (node (lf 7315234859) (lf 1053962173398221003) (lf 1135037413930598572) (lf 105565196386356))) (node (node (node (lf 1243039678521843730) (lf 128658162139236) (lf 1243039678521843730) (lf 1243039678521843730)) (lf 855785096552431766) (lf 8120967255) (lf 1157564759124410592)) (node (lf 2214846491) (lf 139101174472877) (lf 123710025162959) (lf 3522861)) (node (lf 30239321546787) (lf 111063963566275) (lf 13208364209916567371814) (lf 3309935)) (node (lf 8707709976289488486564) (lf 15906611405) (lf 1144045712696787118) (lf 123157516910646))) (node (node (node (lf 10671546515) (lf 2080894) (lf 10671546515) (lf 10671546515)) (lf 136901614297269) (lf 1810525) (lf 3383707)) (node (lf 14966579351) (lf 69823216705591) (lf 1843297) (lf 3391803)) (node (lf 127005875364007) (lf 1026937276964839618) (lf 128108608659625) (lf 3187075)) (node (lf 12819226791) (lf 14966972615) (lf 2072811) (lf 1523770)))) (node (node (node (node (lf 147339658756124) (lf 128657088397396) (lf 147339658756124) (lf 147339658756124)) (lf 3959840803) (lf 5704933397) (lf 2089087)) (node (lf 50029859659795) (lf 33539064487979) (lf 139103322218709) (lf 3277077)) (node (lf 6644129827) (lf 9371806279240076607646) (lf 6778806307) (lf 3178833)) (node (lf 6789194545579406164104) (lf 127557309087940) (lf 68726792478821) (lf 117659019165736))) (node (node (node (lf 5570224147) (lf 1785946) (lf 5570224147) (lf 5570224147)) (lf 846777897163456660) (lf 6376054855) (lf 70926889590881)) (node (lf 6241361941) (lf 68723839311925) (lf 69825498701911) (lf 3211559)) (node (lf 125905424130211) (lf 7121298999747529801888) (lf 128108474179749) (lf 3391845)) (node (lf 7315234853) (lf 7315497035) (lf 61030076833839) (lf 123157382692916))) (node (node (node (lf 117108525670547) (lf 139653278580836) (lf 117108525670547) (lf 117108525670547)) (lf 31339772813353) (lf 51133398278171) (lf 1157564758855778496)) (node (lf 4228112411) (lf 9298023808194401697964) (lf 140202833862815) (lf 3309873)) (node (lf 10846928735012546469922) (lf 1459212463857246274) (lf 130857454854342) (lf 3391859)) (node (lf 4228259887) (lf 7449747535) (lf 203416228479026) (lf 1490998))) (node (node (lf 14429708439) (lf 12416639145) (lf 53332555816989) (lf 3293449)) (node (lf 53330676293661) (lf 69823216672799) (lf 6510321745) (lf 3277119)) (node (lf 1035927981531660455) (lf 1468229558850871362) (lf 16712016101) (lf 3416479)) (node (lf 26941189365801) (lf 53331750412365) (lf 2089179) (lf 116561118134336))))) (node (node (node (node (node (lf 548899) (lf 126456722931776) (lf 548899) (lf 548899)) (lf 106114751783081) (lf 5839167571) (lf 2072701)) (node (lf 10805764245) (lf 136902151184565) (lf 68725987057741) (lf 3293453)) (node (lf 123708011454623) (lf 106115691372703) (lf 141302345490641) (lf 3522881)) (node (lf 57727112241189) (lf 14430101703) (lf 1925227) (lf 3359103))) (node (node (node (lf 385055) (lf 119861129461846) (lf 385055) (lf 385055)) (lf 33538661834789) (lf 5704818709) (lf 1720445434923302974)) (node (lf 120407194837147) (lf 855787295844155546) (lf 139103053717661) (lf 3162395)) (node (lf 1351717) (lf 106115691421881) (lf 7181459491) (lf 3359067)) (node (lf 58827831861283) (lf 58829040083011) (lf 68726792429645) (lf 128654135607336))) (node (node (node (lf 10403111059) (lf 126458870415456) (lf 10403111059) (lf 10403111059)) (lf 11437260579116744491030) (lf 14899929286) (lf 141304358969569)) (node (lf 14832345243) (lf 95507501207548606221221916) (lf 69825364451359) (lf 3408169)) (node (lf 125905692598437) (lf 9445602263833815416992) (lf 129757741613220) (lf 3424615)) (node (lf 12684992683) (lf 14027432139) (lf 13503516619794991923246) (lf 136351522422836))) (node (node (node (lf 117110136348821) (lf 139653412798566) (lf 117110136348821) (lf 117110136348821)) (lf 35737953542185) (lf 12765561280206010400794) (lf 3227907)) (node (lf 10805829787) (lf 35738356244535) (lf 140202699579551) (lf 3473717)) (node (lf 127004935774371) (lf 15369543875) (lf 1908841) (lf 3375481)) (node (lf 7449468967) (lf 14027448523) (lf 17181909224) (lf 116560715481146)))) (node (node (node (node (lf 1597603) (lf 138551351017536) (lf 1597603) (lf 1597603)) (lf 105564995944616) (lf 6107619411) (lf 1711438235534327868)) (node (lf 12416458901) (lf 12953526441) (lf 105180088500219139439820828) (lf 3244303)) (node (lf 15101075617) (lf 105015911309471) (lf 1153045214564941984) (lf 3342661)) (node (lf 89464347826477860678582308) (lf 1035945575865442498) (lf 61030076801099) (lf 3506559))) (node (node (node (lf 1695919) (lf 1753174) (lf 1695919) (lf 1695919)) (lf 11363446580124630417428) (lf 14765695124) (lf 2105473)) (node (lf 2214830107) (lf 33539064504365) (lf 9298154428528259072156) (lf 3522847)) (node (lf 29140078370853) (lf 141300197744801) (lf 59930162520101) (lf 3318163)) (node (lf 1053944578930204834) (lf 12175328513094859710530) (lf 139104127590605) (lf 139649252048936))) (node (node (node (lf 46732801122323) (lf 138553498501216) (lf 46732801122323) (lf 46732801122323)) (lf 104465954168998) (lf 122060220711062) (lf 141304224751809)) (node (lf 12684861589) (lf 106115557138605) (lf 123710025195727) (lf 3244331)) (node (lf 1026919682631049378) (lf 6644392003) (lf 61029942616103) (lf 3309933)) (node (lf 12684992677) (lf 15906513101) (lf 1144045712696983758) (lf 105565330604086))) (node (node (node (lf 47832447049751) (lf 139653681234026) (lf 47832447049751) (lf 47832447049751)) (lf 106115288719541) (lf 14967070923) (lf 3449251)) (node (lf 10671579287) (lf 69823350956087) (lf 9371954918371161129118) (lf 3424567)) (node (lf 100617059360931) (lf 15369609413) (lf 66527500738601) (lf 3473785)) (node (lf 12819243183) (lf 13893198023) (lf 140754200363192) (lf 125356808634426)))) (node (node (node (node (lf 1384585) (lf 123159530176596) (lf 1384585) (lf 1384585)) (lf 3557187603) (lf 6107586579) (lf 141304224653533)) (node (lf 101165808386184) (lf 9150449853405433594024) (lf 139103053766869) (lf 3178773)) (node (lf 6644080675) (lf 9371810785588751548590) (lf 6913040483) (lf 3342667)) (node (lf 89464347826477860678565896) (lf 15637995657) (lf 13355938164705535475754) (lf 102265856147496))) (node (node (node (lf 3422724115) (lf 123159932829786) (lf 3422724115) (lf 3422724115)) (lf 103366442524820) (lf 1761367) (lf 70927023808609)) (node (lf 2214830101) (lf 68723570860061) (lf 53332690034767) (lf 3178789)) (node (lf 10773348923201055662114) (lf 141300197728417) (lf 13134568226422339960868) (lf 3309923)) (node (lf 3288703013) (lf 1679437) (lf 1067481769849749676) (lf 116560312827956))) (node (node (node (lf 10537312403) (lf 1867876) (lf 10537312403) (lf 10537312403)) (lf 104465886920854) (lf 8120967253) (lf 1157564759124410560)) (node (lf 4228128799) (lf 139101174472861) (lf 140202833862871) (lf 3178801)) (node (lf 56627600613411) (lf 1613893) (lf 13208337187768711561254) (lf 3342703)) (node (lf 1433647) (lf 8707854109071898132676) (lf 811091) (lf 125356540198966))) (node (node (node (lf 12282159251) (lf 138555109113976) (lf 12282159251) (lf 12282159251)) (lf 106115288719529) (lf 53332555817045) (lf 3178761)) (node (lf 14966841503) (lf 69823216705583) (lf 6510338141) (lf 3440955)) (node (lf 819750800968704162) (lf 1630279) (lf 16712016103) (lf 3219847)) (node (lf 16040452263) (lf 16040714439) (lf 2072795) (lf 136351925076026)))) (node (node (node (node (lf 1417373) (lf 1736788) (lf 1417373) (lf 1417373)) (lf 3959840787) (lf 51132995625029) (lf 70927023726655)) (node (lf 50031738740763) (lf 11584834534455804051498) (lf 123709890928797) (lf 3293461)) (node (lf 87650737709102135901454371) (lf 1581121) (lf 7181492323) (lf 3227987)) (node (lf 8560118005452542083208) (lf 114362498449544) (lf 59930565189709) (lf 119858042454056))) (node (node (node (lf 3422773267) (lf 136354072559706) (lf 3422773267) (lf 3422773267)) (lf 1499191) (lf 6376054807) (lf 70926889590849)) (node (lf 6241624093) (lf 68723839311917) (lf 69825498701903) (lf 3227943)) (node (lf 99517413499043) (lf 9445602264933595545776) (lf 130307497435301) (lf 3424613)) (node (lf 7315365933) (lf 6241755205) (lf 69826438324303) (lf 125356405981236))) (node (node (node (lf 117110136283283) (lf 128658296356966) (lf 117110136283283) (lf 117110136283283)) (lf 66524279136309) (lf 51133398212635) (lf 3162371)) (node (lf 6375596059) (lf 9298023808194401697948) (lf 122610245099727) (lf 3277107)) (node (lf 10847144907794660253730) (lf 1459221259950268482) (lf 130857454854310) (lf 3424627)) (node (lf 7449485359) (lf 7449731147) (lf 2039929) (lf 136351656640566))) (node (node (lf 14429905047) (lf 136901614297257) (lf 68725718605909) (lf 3178765)) (node (lf 1297071879269629980) (lf 96111964126363120197550110) (lf 6510321697) (lf 3350935)) (node (lf 1035927981531652258) (lf 1468229559387742274) (lf 136904835899561) (lf 3441021)) (node (lf 35737416622121) (lf 184723389923404) (lf 2089147) (lf 117660629778496))))) (node (node (node (node (node (lf 141841429446674) (lf 128655746220096) (lf 141841429446674) (lf 141841429446674)) (lf 106114751766697) (lf 6107603027) (lf 68726792364093)) (node (lf 10134659209) (lf 12416622761) (lf 68725987057693) (lf 3326221)) (node (lf 12953329821) (lf 140200686117047) (lf 141302345490593) (lf 3547567)) (node (lf 57727649128485) (lf 15503843527) (lf 61030211084331) (lf 3383707))) (node (node (node (lf 148439304618014) (lf 123159664394326) (lf 148439304618014) (lf 148439304618014)) (lf 31339638464533) (lf 12544200348022960848916) (lf 14093889002892771967038)) (node (lf 120407194820755) (lf 1548349) (lf 9298167940976811344076) (lf 3195163)) (node (lf 29139809902627) (lf 141300197744829) (lf 106993846205060452603936802) (lf 3391835)) (node (lf 10994736874783114616866) (lf 58829979623499) (lf 68726792429613) (lf 1376296))) (node (node (node (lf 84672462880915) (lf 128657893703776) (lf 84672462880915) (lf 84672462880915)) (lf 105015777091735) (lf 14899929238) (lf 141304358969537)) (node (lf 10805813397) (lf 106115557187765) (lf 69825364418591) (lf 3457321)) (node (lf 125906229469349) (lf 5033730115) (lf 1062977070777794724) (lf 3457383)) (node (lf 11879686309) (lf 13758980293) (lf 131407411994831) (lf 138550545711156))) (node (node (node (lf 954862087519248530) (lf 1917034) (lf 954862087519248530) (lf 954862087519248530)) (lf 66524816023605) (lf 12765570287405265141786) (lf 3260675)) (node (lf 10805829783) (lf 35738356244511) (lf 9371954918371161194702) (lf 3522869)) (node (lf 100617059377319) (lf 125907840311491) (lf 66527500755045) (lf 3408249)) (node (lf 7449600047) (lf 14027448519) (lf 140754200363192) (lf 117660227125306)))) (node (node (node (node (lf 13020446866) (lf 139650862661696) (lf 13020446866) (lf 13020446866)) (lf 3691421747) (lf 5839151171) (lf 1711436585126035516)) (node (lf 101165808402580) (lf 136902151184553) (lf 105181121531399715324264476) (lf 3260687)) (node (lf 1008911880453079196) (lf 140200551866551) (lf 9445746397716005126304) (lf 3211591)) (node (lf 89464347790445215167578120) (lf 14027382981) (lf 61030076801067) (lf 3539327))) (node (node (node (lf 13825851550) (lf 136353804124246) (lf 13825851550) (lf 13825851550)) (lf 11363464594523139899412) (lf 14295793812) (lf 70927023841401)) (node (lf 1946378261) (lf 33539064504349) (lf 9298167940976408625308) (lf 3178785)) (node (lf 55528357437477) (lf 106115557171361) (lf 13134568226422340206660) (lf 3342687)) (node (lf 3020251173) (lf 129206375243971) (lf 139104127590573) (lf 100067638165556))) (node (node (node (lf 46732801187861) (lf 139653010145376) (lf 46732801187861) (lf 46732801187861)) (lf 104465954168982) (lf 6510272597) (lf 141304224555201)) (node (lf 14832345237) (lf 106115557138589) (lf 140202833862875) (lf 3260715)) (node (lf 1026919682631073957) (lf 13356277955) (lf 61029808365607) (lf 3342701)) (node (lf 15906218149) (lf 14832738501) (lf 1144045712696983726) (lf 116560447045686))) (node (node (node (lf 1252030385236402194) (lf 2031736) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 101717107974313) (lf 14967070875) (lf 3482023)) (node (lf 12819095707) (lf 69823350956079) (lf 9371954918370892693662) (lf 3473719)) (node (lf 127005338427555) (lf 15369674949) (lf 136904835916005) (lf 3506553)) (node (lf 12819226795) (lf 14966972619) (lf 140754200363192) (lf 126456320278586)))) (node (node (node (node (lf 368669) (lf 125358553464916) (lf 368669) (lf 368669)) (lf 3959873587) (lf 102157552558725185994768402) (lf 141304224522429)) (node (lf 1269787) (lf 1531963) (lf 121510733455517) (lf 3195157)) (node (lf 3422871587) (lf 9371810785588751548574) (lf 7181475939) (lf 3457357)) (node (lf 128104447402149) (lf 15638077637) (lf 13355938164705535279146) (lf 105564391079976))) (node (node (node (lf 5570207763) (lf 126458467762266) (lf 5570207763) (lf 5570207763)) (lf 101167217803412) (lf 6376054867) (lf 70927023808577)) (node (lf 6241394717) (lf 35738221977645) (lf 69825498701915) (lf 3227941)) (node (lf 95119098552483) (lf 141300197695649) (lf 130307766132933) (lf 3342691)) (node (lf 7315267629) (lf 5436448843) (lf 1957999) (lf 117659824472116))) (node (node (node (lf 12147925139) (lf 136354743648356) (lf 12147925139) (lf 12147925139)) (lf 1515577) (lf 1794139) (lf 9482770506747171569856)) (node (lf 6375612447) (lf 139100905971885) (lf 123710025162911) (lf 3211569)) (node (lf 56628003282983) (lf 55531042021443) (lf 13208364209916567142438) (lf 3482023)) (node (lf 3288719403) (lf 1695823) (lf 811059) (lf 126456051843126))) (node (node (node (lf 14429642899) (lf 139654620758136) (lf 14429642899) (lf 14429642899)) (lf 12953526455) (lf 53332555817037) (lf 3211529)) (node (lf 8191210140627843104918) (lf 69823216705567) (lf 6510338129) (lf 3195197)) (node (lf 1035923583082487970) (lf 56630687883331) (lf 136904835915945) (lf 3375485)) (node (lf 16040583343) (lf 16040845519) (lf 2072763) (lf 138550948364346)))) (node (node (node (node (lf 1679517) (lf 136353669906516) (lf 1679517) (lf 1679517)) (lf 92484965266054652776169490) (lf 51132995624981) (lf 69826438225983)) (node (lf 50031738707987) (lf 11584834534455804051482) (lf 139103322218701) (lf 3211543)) (node (lf 11208532131) (lf 96718788228421268288241712) (lf 6913024067) (lf 3277139)) (node (lf 8560118009301034123400) (lf 127556637982856) (lf 59930565189677) (lf 123156577386536))) (node (node (node (lf 5570256915) (lf 138553095848026) (lf 5570256915) (lf 5570256915)) (lf 11437260579666835947558) (lf 5839052823) (lf 70926889394241)) (node (lf 10805813403) (lf 68723839311901) (lf 69825498701855) (lf 3309863)) (node (lf 125905692565667) (lf 9445602264933595545760) (lf 129757943210180) (lf 3457381)) (node (lf 90673421238059478307651620) (lf 7315497029) (lf 69826438324271) (lf 126455917625396))) (node (node (node (lf 12147990677) (lf 1884262) (lf 12147990677) (lf 12147990677)) (lf 35737953558569) (lf 52232909905947) (lf 3187075)) (node (lf 6375596055) (lf 9298023808194401632412) (lf 140202699612375) (lf 3375413)) (node (lf 10847144912193109418018) (lf 1459221260487139394) (lf 1071984270166769830) (lf 3473779)) (node (lf 4228243499) (lf 6375989319) (lf 8121032761) (lf 138550679928886))) (node (node (lf 118209782145171) (lf 16711622839) (lf 68725718605901) (lf 3195149)) (node (lf 1297089471455674396) (lf 106115691405495) (lf 106390194929471084095471648) (lf 3375425)) (node (lf 1384489) (lf 13893165251) (lf 15638241449) (lf 3473789)) (node (lf 35737416605737) (lf 14027448525) (lf 1925339) (lf 119859653066816))))))
set_option maxRecDepth 524288 in
private def p2458785 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4763ab811c8bb71d842ed46b38eba176a356c7590bb51a463af85da8a4f1cdc293468f8e6a149a20bc71f082d1a1e38e841687c71c641f143c38e2e0f0a10fc6dd043d06fe36981be823b1acc08e40e38d5a038a013c691004d1a0e347802680371a1c00d46818d02006a334c6830035001e33480068ccf199c00346658cca001a4ebc5650ad61e9c0a3836f0a851d0628a8740925b18dc49649d5852616ca4d1c277134525b62b4896c838715ec2f54121838604821d8c3c7076126ae0e0820a91830434289475b8ef61d6c460476993561da23a5c7570e9511361c4844c93a7005404a49cd851e16ca371c76b0dc51d263bd87488d1702fc19f467f93a216f4013868b0eea19fc4e685a30b42006a344c689004d274624389cf858618324e6c60b0c120b0c16084850035272e0f381e5047d272617d89c7897e18924e2c0bb04551a1600d872d0d09270e067850a8cc31984003470b8ec61c2a384c7750e110486090814c9383005404949bf88f218224dec4030a151c6e2dc862087fb0ff438d8026937716042f549b9896211122f6c015124516ce2c085ec8b6316c401085b2936f05ac12649b5842e0bcc14f49b39136188c4d8c2e90f9926be0b88254862f007c00e85b4862b0c5c0148314935b131c31247458e8a26ae3b5878b0c4522a645482289353129425180228943127c2508022934f0cc4193824c934b03d418c47418ace17843a0855493470c1403c824e934317ec30187f8933f1fc41558806933b097c10b82e5047d266e3ad85da9333084410787ca8d47145428b885c8d131dcc34443b186a20ec2037c02700de1a3c3a886a2932f084411449958b36182239ec76b0e79264e32385e892d714542b4896a932301f422349678a3a16e44b3498f8dda09024c6c55106ea11124c5c8cf0c4126264c08624930f2584310498591d617824c1c2bb0c19260646785e092ff0ba4311497d8a2e14c2346c68d004d1cc6399873092f70ac43064953824a254a4bcc277068525de14885e8929714544a54975924e18324b9c07d04fe024a4b8c20f045125be024896e852b018c14a496f86aa10ba4b6c131116d25ae098853292d31664297496782b2154a4b2c23f12c71e2c376c76b0dd925863c5895f8ed61d12339c5db0eb219cc36f8739045a1094299495d80fa09dc049495b80fa024a4acc131046122ae455853091c705c42b1470585d2238a338c6710e09255e2dc855092ab12ec310489191221cf24a9c273046525462dc8552929f0b94120494d8b36182a4a5c1590aa919863ba8660914b22940134949841e0902496c5b91259251e0a885528cfb099c10882a90451197e33e801a8cbb197c32e4945860e0d0a3a9c2bb0c7a18321d5c0270b8a1a4439687528347068c0d2846308c2026404f83ab074e228a16ec351078e0dca16dc2dd003a0b6a4a1c11f049208da46cc16b033d0b5616a88d8928309d412640a5814a11c249fc3cf06e524f62f885f510ee12dc41e4923851a043404946e78dce248c2f0493b82c2067249cc11f046524de0b58250926b0cd4119493389a624c61c2844a925f05442b1492d85da188a495c1510ab924a61b7842e924f23343bb492585da1892391c76b0e4523fe14585e88df70a2c2f542fd804e0bf434787510df51bde3ba86f687b30f6447f49238ce21dc2397c2c704651a4e397866b804e19ac349492185620a7a48fc5c10c412476107822c923709cc2f54919919a1ce248bc0f503e60c6248ac9110c19244e1b7853e91c30c1c470491191221b8a487c5150aa1243628a855492170bfc127490982d61572483c4bb0c4924161c4855a920707cc017490184e617a247fc3db0c4123f614285e88dc31dec37048fb8996111a39dc77b0e751bfe1b5842a8dd31ba43c386fe8cdb19b43b446a58ee61a92469c58111a523e631283e10c4523de01380a30d161a9e3ba86a691eb0dc401148f384e6093a363c2ab0c1919be33786c691e3176c36f87870eb123be2d7802291db1834475c7670ef31dec3bc48e98ca217923c2c8cd0dbd1b0e0c886c30f09239e44e86de91cb18d4471c4b70c492386136824e91bf135422348dd89c2113246dc6710dcd2366169802291af09bc12848d58c9a17a2390c77b0e41234e14485ea91a31cfc37248cf8eca23363c387848e831d043b248cb88f2183235ec7630d79179e13c85e691930a74378c6730de1231e13c85e8918b0e2422448c387121582388c7630e21230628e85da917f192426a8510915322a437048bd84e60942367c7510d9d22ee10882b1045122e631785e08e831e1c3a048b78a2a14c245ac6450bd122ce1668022915f0fd445748b18c5e188a457c1f7005d22b615d86330c151b0e3c386c291571cec454c77b0ecd1bbe37787478eae1d1a44ac895000d1cfe337873e914f056411f48a58d16198e00d86630cfd197632e80069147001c00d865d0ee619f2450c23f113f1d9444ec7870dd11c6e34487730e35226e179862291330aec30548978712111244ac0270cc21dd434548938d16009a448c66d0ef9223e03e8448911b05ac2b0488b80c610ba444c2670f99221e3e6826b0f2522161b7842a910722043e682670f5d220612e82610f6521fe43788550ace217a43ec82908a6210a43dc87b10fa2044229881490fb1154228882690f7207c417844f1095) (ReplayFast.packedGroup 6 0x101c4f549b18f3226c450dc4550f5127d603e808e93631e743cc8475080e288c25b8211086a0ba415486250f161e2437686b30dba1bcc14f829d08c2027c04e811b069a198434f85e900e2095c13f82410f25047608e8848931b12c44c4c069088d047608e87c292df0694383883f882a199241cc2e904d6262208ec11d107116ae2d5801b0e9d20e64ff8870823b04743d3479180fa231208ec873023a1cd43c88835896e20ea3c8c791106a15942f2886e906b1e4441a87890c4216e443789f110bd20d63c888550f0a20d412b825b0bd2202c3ee807d132211241f989a309d920d6098851704220d223dcc9f50fa11e463c885650ada15ac51488508f2309a410885e10ece215428b84b982620d2225ac977101d0d2639d86e10a6625bc116411d8e6a0d243c884b1096a213c426879f106a212c3dd85f304d2130c2628847112e047442244b58f2212c41a48735096a12dc3ce87b9107e20f413485f31072225c41b856b0b7214742f0876d0e8e263225ac79109620d2439a88770f5a21e442087c90be609a425a84b910da225c432811d8ad617843b3811d0ed9069629184130e0d04763a382110a3a1c1c20a84131362154c2dd868d0cca0694093811c9363055c0aa88948f231e44439498b931617823c8c3490e6a21c44d887910f8a17cc3e08a1b0f7e15ac2dc851d0c421e2c4af866d0aa217841ba888f13bd286e2b8808786de23141c4842f010e0e7a4d8ca1b06de26c250dca2714361e2c336895f0aca28c43d48a1714061f742dc851d0aa20dd44474a318aca1784517c2690f4d286e2a48a1a945b17cc4034a2b8cfa061c18f4a27944e28a410888610f46286c134878b0dc60dbc215842f135201242d7822d024a151a514c897118a24141fb80f309d9289e2b28a270f1619b42b888610f4609a42f04a278ae2286a512c277144301f412743d7855a04b411443498e6a21c41a48873107612dc42443498f8621cc10885e904ae17942b7856514361e2c3c4878f0dc6257c36e86710be620ac51085b9140e14743c3855106ea111422480f309da0f5c51282e9055208ac4cb829d053e0c7c08881d7064200dc1a480d3112928962f48a23142e27e414887cc944725dc3cb4a218f4a285c13f87d8943f10b421580490a6e08ac50ec2a70c31286e31089ff0b72217a50cc84f1066113c411482b8ade217a39ac735142220aa50bc75705e6096c0ac896313b928562b785e494270bcc4534a118af61792507c0a300a6283634c86a894170bcc1204a078a3a16e43838a058f1218824ffc5f310cd27a643b884f08a620ca415c82b105926c62a1853f0b5a073c01189a900c210ca415c86f08a6212239ac85513d21cd4426887508a620c239ac8270e6a20bc419879b0f6e09a42b689b1026208443b387650e761b8446685f304521894310882b055e0ab417b82f50a2e16f429888930b3a198a39ac735104e08444ff8a05140e21043ce883d026209a42b689b10ece1d942f9873b0dc2233441c85310452189431085bd0b3a167c1578a0985ee0bd44524a07940e114c3d44a0784221034356876510de26c613489b0940b27fc28b8453140717cc43449ff84221e7c41a884b081a09a44d885f30ece211c28b870693d3209c4f4882c93f71a5402949e993d220ea4fac8c70ffd27a620689f50f8e21e410889f913e21f7c4f4886293eb10344fa89f10f7e14544fc87c90f5e27ec10b89e493eb103410889ff0f5a27d43838789140327e44fd49ff90e608443c289f913f61e2c35989fd8a2a25dc4f8880493f70a5c4bb875e93f309fc2f449f7813e228a4fac5170be61e924f9c6990d0127c62ba85e493df084438349ed8fd61f9422787e693d71e144bb87fa86f714841bd406f85ea01ba350c6a10d1927a628a89e78eae2796383878893c71ac407e478585d21c743c2862493c3278413582670f2127863cb82690f65277e4ef826304d21eba4efc79104ba1e4a38ec2a90e39209e4ef89e1106a130441349e1896e12ec41249df909e20cc2598840927b24f442549dd842e08fa4edc84b08f220f24ecc3e907e60e824d8c5e110fa15b43cf84530f3526ae03282cf0469266e3ec859b0fa925560f881f5024505be0b7856292a31f743fa875710ed1e1e28e89508ebf1e1c3af494b85d20bcc3e647878c4a1d5c4d847738ee61dee436859b10b51dd63ab87da8ee721b43ae885a8ed71a8c3b1c59b0a5d1d86436885b101e0aac4a6475f8fc624943e5475d8a2e14ba3acc8670b3621523abc2f30c4913ae42d87ad10ca252c3f044e789d600ac2734751885e033c215473780fe093a393c0090e4d1cd63dd87b708a61f12399c13111751cb613f87d48e4f0174392c237046a07340a5471f8aea17aa38ec21104ca04c411446e9842e0b9412f8159047e1ba418f4719825e22da38bc63112a91bf60f489aa80371bf400d46c18dfa1b02013c72d004d001e39680068cf71cb433d469d8e5a1a72341c7510d0519a63a886688ccf1d4433346d98ea21b62343c7630d0d19963b186648d6f1d8c35b46a18ec61a8234cc7630d3119e63b186788e271dd438946cb8eea1b2a34bc7750d2d1b263b986c88d731dcc35c46b38ed61aca383c77b13351bce3bd87268dbb1dec37946ad8f0e1ab2369c7870e4906fe38381be81c71c1c07143e38e660f8a1e1c7570785)) (q (ReplayFast.packedGroup 6 0x12fc10882b112f6182c24283fb0cc61a14449874d07fa188c3c587890dc61b7451f829e87fb084415885bf03c20a742d486f50dc61cca1fdc21111910f664f9805280070bcc17480030f261e5c1ec83e3918e1ea21ecc2f30f260ba417183c38f2e09dc1d2c45314421e6a001c6cf013a000c12b85e9013a1b3c001826910dd0df6096822e869712c425d8991105d000e51a8002832b0bd417b8211056212f430f868d11261994331872d074a168429185928233162c0d3404b8f9e264440840038562084408c877d0dc608ac0248997024e049439983a70f021cc43bb88cd0de21dfc3a582f505e60bdc22b819500060064243804b016a02bc150834b06bf13fc1ec83fc869719b445c856508a612c425e861f004e1a343688665034e148c359834b0b2616641af87db132220a41b7854686bf1f3c4c8887a832b207c0c5c92910ad00de03e809080070ac43be86e3132e049c399821104560e9c3c087310eee2334378877f05ea0bdc001848509ea28fc331865f0c420a8444986c90b7a069a001c2e905ea0bdc00186630d62224c07e84bd07b213fa001c2e905ea0bdc10882b10006188401b83fb0b7a13fc39689e2806f1a0c449869b0e5a014c01b80330d66163c150400385ea0bdc10882b1097a13dc341866b11261a6c386872d00a61684001803700660d7c35982a10b220f0a08cc2f505ee0844158897b13a2182c239848502321b8c3368997074e08ac39981270cc61a1433480490e1e1a6c27a84fb032a014c00180370d66062c4494195885a207a0c5c8b908a615ac1be868f0cfe162431083e30f19046608c878b0e2e16dc25d843512f6121423982b10c16274417482f505ee21ec229888510ae04c439985a70dca198c33786770dae224c0098203123e06540c588610aca24aa20bc997074e049c45141198f161bd44bd84850562182c4e882f505ee115c108841709ea188433f8119054206cc34286d10e9a069c2d4811b11e21cca08cc62105d20bd417982f704220ac451f86e50dbe19bc35686bb025a169c0db8119014600040018679123e1a3c293867b0d82057c51e4679804e1a3434786790a9e28f208cc6a90d5619e435e8683123e28f408c815e8d77198c34286690d761b5c449874d0d56247c05182030b520004098852b02be063251fc211074e08ac33480330d56028a20bc78b0dea25ec24282b10c16274417a82f7042213d4310867f147e0a840d986850cd21b440d38001000a105a51fc2f505e60bdc01f80a30d521aac33c86bd0d0e1a0c3348005123e04b41d381b702be1b943378a3d8026062a367c6cf10e5280e1348265096a21da367c09d14061b3c424401784221df43bb86e30d661bc414f829d0236163c0d38017025a028c026822e947708441588a0111f21e2c3c486e30ef21b7447383a712f60a7c2448a370d4a197a500c21105621a0c34486ab140225ec30584890916197c464c3a70366232436f4a0184221df43bb86e30de228dc14f46cf84220ac4241897b0eee1bc4466829f053a188c312890703c212c425f8a010f4e1df422b82b10d9e096c13289770f9a26443fe46cf83c21b8c1088997074e08ac51b812708361aac35986cf1473163c0d34a1b809e08ba500c4bd097e12c450d848312f61df4371841908ae0ac443d845511261a9c51b825b140128de10888e7045601340514a03813a280c51ac97713f2252a501ca0314361e7a501c2f505e60bdc20c845714061f4c4258269146a22e443d856b0f22211251ac26904220ac43b387650ef21b8436e897b0c160ea44cb88e704560f04093804d083e197c34086650d5a1a9436485230146069c1504a0385d20bcc17184550fba202c13b8a029467146c28c8660908f16e442340ad815a28c634486af01fd289e35080df0481288e204840b0cc101be17b806e931b1bac3c48241131a189250bc80f05ca1f82503c6ad0e7214c2501c419144221ea0f2c1dd03ca0632350c24113961a840384a0193221f724fec6a90d56199436789eb9362069a27cc4f9064126c620489518a461aca47bc2a901f20c8236cc03301461aac36c820091cf0844157804f04551cd611580af053d1cb635386cb034e0a8401980a2810f17842b2856d0ad6114c42c8863010e20c2373c1310ada1b9c4cb46cd826214d2210c78b0dc608ac024842c813b02741ebc5f510e104760f088f6813b1f0c4248873023a1cd44d8827901390ea613483a784220f5a13cc455103906fe11685d5084214ca04ec871013a20d40df41fb91ce1c720dfc62505d20b8c14b8a0112a22894405409d8f121bcc3c5821104f2207c41e840708ea12dc359846308c2026404f809d14060d343c486f30f1e068c29283a707521624330865d0cbe224c156812d03f606fa13cc83504f220ea23bc4090816197213cc9eb04f211dc34ec5e50bd227e414889fd142e1f3223bc78f0ce21e2437986dd0f161b8c10882e90552099414f899704560a7418f8099013e049c09681fd034e1b44366869d0d0a014c23b840708c21acc1a6866484f31cb410885e50bd209e42038a07052227f6401856f100909e640b87fb0ade09e440c8a170f9d1cb63c786710f16257c37686e304220ba41548265063e265c0c381810f0e08fc2f285e910561cb24f5c78513d608444fe87890e0e101c2f9881a93d71e2410885170e0e) (q (ReplayFast.packedGroup 6 0x6264c887da8307021c08e82b107ae1e2c3c486e312be1de44bd89d10c1611cc2428211052210b402482ad045608bc3428189030604c43a688550b521e1c41585ea87af0a4431282e30eae1f6c1eb8a2110590f5e2f585650c4a0bd417b841904221c7c0e1885f10aa247c098851501b21a2438483d70efa1cf4359896d0a66103c1adc5a506b50f5e158897b13a2182c24285a70cbd0df62b785ea823b1e9c043800306fa047443841a384fe17aa08ec64d023a084440e883b10121a3c25b840708ea0ba415487890dba1bcc14e81a313fd047622b811d0f161e243c786dd0ce21b8c108881d10120ba4154826511ee0c7c1158997053e0a741d381fd0066049c4fe8a36823b115c108881d10120ba415482650c4a241c31188f9096220b44c887db131a1b8436e88e702390df61eb88710832021c001864d06fa1e2c3c4878f0dc619c436e82111076202417482a904ca0c8418f822b132e0a7c14e83a701f607f4019812700a61a54364865d034a069a1bec00306fa021a347c83b0e0a2022273c2e90c490df627388350c490ab610882ad06f9195e153822a89cf0ba43268808810f021c00186050ca5021e424808704f221ba043c08710dd11ee23d84e6888321a428b8856810f021c3d384410f1619b413485e108a615ac416885f0aca28a22a3c2a91455021e220878b0cda17d43d5887504d2021a220c4411091139e04c8462888321bc22087570006139c32b87df04ee1d5c3ef862505c6114c510883089cf11042a386210c4a0ba417187570fb617d42738a2104ee1e4440285b91459187e0b985628a8f11042a386248b1b05b4126454788a60f8a220c441127a21d2220c4bb096211043d5883104d2264444b87df10c60bcc2b581590bc2227c4ee4441896e11042fa879c888312c413484410bc215ac2fa8827112e20da220c4b104221d9444e85f5104e264444b87d1142620da157c211055d0f8e17983c38fb62644416411d842208ac14f829d009a037408e42af855e27121d2c3c10cc50dee36581a6869b01f4224834b86060c141f9802e83170acc30581b30539036617b82f5112502762d3871880df085c50540038f8621cc001809d01b2095c037879f0f3a0edc17182f30f26151c3cf8257074901be06c8003013a096c134806f06960edc0c5883c80df0364134825b00de0d2e3e989f9109501be06c82570bd201ba0c5c9f90fa101be06c825704b609a404e800306960bd417b82e3042220f44ed87dd12f61df43bb87230da623343108a21105e1034359846108c60f741a6809f11261a3403786610e220dec22040d98006027406c879f0f3a0edc17182f305d21e4c3cb83e307861e7a06cc8490006027406c83b71075036617982e901b2062c46d878312f611e43dc418b81b20ba40c584b70e661a720c5c2e905e61ee206cc2f301b20844158858d08f225ec3be86e30cda08ac39980490c3e062a065c0cb0129187e45c84530ad624a43ea88290f2221422c6c83d05d21ffc17987d105c6114c512882481b3084415880d9076e204c241897b0eee1bc4466829d0c46189447c81e1097e28021dbc479096e25ec0cac9270c49036606c881d05d20bd417b82110562120c4bd877d0eee1e0437186d3119a1cc44cb88e7074e08ac3998127032a12dc203862108c21acc1ee858d069a0edc1d6801b0e290ede1db84ff01fa1a2435744b584fe070a0cac04d090625ec3bb86f10efe1d2c17481950d39036606c8813103e11e425b897b0efa1ddc33688cd1172188443d85650ad616dc482881881b30bd417b82110562120c4bd84550efa1ddc41e86e30da6233425b8407132e08ac31084610d66049c02683dd069a2252001c0030f5a280c36780030f5a213c22b8211013a0ac425a85230c3e21dc34786df11b622743788783053e0a744bd860b0366121433486ab01b209044fc87e081b3036401c80a28d1f208c30f88770a460844158822b0d1e1df43bb86ed0de20a7c019805313f21a543f086a504820364051468f8562084411580490d1e25ea2c9c2110b251a3e239842c896b1b3c001809d0f5a187c43b89f90fc20b9425a461f9046084415886e710b6187c15886e710b6149c41140038006212233fc211056225ec30583c107f619e405980bb053e19ee11586e30de919e624686778cd21caa30fc77d0dc6164e11580491251149e4bd842188e62212001c6cf08ae027400184210a4e095c2a3825713c2277c229879b13222884270859189ba1626181802e8a8f17a43d4452784220ac429185270c4a1e2c3c486e30ef21b744cb822b12f60a7c14e81af022600cc24286810d0a19a435b86d10d5604d4051894d004a069a293c52304220ac425f84bd0a4e1df43bb86e30de22334115829f053a188c019811c88430844158881d0842095c12d8269069618943c587890dc61b7414f829d0ef20844158897b13a2182c2398485036617a43408699110a215c098822f0066014a1a5c5e906961f72210c81d08ae084415885230a8e0844158897b08e6149c210862487fb0ff4291c2110562148a2a3c77d0eee1b8c37888cd04560a7c3128033097e283a293c4f512f5148e4e8877d0eee1b8c378873489f7115c10882b109f618943c587890dc61bb43bc86dd048225ec14f80d9090a28fa27dc457042212ec1fe881109ef1de44c643fd897a) (ReplayFast.packedGroup 6 0x146428d865c8de3194447e40e7812a0244073810e8dd30d641ab88a28dcf1ab43bb46d78c7212ec3af46cf826625f2365c28b0d83018c11a46bb86ee0de444a42d985ae0b6401146af869e0e3234ec7430aa51a6e09887ac8d33051c2a046918e7a1b8c298867f8bae08a22d6c5ad0a5d164e16085a70c15163e28d82130e0d161e139824c89fb198c27e453985061cba293c64712ed13f61ef80e1112513ee12081e3048513de216842f01a223d222cc9ab11650f5629c853b07a9108e2b685e0882f130c48f43fb84d21b9a1f1c5ff076211c21e1c4c30c410e9e3b385e08237012c3d34115822606bc0d340fd822a04d2025c11b010e012c07e41e1816619e20c4c6510a11012e21183e300960f0c158821103121df43bb86e30de2233445d822b074e0a7414f862311f2049c02680dd03c21a3401386650da227aa0c4c2b1042225ec305848909160fec34286630e9a06242d487330dbe1bc4466829d053e188c47c80dd03c2224a0c4c21103121b8c4d8822b009a105a0c4c6f50f160622025c3c3103a0ac410884f300961df43bb86e30de2233445d822b074e0a7414f862311f2049c024803301ba078434680270cca1a4c368883b034e117c4a8404b903a0ac44bd804b0cfd108e158821109e60f8c312878b0f121de436e897b0c16062c14e829f08460f0e132825b0785108e05983c10d0a1d3434086e30562084439988bb045616a409380330b1619944b789b10cf10f8e17982e907871f6c404837b8ca2231a0ffc33f03d606160e4820881fb046c043818501f9062614e85870c45061643782690562084427981ff030a1b7c46d86f1119a1e0c14e829f0c4625ec0f080dd08b228ec33f418590de07fc13482b10dce2154258821104560124494881d08a220b40c482690562084411481850562114413482110456013431188f906f625ec3be86ed144d0dee13482110562108c11541ff84d20ac43738855096207fc46d8771117215ac42f84fb09f907fe174880905e61f6c13482b1042208ac02481ff103a04341bd82d388a220b20ffc26904220ac4115804905e612c4349883b09820f0a07ec4f7023603f4043411d813e026402940fd90de09a4169882d03fe20741f186df11b623343c187710c4a1d5c310897b1172122c244856b01fa04721f1c2690562084445d822b009204341bd87db05e61d5c0c2c78b0dda19b44ee818511710dee13b89f485a70f8c0ffc26905621b9c42a81ff11b61e0c29341ff84d20ac4373859310a9046e08d87a683fb0434286411b85a6021c34c869110e2202413282a905d208442fa883b098613140fe86df0dc21bc44668701053a0a7c311831f08be07840ff86ad1126163c08d837a83fb192c2f282650552084438e8997045621540938a150d3a217c40e8407009a27e43ed86e902b207f44ee88930dd6198428f87068d27124421644c98d26132234cc2d3010e1a6434d88708d3b126c50f469b8c96202417482a904ca1e1431288550f161e3c371895f0ce2265c18f8187030217942b7885f0f0e27fa34cc2d3010e1a46328897685a70b4c3d3468f89ae19ae269802e8b5b1cfc3484191826206422a3c5ad11dd13fe086895c85a7021c16984ff09ef21bc2a3880905d220e4312878b0f1e1b8c27b42d3810e19ac1694683893610b233dc6890cea004a335c4b110de21c4134866b105a19ec3b385e10ad6225c42f467b84221cec33d881d0be6219c2fa844510760e24203875b10bd19ee24d85230856225c42a835512d6217a335c4c109090f8e228881c85a70f8c043886f10e209a416986250f161bb433685e10aca15ac2b6885f10aa19ac40e8451105a0e242b0815113ba1e443ed466b89360dbc48985af886616b42d785c580c2008a169c2e305e61f6c0868277067e0b4c16a84a10806144a242c5f510750f8e043848507c613fa2a3c26904ca202a291c49b110913fe10884f310de202413482e9055213fc2f087670eca1dc437086dd119a19c4115829f053a23e43118321016a03740f08a3089ff21bc134880905521b9c42a82e9096208442b2856b10be13ec4168905071216dc225862300d201f43c5898f0fb513ee2608451107613ec40e44fd912e20b227bc67109ed13ee2488884890b1214312878b0f1e1b8c336867110e2193c43782690bc209a427bc86f0a8e2022242c2e910120f8e3278870876f13f419042f5890e0ad430641838566182a08ec2f505ee19ac5048755056617142d1860a810f021c3e141198ae2244a043c8730007000c424404f82360462025c21108e61164216829f009219ea00bc6e30455000e3d3811d010e000c0c1804f076e0ac41f184bf097a012c241897b0eee233431182110eee1bc414e81e1053e1df437180270d06224c36886ab002e102c51180a3024e286a025c3e3097612c41db88130096096c29184fa87c718943c4877907c511d62bd8540855b24444bd404f8c0a1964156804e87b72444115404f8522013a07ec5c10fb620b43c8885e809f0f8c3c087310eee233410882b10efa1b8c1eb881d01fa013c117813107f903f6310821105621b8c17482f707fa04c4117804d08361acc51986b101b203f41ed84fe87fb070c42a43e392f60f5e241881c8307047430280030cb204740c182ad097612dc2588211105a0f0c12d84f707f90ab625d84b107c5)))) (q (q (ReplayFast.packedGroup 6 0x50c11d4a8d8ae615724fbc09913ed2a2e0f9817489cb1394271802e951315c41e94a8780fa09dc1294a858db608022e5c2050335157e2e5855e8357081c0d54589860a16222e3c5c90b8e00ba459c6b70d011e0613789b68e6b071c10446b5893a10b22dfc8eb0d8d0f5611b82350e4a0f540c0453d829214f42a2454f83d6082229cc5bf0e6913fe13b890a874b017c11a41978bc2114422a82571052210c0cb87a104c609ac3ea8803059f287c03e8a21134606de4998902832f095c00a8197100609843ea895b143e01f40818167126600ba0cbc0151246043403d89d300be065c1028207005e008c1c284d308020e741e7850a832f00544918077021a274c02f81b709fe1f54034861b033605440cb833b058e09143f641b7828604e4011800f08060e041b0839c832f0054491807b09fe240c0f9838508020c6c1d081970a71060616788b282bb10ac216836b0b89045e15d8117063e08a40da818102ba1ad409a41118c660bb42a7851f0221035615d86330e061df43c58781064222b44c181b701aa02dc1d24a838b0209f42f5479f82c6003a088c2bb04b2083c311878b0f121e3c37186ed0ef219c411f8241130622640da822b022202ec1e0879e950305ac4f940f782060c4c03c80f6930f16e44c3878691e304e411945958e3a1454478429b8f161e243a486b30536165214ac233052a08e253fc79b04d61ff2497c1bd125d29f62f088cf12fd29ee12b823713bd29e602c842c8f471e8c3d0856b10a11e8e2b3856d0f4529de42c856d0f5529d60de86f8914315ac0ac88a10bc1157e1c3855e94e714542b3852e92b709ec4ad44a78a06129a24bc4970926008a538c2370272003a537c0c90d8129b6143832300c610bc0848237085a0f3c0a1802294c7018c531492b8a2e24aa0a6c1cd029929ae13d8a2094d30fcc1fb88e294cf051c34c854307a214f2532c87305da2022531c6c1046e1164530c1cd01a20b7a52fc1d1039e08ea457c2510ac222bc2ae4a5d90de18ec4244a5b8c7a202224ec499093a008a313c62712c2276a34bc6970d3d23be477887487a70dbc442853f0a861d441e981cf0045230e2bc88c294b301fc12a413b8276255251fc0ed147d295e23e860894ab16e43e04a53802a244a35cc0f514951ad635c86b48e2f043428840dd88ca118406e8716848b0bcc10b824494a3059c4a04a4f92fe249c49e4a4d82ca0672525c4cd005d292649e8a47924e139a522c8cd0da61894310846103ce0f741d547638a2e1d8a3d7c7b1042e1eba4a7c259129d290e373860894831fb40988794947f01140544a3d80ee019c04a4a3b821e031c00a8090946f0e3451ac39f07420f2c1b948af81e222ba519c015034122de0fa802e8ed7020422346d7842e22da025c17f00951b3e18e86d68237186c08d40038442000a2e7c5850ed517362cf86ce8953173401685ce894f129c00f84a88097186c02548358c6e20d208dc2210235000e30d80028e0b09a438249578a3a255a04ec56901391c463198982836709d4388404f8366013a518c39f07ce0e8a516c26d060e0932515c2f313b9289e14581c292e309644b84a2388f21b1a50fc07d04e2094250dc57d1405284e0318287046d283e158860a9417051c140823294070a4c2f54a0184b604c436688d1132d064e33a8013032527fe031823893fb1df430549f58012019a191c28700c6274a100c3210646076c1004243841e090a4f9c307128127ae2e188b103c6276a4bac9750c45278e2b2891a93b714542a949cb8b36145c4a68531054e049411949c5823e052a4d8c26b08451d1617685150ad205643a28552931f18e425b8924931b02dc190497d919e22e24b7c20f045525b615f896b891618324a8c5c3116124f6155860a911b15cc446492f836e0c7a0ccc2550332093a495c59b0a61199e20689e501ad087e333821e92270254049804101052446031842c920f14cc2eb822c8d5f0e8435783a291f70aac3e548f78f961fe44b387f083b309440ec824e8a7b08dc11980cd0a7923d611982cb85920b2c011483f846e08cc2a08543019a0f4429ec1d10045104e209883e817f11c430180e5017e02a2218c619086214f411c44f989f213d430644f98f0619c427c40d58c4623e406a81dd112523be473880d0c6e21e2473c62f0c7a203a464c01b0e9e16a233fc52d0cfd22de179889b047e16dc49748ab841e096411f48a9818602a2451c25d041e22a42f0489f846a08e4144814a8e3322dc38c8129114520f613a82ff136d20e60958213045920de040824e855b0ab445d4835898220e2415c64b0bc9209e2628624904b16e4311481385e2229206bc4c10c49035606a80d70c49082e0f6820a8fa309dc03e890a8f7301f447d41d983e605da082c1050a15045e0f181d88223045c088822883b3076418f42198432102c383479f8062228a15bc47d0c1906d615b8229036a0c7a3cec4830ea51e361ef85508f0b0aec176820f04b21e2c3c786e30dda19c4114823f03021e0615d8633063d1d562bb85ea8d3b056434e474b82ea158a39ac5bd0d111cbe1ee846681bf0bec12080df0c491cb62d286cd0e470ef4304471780660282192c237064a08e237cc6690df20b12173c2e711ed1c5617b89c68e23059c18182528e1f0be44e586228e1b0bb411f47058ada04c445585e08deb) (ReplayFast.packedGroup 6 0x6ac2ba84a8835711bc2fd80ef06320c6c25485590af2214c1288045017e06aa429c3e304da2baa2f1c5fb03120b7417183550aca11c407a831b0632178c2ba8a19005d178e07a8aad005d0f8e19585e28183010c06041ab808a030404a418983e607dc1cb839105c617ec2fa856307c606ac18181890c5a2bd42f485e38652144a0c4c3550aca0624258858115f106261cb839106aa15942c0844515f2062425d41ab8bea17ec57d85fb062a0e440f981f70ac61a8c2fa839705ba0b8c1aa85650ec216042f184b10c4a1e243bc88710356214457382a712a521463ac860a8bc711c43bd85090a16178c05f804504a11dee32c890114011d862fa85fb134221e4407877b0ee6137e448893c87c717d41c881f303ee158c2fd81ed072e0b8c1aa85650b060e641f183ed1582137c092819b04ae0cac19485e10a261d9442888cd15da26e431244df8d460b8c5608add15c62ba440e84cb0ec10f8e0f981f70ac6160c35185f50bf607b41718565062a23bc42984df09620f8a429c56511de09bc46b819b024a137c03e8ae289bf111426f48518bf62a6a414c82108a220c23b9c77310f11d8622a88428b8b02fc2854439803e008416f410b8c06042a1f1c87103571d6443986250f161e2439e87790a5e182c40182bb0f79042e0d583e3005e07bc481810b0a76048a1f6c86f10e218bc43943e381ea03bc1f1410b8bfe17ec0f781f300520fb40d5800906aa15941d88b010b8a048c092810b087218b42f4897704fe0c5221cc87309621a8c1718ae482170fb401481f303de048c00481ab076217141b5839707220e6458085fb06aa042a0aec73d0a65042e2b285f502ba18b44778583153a04dc289810b00450576216812509621a8c01482e302ba13bc3b086250f161cf44af85330fda2144429882912ae10e4359806304221ef23b0c02905c6216c2998ae10ec2095c181810d12250576171812509621a8c2248aff0c4a1e2c39e853302ba01f409b8af295ff0b8c42d85330ec20c0c0318afe8b8b17142384b0183ee0e440b74aff8bea268443b87e110f21f2415888a287db180c1f64afd89622be457dcab310e12be6351887315e618943c5873d0a5e2bde3ac887095eb2ad44384af38f42214442987d5104a2bc64b0896695df217c412886689bf21ec32a850887db06ac26f853b07da17fc1d84aed89761892575ca9d0c4f021c3fa87e508aa1faa26fc1ab072200341aa837305ba29a400f83ed0042002405484710bfe137c3134ae78d460b8c480862d10e62b96312878b0e7a2b92313c4b1005e07dc17185650bea05bc573831515d616040a788fd0ca2189a575c02f02de1a8c092856515d6160c09c8ae315da216442d862f10ad2bb629987390f86266456886ac95c71a8c5608ae915c52bae35181250aca132c54e8ac110aa2ba625885330e72233431285bb8b76208a573c1f702de17d4258812505c615941818ae7029e160444788ef0d4617d457187610a652b06560887695cf1a8c25881250aca04e42c189010c5a1d84572c53310a91d862fa87390e7e23343bf862513421d8443c4ae3902e20a442d845115812b8639c873f119a1db431285e110ed137e00480a908e200bc0fb8629099e137c0b78ae1029e160443d4ae1827223fc2c143ed87da29a607a80ef08e10fb6017890303de048a0d5c60307da17ec1cc839106de0dac2ff802b005a0c6c0d583188b8b030421641ab805a00ac004842d018229a42168ae10356160c1bd88c70c5a28020d5c16304ea06ac09b85c495c32b4c032813d004529a64718a6907e211c2060c0c101512b7e2be8ac8959b0dec564c87115732ad4500c0870fe506ae09181ab0335261e55c8877159a21e2490c21112410fbe43387f310aa21c43d387db0b360ac450043ed959214ec4c383ed07de2b6e23a8ada95bb111443d832d8a120cb42854adb888a2b6640e8ad785a621ba56ac0910126031c0334ad1903a10144164987959214ec23a8ad09037206c4c3881895a32b242fd8aad15a12b4e0c0826d04652b462b885ff09520e441cb83f8959f0e442224acd8c76213a564c603005a00ac006800905c60d542b2837305ba007c05485fb06360c645648575143317ec2ff85f5118e11c4351862d0ca212c426e88710eb22864312878b0f121cf43bc8acb8a5e1824554caa9102d2b26301802b05ba00240068373003e02a45568470958f277c2f04ac590d2215c3b1887495732b1455c8874958b18bc31a884c95870a0c36048ef91ce23ba560c86910ae218443a88251232173a55fc8b1157b214c2dc885095372a6c4114abb9062114c4264ab98c62212a478c28911e1189e439885f10ce21c43d3885510921f6c2dc81590c62189a25dc873105a12ec4244ab790e6217c4c388668d471a8c429851d10a12ad6439863110912ace4398ab18c662022556c4dd15592abe4388759153a21cc4168849097621cc43388550a2e189448c852e955b133443d4aab89062122552caa510392aa62418842954f0a1c1194aa5905a113c4244aa390de2a8622a8848953f083c4504a9d94ba21c254dc455109d16ee22a8451109e132c419455382ae16ec2a94a9987960f3c2894a97840a0c0c1a148e791ce202c3198876952b008c0c083a4949b04e45264a93879e060210ec21d0d592a464458063085a0f3c4d482d9151f)) (q (ReplayFast.packedGroup 6 0x52e01083ed15ee0d542b2814b0e4a08e412b82a70872235c43d8acf096221c4237860b0efa1cf43b1877295db003c054816f15d700bc23884dd10f52ba63f182ed0f952b9e2688abe930f261c0434ae585620a82571c44915bb01040074adb80ea003a4ccc0c104711ebe4cc87ae958f003c0b6802e8b7716ec43b489191222b063fa885710d221d43ee859b0eae24643ae489190da24444ef486d88de178443687670e761d8a39bc4dd09c21cdc2c6c02f0b1a003a436c7f705e61f7a3b1c1f905e61d8a42dc85b10da21e43b9889113292afe1cb850893371fdc431886b0fbe16e444d47638ec61fb20fcc1f90fa91d8e3b187f083f31f644cd875c835b2b3c43d417986e60b740108471017e0fe40728009005e05e40d681f894831fb43f88a410a2e14ca444c4710a1603944444abd8fda0ba44014abb8fe20ba440347c782621f1a55ac491127d01163018044955f217c2dc886683a707bc0f681d2909b114442b477f8a5e1cfc3bf8871132a219a31dc63b109a21d4320880c8c7718ec405863f109518ee31d863d10012286477805b0f6f11443db883281df098c4504045808a11a40774aad90e6212452dc639101106560ca8872895f132c4d084ae8d73060435c49a1819e034411c40ef93420dbc07749a181de14ec1c88ada91ef060411948ef8fca208c08d87b491031f0c4bd87f290fb296c437432590de296c438431584e208da077c5ff008a11a40774175830208d2077c5fb008a05d424b8495085212441e7847305c60d542b280ef06c616042ba8af5064a0c5414281810e4e08ee477823a862b0c5432c890086570cac426863910190cae319863110010c9604387f10fda1fdc2cd8a7881df0cac02283cf072205d42fd8445092a125c214849105c60d542b2898706c628643f98579010e21f40c08881063603c40778325008e23be09e800e9103268411a487d86320c5401580f101de174c471877b808e003a195c17506c601140ba8491072217ec2228497092a0d5443e85810ef60c5419588fd15910cae18a81ed03de0c9c19581d3159204f4393800e8ef72bd4181877a90fb0b8c2b28aae90c32bdc44086090efa16b639e852f10a90ca654e8af710de21f4297873f0efe182455d430595ee21820bac5f502e90656404863710dd05d6022847305c60d542b285fb02ea03d40ca802f155a13342ba8af510e22bdc53c419588e615940ca857510e21a8c57b82e314f22acc55a830309961fcc42a8ad10fb6085c2d6419590e212c423982e315ee0fb4304819510e505d61aa804505ba0e441cb893f0bf611cc2b288ef02ea15d41944175888a17ec23988f7001a0b8c2b28af707da182453c877d0eee15e439e88cd0ee6189431185b707f2158c017817501d20c1432a8511097523be022839106aa0e5c2fd84730aca07dc0f9856311de0ca64388af705c629e43168ab3156a144419485e894f31a8c304877d0eee1cf446687730a5e2af431148ef8722111447788f7904220c4228887491df01140fb839103e6158c35183550bf611cc171856515ee0fb43048ac10efa1ddc39e88cd0ee614bc55f48618ef2182443840458bfe011240fc2cb04711e163ed87a710121e143e1418984c21782022c6030bea06241b7804488eb0fb45004045831215ec02243e395ea21cc312878b0f12257c3bc8849078e0f5e43587df10c6259c3d543c787ae1832196cac510e5042e563805a808b17ec1e3804505c60cb4258810b07da15943e188730c4a1e2c336886f0bc209743ed410b8216062402285fb078e0cb423a831b005a14ec1cb836d103e060427783e30465207e29d839106ca003c224804106491ae614182328b231fbc47b8794878f06242bd8045060611d41e385910d7221ea1e3c045065b2b3c43d839706590b6e569826d078e08dc060847080b71fd443b811b0f8901162fa84750bf60c6408581ed03de062429d804506d20dc4007842d00ba016c16d81d3004501160c4857b00891ede3f3811b0f6d011602284b108ea17ec18c81f303ee0624171856511de218453c83910ac62b7440f86250f1619b42f0857f13c129e643085fb008a21c423a831903e60c5453c807d04a129e6265831505c6159412b827b10de23bc53c80870f8617843f1866d01a921862fd810b062a062429d8271046e015c4304a6988a220ca022c4750bf60c6401683b108e217d4060842d0089254e155880888eb00ac1d88a68808b17ec18a81890a76042c1718319005a07dc0f983b108e2025c430804504a2111c1c8856308ea095c2b2827111de2b7440f85e10ece1d9433686dd119a188c52a895315c203543fb4ae184220aa414f486186ca003a40fc81f0fea21a441788610f8a0844202851d13ca209256ec8231066114443b4ac58f86046c3f94a79810e1fe252ac807104a20120aec15d0f1506260c4810b06c629e40074a4194821ec250cc6a315ea2b044f48aed0f161cf443887590a5e21f24d0caf504da28024a9ca550f7d235e1368724911311c4060842c9103202431f884889bf1d6443387f310aa202426f892a87df0fbc3e1474b850e08d20c4c603031115de2bb874a90a71e2431245e38bc61f7412c880a8bc72204444446f95c21dcc312878b0cda178456241ab90e621bc31a8848831317d40c4839707220b742fd85e301de11bc1cc802f07f2) (q (ReplayFast.packedGroup 6 0x2442076c5fb003e16040768ac9003e16341cb893f02f207e632888c082f303b400f85810b7503b600f858d0aea16041b9893f0bf601142b2817906aa21cc57a83b50042083416d85ff15ee1a8c2358aaf03f2214430480ed155202f4159852f0e7223343ba8623109212f450441f98efa1ddc39e895f119a07e444d859085b72bd416e88f30b0e029c0a889c505b612c42ff8ab6841b2bd432c89010bfe1a8c439846b103a11d44304179803e16342ba858107220e5c2fd80450aca1bc457d835506e610e44398021041a17fc254846b02f212c457e814f033105e649f81790a1510e601082730b0e1bc44e28439046517164b188aa8b7f26cc3c586ed00de1f6a14dc29b0f1116ee2fd85b995f60cb22d6c28511ed16362bd801e895f207423acaab10e1007e2fa801e85371de426f401f8bf60fb400f40a5948e1b1a00fc86f0bf6029400f83cf08e614ec2b2839106de15fc14d8475088a132c5004475895e2b3a14dc8290536156423a86b9076111d62df84748ab31f9422887e688eb178413584748a6b05644ce44f980f200ba26fc7f30d8e202223ac79b08a21e62052c5f5014911b6273880888d70f5c4b0899a83bf206422a88448213189455d85b901c9029605285ff0bf6007c0ef81088493092431143c784ba1f0a19bc10d0a15042e1f68ac482130fb429d85650ae215fc4398aaf10de042408582e5066e2b3c258898b04ae08cc4ef42e589962b3a085c1090aca0fb42bf886f10e2195423682e50216233c1e342e58212195423683ed0ae20dbc439853b0aca2b3c258846b0ebe095c3c482330ef20b92236c4cb157d04261f6857f10e60db429d81090d722b120d4c89b0fb504262b883ed06de15fc1b683970a76159432a887b157e144c439846b158a095c0848023046e21cc1f684b1158a21ec2668057005e003c0d4812302a22b5c40d41df8bfe17ec00f804503be15942b88acf0e6e095c235c4b107da21cc557898b10dd0ec63fe84510ff5094e3f8811b0f81077e2fd80a5003e14ec022839706de15fc1b6825315a6077a129c65510f6142428984cd03be0c54042827100ae2b1c12941df87da22820bdca170ff103b63fb87eb09061f92072c7ef05d22012052c5ff0bf6007c022836f0149029e07980a6814b15fc05240a781da11c2052c47500560ec4014853b072e15c41b6817b08d6077c329833708da11c405280a701ca008c00783410382048a23ac9a308d511b6270887a88d719541c88ae710f6138422243c793c2021c3f587b10ff21f2c3f183c705760bb427c43f185d21fca1eac1c905c10f1e3af8872866f0fb41b7857f06da060431341df89a204120d3c2a1053e077c0d340c381861a2a197c2550fe50ca61cb850a85cb2a741538871078e212212ac80905ca1f6a00fc5f5003d09263ed82f30fe5007e2ff801e83e3139c3f941c58eca233443981998fb61d5c3f941378fb61f0c12e822a808304dc091401f808a0d542b2801f0bf60fb40208473156a216c1c885790d462abc19483050f1226e431040418bf60fb457b83550aca01042bc86a3065e12c44398aaf0c4216b43c54197828608ca023c4cb0889010602385fb06aa0e442bc836b085a010422284e109ba2b8c017816100c2008c09b81a9024501062b28a1913d21fcc17982e910121f6c0cc894100821e7a0a7c9190ec5017650787ba808f17ec2bc86a307da2bdc1aa856500860cbc25884cb103a21cc55786210f161cf4416852f1099010e551881c803f01142fd801f072e0e442c183550aca010c55a869300ba158c0a788890962011c044c25501120932023c3ed008d01761f6858306aa159419784b109a213340178173008f2244439404388ea007c1b583970b06010c55a869300ca017401180470ab2053c44484cd0ba607c4007813d0245053e1f883b0808f0e5c1c8800f0ee604f42368abf0a16195419b89348087007c02184691221010e00f83ed0722160c1aa8565159e27a44888429092e11ac43780430b6e1564023872504ae12ec4c54047827a048c0e2823880870fb443789e90ac6010c393804704ae0924575404387da21bc4f4800f008604f453d8aea8087238c007401f86e600841f6801f0086053c0cb88a085371edc477419787222b3c22484e109ba00bc4aa814b80ee003a021c01f0b6e0b7449f83ed15ee052c02184b1099621c440e88730c421e243bc882d10a2101422887f510ae21a428b829a80870e5c55f84710a16171432a83370012010c1ea414b8b06007c2ac85b706e60e440d683f70ba600a40f884ef0892065c00480410295065e1aa84b1103a21c41f68af70aca003c091812509be16ec56086210f161cf4376866d0a6a065a26fc58d04da137a00fc93f07da0e442c183550aca158c00f8475065e12c426884cd005e21cc0b9805b13be21b2197c397157e142c0868654803f0dcc01085830722158c4e282dd127e0e5c00f832f00ae1dce007816f0b8a11be2688a4a865f08dc11c843906620cbc289401f8722160c237801f00122b8c43d401f8722158c1b9801f05ba24fc1f6839906aa1594007817102de1dcc51f84b101e603ac270809313d221bc12b886c947f0b741f6839906aa159423880bf159e28fc04989e910de095c575c4bb10d91dce0608aea88df160c1c88373003e0b7449f814b00122bb443d84e1159d) (ReplayFast.packedGroup 6 0x5842e540c98a2a0fb4085886f0192079415e858c83cb14542b281e50bc20af4172882d087610dc2a8874308d21de438387c3044613f62ff885085cb0b9405441e58a2a1c62064c3ed10de15940f282db0bc2189c12b87b90fb609743e182bd0192188216dc765119a17fc21c41e587da21bc2b281e50bc2189c12b87b90fb609743e182bd05b603263c4855901910b6e3018248857b17fc55741e587da21bc2b284fd019317fc43340b784ba252201bc3ed021621bc2c180b70192215442f88710aca202442480370f86099c2f087670eda1d9433681e50ef21a2c3a388cd01aa247c15e89d113d6204a01bc56505b617840c4845304ae1f6c4168063002a00da16dc5150b21032602180b78caa0fb4085886f0b06032416d84b108d2217c42a841909e605fc2b2845710e220243e182670bc2262c3b387710cda17042e187790d1619c406a82bd016d0b6e2488abf0151032643780c90996189a064c81d10de0b6c16940c7818e032411a42db8c06195416d85090726111216dc3ed10de1dd43bf878905b51dfe2b284730ef21ee426f880d03121f7a3bac3ed10de1d9446682db8f7217fc55782da808b297c022421d88ee087432e477384221ab20dfc73b0dc206fc38347638502050c0cd47618552099c18f475d8fd608443dd458d8c421e2c39e858c8ea71ec427387b28e331d9c39d858d8b1a02a205bc2bb0ea60bc433c8027016e2a120c1c5a70305173e146810d068905e64e881788433166c28a89670e861cec3bc82190b9e0d644ca835709161c62393c77d01aa15de177857686f317041bc85508e471f443d841e58ece1db43b287790d161d1c46682bd13d61c8a0f1c4551001076e0f288b103b6078c0c642bd8b4e0af43054723897a12fc4498663090e0afc30646d582ae170c4ed46cd878214ba35cc7710ce21d9c3bc82bf131a1832345c7790e7616943918a728b5b0b0c4b545918ece1cec445858d8aca0d544b480448aef25b4409456f86ea01a4225435986b2169429744fd8ece1db43b2873b0ef21d1c466892b0b9e26544a6895713d620940dc83bd017a13f22acc73b0ef2272a29bc1311255042e43985f507da042c43741a98702003a085c57f07de17d430185ff021614dc2b281a904da14ec1b386030bfe15940d4881d0c4e11543dc88488a7b217c3c388668a77008429e45378bea180c2ff83ef0a6e14ec0a385450b322abc43887f3149e202229dc5ff155e17d4301856510e21fcc40487a712fe09ac4be45378afe17d4301810a85b726cc16d44718a3e15420d4c7f303521784237c7db04c61e9a0d4caaf0eca23340d4446b8562084414e4469892224421f7c53700890f8e186830b005d0f5e1c0835286cf125c21543058a120cd4285425385062a52106c149103d06b634486d5040502a6248842a814f098c54f401f808a15d40548603003e0d3c222868a808b17d42fd80a9014e08340228acf0b0211cc1aa85650c0617fc0d682530c5a231c47e83ee84a711cc0d6885b060a1e2421c84bb0de22b120d6caf70d4621cc57d8aaf060a1e24311877f157901160d6820d014e0e5c16e8391015211cc02283550aca17ec2ff8603159e21bc2c183ed09522bdc414855910b60fe43048a790efa0ba439e880904a61d8a1a8c94b02f50b6e3f887f90fde1f8c49687ca84a729444d1802e841b180c1b2858c83f30b6c3e141ad8c060d8c00f414f8a3a1552060c7a710be1f6c0ac8ab6817f2a8440e40a988d2029e0228253001600341a881ad0bfe17d40a784710c0617ec1b180bf014e16042ba8acf09522b2425d80a900520f5a053c34f06a2002c29d856f0afa2b7c25487270052029c46e84bb07ad02a605480c11152007444f414f8bf6180c25882530bfe06b41a7804506aa1594237802d00520d8c0fc8af509de08342c08575089221cc03e8af908d6053c21c420d8aca14ec2b7857d06ce2b7c2d6820d04e62882106c87315ea11ac0cc878b12be16444a5895307c507e61aa85650af616042ba81f90c5a2bec37888c707dd07e635184b10aca08340fc86cd10be2abc21c878b0d72257c4a38586841b194446386f115ee0834439446f896211bc2bb83630b020f5e57a800d07ae15d40bb8587140115de1fb85d287af0d3c006857710e60d542b284390f161e2439e895f0ef20f5c1b28af70d462b2a35ccaf70f161cf442a86b90eba1f02366c0ed15f91ae63ae86cd0f490cae316897686530cac43c884f0c7e203a0d6c2530d7206b40058351017f02fc1944737821621ca0d6c36303591c9e45489988d73094c35c836300851ae6265868b86c62b62084c1090c4118d631a8877101618e442546358d1618dc31a88008d17213c320880e8ca703b4312462785a620722ddc88704c2098c3cb4475889e207221ccaaf0c410dce011836b10f50b6e15d880885671f1c3d5429b900a0bb43eb42538c06007a11dc7d510060bb4579417993d62292076ca650fb5007e2fa81790bf6007c2c08ac904a603b41b5801f0b02163414281810e4e0acc214823b092d094e00f85810bf605e456485fb02f2007c15984730cb22404438829b04a612ec14dcaf510e60a6c3af42b3922203b2129c4b1159d08360cc82530f161cf4520875d02361ef20b9c173049907e62ff876082f3007c2c68ab5072e07e42fd801f0b0216e4076858d156a))))) (q (q (q (ReplayFast.packedGroup 6 0x7ec2588aad033210963c586ed0b9509f630185f50cb209f448085b884fb17d432c827c80ff01f413f85eb00fe0e54224410b884a22f203fc10b00fa09fc03f8ad4884b240c479427d84fa16ca205c7db0f86102612c8948880b259431143db87b618321f7c2cb11ea08d40a4805f00450dde2a2801f0a8107561bb84708223083c12c811103a90a262c08a02848b0dd41cd41d5841e0bb412c83ee831f15ec2f7401383f61344266837b099e00bc009885e80db0d140f6833e802707542fa828510e620b43ed881d10e2194418e89cd0bde1594202821710aa1e9c28a81590e0e1ab421d86c50dd61d0c39c85c1048a155404e806d00d61a240d686bb0cea04a4009818e83c31fcc3e182890bea217c20481e103f6133c28e85d50bfe201c435857b092d07860f0840984e6070a0f0c1fb09620784267881d105a101457d818b0fb50a262fa81fb099e12c40f0887115f611b43c4877910120aac27e41e183f6133c439418b842e279a072c1a1033a07ac0be404f8d162a9414487f3009e217c28a88550af623a2027c5f50bae133c26684d109e612c422b81e1081200bc432880510c6075407280a50b7e18cc312848909161e243bc86dd031611ac34286d1009d102626784d115f621cc08d89d50a0e12fc25a829314a50446088870c85131fcc2fa868b154a21c426784b105122074108882d080a1ab436f8739056223a42b2857b0b021e9c42a81310a6610941174289842213cc22b81e1051220cc3fe8831014a0ba415486330912122c273878b0f121b8c35987790dba102c204841f03160a74117868102261992144cafb080a0a220f0c2110ff6208c41082a90c66029417485bf09ce0f043c487790dba0782144c873051211b234ec64313f11a6610381450431040e081850c8d1707ec43745778c6615da03fc00900fd179e317868a8bcb0a1c54845e38c661c9a2edc61b0ca5029631980a48b7f18cc52445918ace27aa025c221009516362b486d48aa714742a942cf84e20b3a2c3c2970d9d042e138810a8afb081c3b1453b84222b9207bc4db01ed14d613a8a96872713544c84351852e0d42181c30314a10d9e11085e284330a3451941fb8bea02a40fd82190bf623a42f285eb088e18b412b806906ce09cc2ff8873155e16fc3f94367815217ac2f2862d0bf60d9c13e832c86cf07ec10c844700d202a42f2862d0bd623a42fd85ff04ae1ebc43987f3155e0e4c4d987c30f160d9c3ed439392961f3452a896300dd051e194814703420674102817c8653050441f41fb83f62a9405488e883f721c4054853512361fcc40480a903f60ca429a83930bfe2b4424bcafb10be21cc557897f149e1e2c2cc87db042e1a6424b45358a6a16e40548a028a6b0e4c19444978dda1acc28e858c865302a437d89ed0bf60ca40548a03010d07ee0fd8870872702a4147c6450bc907ee10c80a911d21fcc1478219088e01a405481fb0c8a14d443988090fb609541c986fb0f850e4e10b825907250a3e42a87f310be086424b86510152179c28a8219092e194405485ef04ae0a1414787af15a21f0c2ed88db0e661e9a24bc8550fe6217c05481a30152280c24b45358bd609f413985b883c3062c0f0829e843317ec10c44978a2a14d210cc21909260a2c14985b889270a141478ac887df1acc06a439381aa0d9e376894e802f005c06a428993de1e2210cc0a90bd507ee05485e4832f1e9c3f9885f10aa1f0c40481fb0b2102a62fa80a880ff01fc0ec40a990be00dc2bd85fb006e08640cb8581159202a400f85ff0b6108662fd821884930ac43074219806e16040cb80370b7208643288249088a0e4c38b4249851215942ff82488513065c2dc803706f60862124c69d10e5086656481978bf615941b38037032e15f410c83ef01522bd42ff8248832f17ec01b853b051208642ff85b1003e02a421585e90926125c0cb86588a7717ec10c83670aca17fc2d8801f01522bd4124c873155e09221b3c219006e09cc2c383ef0a760d9a2c3c037043217ec2ff85b1003e02a42b2887115ea161c42a424990ce1e9c3ed8af10491086601b857b04311a7655787f310ce147421d421990e217ec42a80370b0200dc2b285ff0e321bc434e8afb04311c662ff856515ea1c6410cc86710e620743d382190fb51c662ff80370aca161a34ec0370aca240431685878b0e21ca21dc7a70fb610ec34e45358f4e1f6c21d88090dd614d22c3c2730b0e219a366c11f001d161e2ac87430f121e1c412815105c6161a22cc1251255065e22c81968cab096c3e245cb8fe6217c2c8c8090fb614d43d3458d90ba201c3ec85350f490ef61de86cc8aa3099c40444dd90120aa43e1428181d203c40494175850205d225fc51510a910ee568843b0fb512f6103833a88d31fcc49e88088877085c3834437851a0d0a01bc5fb006d0b6e4f78a04806f17d401b410b9322287c51084dd09c2240a01bc03710e5032652f8496806f042c42a80c910de00dc0bc40459222018c4458045092d05e64248453105900de064803707da042c4378583057a21243e1885f10e2159400a817905b6178412e87db132201f44ae80eb09ba06cc0174179896212f425f89910fb609742f087670eda1d943bc868b0e8e23342c9817885cb079440e42bd817e0796445891115262b0a064c10b10aa217c064887082c3) (ReplayFast.packedGroup 6 0x12644de4161888603cc0c740e9850a063c0798448818f0a2c4b98a2101d2031a09dc88d071605ac2b9807f0b66296400789af027610ea0abc8ed0bc1055634889fc828f23344924143919a263a09cc7cd11f61f7a097c17b06a22ba2094c80d08fa1fea080c42b0722223a07cc16713e50396304860d077602c453a40e3924a0bb41fa878a813b03b4205880881370524011403d82d6230a00bc2bb002d0036144809b007a219c13f84f3013a002400684750d9627e403182370d9a269c2fc8658813b14a413f872500c611d204dc8ff010711d436580630c2e0b6403bc36b086500f601e807385121e9a01ec03d11fe18b413f873b0bd6159428b80830a6200f447f862d0ef209fc39d85eb0aca272c43886430c9a1bcc03b8517024a04bc1198073076a0b6201ec09b10e61a7443884790a52161457b8517044208f420684b305121e9c4f1840913f2217c31689bf14861df43bb873d0da614c4297809d08c2118c09483b9068e27dc01e821e81371e242c284b309e6186c0718af50135038e07182d1158611d2071c58514b6038a03bc40d096601da071c4b30f12026e2048438810714a42c28af70b3a167c20684b30a2e1bcc47f864d0c8601cc03bc47b0bee1fca039c80904e6161432f8681081221cc2598439155e2adc42f878b0f1e05440aa815712be0934128837903aa0b8c03486890cca03e404d80e2808701cc2838015051a024402b892300c6010c03b810101ca2a940d4844a80ef010c039893100ee0dfc00a8579070e0e841ff80230286081c10c4077805a01cc2838101051a005403b85811506275419a833911e2122a03bc073002a0a340488063124621ea021c073002a0a340488063124601dc4ec8581008501de039850702020054146809100ae248c03b80e50352005403985070202248c04140e5827205840174083889201de27485fb09dd01ce0ba8077028e03940078381088a01cc0418581006e05d41bf814700ee039400783810be20b4403d807d002a05f401784ed040a193c2e7417d805a0fa40be839d0afa0d840114147828e074c0ba807b00ee0dfc03e828d002a0b74184820503e6066c2be81390046003c1b083af07ad0c26300831a85bb0c24017838506e5074e0a380830b0201cc0ba857f03ca01ec03b828d002a16c40e9800f064604e41cb839105ba05840178373103a21bc25483f909a62a821b9c4e30889074e1bf817500fa01cc0418581006e0054006838106e60e741b081810046050c2be81d302f90dfe146805f020f041c4e94373872e0d4c1e283e50765051e041858102ea079403d8077051a00540a3832307020e741b9840300850dce146837313a6041c35d4373851a017c04287168647003c09c8161005e0e141ce83ff11ed051e0ba807b00fa01dc039828d002a051c0428107064600bc35d8361001e04e40b04323805a29c4006836102fa15f4011414782ea0794041857f0722160403d828d002a274c02f871706c22b7409c8161005e20744378aa109a6051a0bac32300c610bc48883cf02e90c8e041858115b1051e201839d127e142a072c13905a22a9a041c073051a0054041802b00f601e40808147064603940068a3681cb0a34041810113a6017c191807b00e601e400a802b0d5e03940a1802308062a92041c073051a005404189d30d9e043408388d3070600bc1c2837f07ce17341d1800900ea03940a1837287071b3c039828d002a081410c819f0272059c1c680770351020e039828d002a018c02b805f010a0f2c56e8383073e0dfc1c0802f0106081423843cb801a04e4194893b005e17341c28a3487072b741b081810046081c3864073851a00542bc816900e600bc1c386cf0742015c1f58909120a020a039c579051a0054526807301e2040400789d30706017c1d0839f07961c5e0c084bd004505a60b48205033d1c3636a819f0676092c0be46d5805a00a4102819f12060cea367c28d002a274c1d0839f020e0f2c35dc181151e008a1c6c17d005a00a41c645cd801e020c09c816303390e361c6800b01050ef64db816b115d089639d892b025617343bc8517132a25341de822505861c1c34084130cf114461f583f70a211a2e032828b14de025233ac407108117be37680d483130bb43b48188815b034c05645d78b42168c34045bf901209843ed4437820210da08bc1171155014650680508b73028c08982a0878f0f1c3ed45b382d62a322adc86f0ab621521fdc2a907f50d0628b8772867b0d04046833c8ac31e8c2f0455f82d6157a2adc56d0f4d15561b388830f89150e2a887c28a0f0a344e04497892e21c219ac331066a244a268c5d9053d133e1438a6680bb01743f5427d82d22a32064c2bb04f9007e488806305160324145888b003e17aa266ca11032d12fe3f989dd0fb51026145871e818f031c08743f58dda1022142c3f307ee156a0fdc2910e3d07d60fb85d283c315842ad81f50ba5063e2b088b70ab501fe2ae83f50ac1013e14588b4802701fc00984cb0c0607ea009c07f0bba180c02781e10f861944142818f0025124e10789e487b71894493860a8027004c3f941cf8a86073c29f427d841e09641ed407f8bf62a9430181fb096209f42ff85f515ea124c4dd85eb0aca01fc06044978fe60ac43e1448b82fa067a238c167033d10ee040802e84fb21cc144827d0c06)) (q (ReplayFast.packedGroup 6 0x21cc3e18043001a1f6c22b806b10be070c2f485eb0de2215431685651092145425b83cb008a18043f940458316101c172400d80120a4403584b510aa149c02287c313f20a241bd8849001a20b403e8a1f144207641938938808b12d442a806b10be2a0c3d385690442002414888d510e221cc022882d0982013c55c8af505fe09340a88601156d013e1bd8008808b0a4446a807d12162b32004c2890011004623c8848801300442fe87a700d6217c02287db02b2202412f800910e603b40278075144e1f0a03ac5ef1155013e0228009156621cc3d3806b10be1f6c404801110aa1d143008aae808b00443d38009096a01143e185fd10aa04c44048265057601ac42f856915660552022c4b510aa09fc00880090c0a01ac48d8075105a011441d804f001a2122027c06b001218140088075105a09fc48d8045107623fc31687a710be12d442a8569009e21cc260838b0f1215641ef407584fe01f419c830f07c624cc1ce4011802221cc2fd883b00ea09fc25a885501061f0c45a8849001a20b403e817d018d020e3d387f3002221cc03a8083096a215413f85fb10760024404806b10be09940cd8131081a101c156882d103a11cc08085ea810718b44fc407580d601d431688ff099901d6035801110e601d4424804f051e15ec0cb407580d6172c3758779002221cc2fd883b0012202451187f28023002440487f3055601ac5588075105a020c2e5801112c6161a041c0090fe62ac408d87c3051601ac48d80831076011602280128107002430284b50fe62ac408d87c3123601d4416828b10121304052847308fa207403182df08660e64345407580121fcc558811b0f860a2c30d88090556181403586fb073a13cc008807d143e093c49981d902da2694085844b072a0a02008c7f310120ba43d3885f0fb6172c10b825f02b2101437586ed0b82170c36e8703053e02b41904009901201ac4388075105a0a243d380090f8623fc37d85f70c5a190c32587f3071a21cc42487db042e097c08784b1096e02a441d400990e2020c32588490c8621cc3168075105a0a243d3880904ca088403585f5107612dc08b820f0fb601f413f84b50012032c127825115aa17ac42a82e302a200442b281310d86189208bc8710106192c424864310e601ac2fa883b096e18b403a882d05121e9c404826510be043c03e827f096a032c12785eb10aa207417185650a2a04c40df8852821f21cc42f87db01da194c4b188a6819701f413f888f021e0e542f540838512088403589f914220f5c0cb407590e201d43e188ff0c96020c42440758442032c4fc8a830c5a190c1ec4009801201d40ec40cb886a032c110806b022e27542fb8196822f1f6c107806b10be10d406588550a2a18b4321887301da199c24240cb901201ac42f857b1422286c25a80cb105618b43d387db01da21cc25d81590b8a1892035c1c1105a27c40fd811710e2192c424844f103a1c7c1fa827f0fb601ac42a811906de18542d74117852627c408b81fb0c5a21cc0e0882d0aea10240d18ac501da1e1430180d71075043e127809301220a04030810e80d7070408b89f104aa21c432584bb1092202414987a704ca04c43168873105a083c5328147057217d441d898f0cce038c3c585190a3601ac371865d13f608b20a3c13112e2051c36f425590120a4c3d38265026227c4316811710e6088456281c1105a0aec301883b098209543ed87851249095629481a30aca05560aa86010eb1049e2068517024d045e08b85f110e1049e1078131140d045e08b81c1105a17ec41d840d024e1f6c2938809142a17e442a88ff10ce1f0c28b82bb041e1ab436f897102620fda093c9f9022f17f432188710c8e20243f985fb1076191442484790c5a15241fa821113061df43c186e30dda19c41fc885506fa286c12b827f0f4e0ab43ed8255024e045a1fcc5fb1076190c43886471012191442484790c5a1fcc1fa89830efa1b8c38e83f785261e9a1fac4090f850f9e2fe87f2838315d40e043e5922a08a21efc60110cd0f6643985f715890f5e2fb887081cf018c07343d5908a211c42741c1838224121e5c83b096e03021e2c49f05a90ee62098680854b19d441141c18aea0e2444b83f702c1025e3bc86f30c1a118c1538097054902ae19d83b5003a07041528603134613fc03a80aa876b153c12643b38942144a1d7c4c109cd0e8632786188197190c508405f80be032a1cfc4d9073d082619f834503da08221cfc4db005d0e7632c85e8871b09fc5108a1f122e031a18cc493124900ae015802d06310a4e14987548717180421c42df862a08d4392813d05bd041626b8104870b111426981618892058422240e981d21112142c571031f0a140c7438381e6244a03fc55d00fe174a1bfc82308fa21021b9c1590e81030e19f834301860f521a8c1c104110ce61388a20866b18ec2f886348647018c341431b9222222c1e78a62840b259c3778204862704ac0008839045202e41ec430986220c4c2af802e85bb15fc2674273802a264403e895b01d628ea0f3c62103ce189210fc9d50f4d031e37d80c700fa0e54225421989121684304420584c6056451541d5923e17041ef855683a704ac2098706835311941dd8608833708442ca401785da0964107801682fb09fc4fc8629049d05ee300886a8243048437e819a82eb) (q (ReplayFast.packedGroup 6 0xa0c3608181093201da025c2690c5e108a01fc0810b8d00962e385628037000c13483a6800f008c24e86fe8007006c439801b00121de401f88e7000605fc00385ad0049000e02587790562002400d803f11ce1834370822113c2000c12a82a0800f012c3bc82b10012006c01f88e70c1a283c2cc81330dba1b84108829702fe009424380b3055e120414f853b04ae0d9c13387ff05c6044c3fd880114421ff400382ad157900963bc8009003600fc4738a0f056218341e0813303761b74108866901fa1aac383804f05ee030c01280010b71013e3bc82b10c1a04cc36e846b1242044c22d802480971de4004801b007e239c50782b10c1a0f0409981bb0dba084440582e908d6248408980b30d0a19a432f874d0e56012c383845b08ee00940bf82c2809706ec296858b0b5100fe004804b10dd00960998779141e06ec158860d07821a1436886810d6e19a435586dd042204d44a681a7007e028c01280db03a5012e3bc862f141e0ac430683c102661b8410882210096030c41d804f109209cc20c85ad04fa03f41138707026e1ee45684273909220ec3028009052e006c11087370ef2283c158860d078204cc0dd85990dba1b84108881d0cf202ec05981370a7609cc089800710aa0ab61568692800f06ec36e8779129a14b40d387070da210442078006809f18bc02580c310761de450782b10c1a0f0409981bb04220b5c4e8868101fa1c1c027852909f9013e35b81bb026a0004002804f0d0d0a86157827d842204cc3bc82b10c1a283c1e080fd0e0e06ec27986e10456107c061867884ab18bc02540c382661de450781bb056218341e080c304a904ce15886e1132e0024437867d101208441178779003618141f6860d08e60a5c11087370092095c21684af021a274a061c779056218342408a0f07821b74108830f0265006e0048779056218142fd80c3064a006c0d741d3822a11aa0d7c83b056e207200dc6e10ef20c24061860500120c9407b8551056218341578a0f078222ec0dd801b0e9e1a0427984190cf2202418881d30b5104ce07e870681ef002443740c3801221bc00f83090c92181411082970266095c134825d0f4e1f6c183810d0322030c19f8535040e03dc170839f005e0764068c0d107d6143a099c5fb05621de441d83090c921d2436e86e1042222ec11582e50c1e11fc24083150d020ea409981af0f4e215414e82a105c6116c22e875b0b2e217c2db827d03b10c562fd883b08fa207402482110dba0c3c383851712522152172c2b10bf620ec3708211045601242c286050b422bdc1728707080e24a440e43118ef20ac4507860d0902175c1e086dd05620844172830f0e0d0b9629285a305c90c260048a5d06110b9636e81a50b160b92187c45b0826044c29d430985621de417888cb10910bc62fd883a85cb27dc15041d38dc20ac410882670cfa19fc0e940fd837622cc07e42df8bf21d6216bc4830c6225ea161c7790e221b741748921016622b41e086330422000c38384f308b61232156c049045e04941bb40fd8a5a03f2155c48102ad0076010801d09590a4e33183bb077e0a4606e8426851f2614304428b8556055a032c619086201942a3421b84361ab2144c17309f2093a142c2ed01ad0a06201836d074508de031823683d707ac19d402d805a00a4278427f86121e02139c1b3105909962bc88d8836701f410f8991036619aa0e4c30704ee04340c8833f03920ed2035c2d100d608ca12fc1a30d1214e41e14237846e052427b8234847326a416b89a9029208e44d48149094a151c214854484b70e24462807b050a111212ac4810d010936239891081cf0a1c073422d85e2271a10fc4d70ed5086613886c08123016404842058902273a0fdc49d03f907b6269889683b30e7c31541c38c9225120e0c91f0b821e320dfc25d041e037a0d1c4c505e218920cdc2bb056d065e2588896808f0e24023410f8256043c2c74191821a25e20c5ca1f1322059c347417d89ae01ec226415592da086432f85770a72188a0a3c5e70b2222920a2c2f11359046e1778622823309ec1394117842a0134116410f8baa17640df410b87120e1203ac2750779019e12c807480ab15ac102400f80aa003a02cc059001d015e02b800e8017002c0334101867201f418884e5088d032e3ad8866818f1784056c56b0f4d02a62fc83ec814b11f440e406b868a01ac19f40838baa182420e852e80e700742a381450afe1502035c1ed0e69013e004845310dd01162698990803f17e4433401389aa1112006c0630629002603580090522003441d85fb0026007c02287db06f62a0c46a860315910116004800d107601ac00982910386215400f87c310be0114039820f0a2a096c2b484b8808b0024006883b00d6004c00f87c3041e17ec14881c310aa21cc42f86eb0e860114316821f02b2096c2b4804e808b0024148806b001a20ec0e188550bf621cc42f80730f121d0c37586c502b2096c2b480a50b1a075406f867a801b00244bb800905220ff4004864d10e219444248479008a0a44035885f001a1f6c041899310e6083c18e851505121e9c12d856902620f9416082c301521cec3bc86e10e0e06fc3968313077102a62b481590d8a1bac3a18789031a037c2c681d5035902960ac825b0ad20642041c32b0011013e11f861d13b5011600482911326) (ReplayFast.packedGroup 6 0x78644583cf038e284c2f282cb14c1019611c8064811b02341a141038f86040c4334127905a1e9c43387c3024e21520e9c6031075073e34b807082c307240bc41338c82188c0b08974804f00d4099400191f2085c00080268397018c49441c780c61d2a0e2c13103b506d63e8817883630be44a841af841e1c3a070c56b0aa6147431781c112ce209438d80e105f906a62d28662833f14540e08146833b1a3c4c8418f859e004a0c2c11902f1034e154821104ce1e2c3c4878f0dc619b436e86710cfa08ac2f0829d15c20c840da831f030e02d40eb80d30db1060612588ae82ef11fc0bb417d86460cd20bbc7290efa06a2055c10d04e20b1c17f80aa82df0984176816109ea24920b0c78f0ce20eda0adc20f09f505263a8854680cf0bb403341358346105c34441338062090206bc0d71059002e005814a823f18fc36340a1806602bc05040478c02011a088c6f50a65041e1f9825101eb03d448140eb823e05da046c185067d022e0308106810b225c1c484e1031d00b60888135005a05e42f8849b0bea18642f985f70c9e1fcc1918873105a202443387c31076215417485170422199a016c6110b32044409a81790be2126c2ee85f50be617dc215835507a216d40e5802d02660e5c200838f03c221fc35185e10ece1d9439d88cd10e614bc55e8aee805b05e4289850901d612c4016802f118202340458085134a27641278565038a178209ac179093618b42f98619062e17740bc85f1093618b430c842b07a217d40118195039604ce46081fd067a0fa411341118a4605e2083c28d020d039e174866680bf005414380431222017c0734091802a09ec088802314620d8c096816315b60242096c19d038e067a088c36b07fe0e8a082c27b13a5040e39988d10a6d039634686bd02b5026e16a83a0812f026c569408f8ea61f22036c12d0582228a02bc0bd0cf1013e3d1828e808f1d64304403b93be1ea432a87dc80731ca43be878b08c611843ab80e4803b096406a86ed0221004e02782bd003a0e2400980378bba013c15e801d008e08d41c481d303ca1f6c0fd8037054e0604163840300721134182806908e60f3c1cd88730aca17840ab87650fee22740374039808e0e24269887302c215942f087670eca1de4466889d0dae04ca01bc04f057a00740be88970962134c0178873003a013c1c48283008607ec15e810d0bba011c11a810b0aca262c2db856302de2a2c0f5401d809e0af40e9810d0bba00742fd84cb07da00dc222401d809e0af40e981fb0086177411a801d058e01b401c84730a06052430087a3036100e615e81d3009e0a0c00e82c700da19242ee8235021a07940fd80430076100c12a81050a16178425884d30ece1d9401788cd060200e419d884110f20a941bf81e9012d00ee15e81d3009e0a0c00e82c700da192414b85dd046a07940fd804307de1e8c439881d0bc21db43b28747119a0e2c43887a30f4e20ec42f88550b1a04d201cc4b1071500762ee804f057a08d421a87db03f6010c1048181003a00ec2f08765113a015c0a4806d0c9221cc3f980390ade01ba036c1d3021a07940218283020601b202bc5010a0a01b201dc181021a010c14185650f460ca401d8365039e015a00ec2bd021a013c0218283003a15943d1808f04a500760fd87db009e079415e81d3021a22fc43882090302177411a8043050617840d7824509620cdc00e8056835f17843b38779035e21c2104c2bd03a617740278235021a07943ed81fb00860a0c20188bf10e2082428584b104aa17843b28245119a055c0cc837e84ab1e8c1b68252848b1d9c3b286f3119a06643d688410ff22194152837f08c6085c14c80ee841307ec3ed804f03ca0af40e9810d080622fc43880210bba08d421a8043050611cc1e7825302ae0a9c10484a70292160c122803884a715943d1832907360e0401d423583a604340f28043050618b4036801d07da082445f8403030108ce2b5885e836321c457b828e811f0ca41b2803a80af0e9401140378bf6013c21a87db03f6010c14185dd06ea0e241c0803700760ca430180388077015c0a5808e80731e8c2f087670eda1d943a388cd113a13ac01c821711361d5c179802701be0f84000c0010d4100e63f787ed06e61e52013c6dd042e226c3ab82f300de1c3c06f83e10d42009c01d80390da21c1c4da82a3036228e20f4c1e906a102b6056885e809f013c2ee81e510f5013e0278626829304341418233046a05240a0805704a60d841c0840306a60f2428541fb83f6098c3ed404f80c6013a113c0f509e1040e00e820880db0434141850d020623042698403005e060403641fb80861e9a0e9c10d00860a0c327806a839315e41c480e8837719240e441a784ee0c1c51041a187260462081c4d7020505962bf83d2829b0d1c384871306ba166c1d64135898613142f087670ef2295c15b81bd08fa101c37987210d1a224c3858713026a006405c80b1084e11941a383ad132a0d7209ac6a7080e1bcc390829282671f943fb82b70fd103f62b2853f10fd03e6199819f034205940a640db893a2212067c015051a04342f6891301e603c40fd8207086d030e08682750afe17b400a89d30d3201e41408023019a033c36a802f0802276419b40b380fa29ac224834b132101de13780768147192418380f903b101de2bf8a66809f)))) (q (q (ReplayFast.packedGroup 6 0x29e03d80f0813f04dc2cc8a1c811f198404740938196217a047c69f112601c40ad40098be20022044c79102f1002600480f68063078c3fd40098062002405f407783ba1d8202cc8170fca20443cc856d106901162508092806303dc2f98031008a17dc02c8087032a21cc40487f30f4e217c557897f04d6233c0634031811217dc0228059001201dc2f98031011d026614c8990811f06544398809103a052c04c40898be617dc097804500b206540048087011e0224439881d01331f0c55786230f12202443387f310be1474069840713dd023e097819510e62abc212862281130b7402c40878ae2042a03fc19501da1f6c3d380a710bd0196535830b0339016e14c8444807f016c01f85c90d1d01861c48562807f016c01f844c80b70e2430f806080b317cc2fb804501ee014e439819500b2215402d805310110186347889680a71f0c3f980530aa229f202cc19510aa016402dc1fb039209f202cc8090fe6014c4bf81890f161f6c33689b103161e9a029caaf00b21e2c33689b10bc2014c3d34059955e1fcc0cb846c80a7095c0968264808b03dc0048626806315cc2d9813b03ee01fa004c5f1032a17c4004402786de0522004c009004e21cc2fb81651589009e2f8802680571fcc1a08866804f21cc2fb802b00121064018824b044e08243f9825305d2011421a8485096e18943c586e30e3a095408c821b004d011600480310bee12142f98044806317dc004802b030a00c4242805900b6200c3f1808700c21e2c33685e10ace014a030c1190ebd016e004802b0bee00c4242805900b6061420c80610f161e243c786e30cda1b7433885e100ca084417482a90cfa2b843b0822b053a044c04f81d7023a1a54364865d034a0452032c7ed0846159c3ca81c90fdd0186004802b0bee00c4242805910921d7c3c885f30211016e0c287bd0f62023c043878b0cda17842b382b080b3061425884b7112e1d7440088430fd61eec02c88450ace14542f087670dba1c1c22f8ae080a707244024031805605e2013c4b704961fcc174822705521d7c12080530f161e243c780e30dda02643388031004e0b9c0e74059838e2002029c24b058209040a186de805717c40154045849621cc11382350fe609d410880e68057014c24d802b0d06087c215888f008a0d3c017805902da02240f7805b01b604fc091405b80a600ac03e849b0856223c1a7821f008a00bc341805902da094412b80890616264407a800900b621cc462844703f612c40c0404184f604b2015c49b00a60024291868308560d8c2fb802b00b6018402c801504f6001c0b18121008100ae2f9849b08560d8c34180530a4600242fb887300b212140ba878b0cda1f0c01581fb0aa21782015c171011200ac0fa88e307221572029c5f10be6126c032842d0092014a032c0f710e6002410d849b0f8617dc3d7848502ea1e2c371842d0092195c01640538012086c43987c30bee1ebc09787f300a61e2c37184dd0455014e2ed819715dd0026004806500a60b620e3c84f05d21faa0aec27d04fe07ea0a5c3f110e504f629e887281af035c43940658be617c407b806304321a0c0e389ff00ca0494488829f135204f4217835506c608740bc814b118a1e8c0e888730f461a8c472815d047508762fb812e80cb091403241f18bb211920e8c84f10020f540c487d2821312dc08441818fe626042364175901220b426081f082e726dc49b85790301014e2518910804f009c029416b93220d345104023811607242bc8015021a008c2f640f9802a28f428340f18c9e03341e288c108060b52066c64f0b9e186410384a08047244c07980f102ea008c06780f9097902560b9800a80f704342d8864f03a216d41e6816a80170054283807b012a00bc00580cd0da901ee03d850683a3081c0e885ce84370f1c07b4173802a15fc20089d313b2270a049c09307061432005c9f5001505ae32783b2818b05cc062414184360872062c837005d003e4458369111624441e782a1134203140a0800e80ff05ac03f42c393222a92160c22704820a044b740998de61b7423d809909a10af63b38779014a0a2a158c1c90f7d028e18189a3060e29ac0178179021a192428880a2855f101c37382b683e7287c0f98338855b1ddc507424784260c4a0c0c24703010a96536805e8547115c27842a188ae12aa14fc49510750a66265883a852b124441d42938bfe20ea00ec2ed003906be12e81ae82df18e40b740f9866203e209bc13701ed02160428a28831318dc0c4428b84c2137a143c119154905361df814c845b18e4116427f8af209fa03ac57900e909962df80f68473128c37f420b8762092a0beca77047104b600a812c81eb29ac07a817c830b0a040c289e0825b15e40b58265025a082c4db416793221a3c0b3817d80fa09ec128400f8296003a004c00902f90a0600485548077002401d427d8012156a0cac009032903f600480fc84eb002422040a9801202a2139c009064909a600483ec84cf00244c341ab801206aa131c00905290986004887c80b7002402d425980122a7212ac0090f51094e004884a8497002440542458012196a120c0090fb908e60048874846b0024417422780121f12104c00910ad07ee004887e83d7002443a87f710b20fec3d541e183c224420f4c63d0515003e007877a83b3002431681d91539) (q (ReplayFast.packedGroup 6 0x52c00180d312fe23e4380814500ee0eaa01ac009105a21c43e1802310120aec01788510efa1ddc37688cd0082176c21e809c805f002401180290f8600bc42c87a1100600d444c877d0f061b8c33686710bc2074c40187ed157a1d840c3867c806b002404f8858804700d401487c302c2021c01187670006074c3f9403590aa00be00480290f8609f443887a70bc21d9c39d85370526219a014c85510e600a42f08565005e02140bc402f805e00a42f08087006a1f0c0658809057620b420684c1008203b43ed83db0a560c62017c029006a0584011c5e10aca0056025828d011617b400a802302d201e4048802e8053021c3e187670ef2000c01487f310120aec022c60110a100a604387c3006a01140148178808b1d9c00187f3107a0112047c3df0fe50116025828d004500d642a88730f86012c01a808704fa152420c85e1051e1d9c23c8003044a01143ca86010f49011614784810bc21d9c23f87790b261a1436d86bf0cbe198c44c8765113a23343b6866f0de61b840988705017a076c2ea86f5037e2474449803309861cbc4c540358f86012c20c8045006a09f42d285a70a9217843b387650ee219b43bc86e10de6000c4668671040a1a14331865f0db61ac4352808f057603544c181a305de11e444984c313160f7405080ff040102860988959045202842ec8466811f169c2d285e10ece1de410286850db61afc3b2889d119a1db433786e10f2e02f40d780c4806b002402287c3009610640be87ab056620342f081eb0ece1d943b782970e761b8437988cd0e62068c05780a7017600d407d80b3096e023a057c019077e0f041dd8533120e175428d851901ba119435480330cc9029e004859f02f500d62f08765119a068c3b886710ece1bcc370873b014e02ec15c867f12b208a42998035015e02d42ec821303e20c84231834705de130c44a40bb834616ac32f85390236097a053c0b3014d01163e185490096106418e827d0bc203043b3876d0eca19bc466889d010e1d640018045017603162d385e10ece1de410285a50d0a1b6c10186810d7e198c2cd8765113a23343b6866f0dc204c405e818d114606fc0a986071126104c2618a44818308f418e87c30a92012c20c85e10ece1db43b287790dc219bc4668087040a1d642d385a500061a1435f86db017602f609881db04060634123815e817718043ca40b3817602f411840a78cee123a04fc2930eb1023e0f3835e809703dc40e8aa1103a2154004804b04e6023c0fd809f05e21f0c2a885e10ece1de4043819b1011027e00481fb04e61f0c2a885e10ece1db43b2866d0e8e233404380090ef209cc2c9880910e6217c2f385150382178a047c04b0f86021c047809b813e09f2047c0090aa209cc2f087670ef200242288273101220b40cd80268097012c42a406581a21742025c009009617e457b85fd05e2101c3e187f310ce084428b86ad0eee021c23e82488097012c3e1808f00ca2152047c7c3043628bc05982d280cb00240fd82690bc21d9c043800308a21fcc41687d10fb6023c432851500c9023e2f087670ef216b42c98765113a23343b68747037e067c42f408d80061fca025c7c300ea012c42a4075843601d4517404b8f86189c04388730392012c3d34087801221c203dc551043606cc51740178836005a032c5e10ece1cec3bc8003021e0d642c985ad0ff2197c23b8707041e08543f086e900ca1a6c299404b8c5e15b4098804b0ece1cec3bc86e1021e164c2d6872d022e197c3748110808b06bc0e28792804f0a6444b400b8586223c03e8277020e2892004c0f70be221cc0058027017e002414182d10d81009e242800b017e002c0d5800900f62b140da800b0356011442485f3096e2a24013836f01fa030203dc165008901ce2c480c4808b002c0048045109201cc168821904f101ce0048045001606ac03981b5158901ce0048045001601ae059817880b707cc0758a1e80ab16241444045801200dc005884904f217cc43387c3001606ac2fb832d04361f6c2428855109201140b081fa808b12dc10785170bc2262c3b387650b7a069438388cd113a103420a89c9011e04ac1a440298af20212005c873001200a4291800b0c4e00b613b816a801700a429185f70be6002c313808700a9002e01485230012193c071810d051a00b402285130a1a0fa42bf800a808b00241e28613019900b6004828d021a193c0398015008900a62f9802d0012193c01480a70c4e043413b807d126616240c881ff150d00a601680090c9e126c242805b021a09dc0b581fd0a260fa42c482a300520232016c5f3014e00b42fb805480b7002411c82d500f500b62f9802d0136039c035821b04fa21543ed88670f4e20743e185170262083c1c4805b080e19ca035c0090c9e0a0c086806a81cf00b424d8683085601241aa8323043609f442a87db10ce1e9c3e18517026214cc468891c8137189c24d848504fa002432787db021a144c201803701361664093402d8be600b203dc00900f60332053c0a7001100b6016809f8392189a016c85510ce145c3ed80e704360024327849b0bee1fcc215868306aa012401680cb013e1bac51581511185027e3ed87c3041e1cec370809f0a5d00b6004864f005a043454c82d481cf010c00440e380120b4450540558fe61f6c433885f00aa1e9a065c5650215) (ReplayFast.packedGroup 6 0x2c279801d01321f6a000c765113a23343b382f30002226a005c003008a002c01b40498396000a022c01b00060a0c11b403583ca000a014c8b903d21d9c3b2877100521de44668671127a209449783c1119100be152800280530ba435c401b810e023c42a885f10e61fcc2b385e10ece1cec01485e70eca233428a8779005e1db43a38079003500761798217119a22743ab870f11f2037c264401b813e159c2f087670e7614543bc802f0eca0a3c3058a73056a015c1ab865f0106050200bc003052a2442007c00300b60032002c221000703dc3e1800f0c4e000c2a8803504b603dc043885f003a005c3138435000a1f0c15d801b00060a04178809d103a1f6c0cd847d041e1df40ab80c9055e1bb4026851f0a42152c330823f04861a7c1758070803703dc04380170c4e00143e1801d002e000c2a882f1013a217c40e819b0efa19b40d080c6802f021c00280030f86154401a85fd013a059400d400581ee21cc02280050006021c3e1885f1012207400b87da808b001400182810f8600d40b2807e800b021c0018543008a1f0c31380050006027442f804902ce031a024c0031012011440e8005013a1d9c3bc819b0131011600787c2803b000c404400f80061544022400581ee21244398003030a0074002809d001d007600e80058006001403f87c2803b000c0c28165006900160028003030a011404387c30f4e08cc0018185013a17843b3877900390116043803500060274442847307a615940fc8156800b00140bc401d80062124404879d103900164c8888f07e603d2001c0f70f86001403a8002802b0bdc4134005800600540028a890c4d001600e82570436000c00281ed00e500ae4df860908fa2052002c003000a086c00a8a8904b6189a002c0050f86000c5408a2f002a2a2400fc7910c4d00160bc80050116007410d8a2f0e450076001825b002900160e48003810e001404782f110be1f0c00e8003105a10340158a2f0f4e06ec3ed820f003e17e4049401f82b21f0c2b5882d011e1bac3a18243087e053c00f402b800a000c00e810d051a00ac10d806d006900ae047862d01520c1c2fe81c30a6a0cfc10380b3073e00aa001c00510be1f0c047801d072613542fe821b0fb61fcc00186eb008a1e9c0ac898904850116002801d011e0e4c10d806a8057019403b40058f86001400d802b007717f4439402b90be1f0c0028a2f018e1d94466876d0e8e006c14b87a7063a03841ef40058f86007401d821b0186215403d882d000a0bc42fc840d011a00aa002c01d0076086c3e180c300f620b442f88550a2a21cc002840d00921fcc025870704460112025c4c10f120e2a022c7790089012620684c10a2a084416d86670d66170406c877d141e081402e4005803a1f0c01d810d0436030c03d882d020a01242ef825d03a621cc42f88550a2a012c20c87c30fe6028410880030e861e241bc859101021a343858095000a04ac11786e50e7e14c41ad8532812b05fc07282930279020626382f70c4900ee00e8035007601b60b2862680d700d401dc165051a04342bf809501f10076043831d00d602043e1801d010a17f400d401d810a21cc3e1803b10be1f6c3d380c70ad6083c0ac80ef0eda1d9403682fb05f219bc3a388cd0039020604085fd00d602143e1801b90be1fcc3d3856b003502060da887300d60214562406b80d6212410d803508aa059440e40798ef20bd438a819e80cf11e440a403181020c3412740238046224c1df83bb0d4e0a4200ec1d50d1206b40c94017802e0072007c45500620a1c3da807910320aec3e782ed00ce05bc099854d02ad0026004800e816700240ec40a9801202a2057c0090635029e00481288147002409c40a18012125a04ec00904e5024600484ae811f0024134408d80122bda045c00904cd0216004825880f30024410407780120b8202ec5a7035100d642a801510be00244388009006a096402e884905e2159c2f087670ef211e42fe888080bb005442f8009002a07ec01a8af50bc21d9c3b288cd0eda1d1c3e1884910e614540e0805d101208b443887790b2627440a3405d801200d400a87c310e2002443981fb15ea17843b288cd0eda1d1c3b3889d0ef22124001859313a21fcc0cf81bf036a1f6a01ac009002a00d43e1885f0ace017413985e10ece021c2fe808c80bb005401a87c310be159c324808700ee017426a88df088a17f40348375011a1bac3a1890d121e05442db89f30c561f6c17180b680bb01dc01a864900ba012a03bc087006a005442f85670bf217f43f981030f4d017605180ce806b005402580870f86002420c84f304d207ec2f08767044a000c047402f8b4e182c0dc85308053159c45c8765119a1db43a387670c5e00a415a82aa80531de431781830ace14540e085e7028e2824413402391721d94466862f026a197c15f82aa802b215400480150152008a00ac009004609640118087005209842bc80148053021c01487a704fa040c1f34029801209a4011c8550052058404380230f860bc416f802f105a10342fc802b8bfa1fcc01582ac805f135444b402984fa00a404380230bc21d9c3bc82f10bf21d644df85fd00b900a613e84f3010e008c3e1804b083217843b38003044a17e42fe87f0804721cc01781610052008c40487c30a92009c41680350b0a074c00488710fe6))) (q (ReplayFast.packedGroup 5 0x2ba010ca7f08a2082c135879880230784001400d8086000a005c179000600b401b40018002021a003c47d00cd000600080071512189c000825b000f0004008809b0022002c3ac800705e2003413080248023000c008800b001a0984017827d10aa17840108767054e267c39d892b024a098a008c003001a002c3ac8261000e05742f087670ef20984234400b8bf2001e0038627000600340058261054a09f442a85e100421d9c153899f0e7611644ff400790e6002c3ac800d000e04bc1308001112e231425880690bb60f6c3c580a30dda01bc3f9400b8022002c313401180060034003812f04c20a4c00582a504fa17843b288cd01ad002e000800d000e04bc1308389112e231407480f30aca171c2f080610eca054444e84be800f00341308001008a009c00587590022014c020827d000e0a3a008c045017d002e0138045001a0984000802904fa17843b387650ef223341458011007e002a013c027008a189a013c045001a0004013803d10e609f445c87670ef202441454045800600341308001005209f42f087670ef20132014c00304de05ca006c003001a004c0158028803f09f4147400d8006023c0008037001a007a012c0a5051d007e00f8000801b000c1418055070e268c0218a891586003413e82a7059a2714012802080170654053847d10461f941d78810800f029c23e80591045000604380070c4e000c02b82dd00160984000801d10be1fcc19787a7008a1f6a02bc00700020bc40fd800b04c20af42f0400b80160004015c0030026010c0dd4007800600ac003885f0fe620244eb842103d10136126828a8057001c13081fb0bc21d9c3bc828b08e6244400140218bc223ac428400b810e002c0158021010a000402481df018e1d9c3bc884905e211e4145402b8042021400082f10ac21d9c3bc8011000602141788013145a238402682df0055013600180631286235a008c01105150086001808500020bc4021805f05ba07ec3f985e10ece1de4145847d0041011610b80ee805300740bc40218ff6205423c811e803b0404001401b8006018c0068219039a1ad200aca6d0005002e001800102f2069c009400780060a0c0574001810e21cc42f80030002065400d852910121fcc003856b05ba1e9a003c2e9005100060438001008a208c54d8a69031e000a000c003006e002c000801b0c4e000c13689ab012e0084003400b82f20006001818f0002159400d83d3017d000621a87f30c5e22e43b288cd0016005400e80010fb500763f988b90eca2334005801d00970b3c001401d8c5e00741718a2505e6066425b87d2803b2394424400b91721d9421a87f30c5e) (q (ReplayFast.packedGroup 4 0x5e2006c00100160274008800d0b7609f400e85e080230224007c179017e012405f800b013a0004008800f00460026300808c80070024001402d85ba000a015c2190005009e0318002804b0b2400140238006018c0058011085a16ec239804e8033000c031888b01b60dc41064005800a17843b288cd0ece1bcc3bc87210cda002c0008297080e11f452b82b7037a00640d1896d004623e40aa88c902ee0efc1dd842701ba00cc02840238bc21d9c3bc896d0eca23340d18a57056e06f4203847d0e421bcc000829705de0a6c20b8022803300143b3877914ae0adc0de840708fa1c843b288cd0de619b400082970f9a201401280390362105c00c84c511261bdc1624025800a06f400082970ff620143e686f9080e06c420b8039017202c4262842708ca05344494021800609c450f8a2100fa00c40db401d8ece1de40018063085a11cc023401383a60002006c0110017000c000800d0bfa00dc3e880ab02f10006009800b0002009c2dd8025003a0082013c001002609940018027031629b4313402780260a1c0088013801600ac00180130006002c470807d02f1002e000800b004e00a6404826b0f4d009e005800104ca000c013881d0052062c1694029804e002c14340278022002e006800108de002c02580350c4d0096001800104ae) (ReplayFast.packedGroup 3 0x3dc04380070002000c00a804904f9000600480050006002c04e8001101220b40038015005217843b288cd001a1f6c142803a801b006c0014009800a000c00b8626800f20741698005800e096c00480ad000217f4000800b0006001c01081d3003200242dd881d0002000c0038021003214a4005809d000a21ca004c02d000f001c0098009003a003c052800c801f0724009800700160274004801d014a07ec132828e8013000c0108000800f000c0008027002a10b435a8473004a00ac004800c800705e4007825b02f2000c00980070022003c00e81c9001900760048000801b002c04e85bb003d000e00680130006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458785 : (runProg 6 (evenMask 217) (s2458785,get4 s2458785 0) p2458785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h56 h58 h59 h76 h100 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3931 u56 56) u120 120)
  have u66 := (R (R Z3932 u56 56) u120 120)
  have u3 := (R (R Z3971 u56 56) u120 120)
  have u67 := (R (R Z3972 u56 56) u120 120)
  have u8 := (R (R Z4007 u56 56) u120 120)
  have u72 := (R (R Z4008 u56 56) u120 120)
  have good : Claims4 f s2458785 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4094,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1186 u8 8) u56 56),(R u100 Z2042 100),(R u125 (R u121 Z3149 121) 125)⟩,⟨Z519,Z1412,Z2339,Z3375⟩,⟨(R u76 Z771 76),Z1562,Z2463,Z3615⟩,⟨Z952,(R u100 Z1774 100),(R u100 Z2693 100),Z3878⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4121,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1269,Z2126,(R (R Z3232 u59 59) u61 61)⟩,⟨(R Z601 u5 5),(R Z1453 u61 61),Z2371,Z3425⟩,⟨(R u65 Z824 65),Z1610,(R u57 Z2503 57),Z3708⟩,⟨Z1003,(R (R u100 Z1850 100) u108 108),Z2761,Z4041⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4139,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1345 u59 59),(R Z2196 u59 59),Z3283⟩,⟨(R u70 Z664 70),Z1499,Z2394,Z3506⟩,⟨Z880,Z1637,(R (R Z2589 u113 113) u122 122),Z3784⟩,⟨(R u70 Z1086 70),(R u6 Z1925 6),Z2823,Z4058⟩⟩,⟨⟨⟨(R u76 Z460 76),Z4155,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1382,(R Z2297 u61 61),Z3319⟩,⟨(R u7 Z706 7),Z1532,Z2421,Z3564⟩,⟨Z925,(R u100 Z1720 100),(R (R Z2644 u113 113) u123 123),Z3841⟩,⟨(R u7 Z1126 7),(R u7 Z1978 7),(R (R Z3074 u58 58) u59 59),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4098 u56 56) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1212 u72 72) u120 120),(R u57 Z2072 57),(R (R Z3179 u58 58) u61 61)⟩,⟨(R u76 Z556 76),Z1416,Z2346,Z3382⟩,⟨(R u76 Z778 76),Z1569,(R Z2482 u108 108),Z3633⟩,⟨Z966,(R u100 Z1780 100),Z2706,Z3882⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4125,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1291 u58 58),Z2161,Z3247⟩,⟨(R Z627 u69 69),Z1482,Z2378,Z3445⟩,⟨Z849,Z1619,Z2541,Z3737⟩,⟨Z1031,Z1866,(R Z2776 u56 56),Z4045⟩⟩,⟨⟨⟨Z421,(R (R Z4143 u56 56) u120 120),Z421,Z421⟩,Z1356,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3300⟩,⟨(R u70 Z673 70),Z1512,Z2404,Z3517⟩,⟨Z889,(R u1 Z1655 1),Z2594,Z3803⟩,⟨(R u70 Z1097 70),(R u70 Z1940 70),Z2845,Z4062⟩⟩,⟨⟨⟨Z474,Z4159,Z474,Z474⟩,Z1390,(R u125 Z2305 125),Z3325⟩,⟨(R u71 Z720 71),Z1538,Z2430,Z3572⟩,⟨Z931,Z1727,Z2651,Z3860⟩,⟨(R u71 Z1139 71),(R u71 Z1993 71),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4081⟩⟩⟩,⟨⟨⟨⟨Z141,Z4113,Z141,Z141⟩,(R u57 Z1223 57),(R u57 Z2080 57),(R u125 Z3186 125)⟩,⟨(R (R u76 Z577 76) u108 108),(R u76 Z1420 76),Z2356,Z3388⟩,⟨(R u1 Z795 1),Z1578,(R Z2486 u108 108),Z3645⟩,⟨Z975,(R u100 Z1828 100),Z2719,Z4032⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4130,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1295 u58 58),(R (R Z2168 u105 105) u122 122),Z3267⟩,⟨(R u6 Z641 6),Z1488,Z2382,Z3470⟩,⟨Z860,Z1626,(R Z2563 u58 58),Z3762⟩,⟨(R u6 Z1065 6),(R Z1901 u69 69),(R Z2800 u120 120),Z4049⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u12 12),Z4147,(R (R Z442 u2 2) u12 12),(R (R Z442 u2 2) u12 12)⟩,(R (R Z1372 u89 89) u123 123),(R u44 Z2226 44),Z3309⟩,⟨(R u70 Z679 70),Z1520,Z2412,Z3524⟩,⟨Z898,(R u65 Z1673 65),(R Z2615 u59 59),Z3823⟩,⟨(R u70 Z1103 70),(R u70 Z1950 70),(R Z2855 u120 120),Z4068⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u12 12),(R (R Z4163 u56 56) u120 120),(R (R Z496 u3 3) u12 12),(R (R Z496 u3 3) u12 12)⟩,(R u76 Z1404 76),(R Z2324 u105 105),Z3339⟩,⟨(R u71 Z729 71),Z1544,Z2434,Z3589⟩,⟨Z939,Z1736,(R u100 Z2676 100),Z3864⟩,⟨(R u71 Z1152 71),(R u71 Z2000 71),(R u125 (R u121 Z3132 121) 125),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4117,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1232 57),Z2117,(R Z3210 u122 122)⟩,⟨Z590,Z1431,Z2366,Z3415⟩,⟨(R u1 Z808 1),Z1584,(R u57 Z2496 57),Z3686⟩,⟨Z986,(R u100 Z1841 100),Z2753,Z4037⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4135,(R u1 Z379 1),(R u1 Z379 1)⟩,(R (R Z1320 u89 89) u122 122),(R u44 Z2172 44),Z3274⟩,⟨(R u6 Z650 6),Z1493,Z2386,Z3498⟩,⟨Z873,Z1633,Z2580,Z3775⟩,⟨(R u6 Z1074 6),(R u6 Z1912 6),Z2817,Z4054⟩⟩,⟨⟨⟨(R u76 Z451 76),Z4151,(R u76 Z451 76),(R u76 Z451 76)⟩,Z1376,Z2280,(R Z3314 u120 120)⟩,⟨(R u7 Z697 7),Z1526,Z2416,Z3548⟩,⟨Z907,Z1710,Z2627,Z3833⟩,⟨(R u7 Z1116 7),(R u7 Z1967 7),(R u57 Z2928 57),Z4072⟩⟩,⟨⟨⟨(R u76 Z506 76),Z4167,(R u76 Z506 76),(R u76 Z506 76)⟩,Z1408,Z2332,Z3353⟩,⟨Z749,Z1552,(R u44 Z2442 44),Z3602⟩,⟨(R Z948 u67 67),Z1763,(R u100 Z2683 100),Z3874⟩,⟨Z1158,Z2005,(R u125 (R u121 Z3142 121) 125),Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4095,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1187 u8 8) u56 56),(R u100 Z2048 100),(R u125 (R u121 Z3150 121) 125)⟩,⟨(R Z526 u67 67),(R u76 Z1413 76),Z2341,Z3376⟩,⟨(R u76 Z772 76),Z1565,Z2464,Z3616⟩,⟨Z953,(R u100 Z1775 100),(R Z2695 u120 120),Z3879⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4122,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1270,(R u44 Z2130 44),(R (R Z3233 u59 59) u61 61)⟩,⟨(R Z602 u5 5),(R Z1454 u61 61),Z2372,Z3427⟩,⟨(R (R Z840 u89 89) u113 113),Z1613,(R u57 Z2505 57),Z3719⟩,⟨Z1013,(R (R u100 Z1851 100) u108 108),Z2762,Z4042⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4140,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1346 u59 59),Z2214,Z3291⟩,⟨(R u70 Z667 70),Z1500,Z2396,Z3508⟩,⟨Z882,Z1638,(R (R Z2591 u113 113) u122 122),Z3786⟩,⟨(R u70 Z1089 70),Z1926,Z2824,(R (R Z4059 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u76 Z463 76),Z4156,(R u76 Z463 76),(R u76 Z463 76)⟩,Z1384,(R Z2299 u61 61),Z3320⟩,⟨Z709,Z1534,Z2425,Z3566⟩,⟨Z926,(R u100 Z1721 100),(R (R Z2646 u113 113) u123 123),Z3854⟩,⟨(R u7 Z1127 7),Z1979,Z3096,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4099,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1213 u72 72) u120 120),(R u57 Z2074 57),(R (R Z3180 u58 58) u61 61)⟩,⟨(R u76 Z564 76),(R u76 Z1417 76),Z2348,Z3384⟩,⟨Z781,Z1571,(R Z2483 u108 108),Z3635⟩,⟨Z972,Z1786,Z2707,Z3883⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4127,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1292 u58 58),(R (R (R Z2164 u105 105) u108 108) u122 122),(R Z3262 u123 123)⟩,⟨(R Z628 u69 69),Z1485,Z2379,Z3446⟩,⟨Z854,Z1620,Z2542,Z3746⟩,⟨(R Z1054 u69 69),Z1869,(R Z2777 u56 56),Z4046⟩⟩,⟨⟨⟨Z427,Z4144,Z427,Z427⟩,Z1365,(R (R Z2221 u108 108) u123 123),Z3302⟩,⟨(R u70 Z674 70),Z1513,Z2409,Z3519⟩,⟨(R Z894 u66 66),(R u1 Z1658 1),Z2598,Z3806⟩,⟨(R u70 Z1099 70),(R u70 Z1944 70),Z2849,Z4063⟩⟩,⟨⟨⟨Z490,Z4160,Z490,Z490⟩,Z1393,(R u125 Z2312 125),Z3328⟩,⟨(R u71 Z721 71),Z1540,Z2431,Z3574⟩,⟨Z933,(R u100 Z1730 100),Z2656,Z3861⟩,⟨(R u71 Z1142 71),(R u71 Z1994 71),(R (R (R Z3102 u108 108) u122 122) u123 123),Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12) u36 36),Z4114,(R (R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12) u36 36),(R (R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12) u36 36)⟩,(R u57 Z1225 57),(R u57 Z2081 57),(R u125 Z3192 125)⟩,⟨(R (R u76 Z578 76) u108 108),(R u76 Z1421 76),Z2360,Z3390⟩,⟨(R u1 Z798 1),Z1579,(R Z2487 u108 108),Z3663⟩,⟨Z976,(R u100 Z1831 100),(R Z2721 u61 61),Z4033⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4131,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1317 u89 89) u122 122),(R (R Z2169 u108 108) u122 122),Z3268⟩,⟨(R u6 Z642 6),Z1490,Z2383,Z3483⟩,⟨Z863,Z1628,(R Z2565 u58 58),Z3763⟩,⟨(R u6 Z1067 6),(R Z1902 u69 69),(R Z2801 u120 120),Z4050⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u12 12),Z4148,(R (R Z443 u2 2) u12 12),(R (R Z443 u2 2) u12 12)⟩,(R Z1373 u123 123),(R u44 Z2229 44),(R Z3311 u120 120)⟩,⟨(R u7 Z688 7),Z1522,Z2413,Z3534⟩,⟨Z900,(R (R Z1687 u105 105) u113 113),(R Z2616 u59 59),Z3824⟩,⟨Z1105,(R u70 Z1951 70),(R Z2856 u120 120),Z4069⟩⟩,⟨⟨⟨(R u76 Z501 76),(R (R Z4164 u56 56) u120 120),(R u76 Z501 76),(R u76 Z501 76)⟩,Z1405,Z2329,Z3341⟩,⟨(R u71 Z730 71),Z1547,Z2435,Z3591⟩,⟨Z942,(R Z1744 u66 66),Z2677,Z3866⟩,⟨(R u71 Z1153 71),(R u71 Z2002 71),(R u125 (R u121 Z3136 121) 125),(R (R Z4086 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4118,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1234 57),(R u44 Z2121 44),Z3211⟩,⟨Z593,Z1433,Z2367,Z3417⟩,⟨(R u1 Z811 1),Z1586,(R u57 Z2497 57),Z3689⟩,⟨Z998,(R (R u100 Z1846 100) u108 108),Z2758,Z4038⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z4136 u56 56) u120 120),(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1321 u122 122),(R u44 Z2175 44),Z3276⟩,⟨(R u6 Z651 6),Z1494,Z2388,Z3500⟩,⟨Z875,Z1634,Z2583,Z3776⟩,⟨(R u6 Z1076 6),(R u6 Z1915 6),Z2819,Z4055⟩⟩,⟨⟨⟨Z454,Z4152,Z454,Z454⟩,Z1377,Z2283,(R Z3315 u120 120)⟩,⟨(R u7 Z700 7),Z1529,Z2418,Z3550⟩,⟨(R Z919 u3 3),(R (R Z1715 u2 2) u36 36),(R (R Z2641 u113 113) u123 123),Z3835⟩,⟨(R u7 Z1118 7),(R u7 Z1968 7),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R Z4073 u56 56) u120 120)⟩⟩,⟨⟨(R u76 Z507 76),(R u76 Z1409 76),Z2333,Z3357⟩,⟨Z755,Z1553,(R u44 Z2446 44),Z3610⟩,⟨(R Z949 u67 67),(R (R Z1769 u3 3) u36 36),(R u100 Z2687 100),Z3875⟩,⟨Z1164,Z2013,(R u125 (R u121 Z3143 121) 125),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4096,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1194,(R u57 Z2067 57),Z3158⟩,⟨(R u76 Z554 76),Z1414,Z2343,Z3378⟩,⟨Z775,Z1566,Z2469,Z3619⟩,⟨Z955,(R u100 Z1777 100),Z2700,Z3880⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4123,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1274,(R u44 Z2132 44),(R (R Z3234 u59 59) u61 61)⟩,⟨Z610,(R Z1475 u89 89),Z2374,Z3441⟩,⟨Z845,Z1614,(R u57 Z2506 57),Z3733⟩,⟨Z1022,Z1858,Z2770,Z4043⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4141,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1348 u59 59),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3296⟩,⟨(R u70 Z668 70),Z1502,Z2398,Z3509⟩,⟨Z884,Z1639,(R (R Z2592 u113 113) u122 122),Z3787⟩,⟨(R u70 Z1091 70),(R u70 Z1935 70),(R Z2829 u56 56),Z4060⟩⟩,⟨⟨⟨Z466,Z4157,Z466,Z466⟩,Z1386,(R Z2301 u61 61),Z3321⟩,⟨(R u71 Z714 71),Z1535,Z2427,Z3568⟩,⟨Z928,(R u100 Z1722 100),Z2647,Z3858⟩,⟨(R u7 Z1129 7),(R u71 Z1988 71),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4100,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R Z1215 u72 72) u120 120),(R u57 Z2076 57),(R (R Z3181 u58 58) u61 61)⟩,⟨(R u76 Z565 76),(R u76 Z1418 76),Z2351,Z3385⟩,⟨(R u76 Z784 76),Z1572,(R Z2484 u108 108),Z3641⟩,⟨Z973,(R Z1798 u67 67),Z2712,Z3885⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4128 u56 56) u120 120),(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1293 u58 58),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3264⟩,⟨(R u6 Z635 6),Z1486,Z2380,Z3467⟩,⟨Z856,Z1623,Z2548,Z3756⟩,⟨(R Z1055 u69 69),(R Z1875 u5 5),Z2796,Z4047⟩⟩,⟨⟨⟨Z431,Z4145,Z431,Z431⟩,(R (R Z1370 u89 89) u123 123),(R (R Z2222 u105 105) u123 123),Z3303⟩,⟨(R u70 Z676 70),Z1518,Z2410,Z3521⟩,⟨(R Z896 u66 66),(R u1 Z1659 1),Z2601,Z3816⟩,⟨(R u70 Z1100 70),(R u70 Z1947 70),(R Z2853 u120 120),Z4064⟩⟩,⟨⟨⟨Z493,Z4161,Z493,Z493⟩,Z1402,(R u125 Z2316 125),Z3333⟩,⟨(R u71 Z723 71),Z1541,Z2432,Z3575⟩,⟨Z935,(R u100 Z1731 100),Z2662,Z3862⟩,⟨(R u71 Z1144 71),(R u71 Z1997 71),(R (R Z3103 u108 108) u123 123),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z4115,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u57 Z1226 57),(R u57 Z2083 57),Z3198⟩,⟨(R (R u76 Z579 76) u108 108),Z1423,Z2361,Z3412⟩,⟨(R u1 Z802 1),Z1582,(R u57 Z2490 57),Z3670⟩,⟨Z977,(R u100 Z1835 100),(R Z2722 u61 61),Z4034⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4132,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1318 u89 89) u122 122),Z2170,Z3270⟩,⟨(R u6 Z644 6),Z1491,Z2384,Z3488⟩,⟨(R Z868 u2 2),Z1629,(R Z2567 u58 58),Z3773⟩,⟨(R u6 Z1069 6),Z1905,(R Z2802 u120 120),Z4052⟩⟩,⟨⟨⟨(R u76 Z448 76),(R (R Z4149 u56 56) u120 120),(R u76 Z448 76),(R u76 Z448 76)⟩,(R (R Z1374 u89 89) u123 123),(R u44 Z2235 44),(R Z3312 u120 120)⟩,⟨(R u7 Z694 7),Z1523,Z2414,Z3545⟩,⟨Z902,Z1693,(R Z2618 u59 59),Z3825⟩,⟨Z1110,Z1952,(R u57 Z2926 57),Z4070⟩⟩,⟨⟨⟨(R u76 Z503 76),Z4165,(R u76 Z503 76),(R u76 Z503 76)⟩,Z1406,Z2330,Z3351⟩,⟨(R u71 Z732 71),Z1549,(R u44 Z2436 44),Z3593⟩,⟨(R Z945 u67 67),Z1746,(R u100 Z2681 100),Z3868⟩,⟨(R u71 Z1155 71),(R u71 Z2003 71),(R u125 (R u121 Z3137 121) 125),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z4119 u56 56) u120 120),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1235 57),Z2122,Z3220⟩,⟨Z596,(R Z1450 u61 61),Z2368,Z3418⟩,⟨Z814,Z1587,(R u57 Z2499 57),Z3701⟩,⟨Z1001,(R (R u100 Z1847 100) u108 108),Z2759,Z4039⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4137,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1322,(R u44 Z2177 44),Z3277⟩,⟨(R u6 Z653 6),Z1496,Z2390,Z3501⟩,⟨Z876,Z1635,Z2586,Z3778⟩,⟨(R u6 Z1077 6),(R u6 Z1923 6),Z2820,Z4056⟩⟩,⟨⟨⟨Z457,Z4153,Z457,Z457⟩,Z1379,Z2285,Z3317⟩,⟨(R u7 Z701 7),Z1530,Z2419,Z3559⟩,⟨(R Z921 u3 3),(R (R Z1716 u2 2) u36 36),(R (R Z2642 u113 113) u123 123),Z3837⟩,⟨(R u7 Z1120 7),(R u7 Z1974 7),Z3052,Z4074⟩⟩,⟨⟨(R u76 Z510 76),Z1410,Z2335,Z3372⟩,⟨(R (R Z760 u8 8) u12 12),Z1555,(R u44 Z2448 44),Z3613⟩,⟨(R Z950 u67 67),(R (R Z1770 u3 3) u36 36),Z2688,Z3876⟩,⟨Z1168,(R (R (R Z2034 u8 8) u36 36) u56 56),(R u125 (R u121 Z3144 121) 125),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4097,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1200,(R u57 Z2070 57),Z3178⟩,⟨(R u76 Z555 76),(R u76 Z1415 76),Z2345,Z3380⟩,⟨(R u76 Z777 76),Z1567,Z2471,Z3620⟩,⟨Z964,(R u100 Z1778 100),Z2704,Z3881⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4124,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1283,(R Z2142 u58 58),(R Z3236 u59 59)⟩,⟨Z619,Z1481,Z2376,Z3443⟩,⟨Z847,Z1617,Z2511,Z3735⟩,⟨(R Z1027 u5 5),Z1860,Z2771,(R (R Z4044 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4142,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1354,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3297⟩,⟨(R u70 Z670 70),Z1508,Z2401,Z3512⟩,⟨Z886,(R u1 Z1647 1),(R Z2593 u122 122),Z3789⟩,⟨(R u70 Z1095 70),(R u70 Z1938 70),Z2844,Z4061⟩⟩,⟨⟨⟨(R Z472 u66 66),(R (R Z4158 u56 56) u120 120),(R Z472 u66 66),(R Z472 u66 66)⟩,Z1388,(R Z2302 u61 61),Z3323⟩,⟨(R u71 Z717 71),Z1537,Z2429,Z3570⟩,⟨Z929,Z1725,Z2649,Z3859⟩,⟨(R u7 Z1130 7),(R u71 Z1991 71),(R (R Z3100 u122 122) u123 123),Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4101,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u57 Z1220 57),(R u57 Z2078 57),(R (R Z3183 u58 58) u61 61)⟩,⟨(R (R u76 Z576 76) u108 108),Z1419,Z2355,Z3386⟩,⟨(R Z789 u72 72),Z1573,Z2485,Z3644⟩,⟨Z974,(R u100 Z1826 100),Z2713,Z3886⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4129,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1294 u58 58),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3265⟩,⟨(R u6 Z638 6),Z1487,Z2381,Z3469⟩,⟨Z858,Z1625,(R Z2562 u58 58),Z3757⟩,⟨(R u6 Z1063 6),Z1884,Z2797,Z4048⟩⟩,⟨⟨⟨Z440,Z4146,Z440,Z440⟩,(R (R Z1371 u89 89) u123 123),(R u44 Z2224 44),Z3306⟩,⟨(R u70 Z677 70),Z1519,Z2411,Z3522⟩,⟨(R Z897 u66 66),(R u65 Z1670 65),Z2607,Z3817⟩,⟨(R u70 Z1102 70),(R u70 Z1949 70),(R Z2854 u120 120),Z4066⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u12 12),(R (R Z4162 u56 56) u120 120),(R (R Z495 u3 3) u12 12),(R (R Z495 u3 3) u12 12)⟩,Z1403,(R u125 Z2318 125),Z3335⟩,⟨(R u71 Z726 71),Z1543,Z2433,Z3577⟩,⟨Z937,(R u100 Z1733 100),Z2675,Z3863⟩,⟨(R u71 Z1150 71),(R u71 Z1999 71),(R (R Z3104 u108 108) u122 122),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4116,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1229 57),Z2086,Z3200⟩,⟨Z580,Z1428,Z2362,Z3413⟩,⟨(R u1 Z806 1),Z1583,(R u57 Z2493 57),Z3675⟩,⟨Z981,(R u100 Z1837 100),(R Z2724 u61 61),Z4035⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4134,(R u1 Z377 1),(R u1 Z377 1)⟩,(R (R Z1319 u89 89) u122 122),(R u44 Z2171 44),Z3271⟩,⟨(R u6 Z648 6),Z1492,Z2385,Z3491⟩,⟨Z872,Z1632,Z2579,Z3774⟩,⟨(R u6 Z1073 6),(R u6 Z1909 6),Z2806,Z4053⟩⟩,⟨⟨⟨(R u76 Z450 76),Z4150,(R u76 Z450 76),(R u76 Z450 76)⟩,Z1375,Z2276,Z3313⟩,⟨(R u7 Z695 7),Z1525,Z2415,Z3546⟩,⟨Z905,Z1701,(R Z2619 u59 59),Z3830⟩,⟨(R u7 Z1113 7),Z1958,(R u57 Z2927 57),Z4071⟩⟩,⟨⟨⟨(R u76 Z504 76),Z4166,(R u76 Z504 76),(R u76 Z504 76)⟩,(R u76 Z1407 76),Z2331,Z3352⟩,⟨Z735,Z1550,(R u44 Z2440 44),Z3599⟩,⟨(R Z947 u67 67),Z1760,Z2682,Z3873⟩,⟨(R u71 Z1156 71),(R u71 Z2004 71),(R u125 (R u121 Z3138 121) 125),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4120,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1237,Z2124,Z3231⟩,⟨Z599,(R Z1451 u61 61),Z2369,Z3424⟩,⟨(R u65 Z821 65),Z1609,(R u57 Z2502 57),Z3703⟩,⟨Z1002,(R (R u100 Z1849 100) u108 108),Z2760,Z4040⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4138,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1344 u59 59),(R u44 Z2179 44),Z3280⟩,⟨(R u70 Z661 70),Z1497,Z2392,Z3505⟩,⟨Z878,Z1636,(R (R Z2588 u113 113) u122 122),Z3780⟩,⟨Z1079,(R u6 Z1924 6),Z2821,Z4057⟩⟩,⟨⟨⟨(R u76 Z459 76),(R (R Z4154 u56 56) u120 120),(R u76 Z459 76),(R u76 Z459 76)⟩,Z1380,Z2289,Z3318⟩,⟨(R u7 Z704 7),Z1531,Z2420,Z3563⟩,⟨(R Z924 u3 3),(R (R Z1717 u2 2) u36 36),(R Z2643 u113 113),Z3839⟩,⟨(R u7 Z1124 7),(R u7 Z1976 7),(R u44 Z3072 44),Z4075⟩⟩,⟨⟨Z516,(R u76 Z1411 76),Z2337,Z3373⟩,⟨(R (R Z761 u8 8) u12 12),Z1561,Z2459,Z3614⟩,⟨Z951,(R u100 Z1773 100),(R u100 Z2689 100),Z3877⟩,⟨Z1174,(R u100 Z2038 100),(R u125 (R u121 Z3148 121) 125),Z4093⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458785 ok2458785)
