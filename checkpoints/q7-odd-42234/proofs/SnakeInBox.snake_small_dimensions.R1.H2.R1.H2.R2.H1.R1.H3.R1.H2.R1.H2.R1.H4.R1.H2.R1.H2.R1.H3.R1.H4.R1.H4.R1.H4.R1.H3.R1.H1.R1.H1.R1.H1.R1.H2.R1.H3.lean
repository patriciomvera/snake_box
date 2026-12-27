import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2464015 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1153054011731804368) (lf 155653) (lf 155653)) (node (lf 55528894275619) (lf 3473779) (lf 55528894275619) (lf 55528894275619)) (node (lf 7084401006900703232156) (lf 1032312) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 119311307448473)) (node (node (lf 1302663) (lf 3449251) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 12885426183) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 46734143692867) (lf 8265136760400524181660)) (node (node (lf 18143619768341) (lf 3244331) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751783081) (lf 10201251864) (lf 106114751783081) (lf 106114751783081)) (lf 8560262138234951729288) (lf 7181459491)) (node (node (lf 14832607389) (lf 3227987) (lf 14832607389) (lf 14832607389)) (node (lf 12416622745) (lf 116561655005256) (lf 12416622745) (lf 12416622745)) (lf 16040845519) (lf 61030076801099))) (node (node (node (lf 73733) (lf 8121024568) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 3408255) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 106115691405487) (lf 104576584816600607743361050)) (node (node (lf 1204243) (lf 3260687) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 15704580202) (lf 3020251173) (lf 3020251173)) (lf 125907840344261) (lf 69825364451407)) (node (node (lf 7969714099905612644488) (lf 3211577) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3959840787) (lf 119858042454056) (lf 3959840787) (lf 3959840787)) (lf 120410282221763) (lf 15369535652)) (node (node (lf 12819112095) (lf 3539291) (lf 12819112095) (lf 12819112095)) (node (lf 94905178124558541550665770) (lf 128657088397396) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 132506252353743) (lf 8389484621))) (node (node (node (lf 1122313) (lf 17181941980) (lf 1122313) (lf 1122313)) (node (lf 31338833174565) (lf 12885991488) (lf 31338833174565) (lf 31338833174565)) (lf 11806208975238779502624) (lf 53332555816989)) (node (node (lf 46732801122323) (lf 3424537) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228259887) (lf 12483436602) (lf 4228259887) (lf 4228259887)) (lf 56630687883331) (lf 12986944728738600452128)) (node (node (lf 120407194837147) (lf 3440961) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447589) (lf 125356405981236) (lf 103916265447589) (lf 103916265447589)) (lf 663629) (lf 62129454243913)) (node (node (lf 53330676293657) (lf 3391845) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738222026797) (lf 14630568026) (lf 35738222026797) (lf 35738222026797)) (lf 6107586627) (lf 69826572574823))) (node (node (node (lf 1679505) (lf 141303419248833) (lf 1679505) (lf 1679505)) (node (lf 128104447402149) (lf 983045) (lf 128104447402149) (lf 128104447402149)) (lf 9445602264933595480224) (lf 123709890978005)) (node (node (lf 117110136316053) (lf 3326241) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 1187942) (lf 16040583343) (lf 16040583343)) (lf 12101532526851584983048) (lf 123709622460577)) (node (node (lf 2214830101) (lf 3424585) (lf 2214830101) (lf 2214830101)) (node (lf 104465954029718) (lf 131953878499386) (lf 104465954029718) (lf 104465954029718)) (lf 5302214727) (lf 108807751488355205353373736)) (node (node (lf 8265006124671624741008) (lf 3178861) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115557187765) (lf 15301804132) (lf 106115557187765) (lf 106115557187765)) (lf 121510330671253) (lf 131407344681134)))) (node (node (node (node (lf 548871) (lf 9445818464106941382832) (lf 548871) (lf 548871)) (node (lf 88253503491431971867082756) (lf 3449251) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298010295745849426076) (lf 119311240331416)) (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 14227767303) (lf 102815948431523) (lf 102815948431523)) (lf 46734412161093) (lf 1826911)) (node (node (lf 10330320810210796666888) (lf 3211569) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132503030833321) (lf 10201382936) (lf 132503030833321) (lf 132503030833321)) (lf 50032947060803) (lf 6778806341)) (node (node (lf 2214846487) (lf 3473749) (lf 2214846487) (lf 2214846487)) (node (lf 106115288703145) (lf 125357748158536) (lf 106115288703145) (lf 106115288703145)) (lf 62127843434569) (lf 15973834954))) (node (node (node (lf 1122437) (lf 8389615707) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 3539327) (lf 1368103) (lf 1368103)) (lf 12819325103) (lf 121510733373595)) (node (node (lf 5570207763) (lf 3195157) (lf 5570207763) (lf 5570207763)) (node (lf 368677) (lf 1106040) (lf 368677) (lf 368677)) (lf 8412634141899923931268) (lf 105784551419033653416149022)) (node (node (lf 7969822190145161560200) (lf 3359035) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 31339638579237) (lf 128654135607336) (lf 31339638579237) (lf 31339638579237)) (lf 129206509461699) (lf 61029942616135)) (node (node (lf 14966579355) (lf 3342685) (lf 14966579355) (lf 14966579355)) (node (lf 94905178124557991190806554) (lf 14228111444) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 132506252353737) (lf 7584129069))) (node (node (node (lf 110512261243017) (lf 16980345020) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339370061861) (lf 704517) (lf 31339370061861) (lf 31339370061861)) (lf 106115691421857) (lf 68725718605901)) (node (node (lf 46732801187861) (lf 3162395) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 13422960712) (lf 7449468971) (lf 7449468971)) (lf 113812943986883) (lf 123710025212113)) (node (node (lf 102815008776339) (lf 3391811) (lf 102815008776339) (lf 102815008776339)) (node (lf 103366442524820) (lf 12080578612) (lf 103366442524820) (lf 103366442524820)) (lf 14027432139) (lf 57731273269289)) (node (node (lf 88521357631641) (lf 3539301) (lf 88521357631641) (lf 88521357631641)) (node (lf 33539064504349) (lf 138553095848026) (lf 33539064504349) (lf 33539064504349)) (lf 51132995625029) (lf 69826438324327))) (node (node (node (lf 918828892453732484) (lf 141303352131776) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521225897) (lf 1089662) (lf 128105521225897) (lf 128105521225897)) (lf 4765294659) (lf 121510733455565)) (node (node (lf 7822230220957683957892) (lf 3309861) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695688745) (lf 983057) (lf 62125695688745) (lf 62125695688745)) (lf 128106595147973) (lf 9445746397716005191840)) (node (node (lf 6241361941) (lf 3195211) (lf 6241361941) (lf 6241361941)) (node (lf 66524816023605) (lf 109964048269376) (lf 66524816023605) (lf 66524816023605)) (lf 7449731143) (lf 132506789159081)) (node (node (lf 2885984291) (lf 3162479) (lf 2885984291) (lf 2885984291)) (node (lf 103916399665325) (lf 16107044966) (lf 103916399665325) (lf 103916399665325)) (lf 118761551593620) (lf 7584161873)))) (node (node (node (node (lf 9518817198302440767492) (lf 1007667) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 3391869) (lf 125905424130211) (lf 125905424130211)) (lf 35738356244511) (lf 51133398278219)) (node (node (lf 139273) (lf 3195149) (lf 139273) (lf 139273)) (node (lf 129204361715875) (lf 14630469639) (lf 129204361715875) (lf 129204361715875)) (lf 97926681079912863791333380) (lf 53332690001999)) (node (node (lf 88520954929301) (lf 3277107) (lf 88520954929301) (lf 88520954929301)) (node (lf 8855234388183685070992) (lf 138548666662936) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 58829979639883) (lf 57731139018789)) (node (node (lf 4228112411) (lf 3408215) (lf 4228112411) (lf 4228112411)) (node (lf 864792845361676440) (lf 13422755912) (lf 864792845361676440) (lf 864792845361676440)) (lf 62128917192777) (lf 130857655943338))) (node (node (node (lf 73735) (lf 8523833403) (lf 73735) (lf 73735)) (node (lf 10846892702916925472774) (lf 10200743941) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 35738356260921) (lf 122060556427418)) (node (node (lf 3422773267) (lf 3326229) (lf 3422773267) (lf 3422773267)) (node (lf 12684992683) (lf 1106046) (lf 12684992683) (lf 12684992683)) (lf 1630279) (lf 123160269373646)) (node (node (lf 50029859659795) (lf 3522875) (lf 50029859659795) (lf 50029859659795)) (node (lf 29140480991253) (lf 11275321384) (lf 29140480991253) (lf 29140480991253)) (lf 1053955576194228418) (lf 13208364209916567142438)) (node (node (lf 8191210140627843104918) (lf 3375457) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105015911211163) (lf 835670) (lf 105015911211163) (lf 105015911211163)) (lf 8855446076609772716176) (lf 8389435437))) (node (node (node (lf 237585) (lf 1720444884832075870) (lf 237585) (lf 237585)) (node (lf 57728185999397) (lf 15301640197) (lf 57728185999397) (lf 57728185999397)) (lf 106115691323553) (lf 53332555767837)) (node (node (lf 86321931657363) (lf 3440925) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702699) (lf 1187926) (lf 11879702699) (lf 11879702699)) (lf 1646665) (lf 141302345490649)) (node (node (lf 837756402579759250) (lf 3195205) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819308695) (lf 109963645616186) (lf 12819308695) (lf 12819308695)) (lf 14832771277) (lf 66527500738633)) (node (node (lf 123708011454623) (lf 3457383) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738221977645) (lf 128657893703776) (lf 35738221977645) (lf 35738221977645)) (lf 1531274456545771588) (lf 69826438291535))) (node (node (node (lf 253959) (lf 3219847) (lf 253959) (lf 253959)) (node (lf 8560118009301034123400) (lf 10200743943) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5570617411) (lf 139103053766813)) (node (node (lf 47830836371475) (lf 3309863) (lf 47830836371475) (lf 47830836371475)) (node (lf 62126769446957) (lf 1032209) (lf 62126769446957) (lf 62126769446957)) (lf 128107132035269) (lf 6913040483)) (node (node (lf 10537361557) (lf 3359055) (lf 10537361557) (lf 10537361557)) (node (lf 35737953443865) (lf 123158187999296) (lf 35737953443865) (lf 35737953443865)) (lf 14027448519) (lf 131957033337000)) (node (node (lf 3422904355) (lf 3375473) (lf 3422904355) (lf 3422904355)) (node (lf 139100906021021) (lf 131957099724906) (lf 139100906021021) (lf 139100906021021)) (lf 52232641372183) (lf 141303419363561)))) (node (node (node (node (lf 1335443) (lf 1666398938913718322) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 3506557) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705583) (lf 50033349713947)) (node (node (lf 1187977) (lf 3326221) (lf 1187977) (lf 1187977)) (node (lf 1053937981860438178) (lf 15301927012) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 117111747289283) (lf 69825498701855)) (node (node (lf 119307817394325) (lf 3473717) (lf 119307817394325) (lf 119307817394325)) (node (lf 3959857203) (lf 105564391079976) (lf 3959857203) (lf 3959857203)) (lf 12175328519692063703115) (lf 15571132612)) (node (node (lf 6375858207) (lf 3359067) (lf 6375858207) (lf 6375858207)) (node (lf 33539064487963) (lf 119860995244116) (lf 33539064487963) (lf 33539064487963)) (lf 114912858317001) (lf 7584178221))) (node (node (node (lf 1122439) (lf 2072701) (lf 1122439) (lf 1122439)) (node (lf 11745419427) (lf 12080021509) (lf 11745419427) (lf 11745419427)) (lf 35738356162593) (lf 1810525)) (node (node (lf 10403111059) (lf 3277079) (lf 10403111059) (lf 10403111059)) (node (lf 846773498580123812) (lf 11275477032) (lf 846773498580123812) (lf 846773498580123812)) (lf 47834058006599) (lf 1843297)) (node (node (lf 10404368998033204142098) (lf 3309887) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782356) (lf 116560312827956) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5167996997) (lf 66527500755045)) (node (node (lf 53330676293663) (lf 3514795) (lf 53330676293663) (lf 53330676293663)) (node (lf 103366643761306) (lf 16912449622) (lf 103366643761306) (lf 103366643761306)) (lf 5704933395) (lf 13429788193593710182444))) (node (node (node (lf 630813) (lf 14093884496544365527102) (lf 630813) (lf 630813)) (node (lf 89464347826477860678582280) (lf 15704342533) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 106115288670369) (lf 68725718556701)) (node (node (lf 117108525670547) (lf 3178785) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 15033573472) (lf 12819226795) (lf 12819226795)) (lf 57729796874309) (lf 141302345490593)) (node (node (lf 2214830107) (lf 3227975) (lf 2214830107) (lf 2214830107)) (node (lf 12819161239) (lf 123157785346106) (lf 12819161239) (lf 12819161239)) (lf 5436465227) (lf 66528037642281)) (node (node (lf 123708011454617) (lf 3228009) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723839311901) (lf 15033417824) (lf 68723839311901) (lf 68723839311901)) (lf 1531274456545656852) (lf 132507192090799))) (node (node (node (lf 9961593105864873607174) (lf 3293443) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 32438747488291) (lf 12080021511) (lf 32438747488291) (lf 32438747488291)) (lf 13356277955) (lf 139103322218701)) (node (node (lf 10671562903) (lf 3506473) (lf 10671562903) (lf 10671562903)) (node (lf 91882494649641645491191824) (lf 102264782405656) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128107668971721) (lf 7181492323)) (node (node (lf 12684894365) (lf 3211601) (lf 12684894365) (lf 12684894365)) (node (lf 11511308765289616048152) (lf 131954281152576) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 14966972619) (lf 7449960491)) (node (node (lf 11476983971) (lf 3482023) (lf 11476983971) (lf 11476983971)) (node (lf 139101174472877) (lf 16107110512) (lf 139101174472877) (lf 139101174472877)) (lf 1540282755446259734) (lf 132507191877809))))) (node (node (node (node (node (lf 286725) (lf 1153054011731804336) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 3506547) (lf 29140078370853) (lf 29140078370853)) (node (lf 9298023808194401697964) (lf 16912466044) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 123709622395033)) (node (node (lf 1433735) (lf 3482023) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 12886007872) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55530236715075) (lf 9298167940976811278492)) (node (node (lf 31337759301653) (lf 3260715) (lf 31337759301653) (lf 31337759301653)) (node (lf 132503030849705) (lf 119856968712216) (lf 132503030849705) (lf 132503030849705)) (lf 8560262142083443769480) (lf 106993846205060452603936802)) (node (node (lf 8117414157133615939732) (lf 3375445) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953526441) (lf 13422477384) (lf 12953526441) (lf 12953526441)) (lf 8781650092566125297862) (lf 61030076801067))) (node (node (node (lf 172037) (lf 8121024568) (lf 172037) (lf 172037)) (node (lf 8412490009117514285188) (lf 3441023) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 106115691405471) (lf 104576584825607806998102042)) (node (node (lf 1543675923) (lf 3293455) (lf 1543675923) (lf 1543675923)) (node (lf 368683) (lf 16107044871) (lf 368683) (lf 368683)) (lf 125908377215173) (lf 69825364451359)) (node (node (lf 7969822190145161576596) (lf 3227961) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11289668610479358230546) (lf 123156577386536) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 129206375243971) (lf 127558718357668)) (node (node (lf 14966595743) (lf 3178845) (lf 14966595743) (lf 14966595743)) (node (lf 94905178124558541550665754) (lf 131955623329876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 123709085556937) (lf 8389484589))) (node (node (node (lf 40134926082057) (lf 17181941948) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061863) (lf 13422862408) (lf 31339370061863) (lf 31339370061863)) (lf 11806208975238511067168) (lf 51133398294605)) (node (node (lf 29139004497941) (lf 3473689) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 12885426193) (lf 7449485359) (lf 7449485359)) (lf 56630687948871) (lf 1585320401457250336)) (node (node (lf 102814874558611) (lf 3522881) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447573) (lf 12080431156) (lf 103916265447573) (lf 103916265447573)) (lf 6241755205) (lf 62129454243881)) (node (node (lf 87045020344130017658339344) (lf 3424613) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738222026781) (lf 128657491050586) (lf 35738222026781) (lf 35738222026781)) (lf 6107586579) (lf 62129856897071))) (node (node (node (lf 1417373) (lf 141304157569248) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 1089656) (lf 128104984289447) (lf 128104984289447)) (lf 9445602264933327044768) (lf 123709890977997)) (node (node (lf 117110136348821) (lf 3178789) (lf 117110136348821) (lf 117110136348821)) (node (lf 8781505959783715651750) (lf 15704662122) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101532530700077023240) (lf 141302345441441)) (node (node (lf 4093911069) (lf 3457353) (lf 4093911069) (lf 4093911069)) (node (lf 1515577) (lf 12483231802) (lf 1515577) (lf 1515577)) (lf 6375989323) (lf 132506789388489)) (node (node (lf 8265006124671490523280) (lf 3195245) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 106115557187757) (lf 138553766936676) (lf 106115557187757) (lf 106115557187757)) (lf 120960776315076) (lf 1974385)))) (node (node (node (node (lf 286739) (lf 1153054011328954544) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 3187075) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808193998979228) (lf 123159866572952)) (node (node (lf 1695919) (lf 3211529) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 14228185172) (lf 129204227498147) (lf 129204227498147)) (lf 55531042054213) (lf 53332690034775)) (node (node (lf 10330428896601853558792) (lf 3309873) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132504104607917) (lf 128653061865496) (lf 132504104607917) (lf 132504104607917)) (lf 58829979623499) (lf 6778806309)) (node (node (lf 4228128799) (lf 3490133) (lf 4228128799) (lf 4228128799)) (node (lf 106115288703129) (lf 13422608456) (lf 106115288703129) (lf 106115288703129)) (lf 62128917192783) (lf 15973834922))) (node (node (node (lf 1220741) (lf 8389615675) (lf 1220741) (lf 1220741)) (node (lf 56627600613411) (lf 139269) (lf 56627600613411) (lf 56627600613411)) (lf 12819325087) (lf 122610245001371)) (node (node (lf 1812127763) (lf 3227925) (lf 1812127763) (lf 1812127763)) (node (lf 499757) (lf 16912449543) (lf 499757) (lf 499757)) (lf 8412670170696942895236) (lf 105785658228184424664121374)) (node (node (lf 1269787) (lf 3391803) (lf 1269787) (lf 1269787)) (node (lf 31339638579221) (lf 131952670539816) (lf 31339638579221) (lf 31339638579221)) (lf 129207314800843) (lf 13208364209916567371846)) (node (node (lf 12819095703) (lf 3211615) (lf 12819095703) (lf 12819095703)) (node (lf 105016045559979) (lf 14630469718) (lf 105016045559979) (lf 105016045559979)) (lf 8265082710607389065360) (lf 8389533773))) (node (node (node (lf 6198790635083801870468) (lf 140754468700348) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 26940786647049) (lf 1089622) (lf 26940786647049) (lf 26940786647049)) (lf 141300197744829) (lf 68725718605853)) (node (node (lf 83417800140907063963435012) (lf 3195163) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 14227767313) (lf 4228243495) (lf 4228243495)) (lf 109964519030918) (lf 141302345490653)) (node (node (lf 120407194820755) (lf 3424579) (lf 120407194820755) (lf 120407194820755)) (node (lf 101167217803412) (lf 138550545711156) (lf 101167217803412) (lf 101167217803412)) (lf 13758980293) (lf 66528037642341)) (node (node (lf 106113677910173) (lf 3359079) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860085) (lf 14630764634) (lf 68723570860085) (lf 68723570860085)) (lf 51132995624981) (lf 61030076833839))) (node (node (node (lf 253969) (lf 3162371) (lf 253969) (lf 253969)) (node (lf 6789194545579406164104) (lf 139271) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033730115) (lf 139103053766869)) (node (node (lf 1237015) (lf 3162407) (lf 1237015) (lf 1237015)) (node (lf 62126769446959) (lf 1187960) (lf 62126769446959) (lf 62126769446959)) (lf 128107668906183) (lf 9445746397716005126304)) (node (node (lf 6241624093) (lf 3244363) (lf 6241624093) (lf 6241624093)) (node (lf 31339638497305) (lf 116561118134336) (lf 31339638497305) (lf 31339638497305)) (lf 7449862223) (lf 131957033566408)) (node (node (lf 6644080675) (lf 3285391) (lf 6644080675) (lf 6644080675)) (node (lf 103916399665309) (lf 983142) (lf 103916399665309) (lf 103916399665309)) (lf 120960574849172) (lf 7584161841)))) (node (node (node (node (lf 1204359) (lf 811091) (lf 1204359) (lf 1204359)) (node (lf 99517413499043) (lf 3416479) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956091) (lf 51133398278171)) (node (node (lf 270353) (lf 3244301) (lf 270353) (lf 270353)) (node (lf 129205167055019) (lf 15033171975) (lf 129205167055019) (lf 129205167055019)) (lf 112713432342723) (lf 69825498701911)) (node (node (lf 119307280507029) (lf 3375413) (lf 119307280507029) (lf 119307280507029)) (node (lf 8855301943827497320592) (lf 10201579544) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 58829979607107) (lf 6778560549)) (node (node (lf 6375596059) (lf 3424599) (lf 6375596059) (lf 6375596059)) (node (lf 1531963) (lf 138551887888456) (lf 1531963) (lf 1531963)) (lf 101553310987325458780586000) (lf 7584178277))) (node (node (node (lf 188423) (lf 8255266907) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 10201636888) (lf 96218610196643) (lf 96218610196643)) (lf 35738356260897) (lf 999920078253801626)) (node (node (lf 5570256915) (lf 3162391) (lf 5570256915) (lf 5570256915)) (node (lf 11879686309) (lf 10200743953) (lf 11879686309) (lf 11879686309)) (lf 43435608825923) (lf 123160269373598)) (node (node (lf 50031738740763) (lf 3277117) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538930286613) (lf 102266661453876) (lf 33538930286613) (lf 33538930286613)) (lf 1053962173398212802) (lf 13208364209366475784230)) (node (node (lf 1318945) (lf 3408225) (lf 1318945) (lf 1318945)) (node (lf 104466222637226) (lf 15704342614) (lf 104466222637226) (lf 104466222637226)) (lf 5839167571) (lf 13429734147099646853164))) (node (node (node (lf 368657) (lf 1720444884832075838) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582308) (lf 15301910628) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 106115557105825) (lf 68725987057741)) (node (node (lf 99516071190675) (lf 3522845) (lf 99516071190675) (lf 99516071190675)) (node (lf 12819243183) (lf 14630469649) (lf 12819243183) (lf 12819243183)) (lf 44535120453701) (lf 123710025179297)) (node (node (lf 981871590655615122) (lf 3227973) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1564857) (lf 116560715481146) (lf 1564857) (lf 1564857)) (lf 14832738501) (lf 66527500738601)) (node (node (lf 106113677893785) (lf 3506535) (lf 106113677893785) (lf 106113677893785)) (node (lf 35738221977629) (lf 131956428636256) (lf 35738221977629) (lf 35738221977629)) (lf 1531274456545771540) (lf 69826438291503))) (node (node (node (lf 385055) (lf 3227907) (lf 385055) (lf 385055)) (node (lf 8560118009301034107016) (lf 10201653272) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6644359235) (lf 123709890928845)) (node (node (lf 10256524826167014998022) (lf 3408169) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 62126769446953) (lf 1187966) (lf 62126769446953) (lf 62126769446953)) (lf 114912455598217) (lf 7181475939)) (node (node (lf 12684861595) (lf 3457359) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023593) (lf 125357211287616) (lf 66524816023593) (lf 66524816023593)) (lf 14966989007) (lf 1925227)) (node (node (lf 6644129827) (lf 3408241) (lf 6644129827) (lf 6644129827)) (node (lf 106115557138605) (lf 15704457322) (lf 106115557138605) (lf 106115557138605)) (lf 1540282755446358086) (lf 132507192074449)))) (node (node (node (node (lf 1597587) (lf 991336) (lf 1597587) (lf 1597587)) (node (lf 125905692598437) (lf 3539325) (lf 125905692598437) (lf 125905692598437)) (lf 69823216705567) (lf 104576584825608357357961290)) (node (node (lf 1319057) (lf 3162383) (lf 1319057) (lf 1319057)) (node (lf 1053944579064430763) (lf 835591) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125907840311491) (lf 52232909938767)) (node (node (lf 119307280490633) (lf 3506485) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557187619) (lf 109962437656616) (lf 3557187619) (lf 3557187619)) (lf 113813212455107) (lf 15571132580)) (node (node (lf 86441664369572614550798358) (lf 3391835) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 33539064422427) (lf 123159530176596) (lf 33539064422427) (lf 33539064422427)) (lf 123709085573325) (lf 8389484645))) (node (node (node (lf 1237127) (lf 8389369917) (lf 1237127) (lf 1237127)) (node (lf 783718705347707014) (lf 12080685108) (lf 783718705347707014) (lf 783718705347707014)) (lf 35738222010401) (lf 53332555817045)) (node (node (lf 84672462880915) (lf 3293463) (lf 84672462880915) (lf 84672462880915)) (node (lf 1433647) (lf 12080021521) (lf 1433647) (lf 1433647)) (lf 56630151028807) (lf 53332555735073)) (node (node (lf 10404369013426501148690) (lf 3350935) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11363446580124630417428) (lf 12080300084) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6241755211) (lf 57731273498697)) (node (node (lf 35736342732825) (lf 3195235) (lf 35736342732825) (lf 35736342732825)) (node (lf 104466155389082) (lf 1032278) (lf 104466155389082) (lf 104466155389082)) (lf 6107619411) (lf 1957999))) (node (node (node (lf 630829) (lf 141304224686305) (lf 630829) (lf 630829)) (node (lf 89464347826477860678565896) (lf 15704563818) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7121298999747529801888) (lf 105180088500219139439820828)) (node (node (lf 117110136283283) (lf 3211553) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 15301640209) (lf 16040452267) (lf 16040452267)) (lf 12101532530700077023300) (lf 141302345474265)) (node (node (lf 1946378261) (lf 3342663) (lf 1946378261) (lf 1946378261)) (node (lf 1564839) (lf 125356808634426) (lf 1564839) (lf 1564839)) (lf 5436465223) (lf 62129453998121)) (node (node (lf 7084274890716363292816) (lf 3260777) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723570810925) (lf 15301656676) (lf 68723570810925) (lf 68723570810925)) (lf 121510599237829) (lf 131957436268750))) (node (node (node (lf 1302673) (lf 3326211) (lf 1302673) (lf 1302673)) (node (lf 58827026554915) (lf 12080701492) (lf 58827026554915) (lf 58827026554915)) (lf 13624713411) (lf 139103322218653)) (node (node (lf 10671546515) (lf 3522857) (lf 10671546515) (lf 10671546515)) (node (lf 97318524526761) (lf 105563317338136) (lf 97318524526761) (lf 97318524526761)) (lf 8560262142083443769540) (lf 6913024067)) (node (node (lf 14832378013) (lf 3244369) (lf 14832378013) (lf 14832378013)) (node (lf 11511308769138242289688) (lf 12885884992) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 16040714443) (lf 7181459531)) (node (node (lf 93469629776035) (lf 3359091) (lf 93469629776035) (lf 93469629776035)) (node (lf 139101174472861) (lf 138554572243056) (lf 139101174472861) (lf 139101174472861)) (lf 12617996332616565440534) (lf 141303419314385))))) (node (node (node (node (node (lf 155655) (lf 1085498367650955440) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 3539315) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401697948) (lf 123159866671304)) (node (node (lf 1695879) (lf 3514795) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 13422362631) (lf 102816082665643) (lf 102816082665643)) (lf 46734412128323) (lf 9298154428528259072156)) (node (node (lf 18143619768329) (lf 3309867) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607919) (lf 123155503644696) (lf 132504104607919) (lf 132504104607919)) (lf 8560262142083443753096) (lf 1876069)) (node (node (lf 1302559) (lf 3391829) (lf 1302559) (lf 1302559)) (node (lf 12953526425) (lf 119860189937736) (lf 12953526425) (lf 12953526425)) (lf 1712209) (lf 109412288176132714901618730))) (node (node (node (lf 303109) (lf 8523849851) (lf 303109) (lf 303109)) (node (lf 8412526037914533249156) (lf 3473791) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12953575599) (lf 122610379350219)) (node (node (lf 1812111379) (lf 3326223) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 16107233392) (lf 3288703013) (lf 3288703013)) (lf 125908377247941) (lf 69825364418639)) (node (node (lf 7969822186296669536392) (lf 3277113) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482805) (lf 125355600674856) (lf 1482805) (lf 1482805)) (lf 129207314784459) (lf 61029942616163)) (node (node (lf 10671579287) (lf 3195229) (lf 10671579287) (lf 10671579287)) (node (lf 94905178124558541550600218) (lf 14228062292) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 132505178579145) (lf 8389533797))) (node (node (node (lf 79791760533807327459983364) (lf 140754468700348) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128487) (lf 14227767301) (lf 57727649128487) (lf 57727649128487)) (lf 11806208974138999439392) (lf 68725718605909)) (node (node (lf 46731190542357) (lf 3490073) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 12886089792) (lf 3154468903) (lf 3154468903)) (lf 98530627489893313900199942) (lf 1585320401323032608)) (node (node (lf 120407060603027) (lf 3547567) (lf 120407060603027) (lf 120407060603027)) (node (lf 103915996881045) (lf 128654940913716) (lf 103915996881045) (lf 103915996881045)) (lf 630853) (lf 66527500755017)) (node (node (lf 87046200935750735069642768) (lf 3457381) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 68723839311931) (lf 131956025983066) (lf 68723839311931) (lf 68723839311931)) (lf 102157552558725185994768402) (lf 69826572574799))) (node (node (node (lf 1679517) (lf 141304157569216) (lf 1679517) (lf 1679517)) (node (lf 97318121808009) (lf 16912449541) (lf 97318121808009) (lf 97318121808009)) (lf 9445602263833815416992) (lf 139103322218715)) (node (node (lf 6641530511650192507012) (lf 3195173) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 16107044881) (lf 1450033) (lf 1450033)) (lf 12101532530700077006856) (lf 9445746397716005191888)) (node (node (lf 6241394717) (lf 3490121) (lf 6241394717) (lf 6241394717)) (node (lf 35737953542185) (lf 138550948364346) (lf 35737953542185) (lf 35737953542185)) (lf 7449731147) (lf 132506789388457)) (node (node (lf 1335331) (lf 3309933) (lf 1335331) (lf 1335331)) (node (lf 106115557187741) (lf 15301853284) (lf 106115557187741) (lf 106115557187741)) (lf 990910679573102740) (lf 7584211049)))) (node (node (node (node (lf 548883) (lf 1007715) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 3219847) (lf 95119098552483) (lf 95119098552483)) (lf 1564735) (lf 1794139)) (node (node (lf 927837191354318982) (lf 3227913) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167038635) (lf 704519) (lf 129205167038635) (lf 129205167038635)) (lf 55531042086981) (lf 69825498701915)) (node (node (lf 10330428900450345598984) (lf 3162419) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132504104607913) (lf 131951596797976) (lf 132504104607913) (lf 132504104607913)) (lf 50033081278531) (lf 7047258181)) (node (node (lf 6375612447) (lf 3539285) (lf 6375612447) (lf 6375612447)) (node (lf 101716973658265) (lf 128656283091016) (lf 101716973658265) (lf 101716973658265)) (lf 53331750395977) (lf 130857655943338))) (node (node (node (lf 1351813) (lf 8523833451) (lf 1351813) (lf 1351813)) (node (lf 56628003282983) (lf 1187845) (lf 56628003282983) (lf 56628003282983)) (lf 864796144299262110) (lf 122060556427466)) (node (node (lf 3422740499) (lf 3277077) (lf 3422740499) (lf 3422740499)) (node (lf 11879686315) (lf 16912539772) (lf 11879686315) (lf 11879686315)) (lf 8412670172895966150788) (lf 123710025195727)) (node (node (lf 32437673631771) (lf 3440955) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661834789) (lf 11275272232) (lf 33538661834789) (lf 33538661834789)) (lf 129207314768067) (lf 13208364209916567371814)) (node (node (lf 14966579351) (lf 3318163) (lf 14966579351) (lf 14966579351)) (node (lf 105016045559963) (lf 15033172054) (lf 105016045559963) (lf 105016045559963)) (lf 8855378520966094717072) (lf 8389533741))) (node (node (node (lf 7379382255801213173892) (lf 69827243532351) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57727649128485) (lf 15033171973) (lf 57727649128485) (lf 57727649128485)) (lf 106115691389105) (lf 53332555767885)) (node (node (lf 83418980732527781374738436) (lf 3244315) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449468967) (lf 14228267092) (lf 7449468967) (lf 7449468967)) (lf 113263121064070) (lf 123710025212065)) (node (node (lf 120409073901723) (lf 3457347) (lf 120409073901723) (lf 120409073901723)) (node (lf 103366241058964) (lf 12080627764) (lf 103366241058964) (lf 103366241058964)) (lf 14832738507) (lf 62129454227529)) (node (node (lf 106113677910169) (lf 3408231) (lf 106113677910169) (lf 106113677910169)) (node (lf 68723570860077) (lf 125359358771296) (lf 68723570860077) (lf 68723570860077)) (lf 46734814781461) (lf 69826438324303))) (node (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (node (lf 8560118009301034123428) (lf 1187847) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 6644342851) (lf 121510733455517)) (node (node (lf 47830433718291) (lf 3211559) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737416605737) (lf 16912449553) (lf 35737416605737) (lf 35737416605737)) (lf 119310502125705) (lf 9445746397715736690848)) (node (node (lf 85837127663781805736280084) (lf 3260747) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 66524279119913) (lf 12885606464) (lf 66524279119913) (lf 66524279119913)) (lf 100949364644900102929465414) (lf 131957033566376)) (node (node (lf 2886000675) (lf 3309935) (lf 2886000675) (lf 2886000675)) (node (lf 139100906021045) (lf 16912449638) (lf 139100906021045) (lf 139100906021045)) (lf 990910679573102740) (lf 7583965233)))) (node (node (node (node (lf 1335431) (lf 811059) (lf 1335431) (lf 1335431)) (node (lf 125905692565667) (lf 3441021) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956079) (lf 51133398212635)) (node (node (lf 401425) (lf 3260685) (lf 401425) (lf 401425)) (node (lf 129205167022243) (lf 15033491552) (lf 129205167022243) (lf 129205167022243)) (lf 117111478853827) (lf 53332690001951)) (node (node (lf 88520954912905) (lf 3391797) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855301943827497287824) (lf 98967321215016) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 12175256455500821782594) (lf 13134550210374361710628)) (node (node (lf 4228112407) (lf 3473751) (lf 4228112407) (lf 4228112407)) (node (lf 34638710399019) (lf 13422805064) (lf 34638710399019) (lf 34638710399019)) (lf 101553901283135817486237712) (lf 8389533803))) (node (node (node (lf 319495) (lf 8255266875) (lf 319495) (lf 319495)) (node (lf 11342766243) (lf 11274616837) (lf 11342766243) (lf 11342766243)) (lf 35738356228145) (lf 120960977551514)) (node (node (lf 10134659219) (lf 3211543) (lf 10134659219) (lf 10134659219)) (node (lf 12685025453) (lf 10201735192) (lf 12685025453) (lf 12685025453)) (lf 47833655337027) (lf 123160269275294)) (node (node (lf 50031738707987) (lf 3162431) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339638464533) (lf 105565196386356) (lf 31339638464533) (lf 31339638464533)) (lf 1679437) (lf 1908841)) (node (node (lf 35736342749209) (lf 3440993) (lf 35736342749209) (lf 35736342749209)) (node (lf 104466222637210) (lf 16107044950) (lf 104466222637210) (lf 104466222637210)) (lf 6107603027) (lf 13429788193594112835628))) (node (node (node (lf 630801) (lf 1720444884831944766) (lf 630801) (lf 630801)) (node (lf 89464347790445215167578120) (lf 835589) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 141300197728433) (lf 68725987057693)) (node (node (lf 117108257235091) (lf 3490079) (lf 117108257235091) (lf 117108257235091)) (node (lf 16040468655) (lf 14630920282) (lf 16040468655) (lf 16040468655)) (lf 57729259987013) (lf 141302345490641)) (node (node (lf 981886983952629915) (lf 3342661) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1515687) (lf 12482953274) (lf 1515687) (lf 1515687)) (lf 990906280989769924) (lf 57731139051561)) (node (node (lf 123705863938201) (lf 3539303) (lf 123705863938201) (lf 123705863938201)) (node (lf 68723839311925) (lf 15033368672) (lf 68723839311925) (lf 68723839311925)) (lf 1531270608053633044) (lf 110620845065368920025317422))) (node (node (node (lf 647199) (lf 3252619) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 11274616839) (lf 1400875) (lf 1400875)) (lf 6644392003) (lf 139103322218709)) (node (node (lf 10256777031044682629126) (lf 3424553) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 91880723694654925561987088) (lf 92369177608216) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128107668906181) (lf 6778806339)) (node (node (lf 14832345243) (lf 3490127) (lf 14832345243) (lf 14832345243)) (node (lf 66524816023577) (lf 12885737536) (lf 66524816023577) (lf 66524816023577)) (lf 16040730831) (lf 7449960547)) (node (node (lf 11208532131) (lf 3441009) (lf 11208532131) (lf 11208532131)) (node (lf 106115557138589) (lf 138554169589866) (lf 106115557138589) (lf 106115557138589)) (lf 1540282755446358038) (lf 132507192074417)))) (node (node (node (node (lf 1597603) (lf 8121024568) (lf 1597603) (lf 1597603)) (node (lf 125906229469349) (lf 3359103) (lf 125906229469349) (lf 125906229469349)) (lf 11732417495893935505438) (lf 104576584825608357357961242)) (node (node (lf 1450129) (lf 3211535) (lf 1450129) (lf 1450129)) (node (lf 1053944579064422562) (lf 1106022) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 125908377182403) (lf 69825364451415)) (node (node (lf 119309428007061) (lf 3522869) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187603) (lf 116559507521576) (lf 3557187603) (lf 3557187603)) (lf 120410416455883) (lf 127558718357668)) (node (node (lf 10805829787) (lf 3440987) (lf 10805829787) (lf 10805829787)) (node (lf 34638576115739) (lf 125358553464916) (lf 34638576115739) (lf 34638576115739)) (lf 123709085573321) (lf 7181475917))) (node (node (node (lf 1368199) (lf 1711436586065559612) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 12482723845) (lf 1384489) (lf 1384489)) (lf 11806208975238779568176) (lf 53332555817037)) (node (node (lf 1220629) (lf 3375385) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 12080783412) (lf 3288719403) (lf 3288719403)) (lf 56630687899719) (lf 1585320401457348688)) (node (node (lf 87421711769747) (lf 3375425) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464594523139899412) (lf 119858847760436) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 630859) (lf 57731273498665)) (node (node (lf 53328528777241) (lf 3228003) (lf 53328528777241) (lf 53328528777241)) (node (lf 1548349) (lf 123159932829786) (lf 1548349) (lf 1548349)) (lf 5839151171) (lf 62129856929895))) (node (node (node (lf 9887797121271134814212) (lf 141304224686273) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 97318121824421) (lf 16107044869) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933595545776) (lf 105181121531399715726917660)) (node (node (lf 99516339658901) (lf 3277089) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 15302008932) (lf 12819226791) (lf 12819226791)) (lf 12101424440460528091144) (lf 123709890896033)) (node (node (lf 4093878299) (lf 3375433) (lf 4093878299) (lf 4093878299)) (node (lf 1564823) (lf 12483084346) (lf 1564823) (lf 1564823)) (lf 6376005711) (lf 66527500509225)) (node (node (lf 8264866511433774596240) (lf 3391851) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570810909) (lf 128658162139236) (lf 68723570810909) (lf 68723570810909)) (lf 121510599237781) (lf 131957436268718))) (node (node (node (lf 1433745) (lf 3350935) (lf 1433745) (lf 1433745)) (node (lf 58827831894059) (lf 12482723847) (lf 58827831894059) (lf 58827831894059)) (lf 111063963566275) (lf 139103053717709)) (node (node (lf 711652314142883974) (lf 3162411) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 106114751783085) (lf 109961363914776) (lf 106114751783085) (lf 106114751783085)) (lf 7969930299079227113608) (lf 6913024035)) (node (node (lf 12684861589) (lf 3342673) (lf 12684861589) (lf 12684861589)) (node (lf 12953526453) (lf 138551351017536) (lf 12953526453) (lf 12953526453)) (lf 14966972615) (lf 7181459499)) (node (node (lf 1351717) (lf 3391859) (lf 1351717) (lf 1351717)) (node (lf 139100905971885) (lf 16107159664) (lf 139100905971885) (lf 139100905971885)) (lf 123709622493385) (lf 141303419314353))))) (node (node (node (node (node (lf 286727) (lf 1153054011731607728) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 3252619) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401632412) (lf 123159866671256)) (node (node (lf 1433759) (lf 3547567) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 13422878792) (lf 129204361732267) (lf 129204361732267)) (lf 55531042021443) (lf 9298167940976408625308)) (node (node (lf 31338296188951) (lf 3178801) (lf 31338296188951) (lf 31338296188951)) (node (lf 106114751766697) (lf 125354526933016) (lf 106114751766697) (lf 106114751766697)) (lf 1663051) (lf 57731139264581)) (node (node (lf 2214846491) (lf 3424597) (lf 2214846491) (lf 2214846491)) (node (lf 12416524441) (lf 123158724870216) (lf 12416524441) (lf 12416524441)) (lf 53331750412361) (lf 131407411765419))) (node (node (node (lf 565253) (lf 8389615723) (lf 565253) (lf 565253)) (node (lf 8412526040113556504708) (lf 3506559) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12953575583) (lf 122610379350171)) (node (node (lf 3422724115) (lf 3178773) (lf 3422724115) (lf 3422724115)) (node (lf 401453) (lf 983047) (lf 401453) (lf 401453)) (lf 7822338331541218279556) (lf 69825364418591)) (node (node (lf 7969822190145161576584) (lf 3309881) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538930286643) (lf 11275124776) (lf 33538930286643) (lf 33538930286643)) (lf 120410416439491) (lf 57731273482311)) (node (node (lf 12819095707) (lf 3277149) (lf 12819095707) (lf 12819095707)) (node (lf 94905178115550791936065562) (lf 138552693194836) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 132506252353741) (lf 7584129101))) (node (node (node (lf 79791760605864921497911300) (lf 140754468700348) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 14228168788) (lf 57728185999399) (lf 57728185999399)) (lf 106115691421873) (lf 51133398294557)) (node (node (lf 46732801155093) (lf 3522841) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 13422362641) (lf 4228243499) (lf 4228243499)) (lf 98531217785703672605851654) (lf 123710025212121)) (node (node (lf 120409073885339) (lf 3359043) (lf 120409073885339) (lf 120409073885339)) (node (lf 103366442524836) (lf 131953475846196) (lf 103366442524836) (lf 103366442524836)) (lf 761933) (lf 66527500754985)) (node (node (lf 87046201075363972919820304) (lf 3506533) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 33539064504365) (lf 14630715482) (lf 33539064504365) (lf 33539064504365)) (lf 1744981) (lf 69826572574767))) (node (node (node (lf 1679533) (lf 141304157438144) (lf 1679533) (lf 1679533)) (node (lf 128104984289445) (lf 16912523388) (lf 128104984289445) (lf 128104984289445)) (lf 1597507) (lf 123709890977949)) (node (node (lf 7822122132367603810436) (lf 3227941) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622121) (lf 16107315312) (lf 35737416622121) (lf 35737416622121)) (lf 119310502125765) (lf 8302034753247350751392)) (node (node (lf 4093878293) (lf 3162443) (lf 4093878293) (lf 4093878293)) (node (lf 35737953542169) (lf 12483280954) (lf 35737953542169) (lf 35737953542169)) (lf 6375989319) (lf 128108474212521)) (node (node (lf 2617548835) (lf 3342701) (lf 2617548835) (lf 2617548835)) (node (lf 139101174472891) (lf 15704342630) (lf 139101174472891) (lf 139101174472891)) (lf 120960776315028) (lf 62129856913489)))) (node (node (node (node (lf 548899) (lf 1007699) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 3375485) (lf 99517145063587) (lf 99517145063587)) (lf 35738356244527) (lf 52233044189211)) (node (node (lf 1187857) (lf 3178765) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 1106006) (lf 102816082649251) (lf 102816082649251)) (lf 97926090784102505085681668) (lf 53332690034719)) (node (node (lf 10330428900450345582600) (lf 3227955) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 7084346957107568115856) (lf 10201530392) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 58829174300739) (lf 7047258149)) (node (node (lf 2080595991) (lf 3359063) (lf 2080595991) (lf 2080595991)) (node (lf 106115288604825) (lf 131954818023496) (lf 106115288604825) (lf 106115288604825)) (lf 62128917192781) (lf 15772237994))) (node (node (node (lf 1613957) (lf 8523833435) (lf 1613957) (lf 1613957)) (node (lf 56628003266595) (lf 1187973) (lf 56628003266595) (lf 56628003266595)) (lf 1581121) (lf 999920078253801626)) (node (node (lf 5570224147) (lf 3293461) (lf 5570224147) (lf 5570224147)) (node (lf 11611234469) (lf 1032199) (lf 11611234469) (lf 11611234469)) (lf 8412670172896167501956) (lf 123710025195679)) (node (node (lf 50031738724379) (lf 3506491) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661834773) (lf 138549740404776) (lf 33538661834773) (lf 33538661834773)) (lf 981897982156300482) (lf 13208337187768711561254)) (node (node (lf 14966841503) (lf 3342687) (lf 14966841503) (lf 14966841503)) (node (lf 103916399583387) (lf 15301640278) (lf 103916399583387) (lf 103916399583387)) (lf 8855446076609906966672) (lf 8389435469))) (node (node (node (lf 7379454313395251101828) (lf 69826438225983) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 31338833158153) (lf 15033475168) (lf 31338833158153) (lf 31338833158153)) (lf 141300197744825) (lf 68725987057749)) (node (node (lf 83418980840616371454885892) (lf 3277083) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 7449600047) (lf 704529) (lf 7449600047) (lf 7449600047)) (lf 113263053914246) (lf 123710025179345)) (node (node (lf 120409073868947) (lf 3178821) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163456660) (lf 105565599039546) (lf 846777897163456660) (lf 846777897163456660)) (lf 14027432133) (lf 62129454227497)) (node (node (lf 123705863954585) (lf 3424615) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723570860061) (lf 15033221216) (lf 68723570860061) (lf 68723570860061)) (lf 51132995510293) (lf 69826438324271))) (node (node (node (lf 647185) (lf 3195139) (lf 647185) (lf 647185)) (node (lf 8560118005452542083208) (lf 1187975) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 5033746499) (lf 139103053766861)) (node (node (lf 47830836387863) (lf 3227943) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695672361) (lf 16912621692) (lf 62125695672361) (lf 62125695672361)) (lf 119311039013061) (lf 9445746396616225063072)) (node (node (lf 10805813403) (lf 3342667) (lf 10805813403) (lf 10805813403)) (node (lf 66524279119897) (lf 119859653066816) (lf 66524279119897) (lf 66524279119897)) (lf 14027448523) (lf 128108407095464)) (node (node (lf 3422871587) (lf 3342703) (lf 3422871587) (lf 3422871587)) (node (lf 139100906021037) (lf 1032294) (lf 139100906021037) (lf 139100906021037)) (lf 52232641470535) (lf 13577312605488242360368)))) (node (node (node (node (lf 1597575) (lf 679987) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 3473789) (lf 125906229436579) (lf 125906229436579)) (lf 69823350956063) (lf 52232909905947)) (node (node (lf 663569) (lf 3293453) (lf 663569) (lf 663569)) (node (lf 837765199746654370) (lf 15301640199) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907571876035) (lf 69825498701903)) (node (node (lf 101715631349909) (lf 3424565) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855301943827363070096) (lf 102265856147496) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 12175328513094859710530) (lf 128108474179749)) (node (node (lf 6375596055) (lf 3490135) (lf 6375596055) (lf 6375596055)) (node (lf 34638710399003) (lf 14227783764) (lf 34638710399003) (lf 34638710399003)) (lf 101553901350691461298487312) (lf 7584178253))) (node (node (node (lf 581639) (lf 8255135803) (lf 581639) (lf 581639)) (node (lf 11745435815) (lf 11275378728) (lf 11745435815) (lf 11745435815)) (lf 35738356228129) (lf 122060489179290)) (node (node (lf 10403094675) (lf 3227927) (lf 10403094675) (lf 10403094675)) (node (lf 12684992677) (lf 11274616849) (lf 12684992677) (lf 12684992677)) (lf 56629748359235) (lf 122610177917086)) (node (node (lf 10404224882845128286226) (lf 3277119) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608782372) (lf 109963242962996) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436448843) (lf 62129454243941)) (node (node (lf 53328528793625) (lf 3490145) (lf 53328528793625) (lf 53328528793625)) (node (lf 855787295844155546) (lf 983126) (lf 855787295844155546) (lf 855787295844155546)) (lf 5704933443) (lf 13429788190295175299116))) (node (node (node (lf 368669) (lf 1720444884026638398) (lf 368669) (lf 368669)) (node (lf 89464347826474012186542088) (lf 1089638) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 141300197728417) (lf 68725718556749)) (node (node (lf 99516339626131) (lf 3522847) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 15033171985) (lf 11745452199) (lf 11745452199)) (lf 57729796874311) (lf 123710025113761)) (node (node (lf 1286173) (lf 3162439) (lf 1286173) (lf 1286173)) (node (lf 1515671) (lf 119859250413626) (lf 1515671) (lf 1515671)) (lf 1695823) (lf 66528037642313)) (node (node (lf 123708011454621) (lf 3178857) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723839311917) (lf 138553498501216) (lf 68723839311917) (lf 68723839311917)) (lf 12544200348022960848916) (lf 132507192090831))) (node (node (node (lf 647215) (lf 3260675) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 11275395112) (lf 58827831877675) (lf 58827831877675)) (lf 97322144410151951708749891) (lf 123709890928797)) (node (node (lf 10268893331) (lf 3457321) (lf 10268893331) (lf 10268893331)) (node (lf 91882494582086001678942224) (lf 98966247473176) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128106595131529) (lf 6778806307)) (node (node (lf 10805813397) (lf 3178833) (lf 10805813397) (lf 10805813397)) (node (lf 66524279021593) (lf 128655746220096) (lf 66524279021593) (lf 66524279021593)) (lf 13893198023) (lf 7449960523)) (node (node (lf 11476967587) (lf 3457393) (lf 11476967587) (lf 11476967587)) (node (lf 139101174472885) (lf 15704506474) (lf 139101174472885) (lf 139101174472885)) (lf 1540278906820018198) (lf 141303419363537)))) (node (node (node (node (lf 873787397950718084) (lf 991288) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229502117) (lf 3383707) (lf 125906229502117) (lf 125906229502117)) (lf 12953575611) (lf 104576584825608357357895706)) (node (node (lf 1712273) (lf 3244303) (lf 1712273) (lf 1712273)) (node (lf 1417261) (lf 15704342535) (lf 1417261) (lf 1417261)) (lf 117111747322053) (lf 52232909938719)) (node (node (lf 6789122479188201341064) (lf 3178809) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3959840803) (lf 11274993704) (lf 3959840803) (lf 3959840803)) (lf 129206509478091) (lf 127558718357668)) (node (node (lf 10805829783) (lf 3490139) (lf 10805829783) (lf 10805829783)) (node (lf 32439015923739) (lf 14227914836) (lf 32439015923739) (lf 32439015923739)) (lf 132505178595529) (lf 7181475885))) (node (node (node (lf 1630343) (lf 141304224522429) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 12483338298) (lf 26940786663461) (lf 26940786663461)) (lf 11806208975238779568160) (lf 68725987057755)) (node (node (lf 29138736029715) (lf 3408153) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 12482723857) (lf 3288719399) (lf 3288719399)) (lf 56630151012419) (lf 1585320401457348640)) (node (node (lf 102815008792731) (lf 3408193) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608667668) (lf 123157382692916) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436448837) (lf 66528037642343)) (node (node (lf 53330676293661) (lf 3375461) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222026805) (lf 125358956118106) (lf 35738222026805) (lf 35738222026805)) (lf 5839151123) (lf 69826572574827))) (node (node (node (lf 1286289) (lf 141304224555201) (lf 1286289) (lf 1286289)) (node (lf 92919941079177) (lf 16107217008) (lf 92919941079177) (lf 92919941079177)) (lf 9445602264933595545760) (lf 105181121517887267174711324)) (node (node (lf 117108525703317) (lf 3293473) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 835601) (lf 16040452263) (lf 16040452263)) (lf 99135754491495030974873608) (lf 141302345474209)) (node (node (lf 6241361947) (lf 3408201) (lf 6241361947) (lf 6241361947)) (node (lf 1368215) (lf 128655343566906) (lf 1368215) (lf 1368215)) (lf 7449747535) (lf 108807456308923179341512744)) (node (node (lf 8265006124671624773776) (lf 3457387) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 95507501207548606221221916) (lf 131956697071716) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 119311307415701) (lf 131957436039342))) (node (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (node (lf 58827831861283) (lf 12483354682) (lf 58827831861283) (lf 58827831861283)) (lf 1613893) (lf 139103053717661)) (node (node (lf 1253401) (lf 3195179) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 116558433779736) (lf 132503030849709) (lf 132503030849709)) (lf 8560226109437932765320) (lf 7181459523)) (node (node (lf 14832345237) (lf 3162451) (lf 14832345237) (lf 14832345237)) (node (lf 12416622761) (lf 12885934144) (lf 12416622761) (lf 12416622761)) (lf 16040714439) (lf 7181262891)) (node (node (lf 29139809902627) (lf 3424627) (lf 29139809902627) (lf 29139809902627)) (node (lf 139100905971869) (lf 16912449656) (lf 139100905971869) (lf 139100905971869)) (lf 123709622493337) (lf 132506789224625))))))
set_option maxRecDepth 524288 in
private def p2464015 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22144c58da69a6b34d46d34db9840a0cfa63fc20518fd36de4c7888913621afa6d8c1c10d7d311e0758acd15a21a2431c809b013236c455e8aeb188e02f40638ab51b2604a26d8cdb715d603ac56885b30bea263c44489830ba211fc6d8801b01ee2ad46dc8dbb1592122c56e834b043a2ae41bb8db49b77027c04c807f14de133c27e4db9813e02641b1837f10422ae439a875d0a0a2b226d8c09b013201ec5378db101f936de0758ad1017a311e2d98c469b6b1d744104db38a062b226d8c38102510d460908351025136be2d985d09b5b1eec3954dab8f7e21426d4c7511035369e2d985d29b4b06dc3614da380c2017c2ee86809b4314c431b4943945210fc443c8871285367e3e4872a9b3b1a4c4284d9b8e72206a6ccc7351035365e3e4872c9b2b0df42324d9386c6207a6c8c5bd10d9363e344862c9b1b19446c5c5b70b7230ba6c4c66b1081361e3dd88049b0b0044476886f941a21ba61cc1bf11df30e403c487580f2227c43a88ef0461360e3c2853d0a29360606183389aff031c6604d7d86d20c641df8336911f223c02e4d7b8b6635e606385d29aef0dbc40f4d75863a21b261ac47f09fd21b64368c349ae712f42f94d7186c60ef42328ac49adf286464c85d29adb0f5441e4d6b818e0ce24f6c0790faa228c4d689ec9ad309dc13f861d0c3604bc09a85130a1630ba4b3ca0b12cd101623d854b0959100e20280630805359e42e8cb3908632cc64d4d658de22faa6b1c5a71015326e1fd8c9a9abf357c6b0c6791081357e42088430cf6326a6aecc570a5d356e2a984a69ab3154c2564d5794861d2452b4d559082210c1fc8c3c9aa70dac021810e9aa31a345e34c3d8ce230f26a7c38f03b2049a6a6c6030dd934f61fb8348922b34f448a4d4b861a11726a4c369103d351e108871a90ff21fc4d986be92c727e44b14d458eae2082680c4a30bd929666808a589a870adc0344c7198e21caa6a0cc85141d34fe3e08c9c9a7b284c4794d3b8d2633fc69ccc6d0be534de50489929a6b31142f94d33943e263a698cc5f137d34be0d981269a1b2984696837706de28d46868a38926f01e420e88a113d624da696c81f14c134ae1fe88429a5312f43954d27843a3282676c55d19d9329e1c48ca69a4b19d44204cb7804e008c65b4d2387c20d1a690c389061a116a452c9af10fb01e443e88a49a3f0f2c1d149cb9396287c4ae4d1d8b761a2c30e4cf599ea176268dc985142626ca440c88112c134663e888509a2f0fb44244d1587ee211247dc88711f523d650488f49a27307c41e4cf199e20cfa688ca1d111226fc38a4d0d9a1a2952687c069094a1c82686c81b0e6a1ce46548a50983f307c48b4c7198e2274a685cc1f130d34263e08d078de21caa682c6f10e5d340e37887c10e6e1cb2680c79b14a133fe349885499fb214467dcc85136133e667588be99ef0b740464cf5930e1b14440c881136933ce4c5883d110a286261fcc3f143933c6675893e99df1a5c3618ced8abe2142675ca13122933a63a2882099cf16a4672c7691015270650989c0918b26e44624ce38f921cca670c49f0bc5337e48388c99416232266ec8550ad6214a66dc07902722274465ca0d1195334e669891299b3146c23e4cd78be615a44284cd58f8a2142669c889143a2152668c3f706fa117a667c30d08c533361f683b499970d143904cc9804e008c6604cc7843a1d9c38d4cc590b62102661c4a500d133062d985d491ef0f1441e4883910623da65fc8191226287c4fd4cbd87ce0ed265dc3e7108532e624c85e2996f193c2ec4cb5911228744284cb38cfa2102508ca13142132c6642891298cf009c0118c66995f1a3442a4cad843a0d1a655c3ed108532a610e871a994f0c342324ca58a5a18da651c6610c612476443891c99431d9438d4c9f861a09c264ec889143a214a64dc3f900d13266442898a992f21fc4e08714992b1c54649c5d5138b27144fc898899230cec647c98b191b26e448d4c8b94262612644cc8512b9321e2518722990b287c50e4c838c7e20f2640c4bb0e5531fe378871498fb281c4774c7b874224a6444892898f319d44234c77804a008c19d4c758ec631ce251850498e313844b2c88512c931be26185f30ad61caa636c9931412288a635c89f12b3281c4ac4c698df2206234dc5bb0d36130c2f94c6586fa3192633c5b50ba931961fb846498c70fdc421490393d6240a630c31907960cda62fca1f139531762a9806898b7122c38a4c5987e601a262bc54d10811e4614a879098ab1bcc3c24c5388fe17424e8c9f913a1314605e85d29887223c6214c4f876a06bc3184c4d829e18c2625c8831389312624585d0988f17d42e98c45987e263a621c7a900b921c643880c110de0042620c0c10ba530fe4448982987b19bc0344c3b8af61e3a61cc89d186f01744388890986b21ac0084c338a5a1e3a618c0c9185f004402e886b1416223a616ca0b10d530ae4b38a0b12ed30a61f78848984f0f841da4c258992149c23e4c23802201e44378a0d1139308644e8078983f220450a4c1d88f61e2260dc387024d306639f881c982f07f43904c15893a1c82609c4a30e31304607085e8981f2dd4606cb7918171cfc40d471f843a1c7a604cb430e7e2d1a603cb9f0e7e2e8a602cc0517c22fac39b8bf8980b30145ed873f17bd301639c874b17d1) (q (ReplayFast.packedGroup 6 0xce2742c1690671225e02e89ad112d3a0e34e8e818b7617ca73fc17f0dcd39f631f8b989cf728444c84e79861a1da4401486f90de00424a9ca0712a539de14983b29ceb07f43914e73877a0eca738c97912a328344a849939412264c2fa4e6f816e05c40744e6d83ee089a735c049023d39a631c88489ccf07e41d94e6580921412731c2af076539863cd8ba09cbf1284391471d84221c7272ec5a51015396e3e488509cb30a541d94e5788fe1c52725c4970e3138ee2588e4a9c732b345238383173e2e947268735180e1ce43a28e3b173a2e0471e8b391c72394272ac19d02de077271cc30d0092074c139821b1c71394e0d986c29ca335dc57f4e4f8c121b92721ce430e55393640d8ba49c97161427e4e4984ea0eea723c30d100539162dd8b989c87204c2fb480990c216a44044e418b52202a71fc4c9092e140271ec38307c232b271dcb9f159a291c39a8c070e721d1c3a28b9d163a2e04186845b07ca0f8c71cc0691c6f128438c4e3585ae1e2a719c17f1091255e50589569c631d1440d4e05942a26d432a8e05107938be35388549c5b204440a8e0310a538ae1798413087919fe33f867d00d119ee33c867b00d11a4634886c30ab617ca714c06500ce1002713c34b068e05f40734e2593fa2062711c4d30d7931c60218c7099ef00f467b4e2196a62d445ab85b51891387e2458e109c3b0ad42004e1b85a6201a70cc6f10de62f9a44dca0b1135385e23d8530930b20644c285f29c2b00ac01785ea93d3282c4f44e1386320cda708c5d1138b271438a4e0f904a3672442c0c7110a2862706c2950f1d261e50489869c1714b43c449c39412270a460ca091181380e7018a249c13205c2e94dc98de21cf46e44961941225826d6c4b11b59381e3f887889c0b058c35f4e0393a21caa700c21d0e4137fe41688529b5b36b43c44dfd891617626fdc38f08b537e642d8c7315cd37de3a5881a9beb081419d4db3897a2b562f9872b143b27444ca405f95d62b8402f8db2939f3664575408f99a22142030c7bb10a5017e5798aeb00be01844e7808f0d0a2b54577882915a216ec34e8a1d1bcb35145644a1d813e02642518a1d09fa21442588d389b8f28244c985f29a8b379440d4a1d943a1d8c57087c115cd273e6a28aeb139e31cc5738dc70eca217439a8ab9158a372e1b9882298e72bac571c81b0e7e2b824e7caeb1a8a023c56a86c7013e026c02f80610c721bb43408dcb15ce273c50e8dc51591287604f809918e5273e39a8ae1013e026c3768ad915e61f0404f8099105e1a344288a23144228745048a13143e273c4cd89b11b822b2425184fd09621cac40986f90c362b8c6f9c5070f1137c651287ef13ef27e44fb4ded897a164426d4d459a8a01f403f87de9b4712f46e08de10be5351604786c7013e026c02f806115c22bac6d18d450d01376e3b18c129b47216c3764d4590361cd43a28c8d8e32128c564408f811e2b424c5c98b191a0ce24c7c41310a5023e0478aea913f1f0425e88899a722142047cad5011e1a745794683913e01e2047c81f15e6023c36d8ad50c721a0c33a8acd131e2ad43018ac906c620bc2dd809d01363514504899d1446187442a812b081a118c562836911122af26a2c987132617442f98ac189aa206a4c7c37506de2b145608abc8d070d8c04786db00be018431c8aef0d0a17fc6ed8ab506ea2b12047cad50136026402f806115b21a043418da3011e263c08f836315e62bac5688601159237b46a28ae69bdb20bc31c85bb0d1637b442887bb1b8e1cd44114def80f222844f588b901e537b65118a1d1412287c4c989b10be6208c26b86bc931f2bac4c78af29bd71d8c405498f8bb618e44c74de990ba201a4c7cad90d1a2ad4568860b0b7637a450489b51446263a6f4c09f0132264c2f984b11b3213fa4c7c82f0d1a37a2047c63901d62bcc346882f011e2ad456885bb0bea2bac4c78997143e26e44d88a271bd1023e417868d14da023c31c80ff0c022b445648aeb0b7617d44c8898f132e284c50f89b9133626c4513861d1b821afc35e8cff10a22b9c0ac818719da1eec1678dc700f21cd4450882313d610dc46e81c29bd3027404d8cff0d7e35dc20681c1157a2b141fb837d08b5379e67d86be9bcb1d1457049b7937226da6d0c01b029e36826f1c82b079620f247bc82b11ed378669989b0985b004461688d88d8f1b1c03f807b0d6a198435b4ddf90a21eec4034ddd923a0cda4f8ca1d143e27c26edc825013a026c2318465081a0ef442a8dd99a8220f26ebcd4110a1375635f883d1ba728444d94dd18f7a373e37c872a9b9b04ac30e443388661afa6e5c09f013a201a6e4c2050e29371e04f809d100936ae4168daa98d731ac03c4dc58eae206a6e0c5910d7933465118c659412273a623ca2719321742560c09d01363192444c09b19a22b1442a8413199a2b02363c07f00f61ad43638c4711122bac5628dc1103d370e0b086be930b264450989fc90ff21fc4c24c458b6612f424585f3188a17426e0c09b01320d8c1ba8127156922265668ad115d6311c344863911122ad404e80991036207c39a836306de0ddc55e8ab904e62b8410e8db39b362b72444c5b3013e026c04c812702420e3c1b180bd1572369c4c18889131e17cc41084b10e6a1d746d94dbf86ea207a6dec3bd107936ee19d891b110b) (ReplayFast.packedGroup 6 0x1c1c40d4edf8c7621443dd881b0e6a1d2c5958edf136a261c4a687070ba13b7e35e858510013b761b68b411db71d4c40d4ed98b7617d276bc81f1dab3b541b9836916293b5658c836d16693b4e1cb861c94670efc5194ed1906220bc5ab4ecf9d9e3b445de869d17593b46346869317553b3e5ec8bbb0d162f2a766cbd50c7e2f1a765c5730afa140a764ca6117aa2a9c5748bf9161e1afc35e81bd036e162e2c7858b11dd13be27784f510093b1e4dc879b13c53b1607183f506913b0e5f2875316613b0616d82df03f539b65f08e258f362fca6cbc2950f15356e3b187189a1315e43c44cbd8ea6208a558c57d0af211f2556c57d099d2aa637c8d96954b06a40a84aa197ee1e6c5f24a8395062fc43cd8bde953b16043ef86b3810e1ad2358c6b301121ac254cc08501021ad254ac82b104a2d9a547c49f09f92a2e3a7875917c12a1e04c804e95071e543d28bdc94ff298c575806894f71e945f04a77905220ac5ab4a73855a1e2a537c03b007a0d82533c06502a1297e3c58a5b8e42284e0fb8a1294971d6440e4a43840a3182520c6250f1128fe1a58349056e088a519c31906ca081419b4a2f8a5a11f250fc1c106e21112509c2af0441283642f8d5e94171cdc684401f94be007a502ca4b1409280e5238a029403290450049ff94ce27fa4fdca4f13f527e653189f893d729a44f549e394b6278a4edca4313b5276651d89d8937b28cc4de49bb94ae26ea4dcca53137126b651b89ac934b28fc4d24a09883e32f249dca2f127500e60148038940f00b4736408d85a2356a027c029009d012e014804a809b00a4026404581220112023c091008d01160188044808f00c40234017802e023200ac0150119004e009808c803f2a9400f4a05951e007a501ca8b003d2806541801e93ff2ab400f49fb952a007a4fccaa9003d27ae558801e93c72a8400f49db950e007a4ecca7b003d26f6539801e93772a7400f49b99532007a4d6ca77003d269653f801e927729bc00f40838106007a040c081003d00fe01f801e807b00f400f40398072007a042c085003d00ee01d801e80bb24ec02e401192760042470c93b11c122c649d88b080f326b403c4879935a21e246fc9ad11bd22ee4d688ba915f26b4457489593d6225243dc9eb10f521de4f58876933f27ac4ed496d93d625b24a3ca07128d244650389109147281c4514873940e21ca4cdca0713b1248e503892291cf281c47348b7940e22da455ca0711552236503888c8e0728343814999941a278a4cbca0d134925a6506896891ff283447f48e5941a2392454ca0d1151171650585c491a3282c4684935941624d247eca0b11f923ae50588ea9167282c459494d9412253246aca0911a926065098e2491af284c46b497f9426266a495ca131255252e50f894a921b287c48648d3943e234a4a2ca1f1331066e4a2819a82db25140b64931928a24c2463c945118d243e4dc890e914326e445049759372267a4b9c9b9132d15b64fc856c88ef27e423b4819940a20624b8ca03103125364ff8818929727ec40c494994022062381c9bb0e05251e4de87028b8b25fc2e24911930217122b6c9730ad9243e4ba856c921b25c42b64477929a11da46bc94908ed23564a5847691a7251c23b432392220c8a468c90d0645228e48783228337235c0cd48a191aa066a0b6c8d302d92266468816c80f3228c03c4895914201e202ec89900b9224e449805c90f7225402e401190f6004243cc879002121de43b801090e721cc0084d69906a35a275fc81f17a93af642e8d5490d700944354ce38df2338a17cc09505f10bde04a82f68387024c0e141c78126071a0e2c0930389033601180cc819f008c06742f5812a0bd2104c0250411082e012820a81eb00cc07a40f3806603ca118c0350461131601b84c4898f00dc2634491804e1242247c027091d164e04b8592808b00840224597812e165a2cac0970b29011e01080468197008c0654ebb904a214a736c2af1cd9356e04e8eba9ab300bc6ad45b1805e3562267c03f099d132e01f84ca899b00fc26644ab805e12aa027c039009d16be04f85b08b57027c2d545ad813e16ba072c09f0b5900ae01580e481cf00ac07340e9805603a2188c09d06210c3e04e830e862b027418a4317813a0c5a0edc09b03b5078604d81e0809700e402541e38136078a026c0390099077604d81dc81fb00ec07e44a7805e129a189c09d0625077e04d81de847700f411d44ad805e12b2254c02f095112be01784ae844f00b41134223805a088a112c02d0449088601682209cab026c72a4e6f805639ba70bc54b1c2d1016017840490d71bc437d86fd0022082c4358a0b11c53aee15683129d7307041b3843e9d6f0604343806708153ad642e8cba9d6701240934eb18a5618b2757c52b0f1d31a637586e503b218224feca1313fa31a2756c8030aea202a71cc41f1c713aae02485029d5314ac2c149df93f2277a753c04902513a9610d82729d47259c28a4ea1866e245e50489169d3f086c38d49dd9426277244ec16f08bd22464128e8d0f9a01e444e8a0d11221e8c3d0805c9d3b125c23e4e9b8f12152c38c4e9983520ed274bc5bb172d3a562d386ea9d270a341d9489b913601e2748c51f0f11390e25e8e429d1f154c3904dcf897a373a746c6551d170f7441e4e898d322152743c0c307ba))) (q (ReplayFast.packedGroup 6 0x3db6509878a9ed7010c2724f698f922fb27b3cd89174a388458e4f658632104c1df8f649e2f28a44438a211256288c48b831908260efc78b465f80ba26a432f4cdb8592336a7b2c339074610f475c843f014a056417380cd11561a0a7b1c5791c2d3d867ad83a29ebf0db465e4f5d8c86364a7adc93114513d6623f85d4992318ec2da8319192235e40ff82031306322c4a2894b1366187430d86bd025e04d423a8537185d3d5e328864d186d3cd618c8f348b9b0cec40985cd0e293d560ff82031b1532460638c911af13d4e23a8cd30de61bdc437801111b625bc0e186c10a6e156428b4f518b6e16e44364c2d985a070a624c5b50c7631222e1c5c310e51ed63da805d13cd3d3e141890311593d3656f8a9b11dd3d2e3ae8b889e931bfc7a3c5c113013d16116822b18453d0e31e858d8b1a1af27a0cd7d049a10f279fcbeb1c422c9a79ec47f0e313cee5968f1917f13ce6179843c9e6f0db440e4f35878e3c161018336943f0bcc50f4d5d9aba3bd633f88409ddb0bcc3f74d5d90860adc15887210f161e3c24e857b1ab9255e4a6861b0c3a3c5437d85370ab204bc28b8967111d11be2378ef512ae3c12767ce2117fd319e2d98a23144e261c69b8c671299255e4ab8c01166238845a6495792ae2edc58f8e211675255e7768ecf12ae3c9a799c9b70d79255e39a895710362d224abc7351e5a255c798c81b17a93cb639a8f2590362f1a4abc3190e6a1c142dd895710a23cb43dd8f151e4a3cbe40d8bf292af16ec5118a27130e34dc4a689b70be6206c01b8a61174a18ec4ab4f2d8e6a3cae40d8bea9e4b1e24420884318ae3c92794c7c119fa3702793c84110861c642a98f2583021a02791cc6d10a13c8631d85d29e3f33fc75c8f1d910e28a278dc1fd0e353c66179836508793c5e19c83a31d7210fc0ac80a5030e04e406688ab11993c5637c87c91e272604788ca2110a13c3e2c28f0d8f76200277acf051dea2d2476b8abd147632ca784c75910353bd677f8ef5176e3bde7108b1e9deb3b3c7768f0910263bd45968ef7144634dc2f9881b0e4e2c9a77bca37157221542098cb316313bd67678f091dda3bdc77c8ef51e0d3be67108bd49deb388451488871df224ac67583190b8e29845538ef508260d941df8eb906720e8c1d08e13087a04bc09a81e904060b9c06688a711fa21b437f82829e171be45f54ef79dda3bda784c3191dda3c245968b210b7626144c08a21103621443948b269e130c647768ef9130216ec783ce21178d3be65108ef790aa104c77c4ef59dee2dea534c7c917d511be77a839308de29a4782cb4b1e072ffc76dce21165d29a65348b151db62d22780c41b083223ba77fcc011dfb38845984a699d9e3bb477e8c011a9229a277ecefd157228dc5968cb31dad3bf66698ef99df23bee7108b7a9df3388477bca6315d632ca777c135185d3b4e43788b501e53b0e455889294d329a45798cb316fd31ae01b841910a215a463584c68e0f025c04986c288df1c1c206846e9c430db440f4c67936e17cc4abc9570d792afe248801112a929f645980f292af11cc2ad85d30ba20304269853f12ad11be7678a7d1dda3b0c42a8a231442289c4c38d37136e2afc7698ef51dee16ec2f985f508de2c747108ba488df25fc633863b0ba6186c2e886bd0d7e0584051846f0a72122c04b8eee9def2edc7108b1e9deb2f847108b249ddf00dc7774edd86322602769cb21178e388676e881e957f2c8c5ea8edd1d7d29f67678b5916a62d9c51e8a7d16b62ccc5ab8b550c763b4442a8abf0b6a288c645897f1a6e38846d78da70c3a186c2688487019203047694ef38f262fea76fcedf026d3b4e2f985f51da6063c4c0813706363bc643988cc957f2d4c5ac8b570b6a3b4431d8abf14fa26444d98a210be617d435e86bf10aa21442ad8189059e21f444a895b12fa233c779861d133a261c71085d11de2134424687c10b293bce0c480ab02b204da778cb5316ae16d45ac863b1c4217442688487098d3bbe2b08ed313020c7c439896b11261e7c28b4ed38de21bdc7694eed906220dc5e549578922253c4ab886d0dfa131a775c4191bdd3ba64c08a209dcf21ec46e4ee58386145c4b688dc9da700dc2b084c70022256a6ddc64d1b2712342e847079d9e3b0c7688707174a29845ea8b2d154e2f845e38b6317fe2edc5a4863b0b6a0c646698d93144628845138987129a25fc4db8ee51b4d364e5b18cd316f60c6431d820515d22a9c5758a6314c23b4c1b18385161e031c6dd47079d863b3c6c987069d873004761881a8e0f3b443838ba514c2298c5758bd5165a2a9c5748be1178e2d8c5ff8bb7169218ec2da831919a62dec7698a231442289c4c3894d12fe26dc2e98ee58dea1bdc30e86bf014a056c063886d02663b8e46c81c29da7334c18c85b50c76081442a885108361064769836b1dc626d44d989871a6e25344bf85d30be61bd437b861d014a15a46114ee38b6a18ec35e86bf19da225446e81c302b20584770c61d0ba6261c4ce4ed390aa3b844da89b3122e25fc7698e129dc3215420c841b06321af435f8ced0366308422f8969077a326c7098535122625144a5861b0dea1bcc28b4cd38826334c51947079da21c1c58b8edb16b53b7e4658c208e0f207c76e8b23164a2c7458a8b1f16420c642dd863b1dbe288c4c3894d0ba2) (q (ReplayFast.packedGroup 6 0x22d47e58c211a6e15a47f9c5f90be602bc0794ff1867a03347f7c0a30b7e17d2348c6c30d22156c2df80f30bf13fb605e85e69fd334645f54fe788de0e4c54a8fa71a5a0db41b58fa508262dec5748aa706c6106420d840d06320f2c41c8fcd122e258469b8fd7141e286464289b70abe18e43298655049d3f5e1c98a9506c60db41b58fcd1a6e258448b8fa50826106420d83190796378c74686390ca6093c4d989b1125632147f38850849f0dac1b68b0f15d22a9c5308ba5049e18045c88fe9115230dc7eb8feb84060cf27f4c8db1842070c2c386c2849f0db41b58ae9154e29845db824f040a1ec419e8c3710f6236c61088ad038603342df8690849f0db45d28ae9154e29845f08fe31fba02f42f18b91067a11fc1288203049e30dc272858718413f9e1c98a950796378c32986391d1a2e947e68d37122e2c3c7d2841316f62ba45538a610832106c18c87bb11222fcc5db8fe717c23f94300878b0f122a1c13a8a130a560e9c390812b0bbe18c435a81ad039a047a7f3c2050f620cf461b887b184222b42b480cd014617e27f2cba515d6298c5f08fe31c16037c06a85e30f1627e4252828b00d13f365878fa515d22a9c5758a610826106420d840d0c1a0c641e5892d142a288c7028fcb1bc621447e686390ca61eec4488c3717e60a8c1d3812b0272382c318863501421e2c2bc89f903f20a441b080f900293f863be82829a5b3cfc6968a15122e28644db8a0f190a24a469b896107960c6419c881f1fc219540b08fa50d7d3f8640f83cb1c2607fc18c83391e6a31dc3068fe50c72194c7f04fe5954e106420d83190796293c6108c370f423dba696cde31d1a18e43298f3f1a5a245c4b08d371fc13f8e2f38ba49fc33cfc18c8c771e6a21ec45683cb067202f461b8a430832106c40f8ba5154e2f8461086970bd611fc2518b910b0e3f5c05f80431fb612cc26e4fd7819a02a405185f5176d3cfe40f8ae89a5b34b46868f3e9f27246c462810a9e7f3f7c6968a231bc6194c7468419083618347eb89191106207c7c986931c1e1eec4488bf31e7e080c3d887ad054e2f845fc878b14261c6c39a876304b6010c5c84f3f9446106420d8c371842346479f4fd7944624b46f186531d1a106420d83190796384c79a8fd103fe30dc44b83a71842241434b828311222142696cf931fbe34b47eb4fdf903e2a9a7ebcde30ca60f2c746860d1fad3f7625185e29fb7384c79a8fd983fe30ba7ebc693125a104c20c841b06323f347e58c371e6a0a8c48983a71a6604e47eac5bf015617d27e9c49d0bc53f4618c8f35067221ec0528fcf919e04e27e5ca23136a236c7e58c209f9b288c4da88cf1192225446c86971f9733b40e186c29f4f3e9c77f4fc986da30027e3c18b0d7d3efe40f8c009f4f11bc1c98a951f4e3efc77c4fc5863228545078917129a24a41d183a103e61e0c1418057040604e47e1c0c106793ede18c83cb1f8233745118a21122e28444958f7b1e6a378c1d186571f6e23244474fc186320f2c44a889b119e3f046f186570cb2223c63dcf35054631ec4894fc186322854507891712523edc1d14ef99df22c8a7dfc31907963eee3278de3141e24a464283a30742214c42a82c91f753ef6064833c9f771a5c34c8f8f1f2d3ee60f4820a9f1f18347c74fb786323dec19c8fb5818204e27c7c64f1bc6285448b898706320f2c65b8f8f06da2a9c5748c211196310409c8fb381920cf42e98fb183fe3e52620c5b918813e3e3278de3142a261c65b8a19136e283c642891706320f2c40f8e131ef63cd419c8aa715d207fc0608f8e9f4f0e4c2378a951f4d3ebe4e8894899af1a9466b4fad8ad217ca7d5c6a51a7234627d4c7af185d3e9e20984190836103441c83931f4e2c8c55b8a75165a2c643278de3141e286464289b7103e35dc1b18f970abd3e9e77c84130832106c20688390726193c6f18a0f143232144db8fa106c60db41b58aa715d22dec7d2855f8d7e214435e81b30abe117c231889b056a2364204815703853e963498bb69f43193c6f18a19136e283c6428a15122e261c20c841b06320f2c7098f7b1e6a31dc19c81ff0182207c5538ae91f1f28ec527c6971f1d28ee44d8fa1184111be2378a4f14762d227d1c32110d928ee5a58abd1476355476b4fa1911e12144374f9f8dee1bd44374efd8d263dfa527c46f1dfa293c5eb4f9d8f922f42527cb23149e2dc41b28ebe949f2b645278d549dfb3bf47814f9b9eae35e47cac5b70b7221ba7bbc1f9052d3bae20d8eea9ecf16cc5dc4efd9ece11bc7bb8831180220c477e4f779eee3bfa7c5c5b317753dde7c58f95165a3ddc76a4f978d262c7a7cacf8b06da0d947ca8b7a9f173e5c7c54f9985460e9a7cbc81f1f2b298c5758d54890b16dc24285d09f173e1c7c586931f27207c5db4f918ba211fc3904f8b8c1a3e3442a84131f153e3e67686bc9f1b3e247c5c81f16f53e2651189171e6a3dec18c8c771452221c510892b08260efc7be843d07460e84709833905ce09340f480c1103604e455388cd119e21cc4818f8305053e1e40f8b2c9f0b03042ea4f838b6e1bfc4a64f8185161e2a7bfc5b30be93df61df81b9087d3dee18c83c91ef3032419c4f77946e2ae46aa4f6788de3d9c7814f75802e004c01e4f738672056c1d14f718a7a1e127b7c8cb11fe0a0c1d380a50271) (ReplayFast.packedGroup 6 0x3f7423f8c7f17c1370e5878ae914c218342e38a23122e0c646fa8b910b2212f451189171e6a289c4db8d371b86385436181890bf137d630085e71fba02f46fa8be09e2f20c41b28f169c2b411480b4dc3944e26dc511891706320f247428dc30671197e237901d2086171c418860d165a0dac78b8b7b10ba288c48b8f351b0203fc3358e15144e26dc510892b0cbe3cd45748aeb14c220c418c904710920ef464d83a30a6a3f4232fcbf901fe2ba45308073036e3b24361858f0cbd411e5748a610b8e106476490458a8e197a821c66b1c4235dc57a8d4910362c6442e8b2b0eae1d2c58d900d16494106251860aa07f04bc30e453b8c3a14ec311503d8086138281dc1a90c6940e60e1889511b940de1b68a4aa06b05c405b802a9d0b0c647424ef78d263bda80ed01d1df140ce7108b229e0f1a347838b20a063409c428501f8f76407a742c3c91d0940be2a38c36a05b23fc141502b83fe0cea814cc19164d360618c83c91b014076418846f203a2cbc7cb885510a2104c58c885d1656409e3e08b26a03b11bc80e883110a221542098e2117fe2dec42e902597f2408e3e08beaa0430e9c80fc2750f1540763498e21176d406e1e682a30741406620d84191841405e35f86bd03861504773501588263b92237c46f1f0d404e1bb881ea0231d8c38d500f90aa106420d883d0d7a293c1e6854111dd40363008fdca0171a4c59d4f8796923e1c58a50038a9216aa7c3c81b0e8e2d0a772c3c51d7f070421f4abd957a004c00b801513b111be2378efe8fcf142430d455f826611d435f86bd0386156446c8ee50e0221b2237c7e7072611bc54a88391d7e3e1c5918b210c7e3fec6f1840d083610642098a0f143232144db8b2d16322c8c590868d14ea2adc1b1836f0abd3e1e75f87e708de0db47c3900317a940265088de2a0070e4c54a8ffb178d3e1e75f836d17aa3afc1b1836506da0dac23787e71f4a106420d840d07262a5441c8ecd154e2ba45bd8de3141e286464289b70abd3b962e886bf0d7a14fc7724e7d8c9e39f23c0c41908360c645d28bc71d9a2a9c57485b50d1a378c50a8a0f143225344a28c85136e186c30e88510aca1e0423a812f10fa22544b788dd0a2e070c29b86c09d7f3e1c8018ebe9b8f288c25e8dc6a00f3ff440e500592563cfa801c7e7072611bc54a90031ff63ffa771c707149e1afc44d81611dc5400e20984190836103418c83cb10720e4c7ff863f1bc628545078a19122e251464289b718ee384c79a833903fe207c5538ae920063f9e7f380bf0d1a293c35e8c21186e21bc29b85c10c35400e5bd8ae9154e1a3458783850abd40060bd81289fff207c5e34ffd8e6a1c6a7fdc63f0d1a378c6a088549aa3193c6f18a0f190a207c6a888549ff3145c4b7805d14d600427d0cfa11feb207c5d247e78fce2cc47e48ff49fef063c05581389feb1f9c7df4ff18de21cf438a4fa783223f4279fc0a501520e9c4c082c71fc11f9e3f38ef898f70c641e58de30a8e31ec48a815f02d20e8c19c8917125933e618c8de30a8e240c48a816502d23a1c67c810e922b196c43d89a69207080c79a82a7122a096a3f3cfa70c1a0c6423783cb07262a543f38903156e28d479f8f9710aa288c5108917142224ac6f18e8d07460e8432982a3112622ac4738b2d1ee70dbc7b9881a9fbf00544d64f7385463f2c066833d03d23dca7e5c00b014a0cf47b9c70f04153cfe51a8ab706320f2c3c18f9710aa288c5108917142224ac70983391bc60e8c1d082a103d202943298893112e21ec4738905119e082c09c879b00e60a0a481c31907960e4c54a890306da0dac7d288551446288448b8d3712560e8c1d08a1106320f2c1c98a951bc63a3432982a319b718345308aa715d2224c43d88ab119e3fc45db4911802a27e2481c0090f070c641e58f728013183418c83cb1e7e285450788c1122e24a46428c771c263cd419c83a3074233fc429885503fe029416486990272233446788ab116e240c06680f505061e0c4a689110012336c049809102193cfe30683190796378c3298c7b1e7e3f2c42a8a231442289c4608917125626dc63b8e1306720e8c1d08c37111e21ec0ff80a51fa225e447e88ad00e601d40c78187019a0a0c3ca86c3021a010c2ca4fcb8d2629247ef8fca9fe33f540668139067a063c0ff85f90bea11c44394f739d1a2854507891712523dca7f3ce8d183e3a1a66dc6970d320c641e58fcb142a283c48b8929190a0ce41d183a110a602fc66d4fcb8d2e1a6418c83cb1bc6194c63d8c37112e30844f28fcb10a6288c510891712563f441d14fcb86320f2c3e782c90f8e0e843d9892d122e290a63dc31918f53b0e76180cc99df38845d247e79f4e0e4c2378a951fce1f9c5964a7d943226dc35f458d8ca616323f3c81f06c60dbc7cb8413163229d455b84190836103441c83930d2228545078a191a6e32144db881b10a2157c3298655163e02be0578cef0ad2070c2fc85f311b216fc53e40af8826106420d889510fa23744be81c30d861f9c2ca84d70bf217cc0578eea8d233e5c53a8a35156e0c641e58de31d1a194c7e588511446289c48b8d37136e2c7c34888a9186e0aa47f84691916a236c61081c30d213f2e7468f9714ea28d455b87bb11222ca458f8fcb186e1eb43d88b2b164a1e2c509871b0ec62c9c7188b1a9f97)))) (q (q (ReplayFast.packedGroup 6 0x24746428a1b10a2378c3e28c6b8cae1964635450d8832106c41890191e021e5c7b7424f8832106c1e5831906d6093c7438c610672406448a889303fe02fc2c4887309661432781c7a517993be661087bf20593bde39a871885930c64507892907420b241d18a15122e336c03c8895184224144678fc50b723e5409c81ff1f79307e60f8de29dc70dac6b54edb983e0ce2348cc611f4e1a42701c7d10976380c68c4dc3894617a26a8c5bd0be534b63d5824e9a0309243f74cdb8046009419e4c918f563c02635c7ad1e01255e69b85fa8f0720c442a841b18d63bac2fd47819a662572348c3a703fe0a0a329c7a517b5157e092812702ee077a237c4b1078f16cc2f942ef928a26c2127c36b1b023cd461b4243877e3c620acc41310a9040618c83c71fd5015e81d862c801320c423781011072219c2178057165a2f54004836b02b22e941218bc70f023fea121cbd50c9e378c50c89b7141e32144948a15122e261c1e588310632090c42a885307460e8466e869905923e3a121cae9154e29845ea88310632106c20c8fa51dc6293c19e85d31f6240620acc057165a0404237883910ce00241b58bd5085e0f2c7d282431d9a378c50a8a0f1432245c4948c8502b1090e02b8b2d020211bc41c886700122f541b58fa50b8e0f2c41883190486288c51089171a6e28444958de31d1a194c127901b19b60e8a127c05708de040441c8867165a00241218a2114222f542e38fd68487015c596810108de20e4433800917aa0dac7d2842f0796090c6f18a15141e286448b892902b326dc41888550832106c4288ae9154e0c647718a4f0d7e0cf480c889b03fe080c47f88d9038605641d38a690505090e02b846f020220e44338b2d00120dac1b1863917aa195432988311f4a215420c841b0b8e10bc1e583191fae3f3450c891712c234dc4db824e80132f5459683cb10620c640048243174a3eec6a8400995d22a9c5308bd5165a10bc1e58831063200245e38ecd0d1a3fec6f1841b083228545078a19122e251464289b718c20ce479a81ff1fce3b8a057c86f2031015e819846f020220e443187e310ce10bc1e5881f06da0dbc55b8a75015e2c743278de3142a283c50c8917125232144db8f9700ad02be40f846f020220e44318867085e171c1b68a35156e0dbc1e58831063202bc5118a21122e28444958de31d1a194c177901b07460e8444988ab11ce3dca177c5c71062106c20c8690815f0db47cb836f14ea2adc3f183cb015e378c50a8a0f1432245c49489b700af20c442a841908360c6452786bd10361afc771901911360cf447288d912ee070c02b805902b216541d387511f7102be41888550832106c42885c714ea2adc3298655163e1a4450a8a191a6e26dc057881a848720c47d040098b8e20c469687830b8e20c4696800882033be480e846f0202090c5968bff05de0d941b58fa5174a2dec5538a61144e26dc510897f1446261c418831912ae2f1c2da863b130215b430d861d1882157a4abcbeb154e2bac5318a61144634dc5108bb70b6617cc4c08f15097a1bc45f98b9117c2319c31c88491936128429288af8e421726509878e8b1703246d342ef820211bc80e8243174a2ba45538a61165a289c4db8a2112fe288c48b898710620c647bd82ef1e0e2f1c2da863b1922260430d861d0a0e04d4099877b1ea62fcc5f0878f14263e42177c46f203a04041218bff1f4a2cb44188ba50c1a3e3442e8bf917d62edc18c88311446245c7bd82ef1f123cd45748aa714c2289c4db8a21125634dc2d985f31efe130c2c586390c9a3d5c424888f20320ef44648ff707450bbe5748aa714c2289c4db8a23122e261c063833906760ef417785c91cd235e22e4cf550b92163c35e42ef8bb217543268f5484873b6c710881f1daa217411fcdc3165504060808693176e3bdc080d01d144a27dc5118917063211bc12188af165a2ffc5318aeb178e04045878beb047e0d945bd885d17f2255c3a187c1053e0f1c10182ef0cfe0cf43f780bd0b221ea45c88be10c02340211fc83115d22a9c5ff85c71452221c510892b1446319448b83191e6a255c42e8b7b08260efc7be8f6507460e8421e8e13067201dc097813503fe093411f80cd15523d3a4abcae9154e2984510897f106221a42178c2d1e2a26042b689570de218f444b8ee793ca1eda616c5bb176d255e51389b7144225fc5118831130215b430e89570dfa1bec09a8133185a1b022b6c641207d143661b888f184221b43e2850d0ad93b265f986f317c138563c98bf28b171afc35e81890386163c7734101978e2cb4514888708de37d45bd885d17d60c644188a23122e0dac6c08f3517f21f045fc874315d22a9c5308a2513ee288c69b8a21176e16ec2fa898101da03bc37e86fb020221b4174888f0b1e1fba080cbf906d603fc5748aa714c2289c4db8a23122e3b242c5863d0d86223c080902b10d937d620983bf1d7122be76d901d048635dc2e3846f1c422c844578dc398162c9a457ca29110e28844958a23122e20c418c8b2b10ba2c6476a8413077e35f41d183a1087a0ce4152812f026a0af417b80cd115e242a32fc3bf1e81090e781846f203a410c2e3860d165a3c5c5bd885d17f2197c587866b144a27dc5118c6513862edc5f587430f82370c6fa8b910b2212f43f782430e6137d63008c7f8bc6) (q (ReplayFast.packedGroup 6 0x40438180c1142a3bac4c94589a06e20c43f386910bfa17fc5c88bb7161e1d6c02187830f8a162425c88511912138a3c1cae9154e093c80c46918d222eda127cae914c217fc12742499ff609243c142e982be0c641e58cdb1062318419c8a4b03fa07fc5748a7b186e223c43d897911fa22b438d82830e6a01cc03b82e91be20b147e8859304b2191402190688f071e0c1b68bb68f07292c5db424f9a5a2c3a124ceff146e3fec1e5883106321ae4127836d06d629845538ae9161e0764124885514462884508892b1bc61eb41d083a30f561e5413a815f186e223c5f988b511fa11cc48a878b0b661e3c2bd894d03e611d614182bb0fbd11ce69b85bb026604d44a680f303e617ec239886c8493093c1b6836b161e2ba45538a6110620924489891d1e0e321450d88511b56378c3d687bb0f8a2fcc31c87a51e2e3f945e342498832106c127836d06d62c3c5748aa715d629841b183cb10620c6423a8ba50b661e0c5118a21144a34dc508892b13ee378c3d687030cb2195c3ca87c510f6225c46788b9120a3cfc322824906793cfe2d980c11f61092618c825103fe092414187ef074e156c7fb85fa8f0716cc418831910a236ac3e087c5020202f406081291dd6013c2688703142a34dc4a685fb08e61e0a381cc6b1bc5040680c83cb10620c64080833d03fe081463b8de3142a261c4a685d708da1c0a63bc6590cae3c0223ac24f06da0dac5878ae9154e29841b183cb10620c642e38c77178e11d45108a25142224ac4fb8de30f5a192432587a51e2e223c43d8be10f8a23f44569005067a03340058f3ea00b07f412882490e421fbc2518589172111d62dd883110a236ac3e087c508ea02f409180eb0bea26445088de30f5a3c5a23ad019079620c418c8101067a07fc1028f171bc62854507894d128a1c0c23a861a9e2f19243258f0098ef0db445280bd067a07f41028be11fce1dc438d424f879620c418c87e718ee0ce479a824f0d2221545118a211a6e28444958a4b1bc60e8c5748ba50cb2195c2e58645111e17d44648ff68d2341bc34885bb20da3c5c5108a111496378c3228ba49e2f20c442887c518c207fc79a831907960ce463b901914962e947bd80c10c8a3c044378de30a12283c4a2861a8d23106479a831918ee20c478b8a21142224ac5258de315d22e9432c86570f2a1a4278bd06f20da20c442887c51b56106420d8c6103fe3cd418c83cb067231dc80c90051322292c5d28f7b1e2e3dbc6f189311435401618c83cb067228444958de31d0a3dba3f3c3cb10620c64489891d1252321450d885510a236ac6f187ad14961eec3e28bf30f5629845538ae91e02057c810424f879620c418c86b9067202f4452824f10aa28845089066849f0c641e58339017a31840ff8f3518ee171c41887e7144228945088a4b1bc62a9c5748a7b178e18e474286490bda223c43d84a311fa22b45c89005049e03323f3c41918c207fc79a831907960ce42e387a5106221446d587c10f8a1f9c83285bb20d641b480c906f94962a9a836ca4b15d141ae45488ff050641a41d3892d125e25344ba870308ea188a834c135025e03323f3c83110a21f1420c841b18c207fc79a831907960ce463b8e87017e41942dd9069141e25145258aa715d21a0c78088730c921f9a834c31907960ce405e90679bc618e42f3506594962f1a831cc61200f07f480350618e8e2fa282fc36d1b693ee625c8fb8a0bb175482dcc9912e141660ec86e89ad70d9c6b550578b662c7282ac4e908f212a2829c831184240646f848a58cc2179a354c8a50d5141466328d371fad3cee64785d4946f3cec5968b2b146e3b54814504fa04e214a51bcf3b165e3bfc51b8ab9141941360638d52a09720c420c87c710a5412657f904783b20e1422f501582ee1bba7f0c02d14191b1e823809b013e1b1c3774f3b9fc23cea32fd0170cbe2fe480a8b7a8cbf405c525901710622de42098dcb10aa288c51489170cbd00be3328840805b00b40178720a08f026c04f86eca08b00dc01985f6a08714fc780503f8bfa19d47ee503b84b6095c15f82f89fc33fec7f08eff206e2bac5318a0ca06701744be502d8c46186c09a812f0c8630ba7dec31907923ef280ac8310826405478e8854a0571d746e5501d8bfe198431686e70a5614940724f3b9e76405e1b6836516f53cee7fd901710623cec3e0901c9e77214c514888714963cea80eca4b17d5405e209903716f540561df8f38a01719944244ffb9c422fe232fc8870cbd3fae0f682829fcf19847ee4f3b96f60efc79d465f97f2197c5bc4fe197fe40dc5fd4fd7897a3f3639588130be53f161b890149be31f1c1748df09f0f19541e7883c9dff3bfc7c34fc385860b3412c4fbb854e0be27dcc419083621f478089ef0f461f526f8cdf110a53ec607985f49f4f0dc40e084429f431bf4115872c9f2f11ec2a584a89f2b1ea461b4f91967e3e3e8058b4c9d7f104c75f4dd39ba61b027c6c6ff0f6529f653e8de29f1726dc360488d911a224a7c4c1c101991e063c084da9efb3e2c5d44e8f9d1e1c8438d87f10ec630742534f738b6a174277fc0091dfd3d9625a8d509eab19ac2f34f5383e63f827a7c91706713d0606484891e013c661028fc31f3d3c5e18c83cb1dc6195c32c8f01020203047758f7e8d23225c48283cb06321a42783c8311226) (ReplayFast.packedGroup 6 0x19cc6f18069141e0c2c4948c8508c20ae436e82751016201c1d387350f7620744288617178d31e60f98eff1d9e104c7108c7916f531ee771891318f632262d98bb698f735944a54c7995d6298c42d8d5e98ef1a844284c759062138c2708ced2085013e0ec838508c60ad4204818102fa1bbc09485a9009d31ae2d386ee94ff1d1c40e4a3783b20e14094494796e6411c5834889861611823f3c5b50c391f1605a802a8f07216c69247038616201a307c5a918e9143642d8c788593216c01741f39dfe28dc0808b2b05922cb40f98a75156e0f2c41883190a1a183c50a8a0f122e24a464283a10746412c4298cdd03261efc61088cb11fe11cc19e8fbd018204e434e8b1e8c1f29d451a8ab7079620c418c8de30f5a183c32b865910f6225c61b88cf11d21c0c48b8b1f0d4e1a9440d8c212096288449583a31f9604e2381c831125a288c1d1904b19ba064c610450d83e628d455b83cb10620c6442a8a23144234dc508892b1bc61eb41d186450cae196443d88cf1fee3dfc58f41f383e62cb2239c1e905420a0a0f9ca35156e20c435c904f07960c645118a21122e28444958de30f5a0e841d187ab0f4a057c43d8897122a22b44748613129a07cc1058337067a0dbc83442e98f8a12e444442c996562cb416482e90d12104c58c841908362cac53a8a35156e20c418c902906de2bd458f86a50d3a21f4590895b0a1a2c742d98703142a261c69b894d08e6206c268873f18d631046d78eeb08da131c2fb475b867a3ed41d3450d83b2143232fc74b1649143659587a50f2a2c945948fe720390b265968b2b05920ba640f836f15ea180c23942c9965a2cac41882c906de0ba42868a75156e28d4783841b079620c418c8de30f5a1c0c32b86590f4a1f1461b889710a222d44748a23163e34dc2d98f3f129a0cf40f5c1eb04150ba6595883105d214365078c85206111ce6e28b1a85d32cac1e588310632378c3d687ab0f4a2c94813885114462c7c239891705d111ce4188851144634dc53a8a35156e3c5c34d8b2685d32c7451a8ab70d722c8448a8fe702d21dc478d833c85930f2c41883190f4a2c9416488511446245c803833685931f9440e42799e323082128cd370bed093e063810a820328dc1e588311dfe04047fd903714c22a9c574825105d211cc127836b161e180c2ff8b91176e2e9435386a504f2283c1648c9c84f316cc1e588310632378c3d686590cae1e943ca887b112630dc4678c212096288c5108d37129a24ac1d083a304f204e47fb800d0bee12f44a34473a06e1622127d03705d22ba45538a61079620c418c8473142a283c48b8929190a197c1d1904b19ba2e940c9824f184111ce81b87e705d32ba45538a610b120ba41b58b0f0c0617fc5c88bb7174a1a943818a15130e1eb46358daf1e82369a174cae9154e29841e5831905d2285450789171252318419c8f3503fe11cc5d28f7b176e1a94286447384921e0a174cae9154e298417482490e050ba65748a610d722e942fe85ff17222c3c3ad804319f109467fd903705d229fc2c48ffb206e2ba45538689079620c418c8bc7176e1a9c3528251141e24a464283a310a604ac1648ca3174909465e3901706d62c3c0ec8ae9154e29841e588310632378c3d686390f561e943ca86e717c22fcc2c284730cb221ec61b88cf1842414c82582511446288448b892b067a3ed41d14a7f85d23fec81b8ae9154e29841e58831063229fc35086a30c1e28545078917125232146308f350742412c42981ff1df1183e35186a1079620c418c8de30f5a183c324864b074630dc4988c211452412a53fcffb206e2ba45538a6107960c645e38a7f142a283c48b865f06722e9405e88a494ff3fec81b87e795d22a9c53088310d72378c63d87ab0cb2197c48987e710e31a9c5db47e7879620c418c8fb71fa23d84825465f879620c418c8929190a0e8c8258cdd03263f02174cffb206e0ba432f8a15122e2edc34e8ffb206e0dac587865f141e24a450b89f7142a104c5bd81d9109e2ba45538a610d120f2c4188319178e2edc3528c770fce16cc4a588710f561eb47808fbd04a23402438c5b3154e2ba480c8bc7130e106420d8a6110620c642c286e70cce198c53f829f1a5a14fc64485d71f061c044384d2da0320c647d98f009913232c18c80590a7e175c0608f6f027207cc1d347e7974a19843f34c7788262dec5748aa714c218e463587e794f611cc348c79517e5197e5748aa714c2378c3d687a50f2a2fcc3f3865f17c10ba67fd903715d22a9c5308a7b05d2247450d8de30f5a1e5434887e7978e1a8478b469197e6197e31c841316f62ba45538a610d1211cc1248c7688e72e947f186311fce40d40ec901c85d340dc1e58c6103fe0ba450784730b131a745db447392520c6419c80bd1e6a106420d8ae9154e29844188bc7114a2e947bd80c1176e1a942d9901912963dbc37f886e85d33cd45748aa714c2378c74287ab1e0209263528bb6820328dc1e5883106323bfc35c865f04923fec81b8a61154e2ba408088551446288447a89171a6e28444958de30f5a0e841d187ab0f2a057c61b888f116a2324174836b161e17fc5db8ba508e63fdc7bf4101a06e2ba45538a610b120dac58786030bfe2e445db8ba50b6604045118a211a6e28442f984b90e05040678385b3106221446d587c10f8a))) (q (q (ReplayFast.packedGroup 6 0xce212bc5e70bd20604661410b9d8a3162057c76700921402027c7170aa900a663c83cb1072106420d840d03e60c6477f83930052100c430804f015e38845308a6315d62a9c5748be1040a095c64e86030bfe07641c28a8717222e94231848b0eaa0ad4182840902fa047c07580f901ee042c0e389bf1226155c13c871484af1f8c7108be1079620c418c8c7b18fd02be1c98839080621842068e2114c62bac0578b0f0c0617fc0ec8385150e2e9423182b5060a10240c0817d023e03ac07c80f70216283c6f18645178e071c2d086ad18d1071e00a80170075042e5d28bb70b662e4469985f7097a2faa057cae914c20f2c209841b10620c6435c836b015e031c7718913123624744948c99118a286c6f186450cae19642368b910086354c08581c711b2236c4648c371fee3e62057c36b15d22a9c53083cb0832106c41883190d722e942fe8b91176e010c12b8a15141e245c4b08d37125232146308f35067236040ff80bd017e240c5e386610bd611fc05784dd19da40647808f6f10de14dc2de86ff11a902be25a84b9015d095e021836b15d22a9c53083cb0826106420d87e310620c646f1854704ae244c48d89291a663214462860f1aa6043406180bf0c2e16ec481869d129617cc37e8fb910a1185e2a3865b122a268c15188c91fee0e9a307c165038e236446d889b132e1a9425c8e810cb5095e1e58de306d60c6419c8d81017e36d2027c60f03e63bfc1c98c79107200a420188610d8e103412b804f1939095e307839318f220e4014840303e63bfc12b8a468c1f07cc77f839318f220e4014840310c21b1c206860f1c42013c587460f83e63bfc1c98c79107200a420188610d8e0f2c209841908360c6435c80ff0096183c6bb80c71dc6298c5538ae91226246c48e8d33118a286c6f189470c7219645c88d530366071c37488d90d12226c5db84b9078d183e0f98eff072631e441c80290806218436380ff00960dac1e583191c422e943078b910c2e285448b8d3718c20ce40ff80bd017e31d2677c6a11a3131d64528bc714c22edc481c5bb1a59185e5d28617122634cc1c988390806218436380ff00962e943078b9100862ba45538a6106d61ae45db8beb0e92240c67c46179bc60f2c31c836b0c2d251e0f98d251dfd00a663c83cb03e620c418c8eff0052251c6778d7718ea31ec5f04cef882610346804c758b8e0f2c18c80ff1aee031c77189131236247464c8a1b1bc6195c304846d990a104c5bd886115d22a9c382883109a216a43b18bb7100216cc3dd85d51296214423684910d4a254480c4947805231e4209840d03e63bfc63a8257128e3d7c677494796e621844a342578796104c20c87e310620c646bb8ee314c22a9c5748b7b17c2244c48e825710c2321450d85a91bc618e432b86590f621b9478086891fd131d6209840d03e63bfc63a8d019c4233be5bd88611aad31d60148c790796104c20d81f306323bfc35c80ff1aee031c7718a6315d62dec48e804b1436378c6928d01172100a663c81f31dfe31d40144c9d961e3d7c5834c7f882610641b58c9d0bfa31fa63ac4131df610344308c751c42355a63accef06d61ae42fe8e2117222edc0218c751bae240c3a48bea9baf247450d89131a662ba45538a6117d633e66f1804306d61d246f88cf898eb010c5748aa714c20dac1e583191b023cd419c80bf1bae378c50a8a0f12c2321463a4dd787961ae46da4c7597d61d2425e8c749b6b3cd45748aa714c220c42a389151fb63c045f585bb09663eaa014cc79082607cc014901716f62dac65e8b731bae36d45b44dd78ec6128c7ee86391bc62854391891703fa3182692c8610d8e20c42d487630a0a1284400880b0f760c2c03481d70dde1bb431c86891bae378a014c1f31dfe2184209840d0052291c4a38d25197a355a523ceff03e631e420984190fc60dac64e8a4718ff095c5218c7f17c1095e1b583cb10620c6448c8913123a220c4948a1b1bc6151c63f8a6115d22e445f08043040a1e6c3aa87b104ae096c7dd8907121223f461b815f1fd60e9a63fccbd1b6a2e22523ca4718fe18e466dca151bc532765d28cbd173931fe1b589171486207c5f04a478b520dac43088310dca1a2452389191226312c64288510f76200439a881d18fe2faa523c36b19b5185e18c8c9c805307cc77f8861081a185c8248029148e34946da8d57a08e2c3a692c36306da117c0ec8b0e99b70c641e58c9d9fda0ce2523d04715f900a63b185a910c21b1c30780290096076440586ef061619dc33980688c2f3bfc0f988610d8e03fc1b5804b0c2e298c523860f1aae207230bc36b1fea3bfc0f988610d8e03fc0258c790c2e247450d8de30c7232741b58cdb123a286c6928de29be31a6c78b4d258c72104c20d86b91fda34067108ae906d6246c4628d0d0086151c6a98165038e2fac46d8749120630da66dc81f1721327643086c70b521d8c28186ef1016200438d857f03a20c1418580150441185e77f81f306d631e41e5840d0632318466d833903fa07fc05e80bf2022327445286170bce18e46f18a0f0e361cd41b58831063234cc4a58d011abe34b46924d5f903a2eda696c69d0be600dc25e84b509722b7c0574d2586d620745e34d01970a2b1c5428b8b17061bec34d80ae993b0dac7fa461790c21b1c1e58831063222942f386390cee) (ReplayFast.packedGroup 6 0x1b1c5628aeb10c237145734c3580320542363c05f159a1b1c2fe8de480bf017c61a86031bcb37945754ddf90aa06542fa47e5904a260c64288510fca206a6b8c3d918e7196441e4c35a1722baa404c47f0bad0bc617582f080bf017c57940618e12124202fd0e300be2bbc04f809d013620946398ae700c21bac3448ddf15a2027c04d90e300c21bac34486c70b66288c4c38d370bea17cc25885b3156a171c04f809915d6182440f881b02061cd461a85d480c3017c577882521c62ad404e809b0c722bac0308a21142236fc40f8d71107901862e390e30d8e18245758c7315ce017c5778825156a027404d8dbf103e206c56283630e6a118c404840d00c1438e5758ab5103e0dd4562886115c72b8c57350e181de1a9c2fa4fad8ad63eb266bcd33190a335a86fca2310a1437651189871e7a17426fcc0e70699017e6fc805ea1b714b4316405f80be210286cc5ff1b7e2ad286bc7df0f15017e332805e9f2b3e546104ff59fea1b0a790c5b51e4143560db86be9a2b217468a50d381a6047a868c2a70879433e0a783b8a06740cc2ca50cd92f21652865c9d1144a383a864c5b31b65431e1de833ea043408421f50c5829e18d2861ccd110a5430646080bd021d42fe2dd8ee914c542f64078850864721dc19150bb875e212285ccae11036027c04c807f0e6a1d144a38ac8a16f03842f350b58e2a205419d49478a06251c28250b389361e242bf847ca163107c8578171184d42be1be8348a15b0fb41d950ab8ba60cac40f50a9868e429e1f483eb00d1429641e87ab079e223a851c3b50776060415880689aaf317c6998fcd0be617e43e888130b7a16fc6ab4fcd98be34cc7e650a192ea289a2e1c5c10b853e7e4bf882f0c361f9c42a8565032202940ad82cf112a1a0c61088cf10e63e7c09b831f1301427e420867b213b0fbc4214edf8c46186c0c8815f1dbd1bfe4e189170dfe1c5284dc5a90bfa1b9249ac3cb07b6107449a888ea133163435e86bf0b0e058c477509790ba0c34405509590a6337481382c31841424e2d488610ddd424602e89e70f65330e6618630a11f03246a88d1b1b4d25b628b896d119d423655a8015002e004c4de458f8b1e193483b4d51837e194435f4c5989ea3562178c2f111dd11a62348d50805b00b462c4997805a265a085c02d021531760168c5c838f00b40e34cb3805a32ca523c02d148d095e01682569eeb00b47ba4d0f805a343a6aec02d1ab9020e0168082953300b454c4081805a020201dc02d007529be0168a6e810b00b4042403d805a00f201fc02d007d19fe016867e8cf700b433d4e27805a389a6b3c02d1acd35560168d54993700b464d4ebd805a3af261ec02d187901a601680689f37031c0e0907320e2043c7cd888b008d422e417869d10a142263008120a10f152c2975085856a0c4a841c17302a1420614e82b8a0ff157400f89f9181626ea83ec2af052d41ee1be845c8abb0fdc7d8446d8aba11b2506c02d141941e6353841710ad41de34986bca0eb17dc2b385f49ceb39d419f507384020c6c19d4eeb87060d8260fcc1f18c1324e0d280fc8eab1d542458c931dd541c61e88207067d41be25e85bb0d1617ca0cdc1330822066a836c1bb018a05b2835c6a310a941a61ee80c3067d419e3528d189c6b08ec16f8e34a0cb117c22d87fd10c541262dd90489dd70814775881518b5414e3e48dfe8deb120c37a8714a09f161427f50498d3a17d2823c1b31cd53ee63278fb9102e35e2821c41711dd298e417869d10a9295e2dd868b0be900b60168a6294a7193c6d7402d805a294c6cd8a56a06f1bec37e8872a06318b4814c5810f11409e0c5818d10a94086508893ea03b209c41e501186fe0d2a803c2cb057e10f2802c55b0b2d3fee362855d0b293fd63f684449fdb0fb41a649fd904e27f27f5c645105220f27f4c5b50c8a174a782c3d11e090a961e88337054a10f27f3c3bd07693f963278de29fb70a4c1dd4fd991ce082a7e8c5670e553f2e1ea843c9f8f080c7ec4f7987a63de27e0c7bf1bfd3eee42a8cdd0d513ee61ea80c70c9e0ce448d8917193228542e9880f1ad9262e063898b1af53bae10287551dd53ede3e6889a9f6b029409b4fb38eca1c8a7d8c85d10853e66346882f10aa18742068f9382560ed26a5c85d1a953dee3ca801e92671a547e343df90f624cc1ef4f6f87c20eca7b0c2d506213d06418841b1d113cfe42f88429e77110c0b1843c9e6b3cd421f816502c2369a79ac16b02ce369a174c6a505d13c6642f88449e2f08dc21283609e0f0a4c3c5498f9062263a384cc8b13021c242e84efb904a35b277ccf5111c6082277ac6f50dee21b2775c48b18b60cec4098f3a9d9f1ec437a86f7185d37c67c9833a9baf12f46e84db5825204940cf81de9b4716cc6d14d81838221fc6bd4d578e5e03bc7a24d438f4a007a696c48d1a4b121c6174d019296283a67cc1b30d7d330e2bc8634993b068c0ef4c7f81c20d2263dca1d0e5d31e64e584e298eb13042618c2298bb0ff41ff806898b3210c42083fd07fe3172523c84310821c6c0c08d42932f0fbc77a494788f2133a481c3b505620eea462c19d0dcd1bfe40a83368c2f068c0ed45398a72123a307c6f70636253229bc6f70636260225ac037186e12d226ec339191e174a25cc38b1a4512d62b3846d8332308213cc0bf063a)) (q (ReplayFast.packedGroup 6 0x1ff415c519187ea0fcc034518f8c6218b40a390958a4a01a2817c3d5104a250450a8a231f9610fc6b682a7212a0594817518d87de3a4a8c5cb0b06ea2dda30bc6ef0c2e1b928c4c843108219f462e518787520e9418f8321079e0f3461751858f92023c5544fa785e63e9a65fc20f068d28ce51986f1197d460e3cd8bae85230a4400a51819092112c420517f846a1dc28bec7fb0dd145ee1dc81a702a545e62148014a2ef0f941f18068a2eb21248b9c3f122e30fbc034516f90860fbc33f516d90b6427a8b5cb1f06e62db28b4cb43173e2c9c58490f91715434615590d0a2cf1f5c3ec801299071e243c782db0fae3f7a53bc60d14ee320a8b2d165164a1d1c5ed51658e721d4c593516397c61d4c59750a397aa18ec5e3405f80be428a854c05f2151427e02f909e805b017c016499780be265a62ec05f18b932ce02f8cb29fc3017c7f04a4780be291a12bc05f04ad343e02f8d0e9abb017c6ae401580be0052009c05f0025005e02f80168cff017c33f467b80be19ea6b3c05f1acd355602f8d54941b017c5064c9b80be326a75ec05f1d7930f602f8c3c8097017c025404d80be0132034c05f00d1458615583dea2bf017c336866900d145760bc8c7e82170e04070810a825b224c0968682844f0adc113515b86ce09e2488c05f002e24428acc86f186e0c6c573515798162fba853c05f214d042e02f8c7f0696042c8aac2b70302101a8a9c05f07e20fbc1d68069187a14943194fdf80be005c7ef515180be38dc62e4e99835e3a628a7c5e70bd617f4254514d80be19cc33b8068a297215c66890e4a29319a431a5147a28e300c4148bcaa28f20944178bc8a28b2fec4128bfca2871e3c3c482db052d269602f80150026005c4d2514180be19bc62e8842a27f05fc1a4513d80be38dc52350bd93a228944e989730f821a4c85e8d72943b28742fc513b803a14a414c513980be14940348667226f0504318513584223b02899c01b01f93d4e0d28f52a26305dc0ed512f835e44b60d38630a2570a343c551298e722d0a816d02d168d449e3e48b449baf1da46eb502da05a2d02892c7931681448e3ca8b449f6b188430d81931f69447e1858464a22f017c381867aa223017c40188010616169c33d8c9b109543ae50a89871b5d40ce3278693188a16cc4128a231442289c4c38d37142226dc6d78da70be620f483b848d02ce130c3d89032a1a72004801c56f200542ce156830ea0fb02c409b50399302288442c502d8f4a2d2a80dc57d108d07c60f882829f0f35040ac49ed990a251442a88510c360b3c2b289ec9eef1e6c5a24f758a9a14c27a9c0b902a1071e02f8013038d39f673e8b9b0c8a2ef27a6c5b7040230c27a4c4050c6e18b40ba85530d0d37467d78dd09e8b070443f8d789e2f05f42054f1585b21e2a3c0c5b30e6e12f424585910f0235ca782c05f002a005c00989fe9de701241394dd7809209c26cfc2df0133017c04c49cf939e2f8a6a2c8371a8924d61ea893480530c940144101847a0402004c32500111f7602f817100d11f6e3ed808b0fb935162da902c926b0f7449a4029847a00a2669c83119a531d601b8c7483e70c940f94cf79056406a677c82d1e29324e01a8f44991b1d146d94af38a3642ca577c09320712bae52a8f4c82b320c40ac4ae786ca3c12571c82b1f0d15b641b856c95c320cc7a44add8b02342256cc6f91b3d2b463a08dd688db025c2364acd905e33ba564c3831e2d14e62358538958b0a8c7a94ab985ae3dda55ac1f720f915c628085710a0929b602f80150026005c4dd4a2d80be005400980171401273e7798bf4927702e464948c781aa02ea423c05f19ed026600a8f7480ff0884390407d9daa306203dc8c71319017e03f807d00f6026455e805f1a922baa02fc05f15d5026e1f3884680bf351456490eb15ba24ec55c876700be3234566405fa1d62b746a28ac912762ae43b38ac500be2bbc04d8ae2813f2034428409d83fa11fc391405f80be2b6432790eb15ba3514564876700fe01f403d8099157a29b404f809d145a207c5708c0b15a22b9c2d988050f762bcc70788250d26288c63389870656174a49dc07f00fa01ec04c8e211579026e04f809d10ba202a04cd0eb15ba026410b89cf222d026604c8d45159243ac56e893b092e273c888409995d6447c8918ab906ee2ad41b1809b013203dc8695123a23e0d8c6a28ac921d62b7404e8099043a1d9c1394c8da1d62b746a28c8ca2433bdc40d511f903e2baa88ec64f1e7a36ba88dc019042e389a88cc86910813f3634984bd09b63f344ae4c39837230e288bd0eb0e362b726a2cd4515d544566458daea227284c1d95111a1d61c6456e510f8bf231b467f402b803200aa886c69719a9442e00d8150a2131a5c68c510781c244161c6834aa2070e241a3510183ee088a87fc6010bcd43f607085eaa1f702e431850f9871a18040708ea6a1ef10fc22282c105ed43d6389833ea1e725fc30d4d859b0a08c2878c3e710913aee3e98ebb05964392877ccd110ad43b66ec8852a1d72bac6cd8ae0a1d30a9c1558444a1cf151c2a086c4a1cb1bc43964fb986ce3ee285cc1f5044532f61b98cbc8fdb288c69b8f7e8d8f1fb4221405f95d6017c56686c7159217f485c50d9859a3082363caeb0d8e017c56690d92171438e2dd869d1ae5379614b90d68d8f) (ReplayFast.packedGroup 6 0x46d45f3528d8116385c3164f699ed22fd2945d225251313c42a785aaa50f2edc3e490c8a50b004c00f52819a8627fa763cec713fd1b6636c84050c6a491e1d6884924f91b66202924924f21b6493e842d248e299c316858125024a0e39a9272a50321746f48447109549f639a924094cf005c0098a670959420e84188488db3021c20286d90c5a0b4c170808b24f21cd493e9272a4ff49fc418882d16bd49fe5b3883517ed49f6403885b0d691b66202829b0c6a18b436c89cea46302dc9304e27a4362ffa36cc08724fa13dc27a82d305c249e423f88070ed2109439a840d246e499c91e886724621b640fe881d06c649fc0938a3f016e389a93fc0b901fa4984094527d895612bc00d8a66a4f313c42a784aea32b019403384068537465414d912f22f149be10982b8a32b0a6c897801505b2211c8ca871703f5465678a9195010e49e427a926ea4f7075c034526f803249ba93cc087003a0064254806502a247a293bcf1d1f8949d63cd8be6a4df179c93091e8a32b0a6c00e919524de1c5c93a8015029a06bc3178e170a4a0a54253878b0ec61f7a93ac2dd051e07ea937d1950536101493781af22f149ce40d927197f238545f0526f8c5e05348bc523f904e48fa934cb31197a2dfa8cac29b24d21c5c8ca8e171e2a00540d78f15225a0052936ca9510622d92935c85510a648743e0921e9e2b0b8478a5195a32a49b40d7926aa4db18bc0a0926b802a211c16c81faa4d30074256840500ca4652933ca95247f48fc601524b90c2201a918ce190d121cd49188715137e321442a8b3116fe32f46005231a4622f928cad195249306bc0d3862ea32b0064924429ba32a492c14d84f50112006466192610bcd49965ad879b16bd498e92a80e3042601a2930c17102a10a6e044919501160064930871724c615e42c087890535498e75880890116006414dccc302a2018c14d9208a4c302248ca801d003212a403281511985496627a85e6a49b0c6468f524ba32a022c044801d0e6a4934925851d0a56129c3b192590859497e1a3834d070244c292ec125024e05dc074525b8df21cb2927cba30b662ed2925d195249a0224045842d0e2e1cd4925862d0b021e2492784a124b3485492bcc9b109149568c8925386fa0d1a928cb550b662d4a927c01d094e45fc0fd80670535492e0449195249a007400c87632496129a903d207173949368ca8089080a006400e84ad24970194924c1510c69491e2028634a32b330c1d891950e2e4822922cbdd175e2f6c5c49243897a2b628caccc3075a212439a91950af23834920c81b246d48fe412882d17e948ee227844d100d48061c58c7ea32b480466183ad1092051c1d8801d0e6a18b428e852b0af615bc254806909ea1da491d86e510c24654109923ca47701a4424841f10ce201c1599237247648f69199236a47742a491cc363104548de5f98be10f362ffa918ce192462206c534ca6917e548d65ee87c917b548ce76a8822a463214c51189c3245f1c54916c81b17c148ae5a58d4916f92a865508c02a453206c6005227861e48964338806a4470d1c1a6838101cd48866018bb90d262f5a905d20b175d487e5e78693176148765fe8bb50d262f4a90bd0bd15a1484e41691849c3338645ee86f917b5484690b8bba904f20944138bf6a403480438b92130af2484431a521b8d222fe2909d2010e2e484a90ad2152433206c5ff5215a42a206c348521797b2294c5d4521590362fe2909c63124230ec4904c35b03f5480666183ad240214ac904520f976e1a4c5ea520199860eb44249200a41b212442083e710d1482e3498bcca41321244e752078c9e2f32902c347069a0e3407352039c622cda891d123168d480670689cf9506273a892cb47224a2d128ffcbe117f21e945ff51fd87e201a28fdc017002600e40bd817f0302071c40f83630692047c8468d771579350e6a189b8a3f301a48fbc5250f1147d625e85b309b625944b851f380ca019c20451f18e722082674c36f19d11f2e11687cb0e59470600a91c098d721846354dd18df237428f7c30123db10942314f4d98b631042ec8f4d0ba147ae61e83f90ce21994504841f029a1174230838503b947a66618e170c69479e3eb87d9038d4796403880105a20ab43b2830ea3c7124c27f854908f94666034919123314786145878e9a9b16a46a651df8642252a8eec219069d3bbe0978eeea307460c5d951db870a0d828ecc49d0e31475e026826aa3ab08dc1b051d38bd6044c2f151d18da21b2c2f14e619cc22e728e7c30104d5473607c8360a3970f5421f51c9870e2a1c09051c7883e0ed28e2c17703b946f68de8bfca3871b443678806a383004c00b89eaa37f16040d782e1002946f65fb879317c946ee1728806a373239c44951b78f2a2ca28dac79b17b546ce29691429ef73dec4f151b182f2076a07ac0a301e940163ac8b2689cb138480284e4862709c413782b3062546be03491ad894a178a8d5c79b171946a61598310a34f17fc8a685e6a34b085c1a551a3950e049a8d0c21f0e4144e63579138a33f1f64181880499fb33f4360519d8b6626127dbc7cf1f6d466e3e486f91919466606e83489bcf20943279199107a207c34984310876379c67f51998c9e20943498a0f143232144db881f19fe10dc35f51978c8a18828cac08b00d2464c18a82b8a327))))) (q (q (q (ReplayFast.packedGroup 6 0x160c093868901ce0d2440d8ba5176e2dec5ea8b491b022c3a1a8c2dd062a11ec39a83510c6e0ec461992409c37160c00b44cb83fa488a1a8c315035e49f478a8c1d0fae005a18ac2dd00fa154c39a83150cd6457c1a8844f18b24852227c7650ed212a21a8c351062a1db4251877086a30b7420f807d062a19ac16e85e1089e128c330915f0cda132c39a88671c362a1c206842b03be0d44954828d1d5e1e3c3c5852b22ce28b48468dbf13f1417e829921e9c37022c9448e1a889f0b7420f807d0aa612a4278831522be19ac2f0866105ba1cd44338e1b089e10ac91e828d1d5e1e3c3c5852b22ce28b47ef89b9197a27e2227d15f214e44b41578213255a0ee218ac07d05ba154c39a85b11ab21c5c3b38763062a199c034844f18b33c541468add8f161e3c29587de889f1994955841f15b90c562a9844f20be3c5462c8314a13b0ec431b435b8356071a18ac42b083e0c541ae835b0d0e3adc0a3817f0c6e0ee405d852b052a47ec4fc444f8aa64a448548687005a113c434505f883e21a490a8ea9a13a30f256ed2331c4d0d6e61e9153051a0ae216ec07d256a3c5416e92bd15ba06bc00b42dd80fa4ad416e866106b606bc520844b8b021ad216ec07d09964ad42258f150e2e154c39a8d5909e21d9c3b18c5925ae199c33280692546495416e92da98b318943c485810fbd132e2ed8c5886b74ad4225871700fa154c23f92d7094617848af8f150e6a4b6c82f87650b5e48ec757842d07060c1c265835b04d600e40098ea90f76206c6008b9117d62fe45db8bd50b223f3296ece0f16a94b6e1a9834aa5af1c5c2a987351ab21d9c3b192a324aa4a4443492d6a5b32d8c6f18b48a5af450434352bd803614b495e52b588964ad4959c49725654b563338068a5a700b492a88689ecf3d9c5d352d1a2ae3002961c98725854b3e5d28b6317e62edc5f58b490b6636bc37c831920b54b36960883d17fe2d2c6bb8b10a583283c642881b10a63002948c17f25214ad696092b50895417e77f8b63162e2ccc82f8b50a58b2fd45c98bb917da2b445fd52c188961c5c03e8553081a1cd46ac87670ec6485433292c11aaa326c227834725454b0693f8869005a491c9358a29110e48cc5b18b2d17f22dec1218b4885bb219437681a1226210b416e82d905a60ae420180d3257707ec041529183020d326a1c38106951b662c0801688974a4403e844b0c4a1b640d78d430cc206bc56e86b49a8716c456e801688974a4403e855320aa4aec27a84f709e24b04330866d0bc219ac8af84950896350c91dc089010e4b2c3ef8f809a87218c6a182e1085a3abc94080130a561db431b830707063d4c0928e5508ca4826158878e9d5f0a2c75780149a873c546a1444ba2be19ac330876908961f643eb9209084e269400a928f1dfd482696292cb051648241098eff16b62d3c5b18cbd162d112e7548f8125964b1421287032476269422583491dfd4b2e0d581a701760202782c3cb078a2cd26a1cea91f023c140098d42a5932d6c47b8b72a58f46441a452c5885a219c70dc2e11c354a46948807d257f1cd43359240a577154c7cb92bf09513c0e7818bd6a52301f420292790b62006c95d927d0c6e06bc61e9291002e10b42c09283061637a2948c665035e4a424e3c9c719324b0e40d8ba51b5e2eda960c5b1080a4afe00d92bd8c6e4aee0ba81a702a144b6853834c8537004c501407d80fa3c5414d8735225a2b740d792b98026005c501512d80fa3c5414d873521b644b45018eb19d62004a8c0d2a52302129a95bc81b1221496631686311f2e48c492c52b196c630045bd8b4902b20c647a78a22a303019c8a146d985c21e2203ec29b0db2460439a807d093a47a4956c14f14054926668905280fb0a6c36c9181083e01f2501c81b13f101f69469249081a10a450192b10ece1d8c24b807d1377004c2bc90c480fb27e44dd807d003d280e38b928d0d124ab450184a12555280e95290c5140627e2956c49b25570d4c8544a0393d6280c50289e313b64ab44dd528d989a4a4c3165181a51a460495552b589464ace20692b18e6a4aa2957cb951c622fba638cbf317222fac5968bb7161e1be43e484bd18e133a66008b95169a2fbc6748b12a55b16cc8cd52ab8db2103439a92a90ec64852954c81b1ef54a9e39a9214a54b152c23d84a6a547206c950cb63180207cc5a45299a3220d32946d2490db21c5c206873524fe10b40458e17251a1a2494c8841109218d41de8173025648c40a8801b0d6a0d4c368834b1eaa38a492384a710aa1d9c510892b24664a7e5b18b4906320e8a94cd249085a022c70b829b05a60b6436c871725321274252808325420d4c31a834b028a4a7a950c0db01b24a7e201929d857201a294cd249085a022c70b927f0db21c5c206873506a618d4918834b25314a6e5fb8b9517fa2eec5f784bd0b661be43de8ad4a533491c40d8ee8a51b4924946842c9ef730045f98b91176e2fac82984bd19a22b624ffcf7b13fd49260448e1724914a5e18c83bf07453ba65d28b6317e62edc5f58b49063216cc37c8ee920a5491e5bf8b4d1a9230021c8c12107211b6636c924723d14a5643388070ed54a4e70b847b01091b6636c912f24fa21248f488412462112c7aa84f51f2e18b4368842d2523022c35a5127a24e2d0a947c37d147d49de93b8158a36b) (q (ReplayFast.packedGroup 6 0x6b41588ab906c14c2e39a87670942464477f92e325414bde86b80b90e2e4bdc3b892ff23e64b04984923ba476475e1c18013046e2b2418080f723ad4c2696086af20f618c297fd1912022152c97352f7a1ae02e43b384a12322366495052c18a561ab4316523ba5760a44158923aa5771e2c6cf92bb0fbd435e201919501721c5c97b92c1094e1dc480892e702fa036c295840705624bfc86b52c18e6a128c40d8b6317fe2f545f58c01174a2fe45bd882b08261f0432792c11b7930fe4118b6317fe2f545db8ba516f6056461f8a52a60f2dac5be8b7114a62db297bc403232a219405c871725ee129c3b890110bbe4b9c0be80e10a56039430b52f788061c5c03e84f509e24ad437786af0d5a05e420386170562350c1c0878b0222367c1b052e587424b860c88138a5b70a9c3f74283874e0e8c1638282a3cf20ac8f352b187aa2d3a537c38314dd45668ac8c20913b05cc44e525980c6051491dc083052d3fd65d6864f172d231641d86be8db31174230838f1ca913de8dc820881734bdc91d80b909ee022402b8e170a4a3e5c4248c9b09ea13c442088690d5e231431844f7a5ee48ec05c87350db23fd496d88491082496450683bd0da21a2435688a5017a4b9c0be85251f2e01a462e84f7056a0adc158876d0f16367c1358363103a4ac296dc6d925ee48ec256840500ca019c31a92e102a13fd636c92f7247602e43b58ff5093e46f6420925710d102d605a803a9feb48ec9724a6783823fd236cd2f7247602e403e86d9237a1ab470b863525b612b4533806500ce1db47a988411092217c200837f23a94b6e96d86d1108146f697b923b0db21a2405c807d0e6a1dac3b684f525b612b420280650c6a3d4c93f8e19108221a48de8eeb06a221441148a2318ca1cb479553058c9e2f3a319c151052216043195303a60214948f0878b050e4baa980c78905b61e3a97fc28725fa020a6f2c0151bc94bf611981faa5f708dc17152f781724b5e39a928f903647fa846c20d03f542268448125071e077a83dc0870fbe4ba27afc0870fbd372e0a58080954b08641a349a590ca1bac0ce81da824315ec70b40b980fa269491d8121089e1da4032854b09564ab431a92e71092359c55280b9257e38a2090c1210ede13d44d2923b10823af442487f11ebe127c7aa8c5d02fa1004158878a934b048403e87351b9626942a985b10bc2457c846844f06164bd48c8928f0fe241ea947d2f51f024a3a4d2cdcb02421cd44d280570a4a10147cb844f09ea4b5c3fa878725f24bd497b85e6a5f3074484952f781c6036c8c8806924de020296bc121134a015c7cb84f50a4a113c202873525d218c42f386af25ea038c06d92d6a5eb3bfc5b192e3962e3cdc59949a582422694227876900ca019c2a592e3255948e67ad83a0a3cf0f2c1d349a5824201f439a89a50fb2459c3eb8d9f23ce005491c89f8a5170d8c1b049a582421dbc27884f51b963d7c24f89a50f1549ee381927a934b179c973852b23c24bac14382ad055e269492592551dfd4786148878a9ebf10143c44dcb82421cd47af85530b6217848af908d0952113c2788dcb25164784314878725da4bcc04080fb01754bce10981fb06aa0d2a8f0d1e10102052c31b92f1835a02ea945c8672515372e433928b0fae372a977c373103d4a2e53988069ebf04847af844f0ed20194033854b09564ab431a92e700ae2a9400c91670f1a0a5c2f3808b0606470c9454d1580ae149404392e90c6206b435780bb1a2a489a974c14102964b5e68a80689ebf04843b784f50e6a4b9424f85e725ce3d7c96b87bb0f0e1fc497786af25da036c54c80e325d201a2977c49f0e6a18c495a87dd016e020497692e9842607ec114881b16c62f845f58c0116f64394668898e9b3b2dfc5b68b7124da367296bc73525ae1abc97492ed9dfe48cc5b14f5f82421dbc27a92e50bce4b9c295849f0e6a3d7c6e5c7d922ce3f7c4888dcb14593d7e3c592e905224bac1438f5ea5d701a414b80d901054ba607180db00d23e04500ca01135a372c4fc52e78c5a49a431a52e5895a101403280670c5a4b8e31a8aa525c300648a14f5f80263f7c4888abd1ebe26e296bc63124b21f7405b8d159f02020264ecbb317a24a0c67f4121a4fa48ec662927d24761b6496b84f50ed213dc03e873524764b6c2028635095a019455280b7003206a47a986891a2a1ad4045823b06c20d8c75e8849193a0ef440d812116c62f545bd8b0f02b24b7e78e8ebea5b747a47aa9269835248c268acc0117ca2d9c77f8d1524d14b5e93e923b0db201f47cb84a9095618d403288491ace2a947a98e29016e4afe3b7837f202209841b05239a4720d8295ec7c90f362fb295ac4f509e21b9236cc62d0db21012959cb5b08262dca956cf9709524aae2a9862ca5532d942098b7ca5072d7c2098b76a47719ac2d851fb860a201a8a9c01302a1423633085b08db318b492c80891c2d0ec63cd8f2e86a30d443e087bf17cd0d465f487c917e10c56356858285bb48cc7bd407d862a01f416e8351256501f616e831500fa0d4623d878f1e2a30741d88637035e1b6203ed283062a11ec16e807d06a2457c757807d257e0d42757c28d0f1d0d461a882dd00fa30f433886650aa612bc27b84f524f20c5423c847b0c723af41f78429003610ac0ef80170e6a210c3f8835306ba) (ReplayFast.packedGroup 6 0x152c3168a9901560ec403e8d17216e179c07180db137a16c45d0854b0c5a452472a849f009a1dbc02b854f13fe083c14785810296098c690834704d24a52131c76f07c20d0c94a826306c12e86853806907660a241468ec693ff32f425290a700d20ecc146828913fd26f61d880ab1a2e01f42f38ba101b642dc6c789bd1f2e1dbc02692ad00ae1ab4147808306fe4602147c20f002a0a3c119830307660d0c13549bd8bce363c06d80e3216e1cd424f8769214e01a41d9828913f226f44d683771039363e5d080db01c632f63b5849f214e01a41d9828925012e8606d80e30b631cd438b84a52152429c034836307660a2440e89f8876302ac03e83b10aa616c46ac90a7076a053c9814a01869a04741a344b98c9e2e821d8ca01015612ac03e92930e6a4c2c3b48d1708fe43142568a031c1a019c0328cbd0972345c9168e0d07622ffc5978bed16fa0dcc8f84cbda47e38640fe822303ee0ecc1f0922d15421c544df8c850c5a1a2442892bd17e62ddc65e8b2894031c5c055807d2526431439a930b0ec61d9425380650972363c8628e0d140137e600a828f047207ea25cc3e1097237e2985c0ab1a2e01f494990c50e6a4854984ce0d010a4c163c493010fbd4c0e38b84a1214e0ed40a39222a527152c20290a70e2e0ecc1da912d029e1f74146828925254bde77e8bb08297052c07e46b381161aca979c8511446261c2ea529ba5362ea2969c089246138462d98e109e073c0c5e952a381722e7a7aacbfb0c9e2f4a05cd30517d902ae39a80b90e2e02ac7aa866b1ab21d9c3b192a30cca154c9695239910e090a7aac0ab0aa618e405c87170e6a3d543b187651ab21784330881b24722d8a958caa917e548e65ea8c0117fe3bfc94c8b7b1f4a3e1e7c388f6a1d72a5441e4f558156154c31c80b908fe1cd46cc8beb18022fe43e090eb1ab22e443308bd50b222f547aa8b90a1d72fac6008bf90f822ffc5b187170ece4a846a0925516f5350647b8d41131d40ae1c1845c9f9b2a54782c83d1e0a2ccc6b68b4e9bdb2fb45dc8bfb17ae37b45c946339e0a4ac45994117a1d623da055c0ab0172045c420884920561cd46cc863317aa30045f9847f0e6a3f3475e89da9f9b2fac3e48b910e6a2fe42c88f559f9a2eda319cc0110be276a055c0b9022e2104424902b077a1cd491c823d0eca18cc2528c5d193621a440d8aa716c62e445f58c0117f22d245bd8bb710621f0418c8413097a263c5118a21122e34dc632892b1a524a7c1d08813025618c434486d10bf63d5405580bd067a0a84435529d86d2207292fc9a5103948e6420884920560ef438b87350ee23af43f88e070f16152c95282750562317468781730c621a249198b6318022d245bd883108260c6491c8158a0571cd43b384a10ec6317464d925e822f02e48158117253a1cd438b87630eca129497992f51b32475a97acc0116623cdc5a652f3a4aa4bae83d9228a5bb17fc85b529d817240ac3b181170e6a4a946c7d2291b1e4a26795881b17e62e445d28bb724b31f2437c90c8a3af2d8c5968f7b00522d228a9c85522a64a0a8c0c099038e0d828a9c7c9053544c689886e8a0f7206c4ed503196c207cc5a3502b822e4a9a4edcb6313b63dea7efcb6516b2193c5a949db88262dea14dcb5d08262dd20a5c1ad02950a469078c00834b4abc600414b834a18ba08bc0b9052229bc25281170eca1d8c38b807d0e6a052c14d928913b649547ef878b23c240ac35a863093b7276c433907a853729bc14d886124aa3f7c3c591e1205618c4818870305620c2c36b8460a0630a5c97583052386179a7efc7d922ce00547ef8abd1c4227e214dca6f13b61e2c8f0902b0c621b3c2f3930305351b3e36886cf20f540ae92c8d0f050e454a61fc1450c61276e3ec9167145a00547ef89112056276a0a5c0b9052229bc25281170eca1c5c39a8de52512052c92a92f48297379402b87650ec61cd4433907b0f761fd40a58c3f206141ee8f2878a8297015c3dd8787029640c63188689245236745118d3718ca206c5c88beb1fae2eda0a5c40302e6052c687808125e603849148d9d1452221c40d8b63165a2ffc5ea8b7b1f8a2c3a6cecd9d131e2d9496e8b589bcb1abc31892e9033a1fc43f986ea852302e408b8763254a46043c4878f0fae015c1484c3fa5d205043c3929c94df14ac81842fd850e072e17e82b8822f41ec05c871700fa30fc3b88633022e0e0c2528a6f10c6419422e8301060e01a444e81cb19863792537c77125824c248eb8a6f22fe0a440fd4117822e30fc23f873525ed40a62959028a5ff2d643498b54a5ef206c5c88bd517d630045fc8bb70b221f047e649a5969a0da45bf411790ca30fc83d80b90e2e01f43b88633094a4b0498480e52476045c2ef85ff134a1b4c97b8a2d002a004c55e8d4913f14bde980862b030601a414382fb0571269643286310dd605bc4d241178bce1bbc898811701aa04441b0917f007948ee1bf8346987f41ec05c871708fe1cd427a84f109461d9c2508c3f24aa4a8a61fd23b187e497e91992a0987f0d1c1b1881b1802483c61f523b90ca1bbc37286af24be4a8a86bc2b5081118ce95284a723021e243c7930100ca006431980890fbd41ee86b80b90e2e01f497b930b0ee20e0c97f91f320f648ec2958789153a18b283dc089010e41ec3ef86310f16))) (q (q (ReplayFast.packedGroup 6 0x1dbc920830b1866381c15886d8a4870d548af855300fa1cd40559177076a0ecc0a78289140508968bb828d1cb2089483d4e6d86aa19ac8af85530c7201f439a871709461d9424e80ab029639b483d90df247e48641d983bd107a2854632923317d630045db8b9124862fca86fd15f0f1e420e3148902a0f70c2c8bb82b89cdb12748af85530e6a0a2402f814f21bd38468bb83b6943b346c6d746279b9e12f450e44cb8996420c39a862724e5368e40d8bd5174a2edc5f58bf91b462e42313d25d092e0d5473692870996420c344807d0e6a189c708907b2535384684184cb06aa39b433286b300fa154c92e801d092e189c14e8717187a326c15c83070ee1189e61e86271205132e1aa8e6d0ce230f4943908324ba189c2a9863900fa006c23f873525123864481927f10362e945db92cf17c2384462e84caa5131cd424b8ebd12064baa736d287210649743448735243239b439a849725114a1e84183550cd6497424e927ca503189c481915ea107497400e83550c4a154c23f8735183a30cc81493010f76420c94092872286018c158868725164c12946c81d18014a2e7038842a50f1a2431c828d187a48a490c882510a24b0c511528186aa1894814930524ba0d5431293012052005c3358c3322be0abc15682b1051a125424e85e1034630743dd86890c7201f439a8e070ede1184808925fa4be2ffc5a5929d16f9497e54a8fcd141e321440d8851180149761aa86270aa601f402f80aaa44b0a241dd517da41645c63cd8bd0a1071ab43578016985346ac5c444b989722f420e5d177039601a21aac35508f630a43164c83a2fa1b9a614c35508f6006c6148c830c6a015c84149cb8f2a272a8a9c30325f54526186838308b544168a988509ccf2e948648bb69cc7212424c917098530d5423d8635028e320c73189d90e6a30a424984991ccd3dde63e82309ccf3864344881b17e630045f58b91250e2e92614c35508f618d40a38c291905398e24d8c2883970a140e54d158b6635ca130c28504c20ae2641c35508f62764641927c99d315cc2c0880699071cd424b849d25192e8651186f918ca34a24ecc05714de1b3e980801689573ddc5a0435586aa02ac03e87351742320c2558e6306a912ae03e80ab06aa2e8467487351cce276403e80ab06aa2e8467486cf02961cd43b784f1095533a6706862b04c512ae674854b22e633a431583bb051a0a4c3c3806907ca05f42558d15137527661aa80ab00fa1cd472c89d91ccf113c2a5910493b32e841aa80ab029601f439a89d88d9f2e841aa80ab00fa1cd453786cf0eca32f4641cce90a962a66674862b04c60eec146829300d205f486f92f113751b3e38b8ba106aa02ac0a5807d0e6a1b3c8a489d9052a399c0fd49d99532431402b8c8313f23cdc4ec514986aa1b3c731ca6f174202ac03e8cbda60a2a6631583b48d9f2e841aa80ab00fa32f43b18ce90a9618ac952826319d218ac1dd86cf051a06b4040806902fa02ea367cce90c560eec14682930f0e01a44dd83e502fa2a6436785e699d318d41d7878e997b2e841aa80ab00fa1dc427a84f1094245cc53793050c56098c53783bb051a01a41f2817902fa21943778a9925e21ad25d0c355015601f43168631231e152c295828d1742113c1d9828d029a313415b92ba9743052c1aa80ab231e0a34318814d0c5a14ac03e8735076631341f182b70956365c760801490eb27047f844aba46627e21aacba1229207941aa80ab029601f439a8ce90d123d8c31a80571cc632f411e8769095621246b38997075e1fc43fe9225002a155c92e881b154e2ba45f98b7b17d63dec4168415082e21d48c2525da4be3002912c23305c532f673180ab19d20d540a5873510921a2423f83bd07ce48a49198b4917e62cb45f08cbd17d539b640d8e6c9cc70d5493e4ce9974202ac8a48355029601f439a92ad25021da414483b307de0f8c91e4ba186aa273c424807d01560d548a48ce91ec6015c31a89cf0fb61db41d7920d0d5a00541198ba11bf1363e1a8885099d3398c94043558156052c23f87350e2e452400c928b0eca1d8c5438d8f22da21241f783f11a1e4a9431a83af03f618141aa835f24ba33a440d8c709b1f1c5c8a4928b0eca1d8c055814b00fa1cd46c78f630c6a015c949828907660ad41f18df90ae616043569224a527051c687928d8d124a226c7d23f03ca0e4c31692810a0e385c14f82891b1e155c1d9822907c648cc5538ae917e630045bd8beb1ef61be420b841515521f2403c89cd120a27741408784a51702ac8a48717254e483442483ef25021ab43578df8a5134a240d252818c5a18c42a5922d828e01a28c0d17f1b1d4526055807d0e6a4a347b19105a18a437e4fc881d1eab00ec01e928a985330a40344ec7932e212a731c28907660fbc4e74ded8f262dca6c7c28903f5272e6f689cb258932f610290170f9220b437f90de84c309841714ba184ce0b8a4dec86118d10ec67aa8ba2851f0a240344263852a0eea0a5c0ab00fa0ec40a585530bc2457c8538e632259052e05583b104c613d42ef828f1f2e43140a589bc93ff0f8490049bd8e6a1dbc4de820f140526f63b791050c15052e1d8826309ea02ac2ef828f1f2e431403e92dd02964afa2d8cb730f362dda147c717094a44b2131c9bd0762179c06d80e30156345c03e85b11742) (ReplayFast.packedGroup 6 0x2eda82ac3bb05c6053400a4cbd8eca017c00f872118e23af439a923298e3345c10f8c3c953318a41dc462b84420adc889405f803e1cd402f862b197a366463890291d1e2a627a4d0a707693a3e78a81af1abd32f670682951d1e1494295878b042a01a43ef81471e2a098a638cf2f18e227e254cd029260a14b43128525153232f2638c14f184a313431b8c591e2a1494295806918e2004a797c52d08fa1e242bf93049d1f383414a81fb0a561e2c16f87de9c37457c2f54da38c6218b40a3852100d1368610d8720984b053c6268903076a18dc8af8a0303021534343462b80be4a9a1a0ca0302a10986612808482a31bac27c86e880bf054460e89fb0eca007c02f862b1abe05340d781ad04c608ec13083b506821c82130c1af0e42284c13082208c57017c0a88c1d0eca007c39a862b0e42085c11d8da1035e06b474c834186820d826d0cc1d13f64ae252dc38b233118ae60e89fb14b630cc3c7862b1b4206bc1dd4da1802a004c55e8f371359017e0a88c1d13f61d9400f8d991abe3684390821f00bd31c60d58c709b4327ec60e8d5f0e4205345098da1044210ac1314da1856e0ee26afc0131221017e0a6918f0c6e1494215805e98e305fc05d4c1d8fb23c1a5d0cf151ced280e33192d493f714ac3eb878893c740d41dd415182a222224e3c41f23b522266cc8c0082a30544344923f0ec61cd46cc8beb17222fcc5db87c90db3023c6e744f18cc2178a0a8c735245205443b184f08b5f178c2f580e10c1513c639a92191b322fac5c88bf3176e2f543e484cb9742383a1c8c7d3113505460a8801f0cc2328c626862d0bc617ac2ff90351b320d56390821f042e1f7429089f8853b1f2456a41518e6a48a40a887630e6a36645f58ba517222fcc5db829124b1072e34989fa82a3072c3b18765003e05444de85a722ee0a74916863085f71c0c034415183961d8c3b2801f0e6a3134390862d0c62051c0a8821f042e01a42908a0282a3284c0a882b708150b760a78c268397198c33380690eca007c0e59177053b1c8420f821f2225072e39a801f0eca1d8c3318667039601a2130c2b7076d072e390821f14260adc0a8c3b3081a0b72055cbeb15b22fca03ec017029a18da00fc01f015610141aa8553095a132c0e586370ce2006c39a807d02a20224130930524e5098600f80ab080a0d542a984ad0996072c31b801b0ce201f40a88087187a18e41308c3305624a2a130c4ad003a11fc39a8e19053a271c130802d18ba464c0fe922e84c349fc40d92ce80fb007c055840506aa154c25684cb039618dc61e927920aa01f41f78eaf029a0e443b687db0b06005c17d82608723007c055840506aa154c25684cb039618dc0a68c3d07de49e482a807d0722210a257cbeb165a2f846e48b4887231fc436c83b283970d542a9801f015612b42658f490cce101431b801b095e13d493c81cb02a202240ce86ed24fa381c98241cb803e0d542a980ab080a132c7a4866700d23abc93e414b96f60f545a440ab829602ac1aa81cb0cca125c00f86390e6a0e4491e8da28723007c1aa81cb0cca052c05584970c0a154c38b801d08f630f400d8671099618dc0a88089010e13c40ce8f5300fa1d94543823b06c216bc07483908b5f317491144f19d7a326c3b89305060e4202274c88900d1072e0a580ab08f6132c31b801b06aa05d40a880890e6a072c98292148397052c055847b099618dc00d835502ea05440ce801f0aa601a424b801d0e2e18e403e873503963a3c60e8c330f761fd415884612432206c17fcc0116c635045bd41cb8c6e05d40a8819d010e154c34380690c7211fc93f829d25d62184185846305720d8c8c88821259d052e17f8717003e132c1aa855300fa052c61e86710cca0fbc4218869039616bc27484f11cda1f6c63884970e6a36846af45afa54a129c2d78eaf08f21f6c31b8583029a005a0a5c3550aa601f40a58069028e017a0a5c2ff09960d5403e89e309d213c473687db029631c68418582829701f41aa82ff13c6125c736814b0ece018c38b84cb0aa61cd46d0921918e2072c6afd2b7029a48940404c71a466486a4f1c01f05fe1cd49528eaf2429208e36e846085ff1c5c00f84cb06aa154c3b192a5094e006c23c863702ea0534034882305fe0fbc42187fb0fe21b648c948238e2e429c91142ff803e1d8c95283550aa6132c253863702ea01a475787650e2e18e403e847f0e6a486441182ff0f7631c44f18f2a98e32edc76a8d5e93c7278c4e68c8b246636bc5d249e39e5e373c18ac81b17210bfe91f801f06aa154c265863702ea1a1c034814d08f218e403e873505fe0c5400b828505c60ae411483bd107a2854632923317d64ac460043158b420c5217fc7ff05fe386a411c5530d0e01a43b1876508fe1cd4430830b22ee118422e81d906c64a344118c7093971bc4694444fa2e22f3200fc3550cd601f4227801f0ed6125405590df139d007e22783550cc219ac8af807d08fe1cd438b84a3093a02ac73691811206053c00f89cb13c539b68418eae8db30a1470d444f86aa19ac736866122be178431c87350db2113c24a876f248211ec60e8c331d5e1eec157901124be48f640d8290889f1b641aa866b1cda154c03e87350156052c227923d21bf457c14690de8db30d543358e6d0cc2457c265807d0e6a490c23d84950c6e)) (q (ReplayFast.packedGroup 6 0x76e206917083971a2485381db21b631348c78f81039628120edca9922bd04562fe86611946426c64192c121b61fc4430816f033a007c08a81db23c2179406a803e95330a3454c878ca45b14942d2866f0aa9489635f86bd204e226c4bb85410b2948562d28554a3fb45c48c691fca3b7317442451d795c63c028c9c89b0d8646064bb85949cef45dc73b5179a44e201c168878ca2e30ed41d981472129444e00f9082a203209434b8699184230dc32a83d9107943ee0e88d94a1bf08b43e990e4a18f16a44308703068301a40eb8340a12b0a340344a05851a3e046198a04a10714943318554a10300dc01a872ea087280c8c74f7b987a463a6bac5250aa931ce1ee8c7289e317f42784d55855e440263ecd712085159e3498b22898b159c2f7847109892b76430851583b2353219dcd7506750bd633585eb109202f48634243833a05bc0ed4115994616a42fe8661190606740b7801f03b613f408a85e484830dcc1ba8af4825b036c2f5404f9112090400f8add009e04b43908d9917d62fe45b187c104861d9c108821b1722450c61e85251092495c0348b7b02fa05cc4c785eb0c62288c5d28689057f34dc13bcd15176d090e5b18b2d0486283413b8efe84872d8c5fc8b7b2102263c2098243145248e45a4427787ee420a121c2b7042e31742929142825b013c56e82410e6a183493f83511b322fac5fc8b6317e61be4096842f1aaa217c5ea8243047a1d9c5c8859104ee288c5108a2518ca27744fb80ab15521e5c3f792db096e12ec15f82f5120e23ac4b382310a2a09fc3c242779aaa217c93f82911b1d090e6cc8241025a425456e804f254104b66cc8bf3009e2d8c56e8bf917d60d4493f873516f6104c4c78a23144228945148c65125627dc44380ab155204b45a482430ece3dea121cb7b17f2090400f87350ee22cb417987ef0b0a42041de8c5d087a1104337855506c60dc40d988410a421c845878869042e0d14301812301ee27e2096cae9154e298418c9297077e090c1d08b2d058a07b413b876704622e4463e8797097604b284ac37d07ee0d1c841c21f187a2122840c849108619944344e2b93be289256ec241003e013c56e8e2b0e42415610f8217187a450c424852518b938ae6cc8241009e3af43b1873513b52b7612082c9009e3af43b2873525d911d69688bfc8483090444443558cb2195c4474241803e2b747008d9915ba1d9c5c88beb04822fe43e0804f16c62ffc936801f0e6a2d241aa8bb7097a38ac5118a211a6e3194508892b1a521cc437e822908ea10341b080eb1c8538ae6cc8add17d6007c1208bff009e2d8c5fc87c120aa2edc5748aa714c249b4429906720321eb43d58721186e084410d8157212a450a1aac36307062dec4c7835514412b760278d9916c62ffc1208bf9165a07cc5a48add1452221c840836306fa2dec1e28e2aa1032b7451488871b3209040278b6303e62d24596905517f2007c7978721043e085c8a189f90a4a01a406b8145069202ec1de83f501ee2dec58782f308260dc421e4adda0aa3664120804f16c607cc5a48beb17f21f04936801f10a6263c428840d16f61a24148837d1e5e1c8456e821f042e0d8450190fb13f141566cc82411c4d11d65b18bff17f22ba45308e2716924b643d68773249a39b42a3815f04ea1e2c3c788970a56241423a4c118c02304273dc0f700751aa65678a8d0d51305e37d872a95bb38d473d823915b90d566758c1684831cd491483550ec6013c00f82410e42087c10b91430a4a14b40348e1b1b322e945f58b9116c627e40a280d7017603ac1ab8bb7069212f42d983f5030217dc5bd86311a6e1a245118158a03f38c457e4e1b81c6386a120c04f24da0d543b187650fc6007c39a8d9917fe09045c84f71986627e252fc87d12fa0e52120cb4916c60c641e58b2d17d61dcc38280291eda245c6328bb7097a3dc452f8b4916c60c641e58ae914c2214c3988a2104822844495833d25b233dc0b4854721213dc648b8c17982e31827b6c92d14460e8480f8852831b065c0c64e7b83f238d2736c3cb06320e82733c36d06ee2bda52fc7bb14bd06360c6810c872b1384271853f0b2d0d5639a92290e6a4864733804f24ce1d8c00f87351b3229845538ae917d62fcc5c88b630f921be47bd8bb71b9e27344e88a1113ba289442890670d12483c1ca8b6315d22a9c53090eb0c72151c3d18f010cb22e9465185eb0c5a036c1aa4395879a0f3c1ca8f711e01399e39a804f0eca1d8c97a881b23ad31668bb91c69377457c31842619cf635b20d2c9bb1899017e5c984bd1771013e00f805f009e1c8463881a504c23cbc62c8c3d10920fc40348525218a4c2262cc2b718b239b442442618eca1fc47b641a59d522102027c04f04c21d9c0d246d98a0e1e12027c6d906a2017c00f87350e4236645f58bf30df209843b3821104362e4461e8841241a21241f88069009e27e462691d10d12399a130cd9900be007c3908c710db21f6c3b88a1320aa483461e82b7042a210c867886904c227e282acc7114261994420884910be0fc41f7831700d208842d181f50aaa147482a8cbd885645e2027cda30a421b5402742619426088415b90cf04c218ac2118421002d1b6636c873500be3af46008765003e1c8463892328db3017c8b687630e6a32f45f58bf317221f24416920f0db2) (ReplayFast.packedGroup 6 0x76e853904303970a3410c82b882a3062c36041159b322cb45f5804f0ede1cd400f811503962fcc41687c903b62d8c0a888511452221c19d866b1ace21242f18b7b09e20ef43008bd5161e0dc475f433b97e620b45f587c910a2288c63280ab165a4614115822d16c62f84268879d05ea2e9441687c910a2289c4db8a23130e2ba45538a610fc6334c3cf82c917aa3544447887b11263d444568cef064221cc24384bf0baa231406542f59d7a2dea0edcd9917d6072c5f987c9105a045400f8b2d009e2f843b781db0cd6359c68b84f11692483c102901710a232c417a41db9b322fac0e58bf30f9220b408a8b2d009e1dbc39a81db230a2144116822b1446289c4e1891718ca26dc055833b10ba0f9c4258341987a0c2c8f5433b974a2f843ce8b2d15d22a9c53084d10fc62dec8b68bd50bca2d242578205202e1e7c2438d510682223c2e7833a8bcb2f545d28ae9154e298468b8639187a0a7c1a0cd510d7a30dc2ad89791221076e6cc811522da0a420e5c1151d7a3664027876f022a054400f922d165a2f845bd81cb16c6334c0ac8b49144e0b2462e91db108626dc5ea8639187a1fc47c081db044b36c458741db87020d241a380d3055e3dc20e5c04f0ede366408a801f245a072c8fe81af085227ec6af41cb9b320454027876f003e48b41a091fc82a30b2414841159b32013c5f08bff1c4a36645ff8825009e007c5968be10ede072c5a4820502a204541128a9916c63bfc1e583190bfa19840ed85e5144602f448b833c95330894027876f02a22a648b84225809e1dbc6cc81cb165a2f845a48151022a007c5bd8cd316c6089460886b318621ad40d7814d1d32240c8af840b02fa17aa618c8670a561f5c2cf8ce90f1a0ab49134c118682309443887d70fb2357c0a68903137521c66cb8e0b13f10d0621584291abe14ac3eb909d0f19089600f84f0822b1a2408a829082a336640e58b4917fe20940278be117d62cb45748aa714c21dbc26887e30e6a2e940a8822517aa193c3d787b10682261c69b8c6521be2edc2d990331dfa17cc620860f10aa065463a4341904a26d450a8a231d1a3464428805d186e1f4c4be8c210b2a409c36042258396013c3b78d9917d605441128ba516922ffc4128be1165a2edc2d981db0f621ebc1a041db90aa076c0148b6286832d245f08beb0de22ba45538a61144628844e1860f129a2844257831d18e634920edc5a9222645dc0ed8854844b013c6cc8b2d17c22d241028bff17d61cd45bd814b202e1ec45d28bff15d22a9c5308bb70b661ebc41286f1044a288c68c8248844b245c37f860f129a0cfc243831d18610546148868916922ffc4128b2d17c21cd42d4911310e2218486383410f761f5c3ec82251abe2d8c0e883cb005205446a686392599089687d822490e32e945a48bff15d22a9c530873516f6052c80b8bb70d4a1a9c2d987af0f62081441286f10492245c63286ff129a0cfc86f8487063a03248ac4249904a285481781f1882a31f20e5cd9917fe013c00f8be117d61bc45968ae9154e29843b784d10fc61cd40f88a99182213c45878bd503962d8c1248bb710e2288c5108a2718ca28444db87b121be2b8c6d287af118b017461b897d118936963e884c30e55231661085951b4921c65968bff161e2f5493b8b7b2322209442a840d06fa3b14832834903ba067c931808724710926278829083972a64412922f081a072c42a8a27145226dc443824922f22dea124c4f117aa304458783710382231421f41cb953248bc27881cb0fae1f642158d5e83e336645ff804f17c22fac3b78ba503e221c41248b6323f62f543d8882515d2298426887e3176e40cc68c8bd50f5e193c4128ae9154e298442888550fa6475c50c89b7244947ee6cc8beb009e2f843b781f110e20a42124c3e122f248bc61383b30a4a09240a6829313f6005a8bcc9fb21f710842118d5e90e316a443088710d5e1ab46af87d923f521c62d49113232221841a090c706161f5c3ec90fb1abd07c65d2877317fe20943788b2d15d22a9c53087350c1a2dec3d881f110e22d8c0ac8f870f5e288c510865918ca0174449896f176e45e428c85610fa21caa8bcc6f10b662604190831f10e6121c26088d490e32cb45ff8b7b0f62209426887e30e6a21c45ea864f0f5e490491780670a4a16948bc87bb0fae1f644288d5f144205345088dbd076945e64339178a483193c4128ae9154e29842068855144628845138c65142226dc86f8d7100ba30dc4be89110aae3a3e21584291abd2446610859503721b02438c5a9222648bc48886ad1d1d07c60f885a522260a42124ce0d029e27e20f8cbff174a0a4434487b10ee620945748aa714c21cd44888b6308260f1492086590cae30dc4388a231442319486f824903e121c6209882515d22a9c66e88530fa621c461041f192561ec444b8c37120a30840c983a503e20e8a920cb63078a1dcc41286f115d22a9c530860d21d6350450a8a0f0ad61f4c3d78bb70d4e16cc610894b12d20c8418f851910de31d424388d49223429c9208c4d21b618b44fc852b052a30741dc814d12214906501828d1866433c1dc89f90c5238328c7d15f231d48f6145926ea47308ec1b05171a2ee107c8b85233a2ee45c2917d0a722e12a6629285a5093e19a42aa4a058d262b3a096c63121b604b42f592e924c1)))) (q (q (ReplayFast.packedGroup 6 0x1ec457185af0fa630dc5a48c21031e493216ec4bd104a1bc47018ae9154e298442a8159081a06945bd8991139a32c42fc4269897a18e48af829f04d2288c5108a271a6e319450889b71fae17e487586bf0fa6062484c4269897a20943788e0310a221547a087d3034a22544c889b31172163435f8ff3037a3c020d2ca110f5e158a096cd99020a2f5439a81150ed22e440ed8bff104a2fac0278be10de2380c5748aa714c209dc0968a23144234dc6328a11003e1ebc6518269176e16bc7eb8d731eca2d243e985bf1d1a1ec4449888f10e6226c0f2818513f206943598c4c84d318e48af883d06120ef4106412d820a36645ff882504ee076c08a876910a221543dd840d10e2053c61289030d66457c0d2801f035a231c30585e2820b1cd408a87691b322e440ed8bff104a2fac0278be10de22ba453082770b8e183435c833b176e12f40828b6304d2288c51089171a6e3194508892b003e1ebc6828d2904521eec3d8812d1ae617e45a492d9102e03ac48a8e8502be0d8c68f840d06c109a6428885502b21eec20688d316f5041608a87691b322e445f5804f04ee2edc25e866125820cec39a81db17c21bc400f82dd020a288c69b8c651a0a34a465182290f7617e40758e8f1b2e178c1b089f904d2470c6124105969212f433086b917fe20943788e0315d22a9c11e87e310a221543dd87d3081a178c2ff8391161e2dec0a58367082e225443e8079134e25f448586e1127e257c4c883950bf204143d890f68dc31ae45ff88250b8e183450887af1ada196c0ab8c110dc201a2658cd0518fb03ac1148eea98632ccc0ac8b34825b19842f185eb01c601a409686e18612470a048c09701222b3c25e84e285bb072c16e4391861a21848bb84610dc249ea16ec069003e386a13bc77303b6013c08a87690e6a18346cc8a61154e2ba45f58be117222ffc5d286f1104a380c16e8b490722264413b48d387060c343b4833b10c2118c22e81d703a2076403482fb009a0adc2d0826b046e026213bcba504ee2e421c8c48b0de227045088c5b0f5e1ec46398201111e224c4b38f510a32260418e8873096e235a16ecbff174a1da45c882dd11a62e943788b630e6a1da45c888251c0628443d787b1057e20945748aa714c221540ac840d23ae2dec1c88bd485bb2ffc3b48b9105ba234e4c8827685bb1cd43b48b91104a1bc470189c11422316c3d782a905ba0afe15f8a2285bb20945748aa714c2214442a87bb0fa6103463e887105ba2dea462c201050516e619885d487230cec1c845638f62475a1c8c30d071221848c8845c8677169c88942fd87c2440a0edc04f1b322f845ff8e251b321a240ed833b05fa457c4dd90db0c5a14940348141028a34944fc42fd809e1a2417e433b8d12304217ec8c50521076e6cc8bff009e2f845f581150ed22e4439a8ba503b60bf45a487b114c22a9c5748b6306322094378833b142a270c4c3894d0f5e316c2dc85b7040221cc4498659019237f219dcb6306320f2c24586f121d6195c19d8715137e27244a5891d0b960cf219dcae918e6298444788fd11920c641e5848b0ee61bc4553860d0ac608044c18f51129a24b414181931f0a04e217ecd990c1a1cd408a823d009e29845538ae917d62f843b48b9117fe2e940ed8b63064a0e445ea868905fa334c19d439189161bc43d7864f0f6230c41c88a15141e270c4c38c651252234a618c48b0de2288c51089c3130e319449588d398b6234c2e8433b803e280c19d42fd9b32076c5ff8291053e0c945b181150ed22e440278be1174a122c4128beb0de22ba45538a610d1208f439a860d05fa285450789c3130e319449487af18b6234c2e8894d0cb20c7c27b48d3904a3be42db81e703d24394427856b230e064c6f242fd84320c24031829f064a2d8c3b48b91174a122c4128ae914c208f439a8c3121b60bf45bd8cb11ae227e43d7889703ca3e0447487bb041234444c741db9b322e945ff81150ed22e440278be117d62ba45538a610d121cd40ed8b491e9a2f5446990429e9b122c37886970d321ebc3278fcf0f6228544e189871e993f3e41286f10f6231cc447889b0fa6362c4e68a211b5b439416588529b17122c4e08c8b1e99234e2578b49022a1da45c8804f17c2122c4128beb0de22ba45538a610e6a0a7c184820d07c62dec4698d6d142a270c4c387af1e9930fe2ec85d10192362a469c4af0c72193c6268bd513f23e0469287f10fe6053437581a11205076e08a8d9903b50e4641286970d322b8c8eb888f0722214a106c28d219e08344fc433b867601a46d68c3f13f1158e24586f118e608044478f5112ce252c18e886d096e234c2b1851883b71a240ed8290986318e46de88f718622dea7b8c3e915493ac610c923a9bcb205c2dc8ef903ce07a4872884f0fa60ea41d0889502ba3f3a6d6d1371a4b27ec653cca70029334e00e91b2994f1f648f04c31871221846538a99069e30c40734ca38a5a36b423e48c580ce198465190db1bca48c48a7420d841a0a2c15c42fd84320c240318067071221848c888c515320bf41a78eb101cd32c610c8631016e4042618c1d10dba459c9254a99871e0764232491196ba23dc5ba48c590c2074465345e58a4a383225fc17f00d112be29689fb183a01f20edc01f03b60cee2d3908283b7076c13382692151072e1f483090395) (q (ReplayFast.packedGroup 6 0x2cb461b888f061a21b477984c1161e1cbc39585f701de4362779c38f1de51a562d98d790d7a1b1434a81c29de3183477851598d2a45060dc86be8f871f0c117872ca27f10543e988569de329845538beb174a2f545db8b4916f6300414885b306320efc418841302b2288c5108a271a6e253449589b71dfa1bec37e929f1aa23fdc7ea8ef0a26f1a4c0ed5127814a0a0a7adc413131e3d6c94b51139cbe31722d5c2b510163ab42d55103867209a44894d1f9a3e291a87dc21d247536462df8d90a1d7085c38d50e58aa61c62442c8851bc5172687287190e364a942e4509d88264272872c7190e364a9410d821122853b4e25e85b3122e34dc4a6833d1a2a17dc37d86fd0182065c76950cf8e361c6495290c7a6022ad43c741e1830606840f04f0f8b661bc4787509d878a0c6484e50b78962161427d4faf8e260cf2787cfaf1e1d42761b380c71e9f3d3c817508382b2328c5105065856e01a2787c6f109161cec4e58f0f23e905c616a87e081cf02dc0b880e698a3205c62883489f73342c7dc505b8de2122c80550578aa2202a808c3f5227d402e82d85d09f9f3ebc6944fa3a0622ff27afc0891ebd3e1610b87209ef700549424c7998f21caa2b7c56f0a9203927a6c5250cc618b2438c01310e13cbe4b989709e2b07d401e4d3b897a34ea788d057163d3be65dd87c917653b768938b4c9d530acc15b84609cdb086c15c42518362285407582509cb715ec2984e1b843a40426fac3fd1d6137b61ba8af69bcb37b45bc4da3909218c415b817300d136360ea86e699bf1bec2484c33855e30ca658c78b0562101a0d5c1a10356049a4ecc389258d26e6183845a93531e2c146918e9287193c5cf48e3905639b241acf150f162ad43904269906a09a2444c36d148521c600a801713711db60eb86ea89e304e466f82f6841b14b44ec408f9112013e027808f1b322f82047c08f1b322fe41068e1488e3250c829420d935221c4047801f09e2083433585eb241a495c29292e6841b26a46cc8beb011e2fe43e086f111c62d244388ba5041a4834658420d9b3226a45d2801f17d6023c5fc87c10de2238c5a48871009e1db4238820d19632d8c9078bb70b663492238c9a9011e36645fc8beb11c621c4027876d047a21a45bd8cb11d520ef423849a990e219946cc8beb011e2fe4471804f0eda08f43b5801f1352212450683bd22e611c45bd4d8b968e36166bb8b0c9aeb217c0174af996660dbc57c420d87ce30f41838f2f041934964188ca31e21271e11489c6994720c476e44f191c621c4027808f0eda08f43b58d9917d62fe45a48b7b19460ef427888691a4a11c63e086f116922a9c5308b631062104c18c898f14462884632894d1256340c5058471253e0e8405981ed058a3612692d1731a3f19bc42044f18cca1f04378801f135213c48b98ba516c620c418c898f1a230e545114ca3811e328c4348cb1908621c2651d00b10e131f606f88a498232dd41b48b4293b720c420983bf06323db2471c08f10e2013c3b68c11009e023c3b58d9917f221c470a88e313b621a2608c3f7109219bc61e89f9843249524edc665003e21243328c5d1353168c6ba48e3a2822102469c40d18f908ce11991ce8cbb01744d4865c918f0a540fd4871811e013c96b417782ee05e41a447fb845203ac3f9c383083e0d82370c0a9019918965f285cd9b362fba257c3e1238d0eb630090b687231cd41b78820867735dc58942f59ea2477c43642d986de2c4a047c08f11110afe14683b884ef0b641da42698632252a104c0bd1b4d06961fc884a822b141c13a87848157270467585cd1301023e0278735022a1da40d28e191b322fac5c88bf30f92082404780ab1ace19ac0d28d99022a1da402787350c5a3e5c4ed866b0c6217ac05b88490bc618b468b814d07de45cc1d690351b4614748e9811d13f2357c119836084131a240ed8a2318ca34a45db40ab8e6a013c08a8769011e06946cc8b9117c22e945f9882d17d62ba45538a611c3208f413b8b6305922f5415f8a231442270c632879d18b602ac55481e70f3e12dc13482091df2238c7d18980857f2d8c3e4898f05e909de08a8769034a36645c88ba517e62fac13b8291057e076a13bd16d011d09a618c82011b1636344c041db905a396a0d2c08f022a1da40278735003e09a46cc8beb17c22e4437881a503b62d8c418833b0722288c5108a2918ca24ac4438277169212bc5d28d6710922dec71488410bd6104c94b87f110b605f40958bd500d2328c6fa8f8113f22c3c05a88c684ef007c13b91da895f0c641cacc8912990e460ed8394867719ac1c88ba483b7007c19d81db0a4a35d486287f310e1076e19d9174834b04543b48d9917222fac134808f034a2e940ed82bf072b2d8c0ac82f4872318e46228bb683b7076c7bd433b987a189475742dd8562212213bc5250aaa1fec4204269811e3664164920e83b70c2425783ef0419069600f866b0c6218b442490db108217ac29287f10fba4ba41f79230825b2e0c3498b86820b025c04986c4811f013c08292370e6a013c08a876903b6041491f9219025a48d40479244825b49d471891aa820b076c02781150ed21cd413b8d9914c22a9c5748beb17c22e445ff86f1104a380c0828bd5025a2d8c5db84bd04d20b745118a211a6e3194508892b034a007c3d78fd70bf2) (ReplayFast.packedGroup 6 0x3ba63618cfb03b53b6e16a827097430adc5d04ed39db620f2755c52b0c691fb63f681da9a6b16cc69a4e41843e1c6a4f5d0c513d536f63a490c89b47429c8548349043e03740344c7198e23606390801f0e3535d618d8abe8e0f1a4c32785b31df6360450a8a19130e34dc4db8c41208a3bf48ac87071bdd34fe4818298982f130460b4c91936e41da637c65118a706f435f49db83721b0a4d7c9871182245c7cd407d8a5a01f24c9c6f10b661cdc56a84c3136a288c2c7913f20f23e524b0c8510f76365a3adc82b1062300a36ac7ef0f4e164a34acc8b22390b266458a11130236f46284109914e032a027c1090d122e945db8beb16c616cc34a86af0d5a357c600804f10620b2436a86f917e61c445fc87c103e621445648a2301d6264a388c861060a1f6440146d59802013c5db8beb18021abc3568d5f0b661a2436a919717f11b562d98ca3132234545c88861060a3902164c1090d2a30040278b6306322e945db85b317d61a245bd83bf0e221bc437c86fb0dfa2f845f9875b0cca0b248c2820d10822ab436886d503e6276c2818987122e012404e8b0e8eb730045bd8413077e0c645538ae914c22ffc7c381590a8e19645118a21122e24ac67b894e8e2330048418b7a8b930e1c8ea451598da3452279cb7f1ad62c4a270ca2102b1103e2de84c1130904260478beb0d2a103c08484f317f22d8c3788be10df23f845ff8bf3101a2edc5d2832518024a8428a83cb0b9203fc2d98ae914c20e0c3e08319154e1c445c8874105d2138450a8f6d18e61eb464844e1897a25846328ed30e6207f4114872304de11fc02084e08e23436c0ec83830c0601243738ea71a9e167407c80b5038e44d48f045c98b6618e4501883d04362854391898718a5145619292a116c62edc58788851e9a18e486d92c10c6224ec56487df25d2357a279c6f117c21be45f98ba5064a2184279891b193214545db8b0f1e7a35fa279cbf317c221845b18fe117fe0f2c18c8ba5064a145458780c71dc60ce419e8b2d06c607f4186872304e6202c279804c8213103c34a8d7516c60c645db8ba50b662fac5ff882b129620644a68a0f122624c40848e270e223002208c30704363bca084cba516c60c645db85b31056252c4898983079604245f0840f0d2a023c19288610822172404ec0c71afe027419e45c9961e145628a85c88e23288c5b183cb10560c645538ae914c20c9430692d918e6419c7b686571e02406420d82a90546232c3ad4411974a2d8c18c8bb70b6620ac4a68a231296283c5f58aa715d229845f98c01105631cc82990670f461e847804109881e1a545b1808f1aea1c1418c8beb17fe20ac1e591ff174a2edc2d98981132225244e8894b117a244c4c188611e1e2e4428a85a9161e031c7718d7f1af60ce419e8b2d091a18e432c836303fa1c44637830d0dd603b413981b300820422207c69517d6023c192840f0cca10443788be10e3621247148da288231a542078b7b16c62edc5d285b317d60b245fc8c0119461f04510898e881f10445ff840f16f5133e2508068881f2fac37c8bf30dfa1bec3788b6310561a5435c8bb7174a16cc5538ae914c218342678bf9081e032432c8d6f1ae1103e37e86fb0df21bc43d6882b077e0c644d78657129e103c48984131a7d26be41583bf063216cc6b68a15141e261c69b8929188221cc466890105063fdc09c81930be9103e41583bf063216cc4a7887b111e244c48b88cf11fa21b44948d33142a0a0c7fb8fd520ea103a267cbe116c620ac5db8ba50b662fac5538ae914c230047d589db130e245c26789af019219642e949af877e0c644a786571a8231047c387d30d4e28ea267cb63011e1a5460089db122e2e945748a61154e427458789fb06320c9414f8ae719a62cb426785c91357180c2d48eaa929f223c449886d11ce030419c833d06ca082a208c41116f51aae4678ff688231aac5ff440f905623dc2a38319081e064c20892968d572d8c1df882b174a2edc2d98319129a0c9460084131eda3ba2207c6ab135626bc61b887d081e33da34acba516c62fac5db808f064a463c37886f917c22fcc778842f0d2a1c6c8c28eff0e32128410d8c3d24ad1a563788be117aa2a9c5308bff0c9e0f2c37e86fb0de2203418c85b3107a221450a8a19130e26dc52991ab188211fc436872311b2253c0fe86950a7e3b4c248518f974a2d8c8c78ef0a357032432885d2a31f2edc2d98beb231e300414891978f8234928c7cbd5176e16cc6808bff1d7a2fe2778cb63064a3bc28c2d0cf17c13e7e2da8f9e91231f3c44850a58f5a4292844c049211142fe41790bea27b1d8c89e51518ec645424e5c73b139542c62da91849b130fac8584d5d9b123572695c85b1a5619ec420500f8e0e403a7cdc3671f353e7e0118f9e93db20bc4f650998e0e42620f8c82503e13db64188f6ca14b20ac85250898c0242227d5c4c31f553d6e4188f5aa22f218488b4ebb8e723aea847c651211d04061928100a1bf1cf486f507b80ce41ea3e5c6f90f9532be4178caea30f472409151859052465a888c86122213c9e6ae8f2698fb17fc63e51798632479a8b8c82b2499459e1c191ee834b21740d2513b86fa34f286cc08b2275421e23d90868f8730dc4478c210f8621b2680c3190c9e20ac6808de298df31bc5748aa714c207f41008205040e))) (q (q (ReplayFast.packedGroup 6 0x17a40898601016a0e3c024803f060e0c04034835d01a6273c83f823314020974213836086bb0e3c69e403f807a44ec2f48ef3043201a41c7804904e200f41fb811301a6046478a88470b5a08ca01ec03d017a386c01f873523b908ce249801709924a9a01fc03d017a0d7a01eccc7016a01241c7803f0366047c069823309624a742f4838f061a1da46eb803d1de6007478a4233822618043018232807f044c300860306ba12c401f8e1b046708cc5db85019762366c5d7423384662e945ff8bd50522193c69a42338466139e5ce8d9b173d08ce40d926f0b6608cc4c88c8b0ba64a8c327873917c508ce8c783c71b361a4c5f7403f82260d7427384eb0c060e3c02480d3023208cc38f8501041e0d1401f84c9002e16b4138830d10c6109c22f45ad84ba16b2280c5011de50d76663811310fe046406985e90c02180c1c7804906ba14041388ef303ea0d1401e88631b2921fe08986010c06386c1ae835e8bd302d41c780dd03a639aa2d6c4271bf51406186929c86bb1da4047887e846702d4024838f023e0c0442383451de500f61c7804923ce01a41c78049061a16946eb84ff092600f2089c0b5071e01240928d4f02263acc05e80e103660d744fc82330b5a023c28045ad9c9a14064a385010b5a153c8f38068846702d47598049071e049406989f9039a08cc2f4803e93f327e402481131e06023c844830700d2166428e92ab0a09422605a8049071e049404780d3022609c477981f5007a086426491e300d13c0e1ae80b51d6606cc024838f024a034c07080bd1a9e39347818ca910fd3c0e1c78049061a167c1388ef30a0607d4264803c90ff3c0c602887e9c9b1cd43b387691e0621fe40d8ba5178e2edc85190890d1621fa4fcc35d009227e47268ecaa3bb1da494749f9809202d475981cd1a9e1ad2119c20f046600521aec049071e02d409280d301c2044c4e7907f1d6607341ae84c90bd32b2400b435d80920e3c05a812501a6038408989cf20fe0fdc1ae89f900d10d7624984fd0aa22122089c38f01ba04460e98ea6816b0e3c05a80f70bd2044c06e81111c9a0fdc911826706ba116a726c7690ece4b5a52bc4c909f9044e2f480b5011e1da43b38735022603ac1c78ea7227606cc0ec8a568bd3044c07085e913b2154c1d64a579c9a3c0c40d8bc7176e428c3458db714ad42267ca929b0ba53e562da85b31755273e10783f7240902d607c8113071e012405a90891f2a071c26480f7139d3e561c780491f2902d6089838f0092034c06e8111255a02d48ee85010992071c7cac3011f294ab600e89cea3bb02d4249919100d20c1c8ee49b9937201a2953c59909fd044e1c781131c364ab4953834f07ee4a72956c30d0ed23bcc953c21d02264ab4953929ca55b044c89d52a78ed20d7a94ecc05251d4a6e73e863b17914776138835908b5211e0458087060209c4423845aa1130e3c0248ea70a0614040e9854f2322477403449cf8076115e107823504dd0d7e1c7804906920d2c4ec820f06be09c41808453023e03e40e380f7007613248f1435f871e012422b835f023d115e1c7834b04ba083c1a483f507e60f844ec8d3d195201240ec81cd08ae0d7c8448237157202642cc89cf09fe15fc94d49cf880a450c40589cea5371e2c40189cea52b15d42c086ec99a71c8410f8217228615340344c339866334a949d1d5174929ce53988029ccb16747324f7b802e3dea946c139050535ae18c8d6aa517366c5b952898f421e8c449528796320ddc57d5285982e124293ec31b04160cfa93dc27f074149e64b985f69e7b053479e50a5827207a41d343558f5a0d548525275a3ee1a1a939c139074d49be5e78d9b1799499e1578298951708741c683468ea71d5c3ac8b1a8cbf197c5fc875317bd197e545865f16591d463a58bf90e9b2f7c3a88b8e8e971d2c3a68b90a3ab2e442458be08e971d2c8ea526199522caa92fc71b24bb086c0345113843a444c91d43c1878230da92cc0331bdd495e5b08c0b16b949360c48dee970f2f3c3a28b86a4932e245c5875117b549168f78b8b0eae2fa2921c2ad0f190ae618482b8a483167c4005235903e30449168d9b168148b66cd8d77160d489e1c380490605489602489468ea71d4c595471d8ece1c72759c38f1d65150e2a1853f0d79483e02584fea3fb0b4455a47138e26136a8fdcd911301103e37d840ea3eb4b841d350598bfe41628f7c73f0e8a2e3a8f5c6eb0bfe090a752c3071d49479e184821904e547862c28d8697131ce43a28b88a3bf01a442491d7856e1c6a86bc45f21ae118a10ac2150e3547563ab8b888e9b1d345f051d397f61d2c5f151cf861220126fdc1cd1bf547263a8875316353b6e0df843e86270c4c6cf8edaa3870c3c4024e2b9c561e128d9c0871a7d37664128dd910a134fe69f83baa32f38dc034518f973a2ebc5f2920b078d46162509172a26b45dc22f50ed904a43b288ec30f055a431615a83b2a1070c2475642d585aa0b443c55075927618c2822ceaf14053fde3a08f0e984b409c21f407d80fa05346128263010101f6043808900f93ee6063833c9f37294454b8adb11dd0c0e1818f95846e09c213bc27707713dd6405880105aa0c3a7b6c64f1f723bea7a6cb0b0f362c1a2d6c5030a02153c2d6431381320c4a79ec6371eea18c2787d24915b13bc6424855522e5) (ReplayFast.packedGroup 6 0x422492686be86833b540f98eff162e107c1d98a130682154c40d87350e4645921a0ced503e63bfc58b841f238e051c11f863916462cc41b18b1f0d2601a4919830b1652116c0d986bf1362321489b8b26862321741a041f3962a0dbc76a836303e6218411f42b588b60ad415683b2856b0c4416883b283e72bd40ec8b15088e27e4231845f056a0c447b08b31165607cc58b83e7165e3c1c8db49f9883e2cc40f98b16888f2bd40ec91ed13f2111c2ff914d0616118c21380130b4233a4376444795ea07644fc8a35088e2c7251ad11f0cf5111e57a81d913f218e458a8b2f088e117c232840d083e0c2c5988b171406378c5908a0f190a298c58f4447965e2bd40ec91ed1582004c2d089f90c720ef451a840d088e2cc492587bb21d928d61de8b2f15ea076458a8ab714ea118c15a8a03164216d44148feb141e2c7c5988c85146a1a7483f8a6295832bd44fc81d9162a2adc53a8185084e488c22f8463165e0ef415a8a0316422c7c51a8b3093f307648f68b1525ea27e4009842701f2117c1b08ac10c0617fc543811f02fa03a400c823a9583076484991a2946b1a742dd88250c8a3fac50a8a0f130e34dc6428cd718823dfc8448dee93f32cbc0ec8a35156e168497686ef0dd62c6c2ff86890d5a2c7c7888b1d16422cc48a3864513f2267450a8a230c3a186c41e8a63211214f40c8893493f3261c69b85d1158227e297ac1d923da488c00985a10dde1bac2ff86890af216047888b3125ea117c1f38b170f120c645948cef164d447e1fc911ea5eb212c2238ce8a44707642138d61244547b618291eca5e3252c4df898318b60cd42ea52ed83b2180c37752eb8dfa26040f7872e925f0ea44978620a5d319ec68b52e78e6a1d0c391821d165939367268158a003037480052e1a142187296dc6390c394b5e06e8ec787020d22669cec71091279e4f387b8805b32ac4208843005a060466940d781ae020296ac3f71e314b460738348a59f13d41a352cd88be11941698310a58f154c457492f92ea24ba93cd27912e147361c391cc819f089c6fd40a3821a043c05180cea3fb200440185a1210e47f43c652c58fae1f640095139a272015a61dcc3b0f153f6e2148fdaa5870224045842c92d71bc4243848d004e31942da882f1a061f04505894d210221440f78a2112fe1f9c30d80b10ac221cc4b587930a2d4b063d28bbea57f260c2e952bd8f82422a4b6c55912d9036606c8080a1b70f9c1d94c4da1b6313404052bb9cde1c7a0eec17703b94ae63e9841910a51db6430876c9e8f1bec7a352b7889246c217fc2ff17fd46be8a691aea563067c37352ad8e361c6410f84a500d14aae07186770bcd3cfe1fb8f3ea54f108c1d952a38846004a3a5c74b103534e66008bb701322f1a3a6c7bf17f1020e2dd8d3881030204041474b8e961d32042c3891d8a46442f44083810a020c00945498a921e2294dc1410c6948468bb842308c13ace0ec86031d65336e2e3883917b23c54908898719b54a465d28645178d4a3e37586e90b521822911c85f1936117a904cbff1bb23002902c2ad0621478e0718068a3bb17f47ee517b8e8e2c6288ac603009229b280ad0150c2d432e07090bd8bfe0052839ca6318da412269cc69d1a72298a761c201001641cc19b81671d8542c61bf8f710cfe345a844c851059e215283fc645081a064422f861d077a25d450c8fea999f0e3c6674f9f91fe21bc09a82829f331d9c6094f958d3a432214ec69d0539291e42087190aa6291a7c6c3ed22f642b27bdcc85128a3e627a7c68d02b13c762a185d09abf010c52f4c9f8e8e206a547c3ed21f529b62d487690a0528ce186886119cd004e0098d5e935b214c78e8fca90e30c645194099a0921a7479140398b7620bc34e889e802f168c54740158cea179a009c017002a004c01c8099103e206c1b18735193e28b41b9836914da26b455e873904de08744384c9f90361cd41b18017002a004c01c809914da302c3a38f7b193e26b2799c4bd217a282a78bc5ff1fa5281e503808d04d53c565d4864f18053c0e06285d29deb20bc7cf88509d8f154c1a692910bc21a0273ec57f0a050d7e0c0835e93d70604390835f8aa611ec904806886bb08344f540619422322c41485b51fd6174415581670a8a223c43d805d115a25544f38e7d00c2032c197835d06be2602030c00d014e018273ecc8b0b6a17442a2882912fe122c24087b306ba032c05380a513021dec858435d991617442a28c4106ba21b2726cf33144d391641287c10e82353c3498813113d353e8658d2899b31a347c343c187860f02629c7770c35310e88a899097872eb42d98b9a94031a4c67f8c6d078d27e634e83c692b7256c7ca8b96939f2efc5e4879b1785256e7ca8e4490ff2df43228b6a80f701ec087471f92063c5c1da41df8cea3b1a0bcc179033a077a2f4caa500d116b63d38c4289eb087c03444eb83fa0cfa176cd5305da030c61b44cf896e12ec61144c78c82314a249ce7d17922f5c31d8ba686bf3bd47c6435d8a6e0c6c3d9870113010c061ea8f4e84cf127c2f64119835a1ad2089c87d12b616cc7bf85f31bde003426340b58822133a01fc49709fd00f62f481130c0202d401e83f7007e13d427581191d6201a208cc38f1a7a2b2406989cf20fe04641fb838f2446099c22d842719b2005a01fc03d07ee)) (q (ReplayFast.packedGroup 6 0x74443087f90b4e4842984c7af0f422f72130c5bb0c7e09842f951a3810a27640bf8686819f2a0c1868839246e023c40280cf1e9a0e0c5419309185216942cf92b91aee12ac8c88d21234605dc03440cf95060c34564808f100a20e491b8383261230a47798dd70b3e08d495c8013007a033a987c8031d5a1f82986c57f100101863228060a6170c2c8a6530989a24c0e40d92fd9b522e245ed517d8d2645f297dd23725eb459440d52e78c06424a6efc6a71bbd4ae62128427002549b6430919108be11740eb830b00d133961848ce498731af435f854118713f4668c87d11fa14936100871499031f4464052238d46105c42a51bf83b22184667513187aa3faa4edc69913b533563528cd49b6f03ac2fd4a5f8c7e1a2c6db906e92d712f42dd895f132217dc34d80ef14bd1cde346863b0b6a1cdc95e8a23130e25ac2e840e581ca02242b99130815708040558536a37b07641c284629da31d8c400402f8eb649fc5b38a0d1da219940178849237a2ccc8df8b5b20aa36028dfd1bf16c546f61928e29237900be0178ed0a37f206c39c8b5ca37b49b4768866510622d8c8ed8b3310be35245a751b78cd646f22b5c56b0586226a738c4911ce216528d9c21b0cf53aee3d78ebb11dd38be20b8e2e8f8f1f1c20a8852a1ab1a6486a4061991601847f451a9884a109c75680128157203c409881701553f4e00a867501be3f4c10ad1af042a035209ec03b027a02ea8a2c5ff0bce3f4c06a514189a61742840c6f1076d01ee03d85d28f8742043e1500f904a403a617c023185d40ce3d29032a21f1a4c88741538e7e4b9a0a7c8312571036e0a491b28103036c04041438286020209ec13d010105260a4808081a3034404040d581aa0202069c0d3010103a60a78080816f02dc04040a18142020200dc01b01d103f600d81528033006407e513995fe2c0c7f58b109833306440e87471655306e31d914091c3012460d41c3838623844aa50ab8e823f5a78acf1517b141863278d789f1b35dc5844f3f940644e20a2c14501012a5687580d706911d6e3ad8a9516c93b8610892fc9bdf05ec2304d3d84c646fc3c84aa58b66335a169c60317a60b4c5da44eb90921c8c1de84ea855b076430186e6833b06745a383f7109206745a383f717f23cfc156867f24022a945868b61a0262caa156cba3033a2d1c69e8639017a2fe45e98e09103e260c6458c85128a26cc40d8bfd033a2d1c69e83f7068e0ab45b0817f0c722fe4217881710223d045278c05043e087461e806916562f1429a83770eba1a342b6908922890ab605e8c6310be2f4c5fe841f055932ee0bf867f0cd6036c1578f8c855b18e440b881121b6309c157812b187a19fc5e28ba30d1a3b820cecbf9102e20445728aa306320c745b083e7083e282486d812b1976217c5e98bfd20c218e485582ad050a116c0d9819d1caa004c07f8557176a487435f89b5136234dc64285f5211237bc42a50ab8c72205c4088c3d0cfe2f145d1868d0fce26744c390aaa0c30c64830453b8c4614ec28b51a387122a928c9c6b9243945165728aa315de464a830d0f116c136568308b2a85a71ae488f8601076245145fd924f174613445fc80ff15ca2a8c5fe921d10c6206c40f83632346260c50789b10ba620f435f80bd06660ef40d98b471b2a0d3c22f803d05a646a28d1cc851a66335c707885521120f1c77e81950e52044a8b7c16302d61afa88fcb8f17f238c45f44def832a37ba83fc69d0a2a298a817c4bd053b16ec37c829c9a8703846a1495792ae288a7ceceaf22bd3d8609988ee985f187430d815b08d630ba49aca2110a91636349864f14a6260c6458987190a26cc50a88552112163441e8933126937ce3dd8df29a27344c19b4ea1a05e0f547504f5581c236d2783cbcf1f3a2f6263dc1bf0d8516462c88e4c963f05f415b834508012bd62f184a522e92b065bb882d16fd28d65a2882d169927e68b788408ad302f470d44478d1a076a1dbc4bd18f635ca1a0c6791935069603380630d020692188cb1b163e35cc59342d78112021c3f040bb8176020207dcb6706322d3201dc0fb007508fe0ec886108c907ce3b18e3681ef07cc07b8eff162d03de1888b2103e62c8c58a836f06d23b5455b8a750726107c58f868b0b7603dc86d8b2f0c7e08fc4d98a210d7e111c598423f905228444bf883d0c3a0ef409583b681ef0d8c58a836f15ea3b5420f80f7163e0c445908b2705ae08fc14a81f90ad108fe76a841f062208fc0f98b1506de2bd41b183411ea90b5e16b82930ad30d8459480eb166220cc3e4809886832c9c5908b1f04760d8407580f916621ac47188013105e2c6c2cf84c901321eec3e485830a522ca207bc01901ee0d8416b823a862307cc76a8eff162e107c18883b31426206c6c0916486230c440f98b2316623b5458a8eff162e0dbc1de917707ce2cbc1a085690a4a152c594879b164a237e04787188ad318b431a80570d6a15cc2c083af0aaa1e342528b290f362c92223c8250d26383c67f9089204e107449c88bb11be01e40e185691c0a34dc7f94341904a2c7c3498ab714ea2c74788864f107a2854507844714310c460f98b2316623b5458a8eff162e0dbc58f8693047e2adc53a863906222cbc4128341077a45dc41e8669142a283c50c8b1d1e22111e4c38d37190a335c4db8c411efe) (ReplayFast.packedGroup 6 0xf2c41e85470f5a1e54048892b19d60c646398355112e232447e88e91ed6220419c836d0416002c7e4c1e925c92206508882b18e60f2c41e892b0632172c0608981027206444404f61942220ac1e5883d0a8e1eb43ca8091125633ac18c8e13067a0dbc011816910f6225c44988cf115a241473085cb018226044408ac5155e40dc5f74ac58832106c56292729103238c8b8888115892916508882b07961f8c41e85470f5a1e54048892b19d60c643068feb0c964a445d48a45151221ec44b8893115a24140808acb1c260cf41b78e609597284441583cb107a192c2a3809112560c645658f6088e711cc4714f6b90560f2c18c83a322f20b1c2394f6194562602535c091142220ac1e5883d0c964a242a38091125620ac1e5831914d62b2c4c04a6b90561c043d18a6a98472a9c5308c229c8f1d947234f5994c22a9c048892b11c645c413e812f1ec1378e4fe8bea98fb1d941868ae1870609ca535c92b15c21df45354acb8c26170c0f4917894d73bbc1d34a2b855246e40f5488180e604e210aca111df624ac209917102be151c41583190012260435c86130cb5025610581eb0f4a2a8c8fd8bb481232ba402a805100da01bc029806b01223e6c037806d00d6015402880531b362baa048ca2b159633ac508882b07960c6404a8ad315e220f431c821515ae31e40488a6b18c10246037806d00d601540498051012e014c1b78ab321fe2b1c567869315d61b0c3a28881012131e605e833d14d707f46c04215942220ac1e58095107a18e45158acb15a629ac1b78ab3011e17fc78b8c7d042a22923abc4bd0f9231e204aca2b1596402431f8ad71bc629ac572809500de01b4035805500a2025c029836d156e3e64563875715d62bc43e089f1159d378e535836d06d20dbc55b8ac315661d941868861235246f2535cceb20c528ae5088de3145616cc5674a2b86320f2c3228ad319d6322c41589811456030419e81fd0e162b6c0478f590e4528ae4158319130201b40358051125628ac466890102722b148bc4a2b90560c644c08a6b14563dac43986fd15bd3dae37d8ade83d71c2c0f544e580863dac2a084e490bf217c659401f803e300274fc38101cd336e3a38bee987b46ec1dd401f803e207a2edc04d1d49007e2ed8b4d11be360410d8c3d1802023c00f871891bf3f2459845db91be360410f8c3d011e43942ed48df82fe360410f80690aa6237a2edc5db214e46448aa8d808bb70d8c1a442578bc2176c12b401f803e0d8c192836f06da26945898b3119b62ea474f915e99b7007c66d8a0308224aba66dc5c70aa611fc60184750d0e0c340c0817b08b6107c66d8b66a5370f24141527b99162844639880f2355455e07f860aa1fb334c87e4ccba2ae2ff260dc4a319a617ac665884a8d1f1a3c60d46f78dee0c7c4a54d599086291c390884113d61d9c6ac4df79bee2f92932c9a5103d3ed643d8893119e21cc2358fb4a3f306040be929b0a5a02ea25ac7a10969479e15b817d00d10a1e3ec878b050e47e2861d0df0fa6105486151cb8c8a1a747c350b78b46421e25085049aeb36bc23f86bd216e0f1a2c7ca27136e288c69b89871b5e33242c78469188235d46334ab58e36431c38c90870942125c0458ab5230546ee7ed842b002525ae0708256821b07041b8810c923312f448c8ceb13a2339c4b551b583a248428c1c78b0f1e15ec297517d8c8a45be34e8dd893e327c43f7515d876610ac2148012a24f03bc0768c229887310c1e350f99c5e31b48705075882e06d48e54f5589623a0a0cdc0ef03353d3606f85ec989f1ce45f749ad935a09dc31886350af2004a4d6c14d189d0d961b282e7082a1f3c4d64c77a446226c7db8c769e7340d438f42578696087c12b83489d131a4c5bf4e61819a002c8934db5897a2da2669c67f07fa19fc10f834d0cfe087c2f087209853345c33f866b043e334c390407f80ce01fa5c4c64b11250d6e170835a95430dc479c49f193e2422a067c839246e20e40678aa0950716ec34f80ef0be916c68dd844489570e347aa444f882e3a22067c0cf0b6236d47308dbf1e9a2e246148a831036207c39a916506c60da42559021089e379c8c150218092115c2d486031356141423c80d31cf604926dac0cf0b622e246148a8310361cd48b2881f06c60dd41b48f4d0956180487c804901c245748f38db5229a4b72673c72f059a1caa612c41718492e262688839260648da52cc38118fd273e810883c819f20e491b91b5019e2e22413c0d50249033e8c1881b19ce20e4550917d089e13448da8a5926122a0c3f191650e720c345ee8adb0f46076c40f8a2706c626dc06783bd107645bc83b86bf186e06cc4bc845b0b2a155c95c40cf9072339c8b291b50e722a84227917d17ba076c5108a1115060c3439a8827107a18e431f89cf019e201416b844b20ea1f842bd862ca0eb489c83a8ac8819f29648da873917ba1e8c9848adb19ce113c4138839154245f40ed8a21142220f432a8c37111e18fc4e79165103e288c51389b7125634dc1b18a970e6a2a0c2c2859f0b4a1b0c0d993150fee033c95c914901d645dc2fa85f924ca205c6c884c3203249ea98ac30d1c8e4c3c170846299cf20e467392fa896b1e8c0ed9053096a2b62673ca8310c246d41868ce717132e2440d4e8b8c963a2a989cce925714c468a690588ff3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17142e583b083ff1cd40ff8f37072229c4101808f1605080e0548a11055220ac1e5883d0a8e00940488acb171107fe0548025012224ac41583cb06322a9c587808f178e07fc596876517c22fac10382011e8e1bc44c087af0b863bbc480879b050507fe054808f178e1cd40488ceb10560f2c18c820506d62f8474382790ec623345c88beb0a8a010c2a0853d03fe12ec35087d1121a257426f41ff8152023c6758319079608145f0882b178e02441b58e8704f223343d08203004a2a9c0ff8beb1e8e21cc480892b050604cc436897710de1d8c5c880430a8a1cd435c81eb2032324c61188e3057a096447c896509c9233655380251f8e3d1c5f5488190c2168444088cd154e155c04480a9004a07ac0488a1110560f2c41e85470552023c5e3864b1e023d645f99091258a081440388df861a2cb2466c0a9004a07ac0488a1110560f2c41e85470552023c1c88a71160629ac32590911126081456548818b42218405481fd142220ac1e5883d0c723ab4400830b0fae1604067876d11021c8c03484a118d122062d088611d5a1c8c18584a5229a1db403447118b421604400465b823e048c3018a868763184c48a42d3861a4ae423181d11466004c0268302815333ac18c83cb067a008c70981eb012224ac508882b107a151c0b483b10e0a02a4169887b2122233c456865b06de26043be83a1074e064405288810271196e18c80a9012207ac508882b079620f42a38ceb067a008c1d8870502d20b4c6f190908b8b24ac4158319130200a43be88e285a733ac18c83cb067a2844415883d02d2384c49582a319ee0e9c0c880a50b8a19147dc8139119a248c1698c010826196a169cceb06320f2c19e8a11105620f40b4892b05460e9c0528cf703221714322813911963ee432785c70f460a7c05483b105a6384c0488839064a0db46be80f70eca237c5828b0b22722bec4fd87111e7e004a46fc40d10560e4c46f91bf16fe2a0480c8b6d1f560a6a46fc64f0b8e20ac41c8bd91526406405c8fab1fe91716675831907960cf4415892b14220a8c1d380a5025633dc0c8840d0f460ec441e816905a602f47098839064a0e4c2e2836d1afa0dbc07b80cd114e232409c860d14ee237c57f8b6b237e124a4d1c8612379237e3b283930e361c64108849d017639ec01d8b0516162bec962886123f91716675831907960cf4415892b14220a8c1d380a519ee20f40b48e1318022e9420985c5019a22a4490865b80520dea2e2c2d30762376c18c892b19ee30042098b7b083233ac1e5833d10560a8c1d380a50256064405480bd1c260d8c04880ff06d601345968c7d0eca084438c830317d612744c086fd0df6308c05d85570076004a054c3b119d60c641e5833d142220ac41e81690c72151c16980bd1c2607ac048892b0b9602a42e282a319ee0e9c0c886130272233446488ab1346033432d80ff06de1ae45d28bc7011e3f8c609860a8b8b02a42e5870502d218e42a380bd00460d8c43d9091115a1dcc06680ff06de0d9c1b58ba516f62cb418687650bd6179c251804d06064c3c430860a876333ac18c83cb067a2844415883d02d2151c0118e13012224ac06787730762172c05488df019a0dbc0818aa718022f843d8889717d6241447483a322f20a0c780800f03da1f442e2860d1a712916962878a8b8b1f444478813122a171488484c31446319439948e990f6233c31c812b0c26245409c8bc70d7206143188cc30d69237e508882b079620f42a3809112560c6445388ad119221ec3d882a319ee2f941d3841b0c2604e21d8cceb06320f2c19e8a11105620f40b485470046384c048898107620dbc05f8aa71d9e2f821d8c82b0632260450880cf0ee633ac1e5833d107a05a42a3802303d6024449583b1152e2f9484882a319ee0e9c5ed80a50dfa1bec43b8879119e22b44828ac511033fac06643b1942220ac1e5883d02d2151c011809112560c643d8853710f6225c46788ad120a3984141864511010b4e0f583cb19d6384c5fc836f161a35f45bc8319067a28444158839107a18e41c983251f4602f41b188df0762076447482d31d4d23a60f5911e91bf179c300911e83d702444958ceb142220ac1e58319107a1e543d685470f4a29142e38f610c9607ac709833d004630dc43d8897115a2414730836f02060dac5538c0117c22cb47cc8b91176e16ec174901920e507ae7b0892b14220f2c3f1879510561eb441e85470122192c0128897120a3dac30988e906320c941c9898103d608f408092a111be292a7b0ca450b8e284441583cb107a151c3d6809119d60c947e48f61004a3f6411e836d1dfe3a14804c6b912293f667e48f6114221e9441583cb107a1eb43ca892b1fb13f261c9832514221f8c3d2882b079620f431c8a450b8e151c3d68795012224ac675831914c22f1c5f092a11f32023c38d8c7903fa3f8c19e816910f6225c48a88ad120a1ae48ab8e60948b2844048900914c21f8c5d2835511fa23244158c73180229141e5883d125633ac18c81011f920cf42e580c11102260456283a2a013291450887e30f4a20ac3d683cb0f2a20f44958f6120122ea40808fd99f92057c8bc8f6b03d23f644804fc9804a28443d2882b079620f42a387ad0f2a0244495831910f6225c51588cf11d224144c0820b1ed602cc7e450099ec2009450887a51056) (q (ReplayFast.packedGroup 6 0x2bac39c8adb043a358c92a45c58eca358a272cac71036137e3a28ade86bb0d741c8cae50722206a1aec36306ba2aec1b48ac305b22adc239c30d10c246fc95c8d991d590d7616c8ab708e60d7456d84bb9b3232a2239c81b05b22adc39a902115ca0e4639f8ade86bb36a4563433b81c2441c10c91a685b32ba4035806d00a601bc0288055193e2baa150c3f724a50a1e24a85e284f33aa411042598e3609647208719218e2ad42a592a50cfe476a12ccc7120a90256158867a8123024460080950c4a08446c04095812a30049148c4f1b022f9204ac475012a431c292821514de09645a6809118020c3413c806304360adc1438be50026313c8978dfb05b2207213ccb4d042a0834034814504f20a8458982d39cf602ea150cd77180109e660080d1067509660488c0108ea08fe6938624842b007c5f285cd1801080e7fd86be83d7074436e92c5249504e61c5823e816714b4822820c812b300423a8625003e27ec60e8095238214942119232815301a48a68ce0812b38341ae4007812a001c048cc011662336c40d4007812a3004192800703d64992003c0b3047a02540548025012224ac508882b07960c641c98bd914ee20f4154854710f628ac46789810272001c00581e923e907ae0f5809517fa0c340598c0101520244495882b0632218410a836f162646fc95c840d1d5a238c8b8808f03d20a845e58135040508560f5809517fa02a40fe821519422f9210ac095079620ac05481eb17fa33ac18c833904b20294430830d0166024410382010406085458991a9237d085618c882b012202a404a81eb17fa02cc1008ceb07960ce412c80a5040e080c0fe8a33061a03fc10a425999d60f2c18c80b303d602545fe80a9012224ac41583a322f210340f482a1237e2c4c13c8203146610348df830d03fa08560268ae084072abc012808f0eca2f2c5f28bef1e8e3ea20ffc5fd212502ce0f5809517fa30044958ceb142220ac1e58319064a20f4571815f1d0a2f641d1836f134a10348df8b12812b28444158095047a080c63981fe812b02cc04a83251dad080e0598a1110560f2c04a883d015224ac6758319072608f40ff865502be3a1432583a322f20dbc1b48b6f03d22bec5b58a8116e217fc5b682d307224aca0ffca11012a20ac1e5883d0a8e02a41548025012224ac18c887b1456233c4c081390836104c5408203000e002c8524139942220ac1e5883d015224ac471917103d2184c00340b39422025441583cb107a151c05482a9004a07ac048892b06322a9c5bd841311c645c40f4815f112e21ec44789e5134e02cc4c086131ea2001c11e821481670aa4385877d0f6502560f58005154e07fc0548025012224ac508882b079620f41548547012a02cc47181e9027208f410290910efa02a40128a1110560f2c41e8547055202444478319064a29ac4c08eff1ea2402209cca1110560f2c41e854701520aa4012809111262a9c18c8a2b1596001c4c040b381520094508882b079620f42a382a9012207fc002809510f6249445680ff085e33ac18c802914560dec19c89810b961b8204ac1eb17f224ac675882b079620e418c83250726055c32a815f1d0a2f541d1836310c2076420690d6800b07fc05481fd125633ac508882b07960c64192883d012a001432a864b02be3a1412c83a301ee103418689a3177a023c7798071970e206a002ca1110560f2c41e854701520aa4012809112560c6443d8893112e233c47389050976002411e8a2b130200141018007001607a41d083a7083604e2003c0a914220aa441583cb107a151c0488025112e241444988e710f6233c495831904161e6c14180b3027201cc0c88472800b20ac1c9800500e2001c549820b14ee1e6c94644bb81520094508882b079620f42a382a9012221ec467888f012a07fc4958319064a1ae443081d904b228ac40f898101ee333c20688e322e207a40598613122a04e40388f50812b284441583cb107a151c0ff80a9004a07ac04883191546040410180950976171c6398a2b249e260225dc1eb17a62f145518a1110560f2c41e854701520aa40128091125633ac18c8ba3122a17fc0af9179176a07a41698bdf072331e445242d385520094495882b0f361c2c1418981120a16fc2de8878812b07ac0808aa30406284441583cb107a151c05482a9004a024418c8e8d1126223c47382d304020252169cbc503fa36045ef41ff83d607fc6c28bf883ff28441e5839303fe0b4c004823d072212ec53b8a93040512ee6bb8b02872307fc1698009142220ac1e5883d015207f4047839109763944643804d18f912ee3278d7716090e4650881ff10560f2c41e8639019e08341698009011e0c342a380a9055200940fe809106320e0c1368235014235dc5388b05160e3a34100870b112621cc4c085bd16010b4e508883903fe20ac1e5883d0a8e18e405482a9004a07f4048892b06323b345ea808f1fca3a345d28897120a0b4c5968a2b061a26041c1827304da013411a8c8717c248dc100879b041a0a0c05088e885a70c9411e8efe83ff02a40ff839105a607f4102871b17c10ec63a486f90ead0b4e1c881ff11022cb4430838305a50e460ff88810d72096440f8861064a0d8c16980f684b302a450882a910560f2c41e8547004a07ac048892b19d60c64444802906da45c419c8e852122) (ReplayFast.packedGroup 6 0x47e40344b8981d218d2578c2b704260e043964aef8f461e844474aed8c46187c2e1864111252bae4db8d748aeb15d473e4ae98a461e22572c345068609ca570c877119d2b7e1e98eda95b72cec2dd8b3c95af21b44474ad38f5e223a27bcc5b055213da567c89b111d2b2e8bb845c800b00146114ac7800a4242019c033000a3ed22c7c0330b1d0186019800500c12466002803312312b160198005224d12d600284b4958700cc0028fba957f00cc0028c38957700cc0028c768ad70014019856a926f00cc0028936956f00140198eba956700cc0028c2e955f00140198ea08b1b00142c643c1800a0f022d6c0050b592aae0028ec2954f00140198fc6899f00cc00284ce954700cc0028ef485db00141764113806600140894a9f806600146964301806600141804a9b806600146af44f7800a13da1aac00506a92a5e00292889527001492c4a91806636424a7c033000a253a3e1c0050f852a360198abe932700cc0028992935f00cc00289ae85e300cc00282f0951300cc002909c85eb00cc17a4563800a00cc2b1465d800a19721efc00507bd09260198005049107c6019800503e12a16002803322012a060028033187d29e601980051ddd29d601980051f6d29c6002903294d700148b049ed806600144f64a478066001476f45c38066170a51dc0050066355a515c033213111b6019846c940b00cc0028d4493cb001463a49a7800a3d5a4abc033000a406249cc00500663c0248ac005122924ce0198aee924700cc0028a3a921b00cc8074879806621e2008c033002121de019887690df00cc4374873806621ca436c03310d923e6019800518411a0e01980050d05226e0028033113521f6019800510f922560198005112901e6019800500f121ee002887a912f001444b405d800a0172449c005112523be0028c36911f001444748e98066319a435c03310d5224600280331121238e01980051ad12336962878891772dc47448b6c914b33444e5488d9bbe37844994889800a00cc4128fab0d3a191442a81db2112488c43e896f111234d41e38c431322121c77a4889800a00cc34e8645104a13043d785170c361ec44ba8a1903e1220625e8d34908f1d24694483787c24a9a191c033064520ae8e48f4b16491ed6301920e8f6745348f1914e8eaf1da427d472d81a60d22385c2d12409172e0ec92e6806700cc54d44e58fae365a26fc5a91da1122e10e8d42806700cc54640378f160a54658403380662aba01acc87043619fa019c4df006a2a442dd848b006600dc34e85fb1322322c5088aa70e7e1d143a3873915462a1453a8a971952376c53c8a8909ca2aac89e885d103e0da454044e5905e191440f8fe9066620f226fc81b154d027e4ab92bc806b2a9c40d8aa709be2a4c557803700661a4c2fc8d9b152e00d44ca89d119c62a7c69b8a23013e2a8c4fd848b0e8a1d1c5428a75195229e440f8d771a920d8c5388a8100920c3495c8c7d244e004c0e680f91bf639ac0f991e689bf2a9c24584df154638c4542881b103e1d1c39c8a75152e28cc6548a8106d229e226fcc0b154d027e01a80370f82027c399448b9b322a9a20ec46b12a225a428b879b09210e460a280ba86bb1cd438c8c04827f0a541468149027e148c03442d981124572027c85d18c62d241ae82d9009e210a1aec85d18c62f844208843148e326c3b2854d258d0b6642e8b91108621746598ba509162fac3788c6316920f9c5b18ebd06322f1c2da883706ba0b64186894b165a26fc6e4435d87ce2d8c64d8ebd178e20dc42e8cb3174a16d46318b490632122c5f586f10b4e428c80542d9800a0f9c5b18c9b1d7a2f1c41b885d19662e942da8c6316920c6429a83bd17d61cec24586f10ee629845538de918021eec651894b103227344df893119021cac3968715096e079c1038eef1f3e40641d1404f993621742d2913d17c22fac0278b2d0ed2425a027cc011aca21746598c9b07ce14d41de8773176e00145b188310e7a081418c8ba514c21f8c41c85b3072a013c4a58ca3125a2f1c4898991139a1a747de8ee3067a437c6d287b501820a8c7bf83a1032a4962156d0d30f11011e32b8d9280430014010888d008d00c60028021006223ba002c00515d104162d08012812f19cc635406f8bfe3f4a036ccd30bd6129462e834c80d70c341c78dd680ab050c03440538bfe469c06f91ae800b001440f405183b20e0c30187671d660124753841101f242dc034817d02fe211c009859d1d960ab2002c06f00da01ac02a805100a62bac40d8735000a2b0c1b48abb05b22adc6cd8ca915b5024e10e82a0800b0e441ae810515760dbc559800515da217416c8ab7061a01bc036806b00aa0144029881b0e6a137c563922715d6366c56d930f1a3e3c9a002c35d15ae2bc4502835d15ae041455d8af10126025c361882506de10bc037806d00d601540288053136a26cc4d88d37000a321442a8851083a2bac56789391176206c3948ff2820b2b7c57882d9156e0d8c1ae84e50b962bb44128ad700de01b4035805500a2014c082863f15a6023c6548d9b1f3504161ae8ad706c60b6455b8105136628446cd883d15b60ef465645cb861a44ec1fb885d1a96119421391c489cb0b6455b803d09c90d761ae8ab306de0dd455d8ac307220b6455b806f00da01ac02a805100a60c34430881b0e6a))) (q (q (ReplayFast.packedGroup 6 0xa1a0eecf2517822f1c0ee873f178907765e38bc10e721d1c0ee8bbe9e570a3433d4199832a06647bf4f2789421d9c38c4df1a14e129439083450bd535f639886fd192525ae2ff838112d50a1e1438df098e30a1c6384b99870233340738fec830f2e646be818716dd2e665cc8bc69e3316fc4c04e9580ce01942ff91ae9d230b840d78581002532e64308e950219171618685c4827f04fc3c4405580aa1e22411ce9100d11ffe43087ff193619e42d386eb08a6201a3ffccb90b4e2184888810d0ffe208a65cc861197135f60888d7c827f0ed402ac293051a04fc009851f21b20152088c1111ffd3b4621092a29afb28345e44935800e24d265cd117109531ae186838908b92f2e3d788ee977b039c8e341dd9a4e2c820cfc37d2572116c0ee819f010e07d41b04b03810a19cc766835510c231ac37281d1160611245d5823500320d825d5ccb918e12c0e186931308b90d560ec85ff012e4644900424da096226c1aa4111849a044425dcb03177e12ec5e34b0396062f1a5cccbbf16072f04413c7391e4913c672a914888e700f41c6c601071a0eb2088cbc7167a0da41b6836f16422c0c2398b6f09e21804088882712b62f14159876725810ace3008111104e0aca4adc6010ed23b42413c1cd104d13c65e08bc71c622e12249cc0b178911ce2398493178111ce5e3836916de0db4590836f160611cc5e28c0b178111ce2398bc68927256c5cc8839092620e48a38bbd178e2eac278898714a6366c40d847f1dee2efa278cbc7142a288c41e8333064e369c4c1894b10361c947078bca857b261c4a6832b1b4d09365e38b2110361d1c5e04187978e061c9778b20830f2f1c796881f178e0da46548b3c82cf059c1ef4161877e0c641b48a23144228a448b892b110e35f419c881d07424a5c21f82a5087a09340b082bd030e02942784d499a922f1a483c90705ed11662298459069d3c0637e8872871f0e3c068811e9b3f1e3c3c58f5f0af6367a71dc1ad256137c62f185e7093e0364034406d80da177c39048f58e8a373a3a7c6f11a0a339c649425b863a03b405f8df080831bc43e0874f144628944e188f518ca27dc38a825b14161fbc23f80411c7538162f385e301be12948ef490d904a26d450a8a231c0a1af441e890d0a8229aa4aac4a521f90906654800d84824a1a000c00d0002255277ac83d1ae20aac2a28ac69ddf07641c083e1083e117c43082b49dcf2fac40f8beb06e612ec5934edf946646fc30444eb8bd602f42754edb8bfa45347ee4ed18b32489c0094ecfa2e621248d9871a8c87142c321861a9d9b0df42d385a1257249b254cc30d15313b0e18e81369d7b422449b4d939b261e3275dc1b5082e11c261cc69d0de2317c69989451476437c6d290e10c36130461c4eb382fe1bba750c78b2166201a744c1cf01f2049a743c69d190a251466b8dc90c3a232c09b4de3928a1f9a4aac955092132de3278a231442289c4c389b7196e378a73ec5b5142a283c50c8987128a26dc2e9861d1b62354405280ca9cc31a34642894510aa4224884861d032224da72fc12b238d370651389b71b822e0c2c78b369ca302940ad81369bf7232c47c4de9818e01826f1c6bf038201822a7c3cf1271039680a854f01c92a8e4c88d371916288c6d785d3090e2a8a3e5ca230f96289a6f0c1490769375e510897f1446261c32385d302b618726e4d223211223e2463c235118d237646e81c49b2714ac0094d9194ea223a6c2cced1136460246ec89511b9360679d823b8b2601744be41f583ea08ea23dc47b0e3135d61b881c49ad323fc47c4d5f8182032456b4d57a0061e326a5cfdb00250c566ab8d67223e48a46ab8d5f1ad20c546b38c0b176e2f8401c8d4b011e2f1a6b4cbeb1b8a2e2a6afcd571e56355c18a885f1e623ccc40d8bb69aaf359c39a8d4b0ea1044606f81109a97217c38d8719094a127464d91b723062124157867e82230e3c0884d4582de02ea255c0df02f63a9a1c6c049071a40042554d39912e242a159c049070e16640098237056601a424f85050aa2178a413c0f911c1166602483870b3201a42b88495056608d473d8826856709bc15982708b33127c2cc85049a5b3b2c08c86b50346049a68fc3871d4d336e3b49020999f492c2d085a7236a004a575c89b0b591f2e4c38d3715d512d63e584b49987319469b90aa996721b45774cad82fe0ffc1a44c939eee1a0a643c97f132115b62b682ef098d043664d8f1881eb07041b8810d01ea043a63ed1330101255602e895498f306bc80d4c399872145a63bcf5f085931d644b8ee68b5719f433f883f0b5500d63b3803498e302042f34c698bd612948c84c6784fe29e2631c67d093e485261fc675109130e64b488f889c715842ac84e289eb13d492a4c37843a3eca618c0e3234201a2617cb1f0e41308e6188b4c984312942aa4bdf8786279e02e89e6937718042f641f983f2004a298c21d06fe397c854440ba14e09da015c40b005614b47ce8056881700ac00e814d010e07e62158d3e81b705340438903076a34fc8fc840a8057053401589bb0856240a015c02b035e06b49408ba300ad00ae0448f3d035e4a0402b853100ca05341dd80db03f23a640a691e90bd606b40d7802b06860d82015c14d23d2178c2f581ad035e00ac08e83608e9b1d345f94ba3829a0ed4481852504c6) (ReplayFast.packedGroup 6 0xdd457b8c111daa269476e880f2406023c02489ab0b52180c4a385050d5a15dc2bf91cf140618bc373816f00d21284067480f96762cfc89b8de714462ce463288f50756376c59b478796962ffc1b48b7c8eb720c442a475797f62ffc6058bec8aa301a406b929913b2088a219cbd517fe2e943278c0114c2006c3b987e3176e0a442d9835f1f0e2d8c21981110d9e0f5c2a88535111e2fac7d5870714462884538898714223bd45294707889e422444d46cf8b66193c41e8dd5142a283c0e081b9130e34dc6428cd70ba617d47f785e5a1122a4a2a8c64f14c210bc0a583d7245e103442a8a011446289c4c389b714a6150c35e84d30ab62dba219c5b30c9e30043b987e3196e113c42a855113da283c4d88433107915463278c011f0e2d8c3f18cb710aa103484587bb12c242242d98fab1a921c1c4548e7d107a00ac7f344af94a2366c52a41938c3618840c9907c89532d2c31f8b3e8757207c6cd836916810d7e1ec81bf1ba9085676c85bb015a3f544b889750c3908362f583ad0951036e07984c110ee22e2059c769244902463b480490c06251a03ec89b0f62015e097888e80ab0e1c3b480491a5900de18e850a803748fc00d9146805701543c5401f90fa27ba00dc75b0036007c07482950f16006c3ad801f01d205340a3807d0bca29bc034801317423b0200fc01b00fa083200dc037003600ac4128c010a5a18d400f8be5189e3294344875b101e20341da835f08fa1e245dd84b10f762b545f74037803614b431a8ca51d22290200dc75b0166006c4d680570eb6006c4d688250429006e059875b006e1d6c0598d970eb6006c4128091075631347558fdb002606bc0d680da8757006c41284af0036209460083ab012226921d5c0b30eb600de8fb90a68037006c059875b0756429c1f58525006e015c5c4401b81661d6c8bb85250f22006a1d5c0b30eb63f6c2a886cf01761c7c1d5842b1b251b3e3ad80b30aa23f6c01d801300ae3aaa2a8c79104c614ac65e40b38eb602cc2958787187912be600801f17ca313c40e40b38c6e1d6c75787bb0d12160469e8b890c72280c8af8e91076a0ef49048119017612bc41280911d6e2dfc40f80d306ea2c4a015c52d005618d203ec6290f121d6c05980e90c520534367875b016603a431481470afe01f2059c6291c1a1d6a02bc02b0eb6015c07486290f21015e3ad8d9700562ffc00d8b7d1b7e2c4425782d280571d6c296802b029a23343ad802b0aa22ffc8e9881a80572ee4296801d0c721d6c4068bff003632945be8689016600ac0d781a3035a2e9c6df83b501b62c441af847d096234d440f80bd06c60dcc08f8b2f00ae386c024874a816732943ad8e0b0166112a2a8c14d028e14b4757930100d22bcc009407d945e154c75780688037006c3ad807d083e1d6c5ff8c27169635dc73d8b1080fb14b46528757035a1b3a00dc75b0aa23c6400d875b17fe02ec3ab8ed1184e207c03e881a8eaf40a4652401b8eb605fc2578ca50036309c7688e910d5a49d2257cbff0eb6207c40d807d01a62c441ba84af16f901f65ff8b4b1c4203dc03e8bed0e7e2fea2a8c75b17fe18d429289ad22ee429c915407d901a1d6c8a38057258a2b044fd801280af2fb45ff842b0056053403e8ba7076a098c48186890d5e06b45d191f91772015c03485530aa21d5c40f83c706c626541b089d104521e243dd87328eaf023c258805f145e1d5c27f80bb0236181a560c2930852454a516c82f0c4515c65308b6317e604d4097850a88f32dec39a874716320e1c024842d06b208d4108826e885b1cd45bd87471632489c024840d0c061804516842d169e2dfc2cf8b7111762db45b587350ae212c439484ff10ae11fc511898708f24c1a2b8cb7f0106280408889fb158111e639a84b10e5213fc42b847f0942288c8b98987109218e46d7442d8e6a489c1c9842c86b31cd438c84970942497c068813c8357012491381ab08f208d41ac855f024e02240e489470b4a497a1acc0f906b111e6024826f06c247341088359945a38fc73d41aba44e01240d58a2d0abe167c2b883590a0611e413782111cf53d8640f8ded9ec237b459a4f6186d235dc57d4c2987da30a2072c86501c93d6639d908099871f046614f57897a16ec4c24f519062104c78f4aed94f218f2270c00709c118f6576863d0c3d3d2e34b8e02945743545154f3f82660e9279ec4bd01053cde0fb92669ad335a41404f318e92484a797c5bb1e5e17d278cc66922be45dc15f4e7992c62a6a6f8cbcf25ee2e7a6f7c143077135265668dc8979306e420b843e978f033419e450b8a26142c56b4bc58cfe0a1a5e0c78f0f1615ec8ae4bbf877a45cc2228535037e223a5c2c5eb094a476a09fcd970f1637c409f4b6f91de43325abc78b1bb61e2480191e4967b279418e8f18964308c40f6800f1b0512ee1f6923a82232f1c0888b6f1a922cf47ff837309762c822f4cc5d25ae17a2413c38118ba4b5c967449390920ecc146867e83bb0c74439411182222f020c3c45f08b62174385411182222f240c38eb509262f1a0c3c187177e209c5e341a58f2e223a0c3cf3102222f240ee8b57178e061c77f8f37170a1d9c55a881b0e7e2f1442e830d034a39e49878e5d05c2326c0348def10953cde7188bc69e6304445e48bc71816359c5e24f2d8f12400c4024f258c02)) (q (ReplayFast.packedGroup 6 0x12488a86030b5214144a3857f09922ab40bd91cf08fe2dfc5468a6f10fe16648a68d8c90ff2dac43f8c4294df180c0248a6f0a092a3657d85a90c0601243b485050d3a29be53780691036128439c8b7294df075433386e694db38c45ba4a418cca210251ac72f19ce324c0058a92945f12c488a8db516d9282e5058cd1257913f610888c6815f180c02484fd015e168c2ce8a0722e64572414c29322b9209634988288d6f1a7441242618d160982001c31b0005064e40b819286bf19541af42b5883e0ad2358d27f1939066e0da819a8057365c01546439066190a306c60d0d6d1a1630686848d03183434040fd8c1a03f2297c60d0a5d14ce306853282ab18340aa46358c1a1ac2088c635022118c631881109407372c08840e981d204420a2c1450221149e29381108cd319a4088466d8cda0442338c671022118a63148110828305040884147828e04420a6c14d022119ae33581108a431484088466f8cde0442357c6af02211ab635681108ccf199c08846658cca0442331c6630221198633081108a5714ac088451d8a3a0442296c52d022114962928110932720e400d8e8c907b20e400d883c806720e400d8d6c8047008c01948298f82264a412c5bb1545098641482608b1b20942c6400380062aaa0c9c811032527ee4178dc893df20b455d42b5870a0ad22b1c7af0ac5276693f9104935b18fc66c49ab905e35222a7c5b51bad0f361e6854e8d3f0e2458145998c0216620cdc69f033526a61708c76934b0d9c83a44af895e2982054c5fd015124d63b2925e9153334c5c248a78a7e39c2321c5b50c8521de0118d5e8a631d8c298441d8a8a10723dac7b509f5203e6868ac48f2320bc91147878702336a31bcf8d17d500960128aa6816b1d9c05a4099905e0262013c027153d18ce92b8b628c5f009c54645e9870217a222bc37f08ad10463b38410802f17f400b462d8ed2489a2bac4d125f9157e5c38bd4895330445f5447995f22d8a21dc9a5180110c68c58bf2885b458c5ff41c9980e2e920d0cc09169103de0d092b6811f03dc596403f811e0da45ba808f06d200fc7188b688317062c49b41c78c5a04420d5c62f022100fe6cc8ed5011e0da41b78afb007e08dc11a81ab01f2071c73d84c9009230342cf84ff092e4a2a0d5c08f1daa00fc11a836906de2bec1b18d9b16e61c6424b84a124be06ac0688d44807f023c1b48ed506de2bec45d8b6d06c63034913803f06c210342168013134a0724215801b0f0e24d45a7442d86c63b54047836906de2bec01f8361181a0124044855f086210b440d4431811e0da4945403f981a489c024826f01f2071c2cf928b0092084473d84c9007d023e608920318222cd41ba8af7011e302c5a343598c6e04420e4c36916ea0da41b78afb1daa0d8c4d28e3116d205ec3008b6b251603e445d85c70b6607245118d371ae6206c5b4817b06b211e41c8c23506c107263b28b71226e2ddc38d8719042207248728e9b093612842a587bb219e2e24845811083931d9438d82110e3203e492f81c90356433c302918722e638ca0d5c49701a239aa0bdc76902f606ac945417b8ed2489c0248e890b5226ac42d930d0025023e76a8769244e01246088363011e0e440bd8e890b5226ac42d930d157905ee59a83631daa023c6088391134a05ec59d8b3f1f1e2cd402487691666308c41884131446289c69b89b71b362d046ed8b3914023dfc25880eb0a0623842c28e5287232d3459d8601167216cc59a8603167e3e4451c80ff0fc6134476a8391168a28d40ed87ed19de3eac5118a27015a261c69b89b7078e0eac6cd8d51098210c4599831f10de21b445a88a701e6032c8ac89db0baa1934738443189821da491383930646079438c81f30e36125c8b9925f1e6e37ba1c8cb351daa0d8c1c8817b875601243b4871b0e3207cc108849722e6497c73d884901a205ec08f43919676180459c8b350c063e443b48c23144634dc7bf83ab01d61c6c0f98ab5042230cc92f80d10721023e59a8787134a023c3018601167e10c459d408f8876269459a808f166618cc209811114c62cea21dc9a5166a1e1c76a8769244e304421d8b3f07562cec6ed84319bce2ce2047c08f134a2cd43c3801b1daa01243b483630aea2cfc59d8d2d1f1e379c7078cff16721eec21884371baa12a44d481108aeb023c4d28ed50ed2489c02483631d1216a44d5857516762af48e784c90afa203c2068a6320860442319c08f1daa1da4913804906c618cc6118f911d1227ec55e46338f0e006c59a8c11144210ec5088b3f1e0a193c31c83ab1fba2ce221dc5751daa2cd41ba8af718220d8c5118a211452261c50888871c622cdc02486031d122af42ce8b3506ea2bdc3018ed50092023c59d878706c6269421d8ecb1cca140c23f84c90aee18cc3c88e7b024a02f406a8cc11671203e1b18d971cf6049406a92ba8c672cd459986331f9a104c31c86e50dce21940d9880505ca11022baced5166a0dd457b8c1106c638c459b80490c0610ec7448575157910ee3b487672059023e4078edd011e04442548b3f168a2cd43c38c11134a111c3468a271bb226dc21d86be901f023c76e880e811f1e1c0479122901f2cec59a878706ea2bdc6088ed502222b6c5a68b450df2422c34e8a23191a34dc59b80490c063a0c2588a6d2245023e5a28b350f0e) (ReplayFast.packedGroup 6 0xc740b68a231452261c69b888712b60cbc19580c9018e2f2443d88b901e609fa4adcbd50ba6194401385d485b31c1491b800309562d2416c8b631692171c382838106a6256a4d3c66f00d10b662558b630e0a48dc68b8bf30f3a1e7c00188e3016e0b646004899877209dc79b42d987da18e4628898303ef32140b6d05317d504ee0438f3705b102de5b18c010e0a2fcc206816d02762d2468b83ed070242b46668175068e0d246aa8f3703ee17a404380b701fa19ba09dcb7b102e2f54530831b063a105c20a8aa7037e226c44a88f9111e233c4d391ab01920f4c6458987113226cc09d868d1aa12a9e41687cd0d2e21445118a21130e27748d58897111e241443682810a1e31520b6cb7b082e105420685c7102e2d8c382882d17aa2984587895b1692031c18d831d0062269c32888f9004e1f3434b92f28063105c20a8f4500621a3434b8dfb027500c606383670382105c20a8f451af201ec34b898d00620f4c0b6495b87da42b466680e706920d341bf8d5491c7000c6448c0117e62fac1488cee8c833644428463d905a113c53a88528137217404d44ab852212aa30ac843108219bc64d44ab8e0a48dc5f9879f00061e7493884ab0c2a2faa30cc36b161d18566008c8919dd12ae18c8b490aba3004534831f06422dec4c78a27136e0a4425546138ca23c0a255cc0116f6104c5f58bf3105a2f545308bb7140235442608ad6874f2dec18c8b49102e2f54530884318ba210431c866f0d1a3d3c54f8a2084ff3bf45db40038e0a49c491b8ba51ace000a090c97f13ba048430c8613156904864bf892b074e1dfc13f863c801720b442c90391442170449583a318ce0e82001c705246e2e945f98c01105a49c45ea8b7b000619ac42483bd00162d8c2098beb20a6288449583430bd6179c090811102564a7c62e849f09562eda1a1cc0116f62d8c2098bf317d6414c51089dd1256288c6328a69077a20b437986110a0e13bc3c285e304fa09fc1a186310af21a24600841317e62fac8298a29110e2f545db86b307361f845c88601161e070475f84411dd20dc41728585165a1da4402434382fa2d8c1de882d14c204ac9188f5307464a7c0c281a706420d0c1b0822919c627945db4611838e49a408844ef9ec6385c969863082433d8c2a58f97024218c48ed84ef02e63872005c66b10920ef46008bd51a2e45cc0058b0f176e00dc255cb9107372fcc5f58a69114a44da01bc60119c1002e5bd8c010016103413d8037144509ee5ea8bf303f32edc0f4d13717d500de07f866b17aa31945db8bf3105a1bcc5f58a69226e272c5108b9113ba318c24f85070bd61e1481a8e4880172d245ea8bf3180220b478f8bb680072dec3829237174a2fcc60092710f3e1e745ea868d07360e7c005841510ae289c4db827b006e36c4600868d16f6105442b8a2112fe09ec514888713ba288c5f9882d161e0aec0098b6316f62e945f98a611d1e15c407c8b4900060d8c80b8361165a2edc11a85bb1b9a07e201bcbd518021a345bd841510ae28844bf8a29110e289c4db89dd144631945b18ba5105a298404484b3161e15c45a4800306c6405c5968beb006e2e44300895b07e212ac424403793962eda001c9170de6000c56f887b1126233c2e1803703d115c61f68a5889672dec6d88bd484f73004346841510ae28844ee897f14462d8c5f9882d14c218e43208d1710f6224c5a488cf0c821bcc0f486110c1e00de01b894c83d301cc3c2827b0b8618f4761894c80170e7c3829237174a0e6c5b18bd518021a345bd8bf3105a1e7c3ce86f314c212cc28888511446288448b89dd0f0a15c431c86411092345c43d8897077a2d2445689050502002c18d81e9066e0cf41b380cc8ae32fcc288868d105a2144510897f185a186a259cba507362d8c5ea8c010d1a2dec382923717e61e7c3ce879314c22fac0ed8a27145226dc44384b3157d06fe0df81b9159d12ce5bd8a610c7219044248d17112e23bc1de8b49121623e420b81b91792110480b82f6873f29a4600439b97aa30045bd8aa718022dec209839317aa1a34382923717e620b43cf879d0de62984495897f157a0e6c3bf8abb0ae218e430a8849077a0e921cdcc0116f6104c5ea868d14c22fcc3ce879f157a215c51189dd12fe24ac1c98705246e20b493886f30f0a2ad413e827f0c721904576863d109223bc2338133073e0e6c47c88e30966155c62e8b910a66318a55ec97f12561a3441687cd0f9e1de43bb8aab0c8223bc47c8133145a205c1d445718c3a15c481c4abb902e18641d44ab58f0a186c13f85c115d92aae41687cd0f9e1ddc30f8133025e2b3a46ac82d0ef23cfc53a44b38f3a1e7c44988ef0de60e841d1877f04fa09fc0998a790b8623e424184b311a9238e6008b7b16c6104c416879f0f3a1bcc5ea8a6116920c644718aab12560e8494b87790c2640e2555cc0116f62d8c5538bd491c7104c41688e2954f28847a748e391c626cc51088570f9a1f3c55f48e3863224ac4bf83a1252e238c13f85c114f115c65b1831f0ae12a7e419897f153e144c30d4aa38982121c6214a9f92fe26043f3831f14f12a3631c883f18a11d4e3a98b2b0eba2e3a537c7190e421d9c5094a6d864a0dbc23c8007162128be18c910290ff15043f7417b96da00fc76a8b75166a0dbc57d8c0f145e0d8c5368b690ed2)))) (q (q (ReplayFast.packedGroup 6 0xb6661483ed06920d1c073889882170b640858ba5016e000c5f08ddb243621a45ff89f91f32306c95042d9976e2f546008fa5102e2fcc5c882d917d50bd64aa882685b3371c89b41e999560e9c5b1402397fe300440b881117aa298418c831b063a008c3f1816d13ce288c4c391aa80472d8c6008bd517f221a49068fc11086288c5109173130e25fc33791ab0ba6008c2e8410b980203fc08581e91692000c14880b710222fcc2f28bff05222edc07f881717aa34dc2fa80ad05b2345c242863905ea41da16cc0ad01d62f545db82d917fe0a442e380ff16f620545f08b63082605641c0882705ea28a46a8888709a61f8c3cc8869074d134e5bd8be114c22fe44f38d2703e60a9c1558605150e34bc22044859a6e17cc2ad89871a2e32ac31c88690ba245043f18469114d07a60018291176e02dc5bd881710222f545f98a61211e07a44bb89e1034a300416c87b9090a142c5118a29130e34dc44385f30ab6165426991410baa1aec19590e8890b0c7460082f505222edc4088bd513b6121469b85e59446142e5348850890b0c7418d881714c217cc2fa80f3116a21bc2608bea85eb2edc40b8811136a26c469b8c8519ae377c25542d98a82151c2a28a1d20ed06963cc81a483d30a4405b8b7b176e2f54847831d0636205c408800317e6298443681e907a20a9c60082c9127a0b6420b81b908810b6645980f314ea3c8c77e42c9990a335c38341e986322d8c5ff8bb710222f545308c0103d2279c2a08547090a346c83b41e98fc60c941488bb717aa30049068dab0c720bd2085c291176e02dc5bd881117aa2fcc530835f15de042c1ea86cf1801042e5a4864f10222fcc1c08c010a16383c3e68706816f000c5f08bf3016e042c0f48b6305b22ffc5d28c0117aa193c18c8b49070a0c8407f8817102a2044164850b132226cc7a08a4f0957205c4088bb7052217942fa42d996c60c645a48385063e0c845d280ff17aa29841fb913b0542209c05e82170e5a119c43788b5176e0a4416c85210cde184216cc817102218ec6d389831a6625147bf861d031e03ca0f4c10b174a02dc0018bd517e60a4416c8c0109562ffc3278bb7070a07a4285c817102a20445118a21130e284416485d3203a0cbc5a444ab98022edc4088be107ce210c424885d0c7219bc5fc88271b562d2417acdc109a2163a16cc10b174a2f5431d82d907ce2824421812b10ba30043a6827e85b32f540858ba50c7602dc1488bb701fe205c40a881117e629845ff8795180201844c889b3144208547bf9089149e377c54942af94d24822085c10b00062f8405b82af16c60c641c28b4918fe038463442af9802042c05b8bd513fe2d2418d831d1f4a09ec5118a211a6e284415790f117fd0abe5db800317c22f545f98a612436264c6ed8aef17223d94436410b816e000c5f082d90cd619a41578b6302160c645a442d9816e000c5f08bf305b22d8c18c8385169231fc669919117fe2edc255921a85b318e405b88171022000c5f08bf314c227fc5a4831b063a2edc14882f514122ffc90d87a31bb60b645c88aef0a1621b430d8c871ec90bd6095863917aa0bd460048b98cd219b4034821f20f60a248968c1501010bd6534827e84a71a3448640b7902e2054408800317c22fcc05b8bff2436094c1be82f50c7222e45d28c0117d60b2451089b98522076a45cc37d1d8a13d45db84ab97d619a48728ddb0e6a30048178b9085eb2ffc45c837d102a20445308beb1a4e2cb402582c1174a446c25584f52322055c6c490af18a22bbc5b180d713060c7c23382f489572e945878a61176e0a4430384ab17221d8c4adc5a5210d12ae40b88150e920edc44084bd0456031405384ab18850b061be82c091730df45ea864f174a0b0676284f5094a178c6ed860a84a702dc5ff88151022000c5f08bd517e62d2418c8b63083e300412982c10c7e193c5d2889102220eec318850704ea1a245f58a691c56076a160c253016e2d2418c8b6318022ffc587842f102e000c5f08bd517e622e41608d79174a22448e38631077a1a245348dd8912340d4343c5eb2082179a160c81117aa29844c18c8b130e32144d98a1521aa2244148885084a702dc5a4831916c6300420f8bff24362c3c40b881100062f845ea8bf314c218e44ad8ba520c2260c4c48c8b130e321444189b3142a293c86a901d18e622441de8327065a2bbc6ff91c70766226c0ba8e5505760b2c160868722923cdc2a98b2d0e461cd4129495b8c722d2418c8b63161e10bc5ea88b9055f107c334866d22ee316403483b3055e0a24471cc1501d122e6600831d06360c645ff87a3102e2044530868d05b2142c30d897f1366288486a8a4f1d7a2152255c48119650b665ff881710223a2c1ee8a0f2412061e4a28c52816f000c5f080b716c60c645a48c0106fa0fdc4088bd50aba21243a6863919a632b45d284f518a219bc4c1868d196902de5878bd507ce107c504884910860ecc09581751caa18e442e8c010e9a09fc05b866f1372061a05bc3e71086300442e8849141205d4095841f07660df41c18b49142602dc14480e90e421c6c24b877084ff205c408868d25c2214205bc639102e204433f8069174a19bc6bc868d1bc6260a001c705246e49c42558b631d6a238c40b84ab00062fcc6008705246e1e7c3ce8bd514c22dec05b82d90636) (q (ReplayFast.packedGroup 6 0x2f84530841300f6334c33f866b16920a7c1df800b00120e843cb8035043609d45fc82b90eca16aa03dcb7b08262ffc5f0882d17aa29844248841077a21a41d183a10fc6376c13e82a3172201ec2a0858713ce057c55f407b98f639342a389e680632dec0018be10b8e008c5ea8bf314c2486c3d187a1006218e441d863f0caa224c45588e700f6070405b8b4901ea028c5f540b781fe02dc05e8686816f2dec1b3827b067101ee2e38bf3105a2f845ea8b0f00f62d245f586f9021e288c5108917129a001c5b186e1067a0ce40fe9017182a082c0f280d501d20b4a018cbf324362dec0018be117aa00c4587807b016e2d22087cfa503b502de0198a0f190a07e203dcddb17222f545f9848b165a2fac53487490df213aa018cbf30f421e8c3ca921b16f6000c5f085c7105a008c5ea8a61038200c41928beb01ea01ec1ec80a38216028c05b410b9bb62e42051c7a30f42224c45580430e92028c46188bd13a2321425a40f596f60dc405bcd27165901ee5f58b7b17aa07042388b7b17aa29846938b2d082e1054416901d143226dc07a403196f607045308b4902960d9c6ea89cf1da61a6434b841501862b3a011c00317e602dc0858b0f18020844596802300f6043c5bd8bd50382205c4088be114c205b42098415082e2d8c614803117fe1e543d181e901ea26cc508901d150a0f6432040f5838207a436286bf149e36143498a850d06010c50a88b7118203d20f4ca21144e28444db8a850d7d05b619285c716f60dc45ea81c1102e20445f08a6102da2d8c614803117fe1e543d189cf07b2224c447805d115618f44be8a23144e23044db80a30086080a0b6cbd5038229840b68a27145226dc44390e703d1043e0858b0f016e2dec1088b2d1802000c5ea8bf314c2151c0878b63082607a40fb893c83d30dc40e090e91f4e3b945ef843e821f000c5f0810b0a8e01ec0118b0f016e2dec1088b2d06e2205c4088bd517e629846148bff0f4620ec32a888f17d630045bd81c108e23aec20a889b1f562eda03dc00317c2008c1088b2d180202dc5bd8bd502162c3c0e08817102a20445f98a6116923bfc18d831d16c600c403d863917d605d408786890d1a22443184175877a0f544248bfe821f0dc43e481db08e23aec5118a2114521054460891713ba221c8748445021e030c449888f10e623f444d82810a1e1e12087c10f04960cfa03dcbf317aa204440b80b716f6042c58781c11802008c1088eff16c600c45a4831d06362cb40018a6100f605d45ff89f910d22fac3f181e907a20f4c4f341e986e207042388ebb082a07a44d8893d0d7e43a423689990f7107a66428c5f1b0a1d242678ad882eb2d245bd8371038229843ca814b06ca00cc4e78a15141e286c20b88c1190a221c6768d85088a0bb447c407b961e2dec5ea81c118022f54534829119f900c629a85410a8e14f43d08bff22e62124335868d0d820bbc30d402382162c3c05b8b7b04222cb41b88bd50382000c5f98ba500f62d2477f80c70062008c2a085470a8a33d2018c2a9055633c4874402380621f8c6008bd516f63db418e881714c2279c3288022806330045ea8b7b1eda2ffc5b1831d102e2fe490687990f2e18e4011c031004501ee5d28c01016e20545f9807b24362fe44348bff0f321e5c0f4407b8fc6042c5d28b0f016e2dec1088b2d06e230045ea81c1102e000c5f98a6117d601ec23890530556288c5108a271452261c50889b7110e439c22182e702ea184c4f341758c9e2a146d8407b980229a45f5800317c20b6410f832502162e941088b2d016e2dec5ea8b0f102e20445f98a61081a104c5b1817517fe0a9c03d847f0086356c5c841759a2e333431c812b02ea09fc4d3407b882e105420983710382205c40887a10c9e0a9c03d80c5014e2bbc54b88d11136254c00781ef0d2e3cc424842d980062f840858b0f016e2dec1088b2d06e230045ea81c1102a2fcc5f58a690e361cd43b18b9100860d3416c8bff09d7353c5db42d998022dec2098b63081a2e6416c434d88e2414c1de8a2321820d32153c7a30f42193c27542119802042c58780b716f6205c408800317c22f545f98a61054e486c3d187a10eca08445d28f6d0c9e2d2410e8beb0e4611fc275c5d11306322c4c38c851366285452784d383e2414a108c00317c20a9c90d8d2700062f84153921b09a61d9405b823d16f6042c587881717e62d240a5831b063a0d9c6508211043613ac03484a50e3113ae3d087a30f2a2f5458781c114c2055c577889710da242c23390f701b2050c4a080bb1a6e03ac5db82910be9134e5b18319074f349c5a442a7821602dc0018be117fe0a9c1d38b6306322d2425dc21d19a648ec03691ad18b90e9e6008b7b13f230a443487650e362c3c5a483670eca086c33f884922e61294275827b9226321413d42a780062ffc60080b716f62f540858b0f0382205c5f08a61174a0a9c5a4831906ce031c5b183a703fa086c25d920d10921f8c1de9173067e14d448d8ceb193224fc8d590e913cd12ee31c8f450d1a121633889a6874f2d245d28b0f16f62f541d382911e890e9e31c8ca124190a9e0858ba500062ffc60080b716f62f5458781c1102e20545f08bf314c2087453484bb16c6104c4c78e1b2476288c51480bd077a31744c38887088214d42e982a70ca20e9c4f387e310d1) (ReplayFast.packedGroup 6 0x21c001886104e2168413d824b137a1bac91b8add01ee114c64d8e5d0ffe4ad42bd855484f7000c138827b18022edc0c08beb14d20ae41538341246d0ae62d088611d5a2004186830b0afe2cb403486630aa61a743da8dbd17210a9e2d987350eca1d8c5968b91108e3e544e6866322ee46445b18ca3169109ee7858bf284e32fcc086cf0b013b2edc08685b3013904365db8087000621845f98ba5180209c408683f71d9a46441f992371db619cc69384a517221bac5968beb03a21d242f5902f246218c2086cba504e22d8c0018bb718024ae45a4810d0cea0632086cb49174a09c45b18003176e300495c827b021a063213dc78323e509c6043800310c245dc1f186732622026a0c6ca6917d6000c5f9923717fe376c0038b91139a12f4694884719c61cd4596822907060c348df804d04e102762e38bb7010e000c600809d16920fdc7669191246e29a40c6824b90c21bac4de84531bd50636600886117e6198c34e81411ac6200418287e0813b30045db83bd010e000c5f9809d16c645dc1f39237055229a4596818d161e026c063836b0c72198c2a98d7b0d3a26340a0891d1ce906362d3886103b235345f586eb17221d247ca8662813b0c945db83bd2572021c001886117e60e4c18c82691306244c0c69237013a2c3c0ec8385237a47b41858013081203e444e81b0813b02747718765165906362e383bd10c2326c2d386790dd61b940ec8edf161e3b8c5964087800621840439237031a2184425867b0d9a1b2488b830b0b0208be95c8460831b358464d4087800628345ff818d0e6a1d8c5f58765165a08bc6008a691722000c212830513462c3c021808701162fcc37c868910c22edc306884721920ec431389cd174a16140758661054e026c1b08b6306fa001c5a4422f97e62e440018c01176e08bc009902f0d5908be81786ae831b2fcc5f5818d0f9230020c6c00310c21c4495c8bf317fe2fac37c818d00260c144d1880b0b523b3436486d717222d2404d916716c62cb400389cd04f506365f98beb10c21abc16b8c01176e391c26f8b2d17221d2481741418e6a1d8c1258bea817f21844258bff16c649fc5f98a610282103495c8c010b421db437584f5036611445a48ead000e1cd43b28763117e27345108beb24b62b645968b9110b23e84116836b0086354c0c680bf099d05065b18bf3028208ba155c8610b4215ec3b682fa845f21844258bff045e004c2d0876d09ea01a45a4830b000e117475689cd07061d8c5f58b2d17221be413dc847176d08be43081d108be0d5c0d8414196c6050413d822f180109ee00981550b421db2117c86110962ffc0e8845f0dd60df42d48b491722001c4c88bb70417438c5f5414190c2082c0e8814109d1082e43080130b421db4034910b0e06396c0e3409b800621845f9841f013648dc5ff87a30f423004534827b0572082c8e383b3028e08bc034830b050a333c00985810af6071a117c22f1692026c5ff842f05562fca15cc22f1692026c5ff842f17e645dc155c2a9165a2c3c1b587e314c207cc5f58bb717221be425e87490086211c4e689d313aa33ac4b288fb207a11fc39081fd20d234e481d42a990c2171213dc09b180248dc001886117e609ec8bb81f317d62edc5c8902f0e6a1d2446f8d62854f0c1416f880684971be412542a3860a0b6c403427b8006026c91b822f180229a420f8bf307660a8c186827a8547107c430845d070609ee509871b17d62edc39a87630df216ec34e824b9b662e42117c41f10c20df41f08d2308ba087c10b830505323dba108c5a10d5a1baa105c14d0769080e3328d1683f345b400141f78eca218418681d11ac648420f4cd7b169105b63448630824316d44f38647025e0484496899d07521dfc31041218b6a3e0c4a687010efa1dec53c892e821f07cc720919882170a445c88f57176d03d630d82ef0d7d000e0018c00816f125c8cb80a383a60e3a03dc7651a8d00c63b2930f10060b8416d83b280470ef41df90fb1691002e42088430cde45ca001cbf30046000c5d28beb00131be44168395144626e2001c00317c22f545f9800b17fe486c0048b6314d2376c5c88bb717d61be489b8d4f14421d2400383a7165900260058bff243600240018be100462f545f98beb14d200c45db829100f627fc45c82c080f744dc51089dd1422288c6328d370f2a2f845308b49132633bc5778a9711d6259c548899b00f62cb40518761097a338c3fd85f881471be44168aa91b4a08bc590407ba26e288c63286f9108e042a01ac2c71ad100c65f58bff17aa111c5108c2d13f9002e0048bf300462f5400583e7109219ac3468beb185a33ba005cbeb00162d8c004800317c22f545f980350c2a21744248bf907ee326c77f84a50bc600c458780371722485c5db403181fe00c201acbd50d1a2fcc3e486f900162d8c004882d004629846b3884917f2363c1de87990f2e33bc0908a2080633e64305400b96c600240018be117e6008c5f58bd50cd61a3433f829f19a62d2431c882d14c21be43e48d6717f21e5c6d58a21125625fc4ee8ab513021dfc288812115760f2449c400980062fcc011803117d629a45ea810f144e26dc510892b1446319469b86f917fe2f847d2800916c627e44348ddb1722002c4249173094a2edc77b8d2880172e44335906f176d00265ff8b7b105a))) (q (q (ReplayFast.packedGroup 6 0x91c21e429d98022ffc5bd829d1bb62e9414f824b16c50a7e3b28bb70a62052c8be81c71a8e11ec117429d97fe2dec1258b630eca2edc5ff8d471a4e052c05f91d908f62e948be81c6817f2e445db80bf045d092e3b2898f1442001c6548b48822b1be43958f0f053a273420689dd076604540e3422f81d218c2105cb630df229843958f0f139a27446328415082e277451290672116048447c81c70c622e9447f850702e61e1414081e501d214848328c1483f3438c5db41e9800648dc02b8cc4828305a432e40578006015c3328675174a19ec5f98c010c72021c5bd8beb14d2162437c829f14c204348b68b62821b16d4416841310b228844bf8643153d03de09583b880af021c91b8c0100ae000c5f98beb14d2043436d86df028207a407b866083d3000c5f9808700ae48dc5f58c0114d2043436d86df02822e445ff87a10f46155c5bd8a61174a048469b81e9176e07d634e8d1483d329845f9808716f6015c2ab8c0117fe1e8c3d08beb174a048463289870c7229a417f923700061ae433182d303ea07a439a8dcf176d07d65ff8c0116f629845a4814b241243b420a84170d52226c2c58aee82832fcc5f586f9180229a45ff87a10f46021c91b800300ae16842ab863916f61ae45308ddb0ec62e9417f8121130e050433182d303d22d240a5920921da103420b92bb03ea10543548d1f1af62c3a0fac82d0aae022c5bd8a61165a0d9488e86a9113620142d98aef0afe032440484fa83d318e410f8723225a2edc23f80bd0b66175a0a0c63905fe2e943b18c01105a155c045809b0b6a25340a08531061e20142bf850309f6012c25081878702368a0a0cbff18022dec6a0882d1692052c77d831d063648248768a170d4610544ef8035000a144c3c2410d8df22ffc3d087a3180216842ab808b0c722dec530810d174a0bfc0908d3718ca2edc0a08b910ec63ab40c3809b22de3dd4298814a830f1d8c31c82d319ca447420690ed1c82052a0a0c8471a52438c596873521060b4a090ca151446134a086c6611bb603de5c88bb7017f16ec845869d1b8d02767b28b9080af015c600409b80ce018c34240578136015c04e8bff00362edc5d28639010e2dec0018bf3017e198c16980f71df6407447b8b49077a2d8c10f8e8f225a0d1c74f890281ef021c5bd8bf300362ffc05f80f70d4a1a9c50a8987021a29a417f410d94c23a3c481814d00260aec142889b22ba2bbc853858b169103de5ff8f8716c63a3c481814d00260a148ae83bd055d02fe2d98a610d3a3e1c5b18e8f017e0ef41ec8aef01ee28844bf8f930c3903de84489ee817f1a748b7901d030e283a04ec705174a2edc2d98639010e2dec3f1800317e6298441c885b0cca19ec84f8c0110660a7c5b1869d082634ac5a483bf0632048404e86430efa268449883a080af026c5d28bb70b6618e40438b7b00062fcc530923717c23b24332867b0f3a1e7c60088330d3a02740fc8b6308262a7c18c8321063e288442c87790f9e1f34555899d1342261c49880bf074a235402b40bf8b660f0c1e08893004e23e445585d70336032a04ec833129a267430e861b02561ddc81c840d0826240c5b1409b8006198433a92371bb62fcc1cf8bb7172220cc600869d10a2288c69b820a810f0e7c00180f7174a021c8a6830b0cea48dc3308bf3176e16ec600869d0282475c117408781ee2e94043800310c24164587809b021a027421292b9089211442d0850d249648dc3dd857b184202fa04ec00301ee2e943c1809c831b40bc5db409d813a2fcc001810d03a22fac37c80f7174a021c430905901362d8c5db81e900260c14600845d031a0df45a441e9976e02745f98003246e04340e88beb0df203dc5d2808710c2416404d8b63011630040c68b4906fa494c63590af03ea085c63e8360813b2fcc001810d17d61be407b8ba5010e218484d8b9108a607a4405924b0e6a2edc04e857b180240bc0e341e997e6000c5f586f90b420272086c0f7174a021c001886120b2026c5f986eb1972168491b8c0114d2043443086eb0b424ae42d39059161e118418280be81ef021c00188610b8e03dc0f4824b0dd6168495c845f070a4a3a125c0f7000621840f4884b246e171c04381d901362d8c12584252572114498785a10ec6393a125c1d70b8e092c5a48ecd09ea07cc4de424b97e62fac37c81d9161e21844258bff0b8e001c1e588bf05721b9476f8b2d176e16cc12542b983b22c3c0eb81b310c216a42d38b9100d24134185902b165907a60018a0d03d108be430880b1d5a1b7411741e997fe48dc07b800305822e445f98beb0df218e45db82c705721cd43b28b2d05ae1eec3fa8847139a322c0f4841f18022d8c81780070cc6199c27a8b4883d321844d1845d161e0df40f442d790c21c0c600902f05a7198c3338068858f21842d385a10dba4ae48a48461165a0c2c3a480690cce40bc60042b997d62edc5f986f910c2202c400830d060a1eec59687490fc2300415c902f0ccd0b065f59237010e000c4308bf30b521d8c26f880b060a2edc3f08add161e1eec51985a90df22ffc3d087a3003618e453085570afe30043da82b908fe055c3338daf15de23bc34e898311923214699894510b22a0c10a87e712ae04da153c5030afe251a13dc04d1d4a01a2138ca33009a0c0c987424b818e0dac51740f78b8e) (ReplayFast.packedGroup 6 0x18a470842db8a563b4216cc7a517f10b5e18383e3051a39b2163d30100261abc0e342c18a563abc12242b9a2ee3782157c9930caa374a14ec29d0f110a7e3c4912b053b149403442818cd6212213ec85123c21af2125c6f10f823c4a123c0490ece16743018ea71d9639fa04fc69d0b7612f404f424585a608e6295820b8d5a071a0f4c3e307ca46ba0e1c525038d06ee1fd9196834b051c08840b58092125c05180b48313150c35e86c3092219440c481c2832f1d0c39f8b2c82a719ac90641158cc24772086c32506da023a03fc81b034201be31b836f18162c3201aced107690096001800124e2486c5ff8035174a19d46008849004a2fac5068b7b0e9a2fcc416867517f22edc81f8b910e82373c25e89d11fee28942098d8f21162d8c3449173038e18c428e8521029a42ec0748ee100250096001800124e2486c5ff8035174a2fcc33a8849077a28345bd8c010e9a2edc5fc8b2d05e62fac3a18c01105a19d4530903f17221dc46e784bd00de27544e88ff7161e221c5128415082e00942228cd5113606ec0d24057898221b201ac003000249c490d8bff17e62fe43cc8bb700ae30045f587bd0df21e5c5308a0d16f600d47478b6300fe18e4332869d021901fe5068b7b022a212201ac003000249c490d8bff17e62fe45db85b300ae28345bd8c01105a1f6c5f587bd0df21e5c03f8665109204545b1917304060fbc5a4815317222b4425e874105d2227c4e68ff71f9e00d43538c8b082a0c6c18e8d7f090200120a9c4a10b4615542908a6f0776053407480130e3a08e418b82e2822b20b45f587bd0df22edc2d986b914c2263c5118a21144a31941ca89dd194627dc5688321063e2d245c88c5d0942168c0a985551552305c6d28507002221e43c2897d11e209f42c98eed046101fe001800124e2486c5ff8bf317f21e645db85b300ae28345bd8c0117d61ef437c8a610d3a422c6778a23144234dc632897f1a2a2e4408a884900fe2d8c651810d06420c7c5a4864718ba0694250886d02a6305a03fd1731a2e12842d185550a66007423d876700fd04564168a610c7219e408687e716c604ac039d1730769015e0008c010e9a2fcc02b8bf924e2486c5ff800317d61f6c08a807282e321cc4bd4073905a16745db85b316c6427c03986390cca1b2c34e908b1446288469b897f0c36141c7aa858280e72d8c37c882d0b661e6453088491a2e45cc5a484a11de2141c28e869d211633bc510831b063a25fc4ee861b0c461e1432381a5119223f409b8073050104565f98beb0df20004600874d105a000c02b859d176e16cc5fc879924362ffc9388a61022a28345bd898f14462884632839512fe328c18f8b4923b612840a98555182e141c28e869d140904565f98beb0df20004600882d176e16cc5fc87970f32486c5ff800314c218e4332869d153e28846c740578002486c5ff8bf900ae000a04cc665038d015e5db8b910aae02242d985c717e62fac37c87bd15a212f43a089d313a22b544b98a250d12300487180350cca03fc50688490c122dec8d8898f0dce2d8c2cd9172806b1ef437c8741097a2b5456889d312e617dc0cb89d1144a20b46e880ad141a2a4c3e38b7a804b0dc41b58b7b25aa2d22011c0231ad50006001808700ae07a401a8001174a30045db8beb1bb62e4425e8689198a2ffc5f986f916f629a40ed8a231a6e31944238dcf165a1cd46938d47049647645b190e30bf21ab407480eb1d1e1c7c05d400198022edc2d98003010e015c0f48cc517fe00d43448bf30f421e8c00d870517d62dec5308a6919de091c0ed8a23144234dc50889dd1a2a35c45c88aef152e16a43b188eb12ce009400086d109be202c3888170804b266c5db86f90fc629843b08aa91b4a305c0f7823110e60b1405680991b0500065db8beb03b6288c69b8d1517221d8c2d48b7b053e11bc5b1823d03b6288c69b8d1517222dec5108a111ae2245c2d98cef0f421e8c3828a610f6a140c250804b01fe000426081871692052c80b831b10ee0c74012833e8003076c5108a111ae22bbc4598a231a6e34542d98cef0bf60004056841701e500d65f98003010e015c0f48cc517fe1e843d1801b17d62dec6008a69053a2cb414f8115006a2e9208acb63176e376c5c884bd0e92082c08a4035965a30045db8bff0f421e8c00d8beb0df2298412380350243211c5c8403580362ffc6008b2d053e2d8c5db87a10f461c145f586f914c213442d48763048a12c426084c30f6a048423f8497130e0e5401a9053144228446b88a97055e21cc18e80a121d62d22157c5b303ca08bc32285d0806b2d8c6008bff0f421e8c5308415082e07c444d8a0f15de321401a908b03ca08ba122ca6117d6006c5ff87a30f422edc60082470b661be4671822b055e04841228394855f3004530801b17fe1e8c3d0824719c608ac2d986a519de09161228000848f27446328a2520ce0482122cc01082e10542d98bff0f46006c37c8a61006a2bbc7d5889a806b300420b8bff003619641ec8d7122de482450b86a513be071c01a86d880031e843d190531e1e288c5108a29130e3194508888719c635c4122824704562bbc7e5843d11a220ec05380010bad0a7e5db8beb0df229841e28413131e288c5108a2918ca284444388471722376c5d283951ae20c8418f8aef10da305c2608ce3048a)) (q (ReplayFast.packedGroup 6 0x491c00a828b17222edc5f0839b17a900060fd801500da000442483bd22e60e7416e8b7b172230045a48bb717c22f54148882f0b7612ec05e85eb08fe2fac8378d3b0de23eac7ac810b1322105c20a81ef19260cc443a44bb976e16ec417801505222f540368b4917222dec5f5906f1a761bc47d58f590216264420b841503de324c67590171b710e76292811105c70b8c0a692c480030a2c00081fa8517005403682dc83f70054036847505160e7431c82dd03f512d63dd878a873b005488c42dd807e207a145c01510d227e20fdcb7b17222fe45b18bd5052216420efcb45166e2cec5a185bb0d3a466a00ac783002905f60fe8e56802b19d40be85fd00da40fc00a85e3092a077c0fd8b6325422dec6008b49176e0c6441883bf08260a2c06f80d500920e1c0548235140e4232145cb49017a2c3c81a83670672244c6428a6302da21520fdc17d03be19d42fe85e3092a005481f82dd01be0354054839d10920a2c58f8d9f03f50e760be903f00da44941c7c47b103d0b76036923483bf19d42fe85e3093e45d20bec06d05ba30045bd867502fa2edc5fc8b91096a2d8c2098b49077e20c45db8bf91722077c5118a2112564a7c09586310d12330c5f541df97f2408c4c7417d976e2fe46008b910cea077c5f5817d00720e720efcbb717f230045c8867517c212ec2ff90bd0bc6037c0ef8beb097a009450588491cc60e3c8b944bb976e2fe46008b91073a12d601c8bea85bb1d2c33a84b50bfe3c5c85e8e050bc6035406f871722fe46bc16e81fa896b01b47b0417d8bfe2bd20b9c17d02e617ac7cb8110892321241f89173206a177c3e28fdb1de2147c009848b885606c21cec675073a212223dc36902f500de01b917488e33e5c3c7438f8a4a0e3c70680d4873b19d48b9839d132d11be08881a9119911b620992ff13b1119682f89d886870d0c2f34449a11621443468bac88631ce45f243ff82223d8c31843fd87aa1af21a1c61109de178a036c34300da207a1eac68b0d1a2eea1e0c68d13b1082e293820a877732bc5318bac868701b45bd802523120eec1de83ed18ba20fc1a183c118ba462441f826f161e2edc1f68b6307fe0ff41de8c0107aa02a45ea43d5882620c496f8cfe84df038413743c1a31230041e08783176e2fe45c88beb00721494308838e87832d8c600841310622f545db8cff1452221c75f8b0f1a8603842f58f97218d0eee61f8a59161e2dec5ea81c1004a1dcc5308c0101e621245f086390cd619fc417868d1d622cb45f586f10e7a2edc2dd90f90d7e26d44d88d37190a30e410a8f4f00b23a1a1a1cc5d07da1294133cc2f0bd505565d5806881e7334c8ed88a91092019403383451a1d01b61b180f302aa003403682670686331c268806503c60c942e3800d047a0eec1ba83b087772c1c6cd916887632dcc1bccd9b16e90d0e33e804d0c1616bc5d584a5046a083c22b826b0ed61ff48c4415584ce19f4036806506c6350c070857114b20d0c10785eb0a96126473d80bb02f2047c12f836125964b0c0aa86b5038d0d0e133867d01c209bc07989551056206a17acb7f06e62cc2137c49f137501b68658c3f07da34ac33a826701e600340368b1f043a0bd42f583750a963794863843080db099c032806706c603cc00680a9187e34ac137806d235d09be026876b078209bc11b908485eb03cc6958b0d04ce019403380a91b8a2bf2133c0f306c6317452c8349068e038c0348219001903ce5bd82f506c6099c07583431a8615c452c82b716c6317433f8bb701e642e41b0840d25ba00dc5f58c0107622f545c888310b7634ea079c34301c229646a182b70cfe2edc1ff8c5d0ae203fc5bd82f504ce03ac192823d075a083c1bc85eb123e126445980a1017603cc0c2815507610d0e5bd8363161e0dc45968df50686317403480e306910d0e1b18b7b161e0dc45968df50cfe0eec1a483d507da0d0c5b143bb87762c3c5bd8371165a10966fa867f10910eee1f68b630776127c1a143c1809a1dac13943bb87da2d8c58f83bd00ca0d8c5bd8b0f06e22cb417a82671bea19fc0838c01068620c42098bb701522f541488cff144e28a44db88870d8611042c282e50aaa2104434876904da201411b82350af6020429187e086872dec6008413176e30045c88b7b05ea2fac79e83b085eb0bd4587837109762cb2133cb7b07820d0c5968371161e350c0708a590c020adc62e867f04cd0d0e1e08be116f60d8c6fa867f18020f545db80e3015201a41dd842510d2318c42490b10a4a0d0a212c84518ae0fb430843d5869217ac24f8c5c87830f045db43c98a4202021e0cc0116f60d8c1d883bba0e6104c5b183ed06920d1c65d884887632f8433583b1077634ac5fc82030c221e4c5f988490a4a31721ddc66b0b5e3e5c68b8610876319ac6008b9117c2179c2f58f970222071c42081a90da2112c5ea878907350ea653489cb17d5025e0ec85ff012d0e9e20f81d9237a17fc51b809706161f7462c439f8b964c2c8de439d871e40d408886310a9647421c7c5e70bd61b442a581c686cb207c0124357902e0e7430e434d8a56071a1a0c06914b60d243048eb2862f198c1699191061607ac232426d84d609b43b4804c860f32fc04042efa18e18441a742ed8a4a1e3a173c02b184d0b8e1708d9701d10b86296878885bf30ec1468eaf1da2) (ReplayFast.packedGroup 6 0x1ae40008041005e05045308b7b17f22e945f08bb716c616cc274898f144628845128c6513ee026432f8b2d05e61fbc43f8beb0de2305c7d08da51302164c190817081332fe44c78a2513ee288c6328a2117c22984268823d180a2fac3788d03182e36944c0831f064221b443c897711e208c417586d4808305cc08e84d10d7200040a08a6116f62fe45d28be1176e16cc27481ef169202645118a21144a28a463289f7110e30145f586f11a0e340c60b8da5096208a405782bb02fa20bc29b839501da0c74301886f11da08c41798205008102be5a48b7b00020d8c1b39017161e2cb402480af140e10143c7417d94c22edc6328beb16f62d243788da517f2340c1148d070962270c3d48d37122e00045d2877309a21ae415d83d110223de4575823b05ca0bcc596810b070e0124057817d04d5042e5d28bb70b66042a1e8ca6118ca2edc5f586f11b4a0aec60b8d030f5216cc29b84bb072a105c18e886f11da08c4179849081db2edc34e882f144634dc48b8987174a2c3c824854f018e35fc0769071004d0aee20a82eb1e761ea411d4099969200045d285b317c22fe45bd8a6102e604746028beb0de20f441b18367202e2c3c596860300923a2404c85570d4a36942618e8f0026274c2e489731b6d026608e817321160d8c30180491d120aec80b8c050cca134435c800107a627346838d03096208a4057840501321ab498243d3a0f2422c3b98ceb09f620441e942bb8cca0aec281913e87a70d8c03c889b15d623c44bb805907a603242c9833d03fa08041188d0318ca27d43f782e5086a09ac42b82370a071a241a6801289f71f1c25d43d197d61bc42d983d10d4a130c56a43d18ee629845f585031022134435c88390a1624fc4e689f31a0613ec20a82eb200e3cec1e8823a89f7204483c908b1136143442b840d231a143c4e4891d09f5143e44d89770de2199426886b915d601640ab859300d21fbc2d185250aaa0bcc23f8c9303ce1c52286c89b102221342d68f79191e3cd2285c6f120f2422c6458ceb0f523de457582eb047627d46328c170f4e197462087c2847721fc11d45038de241e484585b30f8e335444d86830976273460b811b1296244c27dcf790b5912ee47c89690d061bc42d9853713022cf408d848711ae14f428c41ef89d200040a08ba517c22fe41c9817307da080c25d8a23144231944bf8c0517d6340c5db869d105e16cc12581ef182e0c94530832301624b6c42444eb93ca23e405889690a7513a60a0902489a714942aa44cf83de08c225dc203105e214c206918d25d112463f7887f1b010ba618d8c9282e700940a0cc0510350476000811d02e62dec600814105d22eda238c3ed1a2e3cac5e042e997f22fac3e08b910e822e942d98039097a07ec0ee802f219e2d8c1de82e9113e1dc4209898f0d4e08f47168a231442319449592eb0e620e841628c92828305cc5f08001174a47543a88bf918022e445bd811d176e16cc0a0840d08262d8c8c6867b1a2e2d245f587c10de2272c86489cd109a0fc64e08c8b130216e462d4141800205cc5d28b91176e16cc5f091d517f2300453086b910722fac3e0907f139627343d487a7191636bc0a085d482e705cc5b48dc516f10fbe0a3806885171abc009417385161d2c6e2881b103e1cd40b9875286870514318423b84761fba017c831005d0ac62da8f5c85170474000828b0e9636648674295843a1dc2145c81f06e60dd41b48b2b161a2d1c1f685e90cf22122133c2951bc107ee160866503ba0b1c2929172803f007c3ea41dd8cca21220b9c36919522cda08ec06d0049042e8708b0e80db491440d40158aee06aa000c001002a01b40b98d5d1bb621a2036c28b180200545ea806d16922dec00081731aba21a40858b6306320efc4188413023a3d3c510892b074209d43c7878b18761fc48ec8719094a14ba08ec06d05162dec0858015000205cc6ae88690cd621245f58e2904ce12746008b63082620c45a483bf17222f545db84bd1ea233fc8878b0f144203ac4958eff253e1d9449a812b1a8e037c05d410b802a0a2c5ea8c0102e6042c346882f000235744348beb172201b45db84bd20de020c69b840d1446112408e896103b905b6095816c83bb1eec1f7917307e2343c74d87650c55046e18d81dc806f0c642e18a7912024a6c4494001800201b4923400180da0a2c5a48b7b006e2d8c1df841310620c6400a8bd517c200041488bb71dfe056478f8a21161e24ac94f812b023618043358343022218c429586b50232068c47041758256098a01bc06d006e491a08ec855081a124a01bc01505162f545f0806d16922dec5308001176e0a440b9810b105e18d42dd811d144628845148d370c1e25fc4438beb0de203dc01b8175161e2a0c75c8e83082a2cf207bc9f90c7219fc41f861d051a03da08ec01513f221a4085882f00da21544b0840d092646348b983f1107e3c9408e8bc482e70a2c012411d893e16940f184910bd5042e33589f910d221241ce9172800301b4923810b000201b41458b7b16922edc5f08b630632104c08dcd65217d042e036810b0cd600040fd801500da210442481730802387415882b708e217ac2f1860b023604743c587f104e63bfc16e8b62800301b400084bb248e19fc3358015105e0a2c5c88bb717aa16ec8c68beb081a34ea25dc06d0217))))) (q (q (q (ReplayFast.packedGroup 6 0x289c4c3897f136e17440be881a82f31a342238b7502f2207a0b0c0a700462dc45e7881f03f600fc5478b22827720bc224412d814e002c0118001173e206c3a38745163a2e0429882dc823b16d4657863b188d00be053800b004600bc5fb8b77023a4a0c3588b5f24fe1f8c0b08b45103e349c1b98b28805f047401786f9101a029c00587e300462fbc5ba8b5d053608c40b08ee716850476011820305b900be01780a70016008c08e8d2705b9047617a881e805f008c16e80a7023a008c01788bb16da2dd42d9919b16d204ec8bd881a805f029c08e8203105a002c01180010462288c40d881f06e604b40178d271e2100be1b18d37130e00bc4a68a8d10920a948a88310854b386c61b84ef0c2104b690f8745025a04ec2b3916a846311b42324203814e2a3c68b866f030e0776006881e823b00045b58023014e02b65cf82dd03f638c458e8cc71701029e01180030c4a0ec4056882f023a002c3f180230002029c5e68b9d17ba18ec40f881b037316d40bc8a231442289c4c3897f136e17440bec61b0d7a11ac28884d9114d029e0538d9b17cd029e000800b023a02b441784e71b7e16d43f186f301f618ec40f8da906d205e45118a21144e153c4c3894d12fe26dc2e982b10c361af405385110b2a032c458897c82f318ec2da882f10a221543c881590f9a10dc4fd86bf119626d44d98987021325fc2e98e510fcd02b61d88e19023a008c00084e71b7e49bc40f881b02fa0d8c1b4873522ca15d492481790e7229445ee8b07105a076c5d785e91446289c2d987ed0a6a19bc4c38d37129a26dc68b83c7015a35445ad84c1063e18bc43681090ba905e6005802300022f9c584882d0bd201245d8866f0b4a345c424829b13b2280451184b11a6e13fc6f8840507fe03ac30881791cd5047607d869300462ebc6cd921e81f7008c93740af9b362f3a005c023000211d443480af17aa2fe45d2823117d606e44208639023a002c417868d10a23ca407d8bb6823b04740118869037221044218181005a02bc00092a1040610020e1c66f038506e60578beb17c21bc4602823100022e945fc802317aa2dec530811d10d211d45db82910b661cdc56a802f0982130c5a4908f1a4a2d8c1528a25144e28a44fb89b7110e07745fc8be100022e945308b7b104a319468182291a6e3bf40758b491e662e4439b82bb161e06e41b1901706c22cb474780490a56281c3c741b9904a16cc4c38dbb0f52319437882eb03721b1c4ed42eb85e21f0c22187ef0d76310215dcfa7135d0a9683c913f15d508c60578bf9204611d2101c2b71ab1077e3c5878914264a9439041dd882e1054575417b9992292208ec0af004903ee3828841195618e42c78b48815f303c0118141015e206c922873f0eb2207c593813b007d02be0118be91036207c0fd91ef007e04ec595409597a601066058bce805f210c420866f18b9008e000802301f62dec6008ba502f602545f080411a562d245b18319082600bc5f586f110b62edc1ca85b31446328c4388991165a0474057417b81f6009207ec739160d03ee01180fb02f6025642d8095148103ee00081df1752008c42d8203148216d48b68b6724fe2fdc5bf81dd087603ec5a683bf17de1be453f894b1662244c410876509e61d1407e8b948407077c0118be517de34ac21d91f083df0c7401385b90e29077e011885b03de29040ee881b103e3b5c39a8ded08f603f40ef41fb86e629fa0f7c02302f707bc5b98b750e7234ac0bd882083df05f40eecd2b004506ce5d78739176105f640f83ab095105ce290855482e31abc522411d905e1a740fa885917221eec2d4876910010256695885b22da210c42080951c52047433d409590b6210404a8842826b44a45a0411d856e30ec3c789eb0a5d03f62d484df0092180c15340d1829a1abc31840af8cca3312020d16d0047010408e8001015e0d8c07e8171026a2dec6008bf9174a2d8c5f5802f08261f044298a23144a28a448b89f7110e05cc9508b490ece008c6a3871b0e322c3c10d84970c0601248cb8e7b01a204920b9c36304b204ec39a8b2d06e20bcc58787ef104e161433c84a110921c847c28555077a0d1429184411cf606cc32d4135823a010407e80af02e204d41b1813b001a209c33c85a309423e142aa8e350a4639ec1b089a9106905c601281350276003441384a106ba206a09dc767222503f60578041023a03f40b98471011e3b5480b8b4881fb0094057804101fa04d623d81018342206a07ec36307da2a3c1a48347001a037444c821702761cb407e8202815f010408e8001103e2dec6008bf9174a2edc2d980af16c6104c0128beb0f82263c5118a21144a28a448b89f7110e05c40be8b49077e0c640808e1319463d6c152813510d505f63e0877316c6104c5308705107209646638735165a0bcc79d887f21a231d20b8cb630cca077407683bd18ba2d240b892a0815f000440f8ba5176e16cc5fc8c0116f629840208705023a134435c883906ca1dcc0fd817308e21a745f58b2d032e2d2405787c1257a0bcc5118a2113e2245c632897f0a82305c0be85930aae15643ef8a2d02563f6a0bec97912f6266408d8ae70f6d05ce3b38e371d9d05c670987671e3503b62d184a109a502be895878b0cf629bc8c28848813320bc35085610c3501060208c011bee2ff2020c11d09a2) (q (ReplayFast.packedGroup 6 0x112c1a64203949e1af435f8d8500b224ca0a9c07f028208fc335900d0046054c10187531dfe4b8a11fc23f168e01fc0a0881b1c422cac05b9244847f09ac03f814100460a0477f8289047e00041f382b502c2074c509920d0e42128434042898ea6206a140c07f028201b405bc00108221d9c0248d470e3202dc24b8e7a84d709ac5a38281021a207a140c26b02823e6488f426b840609ac784808e84d7050413584a306ba2072135c7531039080e0a0881b1f3249120b2c165126504665f49193249e33bc5f8407f80fe2c340a080010232024c5b041199b1601fe0a08023000201fc101809322760a841be80e7042e087c1358485022218c42bc81190d664ae491c426b800201fc101913b01ce28240a082a1043e085c05e837d0126008c417825904d61a34140881b10a21d645118b1d130e3c82140c7bf1e122ca2135cb0520262c8a12cc00107ee21248a18cad0a9a1a02120c001141205840a6920d090a18a41428289002603a42648e9c847f3c2458b42039036302c7c681a083770294000838304061d9c38d821b090a06ea101c0010c2a0134101884904631214338866f1b424a942538789260a3d7c2c0910b06b1080e0008c9b07f2115417685251572431c135407f828203cc03f881e837706ec42441fb80023e6418a417d8cbe206a0bcc00107ee0a020b0c001083e436a096c0eb138d01060118040823b0dbc58540fb95fe0dbc59c40f58002107c1f3849281b716d431d8f7a81970d34318814d0025029605280010ce219bc03480ad851a0b7a052d0f1000101ce2f38f970c21016e733808e805f3714605881f1716014403f402d967216cc59d4023941a000200fc5b51d2d0046645810918822b82005cf471e022602001cd1508d218ba000c0010046002c0018011003e02945bd8bd5174a18ec600882f0d1a016c5f0802f105e1a347a7802d16c500be2da8a231442261c4bf85d10c3611fc28387190eca22ba016c85110aa1eec206802d005d016e2da8c01105e2d245ea8a610ee61f8c065805b16c63d3c18c8a211aca260202dc63b105e1a341c9805b1442289c056807280b70e4c31d85b5105e1a343c8908910aa01cc49f89b3149e1afc35e87070872361402d82b113063dec21b8bbe80e7322c6208072819718ec2da882f0d1a31244c189891916321462589b30f22422452786bf1e8627b40df86f10e76081c62d40a5803e036a039cc8b0b6a1744243853715c20422017c02b00e500b60f98e9b0eca077a00fc003014a00b40088001003e2e942da8c01105e008c5ea863b0d1a2dec005802f16c609647a78e071442141c87940a5803e2f840088001003e2e942da8c01105e008c5ea863b0d1a2dec19280030ee600bc5b18f4f1c9a288c5108a270a9e261c4bf89b70ba617446dd87e70c3612cc24380a50ab2145c06588b112dd00be0088001003e2e942da802317aa18ec600868d07da3dec4c189b10ba612cc05e8ec7161d007e005801f103e08fc17a401f8006007c40d881f0e6a0de45b982590e32090468b8553030d007e40f83730022000c3b9800b0fc6008c000802f003e2c8c69380fa803f16d4417868d0c76007c2098f4f1c9a206c08e8a210a7e13644bf861b08d6156428b8c2b0b29007e31d868d0b6a20bc00f8a231442289c4c3897f136e029c2e985d10c361f9c34786bd08d625b4728401f8c761a342da882f0f2232bc844885102fa10dc00f856501e900be58e8d2709cd0046001800b004600040088161005e04b477f817916c504b60b087651a8e433c38d871903e6431c10d8497126a14ac3388145109204b48f381a5827a1ad20bcc0010016000c0088161005e036e01182dc805f00b412c87631c0e149495291db234200ba008c003001600040bc8b7b18022e945f0816116c620c4209801116920c6406d8beb0eb61bc468840db82f2008c148401182f2002c001816116c62f846008b7b0fc6008c0008beb0de20a440d2853508261d6c51389b714462fac4188ba517aa29845db83950b66280469d8fab06420c7c260801112fa16544ed86c303821d6c5118d3717d620c45d28bd514c22edc1ca85b3140217d4190831f01b506960bc8c010016000c0b08b6300462dec209875b144e26dc62e91db0c7219c42598069161e0e041a38af10a5a431a0bcc3b1034a0eac0d2800b0006207c1b983751b362c9458385e90cde149423781788373366c5ad41a580460b74005800302c2207c1b98375164e2c242f480670a4a206c39a92490092115c8a141798cde070c8ed416185c60584337839c82c33f6c8b983b5077210ac146801300d214ac33881a4825b070c318802f8ce201a2001c023005e000a056c9b70d1d029e3268f1c805f029c011802f1036207c39a803f19520bd2017c12d24fe00bc00580a70fc6008c00080ad0b6a0584346863b1036207c01f817916ee0f045ba8a2319de1d1c4c38e090ad22c620bcc7350e0a0dcc0bc8ca9165105e631d868d0371058601180a716e2206c40f8735007e0dcc6548b22815b02b45b5412d814e008c096881f007e2a3c17a412d872600bc00580a70e0a1f8c011812d0b6a058431d817916ee2f9c0be8a23130e174440f81fb08fe00fc61b8b2882fb18ec346882f195e26ac3c888cb021226cc35f8437103d04262da8c8b021105e631d868d0b6a20bc0bc8a231442) (ReplayFast.packedGroup 6 0x6c978404797d600043f186b914c22ffc6008c8900361cec378810520b606744a5809312be273432b89bf0f6203046408c5b04020582013c73b0de22e9402380271801011e40b832906563252013c0010e761bc45d28817020a2734640895f06322d8c5ff8a610fc6009c3aa85d5192a2cb401287b10f5e261c0fe824916f6107c8df80a4804f000418e831b102e1cec3788ba517fe298435c80c90662387c32b87b102c1005607a8beb174a2d245f08c0101560054644800106c62e945a48bff008e1ec401340478de21cf459680470e1a024a023c01b017a031c58786030092445409284b1176e03ac93c40278002006c5ff8ba50de2252c4c180471226283c4df8981139a23cc2688b490fc6009c04985d30c7206240a58fae8313172c587804586d607aa013c0010de22ffc53080c9018e030419a88ef0e2a222c48489210b9e009c0228efb06f6437c11582f904a900560008beb174a2ffc40b831906562d8c0c487b10002006c5f5873d165a30042d48bff14c200943d7870d146617545bd8bb71306261c7d58367190a28540f88b0f11123bec42a8603222a02cc17186390d1200520c4c00106560ca418e831b102e1bc45d28bff192a070c000801b102e0cac0d08bfe8157000407a8be117fe1ec40c480f517c22e940558beb0e7a2e945a4800100362ffc0e98c0109a22fac3788a61176e0e542d98fab144626044a588bf132227344c18ddf008e23bc010824911f22dec3e9908910a61a241658add0e662c3c2f8824e8313000407a8be117fe1ec407a8b4917d62f845d280ab0e7a1cd4000801b14c22ffc5f08ba50312205c6008beb176e3eac0f7418980360c6c40b805918e619640648189037507be000831d0636205c5968c0117c22e945ff8a61004e07ac5bd81ef0baa261c50a82490cae3bea0f7c001176e205c60085a9174a2ffc53080bd018e2c3c3018049222a02cc1c381250a0a12c426480eb095a17dc29a8d37049107ae5198b2c81572d240558be083a7006c1ee865901923b4a0e1c7b1004d06261ee86590312174a0ddcd0b1501068663986591add06761ee8659019213720c4c98d123a43d2055c00100362edc2d98c0117d61bc45ff8a611f5602ac4c889cd1442377c0bc889b03120e5450a87b118e62b4a0c4c5b30de2298418d831d13ca00142fb874f090e2a4c10289c51afd05e600d87d31b5902ae00d89c11916284405589810f6231cc0f7416180ba223c4be886d0b2e120c25b84da81ef0b8c8e340f5823a03cc07a8bdb01ee48b207ac0f5023904d60009218820b006c1f840f581e603d407bc81f08f6043456e911500d631e48df40f581e6206c39c8f8c81e704d440d40a590c20c341c180d304da4b1411b81052495024e00d905c80ff071c296822e80470f9403f401b803600060008a0d0045013e0f5846080833b4400981d108bd008e02080230aba0002011c04f0002010475a80230311013e000804f008301040128041014a300404980010542087c10b913b017a0df41fb8bd5109203cc31c8485174a09642da80db257d0296020802500822d2401180a525420104600882f05222edc049870517aa298400083e7083e28248c68849005604ac31c867f0f7609fc5d288e9089102960208023014a4a82049c0411802024c0118001054235540b08b63106244ec5f0865f17f22fac3e08bb70de202f400083f717aa008c596869310a2288c4c38d3718ca437c7d08c171b4a03d49008179161e203c82440f5974a39a46d3409380822edc0208be117f238540208be10082008c9508c0117aa2fe45f580a50e6e03d45d24023812636640118001061a000442e80f71936415c42040f79f62000205bd0030f11024e0118001009f013c012402380823004020802500822fac01180011fc203dc020829117aa2e943828bb717f2024c5a480b7105e18ec95e80390b1d02de0008fe1016e06ea07bc023008207ec0124023808230040208025004601045f0819d01ee19ac0008849193614940e1849f0aaa15cc98240f78082008c5f08bf917d61bc45db85bb105e4af4510897f13022edc2dd800110be0a4407b8b4907ee109207bc00106322d8c1f380f71091008e020802500822edc5d285b317f22fac3e08be10de230145308001033a008c5ea82910e6e2b5405284c116c620c4692885104962d245118a2706420c7c01e8987136e21cc5878dbb0f5231bc4494153905e054a0cec04117d62edc5fc800117220c545d2802317aa0a443c041538d3a3cba08ed2491035046608e8b4481a70744213846280ff3b442304041999600040a0807f008244ec1508827042e034c24d9120808301fc0a08023000208fc0a9838500822f4c0ce8119014a40c405bc0b70461010611f8141004601b4120804103133bfc5998e21162d0106011814100fe08fc0a9804104d6288c6e282811a6e01b4120927f144e26dc4c38001070a03fc382842f08221d9c02482891036302c31981a117ce0c647c1921f176237c42d983c701d612c48cb81d3023e02f42ea847f209e0622144cc0b173d0a060528281016e3bfc3194281814a2d441188efe84d708fc0a0802300da09041358eff16662c5c0868a4a84d7008c0a0823f00da090403f800108221214135835124fe2144605921e84630294118826b8002212464d83f907f6149414e93051ebe))) (q (q (ReplayFast.packedGroup 6 0xc4440f8c0117c200543f182f902962dec5ea8b4914c2171c5f5873d02b6288c5108a29122e284444387b10f5e264c0a8887b0e1e24244568337067e43dc18e8f8882b72fac17c814b16f62f545a48a610522056a0c0c1fb05c6123c48183b500d2060406581110a5a14ac0d2419180420c4440f82f902962dec6008bd516922f845308291176e2fac378815b144628845148c651422221c6d28151179223e420a87d3200e452a0adc7af0f62113c281913f06d214fc0df88f90f76223c0a882af1436161444385b08043207c010844a82a31ec43d7899311dd00860a8881f169200545f08beb004a056c5b1873d165a1cec39a8bb7052230045ea82f914c21ec43d7870f032228845138a1112fe26dc4c9802114c2223c4648b6317221f8c5db829117aa0be4159821f161e18fc101825b026e156a0c8c42f065210340c8823f132619542dd8537141d056e39e8b2d0e762e4439a8bb7052230045ea82f914c20c6400389911442140c194849106d20acc2b18729161e28542fc840f122e203c1008c6082a3207c225881f176e0a446008bd517c200545a48beb02b60e4c21782f914c200940a88a0f190a0ca42068191047e19542dd853682a30be40128a611326093c3d787b107261f8c2e3841f0322288c69b821f0c7e41bc0a8883c83231ebc3d8888f0f360e4c3f1842f0a06124444d83f9047e297c0c8415b85f21e6c0ad420380ea06dc5b786c08323093c346863f0f5e1ec4281849116de064447c89b1040515764da8a230a0612445b788f904070fe4360401b8036080a008c01b0021002e00d800a8213006c084435780360d5a164c01b1e9500de00d803684fb006c164409b803609f2000c001013513ae00d84ea8ab7006c68e455380363a2a2a7c0010d09152e0008a6c8a8700043ab4433800210ca29fc01b0e0d0d7e00d835e842b006c10a40e58002039215ec01b057914ee00d8d848a73006c6e0453780363982299c01b19a914c60008f388a4f006c6ea451380361bda02fc00100bd144600091a28a1f006c2c7450d8036273a285c00125f5141600d8ac28a07006c88444fb8036377a279c01b218513be00d90f889d300048aa444f8036113a26ec0011e29136e00d8a0089b3006c68944d3803638ba25dc01b0f8d12de00d8aa48967006c55944ad80024aea17fc00105fd12a600d9038894f006c93c449b80364baa249c0012411124600d9088891f000438f44858036443a241c0011ecd103e00d840e88e3006c805446f80363f3a236c01b12c10e5600d839488d7006c69d4465800232c2230c01b18e5115e000922088ab00047b4444b800247fa224c01b253d111e0008fde8887000471340b9800202e2141c01b050510ee00d926a887300046ce442d80024aa2212c0012329102600d919c880f006c67e4405800210b2201c01b2219100600d8a4687ff006c6b843fb8036227a1fcc01b204d0fde00d87e687e3006c7d543ed8036380a1f3c01b19b90f4e00d8a4e87a3006c47443c1803625221dfc01b12e10eae00d894c874b006c40c43a38036252a1d0c01b13090e7e00d8cfe8703006c68c4379800229921b4c01b10a10d7600d885286a30004432434d8036187219ac01b0c350cc600d8622865f006c1d1432d80022fd2194c01b10a90c5600088628623000443342f980022ffa178c00116f90bae0008b4a85bf000458842db80022e9a16cc00117f50b460008bec857700045eb42b18002300a152c00117250a860008bb8853b0004204429b80360e92144c01b07410a0600d878484d7000420142598002101a12ac00117c508c60008b2e832700045b2419180361a346428855128a1ebc3d8863f00ba093c4b788f9032208c47304151803621ec46788930d1a1bc40c989b3139a28847e8817910aa2dbc0a888f88327006c4a986f11382064c7a38981091e49342e1419392fe33ac4e08193065e0cb429c90b482b7000400d86f116922ffc5308b63000e27345108fd102f23d0403c88f9120a006c1e583190f62093c4c98655141e3b4c689892902b62312127c7b11795092e33082490196149473b42498cc2071a0e1c86103850906171823f05b6044211fc1fb05c645dc1da42318036170431f85170c3d08be00d863f1cc108ae3448358843f0b8c62c81fb8cd20e720f7c4c1023507ae9628ac08387492c66785a71ced06ee00d87b10e721bc47e887af156e24e483541a190c22a6404b9176833b2184962880110061684057418995ba172c1cf914d25720c2c67441838f1629cc40182d1061d05ae0c186d30c6105a66f08012824b05a40b5833e8047075c011410581aa17b207ac861070a07642ff91ed04223a2400940af860a004a055c2d917c1024e00d8c24802b000494e80ab01262fac00a8c01085e2e945a48be10002006c3788bff17aa193c5308291176e16cc5388fab1a022154844888d126d02ae000809316f600542198024814b000400d8c0117aa2ffc14886cf176d024e08e84e70002207c00a809317c6481c5e68b41008e2f6c5f2801b175e2f34528920b103623a442887290e4a4672049c0270b9a207c00a80f3007e043405780471b36006c327830d0ed22ec490f85b30e1226cc510827c808f006c327832b064e33cc70440278002366c5f6401581ea2f845f586f1174a2d2400a8b9125261cec01380471912) (ReplayFast.packedGroup 6 0x88411bcb7b045710cc0124221974a2d2401b8221010e2fac001c30d17aa0be43278a610eca1c145db82910b66089c5118a2707a2261c69b89b706360c7452980a70005089e1c9842f040a026c11789b084432f5417c864f169200dc3b28b631e36307a01ac7e30ee62b1c2a085450d7a174434485b50069082e16d800716a5081e64586451af60182102c41f02d20b8c3dd8c5906d21494115416985c6098c3c58789053e0b84149852b07ca05a201ac2e306b214ac01a41a3806e207c5a48beb03463bfc5b18205062200945db8b7b17aa2d2417c8ddb16ae2e443eb87d9097a3a3c13082e304c60602102c81f006e2d240d18eff16c62fac5ea8c01176e0a44043816f965a05bc6ed8a23172234dc632906f0e923f5c12087bb0cda0a7a0b7c36902de0ca20d1c0b70622050e0128f99028502de600808b016d06864c98aee816f0c343b28beb17aa0be45b1800714422edc89b8e0f17e61eec4028f99016d060e336806882df11b420687bb225600ac1108d0f07ca0ed20a1c7650e321c6c1568d4723b2129410d92c500d2036409e40cd85a2115c0ed832c81771d946a391d91cf6035405d87190286129449a408b8eca1c646a391d9094a24d40a18c58806f008400a881f006e2f845f5873b17221cf45968a33004a0be40a58b4918022cb42fe808b16c62fac37881ed176e16ec34e81eb0166068a045c7e305f229841e581a114662dea01bc81f0896207c600803714c20be45f08b4916f6052c3f181a106ca2edc5f586f116c6008400a85c703da1a742dd808b03d6060c596820509e61ec43d7816f0c96093c44989ab1156288c514891718ca0eac4438db91b4a0c7406689a511f1060e40f8bb7002a008453082f917c22d245bd814b0fc606845b1836503da16ec34e8beb0de208f411b818283d72d8c60082f90c72453441e8493051a285450787bb0fa21f4c3c683ab190a2514283831d08020ca20c1c23d103e2edc00a802114c20be45f08b4916f6052c3f181a116c60d940f685bb0d3a2fac3788183161e068c5c884bd07da36cc1d083b709de089a0d1c5a903da068c044842b1c7614c42f68495093e14bc7068149829202ea0d1c7690b524b146cb880506120a1a0c1c0150042207c53082f917c22d245bd814b0fc606845b183650166058600a8161085603e40e79187091e06a401587f70dcd058696281eb00261e240b08f971e9905868958822816716a43b48049016616647658d8c8117207c5db80150042298417c8be11692300401b8b7b02961f8c0d08b6306ca07b42dd869d17d61bc435c81ff165a08143d887af02de18e404585ff0bfa05820b7c83d09b22854507831b063a245c37f894509660cfa045c81f17c200dc5a482f916f600540108a611802052c3f181a116c62fac378836503fe2cb40f686b9011605842d4909b0c2e1bbc0b781a31fb64b14750408b802a07b4045876f04164b140c1408b8b52426c37781cf258a1834403808b0af2490c18741ff976e07b42dd8c010d3a2fac17c814b16f62d2411e820703fe08de2ff85fd07e22c3c5c884ef097a36cc1db83a1044f1f4c17442078c724534249828d096907fe11e8bb703da16ec34e8beb16f62d240ff8b0f040e2e4425e83ed1b6613bc1db83a101060b3c17442078b521da484d86ef03464b1440041ff83fe082c0f58206841710ac07c81cf230e1ba40d4848e840f4b1400985a11a121b920ffc5a9222a426c2be80b283db19840dfc0d105c608e46a541a18632001c209893f14421d6c7e5835d155e024c2b582c3040a081c4834191883e076404b8385226905865db8b91097a16ec34e82050de20be45308b0f008636cc51d83a11232096c3e8895d063641a43d887af02c105e604587d7199d006600a81a10cc20344186841f070611740bc87f3003209b20bcc0d1046e08d40098d3f041603a20adc30d07064ae48de826d06c2117406980198032089a01bc81f006e0092027c41f076500de40f8c010896207c5f08beb0de21dcc5db802116920be400a87b10f5e056c34e85bb006e05e40df8b2d040a013c1df84d912ea0ef472f834c809f2cb41028bb70b761a7417c8a6106360c7420f804f0322046c44983dd0aa6285450789170dfe25142598db8809f21848a6830b07c6013a0dfc81f176e16ec5f086f100420c345198b911b661eec0d2c41f038505e65db85bb0d3a0be43d787b117d61bc453086391076192c127889311da05e459682050322046c6ee83a483232cb45f58861176e298423384c103222e4454386f5074e26fc51d8b0e832321842fe909b0b5207fc97c85cb155a075c962804b002e0bea0bccbb70b761a74378823d14662e441db84bd1b660b3426783a0806f16ec34e86f116920be45308b63006e0c64692864b217e1f4449c415b903e0be45f087af0f621bc401086b9169200542e3866104822d8c18c8007139a28846d2817903222cb41028a430052307c489875b02b60e8c2f7872e8323207c5f082f916920054010866104822d8c00389cd144205e43788da512be1ebc3d886b90b8e0c345198b91139612f43dd872f249616140ad8713183d056e17c8b4916c60f2c18c8a61122a3a140af891312520e8c8bc84490b7a16fc0f6841b000900de5a482f914c22d8c96c8319183e28545078201075624a42e080368043207c22581910042)) (q (ReplayFast.packedGroup 6 0x3402051cb55226e2d7a011c023000e2d6497f8b5f24a2011c677409b821a01ac11a8765061a3bcc024841106de02ec3f1809b05622fbc5ec8ba909ba2eec7be80a301b2068c1ea899113663dfc1e383fd01d612c42c280b509fd028e5dd82b1046a2ae45b380a3000e340440d83d513221c9c1e3409b821a1d941868ef3009201ac208836f01761c140bf837908ae0a8415d82d105b6120c04d839301b218ec1028a2307a2205415e409b85b60de411a830d1572064c05183190c76206c1e8908b01361c9465189b282ff1dcc268836f021a02ec3b28705061a0db43f1817f14aa2f3c5d88b9f243e011c327881b07a21d7c707809b0922275c4d889e9096e1f520bfc10d0eca10bc3f1817f072638e406c8645034626445108205159a04ec1dd8bad0fa6066449b41a3991605ec0d740d981b21c620bfc10d00d608d43b2830d1de601242088ab9103605fc18c800713662884051813b030a0eec3928729175a2e6c4278408830b0f5431f809a81470bb486380690a5a39ec051417f821a1d943828a3d16aa2d6497f8b53088e011c1e886951366026a05dc42f0176376c05f92af02cb022c40d855f03a6001c4c889b314423d040ba8bb11716487c5f38e0f09221f3434188b71fe6135c83b81650d8505d63a28b83226e2e3205fcddb01761d94186871923b21c6c03d84a51cf6035410d893515920a5c09e92c51aae00d2050c011021a0dbc01f8015023a010c9168b0881170b4471882a480871da415940378eca05ac1384035a58a201200dc007144226cc53e83f90035008e1058b388023008c01a803702fe207c17c8b4918022fac0088b7b029600945db869d0b76010c5d2864522fa44c43dd8a0f0f122514283833480872dec17c8b4918022edc2dd869d02960e4c6ed8b91097a010c0458b0f21c60fc404189911a6e1054675897f1446456c8458df30801022e215808905f2052c2ff81cf01f2461c06f848f00563a543dd806909263abc31c8f170a5d010e5db8ddb172212f42dd869d183a0e4c11092c5002645346cb87890aae141c2948579014202fc87180830fa626444bf84008023207c5f58c011692298417c817f0726008c01a8037176e1a742dd8043174a19140458b91097a34544408c4313222654063848112fe274458783350346141c5968749205e126c5f98011030a2332045c2f9174a19146008bb70d3a21845a4876301162c3c6bd8025130606744a28a3303a20fdc09581748117218456e81d90346022c0d4802502eb108c3b1826304f21c8c25084970571022e3b181de8087008c40f8bb70b76300434e8beb02fe00d435c80370fc6376c5c884bd03862c3c8718991132a25fc441896313a2022c0c281f708462cb43a48043205e40f40fc8bf308fe138c390833102ea18aa045cddb172230045f58bb70386438c4ca8963161e12f40458b2d0e9240bc81e8bf308fe107c0d6872109ca18aa116c7630b52180c048911500920e1c2bf90b7239e01a40ea824684434b1489541f99536010c1168fc30e61070e4308190835f322c6f48fe8835b4b140098ed1060a070a0bfc023103e0be45a48c0116c6001c5108237103e2d8c17c8b49000e26445f58c010442008c01a817f03f22e420bfc1d110c22d8c17c8b4907960c6404480371bb62e945db864513162c3c2e58add012200040d681af070a196c22f817f0539088640f822116c508de5bd841314c62eda110c037006a008c5a4822117220be4003899117d607e4600422197d6300435c87631bb62e9404981df833a00920e9cb5d0e8a2d420d1c861055245dc54c4023806a008c40f8171804a05a617182c1183a3a3c009890305a6034206cc4a1092e45dc62c804f028e0a3c07440ad9fb6004c35781cf01f2122a048c5a90121021e1608ed102d24b140688663015a0b4a011cfbf004600d435c881f16922fac5d28b6301260364043416b90c21d94186816a81b300dc5a480d910c20be40038a2102e20d743dd8e4703bd05c64308029165a1d94186838302d7034c0ce409385f2001c510893f07960c645308b7b03a62a24209898f012610fc1f387d311b90366043803190c21d8c2d4819d0e36074435784271d520b4c3754023806a008c40f8c01006207b4012403185f2052c5bd80371bb62e445f58b4914c2198435c8b6304d60c642098007155e0c0449f895f144207f405e8fcb0126263c2f382c30a0a29a42ff84bd01b23ff401840f58e8e1d1458d40d98eca198438c807b23b2129449a80d9028a05ac2f34023806a198401b8ddb10c2008c40f8b6305f22d246008beb17222edc00384bd12be27340d18b2d0e922b645f98239044200c65968ddb17221984587903d08fe17ac3909035142605c431840238cc209040188ddb150e218411b866101a2004c182802301ea107c430823f0b4e129415189e30bd508fe8bb8069050a457211bc6610d5a071c28e82aa844317fc82c8f170bce1abc65380d480630c34154886122ee00c20d1c30d0eca0aa43308ddb0706068c0ec81d704f5068e43082112572118a052c0a5174900d601b81a304423bfc40f8b49180208dc5d2808717aa0be43278b6314c21c1411f8a231442289c4c38a1124f626dc41e83bd07b600d211fcb6317aa0be43278beb040b140c21782050b6a1a3429b8329092226c449b83f90d7d08860d1881f1802) (ReplayFast.packedGroup 6 0x2a1c01f8beb172230040128ba50b6612f40088363001221840ec91ed011e2d24021899114420f1c2fb81f50d1203ac043865b16c639bc014835d0f761e242958013257206c2021ca6105f21f8c0038207010e2d8a01fc86103b247b42ff80971d1204a400980df0b424a5417d403180220d8c001803f004600943b186030b96376c0ec819d006203e4000812303e612fa01fc003001221840118bb718022d2417c801106c600545f085ff03222d8c00389cd00862e44543876f07523a240ce4023800600441b18023169a2d0c59d805500b637b4186886100e205ac154876502323b7401f809120a61034231845d03ae0a7451985da812300441b18ded00b605ac08c8a2318ca23d45198b3680ab008c5a180030022015476a8071045a480a038c02301e501ae2ff80910ed2166433b80b280ab008c5a180030022002464f808e808721840c44023800600441b7810d08f600245848b1300220dbc086847b00122c04430830d06c6008c0b582a902321f2401f854b139a23d45198afc807f107c565402380220dbc086847b0012006e6cd8b068013218418691bf03b24ae475685a10eca00542ff92952495000e008802305f22d246008beb17aa2edc1488009161e0dac1b38b2d16f6006c05b8ba5018e193c6d3888513062d8c6428003226e2fca00dcb4900220d9c5bd836b165a2fac53082f9002a2f84378801b0e7612f41cd8d4f07da1f4c0168a11000e05445b188f9043e06dc52f402d9322273451085f91a0a234c194401b97c20d9c5bd8a6105f2006c5b1802d0049006e3788319000e0f2c2078a2106520e044ab8563142a245c1d585bf10de080419e80c3049d00260118b4905f2004401f8009202e2dec0a58311165a050c0524009807e008c1488bb717aa2fac6008b4905f200440048b910036023c77f874900862fcc53484ca80872d8c17c816f174a193c68a8c6d0409006e5f58025097a10bc07f8bd505f202fc5d285b30c9e220400184db07e20ccc0648b63083610644998526801300fc011829117aa2fac6008b4905f2004400d8eff16c6376c5d2864f00862fcc5348009064e3762021c64f0ec61f8c06c82050346288200dc4d1085e1c1407f829117aa300417c87e3047a3e64035837b174a08a4492864f133e1d849098bf300062d8c1e5801b0fa6124a01fc0ff00460a445db8bd517d630045a48a6105f2004400a8be10b8e1bc401f8b910e7612f43d7839b0592353c3dd87d30086015480b8b7b02962cb413084e106be2d8c56080711446245c69b8c650f6235cc682887b111e205c2df8a9103ce22b45e34071865211b4206818080ab12f45ea8c0105f20044217837b047a3bfc5b1821f14be062c0414043923e248444d8151142a283c69b8c850bf20654194403f97c200541488bb717aa30045a48a6105f200442688601007e405c5bd8b2d0c5a01542708b631c4a010c5108a11006618e431f80ca80871bc400887e3089e44fc194838108da23e4341840d086e06040a8863f0b7628545078a19075625144db811b066a1b04284853a807f13445f0801517aa30045a48a6105f200440218eff16c6142c016c42f0de21f8c10f863f0b7608bc3d787b1141e264c0a8883d0aba0c9c1d5402380462d0c901801100462d0c0388b4d1b362d0402d87651bb62cec59f8f8f05d628e401f842f005a181c07d864f103624343e58d371c1e1ca42f94071a4062d346cd8b41167e004401f842f1bb6134459d8f8f05d628e400883630fc600b459c83f10c9e206c4868747130e34dc58a8a531b4e17d42f98469114e02f40758729208e101a011c011007e0dbc050802316022c145898b09203e1a4c008810d06de28c416f876500e2046489b8a23144234dc50889930f461e84449809b182616cc07d409b99de07bc2f9407189a21a4c008836f14620b7c08687650e0a0c3421787e31bb603ec2d980470c9e0f442488227003611e2011c0a10e0a0044086836f007e1f8c05d802301364abc086836f085e059420f8e3900e2028c22b82a105a20a9419684832335028e023864f014629545d88b8b243e2f9c40d858d07a2135470787750811028e0518a2102ea206a051c64f191628444ee81a3014605ec41e82750666369c2e985d917662e0c77c88130b6e12240d082810e8a0b24751409b80220d8c01f810d0142008c1b780bb0c0a026c3b2830d083e3cb496280f9039a4734093825f0e35026e0508023002200fc1b7810d01761d948674023802200fc1b7810d014202ec04d802305622fbc5ec8ba909ba3df45fb80470df20eac1d18a15130620f419985d28047004401f80a101360434035822909a20dbc05d87050046115c15082bb05a20b6c0668455065a120c5118a270df233bc4c38c65136e1ccc18d832b063a029c260862f0ba9008e008810d0c5a00fc03582350142104404d829904520124268836f01761d9418687e30046107c71c80b5034626cc51081851e0e04ea05ac3b31a7e45dc0a6823301d1028e5088e731079008e050870500220dbc01f842f0fc6008c52a8bcf17622e7c90f8b5d0172011c1e884910035008e008836f007e10bc3f18023139a28840518a4d175a2d645e88bc317360fc437c905304d2283c23087a30f4224e2051c5030146053c7a0868312b202d434991370972006a05acbb3172e1be467181db098a)))) (q (q (ReplayFast.packedGroup 6 0x65c7cc8b908053000c004836921161a243308115038e18c42b791eb0dc9002e2e3800916f62d2417c86b9000628446758033243618e40058553024a0b0401f81fd01a237e44718fda80170be40018bf900122dec5a48a110f5600cc67587ad0f82052c530891511261a742dd92bd144634dc6328c1702360ce47f7800a802b000c0808009071d004600184750022112c17c800902962dec052800317f22fac3e08bd505f200240a58b7b169200541b38b0f1f4a37640178021972200667228bb6802b2fac0018bf90f822f5417c800902962dec5db82911c8a383c6ec8b91144e28a401789b7110e299c587401185ba0026018801917d6008400a800317f22d2417c8c01006e2c3c0048b2d176e00a45d285b3008a2e4401c805116c6004490d40518e820fc43e08319000e11bc4c889cd14421bec37e8e432096203a022c019006e2c3c5a48021002a00245968029174a2edc5f5800317f230043e080310e0a13440228b63010e01ac037404597d62edc2d983f10f82298417c8319000e22144c88a210cae13ec1ae824d12ae28544a88987072a337c6bf4037800600646008beb00422fe417c81d9006e2e443a08bb7008a4a8402a82b522ee023c90d404580322fac01b8b91176e12f40018bf90e8203fc60087c1004200545a48a6105f210bc11e802906f62e9449089270b66010c1f883fb142a283c3538c65190a01e439882cb06b900de01081d900322fac0018bf918021f0401882f900a24a8415a8bb7006e0ef48bb8ba522fa008400c800300620be4038921a804300645f58bd500062fe417c8c0108961f043d28045174a2edc14880211c1d0116001801917f230043e08bd505f22edc1488e451722006417c8b4918022edc7078a21000e2d8c00a804500123e645964045894600bc022409587c63a4a048c8fd0505016e53d82f88063006417c800301550056001801918022fe45a48beb0f82016c5d28bb700622d8c00a806b8d3a01aa00ac0191692000c5fc8c0100b62e940188b63002a0be490d807b011f198c047401185ae0b4c008808f8a4a0b0416340878032000c221407ba2ee0044146804e80e3198c076406f85ae0b4c076917700d2051c13b803e80632edc5f58a6105f20c6400383cb144200c48258533049a285448b839506721bec37e80c1000901ae17c864518020da42498a21077a25fc8e3812b07ed016e00c800317f22fac00a82f9176e00a40cb921b0032009c600800317f22fac3e0805b172200e40298689083e092a02dc019004e000c2258c01022a1a7400c80030896128c6008bf917d61f04022863923b900de001803680ab4af45118c650f8212f404f812d0e6100a600c8bb7004e000c2258c0117f22fac3e082f91f322e443a080290072198402986890c62051c81a87950bd62fcc25282d700d1014e828804794460da2014c2f90d220b5c02940279802000c5fc8beb0f82112c5a482f925422d8c11e8f99000e2e444e68a210e8212f46948031209614cc6be4021976e0be4327800318022fe45a4802709a214e200ac0210e0a00645ea800318022fe45a48a6105f22fac3e08029165a065c9508bb7052239147078b91144628840138c6514222e947d08c1713261eb43d584a3111e224c548811b13fa2fcc02286390c7e00bc4488015153a18c2022c01909260ef4537804e805f18e48064029803230040018bf917d61f04010870517aa2d2417c8bb7052239147078b91004e3e645d240278c9e143a00cc0190051008e01382548033011400c881f168604340118003005e01143298022808b302c01140438f5a1eac23088ee8047000c5f48b470046043460c403f81a208e400940378bfe07640f482b48047000c5a38019103e0dbc586802300a201b2018c6a708361d6a014c00305b2302c168401980060404001801900de207a00cc0190006207c08681008033000c0808003012a00640148023103e000c23a806d07261c14001842f1f3238e43278047103600c452a8be91762487c1e887e50876100c2488da7126e0ccc1fc85268063193c0018c0b14ba48745da83d11c1e1ca439284088053008c001847501fe00c47cc8029012900c6001806c8053206c0e486330c9e001c7f289911366288450a83d31e8210ec4c3841918822a4c6f88efd18162ed2011c003028100660018542802b1e2c14680110cd2129429285490aa900461f78c588013399c30c8b48800700441b1800300462d240048b0f06d60d9c5968b7b061a218401b800300462d240088009161e0d9c5bd886106d62cb45db8beb18020be45f0802917221cec00a8bf3075240bc4e68019000e11e200acbe100220d8c430830d01a62edc5a482f9258a005400381a516c5005625e873b002a21844c889cd21c6341433082290472056a014cb4900222c3c1b3804516f500260118bb717d630045a480030022002480b8b2d005208b40188025174a2e443b2803f132207d40b490ce807f298417c87e3000e081c0b48b6280631d948ec807b0e36035410d91a68053008c17c8be11c4a008c5f58bb70022000c5a48009202e2cb400a806b172212f45f0873b0de217fc17c814b16f630040148b6303fe07b42dd869d03d60582014c6f10bfe104c18c800709c242fc4e686890d4e1a9433082490e9e3e5c29681e5020900260118bb700220d8c00180090062) (q (ReplayFast.packedGroup 6 0xbc415d842d06ea022c16d82a109b6206c02f8739198e0952045c00305be0e3404540278036009c001801b103e349c40d924908e601261d8837501fa2c22013c81b017a009c50a8a0f1a6e3214008843900522f3c5cf8bb11bce2dd2014c7390e52463a013c0270e7200a2017c0490005006e001801b05a2207c01782df06ee08c46938d9b04a900be00d808b012e000c01e91650269006e01780fb005e006c05792f4802f000c76685fd002e453433983f324da495485792b90426178452b8080802f000c430909b00a2007455680172322498c857409b80060d548c8926d0a9e4ae406e8c3b1aaa0d3a033c0030126028c43083050616019c1698069251e034422980130a3a4b440d5409380063b3443081d923da019c375866305a64644185813880cf1ab4145402f8006349c186802f0037006c97a80c101f5006e0018d270c4a000c00480671a4e03ac217881f24de0f5431f8093095e2434280801f003603cc4c38d3718ca15b4824810702061afc7f489b1173a2e7c64281ba8127000c04280671a4e0f5440d87352492169406780030c7e0c3407292b9100a1eec09d8dd9144e0ef44db8cf91a41019e03380f50126026c07dc09110350226001809f07ea40441a4808901ad03d603392f481b3000c762919124aa01a46aa830b033e30ec06740678006349c075881f06c60364067852500ce0c3417690c7157209b206cc0031a4e033c0018d270a220362079c1b916b901ce00180850cd203b430580730b5d03b600180850cd20c343b4849f0bd6178c076834515ca09b427682350102148423e40ed80060214334849f0bd60c1c290861081d7000c01e811c81d31d8c72540e58b3e1f5c402401b80362c22021ca110085037e43d86aa80d7000c8d08c31030617aa003c64b0c92223c035800681b3000c1c49191068e022410782190aa10356001914d04de01a2068c86103a21abc94740cd825e191c1e1906c819725ac00140c9a5ba000a063ccc70005030e00180e10c02370a060cddb013502fe2f5849d1cf502f669380028177000c4b5821d198e386c39085df01c902e600187350e8e1cfc93040b785a60d0c03440b59952000a01ac0030b521d8c03887191c821c6c24b8069042e035c122813d00260b5401a40a18142024a03cc00306fa3b1427a84a500ce02a405a40658cc6019403c4089800614b4177407980f2149498280890d5a30d40d540b580064ab414a87208167000c25286690bd6178c6098f8509f205cc04040af80063b341be8d270ec6025c02580af00ca0fd454a926d092e4ae426484fe815f000c3b18e3709e902b6001886106fa3b3476284f5094a19cc7c285eb0aaa020428d872125720d1422f845d03a202ba055cddb0121028e001886106fa01940eb866724da084495c40a180063b341be8ec50cc213d42528f850aaa0f242f5409f800601e427a409b8ec6025c303804b12b6000c3b1837d232213d47258a94812f000c1be8763021d024e001837d1d8a13d425286691bb616ba048c0f517161d74593408d8a5a0512043c00306fa018c1fa817721f64b3203cc0670a4a450a005c009001501be0018661049214b429287b3229e3e04040406b864221b202cc00325ba01442d485fd015248f430b89470fe2119202ac547158d014600185fd18e101262fe869e808b000c330823925720df49368037800619a401b40438cb20f3c41e40378a4a1844863834a806700247f581671fd100c6186802f80063b34430837d01a6033c015d2c5100d00a690392c8804f2f3c4a18910802b000c10c820f229a0552008c43117dd002e31f825280130c9400140078c92192c4478a790121000e00a8c0100062fe45f587c1089600245bd8b490022002c1b1901706ce2cb45878027176e00a439a87411722012430190b71d12001c5078c85131e0d745b1840d095a04a40ea8069043609cc04690c4800f0be40048b7b174a052c8be800317f22d245308043243600bc510800716c60b040568313005500a600a8bb7004e2e940058c0100062fe45f587c100122dec5a48a6105f21eb40188a15142e283c4c389f7190a12ec83c835d0a6610d444d887f111e19642c54027802a2d240048b7b00160d9c5879017165a30040018bf917d61f0422582f900220d447cc8bb71722009c0148741144628846328a111b9e00cc5f9863909fa4512005c0151802000c5fc8beb0f820be43d2844b0012052c5bd8b4914c2004435c800b174a024c5b18bb7006e1cd43a08743032e2e440228a15141e286c4c38917190a221c25d907906ba14cc017840d113612b446c80510a6a016432b8d7b161e071402483870c06111409482e503aa497413940518f5a23944778f79019249f2022c0151802004435c8beb169200245d2809316c6000c5fc87c105f22dec0a5917d14c21eb43d5804324361fac3f4802f05824c145138a290a0e221c7e581f109861a944874037802a2edc600800317f22fac3e082f90012052c5bd8b4914c200c450a8a0f122e31946428c17097641e4299868302360e5419c86fd018221ca018c01505f200245bd8beb00062fe460087ad176e1f043d2814b169229841ff87ab0086224c0178a23122e319460b811b072a1bf44a7402f897641e429988f880170054600800317f22fac3e0844b002200241a88bb7004e00a4510800b0e82) (ReplayFast.packedGroup 6 0x14ec2b18939143206f47c54037801a008c5f5800d16c610bc3f180850a6a00da022c00d1c4a004201bc00d002200546008bd50d1a18fc5f086f1176e16ec00583f11a6e0eac74082151ae60c7c260886d10de25dc4ab8595073e33ec1fe4023801a00dc0118025007b03f4049817310c206040688067005500de006802302e2008c00680450049008e00a800d00222f846008beb17aa008c01b8ba5007a29c45db403d801a00ec17180fb02fa2eda01bc023006e05e201dc00d004900de0068023010a07ec012402d823e037420f91c709e205e2011c011002a00345b18bd5085e2fac5f086f11802008c5d2864f0f622edc14885b314e200241d583f11e8212444c38d3706420c7c49186130955008e006801101fa2f545f08c0117d6008c0168b9100762edc1cd803701b100ee00680fd17c2044c08c8bb7006e0e6a016c00d17c203f4081802d00762fcc01b8119023601a46aa830b187605d201dc79b002100b6089812f0cd20462011c0fd010a19a40118073001a2f845c8873b17aa1bc409d8fa5176e04940fe84bd08fe325c016402381fa00f40764015801a2982008c2f9001b0054006801103b90036006881b0e6a02d200ac18b001a206c39a80b501560242006c00d002a207a006c02303160034067401590360044024400d9036301404a9165249200540d985bb001a04a439a80bf00da061c18886350076047407980e3010201a424a8ae90a4616942aa880b0bba0994153403b90361cd4008800d021a039424f85a503c62004962842b028e020401d8148828f003408683bd0a4611f42aa878f096218e41d782511079023e0478147085210ac1608012828f04341da83b3028e425201fc08f0cc2043401f413585c6017c0fd831116ae04d421592c48317003406e8011177a056a02fc05f01d6062a0b2c86102c20374060816483170b8c15f805e82fb10341cf4015802a05f201fc239105200fa04ac00d012a03d20c4c24f11f103d60fd82e3021a0ee41da8d5506a603d20bec1790019050e06e81430846099a0bcc0dd009e35540a240f781ba03da0b2c30d02f201020b0c421052605920a5c0bf00da0584079807f01c605f474c80690932148c558847d0d6a01442664015801a0304081814b01ba004420f91c712763bac12e845d08b639543718014830f45340134095801a004404a812903f60b8c086808500d20ed4071866d03c1004640d8011180a4914063809181223652001c341000506167c2800283030c5c001417f85ce000a0bec307000504fe09f800282f71164001417788e6000a004c009121905d60cf800282e73b34001416f9dde000a0b5c355000505a68d0800282cf13d400141659ede000a0b0ceb10005056e857800282ab002427b415184ae000a0a7c33b00050536004832282970bf40014145a4a6000a0a1c837000505067208002827b296400140d781ae000a040c081000504ee6a1800282734aac0014085810a000a01ec03d000504d67a48002825f0eb4001412d80120f7a094c1cb0005049e7b88002824b16bc00141239c02000a08fc9ff0005047691d8002823749540014119a322000a089d2010005044688d8002821f0024535410da14e000a083d0eb0005041600488a282073b1400141019c7a000a07ec37d0005038e071800281c3038400140fb984e000a07ac347000503ce1a4800281d70fa400140e587d6000a06ec3e10005035610e800281830e2400140bf86fe000a014c38b000500460148011017a03ea05cc003183a39048e1405f85a606fa014c011001a000c0f98186803f000c33092dc803b000c6a18a59056e0fac06a4011a5ea008c08e8097023a000c02f801d071a13443f180ff09ce12bc40d8061036626445108011003e0eec09d869d09f63eb416780290225017e02f8022812f1e1c001405f80be003406780958006072c17182d3022200fc292840a80bf017c08e406d8006083c463405f803a1da4316881b00220c44067800d05c6017c1da842b00264b14920405f800600341de90a70b4a00341718525073a20041ac86390f761a246ec401d800600341f0801d15163bbc001806d001a0f8400e8a8b00bd01b6001801d001a0f84545809701f5017e18a800307160f8420f845d0e16013a00ec0eb003a101409a401d80060034075838b07c2107c06780951cb2088c1a3400d903e017c036801d001a02e45bc8373165501b6001800d003a331c036409198164012031c00309ea018c52d405f8122017c00680bf0173206c05c9004817f2fa405c881a8123017c006817c80bf017c006806c80bf000c00e90fb1e4e464200ec00d0281006e00181d924da01a41ad80dd0cb5003600d801d00be000c40f800d06c64bd440d8735012243ac72081f300d203740ea865b01d239ea051c00301c229646a182b7234d022e4e88a3480bf006c40f80a300be206c39c80bd0115028e001801d0f0e02f408e408b960e0dd45b9405f96120dd45ba402780060cec2fe8c71255608d410780a9061209b200ec01b103e009c00e82f106e608c200ec81f0036009c17a916b003a206c02f83730e8e2dd202fcb191646379c58e401d8006207c006836301c229646a182b709d209640bb801d0186469454380bf023d0076001881f001a29646a184e9084a03841b18a3f003a0832013c0030036207c01382d10562))) (q (q (ReplayFast.packedGroup 6 0xc40178639229a03ac14683b9076604ac206834d2142298a018c0c9229a03ac09e402b801a2f846008b7b165a13cc5db8bd500221a741af802a805b00345db8b7b18021f8c094802d029e4534017908b144631944e58b9100da0142017c00d002200c45db85bb0fa21f4c019883d07b200ba019c00d00222edc2dd864b005d00c60068bb70d3a28545078d37190a11b402890e3172100be0068011002a2c3c5db824f09de23e2016c00d002200545db869d0b762f543d7863f07e20d7c01584150fa644fc876846b144e0f5c5b78c90805700442dd83f10c7e1a743d78011002a1ec455f888f04fa26c200bc00d000a00045bd80170037006c01240278022005432b865911dd006e006805f0865005e0068005002e03d40124017801a00145f080bf024e01140fd818303f604340a54013959a1f445118a2118ca25fc04c872a800f005400884170c8a16d40f888f9142a283c1278987128a03142eb83351bfa1072002c00d002200540008b7b17d62f843788c0116c6104c0038b2d0e7a1ec42798013161e2edc002869d14c63e1c5118a290f5e192c632819b11de369447c4005801a001c009804b165a005c0008b7b16c600ec5f08c0117d600145d28661003608e42d485fd128e04e430b87fd00b1004e0068011000e2cb400b8b6300022dec5f08c01176e028c5d291cb000b004400a800d176e16cc5f586f118021ebc5bd84f316c600ec3b9801305fe3e1c47b87d10d4e285450b8a0f10fa0e54289896f064227940028519090e11da009c00d002200545f58c010f5e2edc27987b10cb223bc01686a70d4a23e2003c00d00222fac5f08001000e009c587802b174a005c5bd8b6300762edc016868900624a4c0268609002618e408b4013817e08e40e386310a5a090c49d8c83005e0c0c0094031801a16a43b480310c720b4c17f83091b0d00c63b485a90472071c318852d127600bc8cf8012805f02fc0d38391140500b6008800d002a2edc5f586f1180205647c38a230f621ebc32c8d37072a223c1e38321063e015a015c011002a00345d28c0116f62d8c1e286451fd60bfc7c38a1b0fa21f4c35180cd0311009e0068007174a005c600800116f62d8c5f58bb7001a00442d980ff047a2f8404b8b910e7612f43d783f100461a9c015831f0e9e009c02189cc805700345f086f10782022c2534027801a00545f0873b0de20554698874e804714540ac4007802a0044006801700022dec5b1803b0ee6300420983c517d62f843788023176e1a7485f8a631f0e0c7c5118a210f6218e405f8d371256009c04e8006804700340008b7b16c600ec00b8c0117d6198400d80bf004d006e0068bb70b8e1ae45f08b9100361a2403787bb114a263a00dc011002a104c1e281591f0e288c51085470f62245469b892b02be35cc40b832e802f003400a801100022dec5b1803b1802104c1e28beb17c22f542198017165a1ec4279801b161e3f1493b81c106e224fc2868a110a8e2a1200dc011001a2d8c600803b01c20a447c38639025e17ac7cb90c70275005e0068015002208f45b18b7b18022f541888413078a2f8437887e3002e2c3c0e08bb705220e7c7c3835f144e28a42a387b111de26dc443890912f21b0c220858505ca0bdc405807705861cd46a78594802f0034008801516c62dec6008bd5135a104c1e28be102ee2e443d78bb705220e7c25e846b06be288424288170f62037c495832e800300b443080010036005c06e80fd083e05bc02791c708ba117c6aa80e702f5006e0068165004900060068011005a008c5f58be118022d8c00b8ba50c8a00ac5968bb70d3a31145c8803b000200440068c01176e1a745f58be10e7a2e942da86450de22c3c551802f15aa130c018801b0782054c4e88fa1101d00c620c90ef21bd00be0068011002a2fac5db8c010d3a2f843228aa30b6a1bc43e887d300360e540a98471133a03bc246807d07ed006e008800d0d3a1914190831f101e00148248133132225fc1fb40018b522184976800101fa00bc96287d701f2109c00d83610a9a2ae43c7402f81fa026c2a68788805700b40188010802f0034016802318022edc2dd869d005600345f58be1165a1cf40b5804b176e218437880fd02e6005c5c8876f1e1a36ca015c00d004630040168beb17c2003418680c110c205cc069802f172200ac39d818d17e500b60088015001a008c2178be118022f5401b839301ba00b45d280db1306283c3d787b10065002e69b800a806f0034008801517c2008c5ea863f18021a342178beb0de21f8c5b18037174a16d403380ff176e29c435b83f11dfa08547a084911525019e006801500222e942da8b6317aa1a3431f8be10de22c3c033800b1bb20eac1cc827e8093261c005403780461f8c01b800d00222cb45b18c0117aa1a3431f8beb17c21bc40248b0f027a2edc1de85bb14ee285450783ab190a25141ab839e80930034008801517c21cf45b1868d0c7e1bc403383691bb21ec43d78a231442289c1de83cf138631944bf89b7028a224c86f8fa10e5607f42e180991fe2388c0244067801a00540088b630d1a18fc5f087d10fa61ec43d7804900ce1d6c5108a27142226dc5158a7680cf00540088939079a06f42934049801a004400a8be10f621ebc0248a21144e28444db8ae304060622024c011002a1ebc3d88f410652) (ReplayFast.packedGroup 6 0x140058ba500061ae45f58c010f821344004800716f6486c3d680c7165a065c1798bb70b66003c04786450d3a422c8be89f1144228941ec897f13ee0cd42ac823a801f00340088015000a2dec1798c0116c60bfc1e28413131e19640138a251452236c4fb8887047610f422080751ae9002e0018009094617f40b481390151000e002800d17d6134400480030016031c0cb400b801a3004002800d002a00445f5800716f61eb45d28bd50f82002438287ab176e0a44707835f1446224c4c38c6512a64a145294003800a00345f58c010f82002400380c7001a001400880c3161e2cb45ea8b7b176e383c5138a29136e221c001883b143d0026002800d00b5001e00680050012001c5c88c0117d600e45db4009801a0004008921b0022000400680050896001c004877102822e446008beb020e2edc7228bd505a601e45d285b307f61a2403f8631038e023404f400980020044002800d089603540808007172230045f5811b176e01947228bd4800f00040068011000a002c0038beb18021f04225842f00f2031c5d28b2d032e19145db869d211637645118a210f5a1eac632897f1f420022005c001002200342258007022a486c038811901fa056c0b38063023601ec08890c70a5a035a003c001000a0044006801517d630043e0844b085e2f54003868d0c7e0da43ca87ad0f56288c5108a271a6e31944bf89b7018e2cb40cb8dd91f4200245d280c3161e2edc2dd869b182e156c26383351faa3fe2004c005002a1f042da83f702ba04b41cb8a7907321bec2544007800a00040068011002a0c545ea844b17d630043e0842f010e059c0038ba50c9e2edc148849300120ef44c3820902b5001e00680010166112a002c001001a2fe2001c00d052208945ea4001801a2fac6008001000a002c0038ba50006003c5db8025001a004400a86b916f616d43f180bd165a004c5c8874903ea12f483f83f11322265420b84151cf20182009c00d0022005405e87730d3a2dec32285b50e0a1f8c3b185a903e6050405c80690f76055c8be908b07ae2884563897f0a7a0cd2007c00d00062dec003822a80070034012800b01ba001c002800102c2003c4308003258a1f5c0a181d10ff23a6402080e90dda00a4304400390c2058406e8789225605fc66784df1da2114422685a10a3e000a007c00d0022005406e842f174a19142da839318022f5434680db1306283c4d880a71fd61afc0b1810e800f0034012800d001e002c00080bd165a00146008beb1bb62e443a48bb70d3a12f400380130f76014a009c00d176e44ac8a6813f081a020a003c00d18021a746ed8b9117aa001c83787bb1a6e011a005c00d002200146008b6300262e94322800b16f616247c3400b801a0094008800d000a30045db869d0002004c5d286450b6a2fac0058b9103ea12f44c88c4312fe11fc19a8169030a141c8a1400b801a2fac0008005002602bc006842f1802002c0068011002a2f542178ba50c8a1d8c38c847f00923dca009c00d16c600140008c0117d6376c5c8800f16f6104c79e8bb6801f00340008ddb000a30045f5842f015a002e0068011002a2edc34e85bb17222f540058d72800b0034002800f0026006c5bd4013801a009407b8004801f00340128001000a028409a4005802a00440068bb700021c146008beb0fc62d8c0028b7b078a104c0078ba5007602943b980bd165a004c3dd898f21da288c51086570cb231944958ac719ee00d440a8120802700440068b63000a2dec007803b00020f140528ba5176e30045f5878905c2149401a8b91254a008c0b481850d1202da007c00d18022d8c0028b7b08262edc0008beb001e263c5118a2118ca28444958025001a004400a83c50e0a1f8c3b980bd1bb62cb45c88847102a23dc67b832f02be0152007c011001a00546008b63000a2dec20983c5176e00045f587bb14d202f43c587891bb62cb413a8525172201ac3a484bd08fe001c00f8661161e40f44af895d125628ec0b6829a800f0c445ab4005801a009400680070f760014000842f18022fac01e8015002200345db8ba50b662f54148864f1c1e002486e8d370ec634545c84007800a00043c4852501fa02240318110800b0284000c00d002200546008beb17c21bc40008b7b000a0e4c5db80170b761a7400e8ba50c8a01143b98007165a1cf43d884f30f5e004c0078a23144234dc508897f07fe0fdc19a824f00ba23e44b7818f0a2e13042fd400f802200540068645176e1a742dd8beb09a6298c4d5868303e225a450a8a0f072a25141fb83350162145c0078104800f004400a800d00022dec00e8be1176e300400b869d174a1914022843317d631145c8800507261bc4003917d21160f5c1ec8a2314421ebc43d8d37072a25fc46783f7016204dc04b810a800f00340088be100022edc60080170d3a00745d286450b7600141c98b7b17d61f443e9802b161e13bc44a88cf02121ebc5108a630f62001a015c011001a2edc60080170d3a2fac5f0801d174a19146228b9100022dec0228097086500760068017000a00045f58025002a00345db8c010d3a16ec1c98b7b17c21bc43b9802d165a1cf4279802b005e422c5118a21144e31941d5897f108e3e8460b872b1b4a2e440a684eb003a04c40788417161e06d4450402f801a2f84016802b176e300434e85bb16f6)) (q (ReplayFast.packedGroup 3 0x34008921b001a00140048bd5000e30040018b9117d62edc01c808e80130044002800d17d630040018020800f00140088015001a30045f5800716f6000c5c8874100121eb45d287c116c60bfc1e28413131e195c32c8a231442223c69b8c6512562edc68a84bd0d4a1a9c716873111360b141444009800200440068c0100122d8c90d8011001a00140018b9117d62edc7228bd5007200fa004c011000a00345f58c010f8200240038b7b078a104c4c78a29110e002c0658b0f0026003c5964013801a00145508b7a801f000405f80bb02a2048a005c005001a00446008beb00062e4400c8bd4800700040068011002a) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464015 : (runProg 6 (evenMask 217) (s2464015,get4 s2464015 0) p2464015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h44 h54 h58 h59 h64 h91 h122 h123 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464015 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2906 u118 118),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z854,Z3839,Z854,Z854⟩,⟨Z1528,(R (R Z4166 u124 124) u127 127),Z1528,Z1528⟩,Z2264⟩,⟨⟨(R u71 Z308 71),Z3333,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1025 u5 5),Z3953,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1695,Z2377⟩,⟨⟨Z528,Z3521,Z528,Z528⟩,⟨Z1194,(R Z4022 u107 107),Z1194,Z1194⟩,Z1849,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z679 70),Z3701,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R u91 Z1404 91),Z4102,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u71 Z2004 71),Z2712⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z892,Z3882,Z892,Z892⟩,Z1562,Z2301⟩,⟨⟨Z368,Z3386,Z368,Z368⟩,⟨(R u6 Z1063 6),Z3970,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1731,Z2396⟩,⟨⟨Z575,Z3582,Z575,Z575⟩,⟨(R u57 Z1235 57),Z4039,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1883,(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨(R u71 Z720 71),Z3741,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1450,Z4118,Z1450,Z1450⟩,Z2045,(R u54 Z2761 54)⟩⟩,⟨⟨⟨Z141,(R (R (R Z3205 u118 118) u122 122) u125 125),Z141,Z141⟩,⟨Z953,Z3914,Z953,Z953⟩,(R Z1611 u64 64),Z2333⟩,⟨⟨Z431,Z3434,Z431,Z431⟩,⟨(R u7 Z1118 7),Z3988,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1760,(R Z2459 u64 64)⟩,⟨⟨Z610,Z3616,Z610,Z610⟩,⟨Z1306,Z4056,Z1306,Z1306⟩,(R u54 (R u6 Z1921 6) 54),Z2653⟩,⟨⟨Z758,Z3776,Z758,Z758⟩,⟨Z1483,(R Z4134 u115 115),Z1483,Z1483⟩,(R u57 Z2081 57),Z2811⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3310,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z981,(R Z3933 u124 124),Z981,Z981⟩,Z1637,Z2356⟩,⟨⟨Z463,Z3475,Z463,Z463⟩,⟨(R u71 Z1156 71),(R Z4004 u115 115),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R Z1823 u44 44),Z2479⟩,⟨⟨(R u6 Z644 6),Z3654,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u91 (R Z1369 u89 89) 91),Z4086,(R u91 (R Z1369 u89 89) 91),(R u91 (R Z1369 u89 89) 91)⟩,(R u7 Z1971 7),Z2673⟩,⟨⟨Z790,Z3810,Z790,Z790⟩,⟨Z1508,(R Z4150 u124 124),Z1508,Z1508⟩,Z2161,(R (R Z2858 u115 115) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2910,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z866,Z3861,Z866,Z866⟩,Z1532,(R (R Z2273 u107 107) u124 124)⟩,⟨⟨(R u71 Z312 71),Z3341,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1035,Z3957,Z1035,Z1035⟩,Z1704,Z2382⟩,⟨⟨(R Z549 u44 44),Z3546,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1202,(R Z4026 u115 115),Z1202,Z1202⟩,Z1857,(R u54 Z2547 54)⟩,⟨⟨(R u7 Z691 7),Z3712,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1412,Z4106,Z1412,Z1412⟩,Z2017,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z3111 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z898,Z3886,Z898,Z898⟩,(R u91 Z1571 91),Z2311⟩,⟨⟨(R u1 Z377 1),Z3413,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u54 (R u6 Z1076 6) 54),(R Z3974 u124 124),(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1742,Z2404⟩,⟨⟨Z579,Z3589,Z579,Z579⟩,⟨Z1271,Z4043,Z1271,Z1271⟩,Z1890,Z2600⟩,⟨⟨(R u71 Z727 71),Z3749,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1454,(R Z4122 u127 127),Z1454,Z1454⟩,Z2054,(R u54 Z2766 54)⟩⟩,⟨⟨⟨Z187,(R (R (R Z3209 u118 118) u122 122) u125 125),Z187,Z187⟩,⟨Z962,(R Z3919 u107 107),Z962,Z962⟩,Z1616,Z2337⟩,⟨⟨Z440,Z3441,Z440,Z440⟩,⟨(R u7 Z1126 7),Z3992,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1773,Z2463⟩,⟨⟨Z618,Z3623,Z618,Z618⟩,⟨(R (R Z1318 u89 89) u122 122),(R Z4060 u124 124),(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u70 Z1935 70),Z2657⟩,⟨⟨Z766,Z3783,Z766,Z766⟩,⟨Z1487,Z4138,Z1487,Z1487⟩,Z2122,Z2817⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z3315 u124 124) u127 127),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z995,(R Z3938 u127 127),Z995,Z995⟩,(R u1 Z1644 1),Z2360⟩,⟨⟨Z472,Z3495,Z472,Z472⟩,⟨Z1170,(R Z4009 u124 124),Z1170,Z1170⟩,Z1828,Z2484⟩,⟨⟨(R u6 Z651 6),Z3663,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1388,Z4090,Z1388,Z1388⟩,(R u7 Z1977 7),Z2692⟩,⟨⟨(R u1 Z798 1),Z3818,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1512,(R Z4154 u115 115),Z1512,Z1512⟩,(R (R Z2167 u105 105) u122 122),(R u54 Z2871 54)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2925 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3874,Z875,Z875⟩,Z1537,Z2281⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3373,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1043,Z3961,Z1043,Z1043⟩,Z1716,Z2387⟩,⟨⟨Z554,Z3559,Z554,Z554⟩,⟨Z1212,Z4030,Z1212,Z1212⟩,Z1866,Z2557⟩,⟨⟨(R u7 Z700 7),Z3718,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1427 u124 124),(R Z4110 u124 124),(R Z1427 u124 124),(R Z1427 u124 124)⟩,Z2028,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3118 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z919 u27 27),Z3903,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1588,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z385 1),Z3420,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1091 70),(R Z3978 u127 127),(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1746,(R (R Z2429 u107 107) u127 127)⟩,⟨⟨Z593,Z3596,Z593,Z593⟩,⟨Z1277,(R Z4047 u127 127),Z1277,Z1277⟩,(R Z1901 u69 69),(R Z2619 u59 59)⟩,⟨⟨Z735,Z3758,Z735,Z735⟩,⟨Z1468,(R (R Z4126 u107 107) u115 115),Z1468,Z1468⟩,Z2063,(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3232 u59 59) u64 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z966,Z3925,Z966,Z966⟩,Z1621,Z2342⟩,⟨⟨Z448,Z3454,Z448,Z448⟩,⟨(R u71 Z1139 71),(R Z3996 u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1799,Z2467⟩,⟨⟨(R Z627 u69 69),Z3633,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u91 Z1354 91),Z4078,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u70 Z1946 70),Z2661⟩,⟨⟨Z775,Z3789,Z775,Z775⟩,⟨Z1492,Z4142,Z1492,Z1492⟩,(R (R Z2138 u44 44) u58 58),Z2823⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3320,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1002,Z3943,Z1002,Z1002⟩,(R u1 Z1655 1),Z2365⟩,⟨⟨Z487,Z3505,Z487,Z487⟩,⟨Z1178,(R Z4013 u127 127),Z1178,Z1178⟩,Z1837,(R u57 Z2490 57)⟩,⟨⟨(R u70 Z664 70),Z3680,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1392,Z4094,Z1392,Z1392⟩,(R u71 Z1991 71),(R (R Z2698 u115 115) u124 124)⟩,⟨⟨(R u1 Z809 1),Z3826,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1517,Z4158,Z1517,Z1517⟩,Z2188,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z3878,Z882,Z882⟩,Z1549,Z2294⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3380,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1053 u69 69),Z3966,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1724,Z2392⟩,⟨⟨Z566,Z3568,Z566,Z566⟩,⟨(R u57 Z1223 57),Z4035,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R Z1876 u5 5),(R (R (R Z2588 u113 113) u118 118) u122 122)⟩,⟨⟨(R u7 Z706 7),Z3733,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1434,Z4114,Z1434,Z1434⟩,Z2038,(R u54 Z2757 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3158,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z935 91),Z3907,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1595,Z2329⟩,⟨⟨(R u65 Z405 65),Z3427,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1105 u118 118),Z3982,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1751,Z2435⟩,⟨⟨(R Z602 u5 5),Z3611,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1292 u58 58),Z4052,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1912 6),Z2649⟩,⟨⟨Z749,Z3763,Z749,Z749⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4130 u107 107),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,(R u57 Z2074 57),(R u54 Z2779 54)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3237 u59 59),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z976,Z3929,Z976,Z976⟩,Z1630,Z2348⟩,⟨⟨Z454,Z3469,Z454,Z454⟩,⟨(R u71 Z1150 71),Z4000,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1811,Z2471⟩,⟨⟨(R u6 Z635 6),Z3645,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u91 Z1365 91),Z4082,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u7 Z1962 7),Z2665⟩,⟨⟨Z784,Z3795,Z784,Z784⟩,⟨Z1497,(R Z4146 u127 127),Z1497,Z1497⟩,(R (R Z2143 u44 44) u58 58),Z2836⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3325,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1015,Z3947,Z1015,Z1015⟩,(R u65 Z1670 65),Z2369⟩,⟨⟨(R u91 Z506 91),Z3514,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1187,Z4018,Z1187,Z1187⟩,Z1842,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z673 70),Z3690,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R Z1399 u27 27),Z4098,(R Z1399 u27 27),(R Z1399 u27 27)⟩,(R u71 Z1999 71),(R u54 Z2704 54)⟩,⟨⟨(R u65 Z830 65),Z3830,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1522,(R Z4162 u124 124),Z1522,Z1522⟩,(R (R Z2195 u44 44) u59 59),Z2895⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2907 u118 118),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z856,Z3840,Z856,Z856⟩,⟨Z1529,(R Z4167 u127 127),Z1529,Z1529⟩,Z2267⟩,⟨⟨(R u71 Z309 71),Z3335,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1027 u5 5),Z3954,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1696,Z2379⟩,⟨⟨Z530,Z3522,Z530,Z530⟩,⟨Z1196,Z4023,Z1196,Z1196⟩,Z1850,Z2511⟩,⟨⟨Z682,Z3707,Z682,Z682⟩,⟨(R u91 Z1406 91),(R Z4103 u107 107),(R u91 Z1406 91),(R u91 Z1406 91)⟩,Z2005,Z2713⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z894,Z3883,Z894,Z894⟩,Z1563,Z2302⟩,⟨⟨(R u1 Z370 1),Z3388,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3971,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1733,Z2398⟩,⟨⟨Z576,Z3583,Z576,Z576⟩,⟨(R Z1237 u27 27),Z4040,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1884,(R (R Z2593 u118 118) u122 122)⟩,⟨⟨(R u71 Z721 71),Z3742,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1451,Z4119,Z1451,Z1451⟩,Z2048,(R u54 Z2762 54)⟩⟩,⟨⟨⟨Z161,(R (R (R Z3206 u118 118) u122 122) u125 125),Z161,Z161⟩,⟨Z956,Z3916,Z956,Z956⟩,(R Z1612 u64 64),Z2334⟩,⟨⟨Z433,Z3436,Z433,Z433⟩,⟨(R u7 Z1120 7),Z3989,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1763,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z612,Z3619,Z612,Z612⟩,⟨Z1307,(R Z4057 u115 115),Z1307,Z1307⟩,(R u6 Z1923 6),Z2654⟩,⟨⟨Z760,Z3778,Z760,Z760⟩,⟨Z1484,Z4135,Z1484,Z1484⟩,(R u57 Z2083 57),Z2813⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3311 u124 124) u127 127),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,(R Z3934 u124 124),Z984,Z984⟩,Z1638,Z2357⟩,⟨⟨Z466,Z3488,Z466,Z466⟩,⟨Z1158,Z4006,Z1158,Z1158⟩,(R Z1824 u44 44),Z2480⟩,⟨⟨(R u6 Z647 6),Z3656,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1375,(R Z4087 u124 124),Z1375,Z1375⟩,(R u7 Z1973 7),Z2685⟩,⟨⟨Z791,Z3811,Z791,Z791⟩,⟨Z1509,Z4151,Z1509,Z1509⟩,(R (R Z2164 u105 105) u122 122),Z2859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z2911 u118 118),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z3866,Z868,Z868⟩,Z1533,(R (R Z2274 u107 107) u124 124)⟩,⟨⟨(R u71 Z313 71),Z3352,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1037,Z3958,Z1037,Z1037⟩,Z1707,Z2383⟩,⟨⟨(R Z551 u44 44),Z3550,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1204,Z4027,Z1204,Z1204⟩,Z1860,(R u54 Z2548 54)⟩,⟨⟨(R u7 Z694 7),Z3713,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1413,(R Z4107 u115 115),Z1413,Z1413⟩,Z2019,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z3112 57),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z902,Z3899,Z902,Z902⟩,(R u91 Z1572 91),Z2317⟩,⟨⟨(R u1 Z379 1),Z3415,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u54 (R u6 Z1077 6) 54),Z3975,(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1743,Z2406⟩,⟨⟨Z580,Z3591,Z580,Z580⟩,⟨Z1272,Z4044,Z1272,Z1272⟩,Z1892,(R Z2615 u59 59)⟩,⟨⟨(R u71 Z729 71),Z3752,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1456,(R Z4123 u107 107),Z1456,Z1456⟩,Z2059,(R u54 Z2767 54)⟩⟩,⟨⟨⟨Z188,(R (R Z3210 u118 118) u122 122),Z188,Z188⟩,⟨Z963,(R Z3920 u107 107),Z963,Z963⟩,Z1617,Z2339⟩,⟨⟨Z442,Z3443,Z442,Z442⟩,⟨(R u7 Z1127 7),Z3993,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R (R Z1796 u107 107) u115 115),Z2464⟩,⟨⟨Z619,Z3625,Z619,Z619⟩,⟨(R (R Z1319 u89 89) u122 122),Z4061,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1938 70),Z2658⟩,⟨⟨Z768,Z3784,Z768,Z768⟩,⟨Z1488,(R Z4139 u127 127),Z1488,Z1488⟩,Z2124,Z2819⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3317,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z998,Z3939,Z998,Z998⟩,(R u1 Z1647 1),Z2361⟩,⟨⟨Z474,Z3498,Z474,Z474⟩,⟨Z1172,(R Z4010 u124 124),Z1172,Z1172⟩,Z1833,Z2485⟩,⟨⟨(R u6 Z653 6),Z3665,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1389,Z4091,Z1389,Z1389⟩,(R u7 Z1978 7),(R (R Z2694 u115 115) u124 124)⟩,⟨⟨(R u1 Z802 1),Z3823,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1513,(R (R Z4155 u115 115) u124 124),Z1513,Z1513⟩,(R (R Z2168 u105 105) u122 122),(R u54 Z2872 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u57 Z2926 57),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z876,Z3875,Z876,Z876⟩,Z1538,Z2283⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3375,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1045,Z3963,Z1045,Z1045⟩,Z1720,Z2388⟩,⟨⟨Z557,Z3563,Z557,Z557⟩,⟨Z1213,(R Z4031 u127 127),Z1213,Z1213⟩,Z1869,(R u54 Z2560 54)⟩,⟨⟨(R u7 Z701 7),Z3719,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1428,Z4111,Z1428,Z1428⟩,Z2033,(R u54 Z2754 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3122 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z3904,Z925,Z925⟩,Z1590,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z386 1),Z3422,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1095 70),Z3979,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1747,(R (R Z2431 u107 107) u127 127)⟩,⟨⟨Z596,Z3602,Z596,Z596⟩,⟨Z1281,Z4049,Z1281,Z1281⟩,(R Z1904 u69 69),(R Z2620 u59 59)⟩,⟨⟨Z739,Z3759,Z739,Z739⟩,⟨(R (R Z1476 u89 89) u125 125),(R Z4127 u107 107),(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,(R u57 Z2067 57),(R u54 Z2776 54)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3233 u59 59) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z973,Z3926,Z973,Z973⟩,Z1627,Z2343⟩,⟨⟨Z450,Z3458,Z450,Z450⟩,⟨(R u71 Z1144 71),Z3997,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1800,Z2468⟩,⟨⟨(R Z628 u69 69),Z3635,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u123 (R u91 Z1355 91) 123),Z4079,(R u123 (R u91 Z1355 91) 123),(R u123 (R u91 Z1355 91) 123)⟩,(R u70 Z1949 70),Z2662⟩,⟨⟨Z777,Z3791,Z777,Z777⟩,⟨Z1493,Z4143,Z1493,Z1493⟩,(R (R Z2140 u44 44) u58 58),Z2824⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3321,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1003,Z3944,Z1003,Z1003⟩,(R u1 Z1656 1),Z2366⟩,⟨⟨(R Z495 u27 27),Z3509,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1181,(R Z4014 u127 127),Z1181,Z1181⟩,Z1838,(R u57 Z2493 57)⟩,⟨⟨(R u70 Z667 70),Z3684,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1393,Z4095,Z1393,Z1393⟩,(R u71 Z1993 71),Z2700⟩,⟨⟨(R u1 Z811 1),Z3827,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1518,(R Z4159 u124 124),Z1518,Z1518⟩,(R (R Z2191 u44 44) u59 59),Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z884,Z3879,Z884,Z884⟩,Z1550,Z2297⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3382,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R Z1054 u69 69),(R Z3967 u115 115),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1725,Z2393⟩,⟨⟨Z568,Z3569,Z568,Z568⟩,⟨(R u57 Z1225 57),Z4036,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1879,(R (R (R Z2589 u113 113) u118 118) u122 122)⟩,⟨⟨Z709,Z3735,Z709,Z709⟩,⟨Z1436,Z4115,Z1436,Z1436⟩,Z2039,(R u54 Z2758 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u54 Z3178 54),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z947 u115 115),Z3908,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1599,Z2330⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3428,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1110,Z3983,Z1110,Z1110⟩,Z1752,Z2450⟩,⟨⟨(R Z606 u5 5),Z3613,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R Z1293 u58 58),(R Z4053 u107 107),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1914 6),Z2650⟩,⟨⟨Z751,Z3767,Z751,Z751⟩,⟨(R (R Z1480 u89 89) u125 125),(R (R Z4131 u107 107) u127 127),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R u57 Z2076 57),Z2806⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3304,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z977,Z3930,Z977,Z977⟩,Z1634,Z2351⟩,⟨⟨Z457,Z3470,Z457,Z457⟩,⟨(R u71 Z1152 71),Z4001,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1820 u44 44),Z2473⟩,⟨⟨(R u6 Z638 6),Z3651,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u123 (R u91 Z1366 91) 123),Z4083,(R u123 (R u91 Z1366 91) 123),(R u123 (R u91 Z1366 91) 123)⟩,(R u7 Z1965 7),Z2666⟩,⟨⟨Z786,Z3797,Z786,Z786⟩,⟨Z1499,(R Z4147 u115 115),Z1499,Z1499⟩,Z2154,(R (R Z2853 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3327,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1017,Z3948,Z1017,Z1017⟩,(R u65 Z1673 65),Z2371⟩,⟨⟨(R u91 Z512 91),Z3515,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1190,Z4019,Z1190,Z1190⟩,Z1846,(R u57 Z2502 57)⟩,⟨⟨(R u70 Z674 70),Z3691,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R Z1400 u27 27),(R Z4099 u124 124),(R Z1400 u27 27),(R Z1400 u27 27)⟩,(R u71 Z2000 71),(R u54 Z2706 54)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3833,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1523,Z4163,Z1523,Z1523⟩,(R Z2196 u59 59),Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z2908 u118 118),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z860,Z3841,Z860,Z860⟩,Z1530,(R (R Z2270 u107 107) u124 124)⟩,⟨⟨(R u71 Z310 71),Z3337,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z3955,Z1032,Z1032⟩,Z1698,Z2380⟩,⟨⟨Z532,Z3524,Z532,Z532⟩,⟨Z1198,Z4024,Z1198,Z1198⟩,Z1851,Z2541⟩,⟨⟨Z686,Z3708,Z686,Z686⟩,⟨(R u91 Z1407 91),Z4104,(R u91 Z1407 91),(R u91 Z1407 91)⟩,Z2011,Z2726⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z3106 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z895,Z3884,Z895,Z895⟩,(R u91 Z1565 91),Z2304⟩,⟨⟨(R u1 Z373 1),Z3390,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),Z3972,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1736,Z2399⟩,⟨⟨Z577,Z3585,Z577,Z577⟩,⟨Z1269,Z4041,Z1269,Z1269⟩,Z1886,Z2595⟩,⟨⟨(R u71 Z723 71),Z3743,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1452,(R Z4120 u124 124),Z1452,Z1452⟩,Z2049,(R u54 Z2764 54)⟩⟩,⟨⟨⟨Z163,(R (R Z3207 u122 122) u125 125),Z163,Z163⟩,⟨Z958,Z3917,Z958,Z958⟩,(R Z1613 u64 64),Z2335⟩,⟨⟨Z434,Z3437,Z434,Z434⟩,⟨(R u7 Z1122 7),Z3990,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1768,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z613,Z3620,Z613,Z613⟩,⟨Z1312,Z4058,Z1312,Z1312⟩,(R u54 (R u6 Z1924 6) 54),Z2655⟩,⟨⟨Z761,Z3780,Z761,Z761⟩,⟨Z1485,Z4136,Z1485,Z1485⟩,Z2086,Z2814⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3312 u124 124) u127 127),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z989,Z3935,Z989,Z989⟩,Z1639,Z2358⟩,⟨⟨Z468,Z3489,Z468,Z468⟩,⟨Z1163,Z4007,Z1163,Z1163⟩,(R Z1825 u44 44),Z2482⟩,⟨⟨(R u6 Z648 6),Z3658,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1386,Z4088,Z1386,Z1386⟩,(R u7 Z1974 7),Z2686⟩,⟨⟨Z792,Z3816,Z792,Z792⟩,⟨Z1510,(R Z4152 u127 127),Z1510,Z1510⟩,(R Z2165 u105 105),(R u54 Z2860 54)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u57 Z2923 57),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z872,Z3868,Z872,Z872⟩,Z1534,Z2276⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3353,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1039,(R Z3959 u107 107),Z1039,Z1039⟩,Z1710,Z2385⟩,⟨⟨(R Z552 u44 44),Z3553,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1207,Z4028,Z1207,Z1207⟩,Z1863,(R u54 Z2553 54)⟩,⟨⟨(R u7 Z695 7),Z3715,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1415,Z4108,Z1415,Z1415⟩,Z2022,(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3116 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z905,Z3900,Z905,Z905⟩,(R Z1584 u127 127),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z382 1),Z3417,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1086 70),Z3976,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1744,Z2410⟩,⟨⟨Z583,Z3593,Z583,Z583⟩,⟨Z1274,(R Z4045 u124 124),Z1274,Z1274⟩,Z1895,(R Z2616 u59 59)⟩,⟨⟨(R u71 Z730 71),Z3756,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1457,(R Z4124 u107 107),Z1457,Z1457⟩,Z2060,(R u54 Z2768 54)⟩⟩,⟨⟨⟨Z189,Z3227,Z189,Z189⟩,⟨Z964,Z3923,Z964,Z964⟩,Z1618,Z2340⟩,⟨⟨Z443,Z3445,Z443,Z443⟩,⟨(R u7 Z1129 7),Z3994,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R (R Z1797 u107 107) u115 115),Z2465⟩,⟨⟨Z622,Z3627,Z622,Z622⟩,⟨(R (R Z1320 u89 89) u122 122),(R Z4062 u127 127),(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1940 70),Z2659⟩,⟨⟨Z771,Z3786,Z771,Z771⟩,⟨Z1490,Z4140,Z1490,Z1490⟩,Z2126,Z2820⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3318,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z999,Z3940,Z999,Z999⟩,(R u1 Z1650 1),Z2362⟩,⟨⟨Z478,Z3500,Z478,Z478⟩,⟨Z1174,Z4011,Z1174,Z1174⟩,Z1834,Z2486⟩,⟨⟨Z656,Z3666,Z656,Z656⟩,⟨Z1390,(R Z4092 u107 107),Z1390,Z1390⟩,Z1979,(R (R Z2695 u115 115) u124 124)⟩,⟨⟨(R u1 Z804 1),Z3824,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1514,(R Z4156 u115 115),Z1514,Z1514⟩,(R Z2169 u122 122),(R u54 Z2875 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u57 Z2927 57),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z878,Z3876,Z878,Z878⟩,Z1543,Z2285⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3376,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1048,Z3964,Z1048,Z1048⟩,Z1721,Z2389⟩,⟨⟨Z564,Z3564,Z564,Z564⟩,⟨Z1214,Z4032,Z1214,Z1214⟩,(R Z1874 u5 5),(R Z2565 u58 58)⟩,⟨⟨(R u7 Z703 7),Z3721,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1430,(R Z4112 u127 127),Z1430,Z1430⟩,Z2034,(R u54 Z2755 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3123 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z926 91),Z3905,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1592,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u65 Z396 65),Z3424,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1097 70),Z3980,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1748,(R (R Z2433 u107 107) u127 127)⟩,⟨⟨Z599,Z3606,Z599,Z599⟩,⟨Z1283,Z4050,Z1283,Z1283⟩,Z1905,Z2647⟩,⟨⟨Z745,Z3760,Z745,Z745⟩,⟨(R (R Z1477 u89 89) u125 125),(R Z4128 u107 107),(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u57 Z2070 57),(R u54 Z2777 54)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3234 u59 59) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z974,(R Z3927 u115 115),Z974,Z974⟩,Z1628,Z2345⟩,⟨⟨Z451,Z3465,Z451,Z451⟩,⟨(R u71 Z1146 71),Z3998,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1802,Z2469⟩,⟨⟨(R Z630 u69 69),Z3641,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u123 (R u91 Z1357 91) 123),(R Z4080 u107 107),(R u123 (R u91 Z1357 91) 123),(R u123 (R u91 Z1357 91) 123)⟩,(R Z1952 u118 118),Z2663⟩,⟨⟨Z778,Z3792,Z778,Z778⟩,⟨Z1494,(R Z4144 u124 124),Z1494,Z1494⟩,(R (R Z2141 u44 44) u58 58),Z2829⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3322,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1004,Z3945,Z1004,Z1004⟩,(R u1 Z1659 1),Z2367⟩,⟨⟨(R Z500 u27 27),Z3510,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1184,Z4015,Z1184,Z1184⟩,Z1839,(R u57 Z2496 57)⟩,⟨⟨(R u70 Z668 70),Z3686,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1394,(R Z4096 u115 115),Z1394,Z1394⟩,(R u71 Z1994 71),(R u54 Z2701 54)⟩,⟨⟨(R u65 Z821 65),Z3828,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1519,Z4160,Z1519,Z1519⟩,(R (R Z2193 u44 44) u59 59),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z886,Z3880,Z886,Z886⟩,(R Z1555 u27 27),Z2299⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3384,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R Z1056 u69 69),(R Z3968 u115 115),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1727,Z2394⟩,⟨⟨Z569,Z3570,Z569,Z569⟩,⟨(R u57 Z1226 57),Z4037,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1880,(R (R Z2590 u113 113) u118 118)⟩,⟨⟨(R u71 Z714 71),Z3737,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1440,Z4116,Z1440,Z1440⟩,Z2042,(R u54 Z2759 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3181 u58 58) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z951,Z3911,Z951,Z951⟩,(R Z1609 u64 64),Z2331⟩,⟨⟨Z421,Z3432,Z421,Z421⟩,⟨(R u7 Z1113 7),Z3984,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1754,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z607,Z3614,Z607,Z607⟩,⟨(R Z1294 u58 58),Z4054,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u54 (R u6 Z1915 6) 54),Z2651⟩,⟨⟨Z752,Z3769,Z752,Z752⟩,⟨Z1481,Z4132,Z1481,Z1481⟩,(R u57 Z2078 57),Z2807⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3305,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z978,Z3931,Z978,Z978⟩,Z1635,Z2353⟩,⟨⟨Z459,Z3472,Z459,Z459⟩,⟨(R u71 Z1153 71),Z4002,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1821 u44 44),Z2476⟩,⟨⟨(R u6 Z641 6),Z3652,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u123 (R u91 Z1367 91) 123),(R Z4084 u115 115),(R u123 (R u91 Z1367 91) 123),(R u123 (R u91 Z1367 91) 123)⟩,(R u7 Z1967 7),Z2667⟩,⟨⟨Z787,Z3803,Z787,Z787⟩,⟨Z1500,Z4148,Z1500,Z1500⟩,Z2156,(R (R Z2854 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3328,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1019,Z3951,Z1019,Z1019⟩,(R (R Z1687 u105 105) u113 113),Z2372⟩,⟨⟨(R Z522 u107 107),Z3517,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1191,Z4020,Z1191,Z1191⟩,Z1847,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z676 70),Z3696,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u91 Z1402 91),Z4100,(R u91 Z1402 91),(R u91 Z1402 91)⟩,(R u71 Z2002 71),(R u54 Z2707 54)⟩,⟨⟨Z845,Z3835,Z845,Z845⟩,⟨Z1525,(R Z4164 u127 127),Z1525,Z1525⟩,Z2260,Z2903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2909 u118 118),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z863,Z3854,Z863,Z863⟩,Z1531,(R (R Z2272 u107 107) u124 124)⟩,⟨⟨(R u71 Z311 71),Z3339,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1034,Z3956,Z1034,Z1034⟩,Z1701,Z2381⟩,⟨⟨Z533,Z3545,Z533,Z533⟩,⟨Z1200,Z4025,Z1200,Z1200⟩,Z1852,Z2544⟩,⟨⟨(R u7 Z688 7),Z3710,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u91 Z1409 91),Z4105,(R u91 Z1409 91),(R u91 Z1409 91)⟩,Z2016,Z2742⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z3110 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z896,Z3885,Z896,Z896⟩,(R u91 Z1566 91),Z2306⟩,⟨⟨(R u1 Z376 1),Z3412,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u54 (R u6 Z1073 6) 54),(R Z3973 u124 124),(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,Z1741,Z2401⟩,⟨⟨Z578,Z3586,Z578,Z578⟩,⟨Z1270,(R Z4042 u115 115),Z1270,Z1270⟩,Z1889,Z2597⟩,⟨⟨(R u71 Z726 71),Z3746,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1453,Z4121,Z1453,Z1453⟩,Z2051,(R u54 Z2765 54)⟩⟩,⟨⟨⟨Z164,(R (R Z3208 u118 118) u125 125),Z164,Z164⟩,⟨Z960,Z3918,Z960,Z960⟩,Z1615,Z2336⟩,⟨⟨Z437,Z3439,Z437,Z437⟩,⟨(R u7 Z1124 7),Z3991,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1769,Z2462⟩,⟨⟨Z616,Z3621,Z616,Z616⟩,⟨(R (R Z1317 u89 89) u122 122),Z4059,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u54 (R u6 Z1925 6) 54),Z2656⟩,⟨⟨Z763,Z3782,Z763,Z763⟩,⟨Z1486,(R Z4137 u124 124),Z1486,Z1486⟩,Z2117,Z2815⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3313 u124 124) u127 127),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z990,Z3936,Z990,Z990⟩,Z1640,Z2359⟩,⟨⟨Z469,Z3491,Z469,Z469⟩,⟨Z1168,Z4008,Z1168,Z1168⟩,Z1827,Z2483⟩,⟨⟨(R u6 Z650 6),Z3661,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1387,(R Z4089 u127 127),Z1387,Z1387⟩,(R u7 Z1976 7),Z2689⟩,⟨⟨(R u1 Z795 1),Z3817,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1511,(R Z4153 u115 115),Z1511,Z1511⟩,(R (R Z2166 u105 105) u122 122),Z2865⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2924 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z3873,Z873,Z873⟩,Z1536,Z2280⟩,⟨⟨Z315,Z3372,Z315,Z315⟩,⟨Z1041,(R Z3960 u107 107),Z1041,Z1041⟩,Z1715,Z2386⟩,⟨⟨(R Z553 u44 44),Z3557,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1210,(R Z4029 u124 124),Z1210,Z1210⟩,Z1864,(R u54 Z2554 54)⟩,⟨⟨(R u7 Z697 7),Z3716,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1418,Z4109,Z1418,Z1418⟩,Z2025,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3117 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z911,Z3902,Z911,Z911⟩,Z1587,(R Z2324 u105 105)⟩,⟨⟨(R u1 Z383 1),Z3418,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1089 70),(R Z3977 u127 127),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1745,Z2412⟩,⟨⟨Z590,Z3595,Z590,Z590⟩,⟨Z1275,Z4046,Z1275,Z1275⟩,(R Z1900 u69 69),(R Z2618 u59 59)⟩,⟨⟨(R u71 Z732 71),Z3757,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1462,(R Z4125 u107 107),Z1462,Z1462⟩,Z2061,(R u54 Z2770 54)⟩⟩,⟨⟨⟨Z190,Z3231,Z190,Z190⟩,⟨Z965,Z3924,Z965,Z965⟩,Z1620,Z2341⟩,⟨⟨Z446,Z3446,Z446,Z446⟩,⟨(R u7 Z1130 7),(R Z3995 u107 107),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R (R Z1798 u107 107) u115 115),Z2466⟩,⟨⟨Z625,Z3632,Z625,Z625⟩,⟨(R Z1321 u122 122),Z4077,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1944 70),Z2660⟩,⟨⟨Z772,Z3787,Z772,Z772⟩,⟨Z1491,(R Z4141 u115 115),Z1491,Z1491⟩,Z2135,Z2821⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3319,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1001,Z3942,Z1001,Z1001⟩,(R u1 Z1653 1),Z2363⟩,⟨⟨Z481,Z3501,Z481,Z481⟩,⟨Z1176,Z4012,Z1176,Z1176⟩,Z1836,Z2487⟩,⟨⟨(R u70 Z661 70),Z3670,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1391,Z4093,Z1391,Z1391⟩,(R u71 Z1988 71),(R (R Z2697 u115 115) u124 124)⟩,⟨⟨(R u1 Z806 1),Z3825,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1516,(R (R Z4157 u115 115) u127 127),Z1516,Z1516⟩,Z2181,(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u57 Z2928 57),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z880,Z3877,Z880,Z880⟩,Z1544,Z2289⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3378,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1051 u69 69),Z3965,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1722,Z2390⟩,⟨⟨Z565,Z3566,Z565,Z565⟩,⟨Z1215,Z4034,Z1215,Z1215⟩,(R Z1875 u5 5),Z2583⟩,⟨⟨(R u7 Z704 7),Z3722,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1431,(R Z4113 u107 107),Z1431,Z1431⟩,Z2035,(R u54 Z2756 54)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3124 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z929 91),Z3906,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1593,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3425,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1100 70),Z3981,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1749,(R (R Z2434 u107 107) u127 127)⟩,⟨⟨(R Z601 u5 5),Z3610,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1291 u58 58),Z4051,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1909 6),Z2648⟩,⟨⟨Z746,Z3762,Z746,Z746⟩,⟨(R Z1478 u125 125),(R (R Z4129 u107 107) u124 124),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u57 Z2072 57),(R u54 Z2778 54)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3236 u59 59) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z975,(R Z3928 u115 115),Z975,Z975⟩,Z1629,Z2346⟩,⟨⟨Z453,Z3467,Z453,Z453⟩,⟨(R u71 Z1148 71),Z3999,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1805,Z2470⟩,⟨⟨Z633,Z3642,Z633,Z633⟩,⟨(R u123 (R u91 Z1358 91) 123),Z4081,(R u123 (R u91 Z1358 91) 123),(R u123 (R u91 Z1358 91) 123)⟩,Z1958,Z2664⟩,⟨⟨Z781,Z3793,Z781,Z781⟩,⟨Z1496,Z4145,Z1496,Z1496⟩,(R Z2142 u58 58),Z2835⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3323,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1013,Z3946,Z1013,Z1013⟩,Z1661,Z2368⟩,⟨⟨(R u91 Z503 91),Z3512,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1186,Z4016,Z1186,Z1186⟩,Z1841,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z670 70),Z3689,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1395,Z4097,Z1395,Z1395⟩,(R u71 Z1997 71),(R u54 Z2703 54)⟩,⟨⟨(R u65 Z824 65),Z3829,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1520,(R Z4161 u127 127),Z1520,Z1520⟩,(R (R Z2194 u44 44) u59 59),Z2893⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z889,Z3881,Z889,Z889⟩,(R u91 Z1561 91),Z2300⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3385,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1057,Z3969,Z1057,Z1057⟩,Z1730,Z2395⟩,⟨⟨Z574,Z3581,Z574,Z574⟩,⟨(R u57 Z1234 57),(R Z4038 u107 107),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1881,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u71 Z717 71),Z3739,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1445,(R Z4117 u115 115),Z1445,Z1445⟩,Z2043,(R u54 Z2760 54)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3200,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,Z3912,Z952,Z952⟩,(R Z1610 u64 64),Z2332⟩,⟨⟨Z424,Z3433,Z424,Z424⟩,⟨(R u7 Z1116 7),Z3987,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1758,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z609,Z3615,Z609,Z609⟩,⟨(R Z1295 u58 58),Z4055,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1918 6),Z2652⟩,⟨⟨Z755,Z3775,Z755,Z755⟩,⟨Z1482,Z4133,Z1482,Z1482⟩,(R u57 Z2080 57),Z2808⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3306,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z980,Z3932,Z980,Z980⟩,Z1636,Z2354⟩,⟨⟨Z460,Z3473,Z460,Z460⟩,⟨(R u71 Z1155 71),(R Z4003 u115 115),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1822,Z2477⟩,⟨⟨(R u6 Z642 6),Z3653,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u123 (R u91 Z1368 91) 123),Z4085,(R u123 (R u91 Z1368 91) 123),(R u123 (R u91 Z1368 91) 123)⟩,(R u7 Z1968 7),Z2670⟩,⟨⟨Z789,Z3806,Z789,Z789⟩,⟨Z1502,Z4149,Z1502,Z1502⟩,Z2158,(R (R Z2857 u115 115) u127 127)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3331,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1022,Z3952,Z1022,Z1022⟩,Z1693,Z2374⟩,⟨⟨Z527,Z3519,Z527,Z527⟩,⟨Z1193,Z4021,Z1193,Z1193⟩,Z1848,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z677 70),Z3697,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u91 Z1403 91),(R Z4101 u127 127),(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u71 Z2003 71),(R u54 Z2710 54)⟩,⟨⟨Z847,Z3837,Z847,Z847⟩,⟨Z1526,(R Z4165 u124 124),Z1526,Z1526⟩,Z2262,Z2904⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464015 ok2464015)
