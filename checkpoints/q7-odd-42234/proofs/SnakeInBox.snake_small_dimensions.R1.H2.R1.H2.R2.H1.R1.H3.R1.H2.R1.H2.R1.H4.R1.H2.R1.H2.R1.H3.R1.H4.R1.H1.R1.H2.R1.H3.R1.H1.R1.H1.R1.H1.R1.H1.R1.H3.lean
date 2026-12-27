import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1672688 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1153054011731607728) (lf 286739) (lf 286739)) (node (lf 101716168319113) (lf 3187075) (lf 101716168319113) (lf 101716168319113)) (lf 15235326147) (lf 8389353501)) (node (node (lf 117108525703317) (lf 141304359002337) (lf 117108525703317) (lf 117108525703317)) (node (lf 11745452199) (lf 1736788) (lf 11745452199) (lf 11745452199)) (lf 114912455614661) (lf 1153045214564909216)) (node (node (lf 1286173) (lf 3277083) (lf 1286173) (lf 1286173)) (node (lf 846776247694688404) (lf 131956025983066) (lf 846776247694688404) (lf 846776247694688404)) (lf 16040845519) (lf 57731273269289)) (node (node (lf 87650737709102135901454371) (lf 3391829) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139101174472877) (lf 103367511432038939215052822) (lf 9298240007368015970476))) (node (node (node (lf 13423149193) (lf 15168323762) (lf 13423149193) (lf 13423149193)) (node (lf 129204361732267) (lf 92369177608216) (lf 129204361732267) (lf 129204361732267)) (lf 11953868503918762827842) (lf 69825498701903)) (node (node (lf 118208171548823) (lf 141303419248833) (lf 118208171548823) (lf 118208171548823)) (node (lf 11216124826914795126824) (lf 125356808634426) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 58829040083011) (lf 15369789635)) (node (node (lf 2214846487) (lf 3162411) (lf 2214846487) (lf 2214846487)) (node (lf 1531963) (lf 138553901154406) (lf 1531963) (lf 1531963)) (lf 123709085556937) (lf 109412288176132714901618730)) (node (node (lf 55528357437477) (lf 3211615) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705583) (lf 53332287348809) (lf 69826438291535))) (node (node (node (lf 1204243) (lf 8523833435) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 98967321215016) (lf 4094042157) (lf 4094042157)) (lf 1026937276964864197) (lf 123710025162911)) (node (node (lf 84628054252200188107194376) (lf 3178761) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 3959857203) (lf 139650862661696) (lf 3959857203) (lf 3959857203)) (lf 5167996997) (lf 130307497681093)) (node (node (lf 12819095703) (lf 3506491) (lf 12819095703) (lf 12819095703)) (lf 855787295844221082) (lf 6107586627) (lf 59930565189709)) (node (node (lf 1026915284316102818) (lf 3506533) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 35738356162593) (lf 123709622493385) (lf 140203773452495))) (node (node (node (lf 7748434236364146507923) (lf 14093884496544902529118) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1433647) (lf 102266661453876) (lf 1433647) (lf 1433647)) (lf 127008023060679) (lf 1843297)) (node (node (lf 50031738740763) (lf 3326223) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363446580124630417428) (lf 128657088397396) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 6376005711) (lf 108203214782563847118798886)) (node (node (lf 123708011454623) (lf 3227975) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311917) (lf 12544182333624451366932) (lf 132507057873069)) (node (node (lf 126455515504802) (lf 3375473) (lf 126455515504802) (lf 126455515504802)) (lf 7121298999747529801888) (lf 122610245066907) (lf 13577312605488510992464)))) (node (node (node (node (lf 1335443) (lf 974931) (lf 1335443) (lf 1335443)) (node (lf 792726454291169416) (lf 3416479) (lf 792726454291169416) (lf 792726454291169416)) (lf 14161633475) (lf 8389402701)) (node (node (lf 954848893111279762) (lf 17249067201) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 16040452263) (lf 1867876) (lf 16040452263) (lf 16040452263)) (lf 114912455614601) (lf 6913040483)) (node (node (lf 270365) (lf 3424547) (lf 270365) (lf 270365)) (node (lf 35737953542169) (lf 126458870415456) (lf 35737953542169) (lf 35737953542169)) (lf 62127843434569) (lf 62129453998121)) (node (node (lf 15235063971) (lf 3539285) (lf 15235063971) (lf 15235063971)) (lf 7084401006900703232156) (lf 122610110881991) (lf 62129856929895))) (node (node (node (lf 1417373) (lf 17248755897) (lf 1417373) (lf 1417373)) (node (lf 102816082649251) (lf 105563317338136) (lf 102816082649251) (lf 102816082649251)) (lf 125907571876035) (lf 69825364451407)) (node (node (lf 117658348617879) (lf 3195139) (lf 117658348617879) (lf 117658348617879)) (node (lf 106114751783081) (lf 138550948364346) (lf 106114751783081) (lf 106114751783081)) (lf 12175256455500821782594) (lf 15504007331)) (node (node (lf 4228112411) (lf 3457327) (lf 4228112411) (lf 4228112411)) (node (lf 94905178124558541550665754) (lf 139653681234026) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1008921229322191048) (lf 129207851638955)) (node (node (lf 10773348923201055662114) (lf 3408225) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 106115691405471) (lf 53332287332377) (lf 132507192090831))) (node (node (node (lf 1812127763) (lf 8255135803) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 109962437656616) (lf 7315365933) (lf 7315365933)) (lf 47834058006599) (lf 140202699612375)) (node (node (lf 101715094462601) (lf 3326217) (lf 101715094462601) (lf 101715094462601)) (node (lf 3959840787) (lf 123158724870216) (lf 3959840787) (lf 3959840787)) (lf 7315497029) (lf 129757741859012)) (node (node (lf 1318945) (lf 3375425) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 14295916739) (lf 68727060930661)) (node (node (lf 25841275035683) (lf 3424615) (lf 25841275035683) (lf 25841275035683)) (lf 11806208975238779502624) (lf 14564368537) (lf 8855513644349823500462))) (node (node (node (lf 46732801122323) (lf 14093884494345342271550) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449485359) (lf 117659824472116) (lf 7449485359) (lf 7449485359)) (lf 963883583378350274) (lf 6510223393)) (node (node (lf 87421711769747) (lf 3162391) (lf 87421711769747) (lf 87421711769747)) (node (lf 101716973740197) (lf 119861129461846) (lf 101716973740197) (lf 101716973740197)) (lf 7449731143) (lf 127008828350631)) (node (node (lf 864779649745649816) (lf 3424585) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115557187765) (lf 118761551708356) (lf 139104127639757)) (node (node (lf 31339370061861) (lf 3482023) (lf 31339370061861) (lf 31339370061861)) (lf 9445602264933327044768) (lf 122060489244826) (lf 13577312604388730732592)))) (node (node (node (node (lf 1122313) (lf 1007667) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 3539325) (lf 1400875) (lf 1400875)) (lf 46734143692867) (lf 12839366270349736509468)) (node (node (lf 1237015) (lf 17249050849) (lf 1237015) (lf 1237015)) (node (lf 35737416622121) (lf 2064508) (lf 35737416622121) (lf 35737416622121)) (lf 119310502109321) (lf 7181492323)) (node (node (lf 10537361557) (lf 3162407) (lf 10537361557) (lf 10537361557)) (node (lf 12953526453) (lf 139653010145376) (lf 12953526453) (lf 12953526453)) (lf 62128917192777) (lf 59930565173323)) (node (node (lf 12013887651) (lf 3473751) (lf 12013887651) (lf 12013887651)) (lf 9298010295745849426076) (lf 999917878962176150) (lf 69826572574823))) (node (node (node (lf 385055) (lf 1769656) (lf 385055) (lf 385055)) (node (lf 837765199746654370) (lf 119856968712216) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111747322053) (lf 105784551419033653416149022)) (node (node (lf 13745439023113) (lf 3326211) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030833321) (lf 117660629778496) (lf 132503030833321) (lf 132503030833321)) (lf 120410282221763) (lf 1876069)) (node (node (lf 6375858207) (lf 3391797) (lf 6375858207) (lf 6375858207)) (lf 103916399648939) (lf 1728595) (lf 1062978719843958954)) (node (node (lf 99517413499043) (lf 3514795) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866543) (lf 119311441764553) (lf 132507192058031))) (node (node (node (lf 10403094675) (lf 141304224653501) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 123156577386536) (lf 15906218155) (lf 15906218155)) (lf 56630687948871) (lf 140202699579599)) (node (node (lf 101715631349897) (lf 3260685) (lf 101715631349897) (lf 101715631349897)) (node (lf 12550824099) (lf 131954818023496) (lf 12550824099) (lf 12550824099)) (lf 15906480331) (lf 129757741613220)) (node (node (lf 35736342732825) (lf 3506497) (lf 35736342732825) (lf 35736342732825)) (lf 68723839311931) (lf 14430134419) (lf 68727060930605)) (node (node (lf 1324114368627269666) (lf 3178857) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 106115691389105) (lf 8265118743802991411352) (lf 1974385))) (node (node (node (lf 46732801187861) (lf 140203773386943) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243495) (lf 126455917625396) (lf 4228243495) (lf 4228243495)) (lf 1035945575865442498) (lf 123710025179297)) (node (node (lf 120407060603027) (lf 3408153) (lf 120407060603027) (lf 120407060603027)) (node (lf 99517816152213) (lf 128657222615126) (lf 99517816152213) (lf 99517816152213)) (lf 14027448519) (lf 127008761233574)) (node (node (lf 1008911880453062808) (lf 3162443) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 103916399665325) (lf 118761551593620) (lf 132507057823917)) (node (node (lf 89464347826474012186542088) (lf 3391859) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 6644342851) (lf 6510305365) (lf 141303419363537)))) (node (node (node (node (lf 145140367032329) (lf 13651140118577370775602) (lf 145140367032329) (lf 145140367032329)) (node (lf 58827831861283) (lf 3441023) (lf 58827831861283) (lf 58827831861283)) (lf 46734412161093) (lf 69825498701915)) (node (node (lf 1252017190694215698) (lf 141304224555201) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 62125695672361) (lf 116560715481146) (lf 62125695672361) (lf 62125695672361)) (lf 972888033719779464) (lf 7181459491)) (node (node (lf 12684861589) (lf 3424553) (lf 12684861589) (lf 12684861589)) (node (lf 12953526441) (lf 138553766936676) (lf 12953526441) (lf 12953526441)) (lf 123709085573325) (lf 109412288176133265261609002)) (node (node (lf 29139809902627) (lf 3391835) (lf 29139809902627) (lf 29139809902627)) (lf 35738356244511) (lf 1777753) (lf 69826572574767))) (node (node (node (lf 1433759) (lf 8389615723) (lf 1433759) (lf 1433759)) (node (lf 1417261) (lf 128653061865496) (lf 1417261) (lf 1417261)) (lf 954875284611965122) (lf 140202833862875)) (node (node (lf 84628054144109948558278664) (lf 3482023) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1080961229026328744) (lf 126456722931776) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 129207314768067) (lf 13134568226422340206628)) (node (node (lf 14966595743) (lf 3522869) (lf 14966595743) (lf 14966595743)) (lf 105015911276699) (lf 5704933395) (lf 68727060930667)) (node (node (lf 125905692598437) (lf 3375461) (lf 125905692598437) (lf 125905692598437)) (lf 1144019871287689374) (lf 15101272279) (lf 131407411994831))) (node (node (node (lf 12013723795) (lf 16980476092) (lf 12013723795) (lf 12013723795)) (node (lf 12684992677) (lf 131952670539816) (lf 12684992677) (lf 12684992677)) (lf 118210990497987) (lf 9371954918371161194654)) (node (node (lf 7969822190145161576584) (lf 3211535) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661834789) (lf 119860995244116) (lf 33538661834789) (lf 33538661834789)) (lf 1062963875027697860) (lf 61029808365639)) (node (node (lf 10625756950164884652056) (lf 3178821) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 68723570860077) (lf 1744981) (lf 110016824868412175078228012)) (node (node (lf 127005338427555) (lf 3441003) (lf 127005338427555) (lf 127005338427555)) (lf 106115557171361) (lf 6107586587) (lf 62129856716849))) (node (node (node (lf 99516339626131) (lf 1153061708313116862) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 139650057355316) (lf 11879702699) (lf 11879702699)) (lf 99135754527527676485877828) (lf 123709622460577)) (node (node (lf 120409073901723) (lf 3522841) (lf 120409073901723) (lf 120409073901723)) (node (lf 103915996881045) (lf 123159932829786) (lf 103915996881045) (lf 103915996881045)) (lf 14966972619) (lf 57731273498697)) (node (node (lf 2886000675) (lf 3178833) (lf 2886000675) (lf 2886000675)) (lf 139100906021021) (lf 52232641372183) (lf 139104127590573)) (node (node (lf 101716168335525) (lf 3539315) (lf 101716168335525) (lf 101716168335525)) (lf 97322144410151951708749891) (lf 6107603021) (lf 1153054011731837136))))) (node (node (node (node (node (lf 548883) (lf 1153054011597390000) (lf 548883) (lf 548883)) (node (lf 101716705222793) (lf 3219847) (lf 101716705222793) (lf 101716705222793)) (lf 13624729795) (lf 6510256205)) (node (node (lf 117110136316053) (lf 141304359002305) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226795) (lf 1753174) (lf 12819226795) (lf 12819226795)) (lf 119310502125765) (lf 1153045214564843680)) (node (node (lf 2214830107) (lf 3178785) (lf 2214830107) (lf 2214830107)) (node (lf 846777897163456660) (lf 138553095848026) (lf 846777897163456660) (lf 846777897163456660)) (lf 8781650092566125297862) (lf 62129454227529)) (node (node (lf 11208532131) (lf 3424597) (lf 11208532131) (lf 11208532131)) (lf 139101174472861) (lf 103367511432038389123694614) (lf 9298226494919463764140))) (node (node (node (lf 368669) (lf 8523800679) (lf 368669) (lf 368669)) (node (lf 102815948431523) (lf 98966247473176) (lf 102815948431523) (lf 102815948431523)) (lf 11953940561512800755778) (lf 69825498701855)) (node (node (lf 118208171532435) (lf 9482770506746634698944) (lf 118208171532435) (lf 118208171532435)) (node (lf 11216124835161333678124) (lf 126456320278586) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 58829979623499) (lf 15369789603)) (node (node (lf 4228128799) (lf 3195179) (lf 4228128799) (lf 4228128799)) (node (lf 34638710399019) (lf 139653412798566) (lf 34638710399019) (lf 34638710399019)) (lf 132505178579145) (lf 131407546245323)) (node (node (lf 55528894308389) (lf 3318163) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705567) (lf 53332287348761) (lf 69826438291503))) (node (node (node (lf 1543675923) (lf 8523833403) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 1376296) (lf 7315267629) (lf 7315267629)) (lf 1630279) (lf 140202833862863)) (node (node (lf 84122774184073) (lf 3211529) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187619) (lf 116561655005256) (lf 3557187619) (lf 3557187619)) (lf 5436448837) (lf 130307497681061)) (node (node (lf 14966579351) (lf 3522875) (lf 14966579351) (lf 14966579351)) (lf 855787295844155546) (lf 6107586579) (lf 59930565189677)) (node (node (lf 1026919682631049378) (lf 3539301) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 35737953509409) (lf 15101272277) (lf 140203773452463))) (node (node (node (lf 1220629) (lf 14093884496544902529086) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 105565196386356) (lf 3288719403) (lf 3288719403)) (lf 127007486173379) (lf 6510338129)) (node (node (lf 50031738707987) (lf 3178773) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464594523139899412) (lf 131955623329876) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 7449747535) (lf 108203214755541699262988326)) (node (node (lf 123705863938201) (lf 3342663) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311901) (lf 119311307530437) (lf 139104127639781)) (node (node (lf 1384489) (lf 3408241) (lf 1384489) (lf 1384489)) (lf 9445602264933595545776) (lf 122610245001371) (lf 13577312605488510992432)))) (node (node (node (node (lf 1597587) (lf 974899) (lf 1597587) (lf 1597587)) (node (lf 828755251310133384) (lf 3441021) (lf 828755251310133384) (lf 828755251310133384)) (lf 15235375299) (lf 8389402653)) (node (node (lf 954862087250813074) (lf 141304358904001) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16040583343) (lf 1884262) (lf 16040583343) (lf 16040583343)) (lf 119310502125705) (lf 7181475939)) (node (node (lf 237589) (lf 3195173) (lf 237589) (lf 237589)) (node (lf 31339638497305) (lf 128657893703776) (lf 31339638497305) (lf 31339638497305)) (lf 62128917192783) (lf 13282160193960348811304)) (node (node (lf 11476983971) (lf 3359063) (lf 11476983971) (lf 11476983971)) (lf 9298023808194401697964) (lf 122610110881943) (lf 69826572574827))) (node (node (node (lf 1679517) (lf 2097368) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 109961363914776) (lf 129204361715875) (lf 129204361715875)) (lf 117111747289283) (lf 69825364451359)) (node (node (lf 117658348609682) (lf 3219847) (lf 117658348609682) (lf 117658348609682)) (node (lf 132503030849705) (lf 139650460008506) (lf 132503030849705) (lf 132503030849705)) (lf 12175328513094859710530) (lf 15772442819)) (node (node (lf 6375596059) (lf 3178801) (lf 6375596059) (lf 6375596059)) (node (lf 94905178124558541550600218) (lf 138554572243056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 1080978823360118984) (lf 1071986469458690250)) (node (node (lf 10773348927599370608674) (lf 3440993) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 140200686117051) (lf 48933972287513) (lf 132507192090799))) (node (node (node (lf 5570224147) (lf 114248139091603012690067514) (lf 5570224147) (lf 5570224147)) (node (lf 11879686315) (lf 116559507521576) (lf 11879686315) (lf 11879686315)) (lf 56630151028807) (lf 122610245099679)) (node (node (lf 101715094446217) (lf 3178765) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550840499) (lf 125357748158536) (lf 12550840499) (lf 12550840499)) (lf 893005) (lf 129757741858980)) (node (node (lf 35736342749209) (lf 3408193) (lf 35736342749209) (lf 35736342749209)) (lf 35738222026805) (lf 14295916691) (lf 62129722662989)) (node (node (lf 56627600613411) (lf 3457383) (lf 56627600613411) (lf 56627600613411)) (lf 11806208975238511067168) (lf 15101272265) (lf 9372026984762365821102))) (node (node (node (lf 29139004497941) (lf 115457101795695841518534718) (lf 29139004497941) (lf 29139004497941)) (node (lf 3154468903) (lf 119858847760436) (lf 3154468903) (lf 3154468903)) (lf 1035941177416278210) (lf 12986944728738332016672)) (node (node (lf 102815008792731) (lf 3211543) (lf 102815008792731) (lf 102815008792731)) (node (lf 101716973740181) (lf 123159664394326) (lf 101716973740181) (lf 101716973740181)) (lf 7449862223) (lf 131407143297191)) (node (node (lf 1008894837821505688) (lf 3457353) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 106115557187757) (lf 118761551708308) (lf 139104127639725)) (node (node (lf 57727649128485) (lf 3506545) (lf 57727649128485) (lf 57727649128485)) (lf 9445602263833815416992) (lf 122060489179290) (lf 141303419363565)))) (node (node (node (node (lf 40134926082057) (lf 811091) (lf 40134926082057) (lf 40134926082057)) (node (lf 58827831877675) (lf 3359103) (lf 58827831877675) (lf 58827831877675)) (lf 55530236715075) (lf 12839492374438240419868)) (node (node (lf 47830433718291) (lf 17249050817) (lf 47830433718291) (lf 47830433718291)) (node (lf 62125695688745) (lf 2080894) (lf 62125695688745) (lf 62125695688745)) (lf 972891882211819716) (lf 6913024067)) (node (node (lf 12684861595) (lf 3227943) (lf 12684861595) (lf 12684861595)) (node (lf 101716973658265) (lf 126459138850916) (lf 101716973658265) (lf 101716973658265)) (lf 12396644407632502292552) (lf 59930565173291)) (node (node (lf 15235113123) (lf 3490135) (lf 15235113123) (lf 15235113123)) (lf 9298023808193998979228) (lf 972895731106496662) (lf 62129856897103))) (node (node (node (lf 647199) (lf 17181638840) (lf 647199) (lf 647199)) (node (lf 1053937981860438178) (lf 123155503644696) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840344261) (lf 105785658228184424664121374)) (node (node (lf 31337759301653) (lf 3350935) (lf 31337759301653) (lf 31337759301653)) (node (lf 132504104607917) (lf 119859653066816) (lf 132504104607917) (lf 132504104607917)) (lf 129207314784459) (lf 59930162520101)) (node (node (lf 10805829787) (lf 3424565) (lf 10805829787) (lf 10805829787)) (lf 103916399648923) (lf 5839167571) (lf 1071985919098699946)) (node (node (lf 125905692565667) (lf 3539297) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866527) (lf 14564384981) (lf 140203907735759))) (node (node (node (lf 12013707411) (lf 17181941996) (lf 12013707411) (lf 12013707411)) (node (lf 11879686309) (lf 125355600674856) (lf 11879686309) (lf 11879686309)) (lf 12027664488512367419458) (lf 140202699579551)) (node (node (lf 6789122479188201341064) (lf 3293453) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824083) (lf 138551887888456) (lf 12550824083) (lf 12550824083)) (lf 14027432133) (lf 1892455)) (node (node (lf 53330676293661) (lf 3522881) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504365) (lf 14698569923) (lf 68726792429645)) (node (node (lf 96218610196643) (lf 3309929) (lf 96218610196643) (lf 96218610196643)) (lf 106115691389089) (lf 1794139) (lf 62129856946281))) (node (node (node (lf 10182981046451145187346) (lf 140754603065566) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7449468967) (lf 128654940913716) (lf 7449468967) (lf 7449468967)) (lf 1646665) (lf 141302345490641)) (node (node (lf 120409073885339) (lf 3424537) (lf 120409073885339) (lf 120409073885339)) (node (lf 103916265447589) (lf 131955757547606) (lf 103916265447589) (lf 103916265447589)) (lf 14966989007) (lf 130857387475110)) (node (node (lf 1335331) (lf 3195211) (lf 1335331) (lf 1335331)) (lf 103916399665309) (lf 1761367) (lf 139104396091597)) (node (node (lf 89464347826477860678582280) (lf 3424627) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 5033746499) (lf 6510305357) (lf 141303419363505)))) (node (node (node (node (lf 110512261243017) (lf 1859795) (lf 110512261243017) (lf 110512261243017)) (node (lf 10994520702001000833058) (lf 3473791) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 55530505183301) (lf 53332690001999)) (node (node (lf 1252047977422446610) (lf 17248952545) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 62126769446957) (lf 117660227125306) (lf 62126769446957) (lf 62126769446957)) (lf 972891882211819656) (lf 106993846205060452603936802)) (node (node (lf 846764701413228692) (lf 3457321) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953526425) (lf 139653278580836) (lf 12953526425) (lf 12953526425)) (lf 123709085573321) (lf 109411845445267746617638954)) (node (node (lf 55528088969251) (lf 3195229) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956091) (lf 53332287348821) (lf 69826438324327))) (node (node (node (lf 1695903) (lf 8389615707) (lf 1695903) (lf 1695903)) (node (lf 3288703019) (lf 131951596797976) (lf 3288703019) (lf 3288703019)) (lf 1026932878649893058) (lf 123710025195679)) (node (node (lf 84628054252200188107210772) (lf 3514795) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1080969475564880044) (lf 128655746220096) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 981897982156300482) (lf 13134550210374361710628)) (node (node (lf 10671579287) (lf 3359035) (lf 10671579287) (lf 10671579287)) (lf 102816351084699) (lf 6107619411) (lf 62129722712141)) (node (node (lf 125906229469349) (lf 3391845) (lf 125906229469349) (lf 125906229469349)) (lf 1144019871287591070) (lf 14564384969) (lf 131407411994799))) (node (node (node (lf 14161207443) (lf 140754468831420) (lf 14161207443) (lf 14161207443)) (node (lf 15906218149) (lf 138549740404776) (lf 15906218149) (lf 15906218149)) (lf 127007083520195) (lf 9371954918371161129118)) (node (node (lf 7969822190145161560200) (lf 3244303) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 29140480991253) (lf 123159530176596) (lf 29140480991253) (lf 29140480991253)) (lf 1695823) (lf 61029808365607)) (node (node (lf 10625756967207516225564) (lf 3195205) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 35738221977645) (lf 5704933397) (lf 132507057873125)) (node (node (lf 95668787273890) (lf 3457387) (lf 95668787273890) (lf 95668787273890)) (lf 141300197728441) (lf 6107521051) (lf 62129722695761))) (node (node (node (lf 117108525670547) (lf 140203706269886) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 1523770) (lf 11879702695) (lf 11879702695)) (lf 99135754527523827993837576) (lf 141302345375905)) (node (node (lf 120409073868947) (lf 3162395) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163571364) (lf 125358956118106) (lf 846777897163571364) (lf 846777897163571364)) (lf 16040714443) (lf 57731273498665)) (node (node (lf 3422871587) (lf 3211601) (lf 3422871587) (lf 3422871587)) (lf 106115557138605) (lf 103367511432038939215151174) (lf 9298240007368016167116)) (node (node (lf 101716705222823) (lf 3252619) (lf 101716705222823) (lf 101716705222823)) (lf 13356277955) (lf 8389353557) (lf 1153054011731837104))))) (node (node (node (node (node (lf 548899) (lf 1007735) (lf 548899) (lf 548899)) (node (lf 6789194545579406164104) (lf 3375485) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14161600707) (lf 8389402709)) (node (node (lf 117110136348821) (lf 17249067249) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 1785946) (lf 16040452267) (lf 16040452267)) (lf 110514274869385) (lf 1153045214162190496)) (node (node (lf 1946378261) (lf 3211553) (lf 1946378261) (lf 1946378261)) (node (lf 1515577) (lf 139652607492186) (lf 1515577) (lf 1515577)) (lf 1712209) (lf 62129454227497)) (node (node (lf 11476967587) (lf 3473749) (lf 11476967587) (lf 11476967587)) (lf 139100905971885) (lf 122610110882003) (lf 9298240007367613317292))) (node (node (node (lf 630829) (lf 8523800663) (lf 630829) (lf 630829)) (node (lf 129204227498147) (lf 1245208) (lf 129204227498147) (lf 129204227498147)) (lf 11953940565911115702338) (lf 52232909938767)) (node (node (lf 86871620378770) (lf 3162371) (lf 86871620378770) (lf 86871620378770)) (node (lf 97318524526761) (lf 128655343566906) (lf 97318524526761) (lf 97318524526761)) (lf 50033081278531) (lf 15772475619)) (node (node (lf 6375612447) (lf 3260715) (lf 6375612447) (lf 6375612447)) (node (lf 34638576050203) (lf 131957099724906) (lf 34638576050203) (lf 34638576050203)) (lf 132506252353741) (lf 131407546245291)) (node (node (lf 55528894341157) (lf 3342687) (lf 55528894341157) (lf 55528894341157)) (lf 11732417495893935505438) (lf 48934106505241) (lf 132507192090855))) (node (node (node (lf 1812111379) (lf 8255266907) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 102265856147496) (lf 4094009381) (lf 4094009381)) (lf 47833655337027) (lf 140202833862815)) (node (node (lf 101715094462613) (lf 3227913) (lf 101715094462613) (lf 101715094462613)) (node (lf 3557187603) (lf 117661166649416) (lf 3557187603) (lf 3557187603)) (lf 663629) (lf 125909316706469)) (node (node (lf 14966841503) (lf 3162431) (lf 14966841503) (lf 14966841503)) (lf 846779546229620890) (lf 14430150867) (lf 68726792478797)) (node (node (lf 1026919682631073957) (lf 3359079) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 11806208975238779568176) (lf 123709622493337) (lf 9372026984762366017742))) (node (node (node (lf 29138736029715) (lf 14093884496544902398014) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 109963242962996) (lf 3288719399) (lf 3288719399)) (lf 127008023044291) (lf 6510338081)) (node (node (lf 10404224882845128286226) (lf 3227925) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11363464596172608667668) (lf 138552693194836) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5302214727) (lf 108203214782563297027211302)) (node (node (lf 123708011454621) (lf 3375433) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810925) (lf 119311307530389) (lf 130307900350669)) (node (node (lf 26940786663461) (lf 3441009) (lf 26940786663461) (lf 26940786663461)) (lf 9445602264933595545760) (lf 120410684874907) (lf 13577312605488510795824)))) (node (node (node (node (lf 1597603) (lf 1007715) (lf 1597603) (lf 1597603)) (node (lf 828759099802173576) (lf 3473789) (lf 828759099802173576) (lf 828759099802173576)) (lf 8338874188302428700867) (lf 8389304397)) (node (node (lf 954862087519248530) (lf 141304358772929) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8781505959783715651750) (lf 1917034) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 119311039013061) (lf 6778806339)) (node (node (lf 499741) (lf 3227941) (lf 499741) (lf 499741)) (node (lf 35737953443865) (lf 131956428636256) (lf 35737953443865) (lf 35737953443865)) (lf 62127843418185) (lf 13282160193960214593576)) (node (node (lf 12013854883) (lf 3408215) (lf 12013854883) (lf 12013854883)) (lf 9298023808194401697948) (lf 122609976533143) (lf 62129856929871))) (node (node (node (lf 1679533) (lf 2097336) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 116558433779736) (lf 129205167055019) (lf 129205167055019)) (lf 125907840311491) (lf 69825364418639)) (node (node (lf 1253401) (lf 3227907) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 109964048269376) (lf 132504104607919) (lf 132504104607919)) (lf 12175328519692063703115) (lf 15772442787)) (node (node (lf 4228112407) (lf 3211569) (lf 4228112407) (lf 4228112407)) (node (lf 94905178115550791936065562) (lf 139654083887216) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 1080987069898670284) (lf 1071986469458690218)) (node (node (lf 99517145063587) (lf 3473761) (lf 99517145063587) (lf 99517145063587)) (lf 140200686117039) (lf 53332287234073) (lf 140203907735783))) (node (node (node (lf 5570256915) (lf 2072701) (lf 5570256915) (lf 5570256915)) (node (lf 11611234469) (lf 117659019165736) (lf 11611234469) (lf 11611234469)) (lf 56630687899719) (lf 140202699612367)) (node (node (lf 119307280490633) (lf 3195149) (lf 119307280490633) (lf 119307280490633)) (node (lf 12148170915) (lf 126457259802696) (lf 12148170915) (lf 12148170915)) (lf 14027432139) (lf 125909249589412)) (node (node (lf 53328528793625) (lf 3440961) (lf 53328528793625) (lf 53328528793625)) (lf 35738222026797) (lf 14698602707) (lf 62129722662957)) (node (node (lf 56628003282983) (lf 3506535) (lf 56628003282983) (lf 56628003282983)) (lf 11806208974138999439392) (lf 15101272217) (lf 9372026984762097385646))) (node (node (node (lf 46731190542357) (lf 141304358887647) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243499) (lf 123157382692916) (lf 4228243499) (lf 4228243499)) (lf 1035945575462789314) (lf 123710025179345)) (node (node (lf 120407194837147) (lf 3277079) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996995749) (lf 125358687682646) (lf 103915996995749) (lf 103915996995749)) (lf 100949364644900102929465414) (lf 130857387704518)) (node (node (lf 1008911880453079196) (lf 3490121) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 106115557187741) (lf 972894631594852500) (lf 139104396091621)) (node (node (lf 57728185999397) (lf 3539313) (lf 57728185999397) (lf 57728185999397)) (lf 4765294659) (lf 120410617757850) (lf 132507192107217)))) (node (node (node (node (lf 145138219417609) (lf 811059) (lf 145138219417609) (lf 145138219417609)) (node (lf 32438747488291) (lf 3383707) (lf 32438747488291) (lf 32438747488291)) (lf 55530505150531) (lf 1826911)) (node (node (lf 47830836387863) (lf 141304224686305) (lf 47830836387863) (lf 47830836387863)) (node (lf 62126769446959) (lf 105565599039546) (lf 62126769446959) (lf 62126769446959)) (lf 7969930299079227113608) (lf 6913024035)) (node (node (lf 10805813397) (lf 3375401) (lf 10805813397) (lf 10805813397)) (node (lf 12416622761) (lf 128658162139236) (lf 12416622761) (lf 12416622761)) (lf 12396716465226540220488) (lf 61030076801067)) (node (node (lf 8338730055520019054755) (lf 3539287) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1564735) (lf 999917878962077846) (lf 62129856897071))) (node (node (node (lf 647215) (lf 17181638840) (lf 647215) (lf 647215)) (node (lf 1053944579064430763) (lf 125354526933016) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125908377215173) (lf 123710025195735)) (node (node (lf 31338296188949) (lf 3416479) (lf 31338296188949) (lf 31338296188949)) (node (lf 132504104607913) (lf 123158187999296) (lf 132504104607913) (lf 132504104607913)) (lf 120410416439491) (lf 59930162274341)) (node (node (lf 10805829783) (lf 3473717) (lf 10805829783) (lf 10805829783)) (lf 103916399583387) (lf 6107603027) (lf 1941613)) (node (node (lf 125906229436579) (lf 3195235) (lf 125906229436579) (lf 125906229436579)) (lf 864796144299262110) (lf 119311441764505) (lf 140203907735727))) (node (node (node (lf 14161191059) (lf 140754468831420) (lf 14161191059) (lf 14161191059)) (node (lf 12685025453) (lf 126455112319016) (lf 12685025453) (lf 12685025453)) (lf 12027736546106405347394) (lf 9371954918371161194702)) (node (node (lf 7969714099905612644488) (lf 3326221) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 837768498751226002) (lf 139651399532616) (lf 837768498751226002) (lf 837768498751226002)) (lf 15906513101) (lf 61029942616163)) (node (node (lf 53330676293657) (lf 3547567) (lf 53330676293657) (lf 53330676293657)) (lf 33539064504349) (lf 14698569875) (lf 68726792429613)) (node (node (lf 127004935774371) (lf 3359083) (lf 127004935774371) (lf 127004935774371)) (lf 141300197744825) (lf 6376087627) (lf 62129856946257))) (node (node (node (lf 99516071190675) (lf 140754603065534) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449600047) (lf 131953475846196) (lf 7449600047) (lf 7449600047)) (lf 44535120453701) (lf 123710025113761)) (node (node (lf 102815008776339) (lf 3473689) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916265447573) (lf 138552827412566) (lf 103916265447573) (lf 103916265447573)) (lf 16040730831) (lf 1071983720075411622)) (node (node (lf 2617548835) (lf 3342667) (lf 2617548835) (lf 2617548835)) (lf 139100906021045) (lf 52232775721043) (lf 139104396091565)) (node (node (lf 89464347826477860678565896) (lf 3473779) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 5570617411) (lf 8389402715) (lf 132507191877809)))) (node (node (node (node (lf 11275534473) (lf 1859763) (lf 11275534473) (lf 11275534473)) (node (lf 10994736874783114616866) (lf 3506559) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 55531042054213) (lf 69825498701911)) (node (node (lf 87421443301523) (lf 17248952513) (lf 87421443301523) (lf 87421443301523)) (node (lf 62126769446953) (lf 119859250413626) (lf 62126769446953) (lf 62126769446953)) (lf 972891882211803272) (lf 15504023779)) (node (node (lf 1302559) (lf 3506473) (lf 1302559) (lf 1302559)) (node (lf 12416524441) (lf 128658296356966) (lf 12416524441) (lf 12416524441)) (lf 132505178595529) (lf 109412288176133265261412394)) (node (node (lf 55528894275619) (lf 3277149) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956079) (lf 48934106603593) (lf 69826438324303))) (node (node (node (lf 1695919) (lf 8389615675) (lf 1695919) (lf 1695919)) (node (lf 3020251173) (lf 138548666662936) (lf 3020251173) (lf 3020251173)) (lf 1026937276696404162) (lf 123710025162959)) (node (node (lf 84628054252196339615170568) (lf 3547567) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1080969475564863656) (lf 131954281152576) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1053955576194228418) (lf 13134568224772871192612)) (node (node (lf 12819095707) (lf 3391803) (lf 12819095707) (lf 12819095707)) (lf 7010609527555859234970) (lf 5839151171) (lf 62129722712109)) (node (node (lf 125906229502117) (lf 3424613) (lf 125906229502117) (lf 125906229502117)) (lf 1144019321196232862) (lf 119311441666201) (lf 140203773485263))) (node (node (node (lf 12013756563) (lf 2089087) (lf 12013756563) (lf 12013756563)) (node (lf 15906349229) (lf 139649252048936) (lf 15906349229) (lf 15906349229)) (lf 118211393167559) (lf 9371954918370892693662)) (node (node (lf 1269787) (lf 3260687) (lf 1269787) (lf 1269787)) (node (lf 11363464596172608782372) (lf 125358553464916) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 5436465227) (lf 61029808136231)) (node (node (lf 123705863954589) (lf 3227973) (lf 123705863954589) (lf 123705863954589)) (lf 35738221977629) (lf 5973385237) (lf 139104396091627)) (node (node (lf 126455112851618) (lf 3309933) (lf 126455112851618) (lf 126455112851618)) (lf 141300197728433) (lf 104576584825607806998102042) (lf 62129722499121))) (node (node (node (lf 117110136283283) (lf 17249067261) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 1572928) (lf 12819243183) (lf 12819243183)) (lf 99135754527527676485877768) (lf 1153045214564909264)) (node (node (lf 837756402579759250) (lf 3195163) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163571348) (lf 126458467762266) (lf 846777897163571348) (lf 846777897163571348)) (lf 14966972615) (lf 62129454243913)) (node (node (lf 3422904355) (lf 3342673) (lf 3422904355) (lf 3422904355)) (lf 106115557138589) (lf 103367511432038939215151126) (lf 9298240007368016167084)) (node (node (lf 101716168335497) (lf 3449251) (lf 101716168335497) (lf 101716168335497)) (lf 13624713411) (lf 6107602973) (lf 1085498367919390896))))) (node (node (node (node (node (lf 141841429446674) (lf 974947) (lf 141841429446674) (lf 141841429446674)) (node (lf 828759099802173604) (lf 3391869) (lf 828759099802173604) (lf 828759099802173604)) (lf 15235342531) (lf 6510256157)) (node (node (lf 810733705035423890) (lf 17249067233) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12819226791) (lf 1835104) (lf 12819226791) (lf 12819226791)) (lf 119311039013063) (lf 1859683)) (node (node (lf 237595) (lf 3277089) (lf 237595) (lf 237595)) (node (lf 35737953542185) (lf 125359358771296) (lf 35737953542185) (lf 35737953542185)) (lf 53331750412361) (lf 57731139051561)) (node (node (lf 12013838499) (lf 3490133) (lf 12013838499) (lf 12013838499)) (lf 139100905971869) (lf 119311441748167) (lf 1957999))) (node (node (node (lf 147339658756124) (lf 7986798679) (lf 147339658756124) (lf 147339658756124)) (node (lf 129205167038635) (lf 102264782405656) (lf 129205167038635) (lf 129205167038635)) (lf 117111478853827) (lf 69825364451415)) (node (node (lf 117657945956498) (lf 3187075) (lf 117657945956498) (lf 117657945956498)) (node (lf 106114751783085) (lf 131953878499386) (lf 106114751783085) (lf 106114751783085)) (lf 58829979639883) (lf 15504007363)) (node (node (lf 2080595991) (lf 3309867) (lf 2080595991) (lf 2080595991)) (node (lf 94905178124558541550665770) (lf 138554169589866) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 132506252353737) (lf 130307900137643)) (node (node (lf 10773132750418941878306) (lf 3375457) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115691405487) (lf 53332287332425) (lf 140203907735787))) (node (node (node (lf 5570207763) (lf 8255266875) (lf 5570207763) (lf 5570207763)) (node (lf 7315234853) (lf 105564391079976) (lf 7315234853) (lf 7315234853)) (lf 56629748359235) (lf 122610245099727)) (node (node (lf 101715631349911) (lf 3293449) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959840803) (lf 119860189937736) (lf 3959840803) (lf 3959840803)) (lf 630853) (lf 130307497435301)) (node (node (lf 8191210140627843104918) (lf 3350935) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855786745484361882) (lf 14698586323) (lf 68726792478765)) (node (node (lf 1368103) (lf 3408231) (lf 1368103) (lf 1368103)) (lf 11806208975238779568160) (lf 14564368585) (lf 9372026984762366017710))) (node (node (node (lf 46730922074131) (lf 14093884496544365527102) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 116560312827956) (lf 4228259887) (lf 4228259887)) (lf 127008023109831) (lf 53332689952801)) (node (node (lf 10404368998033204142098) (lf 3277077) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447603) (lf 139652204838996) (lf 103916265447603) (lf 103916265447603)) (lf 6375989319) (lf 131407143526567)) (node (node (lf 123708011454617) (lf 3408201) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810909) (lf 119311307415701) (lf 130307900350637)) (node (node (lf 22542605918217) (lf 3457393) (lf 22542605918217) (lf 22542605918217)) (lf 9445602264933595480224) (lf 122060489244874) (lf 13577312605488242360368)))) (node (node (node (node (lf 13020446866) (lf 1007699) (lf 13020446866) (lf 13020446866)) (node (lf 828759099802157192) (lf 3506557) (lf 828759099802157192) (lf 828759099802157192)) (lf 1613893) (lf 8389304349)) (node (node (lf 954862087519273109) (lf 17249050865) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1450033) (lf 1966192) (lf 1450033) (lf 1450033)) (lf 114912455598217) (lf 6778806307)) (node (node (lf 10805813403) (lf 3309861) (lf 10805813403) (lf 10805813403)) (node (lf 106115288703145) (lf 138553498501216) (lf 106115288703145) (lf 106115288703145)) (lf 62128917192781) (lf 1925227)) (node (node (lf 15235080355) (lf 3424599) (lf 15235080355) (lf 15235080355)) (lf 9298023808194401632412) (lf 999917878962176198) (lf 62129856929839))) (node (node (node (lf 13691617436) (lf 17181638840) (lf 13691617436) (lf 13691617436)) (node (lf 129205167022243) (lf 117657945423896) (lf 129205167022243) (lf 129205167022243)) (lf 125908377182403) (lf 69825364418591)) (node (node (lf 18143619768341) (lf 3260675) (lf 18143619768341) (lf 18143619768341)) (node (lf 106114751766697) (lf 116561118134336) (lf 106114751766697) (lf 106114751766697)) (lf 120410416455883) (lf 8634112179769926238370)) (node (node (lf 6375596055) (lf 3375413) (lf 6375596055) (lf 6375596055)) (node (lf 105016045559963) (lf 139654889193596) (lf 105016045559963) (lf 105016045559963)) (lf 1080987069898670280) (lf 1071986469458493610)) (node (node (lf 125905424130211) (lf 3490145) (lf 125905424130211) (lf 125905424130211)) (lf 140200686117023) (lf 123709622509781) (lf 132507192058063))) (node (node (node (lf 10134659219) (lf 1711436586065690684) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 119858042454056) (lf 12684992683) (lf 12684992683)) (lf 56630687883331) (lf 140202699612319)) (node (node (lf 119309428007061) (lf 3244301) (lf 119309428007061) (lf 119309428007061)) (node (lf 12148170899) (lf 128656283091016) (lf 12148170899) (lf 12148170899)) (lf 13758980293) (lf 1062975421309026468)) (node (node (lf 53330676293663) (lf 3473729) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026781) (lf 14430134467) (lf 68727060930637)) (node (node (lf 1324083581899038754) (lf 3539303) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 106115691421881) (lf 14564270233) (lf 9372022478413690945710))) (node (node (node (lf 46732801155093) (lf 141304358887615) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468971) (lf 125356405981236) (lf 7449468971) (lf 7449468971)) (lf 1035945575865450695) (lf 141302345490649)) (node (node (lf 102814874558611) (lf 3375385) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996995733) (lf 126458199326806) (lf 103915996995733) (lf 103915996995733)) (lf 14027448523) (lf 130857387704486)) (node (node (lf 1008911880453079192) (lf 3539273) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 139101174472891) (lf 117112082825364) (lf 132507057823949)) (node (node (lf 89464347826477860678582308) (lf 3359091) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5033730115) (lf 999919527894007962) (lf 132507192107185)))) (node (node (node (node (lf 145140366901257) (lf 679987) (lf 145140366901257) (lf 145140366901257)) (node (lf 58827831894059) (lf 3408255) (lf 58827831894059) (lf 58827831894059)) (lf 55531042021443) (lf 53332690034775)) (node (node (lf 47830836371475) (lf 141304224686273) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737416605737) (lf 109963645616186) (lf 35737416605737) (lf 35737416605737)) (lf 936859236700815496) (lf 7181459523)) (node (node (lf 12684894365) (lf 3408169) (lf 12684894365) (lf 12684894365)) (node (lf 12416622745) (lf 131956697071716) (lf 12416622745) (lf 12416622745)) (lf 12396716473473078771788) (lf 109412288176133265261609034)) (node (node (lf 1351717) (lf 3359067) (lf 1351717) (lf 1351717)) (lf 35738356244527) (lf 999917328870719638) (lf 69826572574799))) (node (node (node (lf 148439304618014) (lf 8523849851) (lf 148439304618014) (lf 148439304618014)) (node (lf 1053944578930204834) (lf 126454038577176) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 125908377247941) (lf 123710025195727)) (node (node (lf 48929945329673) (lf 3449251) (lf 48929945329673) (lf 48929945329673)) (node (lf 864788446912544936) (lf 125357211287616) (lf 864788446912544936) (lf 864788446912544936)) (lf 129207314800843) (lf 13134568226422340206660)) (node (node (lf 12819112095) (lf 3506485) (lf 12819112095) (lf 12819112095)) (lf 105015911276715) (lf 5704933443) (lf 62129722712165)) (node (node (lf 99517413531813) (lf 3228003) (lf 99517413531813) (lf 99517413531813)) (lf 1144019871287689390) (lf 123709622509769) (lf 140203773485287))) (node (node (node (lf 10403111059) (lf 17181941948) (lf 10403111059) (lf 10403111059)) (node (lf 15906250925) (lf 128654135607336) (lf 15906250925) (lf 15906250925)) (lf 113812943986883) (lf 8265145767599913156766)) (node (node (lf 7969822186296669536392) (lf 3162383) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482805) (lf 117661971955796) (lf 1482805) (lf 1482805)) (lf 15906480325) (lf 57731273482311)) (node (node (lf 10625612834976808796184) (lf 3391811) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 68723570860085) (lf 8043744303020015894674) (lf 110016382146554406048989228)) (node (node (lf 127005338443943) (lf 3391851) (lf 127005338443943) (lf 127005338443943)) (lf 106115691323553) (lf 6376087579) (lf 62129856946225))) (node (node (node (lf 117108257235091) (lf 140754602934462) (lf 117108257235091) (lf 117108257235091)) (node (lf 91277957943850287122169894) (lf 138550545711156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 57729259987013) (lf 141302345490593)) (node (node (lf 120407194820755) (lf 3490073) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973625493) (lf 139652339056726) (lf 101716973625493) (lf 101716973625493)) (lf 13893198023) (lf 62129454243941)) (node (node (lf 2885984291) (lf 3457359) (lf 2885984291) (lf 2885984291)) (lf 139100906021037) (lf 52232641470487) (lf 139104127590605)) (node (node (lf 97318121824421) (lf 3506547) (lf 97318121824421) (lf 97318121824421)) (lf 6644359235) (lf 6510305309) (lf 132507057660081)))) (node (node (node (node (lf 13423018121) (lf 1728691) (lf 13423018121) (lf 13423018121)) (node (lf 102816082665643) (lf 3539327) (lf 102816082665643) (lf 102816082665643)) (lf 55531042086981) (lf 53332690001951)) (node (node (lf 118207768879251) (lf 17248821441) (lf 118207768879251) (lf 118207768879251)) (node (lf 11215908654132681343016) (lf 123157785346106) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1663051) (lf 15772459235)) (node (node (lf 2214846491) (lf 3522857) (lf 2214846491) (lf 2214846491)) (node (lf 864792845361676440) (lf 131956831289446) (lf 864792845361676440) (lf 864792845361676440)) (lf 132506252353743) (lf 109412288167125515646877738)) (node (node (lf 29140078370853) (lf 3342685) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956063) (lf 48934106603545) (lf 69826438324271))) (node (node (node (lf 13825851550) (lf 8523833451) (lf 13825851550) (lf 13825851550)) (node (lf 7315234859) (lf 139648178307096) (lf 7315234859) (lf 7315234859)) (lf 1026937276964839618) (lf 140202833862871)) (node (node (lf 84628054252200188107210760) (lf 3383707) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1466419) (lf 138551351017536) (lf 1466419) (lf 1466419)) (lf 1679437) (lf 13134568226422339960868)) (node (node (lf 14966579355) (lf 3440955) (lf 14966579355) (lf 14966579355)) (lf 855787295844221098) (lf 5839151123) (lf 68726792478821)) (node (node (lf 810742502202319010) (lf 3457381) (lf 810742502202319010) (lf 810742502202319010)) (lf 1581121) (lf 14564384921) (lf 140203773485231))) (node (node (node (lf 14161240211) (lf 69826438225983) (lf 14161240211) (lf 14161240211)) (node (lf 8707709976289488486564) (lf 1474612) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 127007486189767) (lf 9371950412022486253726)) (node (node (lf 50031738724379) (lf 3293455) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782356) (lf 126458065109076) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 5436465223) (lf 108203214782563847118798918)) (node (node (lf 123705863954585) (lf 3342661) (lf 123705863954585) (lf 123705863954585)) (lf 68723839311925) (lf 5704818709) (lf 132507057873101)) (node (node (lf 126455515512999) (lf 3285391) (lf 126455515512999) (lf 126455515512999)) (lf 106115288670369) (lf 122610245066955) (lf 62129454063665))) (node (node (node (lf 99516339658901) (lf 141304359002353) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040468655) (lf 1638472) (lf 16040468655) (lf 16040468655)) (lf 99135754527527676485861384) (lf 1013431976446263456)) (node (node (lf 981871590655615122) (lf 3244315) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 828761849185206420) (lf 128657491050586) (lf 828761849185206420) (lf 828761849185206420)) (lf 16040714439) (lf 62129454243881)) (node (node (lf 6644129827) (lf 3375445) (lf 6644129827) (lf 6644129827)) (lf 139101174472885) (lf 103367511405016791359471638) (lf 8855504637150434525356)) (node (node (lf 101716705222821) (lf 3162491) (lf 101716705222821) (lf 101716705222821)) (lf 14161584323) (lf 8389353549) (lf 9445818464107209818288))))))
set_option maxRecDepth 524288 in
private def p1672688 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x343e39a86ca9a1b262c4d34d0b97762812684ca1112720b72683c7e11427284c682ca1513c1340e3e6872a9a030b2c1a04cff940e26a267ec6910dbd215639a885499f70e5443a4cf9872a1f8c3c3887499ef01f41804cf599c22082679c1a3176d336641f8cd899e31e1c4304cef83ca1f8a676c7350d6d25864b0803699d711842dd849a99d316ec4184ce780de0b8245ac8b513e1339650c89c993fa2722671c1a305ba2f645dc4ce18012002c3574cdf931a28244f84cdd853a07ca66dc29d0fc533663c5886099af155407e4cd5987a1ae2669c34910b1334618a882c989305546244ccf90fe2152666c87f10a5254e50f83c7117b22f44a94ccb8f361b7a664c61d10c122de45b89bc998f14443f04cc58a221fa2661c44d0dc533063cd86e0997f106c35b4cbd8826111423d4cbb8a7a229265cc40f0add32de39f884e996b181c29b8539169d1d063458741083e1ada659c88f105932c622184970ba122a650188a896b32d6401b4b4b889a14443f089e1142a209c5a54caf80d60b7a601c06f1805232e4658026995b107435b4cab858a2292453c9850d6d229645388a4995311342bd4ca780de0b7a5fec54d17f932965ec86b899470e6c4334971940225c21c6c3fd099e10fa1c5c38d00520e2a44bc5470bd11dd644b8774986f149461b4ca180b202925f2c38317c9327e26a84d30d9132763d881d90ddd326664c8c9b8eee214a64ccbf910a5325e4398877075e2eaa64ac6ed19271bc43d881da99232c1c2dc8aec991f323c56485b91589323e2dd85cb15d531f663e8c8d14921c145654c8d8e121c0c5294c8b8f622002644caed0dee2bba63ecc7d162d321642987770ef23212643c69d0d991dd642987750ee632160178c838706215a640c30b0026030263fcaf70b662b9a63ecad10e0e296263dcc79159a1c1c52a4c798df21bec5244c7789f613bc4004c6188be1bb2498cc6112612e8e3d88ba298eb0aac4004c73900631c613f87f898df096c017496b93d225aa636c259005d31ae18b882e98d30c5c4164c6797ae281260ac791182931963d38b9698c71cd43f24c619412245a62fc61d185e31765e6857a98b727f44c7498b942a262a62cc29d03e9315e5dd89b898ab146426c4c4f870e0e146274c53889a1b7a628c69f104130762708c1c989f1dcc0174c4d85960da417d48e1934a22ce01b88b311c1312e1ab8328989314443354c47938a28544b24c178a9a305a622c3fb08d5310e41187a110c1310607d8346987f1dbc017437f86fe215a48fc8bd123d24664fe8918987b2f5c4dc4c3b930a2ee261cc4350d9130de3b7880298231dcc6084c35916e24ca619c7910d121b7a618c6890dc530be30e882510c930b63288c2b8f8221ca614c4610dd9309e5eb89a6984b30644784be790ea2f9c43b4c23850e00fa610cc191295307e3358c1d89c6218260dc311105d30665048930982f18d42c84c1597ae218a609c967137728244dd4c118eea00ba47bc9b111ed23ee50088fa981f21942758862981b00dc07388d911fb280c47e4c0b897217b2604c79710c1301e1ba834092370be436748b992360f1445c894e980b10dc0174c038a661582600c8b912352ffe40c892f142a27ba5fec64717f712dc2f74bf98ef200ba5fbc3191059281e5048a0697eb16e45f9c89f10552fc65eb892e97df16cc4184915922a284a5f6c88710552fae188882c97d316ec41548b5916a271a49cc8bd12712f9e32987b5007d2f961c0802e917722ec4c34be3912620ba4c2c561137e27a44c24be1930e2f7e4d88936930328244c04bdd97ae25925edc31510612f665bd893497af28545094bd58c92165a489c9fb122524ee19388bf917e24ea5e9c4611789247648e896d917625b25e8c76310a92f3e2e3882a979b263c4fe8a1897970c445e4c89d10592f1e23086f092c3236c4fd89608c4b209c29d862508a215ea5e2c5450b62164a5e1c89b10552f0623085bb0de2206c2c94bbf920224964ef8924977b0b041ab82dc977728544e24bb9883a1aea5dbc6890d712ed644385cd105d2ece1bd802e976315142d98590975f1b3436584d70ee200ba5d6c6cd0d96135c21c4bab89fe2e625d4c7c309fe00fa5d3c22f0e652e9634587370e312e8e3d7803e97431e943994b9f8d161cfc38b4b9d8d161cfc5a18717173728144eaca1513a92e66145803e972f22144394b958f122c2248aca1512292e4e26888529723207c19985e8971f03e401f4b8d87660ec401f4b8b8f6621fc4394b8993d2272a59dcb3b000d2e1e08d802e970b0ecc329887a970705c40a34b81868205142f44b7f81f617a25bec4f9007d2dee45c89be96f3193c5bbc64d007d2dd63528820969b001c0d28b4c96e717b45b8c55516df154c0074b6d86f22d225b5c37906ee00ba5b4c2d116cf0b4c0074b658e5a1ccc12e8b6389a200ba5b0c0f316912d7e0cb819496bb12cc0174b5b8f7a00fa5acc8d916af009c455c8ab11992d564538069114b22940034b538d5612e43984b518d561ab40074b4f800e2d3601388a51402232a5a5c9c50dbd2d263b58769005d2d1e165836906812d163a48b4386be213a5a0c4610b1d2cfe41386de88af115c59ec4b508192cee01b88a91406236259cc8d9006d22de45b8a0a966f153c2a8800e966b07543784b33835a0bfa598c111005d) (q (ReplayFast.packedGroup 6 0x218a705c50109e62002704c7fb09ea200a703c4750fc137ce1fd86f093b727a44ed49d7838e110c37849338e4e17b246cc9fd1265233650489d68e8f20dc305879d006e236450188cd1be61d1c3a280269c0b10cc3684e038eca1cac26786c89c0304fc1a04dff8a4a1a0a6fec065017537ee3af8761005d37e6113833e91af235c01b4df784a208ca6fac63f10ed33f62268cfc884b11f423f83ed084937ce427836706ca18240134df18c4621926f7c06b06ce0b7a6f6c10b05bd234e01389a311a537ae313853b0af537a640f83409bcf20e46f2c739109d378e2fa8ad89bc319e44014ddf8ff613544004d078a22341c6644ddd82720fa26d5cdab0fc1376e0b283e69bb320dc4274dd7918622a645480069bab0a7c455c027115624b24aec9fb12b9374e03182de92b7280c4ad498f93fa263c2be4dd18e6e2b826e7c5cf1065373602881110119372e0c281c29b9306340c5833e9b8f284c3f14dc58036173c06c4dc389a21e026e0c79b10c136fe117833e9b7b11642c94dbb837631326dcc4590b1d36de324887a9b6b15344104db38266043c0b54db182c203e40a34d058fc2271668289c49b5f14ec56c4dad8fc636ae4278da9940e278a6d3c4330d912d961a3833f02262d9261fc03711ae23023bec771187d1dee3bd802d0ef933d602f8cf49b4b20e45d24da38d12208c3c886e099ab335466c4da18e0a336a6cfc8631b3b0e6c53e4d9b950620945494d99964620945774d97805600a43bf4d958a8e215c44b8d938bce09740898b93005d0ee60a0814517610ede1dc8039076d364631788649b1f204440a8d4710c5363623484f109fe1ff26c4c61b0cd6137c2bd4d79805600b41c44d338a221e2437e87390fc1333e17f82fb023202225f3caa506a22aea5c5c4d50a5118965c5888517ce22145f48b8b0c4a1ed413e88730c7e35e24f8c9f1103133360d786ca8c4b22143128ccd105a0c5452f4ccd971600fc3298d89028222145f48ccf0a9e11ac2ca85bf075e22146668857105a313c18f4ccf910a194c0a08bb118ca2e2c5c68d8917d234cc2c885970b3216fc221846b080e20846c68ccf05ce20b26c6c7350eda20b418a8a891ace31ec5218a8114fe289420e80130d6e304c23d4d8b827a17a26c4cb8b110a1eb469d882b10ea194c6c3c58918461bca312cb8b110a18946b58d858f6a360e1d88874971719445c54d81883a29fa6bfc2ab0f6a2002312c88517d2189442b4d7d8ca6194401f4d7b910a20aa4dfc653007d18964428d7b0f661ed44df8573199a1db441585bf0c4935c6089802e937f0b046b846258c4a1eb454489bf151535ee442887310ea18fc32886531ae620ac2dd83b504fa35e63fd88010ee614a26bbc2c114f535d61838a7c9abf15146af4d73875a00fa6b8ca7b1ad700fc5c6865310ed26fe43f8ccd105a0c1441587350f5a1e9c6b383491ad61be420e86b7137e27a449a82df00de28926b5cccd0ee61ed43d987a7191e30440898d6b1adf17c45634625910a18945408d6d905616cc5414d61834635b46794d358282165a699cd350b2d22d6005800d1a6518963d687a71ac2359c44287b50f661e1c45a8ae115be00fc4138ccd023a1cd43b98c11105604041bc81130b322a6416088471ad62b6429d86249ad72de45afc5e90bd6102425e48b58f5a1e9c6b387b3116a2d7c6664d678d121a2c58e4b5f9ac61dcc2a3856f1ad230444e5c1130bd922d63c387ad0f4e1ecc6668d6b1ac61ed46b7856f0ae2206c40f85490a962a2c2e185c7104e166412e873518220de411a89cb15fe2a746b388470582113437c8819116a1b7a4e5c827139635cc22686f91a72185c5858d71153d272e41389f513d226fc4e58d750dc2071c0078b5f176d35d637c8a7e8c4b20644fa89f113d228244ed898d0e2e1c6431284a3042635d26b7cccd0ee6221460883791add35d610b8b5891af280446b4d73959e2a5c6b8c845058220626b7c2d71056171c2b1843b001600342008d329adb2f6416e4d6b9ac61dcc39a8531101214ec2b7840f182235a42b581130bda359c57e844d0df235926b4c3fd0979359e2e38ac69acb1b7c62b86b69ac704646084d61910a1ed43d387ad16262c5456e8691199a30444158379022616642d985c70b862a845768acb160e211c1608827089a358466f85310a762bec5bc85e899bf206466f857a9ac3185430b889715f5357e2d9856a9abb00dc04c88dd13be23b26adc2c105b934e64138d389ab321f44394cc9906e33226abc29d0fd1355637b86b69aa70bdc366498393fa260a2bcc57908f926f64fe89bc91e727f44794d479a8e286a6a8c889105d353e44e882a9a9b0c7c4184d4b913a306a394c7290bdd25a64fe89689a2716c46894d4980fa0bf26a3cb890dbd351641f88629a871ca41a34d4180ba03f269fc00b08ca02942cb4d3d8d121d246564d3b90fe1eb44394d398af61b7c69bcb89132134d6235800b001a101c699c2d5104134c64f3894e9a5f1bdc4118c3319ca2192696cce510c134ae14e8737198934a60ea86ee93cf27a44f34d27889a349628884789a470b3c4104d218a8a163a5efc69d03761b324c3c98717be0b7a68fc39b10c5347639b8d149a371e442268d1998ba218268bc009001a155a68ac68b0d71236e46d8036935f26c44d74d138a8a2d02688cb9b0e31) (ReplayFast.packedGroup 6 0x10dc5f2885a8e231a4429d855919b21e2c50c8a171436236462d897713ce15ec2be84430e2220d456647118d321a5c29d87090a221f84755871101c61772090c1211d7e25863b68852824314ec4b08a191436287462d89e7135e15ec2be84431d6e1c242888449089a19ac75e85f70be6048475c87870fce0a4c14c8b589d6f3adc5568abb086a1d8c3644eb79d6e20d62e38435106a126418d801c9d6f3a3c567496192c22192756c53b0582156466f899311be110c4c68a17125e15f443288611d5a1e1c0cb8eb91d763adc75e87911d7f2c947478abc9d7b2ae47478b1c9d6f1db475b86d10d96113421a869f159d3aee66c879b1d6e2c7a75cc69d0dd93ade3b686cb0d3a1dd455c4eb5853a3312755c8a511c617dc2f98eab033e232a759c76d0d913ac62a4842f08193aa634e86c881c32a240708e909cf30e8c1d08b5881c339bc54180e1150922be03988af11cd03860708e778b3220aa739ceaf144903865438a5f14863a4c73982c10a7603844c98a1710ca2a4a070c5f30bee068c29d868d0d1e03845978c2f1cee286455f8eaf11b2316c51e857d0616024c73c8d5a81c31a2c0708ea9165227e4183834b1832214c4a5875d078a0a7459640e18d1e1a340d182c10a7630bc50c8a1711b2316c49e857d10ae0d241718d5b0652010c18580e1115223ac04c4eaf8b923a6a739c1a3058214ec2ac8e931ce6237c494899319be24bc4ab8a170afa2a4c756c12d0742218427488d111ae239c755c2c10bee17cc465835305c6356c021830b00e539ce548868b1ce630644fc89611d532ca47478ac092c325846ce4e73942e1a2c54983211ce625867478a8c88ab0e8443084e912c21152753c6890d162a8c3db8aa49d4b185c5424ea3925e27e2750cadd160e17c457d4e9f8846001e003895e9d3b0b044c94e9b863620ba74cce7501c93a5e573882515ad3a5658d882515d93a4e421884916093a467448a809d1f214c42b8383169135761d08d5c9d133a245424e8d9506166c5434e8b9326285a744c5f1150d3a1e39a88529d0b356c741c34910ad3a060ab88b1120d1396272845512c7001c4b14e7f860a20b273ec2c11832264c1708d5b0d1a1a3c038806906a6229430188ca9cf71a244c94e7986a62d3a73bc39b13f22fc44324e7591fa2ce2739ce731cd927e61a589f89ce7210c4208a9c9ce3210c7364e6f9cde39c457c862715d539c630c861d15d139be5888af70c2e2c12736ce4114f539ae110872e9cd313cc27e849a9ccf08bc5b24e658a1e142c5ac4e63810a0df417e4e61951a1cfc5444e5f827205aa72ec4370d9d396e1428289032939660ec86f49caf37ec3954e55807a13e4729c73313de08c2728c83d10722a92727c4fd09f21032726ca3b146e34cc5154e4b828602a2724c4f30a5d391e27e847099831a444118cc09c8b29ec7208e4390462a2a720cd9d10c938fe594873f163538f65478cd9151938ee3c487169c7304fc07e4e379ace1cfc35b4e358d161ada710ce21164a1cfc58b4e338a22004c23e4e318a021f34717c0390cb938b63568659859a208232ac65900761952715c83d106e2aaa714c5490d562082713c6a70dd92e565ca8b0a9c4b0b34410818905f5388e521830d1449388639c87491629387e2a3869f085e12e42b7872b13de17b43b28b309c3b2a245008a5e9c372ba42fa8aea9c3300340c884bb0e6538561678d618a96208269fca6d0bea29aa65bc83b107a2a7264cc2b904ae30ce125872c93ff002416789fe942b0d5c41e8749140230d44274a09805603f2501c72b13de1e124efc18513bd28060d18bbc93ff01f44fec2ff05fa09640e049fb8a8e12e4259843b0ad127e6160830713ef068c16e49f58d3e151c21789f3897210324f8c5c7106127be39582510e6527a60aa830d0799277e12681be936f06845db49b58df635824d8c8991931268e2a78d3e93371bdc6194999907232da4a3c2791c29009e4a38026800f251c00348c9928e232201bc9a3006d231e4d188c691a3277c46848b193be22c2457c9df115d23564fd88d4915b27ec456490d93f62432472c9fb11c923164fd88c48d37280c34d49979406266a4b9ca0312e5248e50189229217280c485484b9402212a4a2ca011289248650089209223280448848e9940223a2484c9fd121106064fe8180932728244f843f994120fe24bbca09133124f6504893c91bf285446f4955942a265a4a1c955128523e64aa88f892af26c44c944ed93d213b213bc9e904ed212e4ff884a903327e440c492993ee2062484c9f31031237e4f7881891bb27d440c469b936a1a6a46ac9b70d3513b64bb84ec87f3255c1fc4277925209da0c0c909030100de46f803691a3237401b402791aa009a467c8cf004d22c64688026800f22c400348af915e001a456c8ad000d2e9e3568ba69a0f20946834ce38e0e338a6b2c6891ac9363e4058d8e99eb017467a4d3d8dfa34f25cec8391739380e34f8e02999320946644c33904630ca651c8431945373e18e8dce9b471bdc6d14dc5863a3712603c2cb180d33ce37d8cf2993b1aa464e4ba18d4a2e8259ac6a91669372e41b8b42973f20e45cf4dbb849a372a626c31118990c3e1878dba9ad3133c6b44e17835a06dc1194e1584960aea709c15506120f1a708c02d0725383e00f820d041e060c0f04e0d9426))) (q (ReplayFast.packedGroup 6 0x3d8621785689ebf0b0479382df1162011448080e69ebb30646e9856a8e2b28644d589050e2a2ce27adca191356240447d88d11206188438acc1d02ae19aa011c2c11416281446c8909117e0ca4193817f0e2a0874011819f01ce01a41714f5985820d5c7ab8c0f1432285c46c893d1cea3c9c194860d1eaa23ec4654f5785820d5c46888d712023d5c427860d0c1e232c49dcf27047e24ec4974f578582282c50288d9117e3d54194407180e20b8a7aac2c11cea0b7c03480e69ea703847a8c605150d3d3e5c488dc98bb18b462e8c429e9b28947a5ceeb150503860708a5e9df3214c42b85471df2364a7a4c41f16b13d1e3458a729e8b29d43c88a709e8729cc3c58a749e831a3c34688a89e7f187478640e181c22a1a79ecb0d0f162c2a070c0e115213cee29b853911513ce6024809a9e6f24dc47b893512d601bc2d48013083a3204334847e9e6b103c3664f338d3e1b2a6cac69d1d7211945d64d5d831608c2131c3a31ab903866ca80e104c6210c549426384c62a4a796c34b1e213c8e2998af69e3f16f423085929e3310742b0445581ba17a214bc26904e607ba131c2c11486098c183830b14fa320c14b86150c3a3c7478f8f2310a50a5e1608a431e320c2c78f88531e5a39f44dc89c113162f5c45d886507460e8414b859b0a6615ec46f84e90db20fdc3478b3908aa22a420e80690ac10a5e641877516920a5c3c58a831dd628ea78ccc830616214c78c86150c3a3c740d18f239cfa26e45a482970d16237c2988d929e330c2c4298861143226f478f8f1d1cfb1cd46418f230d721a2c5a48a8c852f2bc47758a3884c7290c13182971e3239f430a885f0582215c1a48d5b125e22fc19480dd0bd62e4c5f24e7d90a63cb452188531cfa1dd46418b491c7939f639a82c11432285c4de88d91cfa0b8278cca4304c60a5c1608f330c2a187442f8f19127e215c1a4832901ba17a42a68a829e67290c14b8f1914323902798c41d0d7d0a5e0d18f31052e068c72086150c3a214c79987630eda364c2a68af30f162bc2799cf2b15d93ca63c88ab8977f039c5df821c852f068c798829707463ca2798c8531e5b320c642877516923c9658b878b16290a5e2e98a1f117a285c49e8a19052e29f2742cabb0f162af2131cf250c2a18741318f2d1b3e3c741608e85125e214c6418b491b2614c42a688df1e5f1a2c5784f2d94323c6646c8e8484c7290c0d182631e3a367a131ca43033e068c792861d0c42188c30a8a19143623644f38e7504c6214c6418c850eea3c645768be918f9098e50c88d91cea174c1318ab11e5715346c94f259486218450c88d91e4e3c947958e849cfb01bc79186b9102639f2795c3a310c2068c78e8f29943e22f47858a7c9e4f0d4c0cf8d5a9e4b290c4308a1911b23c946ce8f1f1d0907ae3f081eb0fc93c962e988611432285c49e88d91cea0b0442b834905be0ca403480e71202180c4584f238d621c143ba8c7d14763c862e7882a9e3f068c78ecc8515113c6e2dd849c9e331cd46088c85162e3c5e3f187e10526399214bc8d91cea0b041cd834b078a356c16f8329064e0a4414b819900d2039c78ac8ff1202249410e88ad1e2714dc34b89089e2301bc7098c2105bd3c3e5a482258d5a08943964f0d8a6615f2785c34b029e0f1a784c533121139d6160835500e20b7a131ca1f117a285c49e8a1911b20b041cd834b06520c9c16f83c5008a039c1318e749e0f23f4491821d065a01140734f05802611fa781c69d0d953c063a5850f0fc13bfe0d186be9df30e0c5f28b9309ae17b477c856e9b2b03846ca8a90915f287c45e8a17127a286446c82c107360d2c4574d959b2a2a02606c26f1819364e42b88531b2617a241ac0451069365619089cb90ae214c12e85471b2a272c3b18777005e044c08c85ed0ade3bf627c8d689df73bd419449cb90ae214c12e85471b2a272c08c802f172617b477cc0511c71272e12e85470ad615bc2e384d7087600bc1fe89ca9def1e9437640e181c22a1a77ac943143d3bce4c1840f0ac103860708eec9de3181c3018b569ddf2f641704eed9d8a2a12775c5bf1d353ba618d8a249dcf01bc51045438a8622b2772c61915093b8e39b8ee18a221e2c3f04edf8d2e15044c94edd839a072c59d4edb86960b7a76cc6cd0d92096c0df4ed7993e14a276ac29d07893b4e0fa81f302ea0742070cecf01c13b4614e89e89d9f16cc4154ecd950a18645434ecb964a1444567497192e2232a070c0e11d213b262078197190d3b1e3b188529d8b17c45404ec383b600340c18bac9d833b0456d859d15913b062cd85a115853afe2998d1a82432f3443040e181c204845484ebd985e384c75dc8bd143d0486549812114bd3ab62268d3882432a1c73b81209d270a7418383c4824339bc5418e9302422a12457c2df0652384c1e38103008a047c41ac0e700e6239447f41218242290a388c6910f36264c34cca1710c1048629d82c10ab204841cd8307069630bc50c8a17143e236462d8909127a22f46ad82df0af615f41948e130332010c1fb80df115d0486756868702421a5c34c8711105620b42e488350eda1b2421b885b17ca0c7a75bc4ff08d120d6387853b106a3aae2bd8957143a38f241ac53b0ab2110c75c878710c2286446c8c5b0afa3aac0498a248e233ab4348868715721c4458f876d0d92) (q (ReplayFast.packedGroup 6 0x3b962e788308523236442182c115c62af41cd834b060e3c2c1e282df1ab60ca41938f27052201140cc8f151ea92efe2e9884305822a3c720862314fa0e6c1a58307053a218c1e287990f1625344a588d9127a3c9c16f8d5b06520c9c022810503322efa720c8431c81238e2dd8b408d2f1a5c4718a909dbf0c2c6578f2716ad238e2ac80e11126223c7878ee51432285c50f88d9117a238c76f8fb187363a4e1a58e929dbf224c53e48e3927a210c1608b01157a0e6c1a58307078e0f1416f8d5b06520c9c7938153052201140cc807311c624844528edf04393b964218fb107363b944324fb181c2224c4218321156618647364faf87362192787c0e111263c3c50f88bd1f4629f22f9c66b0be605360a68b589f1b13c42964f0f8616223c4498d9d10860b044328863181e18643118ab316020d2c7d18f8d0f32253446888d9120232bc16f806501cd1a5e5488faf0ba6156442180e111261a5c45788628d2f038444985d30ab2210c19087870d2e3c3c457c8af14f93c3e2a38865185e185436d85e7112e15ac2b484cf07fa3e3c0408077166203f401d800f1e1e35a234bc0e1112629f42e98559108622bc7c6886501ba185444b435385820d4c34b4faf81c22a444498d9c9f5b171c7b44d9f9086367a7d5cd5f1f1e225a7c9cf930bcd3ea63ad86c89f4f277c3984fa593be1b2a7d1c39b1f430d2c70948af90860c1c4574f9f8b421444084866a9f3b143439d87e09f371ab44104f99802611ea7cbc13f00c13e567c785ec9f2704fc2f64f91898a19aa7c7c11100a2021a7c6c2c10696384c194893d12950d5616083549bdb1d8c42c435586aa37b27c5cef116713e262658b569f0f2ce47c2c92304393e0e221847c995f0b041aa8cae9f030b047964f7f91e626aa7bec2110e593dee1ac884f047e0c9a7bcc3a307422ce2070c0e114bd3dde3aa89b69eeb0e6c7b74f73899a14a27b7c3511ed705541e34f5b9e722a1a7a9c6891511378e3028de281c3038454344a18d3a30e2023c93d008d038625080e11e7317d4542490391ae240a740c1270092039a250c4a1152539ce0968123017d37be098861b167130960948f5e808f0114023832d132609b434d44a189422a1a36ac2c106ae213c26586d5133a041c085832905be236449f48ff85820d5c42784cb11fe2674084810b1bde3094060499d8c2222c44ce48ff833e3c9c121893103e912867a980e1094223fc5214dfd926a25ac23c48ff85820d5c1908e2b150223fc182830b1bfa219450c8a1711b2316c49e8329064e281c2e982c106ae0c84715860b109e182411f882f181b166436d88cf116223944808c0c9bfb187436d882e91ff2a042a385d305820d5c3058c1f1416281446c88bf17ae0b7c1948865008a188c07388ff11ca24ec0394c1f8c160b041ab884f0c121b543a388651432285c50e88f311b224f44d78d5b05be0ca4193819900c601142b5859916ae233c4698f5f12f6239449380310066049c08f8073043a1ce460f47478c161d1a60fc66b017e004c28a4c0d9ec601cc07382e3024e06642c0857d07ea22b249dc6210c460b041ab87471416281446c88bf17ae0b7c194832710c6019460647478c42188c1608357109e182436a8b5711a62ce44ee874710c6286450b88d9127a3d7c194474785820d5c3cf826f0f320c9c3ab893f11b2280236ac2c1127512862508a4282af23ac4828b3902ae1b5204cc5810af6012c04c44a19ea60c840708e2b09421d1c54049418f222a3a3a3c30b1ce636723a2c8b7109d1b563358d8909be14fc04c85808d2f067c17146658a0e19aa250ce770ba6199436a83570582236416f80651bde356c0cc8f2707420e8c3a38a0d140a276c45f8bd7094221843048f5f11960cb44908f6f11ad12861d083a305820d5c310885f11b62ce44568b571e0e12843a286970e2d1d1e1ab82c111b20b7c0328def00c628047938d5b07420e8c42786091ebe232c4698f6711ae27743108941065a250c50f88610e8e1e5c3ab494191b237bc30488cb1242066434d89090a7a1c565408d5f15051b562e9860b0da91b6e2d985c9145d1b5636a8a0f135e28145eb88d91e4e0e6c1d083a30db6188460e86091d0219aa36dc8d91e4e2ce43048b568dab0d5c46c8d5b03320b0416f8f2707360e841d1860b109e18247af88cb16ae22c4490890511ce055c039804711ae2424310869b065a25044a189af143e307a34dc713043919962e9893f141628647b58935125e24dc60088f70daa18241ab884f0c16174c33288610f0e0d5c427873507420e8c2e987470d36136c621879715022a345478a8b0d4a20ac39587f90b8e12cc294469b87420e8c4688b3912021a6a332c3a107460b04310861d0cca234459c890111da2d5c11f832d01ce3ce46fe46d58ba63dac49a8c01125e282c3048357109e182c50c893f07360e841d18f5b1ee61c54430869b8c120d5c427860b07420e8c1608b570e8e067c11f875504860cb4073804d0002000c46f869b0daa1b6c0f74f7387420e8c16083570c2a188459c8a8116ae08fc19680dd112d3dae5058f6a9ee310d43684f6f8f3a08727b6c93711ee02f27b5ca19127e182430583a107460b041ab8d5b1e4e3d7c0cc8b5711a60cb459c89270c4208743a388609ed310d42b44f679ab63c9c7b2c199169d3d8e29f80490af9) (ReplayFast.packedGroup 6 0x3c5642988571af209741c48113022e17ac34184ef0a553b7e1cd8fca9cfb22444154c9190860b04317862d0c4e2acc1cd834b060e3f2c4a6894b1292236449e8bd71ab60b7c79383291fae218c0cc81051e29265e12e838886470c8c5484419913e3a6a191c89f0582198454784190b9a170c2dc85cb1fca31f41918c91145e2b5c0d1830b00de3a3c1708af1126a2dec5f043239fca10642e585c30b9a166444f8843058218bc316862706460c2c51a8a2d03463a3c2998853147239f43458fd88647198478c878b064624d4497893716f6279c5eb88f717c23f5c51a8add15962ce40378f9d132e320408486128647210c1918a19137a2f8451a8add017a2b2a191c78b10863f5c4318edf03462f846ad89b9064627545d24edf946a2b745658b391dbe02f44f28f9c9e333d947e2893711763c647478a389e333a3c5708acf0a6601bc78c4fe58d623c7644f8f1c8833227c20c48e18e0a2f82318c8e10c61106630a84189f8b3d9442b81a30692356a7b2ce8f1629106642988570cfa13545f2415b82b63f1205ec0130a6601bc18582c1130623cc46c89090ac202f41708caf1e4e10641f880931ec93f167e28a8e9fc71a0434284f30a553f1653e8579860e15e268ec9c918b616947e2415b9f022a3c5488fdf02b631f44d88e3d143226f44d88a8d15122f860d18d1c9363227c747490597c215820adc9b11c7a286450d8bf51506227c41683051056170c2e6859913ce26c47ef83bf0cc22a343c58a7f0e123e7446c8c5b11e62894540806f195e3b7c7868c81120a02540ad49b1913e26c27f0c86119b21e4458e4fdf913e3f762e5882a9fb7190431e803e84df09bc7e54fd996f623727ebc84307421e644314bf98eee2fe27eac96d126d3f4e20c84789fa315142b54fcf93c61f827e6c6911325038e289802712f9037e2ee80e301be17e45a74bd1883e1d2c77f49b197a20e0c4d849078e6e1ada468c69d185115e6421839b1f963aec43244c9995e004c79388430c5e18b426488630f32234459c89071dbe056c2868579017d132642f8e790a1a1f842648f0484df25344a5894911b224f45eb8f271ab60ca413783269f970d2c76a4fc980de15827e3c5c10a8e3da25a0c5b716813f162268fc38dbe204c2bd4fc1861a3dd27dfc3591f75053628885ad0c1219ac305814c9f7b0a643f44fbb8c161824465435986b23b4e3a8884e99df368c3a48cef176d0a8e46b88db1256244c76982a304860d644274f819f02297a7dcc30d02aa0f2a7dbc74d0fc5072e34a81cb0dc13e967d2872c9f6b0ff4267843a9f0b3e3c2b74f6b87363daa222c4450af53e060388a929e77113423c48c5918a233a6bacf8108f1351e06e832c984b11140704c1f80c615ba606c5b50ad524ee13381f29207151c2b541599206056234dc17f0d351d1e46c82de80e301c454341ed87460e8446b89790c1a183c73c81ed0ea20a6438485130fc90a46469892706ae0b043a3415786ae210c497893917ae2844430884f0f2e1834307815684df303c4318199025609bc04ccb390f163e12038ca430522026441a4023940a2f5c43182c1140a22fc193826f0652282c46c803711a22ce44938901004614e479d80e7033201c2492c30b194d22be61a82de906b18145404747977a30947da409985220d5c42182c10ab202643a386190c46367447688af1aea182c60f8a0b140a236445f82df106a0ca2476c5450a8e39ba457c8430616182c30c893a8e8f15644218d9d0bea22bc43246db8f42112c6a38c4283d310d42b640e18a7a15ea04cc29101c202640f48ee90c3a1b6c41841ed85321d443f141e98c46186444e835710860b04185860b151e07a43a38a0b140a236445f82df177a3c9c194832700ca06640738901124a2f5c43187990f1608720f4c85f0c16188430486631ef239e476f82990ea224d44f387e481330a4404c8f3882af1d4473c409981c222741df82911f6e026450c8a171436287446c8c5b140e24f44f389af151e3ba44218357109e1d44304860b0ba61564160815706523034418415790860d5c42787510a8e182430582c107460e840ab86db0ad6399403182df05c607b40f487e70f2e23b20abc3a1074620c42cc8b5702ad3e064c589648133210c43283a1074621842a3889d151e1e5c04c86db11da282c46c8f790c163e027dac32d033208727c0c6090ad6018c1a98b5691db0d5c7c0409990863ba444e8a8f10ca336443087970f223ed462d878707420e8c41885990b9228e451b88d10d4a23b4376844301313ed642188610f2e21941d083a31f693e063058f809f6f151c2e980e1113a1564148835710860b04185860b1f6e286450b88d9140e24f45de82df1e4e307c427819900c6019430483a30742357c7af88cb065a248434d821d13261ce4579853d1ecd3ede14880e1113a210c4308865151e1e5c7dc88d91f6d3ee67bc86091dbd3ede1d083a310863ed6305835714163e0642788d70c121d44465469786123e02148ca4301c21a5c1488a909f6714cc2bd4f558a221e443f0429190860b04449888f05222efc787839b06960c1c14e83c5129a252c4a488d9127a2f5c16f8d5b1e4e0ca44328863181e04140cc812b0c321e6478ac78b1e0e2ce2787caaf0be22aca5dfcae30be22c02148c5d3177e286450b8a1f127a22f41488fb114f9)))) (q (q (ReplayFast.packedGroup 6 0x131c4dd8a0713ca2edc42787e1021a09144658c1d11ad09063c88823106e069c43183a110c21bdc3448749048227944f189bd140e2edc35b884f098e04341228262848320dc3c88823034e2184273824110c60e8409886f70e921f8446b8979098a198c28941a78f221bdc34488370e92286450b8a1b137a272450389e7176e1adc6d18cef109e1f8c1228175098e09940868b5711a624b4487829f1b96069a120c79110461bdc34488370e9209044308a19143626f44f38e070d6d0906120879110461bdc34488370e9227944f189e1137a281c5eb8bb70d6e213c4318245083604341d0826396ae098a120c79110461bdc34488370e921f843f1850d08ea1adc4dc8b7b17ae2834431884f0742098c086824116ad0e863c886f70e9209c41338da3138a1f8a1aac88d1be90d4e09d80a485471a9c148c6a9001d098e2738131167108f603282c505bd07b61af830911b226f417282dd00d6019440a82c30d721aec3a9875508262d3a0f5c01b093105fe40e8e5282c31e94377415b8b2613f46224157881e15a2082c4370d9102f60278086816f008c521404782ee08f410e40358f2e112468c402382b63e043308047151e02f401a85cd0b8616e42e582c106ae166442180b7061628b45178a2b02c218bc3138022816f166405b8357058207b42fd860d0c1e24bc4928a2f0c5e3bea05bc10502ae07aa01ac0b70069055e1ab88430582281c49e884f06b21804194874f0133041c4ce403582fe0d5c42182c1006a02640bf81ed129224bc76f815683db17ec7ab415782fe183c4218a150c1a0d5c42787350bf60b044928bbd05be065c2ad8efb108604ac3178329127e242434381570d962ada01ac843006600d43148f5883d7252c76f4199832e343a0bfc35710860b04330817f03d602665058a0511b222fc5eb8bbd1e4e0c9c1948fd710c60664095809883d7210c30086d482ff210c3148c0f18ce1b5205eca8f008e0d5c160866110be02f42e685c30b72172c0bf830b145a058478c8a0d13ce07b20bfc2c106ae16641cd810502c205fc49c8a111e3105fe7938f1482c3166431684e709c2323c5178709002624947ea847c820b210c5168ad71586189c384801311fe282c5068a0511e623644b489e717ae132205ec047151e02f40b0830b144a185408241618742210c50a81611416281445f82c106ae236416f80691e4e39d42fd860d05223c4c7b341618c2a0d5c421884f1e3217ec39c862d1b3a227c191889f0d0205845428a8315122a3460b854d0d3e328441040bd816e02f2082cd9d113e0c8a05ec047151e198450a81051416283446c89e70179055e512889f1e9502f67938bbd10be0d5405e874f098a07aa082c39b15020e8430a835710860b04330884f06b21d3c39c80bd02020d540858109020e24bc49b88bf11ee0cb4082862d1ef2248c10e817302fe237c29885750aee15ac2b480bb144a01dc0ab8ab7042b10bc0074157913e3aba082ca831abe2ec402780870832367205ec99d0c5239e2023c35710860b0402385990b9a170c2dc85cb017a04144328a19142e236462d8a07127a213c1ac832706521d3c39c8107116224040ab830b145a28bc2fd898e82af0b041ab810711a6249c4678bbd05be0664022821d00623d7c45685fb0bb22b5c2228ac2820b04141858a2d145e0d4c515410585820d5c0828a0b140a23645eb8a81124a098c517410590860d5c42787390e9e0d6450a8215020a17ec0ab41d191f22652082c843145a2b0c4678e790e12004c4ae87970a1221845ee8424817b0d5c42182c114762b8c5798ad1061624940378533017a004c49a892f126e237c5058a191802262c45d886510c215ec2b083a307420e6c36c84e908ee0a8a023c35710860b045478579008e219450c8a17140e24f44278359064e0ca439a874f0e921ce405b88d905820d5c5de8199032e041c42188d3124e08740188f5f0bb2242434386cb1056227c55b4047951e011c05bc3051061011e1d083a306ae210c16080471416281446c88bf17ae2ef416f8f2710c233640cc87971672248c10e832d020a2d5c2ff8f06808f210c1ab884f0e721d3c1ac83a10582085473c88b1119e234c3cb88e71226249c4308a19142e286c48c88d918b624f45de82df0522066403180470bf622b40398541094a24241fb869309da07443ed87dd03e602dc058857f0e29055e1ab8843109e0d6439c82150e9e0e8478a81570f2e0a4477a8860842b0e841d1884305820d540838935125e300445f8bd7065a21843cb87d70fa63e1c0cc817903dd008e011853306ae210c160884f06b2183c30687490e7222c44678b5712022ce47eb8a19142e316c484893d064e0ca410a80e71d02000c2bf844d11a91806315862906ae210c16083590bae17fc300832916ae250c59c8a1f1fad3bee1ab884305823d647af8efb1fad3d5e1ab8843058222fc5eb83291fae303c0958f56931f3a0478643538a66098c50c8a1718b6281c2bd84491e31098e0ab8533108621843cb83531e3201a45058263131d3c6642183591e290d4e1a98f158c1e183473c4c91928628420adc15b14850c8e0b3868084df0c24653415b90860b047c0815b064632445958abf07360d2c183826e99231854160832111222a3c73e85cd0b8616e42e58f1519222ac456b8a2f06960c1c76f8c211249) (q (ReplayFast.packedGroup 6 0x42d600480fca06f0a5481b50b38ea20a6c3f150b1889a2cfc4b250af8aa620822bec0950c5e15f25bfc55516fd42b63848c5980260c3462c50ab907a0d4442750a989c213ac3f050a78972179a67cccf90789429614e83cca1471bf43489062880f101c23550a1880e11c284fc0fb0689427639f86b8a137033c047497b86be0b7a28ac97b0a2942665c48a1b19913ab62998eaca12f0d2417250618e06418284ac6fd198d424e07d85eca123144420e87e101c61ada847cce510c54236200843aa117100481a4e8b8a763a2c800405b80b6016441041c9852607240f94f6793162f5c7b387972113203c430508781b6036402780aaa10b020c2b550838936137424e5081859629f483fc35114f5329638381a3194a27e283ec37505960cfa83dc7370e2d41e650f88bd078941de4118d44a0eb08bc398506d85fe0bec08c906ca0e70b2c17d907186e20dcc017506f859a1a8c17f82fb0d961b3408c84d720db09740174b3f9776262c7e1857b0b021e84409853d0a7e2cfa7e1cbbb13163f0a835c315062e0072834c0f30235419e2e8801d092d419614583bd00761f2a831c5a51d59418639b8cac8a8715142a146cf8d461b3a82fc69f0d4a2a240988a8aa0bb1554325905b81ee17a22a1c5b30ad115062a08542a0b30b2c3a74e99821e03f2094c5dd0252041c74c505790ae214c1bc8c10a0ab2d241c38856884b26f446c84250d7532fe0eb86ee928b1d4c65f43a586ae0d941d28945119541464418c2d20a200fc3299053875e21da828c883209f1f0c1d68874a09b22245fb504b8d421a8c00750499a262f4c0a180a4a08f0b34822c2cf001d410e4318c0f024609a459c50418a4e228434246b38d66109281fc07d010a03fa4aec54712ba225a315c49d0c56126281ec055011540ee08c8086a073299453a8a690dfa113469c878914e540de14d8b5881c30fb4070501580de055480a80c11de2230c00c503589ae10ea819c8410c4e2182818c4d109790cc626784ba849f093c198502f84aa0aea816c11301f940ae1268230a05304541f350278d4a1bd2812c2fd06020c540e050238c5e0e7c434441f9102214a131c41f082e098a4dbc1690d05139e2bf84e70af9066e5db89b703350a5e0e682970dc1049604a857d024a02ea810c1a10337066c5a7501f8a6615840d1901f082e0b841728815058a043435c88ad0492233a80fc19d05860b82482c06f1209407635287bb1dbd406e3db8874a03321fc43a49858c4e33623f6c7ed0d052416383841d130a241280bc8911fb940561ad81a505c9404e3258590a0231bec226841d1f31403e1a582c1136940361b3806b05c9402e3168c42a01314ec80449058346241440a8bb88d1b104c34686baa013189c2be500782aa02ea802c5c3110e20ba801c39d073e2d62800c8410c4e21927ffc53b0c2e15f27fec89310593cfe4128f3e9ff7179c280872a9ff31ef4326887a8247048c09288649fef09f415d4ff590463e027f9c29d06be36b27f8ca0712953fb641e884e84e309c47f64fef82f605d416e4fed84ca0f127f5c37506013fa641c8fcc9fcf0a747ecc5110fcd3f561ad819f05b93f461ad82de9f9721f41c948c5918a00527e4c22d0e653f1614583ba9f0f08b41d883469edb0d7c1e24f678c5a11242bd4f658f1635127afc61b0cc934560378d149eb32274419490583461c1c48248af915e213a6d2c78b1b493d5e0ed86ee9e971e7446b4ed386ca3b4a79bc5470add3c9e1f784a89e330f4c34040498e0a012278ac27f05713c2e1cc8f0a992f220c64b4f13821a04241e34f078e6a334a198c331046100d631680349df70aa41464ef78c7221da76fc22d0e59347e4218d1e9ceb1e946144e71828a04fc1a14e53812205240694e078b72306e44f8c1a9a331a3434788a49a2b068c79b82e09a1f082c107827b0575241620e8bb905c2204c4824cef8b7e32a618e882e991f328401d846a988f20dc3c88dac983b3db41704be1889a1f7634887dc97bb068c382829d088a25341e24b4d8756222443b4b3f8dc6263e04a8edc930f107c20b8b4e92f31a4469c495d89f217b24a1c13d076924fe0b881690ce204dc43b4913827205b247fc61d1ce123564138ca88fbb1e2459f45af8b5e3f423edc1a51a291f4e3b38765005d1d3e04182fc8e2b00ac01487828dab311c23e462b880a13c42384629889e114459d4601870a0e1c017457789ae214a289c9cb10ae214c1bb83790a1b135c01744ed8a66167c7e444e981e617b2271c5330b3e01bc4c3856089bb0fec23844c98a4e1a12260c7870ff509ae1a0824f068d05e61358179043512966808345050637da23bc1bb0d9511d61af8307034611121b1c687103605460ab86b680071c143a4829d142e286c50389e700061fa2072cda101c726ec4f140498d163f645f0403386c605441e640038e92213c1b0836306a2038c262803309ba137c27184e1133a233c4658da10a76257447d89e513c626f462d89770bba039400180490842160c40386b681c7213c1b18361098a038a222c9bd11b21ae4212c81505b910666518a131b410fde09c81688747130421043a19fb21ada14fc68f05862422131c19d169909163528ef684830d943aa884e834f1a3c1618992826320dc3a486890dee208c3c881a710c6218409883a104821b7c6b289c71392) (ReplayFast.packedGroup 6 0xbfa89ec7c1227945ce31d9172a3c706340c38208a08714cc4128cde9e971e7c7a54fd3898a3f4a5d9c3af10e90df61be8bb28a1b357c2a181190a192d765ae85e89f13151c44b8b5d8bce03cc5ae410986be20dc4a68a0b14323db41e38dcb0486410c0848f88a3c3206c39989ef1ab9477e2aa800ea3bb0f1461082dca3b722745f451d98b6634826fcc3771bf10fde34283f70cf9475e4238845153947562e38d7aa3a723845ec8a00a3a306bc3664d2d8f3634b466051cf853a3ee28e6c1ad05f5313e42b8c4f10a53ade3778eb70de108ae115803ea28b21cc8a28874a397195c43d51c9903e06c41c28300a38f1f0c43a4e5da38e0e141c38e5ca38f470c5fc8858a38b0d1409e80fea387207c0428300a3830db41b5802ea37f215c429837917f1128e2518b589cbb206c0178bf91cb946f640d8ba70e5a2db412e84d10f0946ee44a9056a3731a2c4cc873f1a2146de111833ea36b21d443b82850a0200fa8d9c7a90f5600fa8d8c33f0682089c8d7c0f3005d46b63d791ab88be1bca3a7c53b0c2e23522dac5450b6a15b2041c083022e1d3c40f856aa13b1a2c84e51a984b2070a8d3c309047946964548b5705863f528d1c81b09ae15ba8d0c1bb08ee1b3426b906ca33f1634725519d8c7e37d443983b31756163c2ca919b8aa202928ccc25d04b60c0a7bacf751fe242aa8cbc4970926173c00e519596921cb28c9c37906ee0cbc01784b30bd51fb63f587eca32315342f3518fa31a16442a285510111463602780a49c03051470045078896141c23e518b903a1bc471391898512076a8c3c5a111a9433e4118791219e368a8c2d185165e20ec5825185906e21045815183845e40928c0c7310e560a141184fb785363eda72bc7a71cae1cbc43a86ad22ff0a0c1185055a0aa214a8bec8931d1d45ee18c8830a1132e2450d89cd12ae1e4441285a10c3a422446a51798c3a346a8bbc3191eb13e5e40e881b02863e5a8bac4f7080612ea8b9c4b3005e03b42f45171835e396a8b7c2d1001d45b63e1887aa25704ec895516b8c462ce28b4c1451b15459e0798344a2cb11742c751638036421a8b0c6910e2d457e1b0829b078945763d98872892b006c24a515b8146003a8acc7350a0a1fe28abc09f0142003c8aac1d9007d080e101801ca2a70d4c2c8409d813a003a74cc67f0276015c74c51518ff6092c15b514f8cea05946fd87fea29b173c833514b9a3e319c855514983aa082a8a3c5b90b1d44d620e9134a28b05141d68643007d450e0be821c8b0718bc432812d0b05450631b803ea27f42ac6338faea27b1f0c01f513b896e12e423451398a4e172c33e5137883a113489ac6f91ac944ce55081a31489387670e8a42a2630c1c521512f82820ed2896c06f21e944ae02b80fca1f721dc87d88729a4b1c0c20e85a71a4944a637c86f715a144963449124a24f1a246aa51258dbe1bec37b8a589bc7378c56d85fb15f1448e4b48478a243179c88fc4ef099a14b288ec38d0bcd401e0378309200d446e0b6816f022a006c06b511982320e4a88bc651222b1ef443951138f7e21d26bac59b0a661bdc226841d0a2235d446a511185161f22887c4990936134c21f4d73875e35ca886c27d041943ee0a08baaa1e3006c1064fbf851200fa71bc8271515037e42480de874b0d7c1d24d15907a3efa011c1e30045332e1858d1491ff0efc47f40b790ba02da038c2d700e11c4641187108fb71c3c71b47438e861f6a3e3c82319951f163e2803d0f8d037e29a80de874b0d9c1d250918e0642425eec30717b9008e42e80229a2b1c1c68a48ff904a23fa05bc2d7016d3dee41e8f7a80e321740384711907e1c42851c78921453f0e4138fc2a023167c8084d1d904e34726cac8d11b29386640e8e18a17b209487d507b8d1641ea2bec8250af93ebe4218faea01f0c1c8074f5f8b423d7a7eac3071fa904163b7810497a31c145e84359907a0d62272c3f309c939562808e5499971a446655077907a43c27bbc6fb1eed2f8637e8be0a0c31a2c83050758f3641da800c8252001402641290089cb31aa472c50278d5a41d234dc7b7204d0e8e1f783a2847f08fc34d4eb18d423ac26aec2811ab9422e27b90bc8d831b04845424f8322093a815c18520550d4e02b835298c3318401f436f86de215a885c80d10c1442600481b5199d441e411861d089a11e47e18964a20b0b4441051038a8a2082880c587105543fe63485d0a1fb060c3784409881212ea87dc61d19b143e60048086a1ef1e547c54ee18e123b8287ac83d06ae22ba879c31305fd43c61ab884ea1df357c0278bb0a1db06340ed50eb913a3a6a757c8891d5d43a60c281c0a1cf0dd442c4c3f987e0052872c06306052f562a68bd49baf00540348dd685430f1c1e682670541438e1d58874a1bf002486f50e191060dfa86fc183199d437634781750d71436e0318f36a1b31eb437750d7881e1ada86ac5710ad6152421d50d38016021a868ceeb0149433e6728868a19b1c1c009830d02aa0a74288866b135626b448c896913ce07d478286b51989432e2e48830a193090c12483cc8ccb188433250c79186005a862c6890dc13cfe2cd8f3ea1871cfc34589990d720d240cb82faa183060c0e050bf8e9a232a706c78b1c1a368285ec40308d542ee2a88820a1731d7442950b79de2230a139c2731671))) (q (ReplayFast.packedGroup 6 0x28f2112c0390f9a0892110c7bf04421cb29b7c74920ed4db62f5867f026603f29b5c87b26b6179a9b4c1b705f54d9e544936582622a3a9b1c13115794d8615483e2a6bf41dc536535d95c604c456f535b89f635a28a0c63b22814d6696b8592a6af1ab4115872c844b03b407b8225005d4d56017935380f6003a9a6c5e7269a17b2112c225001d4d466bb8a5ea69f2bc45859341185d4d3609f929299e32f5c678534b95122a347308e34a6932a841cd8ab6a68f3ed42f3534595520e6c55f53438f36347a9a0caa507362aea99fcdb307cd339699e886319ca4cfa99ed33d0f221e2c58e533f90c6286c4f387e7163e2b445798cfd16494cf658f879b16494cee31b8502a6730ec45bb533795e21874585533587764c660a29318a6672da44104f2f9e5e2bb2940c64925014c561659314a6634a7c113872d0e6212dc3e6532f951a1ce4547532d8f123fca822c8211c5a4112642c89319094cae52e8a79124a28fa994cf8115554c9e572853315e94c9654c8ae7016e299a946d28d14e94c8e5938ad315ea2c845f08b2aa6430a2c439531f9c2a003a98ec35706a2298a98dc061001d4c6601d813d1ad217ba98bc8931dd54c568388300a627109c007531196fe003a987c13d001e15542f4530d885e489c985c0fb001d4c266729074a60f2dfc96d85e6a60b00fc27c90938aaa424a67bc2cf19ed4ba65678a57163a2bc49748a38a6074bf454953019436279c9238a90a5ff18145708de515c54bf652f80b714f532461608c90a5f7165c2c785bf06a54be65558b2f14f24b9483b52f7a5e22b9a97acaa9165e02dc53b4f439e8629e278cc3d51e314bce26783fd08714bc656a859d15ed4bbe5948ad5165a2bdc591844d0a661a443c48d38a5db1a5c51e52eb80f20182974c44d1f314b9e83a844d19ca1f1a972cb290e722cb2971cab1155a2ae45f08abca5c30b041a58328a5bf00f41da52dd8a8e208296dc3fd001d44ce8998a609827304c78252d9a52615aa6b2c44d1ac94b5e027800ea5ab01f40074fc19f823eba969cd690bcd4b461fd8468a59f2c9c3cd8b20a59b14cc69c52cb97ae262c432880f150e20fc5678b1d230e2bc2964c5a715d54b1e32692c596e2179a961d2c3108620fc55252c39556211c594529380a24a4a728ce511552211c59352c1941a42aa483cb19164e241c59552bf9c42213a95ec8b721554aee57392b9965e4ade3028b10941310f4220800b14114ad6015802d071d4ace55b835f14dd30f661e909ca563394453e8a7b151a290c1a8829d0f121ce46d652af8b1211a2956c29d156d3f0675d8fc0a4e738849398b18a55726ec4f18a7f151a2a1c5478ee114854aa61688287254f08a40ca52a5876600fa939cb270e6e2caa92ad25524e54a8e715884315514a86432886324ce1e44934529f85160a0c3965273a4e62cba94ece4315254a6e45087fea533290c8e78a24a52f051409e85eaa52b00ec01e83bca527044407e4235805208d2948ca7114d229b453c8a7514ca42249464cc3a4a62bdc5918cc315a9312e1608c4aa51f2f844e2c9c51a654a365388a6914e62f84532528b831a208206bc0d701b20454046528996122a8c55c8a711f4228da943caa7157a29d4586869714754a16571853315e54a0e570869115bd4a062a6858ea4ff2a6c2998a98a4fb493456e527b9432219293cc03d00760eea93acd6724e949de58a8aed16262b2c22687c6a4eb1aec3ed8a730346295a929d2531b322bda939c837107e2c9a938cb150f362c4a8e6c315239949be5768b1317c22b2a936c31505f549ae5978af50c3a2c3a927d24f15d949a6584861d15dd499e5968af30c3a2c32932c6a91041496e92d8af6a4c73aec8e7497995e62cb458f8b2524ba1e6c4bc52618c0a2b9a92fc9e7248d39367268a38a4bb2c7c2268ad0a4b72b545968b291646428c51f4d999046366292ccc3d2179359e6b38b150d222c4a92bcb1115ce166c57b5255906e20e45945253904e3662928cc3d0d6d493e30e8b06a49b1814583524ba496493451685a315b549362cd859f1465492e5758ad70b5228ba71bce37150549265b58858a48f29fc5478a8d151634cc54352459686490e55792418c0a2ad291fc379005d48f62698438a4770b2c7c75239898a267291bc2cb0e5a1d7c6fd9167a0e2459a91ac287077548ce09d8057015548c634583a0a45f2c842fd8afca45b1134299847912da24a21c8c02b005a0e42915c2d3068d429e2a990a6a453206c34e85930b2213f42034feb85963faa913c54712ba48966b485eca29306b48a452238f6e21ea910d0471041487e40e82fea43b15440518596a4371a7482ec1af175923162a6846708ca00fc82e82a30cb2003a0a9c15302aa231290cc69d0ddd485e23086f2a42b0e3424b52138d3a31828b2c8e10e6e0392648c35720ee324419450198f6a40622d8c5b122c948460aa835f168a0a82907c697146d46ae3e091aaa41b17ec55f520b88ca003a06fc41101bd48261af83c6a40f3efc37852058a561a125ccc501028a2e62901c8010ff2095c15b5201897246028ffc29d1b5947f6233803ea3f7010c04d445588aa0ca28fcc01d093547de106820b04a60aea8fac7bd10f547ce01784370ad147c6015811523df14ac33f51ed8d4e003a8f5d0350add47a612982b8a3cf13c423451e5836a) (q (ReplayFast.packedGroup 6 0x12e44f754ad81e651fc08b8682a04f12cc81354aba2ce12cc39854a98d5612e4a328edf28b1459e1659167005d529e1868f6aa94b03ec1698b7f17fa0d1ca51c64b045a00fa733c6ad05a2399aa50c7a108a21b7a8a1cf77116e0d82195c32b22860ca291fc2cb20e246c2291c75f0966148c21884d89bf346c46fc923ea93f180442c4c43988639e443243618eaa0d846ec49f38d5627caa4ec1cd0f464312a4dc4cb0d6d43a625984d88b83151c2e085689e4f0934874497192e23c9aa4cd0c3103e51a2861c9bb140e430a099c133292f043c0b4549583464272a34c8cd28d22e7aa49caa30f362a92a48c07d1e6d523e6f682590ec61a7c0da860109664602a46c03b0c762d7aa45c9db14355226307860d119547fe1a891fea90f01fc18154858d261b7a7c2cf85112d520e2a3897ca9032dc4691800e92fb02142b744c3916625f4261493b86ae0b041934517839a24ea261c47b08fa130c28b4f7992e63de2a3fcb5d0bd6207c3938344a8fb2504a3dc837152151e63c88a8aa8ef281c5a1546fa8de2b4aa3ac533150151ce25e9092a8e31034007546f958618145645461a8c24b1a99bc64d22b90ce619c84b50bdd4b2e5eb92cb24d241d499b4b8f85a20d1c1468b8ea13f0b4c84f546da04e08bc0ca84b70e5a0a243e6546b8aa617a42f380f3096200baa34c49f0bcd115e22b800ea8cf207c1a34edf8f563b7aa32c4b70f521caaa31d3ef164d3b763028b0a888f111c76e5461896a003aa2fc4b5007d51766808345050608caa2dc259072551662a9803f01f217baa2bcad516223f645965455937a26aaa29cd9d1525514656d85111585513e83882cb276d513628f933aa8974c54165824d281d51263448c52a88f1874578544595d629b42718a32a88747041a1544194962b8456e8aaf22ca299a9efd3df265150fe4498852a87b0a1414086f4a877053c59c5439916e4272a1bc475141503f607e9293205a00a4812542ba85629daa1ac89b272950ce42c85ed1f262084199902ca82749cca098b2aa84b359ca1254318c8e192c01f542f8a021f2aa16c63b007d50ae5698ae514b62c645878ccb1479491e4dd89e3248d4b8e9718abaa8534aec9398a8f1516504ca13c1311511504e5938ad315ca2c64a098b0ea83f0b2c1b48311283d50964de89c90d6e49daa10d25327fd38d6a108e3514e5508e54493651521508671a8eff14ad507e19f827907c550765678a5715e229cc5708a390a665064482541ba8322b142d58a2ea83316742cf8a2aa82f14cc54153c78d164f1c4cc53aba7562182966c44d0b3a4b32a0ac73728271a2c3c59090a823299c0d18a4aa81f41c419f537d8a6623527fdc5531f263fec9be52efa5ee4bbaa06caed15962c5c58d927721122c1aa05cb1d16522b3c5788b0b164a4cf48448c529b0b22146c254098f362a325b3cb671041501e5b48340a80b1cc419d88209a8720742f18d429b7f0b446df54038bda500619a8730a5d30b4497453ffa67a21828d7c5e70bd2133c8d753fd81f20d1a6e3ccd90f16371a9fdc2d10d52455495353f9844606528bcca8f11c2290a6f2cacf164a45e45854d1190721ce46888de4a7734ee457153f186be37928dbc81f10364fc21b5c02f06d646da852cb251576429452b52e9845e0d1a858cacf163a28e452b90b125d14fde1658820a7eb499400753f385961aa40d681d5254d4fc601f81d3254d4fbe543860515c11f6e3ed88b713314fb62f08346a7d703e431d85eaa7d31e2c54752a7a54e00fa9f3c64f007d4f96813800ea7c71cac9ba87cca7c3366c9e853df9f024e849d18aa1148a298454a878b22c94f7694e93d09c5f00f471753db8a8e4f669a6856aa7af04c455053d5917a4f4e5478a431d2629f2977d2ef15cd4f467c08a7aa79f151c9a692271ad200ec9495303a53a4c0a681d3751ff6340a9e6d3011c794f2e92993029c3b282c46c8e1ca7932c4c52a8ab913f229c29e3c8b70d6d4f162b58e2d25a9497e92f8a0ca7871efc01f4dfda26237f416f53c18e92403a964c9e30fc53b067608ac525922b5a9dfd37f15e94ef654893bb9ea22a029dccb2b0c0a2c329dbc30105f60c5c0444d41903e17b47c98d409def221c77b53b588d61652693cb2115ea2cac5878d2715a54ece98e938514c14ec62a686350bcd4ebe4218faf1e5221829a1cb09153e4d0c55a53ad952e0e6c55653ab90ca4d043cd9398a75341dc53853a78e721f8a9d2c06306014e8e55380b714e94e8655280b714e54e7e02b800ea73b25b44f5539b95522a7c3028a98a7332a8c1cd8ab88277050c09d85ea9e473c8c57353958c764e542f54941928221829cbc0b714bd4e560998682a7270d5c52f5391810215aa7fdc4b71ff54e3e30e8a9a9e533ca455e538d82263502112c54d0076089432585e8a71712dc31b85e6a71317a42f6864d1ad1090e3f382430fc14e1e5168a4b1da22aba196cab9214a295210ec32d065209b410e538586be2a5279dca7f150e2a0c2888f3aa70729fc46a8a8a9e7729fc79d8a8aa6f74dec54c5381903e396c5b85029823240a29bfcaeb0c0a2b5a9bed375007d4dee1ab8a6690f335a49ad864d10f14ab69568a52a6f300fc72c800ea6db18ec9b653778c0a2c229aecadd26ba2b929bac72b050a1cc24a0c94115154dce0e98194a6e32bd45728a771806) (ReplayFast.packedGroup 6 0x359457554bb952e2b14a5d94f0aae32b0c56b8adb2112540a899cf811545400e3e886892b1a563c8be95711f024ca454d927f148a44cc54f8a950f2218742cd8d39089e1144801834910b21cd4a9680e319e5400e14e83070c3a1e4430386032b2226d48ee874d2005564640882c5058621844568a19119e1d34222558fa586563c5558a7914ba3c8c59482c10091563e3e895711f024e8454d8a45153e4964470558d8fa24c92ac5cad1161a169c5968af324ce49748215589949229948078aacab0f2a8453780711635394e79f866b00c60044729540daaea3afcabc940caafb224442b88530c02134426a939529f55036abe940c9d7f561c94e905522fa2244760957d15422b2c58d924f15ba2bb44218ebeaafb4a7454987912b122a6c54b957d153d56263c88ec11b3e28644e4950314fe25a420e8f3aab0f55d4547558595aa2b9c8488b10ab0718746ba5581a1d2527aabfc791155a2ac455a957da1125122abdd29719ad55e6449837eaaef1e4430e8418aaeb223c62749c594ea29b4532928d138a29ca9ead3d5142155ce1858a24aae329847fa8a788647227c2e68322a26f209c89b556f8c0a2a7aab6c41d0741422e2a685e90bce422c97d556ba7462cb2ab4c28703c1559e5958791165d4f5e9eb9010aacb2c5c3c88b1aaac7227c1f1556195522b945978b0f147a2afc53b93450d2d0a9e153828ca84f509c5485531aa622a0a32cc6a30cb1557e43b887325be4442aaed33d0f122ca2aadc5472ab3170c2b4528f95b64a3c56b46d58daa1b7aa05d25328162bc44098de4aaaf0c44884c2cd221155565739553883a2b52aa8c25304aa0c02309c533104e10742ce94491aca271c3a6874b0c25553e2e58c1aaa9b29fc3a48d3d083a2dec6b28a0d21562ac2685c74915322abca818d0b2155552ea8d803ea7af2a3c95ec74902622b9c56a92bd15814d96015802d0966546466b5011a0222aaa87bd3651525349e5878af50b36209c3448b2b15a610746ba8d270c36187c4b3896513762eec5dc86b72892091c87b52bda57a34f25adc3ad075e2d6a808d3d7154d3c4e2d9953a8f4329345588a69060e0b046714583889a36743448823144a40444b3896512de29f44dd8bd71776262c45e8e232286251478985830f4143962e68c6a98770c441be8c3a82cf0c2c67140d982ce173406c908702820f9261dc41d18760afc46f89b912fe2ee487285609877107417e82fb00c6065c61d55498306003a62fc823089a317a3d0c8230d1252743d0844b16b11e8641186df0f422d62aa3c155018155161a58ce28c272604309554394163762a9fd53f150549d620e9274aa83002c052553fa4a6359c549940914fe2a4462989c713764d2c540841d1511184e3098560aa7b16e4a9dc54d0b1e422c2f3553995ee1e6c5785537959e1e6c56a553595c21e6c5735531939254c2a99ca8115222a2453f8e61083a3592a98cc5314fd184e0858612aa5f27544f0552d954e291466d8a94aa57295452b86911496293452b8a410a665332a94caaf14c6339c514552789f612f248dcf3729062fe448d8858aa4b2c2c0aa8a38aa472bb4579907b15de1e2457955219b2e216296fc03b25bd547e6f685e91ae309646b8549ba93e12cc39544c7898e526aa8eca6f0d1229c2a38c4ff09f651c23e4c03b00721f22a8dc88d20a554668b985e6aa2f015c2f45515849a2d4aa89c7d30e4603b42f55511836a003a71dc6911c75543e25b8a02aa1b04dc0a080d89d333a642f44c91907a3242a7dc02b19ad519634f94649caf1e9c3ad8e5729f61fe249dc83d1275542e44b8f37027a4a4aa84c89725263cdaa7cc40f21b527be25b89ee90ff21fca7c4f7d86a220f4503893d21560c9c39a8f7ca99b211ca665505aa0a2b2aa83c00b097954165898add26fa2bb2a81cadf15ae51245615243a73649f49f7873f2156490aa80c63902ca1a0aa7fc3b129fb399c0074feda63a3fb2a7dd4f90c9a14a272bc02b005a395aa7cc7a710e51ca640d80fb0e52427aa7bc64910e5395e72b802e93e7154c4f954f5813e003a72bc4b31cad43165c489e70f2a431413287e2a0eb151c42b885306ea180426b84d112c74d3479b445392c6114a4a9c95320e953ce34494f296db2db442b54f3976e098c35b54f18a661a62a77c56b29d65302464c8c912bd53b67c7856aa9d73e3c91354e9844e427a34cc8430d323a764218e9ca9cf0e7473254e58972003a9c7c081120524ce079893322cd226644c8856a6874e3c9a154e3895e12c423854e187523e261d3803e93df27bc7c454df82622c32309c027133e184aa6ec22f0329536e08a811705f936e66dc90469ee72b8c0988ae48fff1ffc7b9872ea9b31d7c81354d7838206240c294aaa7f30b449fc54d5889e0fe2a69c2d10689534665a86baa99f0a0c1a054cd8582237a6ffcdff2381453e15687ab229d335e2f38cd70bd5532e42b90b910a630446b18113244e3cdaa64d1c1074e0f9aa63cce1298b0b4c41054c3959a37045674cb58582067465a8992a983151c2b44dc1907e3702a5fca9b058229a2a5eca9f058229b2a5dcac50c3a2b22a5cca611f5e298aa5bd1c123613de67bc84a8916f1d0c45b8240a96b0dc40db82cb05f552ce3569465296600fa872c19721c9480600686ab240152ce3d59356a96314c42f454af8d56))))) (q (q (q (ReplayFast.packedGroup 6 0x56fe53d8a8b2b7e2a04715935114be14cc9eb889f1c6e0d5c5128a8d0d22206449c892517ee290a7f4c79b1fd2285c6a244e3860a2a042718ee8891b22748bb82b5091a200aaeacaa50e23187438855c9913a2fda11ac23515214f2eaea95e29e6b1734654423594f629f411293bd279608d479a92532bb657245498a8b2bce0c1471195e98b9a20c2af3c3511b3a2a3c5218791053a41e468f55c9ab9257962e58bdaabb7494cadeca93267a56ee997914a9e6b08d444d95dd2bae439453d84c194fa007c79a8a9324a638ac5418a810a6613045454f3583760c54837820f04160aac0f044c19c461304ae78a8d14fe2054521879b0e0254c2260c39b06a225345058a19078a42ac431828f0e6a130211acef7110e21cc14595bb046a0ed22cfc06f0b3e260c46c8c031e6a0b929e5ca7d2bb657949e59253277a56f42e69344abcb576c9de95bb0449525e34194970bd556ee443882b0b963bdc439828b2abe0ed434f95130d921b2c97995baabb74ef4aed8224abc71a7c3ad95e18d921b2caefd2f31f4d576eaed92532bbd567e1cd959eabbf226c41585cd14fa56f69a88a7b263a2a045498a5f2b7a2892aeec89b1fb9576e44d8ef7172e35ec41687b50b9617341da831f027a17a440d85550aa6417400755c98d3e5722aecc34b058214cc2cd815506121a5c1378399072e24bc49b8c19131626bc4a58d89079a2ce414d8ef0abaf1a7c3ad86c90d964bcc0de81b52301575634f875b0d921b2c97981b9035e4602ae9d2f30d9157466ab95d093db247c4f650ff9af6221487f55d18536054aae7c9092b9b1a4454655cb836a2eb2ae4c1bb214e2eb2ae3d2f326eb4dd4addd02b0e61569e18e882caa971814aa5557b9c564d94a9986052a9b52f4aa5d31d156a29b4ade8b10aa671814519536595b62b5c5578ae714ce28b41cd90119f463aec6174f4f862e3b9279ac1971e69388624d849d09ba13fc703d2df10f5342e6c5887a98f3061c3654583863a3b9211ac88510ee2e5c3da8c6519a2077c6c5881b103e15542a9800f036a2ebc11a8194844b0894548432b8b3a14cc41386891e9d08969de85831a1616e4a808225113e381c4198319260508969de8d0b2a02160c2a691470b721644808883d18f22c4c58b8add156e0d4458d956510464d248a58d1f0c1e183439a8e210e721d4450b90a727164d94469893d044a00fc2f4892704c2037419555018a9a43de2dc859121ee451a808caa3202243de44390fa98f32a2c9de858321ee342c63c93bc9a172a246858a8aa7af227c74dc5cd1d35342e9de8d0b0b06227c547813115263bdc43983ad2a9613ec27a95012af5342e5448a7b151654cc2c193bd1a16221c9eb4d0baa66342c2c18e37151e04c437b8a9310e61e1caa65533aa662a2aacfc3510582569aa99d3bd0b96160c41590f7910e43da89ccfed1ee71d245474d0b8b064ef454c8adf15ba2b8c7b98ad7155e20f437b86890e922b9c4138351110e21cc42787871416283468589bd1392279c2e586b70dbe1f8420784430a0a124a2c1d3bd113656ec1828a810b0644e4188831906362fd4544935122b254cc54d927f14c229145138a97283224128accaef28324562a99c6892a662b14534959f149954ce41e8e37283257028accaef14e2295451b95c71599160e9de889b0b0631e62dc882a8b0729ec5458a89277a56ec63c8a830d1220f471b8a81113614cc2c1831726a2264c4e3953314fe16748ac45838a6620f471b889b1af654cca0c8582aa67226c293867c98f338dc9de95bb15022a0c44d85990b9620f42e685332a66160e54995c126a20c5453f8a4318f2160aa99c89b18ca2e5c3c395c126a20c5463c9532ab8f14cc482c30b1209059e0b38a4cab8b0ad4106820f030646a40e183eb04b63782ae1c2b5041a083c0c181e105120a1c400867907d1570634485331326271c8ac8a7eab7f226c77b93371ae556f61cd95a69e9f3d3c8ac55bba77a56e644d882c81333dec04c8328ab6f222441655b596422cac37b85bf0b9e349aa0bd41712114dde9bb8adeab671bf456555b18c3e2ce2ad7ca7d1ede2892784cf091431537e5878b071612537c58855ad965e2bd493594f0ab5716fc41855a99ee62b728a9c5bb22a520d641a8a90ab4f0c2403787478e8e0422ad2c5331f5e4ad674e8a169ae3568417e82ff256a35c2ad1c8312b3b16ec8454bc997962f2418c929d150e5674916c60515214566299868911ba2dec20e86f9289248b435b878722b15686028811101114d1618e8830a5db2cbc55f934525d9567e1ab8ce2ab3b3e0454c559b8e02294aaccca9b15ae2bac5588697145d565e43e8d5910a61c8c2f55595853a2a24ac9c1a323b95646537873714e5563e5378a411b42298a943d28715c55636089811716be17ac2778682ab173f0c4f087e6a6874cf4961925328161a44a988a191c7a367c9a1558390ae326c300557f90ae320c5f28b9309aa4e5466b54d1954e2cb458f8ae3162e210c344958aa9772adc5508a6f16362b745838a3507361a5a729c98312d2316c4d785611ca611fa883c7d1287e224c74787351ace4cf484846138d123b043c8957f2ae2184cac1958d29761d343a5841d0a22441c54d88431a3e286450b89bd29a1560e534958314c95636ac695708c272b243098aeaab1b1a24a5d841d2122) (q (ReplayFast.packedGroup 6 0x14cc68d8aa1101a1a62309d1290c25425ea688a74a0071a7c3b186c92b8e1b2a28ad0031e9e089409390031e1211cc702887f22fa080c28a8a7b0c532a2c124d24b24a6514c5408a830f22367c50f88bd1432286c53e8a8718b614cc421861d1e7e180c303857b089e28940aa857d01262a2434486f712120b1c31488ad052a43144678249079114569259253161a2a9c58f8ae3250a2bcc55e8a3b24ce2c5c421868902aa3ebc50c8a1d18b624244d786030af60b1c164866b1b12113c4548514a007381443f8225024e080c92990031806160c9e84c038d3e1d8c36486cb032e103c8be93771806210c89993651e523d143c8839b241e2c22601d24b15322a6c54a8a2714c201bc1848c03131224e484b8deca2671d8c34f86c9081e494c8be884326ca492c6cf9453143244b44c18a5f18062892801c87f044a080c929958d0b06561cab591330dee400aac6ce0510fe0894093917d0406515ea2b94baa9e3210c160958d156a2ac430e94f0a8af494c9a88a7b1086514c9b292a1225a286450f8533121222f43449288a6ef55fc5534f098d3e1d8ca4786ca9c0b21fc5494127840621fc1128127112622447028f090a9a16fcad585910b1e54ec94e831d062e116422e937727bd4d0e5848b1f163a31dc5665153961a2a9c9428af3157a2b441cd8c5e9deb0e6c68f8ef525c130fe9298af716462ca45608b11165a2b543c486910dfa11345f0851125de1b544e4861b0c3e2794a2b829d052a30fa784ca8b1c0a3c247a79153044a21fc1018127112622447028f0915260c5c76095b303764ae49a155b3a962179c97986cd0da220743bb906ca963206c2a98baca2a70894101887f024e224c4488e051e122a4c54783171dca3b04ad94f09844a049c448887f26a22a4cadd8a8b024e080c43f822511262a4c99e92531b3e285c49e945326a24b0c7848af1156229a434892e113260374a584f09824e0894449887f24a6080c549933d1b3e28649a88a81258614ccae74e05a2a629ec541887f0406089409388912586494c449945315264a8450c8c5b151e2a0450f88bd249657542998f091122224c53e8a87144a473c30e8a43270606ec18a95db10a2381430055db85f60c0c40f95a10bd13c26961925328a62a4c9508a1f117a4cf494495cd1e115756aea91538a9a17a42a691532115575653d820310fe4b0c11281271126359c9298a93267a22449258d9f1432286c5478a8115062a2454589c913361bdc62d853308a2113c48482c70592289454688a90afa1cdc8628b38ab772a8c54f8a9b24fe5752784d5bb26a229ec9b294531e12367aadfc4d10efd56ce9a186f72b6556ee5739445155556665778c890c262bb2a68caa705825342acbcab5157631dc556558d8736347c784cf09225955fe55e957187364a1aa22caf7147e29e45608b112bb22cb2093c225024e419eabe885710a60974abf8d792b1a0e22093c87f253a080c1128d9310ae206c298854d069220b4415859920ce3214ac18b71024e0c7497e9328824f05cc9a88305253a4b0c18f8a7b035e514c9b286cd225a103ca22955f267a367c30e8a19142e287c62d893d117a3cfc2bd8329064e4a245128a8d0126049c10b8628aabf28fc53c86971581419e1128d93105620b4429885704ba154c2a682031b2e1dfc5c984d709aa335c01d84712abe35e418b831520cd557e18d831920cd551656f8ae72a6a2b7489495709e57388c53e4c778e6e4242101c2250406258644790b8840708943ba9575111e080c42b88531af2304408b81130d06147c5af44ef911e2582101c22504061dd444788531b26215c60887730aa6044c41685eb16be0c74a93803d09de480a101c225111e3cac1014529900638242944203844a223c4b0888f10a6364c42b8c110ee6154c089882d105610fc2f58b5f0ba231dc27b84ef0406125a972d29d1f0121fe112887d1ab221dc145887f22fa0ed409e95969d3329ec9a88e98a25b5664534487f844a21f443f882d10ee557c1e7885690ff08943ba957510fe189443e882b105a4d446c9853112c244b453d8d671c6e2a0453e8a5f144a2a341a594cd125e09ba896c305063a173c53d93511ace2a048968a8914be290caa28a7ea25b2ae455b8ab115762ab4423832a9e5b2c545678ce314ad3a6653e8db99502297c5438f2d144908d647d80e6844b089411a854d277a16e45fa882b1062226c74c8315225a1a7ca9e8db9104144b65218a91151e2a2c37f92b09d3308d42a693bd0b721644112882b113620c45fa9501228e44b434f953d1042016416a81870d9a120474c512da53a0c14896831d15264b9497a512d95224d4489692e594f64cf494e95bb14f944b65738a79155628fc972912caa9b0c6418893dca6ef55342f349538e02296a1e9d2bb26ee0f4c54c8adb155e28b4570931d073605544a953d594f64f547f6554daa2e35a425e904b23f1370e3648dc308194ae695c87010dfa296295ccad10dfe29221e9d2b926ee208c3028a9f2a9a28ca11ac23507a64ef4a32c89f17d547e626886c8997714fc65d506f836a41ba5add5b715251c46519871114710f4e11a8225277a2a4453d83d323f238dc549889f17ee4e5a1e9d1f9113e3bdc439882d07a62d6c88884f50d0547e624695bf150512369eb869f0eb64f2ca3286c90b96149c26e848d23f1) (ReplayFast.packedGroup 6 0xf0c7f780689d0f305405685331c8a2c4492b8b2d15aa30fc6ba900316353a062e7801b1cd219740a181391b89391695a93ae982b0b5ca22957f0f2253c24d0c02303ce2a049dd86150c9a193c4d08c15150533fe3c48c76982b29f460a8533152221f479095a71d824ae45478a7f089a34e43c3878910ea2a343b183b50d3e4a7a67dd2af18b626ac4c8896b13ce1134288860310a611f433587352ba233123d0cb1715a2107495787a113193056548887d151e3054160803f1512290ca2e900f072a1cdc43a87bf151930566e78a87151235d453f49a183ce2a045418a7d13422a3a4d2c3091449268651295d9150d24065878abf15ea2cacaec8a3c83cf079c53d47a193763a1c35b41e780462a0416093bb0c2a0b5c0f38f810f421f9444784ef1b9e25849618a8311fb29fc1958a888fcb2afc57a95a5165d1e8616086d912c24b0c5498e45282e286236cd2ed161d079e9dd81e709de2a420f3c02327762214327864d15020b0430a82d70db218cc76087e50dae079c5588aed0dc72b141a587a083cf18549dd82c11502193432788851d821f9429981e7155a113485c8cdf108e2a320f3cec105820d2c47e8b072a0a2b2c5298607131a26444ca844d0e020c1c60c896b171222f416e8fd51fa61b8c78588cb04e2079c28388d691fb221463d82d710a642e447e87351372562420e8e348fcb2bd401f8b1915a614cc3da844d083a1be4957887519be263413e82831ca226ec67687fe8db32214327864d0db229f4160834b0fca2402486c92f13164aba480caeb007e28bc80c83951e211f9629987e491fb0b5c42990b90e6a403ca9547e5910a42e41a582c1151a5334497826f14491b661608b0f157e28f401f834b1e221ed467d46d7911e569a319c5cf1af513ae005800d05a9139e26a852c873319ac67f90aa843b0f7c401412b8d2a1a4c3488689107a14cc095875105360d645058a0d140a316c4f388bf043a15fc2bd84e707321e448a544e789d613843f24399825e18cc4d089a511fa22cc740839725c1087636b86d9216504ae41e834b05821834034812b125e0e6c60a412b907a0d2c160853300d222c4465892f11b2240449088a5117e262c505821d1d023d8c273812a80d3232c46788a5121a01a416f82e3060e06a2095c34b107a213c26582c12a0204ac1cc92e0aa0318cc4d089a516ae22cc1cb8f7aa9ff1e4434c54d19de252b63a681a5176d51761a5945c83371bec0cd52a190ba4a82706c7371c19359637c8d649ecf20947b34e8b90823a2a866c5ad219931764138c5c9a5b20fc696537d8df24df299cc8232671483e3e8920e9ff712e47fd549d8f6e53dc352901b185a21cc329949c912b225462754a18f6e221c43986390d4a190c43a8145293b308c37a803f05061ccc94f84d122e940561849014a8bb0c1caca52118612484259fc827167d339643f8ce49b871a846e154578622297a450c8a12b8924ce499802ea59721fc965536da7d64db2950d2532541346e4128d1a9c1b20fc7064f1186123c427f4c8231fd1271636989c498bf168462f542190ba50826b2c8271ac947fe41e91fea89700a4a564fd38b3a3f4a7b3c62d1ecd3a2e4128e8a806b209401a54498b8639f262ec45118b91b6e41186da9deb210c77a4dff914237fa9f8c83927e1507e165945ca37b08bc8de4d2d904634b2252c2cb09490896411822484072094101514f8cee453a45bc839116d4eb631d9512a71b2094a505381874e507a67ec82719f94df6413944888af2dc422b53398df65272987c02d28954c160a2930ea54f0b4495349058b56241290dc00d2435314e4138c52a37320e48dc50078b52401a8c5c00d231543d616090f4a047209481148ff864223fa2e2c5c5271d37064118dc0a55f16749be52a38f7e53fa934c6452a35483e369955c9ff71aac7fd51e5a60a2dfa625c83d189547360a29338a28b0b348e6488d911a4512286c25d0a1945c635191708e9f16843a7516b8a8e17b28a9c6352a0144ce40d9380a12f13f49574f33859a4792082c69d02093afe199938c9b332174951487f90ba3662198c3fd066114563b18f32844b0e743d18868840718746e04127808a0872011c2250406049c28a802310fe3c24845854d0b7620c42f3906b223e0e3424e4e538f221a24848874d0a221bdc411884310c632d450d8a1d14c6288c4f389af02aa1f9c3358665052a3bc48b54cb58f221a24848874b0e9a1bdc411884310c6286450b89bd196a2ee2702d3ad15922ab45328697145521fe1018225024e1454011908b0a9a14542dd85911062179c88f887f071a3c6c0648dd786a617a243fc69f0ec61b2c6da80590c53061c16a4515a2fa2244abe885710a635e45a48113022e20ac2f586830b9612dc295402390fe494c112812722fa080c42685d31c0a145476090030046375c75f8aa315be2c24577939924d22b3458988430c52144429992a10e06107418b8a191ca6287275fc203044a049c8be887f1c0a14542e9884d2006008c8be8dd714fe1bf475f462984060894093917d10fe381428a8dd7200618a26ebcec1154e2c7c421915280473b049299457015a425cacc90c515462b7c5848a71273249a45668b13108614cc01192a10a2210743818a19130625a462d829f0ac211fc6128dd6a18b566476087910c262b749278acb14de))) (q (ReplayFast.packedGroup 6 0xfd644f8adf15de14cc9298aa31646210c16088df125e0d5c9eb8a3700de39fc16f43c39f5e2ae20b3c023000e18e492986370c7618540b38a9b24fe2a64555803f0786227c1fa8c8522fa50fc44c8aa129261cd45f2913709aa132454b43f595322a6c16b8d9907ea2a5c226859d26a2410a1facd9924fe0874553879110c228646bb8908878709845558a9905ae174c54a83c31122214c42b825d0712040408b83f5152e4abc4c88b8907f22a9c3c8853687f31cd454c84ef0eba2a84a49913687eb1cd44488aab05ae172c1958685154e14143c883f525861d8c55086f70fc227944f089bd13922f5c35b94ad271a408c7a443c3952a09845548d9907862a5c226859d255e410c62e898d18b60b0c1628a190c1a21946e0839f11662ce44ba88a9095a10441fc43c39b320b5c1e18aa708971e441fac86107430e8450c43c3952a2aa46cc82d718e61cd46e58a0b07434d4448441678046001c31c92530c6e18ec30a85d30582059c448885310ae1cd42468c8522fa1dd45f292c30f8a12fc26a8a8109920f0c57b8ac515e62bb4644953915e2418420e913513720e841fa844b17ae27544358f792a450f0e29983c3125223744c9920f12ae2e244ed8a17255e2b3c56a803f159601245d2886b1b4629241088395038e3bea264c5cb0d0a0f64417448d9122214c42b825d06920b0416b8d790712045c2648a81202e14ac34285cd114212344218ad5121a1f92450c2c115ee2ac45798a2f0f2209bc5f88ca28db30c7c41945378dfa314a264c89110ae0b5c429825d0712045c39a82c124a613bc3ae92c315020cac2648af715622b1457695390736107437c886b284a2862264c5331252264c4ab8a17255e2ab456a9537073621aa195c5cb0991059e011800702ce2a4210ed3d70439059e31d86370c72185429b8a8102ce0caa246d2530a6612342ce92f729fe2b42195c89f24a64f5c1958319106619c42e5801f007e0aa41f48c2304191236160853319be113492e94ff15a90cae41e835705820b5c05b8f2317fe4caa0b3c83d05ae14dc54082c124a64f5c0b38a83043a494c29994191252264c66f8957142e1134a828ad5091a530a10ec5cb0a4e45dc00e908282cf1ac41ab82c105ae087401f8a2f06562b1400f853902cd0cae2e58c7322ee3d6439a8ddd1499087641e889f058214cc19588df1326281450b860f20ee09043068735043a310c56a421d913e172c2939041043a3d6229cc319114245da29bc2c124a619842e980990db22bdc5588af510860e6c1a5860d0c1e3ebc50c8a1711b22424503893d0a7214dc2ad8f7b064e0b8c46781771159377618289b48fcb2b041378a3e8db314cc160925305ae1f9441e892911be264c4ab8a05142e4abc7f6803f0e6a1b646398e45152531ce44d852718e51b665568faf15a9138e55b826f1469079e15587fa81330b045578ae715ca0d2c421839b227e3ebc2658a17140e24f404c40078046079c54586d917164e6c9df880d100e204c27186d90d12377416b8f8115021a543498615000e3a047608de5256e18147888b0c9bcb204c4068b2f1656346c5694007800e4eec587400785ae492c3028b2f1656559c51e8d1b10c228644c18c5b0c064dc479f84230126001a6eec2d719cb3e04388c89d06320ad4705865d028a377236cca7b09c638bc34886890d0e1b64718871126fe2bb45788af50ec61454480d02b0e591c4627182d7100e1b647c0880d102633943488689102a174c480884d0e223a047608edd200637945944edd9636431458b471185ae5114a5d937718062aec58595d90e21240616b88071f0220344098ce50c2a24047408ec128a63b745868b111e23346c5644edd902620343028b2f18be2b4a480c815100e0b5c480954b2a651b6627186910d12204c403880d0db213bc4b08d668db30b5c6728f810db23a0478893cb1dba2c9a788d27d16311b6616b957b0db1339654c8aaf15ae2b6c5738f8126ca0e6c7408c5f15852e2e642917d1acd1a667b1803e89c7193c32693bd10fa1a44343803f1ea62a3426fc7630f7e4a7c43a445390022e2c3fd41e79516008c30a81e719ca138c9298f1115362bdc56b8aeb15e6210c3c888610d32286450d85390a6e26f44e489e726fe2bd4642943f15da322439a91071b46266c3f090dd09be114a788ca7b1502138c67286150a66494c788917d151e483c34c8a929e2314cc7888605161a53fc5884f11aace56b2271ce3719ca193432784e31e220c6cadb4f63875a444a788c8890c9e193416b8c151906397c01f8f0ba87e45f46428889075a21d413f83e907ce0c645f28381038a13448998d118bda33d481644e391122a6401f82c1075a21d43c3827f0f7e138c642943f19062b7439a8d1102d60c6c7fe4d1187d20f9c1828319069226d452544e395c2211c1608adb15ae2b8c57283571a221ce494792ff0432282c506890913b632ec71d89590746138cadb4e878636173c7ac4ce58eea4ef260ad22d150d2686326864f0f4300fc1d6861283cf38dc0f34613910a1ed443a41e783ce29ea1e1cb1722521e820f3c02303ce2a0416093bb0c2a0b5c2e989a10fca3e0460a8e811d0e3b045628af315ee2bac55886fd0a221e44acc8843275e3914309834b0736286450d8a1d0a6e400c46c89c913ce26bca058ce50dc23e7412186070cd6) (q (ReplayFast.packedGroup 6 0xc4444f863b08322bb401f8ac50df254fc15687ab229e0fac6ef837c8833008c31b85272af218e42ae92530c7618547a9853315222a2401f8a7f055a4abc20e86f90b3a263461d8ead137600ac2928787269637ec94d412b94f6297c20c82c902562a2a164c8912b0504ae16486910982008c256863924a62a0431c86910aba18dc2cf8a9128a618549d78a1714fa24f450388151ef61a1c85583510c1e3df430683270f9a0984095459f957656f459344c1804618e431b889b21ca149caeb84c1164d0b262cf80230c2a12b431c863715022a0c319869f0a66494c9d78a17140e1574547899314fa2a4416482c72156183c1ac860d0e6a233c36493e3115a103c24f94d48c67494c9d78a17140e29f4548932f2155167e01186390c6e226c87285272bae130454845279136172c293883320d6420a256c0230c722a4a24ac5cb106110665458a5f004618e49298615150212b4aba889110a6215c82a87351b2e180496184d709aa2a4c99e8a8328a621ac50c8c5b151e4abca298a7d151229fc69784190b96110c521849507ed12b654180230c7212b42aec83d10862cba256c0230c7212b4271ca8f284e2a4a256ca81004618e492986370c761854a298a9310ca286453e803f1522316c89f92af0e6a31cc53f448d837641bc225c20f041609ec0f042078d3e3ea2034c207000e01a45c593bc82cf059c53343f9a22600fa034ca8b00d255e49de4249862256da034c0230c2a29845348a67104e14cc1248a7500d229e4421844a80d3008c5308a69104e09245338a6d0b3614cc30a864d0c9e22246b9803f10ea1efc81c806919063c2c0b594570b9e3542034c06914cd09264d08ce4840f2a2c53d82070d221a2440a8813100e20340118615000e09241fc848d095a2a247848b292756573c50c44ad804638c430a8a81095a137e55a84c98c0a2afa256c8070d2220543439453245a2c445858b0f1f5e3df450b448d900e008c53c8a6702ce3e04a8e8a7320063a0460143f98046193432783f9277a21f482a95831acd0fe6348868714ce29b4a8e8a73007e181453b887d09bd092612483c3aaea4ef21d0d24d16310926533816709de5472103ca8b14f62a0c5438207000e008c54083a10786297c29993bd28a6494c30a82491e124b0c5478a931282317c50f88bd14fe29f47a792988493081c003802315020e841e18a5f277a514c718925315122a3c53e8a4307f2092418b848d0e6a526c40e86ad0d5627f403a800e891b55dc54943f9952638345464207800e2a041d083c314be0fe418a80231c5e06ec83781e1040e40bc15d82fb04ae207423b43f9800e008c54083a10786297c9de8a8f07f2503437e8a7e87f33a04124c24915250f0e1d080230c2a4ef443e8a83150e38dc52f90552b06334453e8a8f151a2a2452186f70e6e1e24423859b0a6634e466d844f13ca26f448487410d720b2430390208743008c30a83c324a64ef4aba8a7914d2210ca5c853307410f0e1e1957514bd0f0e0b390ff00462214319882d060a2a44326864f110a0f0c309803e87870e545cc83b504fa0f0c39a87fa87870f0c85592408787284445e95af150d059e53680698c0a29da003c023000e059c0348a7a843b224476340698c7218dc30a806915162e2c40a8687101a1a243488a81152608741e183f915220d5c9298a8f151a1e444308a17140e213c39a95d327c50fe63448813101a2bb458b8acb0b3a346a1e1c2d727ae0f0c9e58a8c8787007c16b8b1915da2b2c51a8357255e263460c89250a72294a10ec89f24a6172c10e80b706570c644194069902a18e492986370c2a0b5c034889110ae214c1a4825d1af20e2408b83f906562b7c5918ab9275e02dc50c88d904de28dc2e68dcf24090cae44888151026203492986890d2202641e1832b0a561a142cc85cd114212343b18b251a362b3a246c6891026203458b8d1b15950fe627790b91acd0cae04c889106560fe43b18a8c87f3559455b8ca3143202dc46c8dcf09c50f0e941876315b9026658d8763165101a640a880d0c72494c31b863b0cc218542e9809900d200fc5918ab9164209849cc913f10ca18343078a17140e24f47bd893b0257234c493823e80d3174c30a86610c72494c04c881510261a1c406863705ae1a243488069078604ac9d7848d1432316c1fc8af5255e2b4a1fcd253275e285c5038a1911b20b5c1ab8fed0e6a1b2436592f3032e4f8c1718b2515e22b3c2ae8d1a8257026457b8b2d15822cbc97b860f02550f0e1e1848d27964d0457883f9159d12369a48aed15960fe64328bcd255d0f0e58d93cb165101a634485d30c2a198431c925301320b5c1c588150d0e18dc31d85cb07862a4c9d780b71432285c46c8a07127a0fe433b8069091a2afc1a5826f147a0c748b1448d85ae0d5c7f687350d921b2c2198429032e06e40d782e3005e003c03180f1023501a634a86930d12205458c9349156e0d5c3078f7b0c1a01a21fcc8d90b9620cc6e7830507f22a0c54883570823167c51243f996320d5c27143f58cee421a1e1c6910d120f0c7a983f50e6a1d6c593913f15750fd6639803e878700fc58d8b290eb631ca0b3c023000e18e4929861502ce2b7c5778aa3164614cc16088431d3a237c50b89b90786227c1fa8b21190a45f4a1f877511322c4c58e8b1f17ca418426a84c91599) (ReplayFast.packedGroup 6 0x28940aa830900de078c2cd86b103d626444ca8b8911f2067c1f841eb8c0a166c0f188270a661ac4512806f061205542768603081e07ac6c486dd139a23dc06080191192230c0708ef10cc6090c93346dd8b3614cc358819f0846257c549861d0afa089445941eb89de081c5978203164d072e53e8a5f150e1e540e586ff03d6290a1f8c4ed0182180c46441eb950214cc4138c5b0b361e540e586fd0fa21b740b383f11526187479f857b0122110c53f831d0036173c6e281eb0936446c219803b0a590fc6540859b0f2a072c37e86ff0dba316c4798983104e059c3588a2500de0c240aa84ed0182180c4648a5901c1072e5438a810f2a1b7462d816718062f443588c3b0a66209c2cd89830c0e27240cf891914860c1c14e81cb0c060fc400b8b550ac1067e413844f2909005e46088cb002e067c0fa43f19392236441386b107e2108c48b895f058a3f540134c3b904e316c2cd8983139223cc037830902aa401c27680c10c06024c1f88c3b255e320430e8a5c987723240e58e9e98072a0436e8c5b17a2059c54086dd12b2078c2cd89c918b623cc4c186b1144a01bc184815509da030430183f111922f469578a598c3a2a4a464c0191192108a4bac44d1c6525662c18a7e922f1ac474f81cb14850fc6413844f07e21b7a483c0f3068d2376210922c909748b43eec4ef151d1e565408167151e13bc60a46dd9502059c03484211829199e32783b310ed11467fc845086bb0c240aa866b0fbe0f341e5835b06ba0e7ca73461b8c16182481b455f8fc634c41e64451974a00fa210c87d237d0f065c6803f0c9e21da0b3ca5f02ce2a2204bc6f70b36187434485331a72113c22889bd18b62724a568bd129a2181c79f93390396233c59c80971159059e0b38a7c852f27943f3829502f2188c3108f8a82f328644f289ab02f219aa0b3ca8302ce2a2a139c14f0cd505e643483c10fcd059e5438421150205e40b380690abe09cc30e87910c0e35d430d892484e7494c1398473052d186e5218307053a237214bc84d0642174c52e8307053a23744a689e50fba1c3c14b861b0c3e199c3ca8b390dba1d3477846dd8dee198c6ab4667853a0c1c37b80e50fce1cd43338cd307990a5e183829d11ba26ac0d185330dee166c30382970f2a1e4c36e8cf317a252b43ea8b57287619aa36ec9b91386262c48f857b0dba07ba14bc607060e0a7446e89e503461a2429986f70b36039478087e71a721d34285844f16ae232c461884b120e245c4c689c7052e07d47868b39012a005a483c993034e32aa46ec1a30dee166c4de8983123223645e8901f29a207d403790c68abf2a0421081790abe256446e82738d121bdc56a8d75120e186c30f896712ca26ec5dd94d1198609cc9be495992d229fc483c44d1a49157e540842102f2157c54988dd8c3a1e4446e41d18b36401c0e88f0c8fbb483c3ee861d11bb181c49247dd8dee27949078f0113b21a24299859b16521cdc61d455f88e6160c0f1859b04c62892210c8dd151d0fb63c880e50e9a1d2c14e83070dee1a244de891913921aec14b899b271a072c1f6842112b2257c46b88a5004e0e7c162835d23b903960728cf282f305e454444a98f1214445f086fd1a0905e652f816700d221f44298b6d0e6a23742e98a7d150e05e4541426391e6236480a41799502359c1908263129a26ac4ec89e5151e2a2c43e855f0fba1bdc483850b0a1e14cc2cd88270cd2198c3038857069229643c487e31a720a6c227802711a625d449384a90e3605e437089c713760a5410d800129e5296652b83072149241e6ab87e10f12295a3eec6f710fa180c303885706921f7456789070f120a543f1455f8dee166c43e855f19f5241e30386030a66166c37b8827159e1e243f187e10536142c3318c028fbb078c37b84731b9e20b41828cf905360a54413859b144a01bc0aa8e1316ae230c6f780190cd6030448388ef012a262c786455f8c2a44dc3c38d5884c7166c6b3887d137a23cc46c87dd04c62c74470906114aa2b3480a8dcf146d098e303887d1aaa1bdc35c855f10ae0d24416830505be0b1413147dd8b36181c46c88f3137a2c7c6798a5910ae0d2462b86f9225240543ee4c5799e6296435b94f3083a469c56887dd9b9e28ea0b3c16711ba1f74486c90d18872c84a118b2e921b537c486860526b91f7646e80690642174c9dd8af5161e2c845728abf16322cac299859b104e1a2437b8d2713422c9c93987dd0f1227644f28f0118771f8c3f0829b052a142c483861f0c0e300e69c88d3004e113c493897509521c6c10d817900021b8462b94f2920f181c73247dd9392236447989bd08e62c645908b2b0dee1a24587859b164e241c47087dd081e296c80a8443147a56d40f549a193422e345d2803f17172e2c16980fb1f0d2ffe01c864f17324c425d2c0390c9e03e45bf92e9001e2e6625c945897171efc11692a30d5612e439949a1896e1ef45d392c692534ba400749258d12166c29986f71a7211444f28a190c06089481188d71f6e232a486d26129bd237603488a1a77a226644790568fcb0b4c700826b22320182319c86510c20e543c38e668b3f1aac857452781f217a2271c4b9045e003a260cd85110a4cdc9f388851b0a4a9443b4419804618e420c8a8b2af2138a256d5a915cd10665458a81004618dc29395790c72)))) (q (q (ReplayFast.packedGroup 6 0x29f4547829514852686a19885909622daa4cac54d001e163c4c4c3fb1db12446002854d10420b4c0ba89110b7e16ec0458b692116192c0b7895912bf2fe41bc906892b31b2442c842d16d524462a6882105a60b44418882b001e0c7404589110c9605bc052859307f61b245fc885120d124462a6858f0b22100c1a985ee852f2a044888297109a1814a6f495384b20712498c27f04191ca612e8392852f00145488297103a2d4407d893117fa0d14a51872892672db4429493196d612cc84942978a9a245c4104015883a169c28890910e9a0a5c4b4847f216e005248bc54d05a20b4c00784b91ff613a45a44911800a153446ecc5105a60b44464c00f09721dd634f8d030dc217b2034c763249100165408a8700d200143ba922c835b55e45484069800a01a40d693bd118322241b741ad835a23040028069118f224c1b748c191822a4c9b38a8a918306b462147599056166e18d85d0835b2a040d68a86844b166c11241ad8c0a06b2370c0f30fa508965b882248b3f0c6c772459b8eca409a0d6c005190a2a42002ca83000a2a02056c88519a1001600280ad2aea3052056ca8100d2001405681ad182909c655d9525214906c65898ab714a62c6458a86ff053a20e43c48dac835b0dd443e8856815b09c44868a9304e202b4002806906ea4514543861d035a2a042cd8a89001a00249298d670596439c39a8d97276e065c0d8818522ce56fc83e84d709aa0e5494b83bb0eb200f450c8471137a316c460914d092502b6138890d035a09c4034800505960dd42cf8ce1015a1b823acc61d0eb1230e5578add15c62b9c5708e0d14951abe5838b0d1616383452840ad835a09c42cf86af00d200141ba92531ace0b2c18a926d05fa065c0db941f21ce51acad087350c2a38bc74080ad1c2e3b0461f907d267a0e5443492cb143226e462d95051182551457148c18a6615ec35c925d0dee1e563818acc8b3f01a400282cb0f2a01a40028375035a09c4165859f0dc31b8407993b71167070412d90e68eb34cf443446e18596507c1a2802d00523c9ca27459f80d20dd4165926d036e0d6ca0f90e709ae134407c8b710bce1b8400741ad80d200140d686dd0982167a36ec2cb0d5a08bc3ac92370f5200fc07c834529b241c22cfc00500d20b2c36e859f109638bc034800505961b742cf91e5109605146a19092909703ec40d87290dca17ba3eed47b10c11e562aa88208eb31eac11692368b3f167c00741ad835a268403441ad84e201a400281ad10361aac356890d0e1b0dd438694e9001d1c368738769126506b61388069000a0b2c36e8009045e1c3445181ad032a1d640ef828705122d923acc4ad00d20b2c18a8ccf0eb231aa256c4ad15bd1d66a6f86052b6a2c620d6c069000a09c436e870d114608bc0d681b129ae459c2688ba71c6217ac07c8fc51b7e0bcc416470d845e0024165837520fa45141a280f316924edc99894d68dbb01a436e80048dcb12cc83846e19c9e197236ec2cb1042167c8ef46958c9e4c42349c76f1b4d19a69978a908cc72dc40da850a899300ac264450b8d961b3426b944f099300a43c0445189522ab2227c69f059606d4a6e442385962dfc07d8e4b283e0bd403043f1805206f45d7435ba0e200bc079941e852b0a746e34271800a01a40ba93bc844b1a7c3b284b31a05074618a91a0839f1a7c16581b5045e51b43b3876522cd05d6210816702e9072e99a86d082eb0dd48738bf90eee1de40799167180e129411483bb028a00ec5af41678ec6439a002c0051505038637e8fd8800b00145454099878a0f2c1a4866918c62162002c005150d00de99b803e800b2a04302806902ce0014548878709de108404c8b2d267a1a7c3b18036813310843c386b10f121e4490780990d3e00de01b95d30e550016540816700d2072c50c8005156a0384264412597161142070cab50b36209c2778421157a2b0485e861d157621844068037155a1bf475640378ec61a7c00cc6c908664922002c005150d005e1358232800b059c0028a8111ba01a2002ca5f02ce001454081cb1432279400b8019152633244a983f0803311cc27787dd257214441f887e7053a297200bc1cb002e286400c4017800a072c54081670fba005c37f8a42802f213450c89e5002e29644f2859b135625344138607144a0c240aa81d10cd63e4404a850b206e1f8c78383cc802f209c35880ad14862a4c1838cdb053a1874101902310c2089430187e70c0e2044285803711ae27743ac8fd51262005a002ca5f02ce2a040ba80050dfa212a00cca9319922a42002ca8102ce01a446e8175039626ac4a68a8102ce25645128155061201bc0f1859b104e14cc358800512fe26244c588f91b12049406080191182231c46b89d30e1a0a541e5839d152500160f186b114b2180c276859b0c0e0554184806f104e074404981cf018223240028d3701c1073e47888ef1832262c07084231d3e257c1618fd1004d00164138019119223044618005089e1a4c4888b570dca0d6c13881ce82eb059c54081cb143201a40ba88dd0cc507ae28881ea8cc72a4c1f8c59b104e18748858eac82eb01a40b38a81039626ac4f28a1912b205d20f5d0370fcd05d60f1859b104e2374512806f061205540f5897f13122eec47c8939033e401c060809300322304452869505861b840ba8ce683d7) (q (ReplayFast.packedGroup 6 0x54698888f12c2153442b88531af2304408985ed097a002c006840b05aa36d2698d29d1a622db49e84d31a77655824b0c961002934b663382969a4f0b2c9db80f319fd34162a682cb1042066400780fb1096192c8cf803f00c20bd467f4d038d46441267fd4cf068933be2c8858f013e1164669d04b220a003a661c6ab097250c43d58fc89807200c3fc827f056d1b96372872e97a32b9451e942b14ee2c6452d8ad31773205c482426384c628623efc00f014a36f214bcdd928c61cfc93e42438a9a4bec2f741e5914200520ccc2d11f35054e0a98ac30b5228aa0a9c5a70b5a28b2070c54d0d3e081c3ad92f31dbe5014a1885ee812320b45b6801f0a9a1a7c103875b18a24bcc76f82d10e5607843f9820c802b2a4c00a8297150e066400e929d000a024401186470c2a33ec50c8a1b143a287c4de896913ce26bc45e8a8f18061e445408a7b1086367454490cf1a5e110c0708a7f0b76333a070c6f71e021a2428880e10b4e10745dc824308fe19ac132860703ca054c6ea4297952600540cc801d253a001404880230c96191c30a8cfb1436287450f89e7135e22f414b8a8f18062f442dd8ce9060a20ac4518f09198636745468a8114fa333c2218bfd0dfe288454385a902aa19ac3ef83ca999f126c24c84d30a59330e3c88a99007e2a7c54a826119852f4604880150332008c30a929d19f6287c45e8bd1180532d63f08cab8a222a1a601cb0915724e6452a91cf146d2f4604880150046185494e8cfb1436279c3c88a7f150e038453e8bb7853a290a14bd29d2ad6300c6418a81063e0a5c67492b90f223e04655495f862e56aa0ccc0050b7e0664256c3171061066604893dd002b024400280150b762f6c5b68a9319d20c140cc43d3953e2b6c55a8a3314da0d2c137419994fa4d4453d8d9d1b71005604880230c2a001400a8bb7003e06644af8015000a02440118615176e007c0cc84ad29be228ca378cd10b4e2a245478cb5199d0666451929d19f220b495d830515223664a3e83d31432285c34f88d9140e297c9cd8bbd033249125dbc8a319dd257e5558b23165a2cbc95e8b1a802b0244011861517a2257c54388b30122008c30a8bd119a616644af801f1c92078c002854d002a38b418a844b032e2edc5918ae715822cb451f8ad516361a2489481550a222ee4a2a866a976f4a745448a8b22522edc4dc8bd719f7390453d4bb78d122edc35d8735081e56024afc01f200633e44af8a8699f30c54246495f83c6257a669cbd10122008c30a8cd303c620c418a8a8712bf2a3c94e8a93150238f450e89af1436279c99e8ccf144a16a43038b5519ca1bf42888f9d01c234b44af824304ca05546ea4ce59c0a2a5a5aacb551575334e543809120062f440f18bdb002b2a4c54094bb151e333c8948cb50b520052667c297157132d66678a95196a2ab2667ca7b1c0a0e6c7294cc9960e2c3456490611615005694e8a93150e005454a8aaf15722af45568ab7196b298c6ce8cb4802b2a045458a8f0f222a2453f86890029330e5228a270dfe0a7466d91cf02aa181c3f390c9073e3992655ca971fce2912644c40b0bd9320e54f8ff51611300e54a8ff515710a5e9cc8a3714e21a5c5514091800a0a5c0488c030b764aec94e8c730c2a4f32640d2b9163e29543848acc98e7422c0024c63863e20b262fcab5161a2c3c58593f114d9300e048835d914620aa048c297000a153404894c706ba16ec4594b5596165494765866a91e72adc5838b17162a28d456581550a22257a459cb5515010d7614b8091000a1534459929d18ba185432580a50b26110c1ae8a890dbf2a4c99e89a11432286c4e489e7224a2ae46018b1c86bb4a746b381e306ba2c8c5738ac116362c445968a3f1652483c37b8cff17b61b7c53c89c7139a306447b8c6286bb078c4d08a19143a287c47988d9139226bc45e8bdb06ba2b7c56e899b15c50d7699e8d6706ba317c2398c7313362af45868a7518c628ea639cb09157228dc5388c638b52405262fd34322521b7a1aecb13156e2c1c58b8a6f146a1b7c2d4835c98bb15346eb859098af51045714c43893210048874c3f96162c945678a39219a295a603cc7d160e2c5c58a8acb14a633645098fe697fb4c243e348b3852e02440028bd1152615346038c3b05960dd45fe88b305f530ee99e8c2797e22a22603d33d15120c5c5f84c03963e295439b8da097fb0dd47124bf194be2a3453e8a8f22ca290a5aacd6716aa2a325e8c00516db0c74ad54b5595122a2c5438a8f19fe29fa52ccabd2b2e2ada488d59114e905d65448a8d0e6e2a3a048c17501222a020bac9110d461a8440e8175052e00142df800f01f615345bf90930c8e162c25e80610056023a4afc66b184e3702048c91102ea0a5c00280911a9a1a842a686a3001e03ec4af8647103a027c914806119d2032c8498d69223e3c6a4e9c119011d0246002829712221a842a686a3001e257c3238615103a05d4418831d212640c407d885906f2023c03080911526268450c88f314be29f45439007144926865458dc11519265652f8a8d151628946e08bf119cd257e2a695170b212446002854d10420b4c0ba89110b7e022cace864b02de2da44af89a092232444002854d10420b4c1688175052e2654323854d10420b4c168800f02ea26845fc80f30bda35a476c4295951a) (ReplayFast.packedGroup 6 0x26825d2ca81137a2a34547906114fd2e662e6882a96c70dac00289cf91ba330a494c811107e2b847968a7291bb224449944bf95c22c749578ace87eb2c8c56a8b2d0dfa4bba1b5c005099a023431d861524a60fd41b59255150212fc367d3ff0a2f286462d8a83283214cc9c144bf9e46496a1fac005099a023431d86150b9a12fc9a2802119024bbc54889a114322724971851718d60c5c1fa4517942e281c50c89c9251a4cbc6e544cd912246fa25fc005011a18ec1b5c8dd0aa615542f085df001e2e9c7e292e8811b0014046809119850cee00f820e86470e045b186c8854f51d4541408d800a023444f8bf7099a0244153839507520e9c191836b0a622dc4aab8a9106762a4c25f860d15bd12fe6408a8314fe4b9c546436b96fe340c2f3945f001d0a9e5bf8005011a227c5fb84cd0f8a02441b5904b054d0dae0028b7f0646029c6d88531103e2dc436780f32b42145c19d84bf06d5145e1888f3286772a445498c8115062a2c5478a7f151a4cbc52f8a25148611345f090a32ae6004c5fe89c7139e18bc503891f1bb2145c1d242a796fe340c41085e90bce4c1c0ee80f901e60cec8fc802f001e0a9ca2f44cd800a0244661808d0dc212dc11284cd103e5384a5b46e1a14e2dfc9f286e10bd518c60de944e811b0014048808d198514665918af715aa44dc58d41cfa67a218a046c0050122073c92a808d24a618c440d8519072a2dc41dd92a9036a2a4c548932f267a218c50c8a171392281c97193231b964a3228cc6310aa611b440f8b7f039e1f1404680050122003c36780f30bca24a419f8223045200bc01f8519267524a640d892928b6258639486ca925306d4a5846cf8bd609ac1a392f30452061401f86cf095e1e02318cd03260e2dfc00786a1070251aa0e7cb7f214e13340e780f30bca1f4c9f241cf800a133440f8225214e10e434f808d0122494c33085eb096e14ac3188395246a3f141dd822d253e2dc467f81950e6a1f4c1a481af022e19fc2e68a9314fa2a440e788371bb2388c5028a1117ae22f409183c68c631a7c1a387270d9113368538b7f19a50e06366825b0d9102360028091011a330a134c0f907024faa046c00501c20014048808d007600e43e680f9023a198409d84cd121a0e540e7800f0aaa0b4c62841cfa4a629f47118a930d3e174c168822f039e1cb41a2873506922a4441b8dd9141628145088bd7117a25044318c0f078a3d14134863108231044540490d827603e45bf8928899b04ec34f8bad035e4c4209dc03900762e62070c0f927d617a4a4692f3103647e2046c03b000a17340af80e1268a008409d950d02820c5c06a91f116fe023209dc0050b9a057c07c814702760e0633f84cd2919038601d822523dd0246448885710a60dbc1bc8b6b09aa2e4c341867d27d617340b44005800a1534048864901c216ec940859121f60db643e93bc836349cc0d88b1683cb00ec5c283b3174a1f22070c005012219248454091802a0014070809103c9038600a80e12b9202445e593dc81c3038400280910046192c00a854d06da50a4449943f10ae0e04adf8d1086db024407080230c2a0054642836c81c30014048801501c20796aa68ce881c300548be8091179200548be890d0122005400280e12b922584af140e1800a0054048802322fa153434f882101c207941678e2d0622191c4188589001e12e44f993e3085a1b1c1be934d0605079694e9329264a4bd43028c8281c300548be82bf0d3e02440118615000a0c6441885bf003e33e4a1882a9041a083c1408289032e1cb439a8a9101c24e4c53d40e19c564a744278a0b140a23645eb894115ce28fc53c806f05c5024600280e10c96191c04881e5002a476c48685bb0a9a33a4681859f0fbe20ac16980fb007e2e3e1ed8cfe81c3001404885bb01c200542a68c5d0b1e164418d8e870142117422c9517007e1f1400783a704520b4419f854d105e20841ee818f171d0246002801503ca0384639861506da227477580910c8e4a745489431055a114c1d38787050a34b41a4933f068534b692a92bb1a5a2182048c005002a02440f280e118e618541b6889d1dd6192c323854d1a062f2c416882b0b16232400794310d420e9c1568ed91dae20042168285299236cca2148c985a603ec01f806119fe046484d436da4aa4a7495d930127fd0386002801501c223241b6864b0b7615340cc859f0fbd330e5499423151523262dd854d0b1e11640cc931081c30054002854d01c231cc661836d07870664007436d8c96191c7c494a481c307940708015000a153463986470c9606641e140e1800a153468180e118a20b4c46441e5918e0052048c015000a0c6446381e5061e33a4ae49429012231ca0f2c005002a231c18c854d19d20794323864b2b920244a1488311a0616fc2c58589003e112c0dc8d31001e0b4c07d803f19fe01841b6808e9a6350c41d3854d2862370c154842d041a4704017828101e60d0a048c005002a57243258647063233a4463854d033202441e1c03f074e08b4a52800f0d5612e45a987330e6a1e1c5459423165a2c6c3449584812300142a68199002a0c646748831012216fc112801f2382112c0dc802f01e650c41d3822d0685079600280150632568a00ac015078607924b0c54d0d3e1d6caeb88210d9616ec174883083cb00140f280230c8e))) (q (ReplayFast.packedGroup 6 0xdec16580d90f560a14145827f067e0d2483883730a4a05a430a889b24a643944018a9307ee1cd42cc88fd0a2d0366002808d113603840ee837b06de46ec06c827d05061dc228bcb2f259e145a3b8cddf0ff641c48b3909f00521b7206cc005088241c429282cb1136439406c44418596340419f80f301f63c9c9db40d9952600f42378039000a226c3e892530cc21dc440087f90c2a09e42208715067e0d241fb859901b223f653f8a8111fa31ecacd8b1291fb2a2420e8a830fb642c2435cc7b15111d7e44d875f10011dd641b886518ce37623afc66d105511063af8dfb088203cc91587748f8b26f44e4927524ed1dd673389f3001d1dc601c889b100209f40b4436f800a45041b746dd84b6513a367c0f916fe4faca4685e909c6206c396416982d2173433e446d88da5132200d44b1bf50dbe0ee80e1011a00148dd889b06f60dbc1dd803b01f210043e7813b0dba4c12200c2cb24061494838834522a20944a3f878286df0014046889b06f6439416581dd01c246ec5bf84010d9e0fd41b746cf8596377c3fd9071247e1e0c38a825b276d0dee0ee808d000a226c1bd8c6288332bd45728b1915a629dc52d84191479145e57a8ae516422c6489b8ad2883314cc4824401856e092c12a833e87eb00ec48687ce83bb0234002889b1e6a007c0ee86370c7600fc15583f5062a20cc106866d051220021fac08d000a46ec44d8f3503ba18dc31d803f0556007c070925307ea0e547e2923510020834282830515262a04541941908010fd6155863b0c6e46ec44d882b0cda20044018fbf0986082416881e784b6070a0eec005011a226c79a801f03ba0aac0f38315041a083c0e981b716fe0fd20f3c08d03ba0aac01c800511363cd400f80e12376494c0f383951f8a48d4400820d0a0a0c1420c882a83cf02340ee8005113603848dd84e101e6079c6fd8729043e0cfc40f82bf0bce127c28b8adf155e2b84a9a87708a2f495428b41e78556001444d8f35003e079c3c387ab0986495440f82bf0bce127c3678aaf15c21dc65728add173a299a367c89b0a2f2a0c47e8a8a89c3087ca3385e8898700e401e82851f7e0d1c19f820901e6516a0eec005011a226c6688005011a226c79a81dd07760dbe01f851f02d107760468005113603e40ee813706de1a0c25fc52529190dbe002808d03ba04dc1ca889b01c246ec929836f1bf6512c3408505105a0c1420cca930b3210065418a91150229f45458a7f1512297c084844d083a1be4891436f800a02340ee813b000a023444d80e1237620ac416836f056207fc0fd951916fe4fac982881b103e138c0ca436f800a0e5444d92530ff61e1c549859911362a0c5488a81151629fc54488372b82113437c8d8e83bb03e401d889b1e6a2dfc48680a70f9e051c4158679286a523426887f881c30014046889b01c218dc31d81dd06f600fc1b784011f8a09f41418c370ff61dc48b34401880203ccad0877d261e00bc2928c71186d10061658d01068e41c413c8c36877b09f4400437b800a0dac0464237801a3b620eec08d000a46ec070863b0c6e226c79a801f19f200fc0ee9255055630dc11b80f30c2a2a4c1de8fc5246a079c10682090e6a0c140cb81af06f62dc42f6849f08010ef6046800501c2226c79a801f19f218ec31b803f03ba0aac61b823701e60ef2200ca81102a2a0c5458a7f151a4abc3cd8717119a26321dec61511363cd4549803f055620ac416866d060a20041428fbf068e082415f819706f7265454041dd8eb61a7c76f40e1811a001444d80e103ba00f428f83bb06d605a6341813302d217a408b8de883bb001404680e103ba0dac1bd803f11362dfc1de8d27036a06f41fa421f96fe08a410f83f5a8d6003a1ded07106e614944db437b86d60dbe44d8c6286d7226c5cc41dd800a077444d8f35003e00fc1558c37046e03cc5af423785561df401781e703723efc10441dd9136081c3ad92f3295210e4292867d0b9a525a070c00501c2081c48692f3252d04c6200843881b32bd45728b2115a62c9c967803f14b628f4299844d0d22098438080130f8e1b5469c89cd09c218bc4b684c2811b001404680070256297c06c84192af22a845518aab154e04c455440d9800a001c0958a5f0622227c011863b0c6e18549298c8527ae007c8848cf919022a0406c92c307ea4cf48a08a9103ba08dc1479563072a145c435423787ea494c11b8af315e21ce46e3423787ea4cf49298533283225e47f08a191436316c4f393a7097d077654083f5267a1f149618c8103ba494c1a4837b046e0dac147828d072a21ac50c8a1718b6281c5418533283212fc6f3897886d70fd41b58aef15e62bc439c8c4686d70fd499e92530a6650644bc8fe11b5a286439c8c5b097d036634f80d906d60dbc13e929f07d605943e9436f8d3e0f941f1816504fe09e43e9872c86d70ef43e68c9907c5036634f837d06f612cc3b29180811b00141b5889f06de330c002836b113e0dbc046861501b24f5c54083f524aa494c367430f86324d8206cc00506d6227c11291c101b20b2c6268311061e4e040de91e905fa00bc08a83ea81b300141b5889f044a470434f808d17ee008406c87750bbe12e49994775844a470434f863721261dd49f1808b0bc21f4c0b2811a81b3227c18d80d886d7023430a8b6307ea0dac5448ba51432) (q (ReplayFast.packedGroup 6 0x54f2003c005011a035c003812b2a9e297a06bc00501ae227c7ee808c81c33f141de83ba81af001404685cb1786001406b80e119862244072c37510ad038606b80e501c2023400284cd039613240e790710f0218c4128909e839f001404680d701ca03840e584d12126074a0e5c2cb06b6206c351904b1e9e125407d842306e206f467f81ca81c3001446e81cf01c208948388785005253a436e422589664fac8498fc507762e9c141800f0d561cca070c2cb01c21ab4355800f01f6212c31b863b007e3f1414186e519fd073e34f822501c21d9c8b3822d0e4e4fac1dd40e1a53e4cc407094ab0776155427193ea81cb039406b81cf08820dd466141cf81ae02340e7826886b71b2c36481b5037a10cc1ad42b38dfe336a134c2cb000a3d3c24a81d30012155407d826b0845074e00284cd0596412c3318820839f089491f40e581ae0014af2808c81c34a7c99883bb0c762d7206cc4b109b1035e0469253000a035c1ca81cf01b20acc0e980e101ca2a4a070c89110ae214c070837716d60cbc26881c50bda206c9548b7083a700140e789ce81b3073c04680d90009073e06b8395000a02342e59253099a074c5488a93106e0de40e78a1704d2281c1dd803d05064cbc4278349213e412c1ef800d255211c420081b301e600bc290843309250de634f8395106e0de41458283253e1ccc39a87d3097203cc1bd840086f320dc1128395077600ec31d80f90f9a0de439a876728fe0dee1a484951bb20c145028a1117ae22f44318f451e523db45db8a8e83a70014266808d01ae172c159837b04d20eec054828307ee074c16980fb213e274c03042698c7604dc134437b800a035c1ca84cd1522494c34f837b05160a0c94f87330e6a1f4c25c80f307ee17a430a840106921dd4549440199fe427c8b743f7807200f45b881af236d0dee112869f000a035c1ca84cd011a0acc5489253077600ec31d80f90f9a0de439a876728fe0d2424a8305152620dc6ec8a0b140a2f5c4318f4508222a0a1bcc63b0d9d0ace2e5801b063a54341dd803d056504c637f8ff281cb49cc99e80e5106e218c50b8a1b140e279c6ec92b302620d7cac78a7482634d8c55c40e596422c645958abf14ee039452d40d7811a001406b80d901ae04c466142b38b96006c79a831d210619ec843413181ae001404688911266373c61d8a9281b3036466140e1a282024206cc5cb1122215c1bc8b6b0a420fda06bc005011a172c26680d706f6007436c80d9007a420c3398b7f01c103661bd80d7000a133404680d903be0acc01f863716fe04c206cc0d900090dee06b8005099a02341bd80390152074c2aa82d301f601844e98cfe83a7412c01c803d0802003c0e981af254d100621486c907021cd4a3586151526494ca3e8a9107b3285c5038a7d1b96297a1ebc2d122e2399a1bdc08d000a035c26680d9056600fc31b8b7f20960cd41bd81af09920dbc3668dc908664fe4017437b999a0cd21b7c4c90e510cd61ec84568567172c31d80f916fe029c0a3882b0cf652349f5843329c6124a06cc0d9007e18dc15940d98c76243206bc005099a02342e580d701b20dbc01e837b01c2002c16980fb19fe09ac1a38393005612f419a40e1a0960f7c1688229067e0d1c07080f312c10dee01e869f045a0dec14483d707be0fd61698c4087af0f5c6df43df9db20f66214800e86f708b434f8b6505a60dea1ebc2d101c24a9a1bdc22d0d3e399c39992db1db10dbe79081df0b96224406c803f0c6e2dfc09882b3896e1b82098d04b05660dec1b7842908661b1c098800e86df1b3476c89df06dd0dee36486cb0852277c5b4833e85670acc36686c90992516a159c42908662da400780e10d9604c69fc878081c3277c483945a81b318ec486815f04d1035e00285cb00363cd418e80d90072421c33b8b7f0156035a06cd1f703c206bc6e4902f041d0236002808d01b2001c0958bcb14bd036604680d91796036404680052376226c07083a9074e0acc0b48a9127ae00fc540837b0f5204c21bdc86b15260dec1ec42b3800a226c01f851f0c6e04c40ee8e090efa05943f641318a3e18dc40083d70d05038604680052376036407093d7026205a420c8a8105661e1c3d5886b07b3359c53f8a8922b249d44dc8bbb18a62a0a159c08d01b20384159800486f749c4a049158866b08a419a8b7285670ab444d8ddf1002532433c882a82630ab4002889b186e53240b2877d1bc220aa070c08d000a46ec09880d901c2226c0b493d722820fd401f87a924aa359c27d851f15221e1c0ee8e090e6a0acc1f1830506f60f644ec871904220cfc40f85e687b3494c4e48a8918f6540c28c8a8918f61f1453f437ba83a2c52159c89b1bfe0f6441640e1800a226c9eb801f01c2578c3e7851f0c6e077461b8e092382376c3be41dd91361a0c1ef882c8263023406c8005026246ec44d93d722822dfc0ee80a71b6200fc28f88010ff20acc3c1946b095e11b20eed141121a00fc28f84010ff105a644d85391e6a007a098c00511364f5c00f80e12bc605a429291c103ba1fec09882b313be06fc1b7c2d1067d077629291c10efa1fdc0b280f32052046a098c6d102621b2a0b4c7f90ede1df48e0816501e6046c341868507ca5234045918d207a18dc46440e191360c64ae1917681b3023400291bb113603840ee836f0072) (ReplayFast.packedGroup 6 0xd243e287870f9e0e5442547718ee229e44508a6e8ee32a244508b2d15821dc452e48a1906e218c50b8a8f140e1d246ec484b9b36212c548486b9ee62a22425ca93106e218c50b8a8f140e37643fbc74915111f3e002821f0a7204dc2a6800d001209a49d685cb0d961b240c1867f09021bc23e2c22f05a2087c29c80f9068a04dc2a6800d0dda1bbc8de84690306321c2e5846d890219fa10fc90d08d904ee3d4808d803202440028b71011a2d7409d853916fe087c0078767097200fc3dd8a0282772dc409d8b668ee31d245ee401991420062370cb5f082300ac7084339950e18745414019800a10042088019072a0ce43b886e10f8a00143c192550a9a366c01e803b004607540c18c4d0fee212c22f8c610f0e13d48cb840f0b3e1f3a425d2bb2776504a3fbd2550a9a366c00294b1190e484c2cf840f0f0e1f3e95d924b10c628644c193bb26e11e0e25b87828f8b0ce43d4c2d124ca001236cc68b0f161b623c1c7b9174d1dc646386e08673006419c84108dc3006493c841086732dc433c88210672003a208c41127791b3e5608ed514b914e61218c2317561bba208c4110032001429c86cf0e4e1bbc61180f90dc11c9e14587ca8dc3001400c853905a236d43678395044a17ac24f8a930dc22a2238cc6e515191b6641f86d88dcb4fa45f846e19b362a3c36eca8d0f1620fc39b868b0db31c5ca458d448d9f0b448c9822f10b22d841a245398a7219e62aa94c48033228400c4663814e2e0a318cb7f000a14e60078553077b179c2f480f9077a090a28cc2d124c90dee5858b2506f62c52282c45f232d13862318b3c8883224c5fb4379958a2b2456890bd159d088e0118dc92382136427a84f10dd9006600c88c72779071695f8a908033001400c854d16fe17a4151882105a2482c97d4019800a10040e28005007a00ec1118c6109ea1ee43c3845f00322dfc28c800f166a465c21f84d7184e439c9de4223838a00640028b7f06f21464007843d09c21dec111844123ce13dc26c90710c61110695d94130ef649cc0028b3518fa11046cd834920e20a5c25784d9141a281428289e717ae38f493387e104c61e2ca234223803200140e2837925761dec28c843d16fe003c5b4853923ce13dc26c85eb01e600bc111833f28b64fe40ea8d9b0cc514e695d9273000a2cd463e8d9b0a71198e9398c7d0a71146601e803b0aa6517c2f344e1800a07141bc8b7f00322da4007851909c20dd4318d1450881138622188210a62138229cca83150e187414a44e1804607545498d9b1d82138457992671d551386546878b09c114660028b7f038a003c59a801906f2008c3768dc90f0e366c1ba8c5707ae13845968a79165229748b28b1a89c3315c1eb8bf109c1138e406892889c3493c603437996fe1ee485394fc838b00145bf82a30389087e486901d007d07160e28b7f114600142718379105a145c22d8b69001e208422b87cb2266138410f80f3067e0bcca2d45178de21bb414487ca86f30de4234850b8806154c2f343798a5e071400c84e30ef62dfc00283790aa620842f480f9007e462c27fc1d70de10de60028b69001e10f441083790f96138410f913301e6179419f84d918d9138e5bf8005121a429c007846d9cce1eec01f41c5838a1046200800486ef116c8c543358f162b82131cf3d162107161318019000a2dfc2088335103e154c00784570f96087c899833f06ee41f40e244578dde07640c593fd007d0de637a937903164ff2131c005080200141bc847303c600645bf8411066a154c00781d50dde1f2c01c827f27e6073c9258a8f14fa2a045438a8915062a4c52f8a8d144a098c85e44199062122c10643359042179c2f4833516d11046208881f1bf21da42598859280217aa208c82116ba2e443b5885886f300141bc840196fe0a8a1fbc78b18ed0de61bc800487af2adc55d868b14b10dee6928ace86f32dfc0b385530bce17a419ac40301f2090e3788fbf0dd9059e2348b35001d0066002869d00321534681882105a6003c90586f10dda090c8c581d709f612e43e54019800a1a7400c88a316fe20b41bc803b007a008c0e9816708be3c8419a8c61166a060c3dc850b063d0de60028019114620b45bf869d06f23c841bd831f059620842a983d707bf1a74a88850a87af48fc2198765193e43a21bdcb7f000a1a741bd822501f200fc1fb81d71a06179c37883bd8806003a1bdcb7f121a429c01f83d7001d0de6002882d10561a742e883172b4e09a400685531db22084216837886b7154c006930684d31a74234826917590066002869d003200ec01e802303a6059c22f921309ea0d6c8cb8b7f08660cd45b58dc886b7075496241d389f613dc376416796fe179c2a995492961008e37784ff0de10066002869d0046059c34e822501e62fe400c41678ec637b4364843316d5008e002869d00460d6c0b381d286f310e4968918a86b71a745bf822501e62fe436586c912b24b44134d5490de108962f58b5f099e47e20e9c7630a2a577c3644023800a1a7490d8b7f001e51ac3bc8958800f0c5c5da4005800a001c31c80231dee0ecc5a6888710e62fb42e68b8d09f613d4a4b41cf863a43c20e5c35f14f904ae44d8f34811b00b45ae4007800a001c04680d78b722f0a046c005000e18d401180911986153431a85b9011a33bc62e408d8c6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c2c491fd01f620ac5c7883087ef0fdc00281dd0d521a9c00c8e2f23ca003a1fbc1dd003218dc047889f0c6a001435486a710364f5c416882b17d602a4464800e86f728cc51583f714710a5e5c99092811f00140ee869d0d4a1aa4353881d10361a1c00c8615052e178422184fd001e00fc32e80fb08c216342c48cff00c220c41a482f502320c140479093063a127c200866d04220fd41ca88c306f62cb45608a791652297458d873717b90dee2008e3d14320dec7a1867102750dee2718e3d143225a41bd8a17119a0f5c38b8c070ce22442200c80b08022b9c53c8ad514ba338c58d466d98fa19b47a18263027619c44f28a191c7a2cb45608b2915aa34ac52e4671937a25a48bc837a8cdb315c3368b11165a2ca456a8c77163519b62718e3d1432285c4b488cd0e420dea2f0c00503ba1a9435486a7103a0064199803d001e03ec2cdc3bb002d0a5e00281dd0d4a1aa435380190c6a18dc14b846906670ccc61187270de50cce199803f0de6003c21ec28107e90ccea17828507ea003a14bc0050032077412f86370d4a1aa4353881d0b9620ac4188891001e00fc07d909319fe3bf425e849d20d610420eec019000a034414b8899113a02440ee863b0c9603e40a28333103e2dc4415882d1c020d1c974845706360d248e082110f0e1744548869328c646e493e43338032077431d8005052e03443258711028a03e401c83330f4a4ba47ab4333800a034414b81dd0072006431d864b01f205143888333220a0f3e01c83ce8667227400681db0de2116c415859b10590ab63d882ad1916377c33a94c8852f00640ee80f9028a0a5c9748b7100320774068814501f20a5c9748333001e0b4ca5b84b31f250cce14b84b91f26077214bc01903ba051407c8039000a0ccc00b881f052d0cce01c803b0f960b4422b4297803207740028039028a03e400b8b69007619b20eec019000a024401f8539043e077440f93ec83bb001428c80050032024429c803f043e0fd41b7824301a2003c1e88403113e07741f38671105507762f683331041034600c8615000a034444c809103ba0b4464e803f0c76192c07c81451c020d1c9748457069206143c38a931b3649543ee8a17140e2a4414b884f0e6a3c0a114ca1918b62a0c153857a83bb001400c80d103ba226431d93bc83bb024429c81dd001e00fc10f83f483bb0244005803f07a21ec41b7875e81a3006400280d103ba0b4493285e1045200e40a292e90f96115a0eec67916de077433c80d1087a03e40078c0b03ba034421e80050cf2003c336c2010a2d0dee1bd8ae08c632cb458d870315a910f600280190cf2208400783d10486224420188571d7e17b20eec0d1003200140ee881f0bc210f41148039028a0d1c974818b0a3f1f2c3774229807e08a429c8346887b2dc40eec0050a320772200ca8d07b31b9454443d18cba482c12141dd83ba034400c800507a20f6432e82430a72529490543d987a24fdc00c80f907b2003c1efc4b91f250f660a181450fc90f460ee80d10032001428b83d1007238bc10f853907ea482a1e8c0d1003200fc07c814504020f3e5b48017802e0d1a100c4031f25077600293f701a2006431a863b048614e4a1683cf043e08041fa800f07f61b2439a8a910c2a366c0ee43cf8f7608b439983f529c90dbe13f827b0ddd097e33686731055088e58d906115a9087e14082850ddd080600c86351b3649cc9fb86151522077654983d91c79034600c8005012313f428086ec811b43b44104019800a100400c8005011a024444d87af0a3e074c40086830cfa17ac2e681dd026502460028019011a080404886310ee2034444f82d1001a0014011882d1056060c0c585cb296210f43bd8223079e0f4412f834501e6087c017422383a6088a10fc4af18a903463b8854d0c620b440068009000a00640468201007a00ec04885d30046074c0ea818303160eec1a38dc901e603441ef836f0d95034626d877b01a210f410f8c5520e1087e63e834924e649546cd8a91109e28145eb8a0b137a0e4c11c86cf151e1e0c09d821f2aaa38d23c1c84f141a276c4f38a0b137a315c3e28dad0c1e183495689711c691b3e63e86cf118503462e5845f0a3620c4887867f01a200723b8c7a90c610cd619a8ae28e33119c8a34631800a02345b881d30bcd12fe2e5849b03fa20c20e5c1cb15210b6e4de86bd05b62422100c783096e4b12046c019000a023444d82010c6200341688c9d007e03e42f4854d1056172c25f84690de2062c1a381370d05080644d87a5048a08045ae946b0a9a1c62100c2270ec21cb2046c019000a0234318800d0f9e1534100889f0a2e1c6641585cb08d11b3e3b8813b0e32554c71a42018c620b44046800504021b3c9fd803901f21f2c1a2818b0ddd1b3e1688183030a1bbc393833e84031f3c00280190a9a18c4006808d0a2e11a42e5883100120244425820120e20dcc179906b0a424fec9b68d69093908069398349060a0b4492a820112a64fec01c87cb08ae0e546cd8a910ee2213c09d8a11117a1c643678b2c84030b440ea86ef0f9609fc72d87270402130a425c0190b9600340048091000a0f7c1b786cb0d92516c24081170cfd1f3e3d486308f8b2a3c3f192ad173e2a3210fc85f1c7904ee7928b1a811b001400c8091011a087c11782d10276153429c80f9068a) (q (ReplayFast.packedGroup 6 0x20b467c8209060a1c4498e8197177a24d460c88d913ce2e244a58a0b25c6317c7098e4c83130b440c443a18a265302168c5c9105506265e7818900721e1c1458fbf04fe0a141fa88770c9211bc2a38821057e157c43b864901522a441d0872705960b44388800f0ee22a242af92731ace007c2a3882d04120c140cb81c30052021c2b7840f0d7a26e44e18bbb12724b8c3d4c35f05b91dc621783811b851c9e2af801f098649cc6688720898733e48f182d48743151c10282cb05a21dc40078eb1085e178c2b7903b068508166408a9114f611445478a8d0e720fa434891ff14a906265e780390f0e0a2c7df827f050a0fd42af80a910ee192440e83a1003e03f4668827f0516130a07ed04b003e49cc40e80390a8e1c8418a82050312003c07e8c888e4329ec54880a924be3fb21d0d0a1003a212c29783a08abf151c83a88570a2640ec2b743a199022074343861508a22a44825833f068e1dec3b88a89069241c42f184d9081e1f6c1d043f58a8e0fd42af86c59042014c02e854727123cda2afc9cb10ee19246708bcf003e157c416820919f229ec54883050d8a3cdc0318711265e43d2388c9c514e1157e5e786870152272c43b864908a329ec5488a8f151a1ce41f483511c460c3a1f4cab9156a1144558430f99022a3439c830f146e29545848ab9053a05542af430f951a38dc6408a872a6227946998a7e81532224054830f07231934615430f911202a4827816b8e2200fa054c8890e4e0024054864d10e613ec96340a98e4e0fa440e87cf0f521c843888eaf111200fc1d68f63061e21dc43a91b50c921e1c13f83f5179e02a4728800b0a8e32045488a7b17d62a3c0b580611b660f9c1c88349163a2c2456687390a2236aa1c8ca8f190227141ab8a7f265e32ac6d5416b8a8e4a4c814816b0bda0f9c1c884bc8e4f22242a387a10f8a0fa43e787a90e421c447578889007e0eb4187887710ea0074324878721421c9c00786a30fca212e2e38cce8e4f0fa44448eaf0e221c843e2803f075a21dc32488750f0e1ea418787cf0a8e1a8439387e597d61dc23e7c88911823be23e2cb5107d11ea62e186391dee3c6480243e98e2222242a383e9007e1e8632688730d3313ec2f343e991121c441f486990a8e208416889cb030e0b343908eaf075a3bdc43b8875061e19243c3882b0b8e1dc436586cd099221e46a046999ec600fc326911487d3151c41083e900ba25742a388890e220fa4410805d0d320b4c4e58e150e423abc01f85e9075a192431c8875061e1e1c41585c70ee2489c76c46999ec600fc25ac64d17f50fa62a383e90c9a003c25a85e687d31c44444869907d11e0e2d186ff12e90fa63888eaf0f060c64802803f061f0c6444483ad061e0aa443b83e9022e397a3c1c54710421c843888889007e0eb40078ef710ee21d432487870e4e2fac16a88c10ee210bc76c477195222a3c6408a8924e61dc45288a5514ae29242548a4c8ee31dc44e2924719e51dc65668b1d161229c43afc51111c2038c3f04727884e171c2b447218e22222499b87a08e23222432790528dc31eec65f46cf88d2090a21ccbad1db206fc0168438897f008c22f851b097d19f644890668ccf074c201824288af2a6493f8a9715422a9420e9230884720b4337883081a71eec3994037800a023c01b803b0c9e0ecc07c8667169a488c77b887d16fe034c00686a905a249941a083470a9a1b840c583730cc63d3c23486f081a703e432786950aa617a201bc08f01a622146c2803681a7034c047800511120eac5a691c716ed0e8661f8aba86672afc52d8ad3161e433451e432f801a00fc23487c31cb107760718d5681a7023c197864d0c920774002845701a6002c2aa82d301f600fc67f87c307622e2c8e3834907ea09ac43e821104f20a0410f83330de61a1c34e84690bc23d3c21183a115c62b845258ae515ba19c438290c312950e8693983a1151a2a4441c8999141a276c38f849f2125178618a841888af1aa4168803f171a1f0c22b443d8762471a069c1dd011e0cbc324867d01561934002803f0f860ec45b8800f1c4e21d435384030dde4fdc0eb80210bda10f40798dcd0bc2244c069467d811e0cbc3268005007e19e63e1800f08b6389a197c08f000a10045bf832e8cdb1a2c63b4401876245b2197c401007e0014354808f0f8221ec011818303a60b44336832f0bd519d695683c48ce32b6c9c38ae2865f03cc19793b68cdb100401f80050d52023c3e086ed08ce02ac01181d518c200840e98c2b03ba10f42f580f31b9a17840b680d39052034a2f0c0f31b9a05b406a443d8ba23532200c08f000a0a8c00783f70a7245b401f43f78f82118c37641dd811e3bdc0028639110e03866158b8c811f001400c81dd0d4e1aa4352808f01f205141e7408f800a023c0ee86a91036006407083f7113a57245e5882d10560c6c15184010c8e162c46444018cba38bc2e881db23590fde070808f113200140ee86a50d521a9c40e881b00320a8c07d859b007a1ec47178cff06660fdc3798c2308790fde2c6858900c20bd44184333882251ca156c69d103611842dd8c430b2620c4064801c81c30014047801911360384156914081c3001400c808f04be226c31b80e1066600fc1fa827919150cce00282a303b9023e047800503ba1a9435486a7103a00641fb86470666) (ReplayFast.packedGroup 6 0xd8a0a8c0fd00d6221c442815107d3151c187c199061e2e2c102c547040a00fc355864d0f7a27ba1ccc16d022a15aa187c03b17fd05460a88a8a840b2e2c34a800f007e03ec25a41e18a2226a44f18f5f0cd6331430f861a82a32a1c53f8151150504965438a7f14be2a2452185110e9211d44f28d5680d703f4442887d015201ac09285c9044220c418e8a5f152208145d88f13018a16d421a81e0840b02a453e81250b9220c418e80fd110e02a4442887d0442297c5488a8703c20fa464083050a8e2a3ca60840f14fe0d7c9a88a830b423cec7ae896683c3143c53e412580d604942d98c5c824b03f443e8a9101fa22140548547024a171c418830507d207841028ab709862ae455e8a950d121d2437b8a631fda0e6487a4205824a0fa407e8885151e04942e38831060a151c43581e1098629ec5458a890d120812141c54729da225a0f0c5c700d603f444288870152151c00e91211c4104960548a7d01fa221c543801f00d603f444280a90a8e049414181e10bc621ec18787c90d3e20842378896861f01ac05480fd003e04940f085e310f6007c2a386990a8e0c3c38845e38bc6151c0c4830f90524b6444b41e1850603f4443888500d602a42a38a5f03c21a7c410830f0f7e1ef401f85e908df1a7c07680f70fa631e416a430f8d3e2214054887b072a3e9439a93d4850703f44438885003e02a42a38cf90cb2078434f82831ff211bc3d042838d3e38542a3865925be11bc4fa800e83c32a3c5458e23151a1a443c48a7b06a20c3a092c0fd110e2214547801f00d602a42a3886b024a0a0c43d878703c21c8401c93470ee22a6c5518a9715421bf43f24771a6a220f41a88fed1416236452f89a5115e2ef403181970ada20a48fb844b031e4a2a395c00b001a0b5471447218a8e01ac43d869910f6151c01f87bf26d654220f0c87b062a1c8401c87c923ee38b40f0472190f61a64388c03f1f7e24c2141c86b0a8e1c446c592df076a308c0c4827d060a08240cb82830ee11c4618a81890bc704f444b4189a5be0ed4611910c80d703f4442887d110e02a4324806b152229f411085c9150e06249a28a5f07d2143e5478a7b15162a249e08a42831329ec1a881888443172425641898b92151c5458a8f14fe2a0c37e8511089a16840a881890d3e4d1441082bf210a15a42b58a5f081e018c6fe41898a8e27ec9ec4151951e4cbc2548a8c80d702a453e80fd10fa2a4407e8887150e29ec07e8887110a19245478547015221f430a864d0c9e21b403581510d3e3eb44108e1f02de062439a93570e5612cc2f1864f0c9a00fca40800f04420e2c0298b8682a3054453e43999416018c4de90d70ad905465488547151e21ac1cc8a7b0b8e2a2c54486890dee42ac50589bd02a10e665438a7b0313062451242619f6a17b20c4c15514fe2a0c28885a5073104965478c8115121d2453d90ab150e283453f89e70a22355c521406b81fa21f403583e9152203f444388850c9202a443e8189265e1c82035c0a901fa221c43e88850c9219340c493511ca2193c2a39273024a078c39085c710620c143888ab9157a2a545148abb156a2afc55b8a63007e4c743c486f7115e09846d58dad116e01ac2878dd48e2349cc5488d67151e2a2c53d8205a156282c43c89bd00c615b42078d55151106260c482050986007c67c4205840a0fa62a38fac831349cc09284c3152206241f444c38b8e2f6a0c4ca7b24be42aa092ca91151e2a2c54486f7256103f60c480fd024a1f1407e43f99a1a19aa0c4c0fd0152151c0c4887710e61efc1facd8b07690a0e9a88a0b11b21ea452f418981fa193432783f90c7202a41fa87110c9e05bc4e587ff07162f3c00f80fd0a8e21c41da8189050609f434f88210e5a1ccc26187d30bc6014c08d418993962f3c54880a914fa03f4054864f076a0fd496f8c23050609f400f884b031221ac416801f0ffe0fd407e8547060a08240e1825b005a2d4c21d856f00c61dc443cd351141623644bd8a5e9097151c35691e310411ffe66883f48fcb1a245a547cf8b421134288958a87eb03f41fa81250f8b1f148e688728f8b1ef45c643f581520fd4415882d0f4f172418f43f59d9e03f41fa887710ea3fe432793c287eb2f3c05492df0a8e03f4716846f07ea1a7c3d0c9f5263d0fd607e854707ea4d1ca8543f58a8e38b4054864f10e20ed414183f509833ed4393872e87eb27cca48800e831303f499b91d50f4e319432786390312114c155803e8313130407e8c650c72475472b87a710ea0e5499b94cb0152151c0c4828304fa1ffc39a8dfb0e4e520c2b485c914fa2a445458a8907ea1dc68558a7a87eb282c1fa89bd144233cc51147279f6a1b0439940fd8a8e1e8407e47118b9232a2362c31529690fa655e83e9157511465a58b2509522a3a07ec0fd078203f42a3803f0c9e21dc98c950a83132e5c43a864f076903f60c480fd23aa1ed4309827d08a50fd67118a11117a29ec7b78a8685a34f2455141898a8e556c31c92d281fb00e40c4887310ea53dc61182d104fa0ec41ca854701fa20845e783f50152272c39382058a26081207ec395076209f41fa89cb179e412c93986870152185407e8a8908a22a3c5ca8a8d0f120fa451b8a55219a2b321fac9cb0152151c362868719c22f3c5488a7b07ea1144289ca8f151a1e2454543f5803e))) (q (ReplayFast.packedGroup 6 0x471a20bc7370d160e5429c91cf0546253402089bd082d220e03580050f8600dc5ed831519a222840eb84b50916082c43e8555059e065c939888315121ae45bd8a0d14f629f48558a9083bb1c9c0ee40e381c633120eeca7d15121cdc53f8a871486418428881dc829f3a3430a814f07d329ec34c8a7d1512297c1f48a428d3329f45438a5f0d321d0630286e390fa2a4234ccdcf238e28941ca8696829f1c9c0a78a6915622bb454d8f2f0dc5053e53f8a7d15121cdc83089c1137625b44d789e3150e180c303814f1a4913260358a80889301ac00287c3006e193c32686490d3a244475c85390d324b448e385530cce1b2443e88210992350220bc7410d721adc3038416829f14442248cc5029e19aa488c69d243207641218b7108b6488220bc41720412436a288ae28f53215c3d48852920f332456d48fd807200f491186a50a710e661cc80d4919301ec2b748c3962e2c1c51a8a53255a27a455b483980a6003a38bc8390e2e2e6c95f471d8d3a208230fc61f0e3922860eb86790d521bba44ccb270d162c62206c45b0819220e343882090f329cc53a8de714ed21ae5438a252a8e29f2425ccbb13251ffe4418e8e8e5f1cd439747e59f6a10ec39784d304f21ff23edc6a303661b2a3e2cbf9005e216412c86ca829f053c81b4313862646823d4cd97132d1e8667a902d2a4238e23b8c25d2b7d1c6ea9787e08c3f203438d43b590f6187c1da86a70a710ed643d83b50c3e0a1c23486f28e4f1f0c373c1d70dde178e2f186f288434d7c54f43f78d4e138401f43c18d3a10bc6818b66877b1a9c1fb40a983ae4862035c0a90b8e01ac2a383bd0d4a1edc5ba86ed0dde116c0c6800f00a615aa1dec0a9077a171c2a383c1279e15aa1f4c9f917b223821e0c5c729810ef605485c700d6151c28c83bd16fe4c4ca6043bd87d2151c03585190152171c326864f007e19e407d8125a44e15a2054c06b0a8e02a43248bb123b2119c2328125065e1a9491183b90a710cbe2f384bd0bd200ac895412580d619248ec84650a8e146498840a980d602a409286a50f6e0fa41de864d0c9e0cbc01f92d1287a3ae4393872c877b1edc352861f214e1a52197c12507d201ac2a38b750c9a193c197856f269a014ca72412580d602a42a38125077a1a7441083c1084210bc34c861f0bd24b44367805d0de200e40b390ec8d33193432786ce8843151c36682e9030e15bc02982d48783151c035869d1042146421093f705a6003c21786cd0d923b640fc846f0ade43642648086877b0ef42a39347024a0ef434c8fb500d602a4326864f27b620a401f87c307811a661de8547268e0ef42a3806b0a323ed4326864f25a2424c8f68242877b151c1de85688c3701f4410926523d912d60eb86f2877b0ef4092806b015220a41c883c10f8600fc327950b10ed0f061c8887310ea193c1da8287096a14e21dec547077a0f042b444dd80fa0a8a200ca0703c10f060358401024a20a41e043bd8a8e04942b4864f0c9a01ac41483bd0f862de21decd83007d0cce165931506e209341a2412580d6151c1de81250d3a10bc410922700ba003c0c6802325a21bc2092c3bd00d6401405485471f6a20c42e485671f26179c32692d1105a16d426e8c7d065e185443e8a8f04860ccc40e89fd024a29f22d8ce27001d0ef603585b50a8e0ef42d8869d07021b24416887d0ade1e04268934c8b630ef403585b50152151c865801f0b621a64416861b10fa00e47289273151e47dc68587870dce2084548856f0bd23e3c178820f051e2a243b887898e0629fa3b8c7e31b5a278ca4c8be68e43100c71346998b6a31f42d883bd200a02a42a385e72a16127c43b887b10fa1e1c7289273151e2a4434c8ab5156e2ab455d851128d23f3a34cca89151a41ec4ed92c114f51a5623486ec8c3702a4035861b0c3f1f04703461b807e1f0c8b682870de614e42f1c6a708d116d6442882c8b6301ac865864d0c9e137419783bd200a16c4a4189ff1c72003c03586a70a8e199c2f6433386662c622d8c6150152151c2da89cb0b6116d6054854710fa16c62b7806314fa2a3c9398e2315120ccc61f88791fda4fc4530450f8d4e20821dec06b0a8e14641de869d106220849fb882d0b920b4c76c80fd10da4864a30864f03ae00fa1ded0cb077a01ac326864f09ba151c28c850f27ee27fc8f6450f9c96193c326806b0152151c28782d301f600fc0308cff0f860ec403d887504d63f2a287c54700d61464327800f0d4e199c7ca856e89bb20c4416886d007e075c37784b58de61a9c84b44758f5a2e5a1ded0cb003e0ef42a3806b08ea03f21e0c39107810ef603584010152151c416888523ee07545bf800f0d4e0fdc1de4475a7ee0c3e4ff82a2840b1a2c65241e5957e296c58c8aa914ee0a740d1834b058247720d8c4dd199d05461838a2081fb151c7c2406b81fa21f4548806b01fa221443e80a90a8e054432485b303ca08141878c5d0b6233bc1109345007e06c41d88db70f0e2fc2187c1510c923c4a102c5471716066410241518a8e0c3c7d6815088df17249a2436390724cb2187c0a914fa054403580fd110a21f42a3830f06c506c695981b086c7151c2e38363151615a42078a8f14be2a24546835f0dee1f6a1b1d2730a8e0b2c2618821151e2a2c2e38a8914862a3437b878906c6278c15943639376) (q (ReplayFast.packedGroup 6 0x265c21d908d1be5265e015802d010e00240e1499596da3b3c43e85b31062224448b80a3003e2f6c44989750a8a150c21b842f1abe26545d8859309fa265c0dc81af26a9265e217869d0a8a14543658efd17f21de44c5807b0e3a196c00791e300720aea4cad2d7231a06bc0e781d5007214543e59218922f2db448b897b8a8610d44bd49178a862db42d98bdb1d9e25d44fa89cf178a117443e8bb11122110c48b865b027e0ee42188427112616cc2a2856b00c626545b59406932b2ec430a89cf178a110c4ca49178c2a273c218889310fa16cc2a289031316192c0318f8f1dfa245c4caca93253a33ec50c89c9132e210ca298a8b132a29bc6978a74932f2a9c550899b154526564cb929d19f6286446c935128a62a2c4ca8ab71a5e2af248bc91716d646c44fdccff077527d65b685b317b6273c2138ecf112625d42a289f523b212144fd80291abe43bc81d92d7231a00e415d91e3144129666cf8a7a9443216441086ad1b2d27ee4fa90ef0b661514043856a93eb16cc2a289ef828625e24f4ca1f13b322f44e9ca8714be289453e8fa314f5273e2d9897b12e127166bc8858936f05d46634997947e28dc51a8a3b144e514c697497b92f6056a4cac3091db5262e7ca890282b716cc2a2815b176125ee2d9854512f200ec0a18c4523b125e68c6856a92eb223c76749718a8a15a2051d04917a6344c02780a31206196c734850103fa485a3a5c74b217d25864b2898b0e9d25660c18eb69287068c3828749088924c66f18b03161e17c4572492982a62b242d58a328e8f0d7c3a3491399b6284c6cf4911880624360e984bc8e87050c32b42af841a082c15781c28caf195c035865c8a8314d42998ae8898f075c154820c85b326ec84e819d0e86281c3458999098e0b641b38993119e15044ce415996363c8c573815925e2229a47ec1b5114315242a5800e81b70c44731408388de008404283170b92020c06d488396e22082423c53516091f8e44888528ec30b2c17e9073010a31ba3a0c81f0c7e43da38fca7b0d3341dc52f4639831a207c40e80230dde1eec3918f93007d05fe0358733032205fc8bf803d0072472a309c58f0b2619443298059001e00fc3df8e1888d71ef43db846a89932a7430c8a9e88eb545490043f580d6191c2c4851682d701ac0b5439184361c7a0b5c64708c2145a0accae72aa62c6a0a7c68b0e6e494466c406b82b2053c31c888700d600141c8874102d505660358005029e221c1c886390e8200dca508ef712861a640a78ef700d600dc31c8887000a1d044a181590c2621cc3c38391294219f423a915324e613241fa85530aaa20ac2e5816718fa29f438b8a8e87eb053c03580370c72001477b88870e820fd238bd0ab23fe282c52b8a53149219364de90608c27053c31c888700d600141c894a10d3201ac0028037029e18e423a888710e61e1c54c94a1154a2a9c39c839122a62a8432685530aaa20ac2e58613152e059c4dd870313c654b2326c06b006e053c31c888710e62a84753800508ea1e1ca508aa5154e1ce454a94690bde278c24f864d0e2e33441af871a82b3053c31c806b000a00dca50867d1521047e3b08c330ff5040e08f810302b11f0e0da86ca8ee34c846fa47418f8621ca393c1a905c91c6e98e8a608deb1a7491046e3934a297a26fc4df155d193e7f68a7a8c9b1934550414f829e01ac9de4189880611a20a7c06b000a053c43e8d5910ee30ac3db8189027a193c34cc69d0449193e0c4806b000a053c6ac87b710fa21dc69d864e8cf32b8454c8ae315ba243456188470e061c6c83d418980d600140a7887d1856062401f464f90a6215c3b892968c9b3684522464986b252222f0c18b03b5131635489fc882f06d45b843b58fc61f842629036875b1cf414c87e283cb192455d41cf8d5207540114189829e01ac00288fd029e073c2a6806b000a238c01c87c3006e45b4143841710e635645cb83ad072a00f419785e917aa164406e9293088616fc4148539003e207434e86a9031227f45e892872486282c5028969117e19346258a5e839f053c035800522da0a1c0f288fd039d079603580050f86206c37741cf807a01ac00287c3029e45b41438039006e48646ac8b9724e609f41d683950bd2037494983b50a721bcc40e86a914f629f45478a87039e2a449218c911422289452f88bd1ede178418289fc839f073c7728f4f060a07946488a5e876b00e43e1916d075a0ed222ac35108a9193654c8a9f1542349454b4649955a418455b4613952e4184550450ba23e4852224c34d16ad105e353850b0de9077634e8242829f2de40a78f510991053e0a7806b000a0774371901a87d31a9437041dd80d60014352864f0c9a14e20a7c06b029e0014444904e829f1934035814f0f6a00143098885050e09f441586f308a6121c645414f951e105c0a781dd14861c1454441dd80d600dc20b814f0c92193400281dd1502334443e8c1483bb112454083e903ba2c521f4c44907d22a02224c72718f9053e20b814f151d105e03580050f861934324869d1d72112437781d703b23b645b892d1104219e402e9388829f053c54641dd954a2aec53981dd0d32295a0eec29d05820d2c0d18307142a4774593839510fa471a0a7c06b000a1924326864f006e13240a781dd1e9e220c53e8a89150e290c51284170e82) (ReplayFast.packedGroup 6 0x2a0c5218a25150a0a8c30e85471f824fdc53d42e7870a16cc2e380eb05ce00343538549192a0fec2b782f110410b9e173881b0d520704016843b25aa15ba173ceb72182060c129825b1b1a325215bc3850b8e16cc07582b710520b9c17c82ed04b227f426290c1001a3ada173c38501d60adc41489ff05460e1415b882901d627fc17382ef0aca2082173c2ff243e207c166856f192a0fec00742b7870a171c00c80eb179620b417a82e70cbe0adc81a86c1001a1db61fd8c94856f0adc01695510a51197e1c280192aea3cdc269ca871e722a4215bcc0309a614a4846836f056d166e6c08a888aaf1a948224385aaea0e121c7c5f115090e1600c93bc86e7006454341058c3a30bc5e68fb28033225444d8cd1003200343538c95080604143d286ef03b6087c39941339e4601ac1f8410581d6226c41585c30b9633445e58105006e04ca082c0eb04f603ac44d80d719a220ac2cc85cb0b860fc4548837317962a045448a4314fe20d40828707083a229c1a4908127490dce00c889b19a200343538c9508c6100c416882b0b86172c0758bcb05e60ba417b81c12aa2096c3fd88030f621e9412f885b02665164349437195020cf62fd8a8484f72a24114c68b151904ce082806194fa41fc5484019913620ac2e58cd101ae2f2c030801902661aa487e413381d6226c6688bcb01ae20ac2e58061003204cc3d6882d05ee0ba41798f27048a170c0e08c95005a554412d881b2a4e200c44a825f0bce056419e8a81071e2aa42fd8a9c82b30d1419f813d1f8904ce37686f30d52076c860827b04b61fea030c46923ce00f41144019913620ac2e185cb0b32334406b90e501d62f2c1228019192a1a1c40d881d112a0e1401b83f111d2366c92a89d90f0e1ebc3d88133002e166c1ca8141001e01840318a8106e2155c4bf8bd710c62b5452e8b1b0ede1c1c0ac43718eda0dca099d5a102660dc43f6813f0cbd276637981db04f60a1c1408ddf281d23a63d68d8503b61bca1c2c8951136334400c8c95103a1a1c122882b0b86172c2cc80d701d62f2c19e83490602018c1c2838f94fa0d44548438595422a5c54c8a4515522a9493f873f071d0cf6075889b19a220ac2e585c3048a04165408a89151a290c53f8a91106a1c1c20e93c68033091444d882d1056170c66880d701d62f2c16686a90dda1bc43c387ad0f5e3efc19e8385020a18ec00c88e892fb514c53d48e99b3620d453e8a931522452c53d48359cc22a42082c89b1056170c00482cd01ae04123b7ce3f165d1db657d8b030e7e2bfa2abc5fb0ac21506569841d16310fc62a08a8086e72ba41b98afb15b2293c57f83f1158d149620e88a686e30c0498a83710a490e162ab8301070a1804292c5251805155e17a885a867b1eb444d882b0b86035c0758bcb2aea0cf21f8c68b071f107438388a6867b1aa416680090e2a4edc12e838f01a204162ab926481d71a74082800d036a3c0c0758eb90fd620ac19e85cb0b862eb219ec0eb1d72041434e81b51e061fac415876d0d9a2a1c41a85630cb103ae221833d113603aa19ec69d020a06d436682cd03a232740068bcb1056120c5d68ecf23ce11a4114c7af240503ae08281b51e061dbc3ad876d0e6a41bc18b83050d3a2ebc1668c9d001a2f2c44288290fd6495490c818b01d636540428d5e81d71a740e88d9b01d60214549856b06024c542a388ed069239b450f88bd150e3ce457940eb8d3a2eb49098a93150e492c6cd83f101a203ac737833d072a08a443243f193ea29f45488f75144904164ec888f020a20d447489d886e715046d7410586e61a741f88105085e15244be802e93b30dcc34e8cd1105a2c4c1fd8405190e0ba441049958a762a12349ca851502121e2fd8a9086e71a7400782cf03a20dcc4ec882b16261a4c2e385cb09063acc2434693a3ce11a459e81db0045121e34e800f059e07444ec8b13105a20ac634837307e21744349802f00f2120c22f8487190e0bcc59e803f01d229c44ca813502352cf61b78c8a96271a746498eb895e728f452d8abf294e2aa2538c5551261276634e800f1c2a0b3c410855513b127d654c86051551276644d888f12610dce34e800f0aa2348a19ec3730679265616780e925d5245e32085b90b2123a644d8a869157056c622803b2319199687a9385115d090613591190681072e2d98545122e018c2b540bb93b2284204dc5b30a8a15ac2d98545013618548ec8bb1009e15a404383fb005610ea04dc0a31522026c46c8a0b014616cc41883050632072c54985b310620c640f18a5f151229f441b82411b96289454387530c1622ac908409b8b6620c418c8a7d014616cc418830506323b3c03181cb1526297c45187d103c615cc4ca82df05ca2a2416281a514fe289454381550b5a384c150839f073a24ac47488d7013619947bf80ba8397297c5498951135e25245eb894b140e072c408880b151221945488a7f144a2a1c53e8241073e0e740aa85ad0c1618243328b588397018c4a688d903960b7a4cac35f1521245e9a889d3129a236452f8a7d1db629ea051c99516da3b3c43e85b31062224448b80a3003e2f6c44989750a8a150c6af8fb5131627d44f783fb08ce10ec015802d010e43bc029865b00720aec10486e9104127a64f48a21951a2a3c53e8a7b0f16328a4f7c5450b2627bc2c749f583f2)))) (q (q (ReplayFast.packedGroup 6 0x3a942bd42f585ea15aa0f7c29d0e0a07ba388c46701224762325c6470c9616243888b86987717c45824c3785a642ea619c345067e04f41dd4c2b8f2240ca613cd1724c9308e6168b8d137f30b443b91c7137d1fbe10487ef0ddd30562e191f30ad63d849a94c13845e534a607d1f700721c42605c54b0a92003c40d843523a1124e22d84270925301e01f81d904561eec1464c058d52076472d86ee98071a9c2328bff8b1e18f42c6c5930b1a163a5fec6cb0d9206f46024bfb810a15aa5f8ca3f0f1628e25f3c25b03811ede04882428d371a943db8b770d352ebe35284d122ea2eba5f1cbeb17bb227c4984bd58c322b6a5e4ccb7109d2eee1d4833e976f482c1f1c6ed28e2145a154cbb717760f8c15481f7178b1bbc01187ca977704dc94a8538976f0fac1f281f720ca1bba5dac1451a692ebe39186ec974b03b42f64b9f9b7608225cdc5c91c1d2e5625b86472321058635281609723210c4248af700d62ba25c7cb070e0a29425c5cb01161a17d45954b87896a00fa5c1d34d247617b25bcc18303b52dde6ae873287a3179c7c9866f07a109d6430827510c92b3693488871ec627d601f86432229167653f8a81000a2a142f88a87113e27d42d5859d1e9927d65408005150a17c45438a9315162d7c541870d090d0e9673983a493af2a4c5418d9b206526c63848c0112d633744eb847a930b2a4c53e806112fa41e452c465f8c4e261432f477993e210d47d685711036354a3b0ca8f15121bdc54544a5a02e26c44488857069224cc6bb86c5126e22ec49a8b7b00de29fc2ac8891083a16ac25285610e0642e4942870d8b7239f2362c26f14f9129620e85ab0ac2214c4098cec88a32acc52789f915f5101e96f88750a0221da1bac31117c503962c885bb080d01f656f8b090be22bf203ac0e51122061403a837500f9061603a800b0012039443e808f0a8e2dfc84994910e1a3bf203ece910596152c03e82fd105215aa03ac0e5112201d401b8e9080eb439c072837500ea2fe43bb80850ec23fac414807f8d8e15c203ac07f21ce039444782cb06ea1b140c2877908a201d4017877f010a460a03ac07509ae1354a6084a513e9114607290e70e6a223c43e889100ea2b343bf84d70a8653042b484a51cde206c298854918fa3adc92d8d6715164cf45418a7f08a22a1a566cb490ed2021486a477985960dd4140818b1bee40943b5c08516910616072888f1126251c03a82cb06ea20a42e382fb0ec2007c0c28f270ed208cc140820c8d8b039403f90e7111e21f4449889105960dd483e8345027a1b1417e8761207e134426b85470bce150c71783ba8dbf28dc58f8b0918922b32362c2cb068a04f4835882902b20eec91a803d09ce093440d85490a8a151c3779083207e40d42b8424d8ad215ac26b8b3080ff439c072888f10fa224c448807505960dd401680290ed609443bc86c50ec241f41a28b77003a20a407c83530a8e53041dd8821211a00f415181b1199e4a745448bb10886185436f407586ea215c1658375062e0bf403f9059006e01d45bb82fb030a0934449887d16f200e41198b4921cd2de616580ff19fe0eec6804b7785960dd45bb486990fa2a4a433c869100a219a5bbd1c520f912961658375062a45149b482fd0ec201f40428769094a03fc01c813d046641f25b9c549001d2dbe2d984611a262d9e7348cce96cb2a348308a8896c718647d747718c7e1dc2255cdd115b90fce4228fcc825314ec31381290af60fcc2554b6196922162090c8252012189c0904b5f8a7621043138d1a96a3171c6a7499b889a42244cd4b418b1e164c325864706a600fc6508cfe87ff16dc2308594851311848878c4307fe389c3788b4105123f6a2c6c58d0286090a5a6cad50ab21984672808f1add2d2e39e8fbc967b107438385a90a22304c830485f8a221c148668f0512de25a445e89e5239e217c7f34b1388c233ac61484f50a2d2bce34e8eb914e3462437849ff83761b1c4fac01d0939276644f85cb065525fe2a48961885e15ba41dc83b11d123e630e861711d32a4c0358a8490b716cc2a685430ad6056c455918d0c9634823c9c5f50be22a440518a80839b29fc37e86d3144a2a1c2d685111486073478285f1081e150c54041cd944a29fc00981e3150e16b454586fd0a2225944b7896917ae23e448f88bd13ca225442d8a7d053a388c0aa8cdd1f723f9c3f4886b2192073473987930996042c5ac489595162a4c94e87910c322104430485b950e3b144448ece8f0725843c14803906e1e4437e85a10ff618744098d1a8ff74264629476f888a550a3b6ceb908ca234434e8d95030607e421c46958b86240a32fc86510c239b454683950f0e0b2c3528e67089338a498f434f869e11222b2c7210522074c34a42b795d62bd42fa8ae8815b006415b831517b632cc05685b32779155e40d85530aaa003c0ea8eb6815b0adc0568d9b062a32cc00c80eb17962a1c53e8a8315262a4430e93bb0bea130c54285470aca29ec89f87350aae20d22b2c5470596208415194911f6a424a2abcffb0aad0ade00c9575056e0e165488373950e0bc60358f38856f55d45488385056e0dcc2fa8a850a8e15ac2b482f100fa003c353876c85e3151c176c2cd24c90b9e03e93f4856f2f2c00c83852aea0adc1738a91150e16cc6cd8a9314fa17d467b85b30b92) (q (ReplayFast.packedGroup 6 0x162461b87b5001e486c0ea8bc68f6b162440c80a30d3a2db4102854f08ca389c64c84ff0f6a189240cc87d18451ed634e8bb50ec610b464f91f909b118963da87cb0076268a2c4c69d08822db438680a3040a162475c84ff166a2cdc64c801f200631dc3da93510b2e22d4007921d00b244f46da881918323bb41e945898e1a2a1c10280a30e1a2db4230869d08ca2eb40cb81bb0b12119c377801f181e0c1454093510c4a28946738a5e8c4b29f453d8a810c4a2ea443e865310ee0e5403588df0be229aa46fcc1912963e842f88a308c4b306440c458988c2028c34e8465175a06ec90d8b37001e2db438686eb03f220b47fe88310b1231ec43e8573040a208461b82bf00ba25f42f4881918320f4c46f838f0c4a27a246fcc7f111f557c555481992961fb23dacd7d285d1e9e167920b14e1079634e86a503c9128e25384a28ee72b044128ab08ebb289c2d68a9e8daf29147fa8a5c8cab15641c1462597aa2b62277d18d0ad9138e4ca8a8287072a2413dca5f14862a04512890514fd081613d888f189e20b464e8c1110ae0e0c41582050b9e0c7a102c655111e20ac2cc882d04f6327460888570706313c82b875d0e6a13bc271831f0b9a16fc099862514f22c6c5948aab15822b541028a5c8c4b4d44277888f00d6101c65487b519661eb440c44e3911e20b4415827b193a304442b8383189e138c2df831e89c71b5c447882d060a215c1a48c4f04f632743ae84ef0caa138c42e882b1822044c1c190570ee61cd43d385cd19564d446cd8b9718ea189446f8a65152e29247518aac98eb14c400a83f0972f32dc34580711549189642e8d9b1326285c3128a810e0e55b23d3c88f105a215c627827b193a30441c1831e8daf21744478c9d1822215c1c1905712f9195613d888f189e20b464e8c1110ae0e0c3d3882a8c4b29446178a4c84f7223c64e88571ac6313c82b877309de09ec2988625179e2e5a312c6d7111e415c64e8c1110ae0e0c62786550c4a20b4182897d1d3125d67cb82a2802b00542f685e909f212f435388b48cab09ec447882b20ae32743ae85b90b860fc433e863b000a18dc12f8ba318ea00fa13dcc9d1822223c42b838320ae18943ae92c310561b5c6279351069213bc32a85b90b86366c4ba892f04f6237a4bad35119762a0232acc9d1822223c42b838320ae18944be882d060a1b5c4158c4f0caa171c74c4655993a304444788570706415c312897d105a0c1436b8c4f0caa3a623f6c9d31525195664e8c11111e215c1c190570c4a0edc3ae92c31056166436b8c4f26a2045c0898d630ee613bca658975172e195440d85490a96003c05381470fda20666b38cbe8fdb073c3674625911e20ac2cc86d7189e415c9a88c9d1822215c08b8d6307061dcc3ae84ef00d618942038ca90fda1ed440c8cb323aa1eb46b38b970a6232fe71b8a8b150e2a0c53f844d11f2337a5cbc56f206a423445a47ed997e1fb45cb4cbf8c8a097c6bf481990ba1894099806b111e101c27787b519661eb46b38e3710322a0265dca250d8a297a40cd3511952206449c838f07a532de7a38a6e996721d40a288728f6b00fc32b87b5172d32ae74a95869953475c552884915fd211e4238ae6994b0c5417e4aef95de189c57e49f794be2a244fb8a42993b223c4294c998b76118447185010b19325644490e299271cdc3828cdb107e278c466907b13c22f5c2ea88669917459452f4c899496293c2fd8a5a8d5f2a7c1cd86ae94e329c43764b6387362d8c641cebb1f7131ee7018bb498db110c6364c778d3a0c540dd8477041e095c63b4c79906220b42dc88a298ef06ec6874b6796ce333c2c785950076466a639c5bb19d6118446884f5199d31c600686a32b9507360e68a8498df315c53e4c6d8f0e3ae2635d37503a60cc2440c69d037611dc5fc8851290d107e3138a84837f1a8c0df438791020e1c5fc841e9103220442b407980f2003a633c48124791916321864498cb345c6814c5f8e061f8262bc7091fcd315618b95e898a742f45098ee0988f21f443b88750f923116280865697572eac2ca4c4187f62bca45cc709061a0a741a8839b1172316261fcb3727ed2f9e34f875b0d95124624688310d9a124400f40698d3e01a49ba4bbb9fce284c68f4bb580d2400a5caca1310c11916322803e936b15a46b485ea8d5700343548eb6882b170c5e143c38d3e1b24365937513be0e9e19884fb0e59085634f819918a23b64169821486d30f0476c423780461bc475b92d1046d0d4e00680092a921b2a145c8a9082a2d5a0e0c357136904f64318c671fd903961b482cb027a039435288210a8a2cdc609822f2b422e5417e413d859600f41168cff067e0a2c1a9813d06020bf41dd819910420e9c0e08be70d5616cc0168e6b006e12ea1ddc81b0a9e1534396873309a212ea1d3c03d05960664410859303822f9c3558d05005a12ec735413d859633fc02895a10a8a38a41e140e58596039417d82fd1e4e0cfc1a2813d074e00fa072c36905962e54793822f06022cdc41086ab001e4b5c0288341077600fc0a280e517690eee01d83bb0ca2445c4148590972b0cfc1a28c33027a0d4c01f86510f7a445c41485910b2a206c27b8732874f014408895a101fe16cc323918e86d30b2c626836906223c9c17e833f17760d141d3803f00a204445ca80fe970f) (ReplayFast.packedGroup 6 0x12c4410800f031e4994105925315262a2c3578a89151e29fc4cd8a8285a7151c9a68f8f01f635e412cc95d2a0d061608c825905f20e220b6c0c50186272c448820500d64f3c91389031abe037441485c7030a10dc0b6925307b2180416943d980d6489c0b6925301ba4f3c42c86c706060b4e9488a9314f64cf477a418581864f3c48185c7244e151c1028fb51f26179c3d0854701864f3c48185c71f6a179c4e588911abe3e4c32b88930c2a20a4207820501221a1c360908d10b235e490f8197151a01ac5498a2115122a3c50c89bd0e6e1af2062c0c313962244449820500d62af455d8ac1156a3a1406293cf244e240c6af85c715622ab485e85111432286c4e489e725c605b455b873718bd05b62a3842f086e1a7475b87c5104206340a7c0f1001d031606189cb112608140358ac11d0a224455a8abb157a151c1ad94c10a863cdc2e38ab1269a42f424f8a19142e272446692e320f62adc643869d1236208402986288187151c102806b030a0a5c463889101862af455d8ac1156a03140b68ab1217a28644e4814f29823cdc2e485c71f1e021c07d92e30bda00ac681869d12220f8a0a7c8c701862aec14b8891156a081455e806b1582031455890bd143226f430e816d0ee6151c207922701e61ed455b8737029e449c3818ab9155a146498940c5918e01ac0618ac1157608140c280a30b66150c6af80c501021ed43728ab681872a3410280c3151d03162a394ee81870a5c44881850a8e081403580c30b6617240628f3701fa3e3c717895d0cba45a40b68087207603ec01483431a0608ca0b6c00905a503ee043903b2a41031614b80c30b8e17242d985990abe22444638547040a01ac1ad840f244e03cc07d80f90f6a3ed42f386151c5e195ca1784fd02da21fca108a19143a26f44d780c482db14642d840c58dbe031447940c38abe0a5c44888c7030a151c102806b06b615a4481840f244e03cc07c8f8f02da1ed43bb80c3253a0f640518dc51f6a179c30a9421143226f44e4926f018b1cdc0a791270f29030e0358185052e22442af85470ad2489c07d80f912063e3c46380f302da1ed43bb86bb0f161dc448181850a8e15a49138f8f0186031414b889101f2231c079816d210e028c52146bb8f1608145378c8b1482028c35d92908eef151c2b4922701f203ec28c9307001e1a9c1fd87b68ee34594544455f80d62a4a1adc805101e1dc403592552586081403a80370ab2151c463829711222a1c3bb855f0b3216cc2e485c706b605e441f8b2d18fe2c8c92d8ad50c2a12a42f38b7f01fa1cd496d8fb50fb646ba0bccb25165228e45788b1d159e3b2c99e861d0dfa34740bc455f8ee201ac92a92c3118e1ddc03a80370a8e08142b48903081e489c03180f31f1e1ed49a2855e8d7702ac6e2455f8abe20444068845164a2c5452b81a30e0a1aec1838eee908b157c408883f14ba2cb458d83070e6e068c3828eef1c691ed621b8bf924911dde55d883f1581157e539883f14f10d6e3b8806b258600dc2a3925500ea53bc3b8806b258600dc2a392550a320a5c44882050b660b4c00786a710420e841fd92db06b63e4c3db43a1801e1a9c2a3806b1e6e0f8c2018b8285a7151c03580fb05a62dfc4ae8e2f0cba45a400b4297806e0e8442b85c916d60a5c2af40e181c221da071c709053a1cdc07188e08ee32a344228a84871f1514540854d071e18fa2c3c89117310f0e43e949c86ab0c1c5a2835f1286282a15ec31b2b5501f615e8a8700fa2a4c2a28a810a9a15141aa83c3057a17c45808ac71262224c747885710a62bfc5f2878b0eee2b0a2a8cb37166a161c41843c3857a15142a683c314d629b42f88a6687870d5415e807d0a8a1534298863f02a60ba41e185511d422a042f8841d16022acc518851102aa01bc2b0898113523b3433545518a9a151415e893111be15142a7881b00d22eb42a2807d06aa18fc174854d0aa2153c40d81972a921dc464086f10b0e35323b8c3c31e1e2efc3da8a2d066a1dc452547b58f6a17c43c58a31149e1dc662b89ed18b118fe15e8a8686ab0af42a2854d040a24c215ec5450e1a153434941cd92963ec20a8c1cd1452054451141cd839a0c2c1848a46839b298c1868a4080fb15142a6854f06aa21bc15e888d00fa16e43b8863f233a44bc96f93b480fb21bc4d185450a9a081403e82bd111a26fc5c691171166237c0e68a8e958719b457d49bf8a8a0d542a682bd072a2a044df86e38dc629f24dfca7d26a236e454e85f1153d1946328915c857b15142a682bd10ee223643e888712611616557920d15650af62c2882b0c7e2232129c28d032a094c15e43bb966e08ac1dd49a38a8a1534498486f90de26fc443888d8a8a153443e893090df2cdc40d888d10de34a4446886f13460d546a649a39036161c376488d86aa318c59b910116690d562a28355150e153477647b58f6a2b821aac8890aa249a41aa85b90c7e22348688baa878730ec57342e9969a2b0a034c76311be145403483fd0b6615144188c5105d2061c41c8b6912060f0a1fec69f0ec61b2428a900325e601d47d340698d3e1d8c3648515085a0ff403447df8a9e003400585bb08b2163c2c981430fbd2416351905c8f271e4c54248df8146162448288df150124163868a8691bf028c002838e90d321a45f447b58be22bfa2c4c0a30d3a))) (q (ReplayFast.packedGroup 6 0x29f4549835b0d5e2a2454681051c1a2932169ca8f04d209c44be8a7f05fa2a0449482d285fb366c2c88a8914fa290c5128a870c2a4332169cc7d05a62adc583813b05df2eec52942d386f60b4c52b941514a10b4e20e80571576217c58540578f1638341eb404f81860814088816d03ca2244112815300d6002c82385550012023c02b804f0bda17a41c6911f0c2a392c27c919f0b1612f4016902506922f6c8cb82711442286450f89bd117a19c4547829596ca29fa138cae7165209c45964153844a0794448816d0222155414a85ed0bce017402b88210d0e185410280c3000a01ac047835b12fa0b4c32382ef02a633a423082ad178216ec0fe8cce85df2b9c4478b1082a725f494394bb1442286450d8a1d137a279c4d7890702a60ba45aa87031dc50b4e4be93511b362a4c8968a21143251d4484429582da0794448806b0186023c088855500160a4425e84f909ee17a402b8597040a030c035808f12fa44b45498a870c3a27a2148c4d1138908960f2889102da04442aa80c3000a01ac047869d1a46208402e85ed0bd2005477e91f883cb05b4088800b0186001442981e50d3a560c64d8bf9105a2434148831e83cb214c42b825d022215546c9816d040a030c002806b011e1ea4adf877f19a23e4c26b84d503ca2fa411241e5840a030c002806b0222002c0b6808f0f52411c668855510a6215c12e95bf269a348c26283051b26185439a834903ca4ec46cd8a9318fa0a520f2cc7d0d0e2a040f28b2d15a22c5c9558cac83cb2a040f28b2904e32c4451f8ad516362cf452e41e584d228849558a1f03ca241c45e8f6b144905b60888555040a030c002806b011e3214a1f889317ee215c1bf8d93003a2f945c984d709aa3e4c0b693b119d6094c7c08269954a2a645138a9f154e2a845228b3d152d094e404838282db2fdc1128bf702d908962828fdd0cb905b6153838282a34d447c08456822308140618005054605b4035808f02223214a1f8d971a8220842a9800f1126215c5f284d51b6a2fdc1bf8953180a366c0a8803f272a4f420a8c03b012253ea088c0c3000a0a8c0b6806b011e094c0888bf91a821f1442c86cb1042105c6bc41118186001412982a302da01ac047829104e200340a88091004619f42f385eb031a55242a681110226366c18093d082a30814061800502da094c138800d05460a4400e802b04d214b40a88db519d6061c5d6415180d6030c0b68253000a09c4006826905460a4404782d30bce089440f80ed007e30140da897d02a23a62169c16d040a030c00282a304a609c4006826905a60bbc925806b011e0d6c30a86571c5e3e4c09c80ed285e14c408d92191b3625f45498a8100c655244328c871de62862177c20501860014035811310a217ac3658e2f030650bc90c42d3818600140b6825305460a44ac18c6284d300149d888911fba09a2138c2a3001e2dc42f68f930bce044c3db809110ae11941384291840a030c002806b0b1209645b885ed1f26179c089809110ae09c6448865684b3003448281af039e075459a91d10dde12143e5836f0411094e10280c3000a0a8c0b6806b011e094c3d4889104b2365c42c81130bd617b42a685531c5e003ca178d9b1a524f7a12cc06b0186023c10282530f52224400282a302da35046da82591b364f7a12cc20501860014035808f1a8236d4410827116e2073c0ea851e84a705b410280c3000a01ac047829101123504129818f04b10a460158d97293d094e0b680c3000a01ac0478d4104a6096600785530a1d094e0b6806b0186023c6a08089003a001435492651b6a4724017825310ae216417e830109ae13544148183093a1aaa129c0c3011200140b6806b011e350493291c9005e0814061800500d6023c6a086a91b6a096426b87e3249625f45408a871526094c01d809119ad09c603580391c5e335a12cc0c3000a01ac0478d410d5236d4006825909aa21444158a83052201ac061808f12fa366c00e835b15022a1c1388a9285233f74abe93950c6e1b3a138c5990cc232c40824259840a030c002806b011e35043548db50fc61364925897d15022a1c5498253007613cc66b42539b360d6c28b844302f30414541416d840a030c002806b011e05b442c943f018a00ac2588d790112003c82386a9031e133c1918178831f0c545994179840a01ac0618005018a12bc258800f0d5205b43f18859011e50fc6bc90471b6a49942f285df00560d2424f835b1b360edc331803f043e07641298a930f0e29645448a17143e233445e8a8f20f62aec711827082db0814061800500d61344062c0c50e420a4448640fb88ca389a062c4fb0f96549c01c82a30ccd030e102806b06b615642a380c31396224c44880c502da53042a18f370b3217242e3934d093e063c42c873501f62fe4042807b01fa1854717942f0aca05e45948b2d162231fc56a84a9164505e699e9421142e287446689af16aa458436f40fb8a8e030c0b68f37269a063c42c84d12982172410281791f1e096407d4179840a05b4a6085c70b92030c4e5818f10b2151c79b934d09a21dfc12d88290e6a127c2cc8543018a2244449806b292241b471283a11b3625f45448a93150e2a3c36c8178831f05b4a6085c90b8e007c2a380c31e6e4d344e588290a8603144488893040a01ac42881850da20b4ca48949f05de) (q (ReplayFast.packedGroup 6 0x36345bf8735206a4d442b680630cca297a05dc6952ab63e3c7da91410bd50106020831d2bd2030a047c5570076029415188b502cd02262a685bf0142404a02bcc991851010602095c900d6023c04480570082005406b92bb2ac202ec9214057811201ac047801506b6015c52f897d1b362a4c5488a8126a229f44d2810900de39843324109947228ac51a8a2f02121d1c345873f083a14cc16d4057802a02242af804100d6023c1ad95dd00ad031637781fb1001015ea5d95612486282c5028bd7269e1a2c02b93651531015e02b860515d5015e299882512121814a5e4041811201ac047801506b6015c0208a9324e60314548813d26a204140a8806f1d0a0c2433240c59476031451e413d955e2b9c54c8e97066a0e6c09e416b96362adc09d8e9522962a82062ca3f17e2289c51780c5145104165318f4314f2298453480c5904a452a027c703114d010602b804f0aaa022402085b90c6a545c60b405d84d22a3a020c01524e601ac04788a300824aeca5d956117d2490c5058a0d137a279c48382e90a221c0c3f086050669015e18c8bf7113e0224035808f002a0d6c02e8ce900ad017602e8a90814b155482d404f802a2a44035808f009e001406280a506b62a4c00a9273011204140b681519b3625f409e8a7a820b022400a9273000a013c088806b018a029400682a3020a1bbc1ad808f1c4e116c54981d72282054400f8f4302d6083c147816d12fa3a145a189a51fe23db20b6c89f17ed05ae7a1935106b6065c8d481531d0a227c154415396860d7c4d28d0882a301ac6cd808f06b60c644be85eb01ba29ec09e8c911e8504160358005009e03140528d9b011e02249a882a3002a49cc1ad8787020a13fc0eb836f08b6007c549820d04120c1418c819714b2286450b88d9140e54a454892bf16861c6a082c0050222154c151806b011e45043e5803b09c212fc50485ea818b0034151920b01f613fc31240a5802a01ac02780050112023c1ad80c508b64aeca09805d814a0172062ce270f0e366c02e80a511322b9455495ad14ed02969bd939b06ae1814536404f800a0a8c00a9273011201ac047835b001e073c0ea8b350dde1f2c13f8039014a013c230805d018a0c6420c40c59502558498e956e809f00540358005039e075437787cb04fe022404792bb003e504c106831926a22a0402094bb009e4fba052c0c50b72029460b40c5800a0a8c00781d50dde1e1c0e7806b011e059c4ec8a9312fa366c4318a17140e193c5484089800a01ac0568bdb062a04141518151011202441fa85170ba2122c22d9149001d0226082808902d617aa044c005015a01ac0628111005602240a9416b820a001405695a102a604440358005020a56840a98553001a05441518bdb015a44742068bb70ba1054e823818f001d054618a800517b63344056866f0b9616e400f85572292003c2f3811180d612c40624105862a2f6c668806b011e00542aa82cf018619bc44f8d710bd1030e00a93bc80bb2a4c6cd83391c7a285c50381c480a30b343d3404f8f163394336906117b20f4a020cabd165a55c455340158082161c020804f01860014035808f002a15345b680510d3a1c744af84eb175a061c21c405180d6030c0208015262e08145b6804f151a2a3c028805d1501014663e89bb13c62a2439b805101332b045888a5d1d6a2b5202ec0510445005610280c30082013c00a805780d62a4c546805195122a045478a87282a29fa00ac041040a030c00280512b4e224c0278557063a01ac04788810d3a096441082d500ba17b4148801480a301ac6cd8041009e030c047820506b60144642943f112631f439a837f02a101460358d9b0082013c10280c3000a023c1ad897d0abe014434e80571f020c5cac18c7110622dc45388d230dea100c23183d080af2a9454f8aa7152a291454b878b1eca284c62b405192fa366c0288aa5154e2a8454a8e0d1489014663e8d9b00a22c5c55b8b0702760bbc56540519b362a044be8a8f052a29fc0288a190c9a295a028c0571519013e10280c300d6023c1ad859f1e9e3b942c1830512fa013c6cd8f81153e2a54522932927464e8414a878b1436287c14e89e7117a0262027c205018600142a688e3055a05aa020c20501860014369806b011e0d6c088800b008205b40f28891044a054c823897d020a0c545ed8599009e11cc5498ce91b362a3c16380dd00a205e41a48ca4858f01ac061808f02da0814088822502a604140278a93062a33a42aa8a8f0bda127c1698a8882f30a5450b893d02f229ec194817515122a3416384e50db105e65408179150d0b4e6cd897d0db90a567b2934e809f0814061800502a604145ed8315009e05b4035808f0222079444882250016411c2aa8d230d0e007c2e88a7d0c96179c2f48597093e014422186e9194a08341a4828f151e25f41028a93052a12ac19a8678852b2a241bd8295129a0f240aa8a86852b26f44b489071a4a29fa134c9bd0529041602780c3040a0014088816d03ca2244112815300d6002c82385551a461a1c004808f05a6166441489fd269a56842f4861509f212f42688859069204141388269144229f450c8a1f1c4626f445e8907118619c47b5837b1475041600e897d055a041428542d3803a01ac061808f12fa1a1c102800505a60ab4621924b020b366c2218a81151e) (ReplayFast.packedGroup 6 0x4e2c60a86350c76001469186cf10423f74029889f0cee04561c5811a81171d9c34f808b001e154c85384b922823054002821f01a5022e0c0806b0fa61d9408a808b059a06d4836831706220edc0e18005010a1a520e1c1b5059a1a7c4108c051b6a151c0e294b1014e05ac0ae8146822b1d9c0c087d30eca1a7c59880ed0d2a001431c88210bca070c3dc91e10045022e3e9869f0116151c2a68005038a17ac25b87230aca1bbc75c81150b96060c01f8c8702ba11b20e2c63b0c6e177c0e1c03f0456034a045c7670fa617b42f4938b22e61c8c30a8635007e045400285c501161a5208ac1d92431022e3e9811500c64e2c0c0806b0eca1d8c3ad873501163eb4aad85c30a564b443428eb9113e494c54981c314ee298c89f8a60838736646bb86e3036f19945484181806e1f4c07985470bda12e40bccb6918a105ae01f87b918c1059e13e91e882a31a0434286430a5504fea60813d08622daa09ec5c9002a240c0408b60813f3c7c02b809f054503460688711266611942c64125801a11945794111828a14e2086c0a3018504262a385690ad6489c2188b3081b301042e18bc301b1041618c9177113a0ad42e38b9b007a114a07ec09516b103de2d98bda814b370405287c681b3005403580871985030e2d98ecf10620c6445140a58c2a110c8ec408780820054035835b08de023c2d985c70b86007c04380ad19a20c548a492730ef6228c26380c3041e065c052834905f23cdc20780d91522366c07b8a89109e28145eb83791c7a1c0c93340f7821203dc58b8b070276041207bc7450d7d03665948b1b165e18c4a1c8998814b02941678d48814b02940db854700d6003c08880d91e6e0fec2f3942f0dd903662a380850ace00bc270852f01b1030e2a3806b07ba02945e281f705f633dc181904702222e0a052c81d1a920a8a043c041011e16cc2e3846f003e021c18c80a503aa57241df81e300d6030c1078197038608e454985b300d6366c00a92730b86171c07b80fd151e1e2454440fd8b86171c2d9810901fa2a3a084cacb159e30f41bc40fd8b66366c2e1835b151a1e2c07e8b07020b341c57640fd8f1642744dc8b7b13762f5c4ea8a0d13c635146d292bf274e3e74136810d1ba903de9398b2716322264595926b15a61c0c66a40c38082023c2d9806b1b36171c04380152b9249cc2e1828f1526030c5938b19165649ac07b8ad2818701ac00a92731526170c2e385b3018629d47a18a6f14ca29a40848a6c818716cc0358d9b002a49cc2e185c70ab20d6c0618263161a2c2c5648b070e060b6496440c38b66005493985c7018503de3818dc681872a345448a7f15062a3c3c58108814b1aac1574087808211bc04785c7003e170c2d9801500d60d6c05286ab018620a404380f7010e007c10482ab0d560ac4119801f04120ac42a380fd005e04143778eb70de208045d141058546423446440fd803e082415580fd0fde13448d18f8f22d503f6208828f00d603f440e86a7186604143c386f323ce1fe2082c6e31b36261207ec6ef1d6e1fd421580d881ef07fc0f381c3005a14a2043c06b15221aac00f927301ee08240cb8dbb2352070c0168029010e207407e8c3326a22a3c082816b1526054c5568ab515623a14084c7031a0d021e75b86f100160fec0438f3681fb01ac717908d01f903de07b82bb007a09fc2f1836e81ef251c939806b15221b8c01682a504aa2f1440e908d18664d4408290db0cc9030e41680c311450296047804108de071c2e185c70b66166400a806b06b602943718d9b15222a4c41a8a8d144a2a1c52f8a8914fe2a0c53e80bb0d161e7c3ce815516860d7c5058a110eea236462d88bd073e469c6128609079a3d2c46d860b119622b40d2823b05860602061c20d04161aac15881c2814b005403585c30b660d6c548883514be29f405d80a5168502ee54388f91505023e020846f002a01ac5ed883110560c6405d808f0186228c34a94eb2ab5030e3d887af0279023e05d8041105620c418c8bdb0a8e005403580f711461ebc5d181510186023c08486f0811f151c047813f024902966cd8a0517ae1f74549408f83aa023c2a380a50bde4b6c2b4408f81f2023a0a8c0bb105600540358831063203dc45187f102a207f4375849a82a3010405d882b002a01ac418831901ee228c3f884930fe62e8c37881510a8e2084052800f0ad212148f14151808202ec415801500d620c418c88a3174604fc2a3812481ef02ec0208bdb08de151c34a955b1f1e4d6c2f640bb808220c418c801517b620ac237854700d602ec0a88167007e04f437786ed03aa07ec22d800f01ee05e431d89b482f3003c035882b002a2a44451817909021ff439a87150e5237dc84f871f1422063e45e87ec82f3003c2a3856d00a620820b3c45f0de607f424d851b0a3a228a09ec13d007d054605d8041105620c418c8bdb08de151c00a806b007a075c25a92170dde0a8c0a888a31c5e0aac5bf83b70ad20a342428b9e82a3151c34a955b1f1e489205dc041018602ec01e86e681872f6c237806b013618d47d540bb808220ac4188319002a2f6c237854700d60d6c05d8a911146030c15185691f6a424c9ed413d85461aa440e854701ee02940a28975002e4f3c2b440c3860a151c37786ed03aa07ec061803b02134b442b440c38a8e00fc0488463001e))))) (q (q (q (ReplayFast.packedGroup 6 0x43e8c28a9114fa2a3c5498a5f14862a2c3c88ff282031d6c02c8763000e022c39a8085951e2a4452f918515262a2c53e87910262290a02cc08b0ec6021402c893081db2c3c55f8155147902ae53590f51539016600387d301da222402c89f10b8e10d418f80a7810215c202cc08b0eca1a7c05391030a8a16cc2b4815b085e01640078613032245d42358732814f02140458763056e1a7c3ad87630fa6022c003808501da22240538081004204040979233022a48cc10a854b0a92003c055814125d1040634f875b0ec61f4c0458007010a03b444480a70b922a3c0408c810e6a052408b810f0ae215ac217854b1062003c1828c1315224ecc5e48a0b141a284462d89e7117a29fc543832d0e9e14445278d571565029e39a82b7132a2a4402d810102de045c0878137027221ec3928343039e4ecc5058bc880b7016c0534101952202ec5478995004229fc08093831322316c4f389ab14fa088c36f40ed810a022c3e987630eb61cd45e78ecf190203b443b88750c2a1e1c3de8c450e8604e45488a8f1c36008453f810102a22bf42fa8b0882a311347e189e1196904be04085c901a904062cc85a10b4a28cc04080d481db3b3c042800701161d9c3b1869f072a03b41d58f63075e00fc3de88730c2a13e40bf8733104208442988a91179e39dc15b9383131a24f469f893b14f503b65e78ecf010a001c04587630e6a2a4407693b315062f244ca81cf141503b634f8b8d0f7a21cc27c84fd174e1ccc758800f066e3582042c0070fa61d943ad8887159a021480285c3179e0c7c0b18150810b020c566888701161f4c08087630eb61cd441585b9025d001e04587670fa61d8c3ad87350d3e03b4003881f05960b34042820b159a1d0460a810117da04be42e81331c6e221c2cc85cb190229f40ae8a0b141a316c4f38a8315162a3c53f844d11aa15fc30a90a9025e21cc3c383b482bb2a440308bc8810b001c16682cf001e207c3e9815d010a25820aec7632779001e076808b0eca1d8c34f81d1000e41c4041815d04021a7c0da844f1cce4aa40ef415d8f7e1ef4392803f07660cfa041c88702ce0ecc1d889f4800f1a7c410853103a2022c3b1875b0e6a020c188800702ba08046388545151e2a440e789e514fa29fc5458223950e17d42888223149d073e71b8c5b150e29fc5418a8b0b42073a100c4491261073e2268b86832b06d40ca415d800e020c188869f01da208404587670fa61d943ad888717da101c2e1852b18e210240b3917f0e661efc438823b02ba00fa0b3c88710ee21d43df8644800f03b400385cb17d9001e04183110d3e074400380ed01161d943b1875b02ce073c96f82010b8e24c2100c01d2106440c49841cf8eb61d9407680830622059c34f81d1000e0074410808b0ec6073c11588291cd20802115cbcf12610806414886d2106194c1dd41cf8d3e0744003801d01da208443b91f510f620a43df8725210627fc0ef8195166d020e34f81d1000e007407688210eca1d6c83688312b6e41bc41686c7166e221c22485d102ce125c20284711c8e020a0b3c52d09e6020e96f91f4800f03b404587d30ec6001c7a78083126103b6076869f02ce0b2c0e8876520e2022c3e987630eb61cd40c08c3f039e08045498a85045609663138a82847719fc414868284572a3c5458791253a46144a08a1b13ce29f41598c88844b292c2fd8a4e84471bfc6ab420d821e05744fd4201810a170c03f9314839f1a7c0b3876520e203b40c0808b0ec6073c4988e1516e5073e0b382cb18a10606165869f045e06d46df92a9186503b634f8167059607443b290710ec6022c3e9875b01b60c4462694db17ba03b20b3c7d30eca0604042816701b60c441be881f06061b1c2b741678302022c3e987630eb61a7c54991850e6a4a744be8167114633445e780831902073c76792a1151e286c3c889e7196a29fa0e7cb1f15462bf452a8a3715722c2414e8b6282cf25f494e8a93010a1cd42e18779041615c42d78bfb19022a4436391c306922f243ba8a0515de2f5c0b39001150506063b1808b0eb61cd434f8201039e228c66881811059073e105818118f212540e78a9084170c540dd95e9092108063b1808b17c507de2ce8a8e83cb3b344a041cf9902494c5498a810bf6059c917418186222a4c94e8a9101e22a042fd8b01149e1bfc0b3cb01149e2a745598791122503c69178ade81db0fac0b383e48117060403d82010d3e151c0458e15039d034ea1e80d280f71a7c0f282010a8e1d9c0c0808b00a601ac3e98fad104207dc31c82d501e201ec44b856b1abe03b432e42018ec6014c9de41ff9e4207ee2cf88a283ef12dc3dc8b77004503b63e980ed174a17a439190971d71079e370816a83cb1d6c54787d303ca00142a385c92721079603587630eb6014c0c081c50e6a00142a381e70b320a0c7b4861510b62a4c9298941142e281c0fb8a9103ca4ea20fbc75d152d079e3b1875b00a6060439a85471f5a216c545806b1526151c7d6806b038a07dc0f281e683ef1e44587926b15ea2b4c6f290890a6d079e5558a97153e200c54d41e590461e442a38fad03ca285c50d8a0713ce41dc210909514c9079643086151f5602ea0e7c659001d07162ae8e2b1551070e0d793728117151c25c842f12c5014e3b381810fa61d8c34f808b0012002c2aa80f10bd2) (q (ReplayFast.packedGroup 6 0x78c18a8a5f04ce1054543426786be1a2c0aa88b71686282c5068a11137a236422289db117a1adc8d3819d1c260a841e6892b125a099c49088a505220fbc65783908087023c5448a8d0d16010c1c18a87106216cc2e383791505010e730837d1512023c1c58a7d144a0d6c7118a43055a010c0568a5e80872a2c1ad8a8d13e229fc0098a7d055a297c1c48a830b6620bc442889b15264a745438f750b5a055453d82cb218623c44b389c7142e02fc060850719821f1c1b08043088d0e26546868b06f22a1c1c1c89b0b8620ba1bcca7f15162a342fa8a8506f2157a047ca89011e0e0c521870713e229fa1c1c08f13e2023c5448a7f0df220b4545889b0711023e544837d0706023c53f86f915160e2e20a8389810e3d6a047c37d15120e0c8ea85c7152620ac730831514be29f46e58a11117a28145eb847306be289454687d111362a1c709808f04063704541861518ba3b32047c39d073e078c5468a8915161c2c04789d1150a3d2c46b84a717390e0e18f8a430df602b4545437d9cc217245448a8d0d160df48ea8e87152629f48658305063a0c5c5218a5f06be372c0d18a0b137a236435e837f85ca103c031857086f70c7418b837a86fb2a241ad8e6114fe432c18d831d062e29f45218a5f0e0e0ab21bdca43055a297a1bcc79b0ff50d8e5658a49155a0ab45324361873e37c207bc8851b0a19446b5409b81ee2db404d433991b2316c16e881711a90cde2d98d4a866b27640b4432d81f22d1a194c4fd09ee179a191c8251bd50bf61028a9085f701ac59742f991161eb487142ef8b762fa4230889f16ce45ec00e42e98eda1bba16dcc0b1ed10b662e384350932127422f81be85ab170c5f9407f8b860bdc03f42d38d9606f40da81e4859f01a411b42cd8e12355a163c73918a509ce311827283d71c0c288903703d61fa43cc88d70e950aee2a6805685730c34009869d180226c476490ac856718b460442b188c2153431a858e837f10d4273852d18721b4401681be855f1a8496a404b98b627242bd85811862012c4c7425594160d8450c8fbb054a235a107c61d10462864305900b054a09d45ac41cb8b662db45ed95c90dc6035c0e54185a6ea1b2a00dc5c9271e0c7400a813d2982240c9ed81850712095428a820f00363ed2156d43716850686381874d03423cc2144c5bb17b600745f48ceb08c212645b382890ce615148a342a991fa3972050c64101420ffa152c39f1b210a8e3cc839d10c50a5620e84ec85233d0435c86b7033a0a2a147c6a70d524b5a146c7d317f90a0e01787db00ed09fe43e887484fb22844104129904a04a213cc8250cbd07862d081e084db20f422a42698a9a2d02126c205188d08ae3d587e48447390c67d420b8f16324a100c6ff06c507de4118c2a83cb228460a41df801a24120e8c81f1705073e2a3898a81eb03d41e741958dee52b20c8cb3726b105fe5b8930682df0b340ca41658a9e300a0b1c825206505462a983f6828315247b040ff843a0052077d17d0029003e077800e81d303a400740f581ea003a03bc077001d017e02f800e80ab0154007400b801603fa004c00901fd04c65168a310bf628f2097c45d0b7a165208ac081086a15c2055c05901161d943ad869f020205040558b6d0b6625c4217815b022a04342d788ab231a19048ec4115a206323c30940ab80b211bc05540ed97ae2502055c14100b20404003808b0ece1f4c3b287630eb61cd4076812f0b8630542b5824d17da018c08c8c130dc6461408a93511526199405581310a7629a2076c0590202022c3b1875b02a216640b18b8b150e0adc542853b0c2e4e0c62d89ab14fe185c288866b0bea03b20b1c1510b320164080808b0eb60c64adb8163161a2be45848ac915d62d7c58841638eb61d8c045805902020c64adb81150bea05765808b0515fa2b1c4018ae882a301648bd8a870eb61d8c0458007171605042b4842f00b2040439a817915222a0c0a885a302ba05545458a7f0e3e1bf4200415d8bea2aca0a8c5f51461050602c808b0ec61a7c2a58549001e06bc366856302822fb4269414180b21a7c2a58549001e06bc366856310620c6423785450a620404003808b0ec61d6c39a9185022a2a4c098ca83083e38dc4a08a19142e316c5039383026216945328b43155904c65118b43145104565958b2f16422c0c5698a3d15ea16945af410198163eb202cc10100b204c40458763020201647ef893080b3040402c87d30eca1d6c0a0811482932bf42fd8ade828304bc0fb41158ec62a4402c87630eb6320408a929d0116461400387351f022a4c498814110ca286c4f38a870bea2c0457e8f55158d050604588ed042a132208ac76301160454498875b000e016408a8101072a050444f87d302ca4c0c3b387650eb61a7c8e08dbf07ce3b6415c8f1504f24bcc3994141822a022c3b18141022a04043b1882b113e4ef20a0c5cb1261045608081150263171c21a8fad0b3e151400e862a822b040402c929d0ec6022c8c280070fa61d943ad8735025e04549948a910e3e28145eb81e4822b1d6c3b287d3020204bc1ca805901161d8c39a869f238236fc08a412f913e170c0b28fe2822b320494e9185022a2cac5978b211606559c569812f161d045608a8a92825f18645ca8cc6822b2a3c5438a7f0bea2bf44018ae9186e15142d98f61001d) (ReplayFast.packedGroup 6 0x84e41f878b20f506ce7c78240824f06cc17f400180e6000409341bf886a171c24e849909e206fa100d2dd006d070642e90010c4e25f43198e3c836f30a440d809e836725fc823419b8d460aba0b2ca4318de29fa0adc09f00ce16fc41588310d3a16443298d7d10da1bbc38e876d03b220e41cc40678b7e2f0c0334149806e29ea09bc1b9041104ce0878ecf1122227c2a280c7003e00242a185af00c63e3c09983fb087600ac0168997082243e496b8bb102b6245c30a91fd026e0fa40eb86e324e608247fb8947068629ec9a881491442286450b88d9140e3fb453b8edb157d052659790f514f104de2a1813307f616bc063810f087600ac87c92d71d9e227c5d8831f084504ce06385af0a8a16e48a385930c824632089cb2f15822c6c596835514b903860708a8e821f3b3c4488009198616e42a28165208e0b9c2d740e18f162a32063c95f00d902160048cc281070024549406d8e1a2a4400485b90cc218fc0338bf50e1a20c45b6806d01062a2463e8a93106e0dec53e4083a4e6330c0b286a5266501b61828a8f14f62a4470e87f71fd9019e330863f0b724d14033869d17fe119c06f80850e1a00242dc88310d3a059404191850cc218fc5ff8467060a2fd46af806d00c6020403b864123e600fc3ed81b30e6a30149fd82bf036e297a042c5b9268a019c34e81650cc218fc21c8bad030e2082036c5b900da1642041c5b90c6a305c036c0c70475019e2dc870d17ea198431f80092606019c31a953a80cf320403380850e6a19a434f95e080cf0854334810e809f1ce4100400b8e9242aa004cbed00122a2444385b90b86020ca50800b19a200240708a810fc61cd400c885d0266172c2cc804f150631f40358a7f150a2a345478a43083a2d94009868b114e27044e1806d00ce25b448f8cbd0bf2408487090ad14f9002e156800a81c3170c133400b8012020ca5085b90b86172c02785990015013e2e68a24801721740998a8f150229fc0ba8a8d14be2a24037841d0d16013a004c5c304ce020c34e8887105a002c00485cb040a3f9496f8539022204dc11d80df993e14aa041c5b901062a0a058cb9114d252fc037834b04de24bc49b88bf12aa22ec97083270ac2175c2ed82130432037a041c85d0b72170c09985cb0b32020c058898d27061854133800b0012221c10288731fca101c10e91108163020c2dc8e37001621742e1813300d62a045428a8b01622a342fd821d152102c60358a8507e617ec9a883871521020e54485c305422a2c03585b90b9a172c2e1885d0266002c53d8a8f1c6e1664443912901061a245408a7f150a289420e844d109215fc0708967138e11e423d937d01621f5429240e18d1226ec4c98d3d16ca4d4482a8a9081071a242e185cb0b3226344c889bb12d62e245408a7f083a11349be84790faa1ada005c08301c2044c005800907660ec401f88870c8a21cc3d9878709ea0eac2e185cb0b9a066c54481490fc6365c49f868282932b945908ad324e615046b2411380161334548400b80120ecc1d8803f110e191443987b30f0e020c1ad80e110ba16e42e181330b9601ac0058113138e2a3c0a488cd151a1ce471d81678baa2a12089c00907660ec401f88870c8a21cc3d98a8f0b722a0c0708083066e2a345f08a8a80172a0400585fb158d002e2cc8a81001627344ab93830bf62ba2005ca81151e213407885fb0dfa2ba467e8afe801321742dc85c30266172c2e68599110e01ac0b3819b04ca038443a81c110ee1e1c3e486150c8a0a149c18a81131a281c195807505962a441a3833f0226002c004834900be20843438cd119020e249668b1f1bce2c721c4cacf1bce2b42195c85d026621dc30a938313222e244c6898115020cac9469323144a46fc2cd84ec870755cc52f4379846e0de401e803903b21b3c4c481dc86f33b0c11b43378b9629fa132c2650b860cae035837085f32bfc2fd8ae084cb2a440cd82f9104e09940b3835b10ba16e42e181330b961664443827f10ee1e1c30a88530e6a4e0c540898d06560b24544913714fd0cae9a895cd13250be65458265910e0992156c5c305430814133c06b0d2507064438d85038109968e381c18c8a21da0cdc5b91505038644380e1087a1912082c9bd13061adc2b080671a3103de42e8a630ee602da052ccdb011f284c0b1404386fa0d6c7308a89151a010c20a889d144a2a1c0478bf7105a20ac5e78beb1d9e290c182859914fe297c54180130e0e068ca4a89b91382270c5eb88f7123e24e40f881f51402099453d82f915261dbc61786090749023e44e8a8b011e1be437d8a7f1486171c195408f95162a1c44e868b011e290c8bb8319020a3b3c2e395b70f0e2a0c53f87fb1525023e5458a87011e29fc0cd898d01ee029454940f7913a01ac542874f150616cc07b8337105e29ec9a88a5f060a07020cdca871516023c53f819b1449023e8ea85c71eb22a4c1888a5f014a26eca4a404395122a34345837d144a3984047804304ce007418f8a43082a2a1c0568a8b054229fc8ea85c7152602944dd82910d6e103c315856885432a1c0cd80a504070bc454940a5942e271c05282031505066e543868b13760a4435b89450bea2a0c05d84130c162a140cd806b0a7e2a4c3cd9062852326ec35b840f0a85099e0218305011e29f41be8a25151a2a243e8835b1cc2))) (q (ReplayFast.packedGroup 6 0x3e02164c07505923c2400a42c985923a4202bc54500ad0af61bb904681cb151417a80e4855f00dc801801485431d240d1830b138227ac49b868d0d723bfc1ac860b102a1a3c20d88cf05c2019445642918d4a1514999819908ca29c2143c80719c509fe5dc8cca817f055418680be84e320c40758d4f063d09a6396873109f612ea0fdc39b1a3e02dc50f8a41117a3b52047c08f0fcd07c619f815918660a1c37740c9952207c42ac8487152600842e7859f265e2a1453e8005006e1a7441880c914f6366c8a541f1952207c40fd8a81151a27c418e8fc70b9e1de454793d70042290c5428a7d14be013c9f88a8b140a1a740648bd713ad07ee0c18ada83e319840c18a80825f005474440c988c22c4c28b80c9012204ba0c1cbcf03f6044e5e789f111460c4418c801d037d025604a8093167502360d089ea810716ac089402181c2020c046806b1eb6008207dc183243100863c38513004203ec54881f1011a35641c3827f10fa171c0a2882d0cae00f427e809123560ef427986a903b607f424b8577087d07c607d851301c21e1c34e8eb908be2a4c088cd59022209fa0c1c5c71ed210d44508183190d03ee07d8787151e144c010808d03e22a4454382f1011907c66ac838704fe21f430a8395028a195c01e84fd0122101c37986a900ea076cad38a870b32289452f81f1136629f46248a7e83e322f453e8e831c25068618680130e1205542d6851111ee25b40608f0500c632e2033c7090dda1bbc22181c700cd03ee070802101f62a4c44487592b6d03ee07d904d0119056e34e847681f7144c0ad8021151e038407d81a115262a1c0f88ee884cf1b340c18ed883e30c441828a7f111220ac2cc8787192a29ec0f88eb884c713f46ac41f1948614443c3869d0dde071c2218709002611f44b3896f140e247c0f881f3032e1f5c64392d109fa325c34c8a90834303845ad415b8636432a07dca7f01c203ec51f8a3300d609240ad82ff147903ee53f8a4301c203ec549824914bd03ee54780e10f0e0b5c07d8b1b160e2c540358c9502b62bec53d82bd163103ee16b80e1150e03ec549815b83422a3a07dcc7d00422a3c07080fb027717d454840fb81f60bec58140fb86161e1c50a8a7b192a2ca457b878f0f1a099c47040218a262a3c070802101f60a84182831b06220c641778c7d055e056c76785b31112224c1ed8b2902762b541318b2f147e29e452e92730d160a442d68a150a22004c2fa896714f62c1423e844304d1056e157851300420a8418d82ef01f60c641888305151e03843c3855f04e22a140ad8c9517a229ec11282f9057a28d450a8a22857b17d417342af81c2020a07dc021057a1e1c2898021055e3ae42218bf511a21a7407d8a8f01c20ba47678bef11120c4418c8ad504c62cbc51f8a5d0b5a144438480130bea11f45828967140e4be45b4820085d31e1c2898021055e1a743778bf501c20ba4adb92ba85d30c443b642af8d3a1bbc4498ffd2af23b3c3b6402180420a865f7882d106216e41b6808c850b1a741744021811a0084071c009070902662fa8a86811b0384549402180422a341828513151e03843c3870d10d2038c18a815b158228fc1318ad5011a323409d809904e1056e1c3887d1ab209fc6598c2d1b0d038e289878701c60e1c43e8d5904fe20642d98853185a04441a186c31b29038e3c380e10a260084434870d002a2a341828a8f14f22b0451f8263011a04ec39b868b15aa18c42d680e314ba04345738847022701bc292408d91be1a744688eb914ba1bbc56a8443038e16b438480130a22019e23e891d19b9008654685130f0e03ec54780e1036e0c7418b85bf00420054386838704c629e45608ad514ba0e3c0718b1b0d3a3ae437784670eda019c01c808c80cf196c01f8bb103b253d2010c5bf062e0c743c38513036e03841ad802114f2044c033835c80431e1c28981b7063a008418b8a8d01f62a3c1ad806b00120a1455f8ab5155a291c39c870902b60a82142c0090f0e144c0db831d00420c5c54680fb151e0a145878ad314ee296c0718b1902b71a7475c86ef08ce1db42a2915702b50a160048a87151a2a3c39c8317063a1e1c28981b7050a2a34547873900d60c5c18e87870a2606dc07d835b170a2da42fa837b158e293c38e8709055d0a16521871f050a29fa1c3c87d10550dee40d8b370dda1bbc2339154854b20941528bcd0af90d8e1cf814b24110d6638482990ea233121a1c87d0f5106865468a8914861e1c0d08c9514be038c53e41a1870621f49a88a5f034623844e189391d060b7204ccad50a221cdc52e85b3013229e447080e313822b044b69317147e27bc00985ad1f0502662d98ad50a2229741108a3f13de004c2d6844308fa25a44f28375013104162d5841d0a6618343078343141626f408281a111950d0e29988250c920d6446b81051cf218bc93d4337941a283c4f389af198a0a640a6432b8b5a185c7cf85f285ff17d40048af9146218147578ad885cf2c1c536830b23a50b362e18c1a85430ab415082af86c617d457d80e314d50ab655985f5157d0a8658c8ad301c629da142c5111b520b32133c6090c1614444e089bb135e278c5a58b572b620532132c5b90a9e451c2c986412a8109062d985b92775087635280511b6908663d2872c842b085467f85e916fa17b210ac0f91701) (q (ReplayFast.packedGroup 6 0xb444ce86610dad01361cd893d140e372c01386b11cc201cc160854704da185462580dd12ba174c39a893b042200c4023810709963dec1df8c19107a0d5c16b8321039621fc7d78a1f117a039c2e185c90cae4a2408e86891326232c026823481cf20c42b583051ba501ce5038dcb0e6a24f41cd893b042200c401386b11cc2011c62583bf00e61ac460c883d05820b5c190845105a217644118e7a80e700c419081cb082a00c45038dcb0e6a24f41cd893b0422009c3588e61008e2174426887f1cde0adc0138a07127a0e6c62581071b96132c49d82c11ef6306441e835700e60c145de86b3119605dc42540739f5e287c45e83bf05ae0c8486589d2808b0efc60c835705821564302826f0bf6011400280478d4a0862022cc19109a114457c812b0261009e01887d1140e24f41cd8c4b020e372c265873505823dec60c8357109a01145de82df11a6065c4ee87570e1e398478180270ab2156c0028fe901e1009e5038dcb00621f44160893d07363dec2658c4b020e306402288d313ba1d5c3878e610e6a2ef40cb8f0312761c4c48781770352078c013899f06ae0b7c031885d008e208c9298d5f15bd011e503893d0736312c0838dcb099620f41608071132619842ec8610808b00c40228309060a28948658a80808b0c2442685592262289409593bc8063281c49e839b1896041c6e584cb12760b047bd885d183220f41ab8117008a234c46788cb121e249c47288fb151e2d140238d5b060a0c2403985fb0ab6039c018823f1326366c1208830808f05dc0d4810707362a3c9f88e93008e2524018879917ae039c2eb8ca2822f0b7c171830702ee2a3c4698b45022d063e8bb8319056a17242e3833a831b17644c9418b80c60b8c0cb86cb0da21a7c9e741819b3602da0bfc12b27ae44e20b8c4c10141057e9858344828f2dc40bf8efd0bd9027634f809d0d95046e7c986570bcd045e48781a881ef12cc3b4940281d32dc408c8ba509724c6a06acd1f122a42b2050c0770ad9017e00686ad04d1016634f86cb08ea016402dc5471042061c41c890280b316cc02c869f18721b2c9ba84b708ea11a42e48a7b0966151c0358d9b00b6027454980b714be06f40da805e813b06bc0dc805f805e053c44b405b8d3e1b2c9ba84b708ea01ac717902b0e5a1f3441686f1208a07e418f40598d3e172436593750966151c03588a3291e547c41088590c2a38bc127872d0f0e2a4c4be8867031e287a005c00b00be24c2005c05900be228c02a8a93000a00dc7a782bd17d22a3c1db800b0f0e038435288830dde208402d818b03b24784396816b096617942ef8785028e00a40b8405f951e017c02a8f4f0512007402c8fdd057a172c549809d0f0e038435286ef0d2600dc44183b71042016c0ec91e102d60e342f285df093a19ec0a3409d80be01547a7828900b2366c03c8a931522002c029809d14f9014e0298860813b286c4f38a890e923684644400b95262a447958d9b006e29ec4be8a59142e287c50388bd14fa002c1a8867481234ce43d1839d211d017e02a8cc280b3553c02a957919860c4441885cf19d20164abc82bd00be02ec50c8c5b1b361a9418888310b3224c4441882121be14c437884430af62a0a02fc2bd0d4a0c4441885cf2af201e4674805f0f0e1bbc86f88831261017e05d805e80f3461401b81c480b30154abc80590b3e0af405d924b152649cc070835b00be286450b8a1b18b6279c03c8a5b16322cac5728b2715ea4c9c5878a3d0e0a15f430383ad1e2d01e6188927d28c64ee48618b8f0e0a1814525405f9526366c4304059800a24c202ac00f05763f7c9de400f801e024415d831f105a1254451400f8122007415d8a931e56003c0708055000a00dc02c8a7b12fa366c6cf8a17143e281c45e8a8f14fa2a441a88de7078a0a7452b40598d3a2c4a02ac2bb0d25014e12c8a84801f0aec00782bd00a624c434f808b0f86220a029c2bb0d3e01540da86cb00a61a4a02ac2bb00aa25f453d8091003a172c04e800f092a3f7415e869f1526220c579845b08c2117c8ba8d9b00be01e41808059037a00bc074803f0f76087c396873515062a442c2841f227d01e634f82f700f21f4c3654059803a027415e805880bf366c34f8a9306920bcc36686cb18ce1cd43e98117047618543ba8a9080b31a7c18081bd26ea00bc4ff867b02350156048801d0b960274007869f27ee41c40c08af308b6015402f8058813b1484219849c80b30af48388333068200bc106811a801f1a7c02c86cb0d9206f40da80a1086600bc2149279013a41c40078d00813b024415d809c8143001419893e2813b00145498f2b152229f45478225253a0a74a3c898481233d3c15d80c90d3e0b240ff809d0a3602440e9845f0f72140a04ec2c905760284064869f013a1bbc1338d9b15264bf434f803718ca0cc47e481da813b0b2415d80c9014207fc0c6845b1dca0c1434f8a8f0b9e1e1c3dd803f02be035401b809d02f103566cd8a9314f62a4407b931d03f5027668b80551db2027424280d4831b1a7c57986f11d7207740c68353275a309a050c0c90d3e2fa445181b708c202843dc920685930aec064869f00b2001436586c913be10cc214826885770aec80b82c905ce04bc54042e78d3e14543b189df0d920e9c39842bb859203fc00280370d3a0aec9f042e19b36) (ReplayFast.packedGroup 6 0x7ee006815c83ef188431186090c162d620f8c35f0c3a168419c820e83cf4964a4a41df8d4a36fc53888a108b64cca0ddc89320a905262d4841d10bd025e3c888250c0e025c49240cd87021b2424e80cd193e1e02066c6c9093a12643b28f8c800f077c18a81bb17b6079c00f80cd029243cc90f8303208e11dc366825d085a001c3c041e783760c5463b844a83bb20dc1af81550c1618244128a0b140a283c46c8c5b17ae26bc11e8c2504ea0d847af91a51671075e38487370ebd07161fc9186837b2d245e7872b11424d4c8f5417d807a00e432b417b82f605f413b40c18d3a256436540bf82aa0c3405f91fb018106de38881d503ae3f6c01f915b176106d621a862b1ed1032e21a89f11f5a18ac2b88c0b019506be738865a8353101c004824d10fa081409391111965067e2a28c0c832b1a7c0c2c08b030902d605a801483270a3c2b5418f807a00e4367414791260c7a0a2d3911691008e01e882121da008a0a1ca87151229f45478a25148602ec8668a7e827307c411782510efd04de18f8bee824f195c01f932110ed04662208a7c81f303a445040bd8b2247c405e40cb8196007207ac257026d03a60ea86aa805306ec5ed831517be159c093401784b6556c217825d208e0c0404593ce801b151c01c80f901d2003407a80290596005c0a285ef08162082014c0f501d2003407c85470052051c2b440298272151c2e48f9301ea03a401d85471ad215bc08c802921a504e607c8896819f03e444b80f507520cb4074800d01f2151c09c8f93028e12c42b7856902324704a2180290496434c06783e081eb03a42a383de81d303e444b80f516d2151c0a2814301d23e4a07acb6901f2151c2938145068e03d40c9882081d303e41a0826b09664ba4074802e8233003401c854704663e4c2b78e7109622dac08c91c1072505e62a3842f02f2489a07bcb71237e21445b580f70d92051c216930a831b151c10a4183830601520c5d49f0ed6240a00dca7b01de514c1028a5f0fda006c9e9404994be4d44024417f951e2a243b086890f2221040fb8a19143626f44e48909053e279c0ca819f058a3c045a7417785fa2a3a0aec6a503cd056e41b883a82930c5c4188c6918aa03ac34e831318ee2f7c0ad81bb11020b2c06692f309ae466408888a30d361e02050c6a30d420282098c6a50dda543c0c48a02825729ec098812b142d04c605d8860808b045c50b8a07005a0524022412b805a2a42022c585168a011208bc053006e2962088c6cd07f62eb2013c06b004e2a12085c6ed04c60442083c737010503ee232826480b72f3c07d87eb0941003e76387630a2a1a94102887d02160b9c4ef810716a6016c00783fc82171a943b186c90a2a01d47848c6a820f1d8c28a86a513be1cb43dd8b790d4a1d8c36486f109060b3a078c6a51ce90376448882c81871b2c0d781b903c902d649989ca813b12e45b440738b6e0ac2026c44d0da9011656e85fb15f500060008a93008a21340048930808b00042af403180022a4a016c0010abe2a140008a93004f002404c40018062000416a804c80032a1c0008031004e24f4503883d06ae2134160860b20ee1cd4265802d0d6201140cb82471e061b445f388d31c86243c03881e3031e06a415681771a8e489a022c001005a281c1ab90770e6a17d40188c190582356c1718063150a0c145f789f105ae151c79b856b086e1724371885d113a14a46cd82b500e100b654485f5150a281c83b8e6106ae1cd4000803118320b0419085471ff6011417180630ade357c2b585c708763ed41159347005600b408d916b1f26140485a8231098101160188027032e068c53e818f14850006503800126de2a3a000ca07107a0d5c426885d20ee132c39a80310ab230641608001008a2c245838b0d1046060c6f38ed300e22b24585869f01861b2c5758197035e0b8c4508063021615ac4ce859916bd01160008a0706ae213442e90770e6a00c460c82c1064217d454481831c8601c4061815d0a8e062c2b78437085e011434f809d0d9638c47178900808b281c997907680032a1c5448a8f00620d5c60c869d140e213442e90770e6a1b2c0cb8d5b060a2fbc41882c105c6060c41e860b0bea132c2ac893d1bce3b4c68a88b11242239c000830b016a4cbc754842f0b3210dc42e8a851b36290c05d8a7f013a144484b866b1d7233c44d34031a77601cc1b8800505ae227c022803115ba3f7c5fb869d17ea0de2018c04500e6306450382d70d624dbc57193d7066a28b4018830b149501160398371000a3064022889f105901161ab82c1060a0c6418d8bbd05be00c40cb806f146a1a746438fdf008901ce1b880271832281c4c08357109a0b0416b84df155e01cc9b78abd11360374419830505be28040378a4702fe28a206ec5cb0b7217345568ab1052a28a2039caaf000a3064503835705820c8455b869d00e62af483b8de70e6a2aec75486cb032e4dd46ad92f3060a1252039c89b105a0dac1828ca7145101360138a7c808b2eb40068c4080630d5c16082df177a0b5c5008ee72821009e49e8a07107a0b046e5839b0e6a24ec62582110062009c3588e61008a011c0268adf000a208c344818d15b101361608a071b961cd449e839b1276084401880270d6239840238045183227e4625810709963dec1df885d05ae0c8403985d3009a)))) (q (q (ReplayFast.packedGroup 6 0x151c0bc81411a064c2a00cc0090016105494e85c3152602dc53d883705ae21340a08b69151e290c3c886ff009e3fcc54687350d3e09f4117805f0e5a10440ac400b80022a02003c1d3031100067a880070b9a12b4000400780ba2a247a880b10b72002c00380730bf62a140638559006e29ec352805d01b201040048a93003203847308687109a01e401580b281633d44005800700e617ec54280c70ab200dc53d86a500ba03640208009152600640708e610d0e00044268079183602c406280b3816626f435b841d15a21c5c55640b3941628648558aad157a1dcc5588a29148e3f5c29980b2818b1a9c352881b0189031e2ac80370d4e1a9440d8599283603160228c170c6a0cba020c019000e01cc352805d0016156463e804106790176003869d00e5001e0008f5128ca001a015c00128ca3d42003c019000221342ac8f51001201e4003802b0b7217ec5428005006e2f6c10e805d1416018495f405d8032002c02e40b19cc231f455b8717162d00ae19e8f510012366c00380190ab22a4c01b8a7b00563984070914b14f900ae7a880090ab200dc4be8a7b000a002c0588d9b000e00644268a93151229f403087490eea452c30a87870dde00ac09840b180322a3a003c019151e3d44004800b000201cc62a8559109a00640038c7115e604440cb8a930bf62a1401b80b114f501ce2ac8072816329fc5128a43117229f200cc0010ab23d4400c8073800a0cf2022c63d0e3100067a88045113e3a6c7a88045113e2fdc0398f510002002c2ac80091526094c52f80b7016229ea059c035020901ce000804500163d440b48073150a14d432a4073801600042ac8f51008a05a444f8005006e2f0c4168a7b0b720c140398e1d1cc21c7a039c6a50f4a0584122811f1aba44ec5d04045801615647a8804500e6226c059882b0b7217ec54280050d4a20b43d28245063e031412f90a723cd02ce7a8836b00e71564058800b1ea2000452f8073018e1734004934501a901ce4268f510012156454780790dc60cf401b9351151228943a4806f0cc9011652f80730002002c42685591ea2002403c8a930166031c54780e11b360112059cf5106d601ce00085591ea2002454980731b3617ec5428037008229ec52f831f2b7202da039c00100163d440048a930ab216e45e185fb150a00dc0208a7b04a64e5a000c33d1ea2002c2ac800500e6000401b8a7b00122a4c05980d7272d02ce34e837880f71a745fa822480e700040058f51001221346cd8bf501ae031c18f8c7880031564005808b1ea205b400080731ea200242ac803714f6366c52f932f16da037461a8fec80e7002406b8d9a80033d440b68559006e29ec002800b00122a4c000889b105a01cc3c380ff1b3d01ce34e92191d7207e408840018ab200dc7a8816d276629ec005808b00122a4c0108001142e2962000c559109a281c0008878801721342ac8f51001201e454985cb016620c45e180550306002c2fd8a85000a00dc0398a7b1b3601ec08b80ff942e000452f407b8d3a1e1c070921900f607e436540dd901629f4512835f0d8902ce7a895dd1ea215640598073067902ce42685591ea200242e5800b14be21342ac8f510012172c00580b301ba4ecc53d80d5268a289454782c11ea20024549806f01fe0c24acf90f50e923a5207fcf51001221342ac8079156e1d2437188ae81bb3f7c7a840d594f6060454940b38ab202c601b833c80172f6c0054085909a0212045c0050d3a00dc045818525e63aa2041ca91016605ec04180b102ee512453f8a5f112220b4004889120aa0054542820500422a4c53d839b077e161c1828315151a2a045128a430e120a7410580130bfa037468f89131436287c39e873b13ce22f44698b570fce0f2c48780d5180214240a581ab03922ce206ec0090e1a366a058c08302f62a440598205020e2a3c0048a9301fe2a1453d834b05820b5c1cd88430b0e198410294490e1a0fc48018e7d01ba00842cc83050162347c77a8a19142e287c46c893d117a2a041378327078e28ac51c8a2f042e00d408140b18736209474b8af1158a02c4517410782f6020c54880b302ee51245448a7b0462002400a8a8515260b041cd810704523a2a083c1070e1a2b5a083c015150a161c29a870d158a1c0c5788ac5145e3cbc08342319502161c2528a2481072a440598891052e2a143f1873511ba1334a2480750b0e08145478a8d14be2a245128a7f15021c0c345808282f72a440598a7d02f63c72115ca8d144a29fc8518a8a844b05b416a837882f75194a248a8111222fdc0778a850a6a161c13d40838a6a020a059d017152102be4658983104a0a940499037167234643cc839d121205ec4c38561016602bc1e5416396de344c12f8cea811f168c542918502c614ec0478035143a0a6414989af06550766352955b0a8e00349c5933307f6090a0e1c9ab134e316c5eb832318da058a067c201019e2da41e0815082df2fbc00f863d0c82273c01f821f06de07640b7831f23c6070a039c0730009060e7ef8d4f22f6060a065c5c70195086614085e0842b0a24674906b18e50846192861e841b146434e836883ff29ec42e82e0819b10d42e380cc831b40dc1e6402b805612cc66b91e11f250166045805881e71444663939d08fd02762a38b6101e613a404e818c814310d461c881b0141) (q (ReplayFast.packedGroup 6 0x17dc0bf4011840a171c05d80050a8e00540e78903298212dc0318f8f036217a4008865710d600344778bd7044500660028a2500aa2a0c2d18e370cc202ec53e8155151629fc02c8205151e14440e280190cd6203c03589a701da2a4a02cc05515062a2c53f844d000a007c51285a31c6e198405d8a7d008e2a440ad85f50c12182c542806b0a8e2a4c4018a8f00b20c542468a8900861a2437c8e2d0db61fec22587a3032e09544de8c5b0d7216043aa80fc80b329fc5458a9100d62a4c4018a8f02b6001451285a314fa055452f86e306be3af44be8059151201744a68a0b041e43245a1405d8a8e340c46c8c5b2706205c16e82df032e018c5f3930d1e6d01661af8ebd073e0e7434486f90db62ce412a8b57034a07b202ac047000a028c4e780470b662a4400284c314be00d6013805c805f0c645f780468037011c0518a83040a2a3c002831911263a3c4f8822a80332a1c05d8a8309c60712002c0050b92006441840058036001441785bf2b4e2a040008a9101062a1c2f88a85002a01c482a8a5e800b2a040008083000a2a0400080831d12006c54080011dca29fc548889314fa21f40178a89040a2a3c0418037002a29ec01a8b6d043a290c52f8f8126a244c41a58286806b2a4c4218a871502169c2888a83054e23fc01a8a1b143a180c30389e7135e09cc0f5402f80362a040008a911dca0abc017404795020004020c083000b0014744401b9502006c017c00101063a2200dc31b14fa2a040008a91040a2a3c18e8a43053a020c18b8a5f060a01ac002803700e2005453d897d26a2153404f808b0141006618e8a43063629f418b8a5f0b9220ac00d8a91003200bc0358a9302b6226c5478355151201040158a7a8033006c548815b0b920c74521831b14fa0c5c52f8099151e0d54544804717da006402a80c9022a1f4a00cc31d14860c5c52f831b14fa006c548815b01322a3c1aa8a890b922a1402380190d3a2fb4549814100da08dc5418d9b031e076c0e080c1142e1cd4a3b404789a6006e2c3801b008e0c5c52f831b14fa0c7452185c9105608141c38a931512017c54785871d9a016403b87870f222a2c35286ef04321cb203bc5870b9220ac102831714be0c6c53e831d14860e1c5498a8900be3b3402c8a85151e1c140d1830510b20d2403b89d7143223641bf842480ef17241a48205151e0c745218705062e297c0d183871526161c18d8a7d060a067c2a18063081e0b942128935129a28645bd8c011f62029c53d405f951e2a34010916480b3214418b85c9070e0c6c18e81450ed2206c40f85451142025c6cd813927a1011e2e48387152602645478a87063a290c02387350ec62fe402f8a8d010210d46af8a7f18a62a0a023c5c9070e2a4c7668099063a0154023838f114215240608096808f17241c38a931d9a0264547831b150e0c7418b82e7004205944f08bd713420834510402f8b9220ac18d806b0a8e4e3c2b5856900362a44451802f02821df421b8282805f01ac18e831715120df4044802f1bf629ec02392e4803717242a3856b00d60c7418d8317060a081400a813d028a0d247fd807703324d4400d8059184227da050ca890696564a038c06b006e2a4c6cd807114f5025e71b8a8315160814547884d01062a1c4158831070e224c18b831d152629f452f8a430f2215e414e86ff0f9e29ec53f8097150a04fc002409795062a2c5478a430dfe0a7454987910f9e29fc71b8895014a286439a80551512068c04b83ec80ab028402a40a794fa08145478a85150e217444a81e3108223840f78a8d038e1a9414886ef1b361e1c0294099840a2a440008a810b922a14415889b013102261028a9100022a042e4882b11362a1c79c82051522000454085c91af62a4c865830521d629f418b8a5f06be20ac53f846f14861c1c0d1876f0ea61d5439a86b10086226c543815b0a8e011c545929d03e23e045418a7b011206648d980a716a605c2053c547045a089ca188b5c808f058410c804680f329fc38187490fa2198453e80011502056c42685f5150a01ac2a388a300f228940aa80851486334452f810d16862a0c50381e0810b14440d089eb1aad01e60008a8102b611bc1108a4306aa297a039c4b90d4a429c79b8e5507f6034c01f40198032020a02fc0a717f100be00680811bf6148ca5991b3005e52bc03b405d809e000402e8a810a8e3d6a02ec04f00022a0402f805d139e02ea02ec04f253a017453d800115020b5c54385f50ad615a45428f8f02f2098202fc04f253a2a4c53e805f0176017453d883706be0b5c426856b0ad2109c5b481b3072a2a1c5128ebd1505017e426804f1056228c94e8a9314fa0d7c16b81cb00e62a4c426882b1146072c3ef8b6900be0e5493c83b900f2042462e86150eea1cd473081b91ee101e632d89790b2101ce3ef8b691056228c080819900be55a493c83b9007e46cc155822d00e646a428682090ffa122424781910ad901ce0af8cff035e4e7c2c8405f8a8a06cc2b5405d952620dc190802d142e39b2027ca7d0033006400585c31786021200cc00b003201740278a8a80bb02ac34f80c2809f002c20a8a8f00122a4c41b800b082a4a7454680e10e724fc48a58a0d140a29ec4ed8bd7005638ec0b389a0808300b40e64019801610540048a93253a02dc53d802b00322a2a015c5c32ab6) (ReplayFast.packedGroup 6 0x661028011148600141c18a5f152200045408415150e056c5128a7d063e2d0c2da81dd152500460028a2500220064543802f1506007c5478205015a57245488a5f00022a042fa8a8500d6151c01a800d17460094043805b1d720f04054832902a211a2012c3e90d4a091499983fb02a1007e0028a2500322a1c0178a830b4602ec00887d1003e2a44220802514fe00a44f88bcf0986171c43e8a5f1526366c01a8037150a210402386a502ba00ec029844308b60c8c5b48c5b04fa28643194053999e07f43784047803e2a440128a7f00522f3c43e8a93002200145128019150e00bc54184410986297c01a8037150a210427185c705b62a246cd87d10b4602ec3698a8d004238f40908a19142e024c62d829f119a0c8c272907a806f07ec00a4035952629f453d897d10864042014c019150e0014512801f1522110453e8155005e2a0c2d180bb15020a9c0148a5f19a201d443e8a7b12fa2a4c6cd884311fe0a9450c8a1b143a287c62d89af117a3cfc7c886071b123a2481b801507923c241a6834f015e2a22014ca81003e2a442208a7d005e2a0c00c8a87000a2894744806b006e366caec8a7a804b00645438005144a007c548844114fa05540178a830b4602ec23985110cd626cc45e8029150217445ed8387004900a600c802f017600145128a871506168c2888011003e2a442208a7d02aa19ac4d988bd134e2f5c23980e9006a00a434e804710fa2a4c3f681c3217a2a1454680f70139011e0028011003e2a44220803500521b8c52f869d005e11cc07c8019017628945438a830b46144453e81550cd626cc45e89a717ae26a446689770fa220b405a8ec7150a138c546835b0042275c410810b0f8246fc0938a7b09d604741a58fa1072e17dc75b83cd03f20a6c36584a30e6a08442ee4035802200bc23980e9003e2a44544803519a2011c49981bd10a5011e5448703003200bc05d8005144a2a1c54185a30a22007c548844114fa055433589ad13ce1f4401089b6806b0044017847301f2006405d8005144a2a1c54185a30a22007c548844114fa055433589a717ae26ac62d89a910fa2a4c6cd8f67217a23fc6128a8d14f61a9403a933314be00d454284e3200221047ff81a7073a025201ac09d10a23fea00fc7d1005e2a0c00c8a8700220004540801f15121d2401a8a7f01f201e4381904d152617d46838a850f0e008482f80530dd900d60008a81109a00644f88bcf0632009c451401f80022a0400f810114fd007e0008a81002200a452f815b000a0064543802f150602ec239801f01f200d45498d9b008e0c64263869d109a17d45428055019e04aa02ac69d0f0e3ae4029c0070652046a023c51114be056c51285a314fa1b8c0aa835f0cd63af44d389b30c12182c1cf8f67117a063201ac01906e500be00c8a87005e2a4c0358792805f217400c8a87002200bc54782052b922a440008a810b6615140e580350d3a034479c4035840a2a440008a810032004404d80f1008500be42e80190fa2043454080011522046442e801900221f440868a8100022a440178a5f062a1544744801507d250c446292fb0bd100be00c8a87000a28941df87d1021a2a04744803714f625f434b40258fda006e01b8e88803300440028a25010600240ad800115262a042e1841505aa20c45ed8a8f14fa0c1452f801915122d1450888bd06c6006c012854500ae064c5e940258106000454082d50b862f6c52f8009152600145128a7d10620c1420a8a8f02b600645448b45142222f41b18a0517ae2a0c6cd82a305662ce4041801100022a0420a8a8f0b862f6c52f82d514fa056c00c8a89168a28145eb80091526366c017802120be00145128831060a284445e836300361e1c376845b0dde075445093331cda4d4454182b306be282c46c91a71e8200942ba8908805f00246cd82d500a629640ec8086804b020c0008a8105aa29f42e18bdb14be0d7c0028a25082a2a3c0ad801915122d1450588d9234e3d044b9895b00122a4c5028bd71b360a8c5418831060a284445e8363003611cc4aa8a0d13b6316c4de8749005e054c80686bd177a0b0c207828b07461704012915f042604a4542402f810600440008a8105aa29f42e18bdb14be0d7c0028a25082a2a3c0ad801915122d1450588d9234e3d044918009152628145eb8d9b05462a0c50689db034a0674454853d12120afc9a882c104363694546905f03b22a140e0827c8037020c1af8005144a2a3c0ad8a89168a282c46c91a7140a2f5c4de874900022a040048a9314fe04cc3818a831b3607b42d282a3033a3d9c59c88a91e82104c35b40198022020c0008a810b862f6c16a8415000a0b6c34e801f0186006407d8545008a06dc07a85af03ca05bc05e40198022020c0008a8105aa170c5ed8a5f00122a4c0028a2514fa20c4182815b0d3a030c39a8b43142222f41b18a0517ae282c46c82db14fe0d7c20a8a8f03c62a0c0748d9b01f216941518f671672242c35885c301ce07942b582c30472018c3934011808e004454380830b8645ec5ed804f14bd00460238a8b0cc2004418c95c9005e27c454780bb150629fc00c8a9101de138c00d40198bea200c4744011808e001402a801913e22f3c26185c7060a297c00880351521004652f80cb000a289454185a31c6e1984545820510fa2a4c0088a8509c6))) (q (q (ReplayFast.packedGroup 6 0x222444e8a91151e00043848511150216cc2a2802914be00340ab847e801b259c01880328017001c006820515223b3c005400d800e003c01c803b002200140068a890d3a04944168ecf17d62eb41428a8100fa10e400081871522314482887ca801b001c5fa8a87151e29fc0088a43000a289400680291502000459e8a9103762a32006c00f000e2fd45438a7f0022290c0028a2514be09fc5408383151e008450a8032800f001c04180011502105416a8026800f004400280190fa2001c035800d003e2a4443e8e8915022f3c0118142801b001c0358019150e3a443e8806b150a04ec4448bcf109a4384010400780321f440088005000e2a4400d802f004655e400680208037366c05d8a81005a2a04543801b14fa2a4c0088a43000a289453d897d24c63902017c0071522366c549801901762a1c0088a43000a2894017807514f6210cabc8a7d12fa498c73640358fa22a1c54180111486001453f814311263a3c546817518a500be54880190fa20044002800d0042050a006c9f1028e2f3a003ca9300321f4405d8a871506003c0088a430002007c540800715121c143a4800d14fe27c4188802f03fd00360008a81023a00445218005144a341c2fa87970f322a1419b88d7001a345453d400780022a0400c87d1003e21345498a871506003c01c801114860014512869d022629fc3848511058e2a3401a8311051a41bc06d8af303b60b2c00386ef032a1e1c04740358022290c5418019150e2a4c3e8884d00022a04002811314fe0b1c546869d003e366c00780391f0208dc53d826703b60ea421b91c11b7d0066543800f00222a3c1028a91015a000454080191b363e04019ca7b005f003479c4019801e004400288850b6a1eb45d9831e801f003c00c8a8100022a44041802d81de3a2200cc00f00322a3c0028011003a290c0168fdf05de27c45e78a8715060c441ed83d51126222452f81bf15222a4c06a8a8903be1c140f38a8c805b15640078019151e00445218005144a29fc00987090066297c1c18021005a2a243a481a3005e2a1c004813315262a0c3b785a506ca0d9c01a840f0836556446588a102e600dc20988a4806f0b140498065183900d60088a430e12068c3a48a8700122a4c3b7836706ca00145128a830b4a004c77f89b91382270c5eb896d123e3c140fa92390fb2275a017c019001e29fc01980210022290c002838314be2a3c0168a89142a29ec3848a25002616b428882a112da3c1423e840f088600d4541802f0bea1a94542854713e64cca01ac5b30a8a13bc2c9402d8032003c53f80330042297c547801114861c240028a2500261a7403d8a870b5a144401a85b30a8a0494388858d088611f44b3802d14f617d45b48201150900d600c8a8f14fe00cc007807b150e14440028a250b5a1a74010815b0022290c1c18a5f0e12004c05d8237038e099c207842f08fe1b3c4b3896f12d6136c503891f135a3b4c0f982930299008652f8a8f0022290c53f8709000a28940098a910106224c7478a87151a00842d681d715121a74767823704ce103c21b80f317ca2152019c00f035a0064547800f00522a0c16680bb150e14440028a250b5a0c440088a430e12004c0ad80330d3a41bc1248a711526366c221847d12ca25ac4b48bd71ece26b44f2827506b20532019c019001e00a454182cd150e0c440088005061e00bc2fa8a850a8e4fdc41082ed208e12e40e88072805f2a3c0088a43151a0b1c101402986222fba007c01900220014007808300022a042e18003004e03ec2a28133008a1a74418803f063e0144169807f0ad6301496a4027800629fc5478005144a2a0c2d280091b36020c0008a810b862a4c0ad8011148629f414e8f2b10620c7c0138a8504f2189c50c8a1b143e246462d82b9117a42b48048c25151200cc04985ff2041009e00280110106000454085c310620c7c5218a25002621340048a7d053a3cacaad8695081e13741758201136201844be894f0789000e04180011502170c0048a9302b6198453e8a8f000a004400e8a4308e6058c4f88a83063e1de415e8a89000609e454285470c361a52007c019151e00445218a7d053a001400e8a25150e007c54880271502003c0b189f10b8e0e1c541831f152601d453d897d190623fa007c0271502006454780111486003c5448705150e29f40028a2514fe050c86685b30a8a1854042859102ea32845ba4027801e2a2400c801f15222a1c53e8a8f0022290c0028a25004e29fc0a18b3d02922a341e18a92804f04bc352816b007a1eec1b7821f0a72090c6148c07232a1ccc396845b02fa2ebc5b8814f0bd1003e00c801f1522004400780151d22008e008801f1522003c0108a8f000a007401182d9004b171c1548f68804729f40028a25150e05540088a4314fe05942d68511057227ac4d681a10cd6151405d401f950e00440028f2b14fa2a3c00e8a43144a21340008a81003e1a740668a7f002616b428880670bea1e1c54281650a8e023200fc001150221345438a8f151201e401388a3179d00660088005040a2e8c54880011502105400f80430d4a05841228219015a008c18f8bef106227c405d8a830b3229fc003872f0031008e0b08219048a1a946a78b510b66001c5d0401f840a2a440008a810022001407582710d3a016c75c92190b66099c2b1802325a1) (ReplayFast.packedGroup 5 0x2440068a7b059638a42fa8a850a8e4f12006c1f71f81002e54380070002000c545884d2846010c544815b1c8600445218005144a11cc00685ad00261bec344844d11f21fec59f86db0f0e1e8c4dc88ef12ca3ddc4a28cbd1f32012c2078a190c163eec6178e7911ae0e5453d8123025a399c05c88a1183d001e0008003151600445218005144a001c548800b1526003c53f870100322a0c22685a5002e2a1c05d8803151e2cfc4b28f99081e081c546879b0d221fea00bc01714be000c000800715220b540274017800a00440018001000e002c0078a7f144a006454185a515161134521870100262a4c5488017151e10545e58a8701763cac59f85f511de2594542886b29f23e6200bc0050022000c00080070016003c53f8a2500322a0c2d28a9315222a2c5af8803150a2a1c2a385c30d2a00ac5fd819b05a6005c8f9401980060004002897a801f00744f885c7086a060c0da8499063e151422c9221033607a2005c0e3000f00040018a8b000a004400e8a43144a21341028083151e2a1c0058a7f000e01ac5428783001b273c541400b909a020c1028025037d001e1028a8f00062a2c5498791253a004452186ff109a020c5438001000a289453f80130b5a14440058007139e204c0268a82801721340418a87040a2a3c53f8511000a28942d680111486004c0018a8b15261e4494e86ff101a0d6c36a8069089a2a0a003c84d01062a1c0028a2514fe16b41028a8f152600040018a8b139e2a0c05d8d1a80032a040008041000700340018007001e00ec00c801b00422a042a2800b150e190408789170d3a037c09a823a8017001c0108a810a8a16cc00d8019000629fc0088a43001a2a3c384800b14fa001451286610342021400f802312a205d454891cf01ca0e1c4be402180320034547801114860014512800314fe004c0058a7d000e15cc007811d000216ac548808300ea2a1c53d802111ea253c05f8ed111d60d347784021800629fc0068a8f0002020c5438511000a28942d5800b14fa0044521829d0e12004c4f38c0112d60ae466290ad08fe1ad4544401b80320034547800314fe002c53e80070022290c0028a2517de20b44188a810b3216e40008a87152221f403a8a9312fa05248e78a890572253a00cc00d151e00445218005144a000c53f801300163cac53e800714be0c7c5f78831150216642dc806f150e21ac13f88f505722a22006c00b000e004400282051522000405681371501000e005800700220014674831f015a00140058011000e33a418f80030429002e00380050016476c177400b801e001c5fa8a870022290c0028a2514fe004c2d6800b1126)) (q (ReplayFast.packedGroup 3 0x2a4c43e8009150e01ac542800100062a2c0088a43000a289453f87831ad9002e003800100162a440418205151e00342d985c70069003600580831522000c721885d002200341ba88c727a10036001800b152208145478083150e21740068a85112a287c45e8a1b13ce2a2c3c880111486001c54486fb000a289453e8cdb1e0e3b42006c00b15220004008800501de005400685c7298210c40c58d4c801b002c5488205151e020c0038001000600144e780348017000c545800700162134a1184150001002e003800100062a2c426942300862a240ad8e430022290c0028a25150e002c53f85c716a220c453e831f2286) (ReplayFast.packedGroup 2 0x58a9300d600245428a870276002c549800110fa000c429850d10ad000e0058a9310fa000400685c7105e0814547806b000e2a2400180111486001471b84e3001e1ffc1ba88c1151a0d6c024400f90fa0c7c03a9055035100361028a8f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1672688 : (runProg 6 (evenMask 217) (s1672688,get4 s1672688 0) p1672688).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h46 h58 h60 h64 h91 h116 h122 h123 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u110 := (R u46 Z2329 46)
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
  have good : Claims4 f s1672688 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z2910 u116 116),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z991,Z3866,Z991,Z991⟩,(R u65 Z1676 65),(R u46 Z2339 46)⟩,⟨⟨Z460,Z3293,Z460,Z460⟩,⟨(R u71 Z1148 71),(R (R Z4066 u27 27) u91 91),(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1826,(R Z2484 u110 110)⟩,⟨⟨Z633,Z3446,Z633,Z633⟩,⟨(R Z1320 u122 122),Z4136,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u71 Z2004 71),Z2657⟩,⟨⟨Z814,Z3708,Z814,Z814⟩,Z1522,Z2195,Z2803⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1034,Z4015,Z1034,Z1034⟩,(R Z1715 u2 2),Z2390⟩,⟨⟨Z507,Z3310,Z507,Z507⟩,⟨(R Z1186 u8 8),Z4083,(R Z1186 u8 8),(R Z1186 u8 8)⟩,Z1858,(R u121 Z2522 121)⟩,⟨⟨(R u7 Z691 7),Z3517,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1428,Z4156,Z1428,Z1428⟩,Z2048,Z2726⟩,⟨⟨Z858,Z3752,Z858,Z858⟩,Z1549,Z2228,Z2823⟩⟩,⟨⟨⟨Z368,(R u57 Z3117 57),Z368,Z368⟩,⟨(R u6 Z1071 6),Z4032,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1745 u66 66),Z2415⟩,⟨⟨Z553,Z3351,Z553,Z553⟩,⟨(R u57 Z1223 57),Z4101,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u6 Z1912 6),Z2573⟩,⟨⟨(R u71 Z729 71),Z3595,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1477 u125 125),(R u57 Z2081 57),Z2759⟩,⟨⟨(R Z894 u66 66),Z3782,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1595,Z2260,Z2849⟩⟩,⟨⟨⟨Z417,(R Z3232 u64 64),Z417,Z417⟩,⟨Z1110,Z4049,Z1110,Z1110⟩,Z1780,Z2435⟩,⟨⟨Z596,Z3390,Z596,Z596⟩,⟨(R Z1293 u58 58),Z4118,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u7 Z1967 7),Z2616⟩,⟨⟨Z775,Z3645,Z775,Z775⟩,Z1496,(R Z2141 u58 58),Z2783⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z3826,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1634,Z2315,(R Z2880 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u57 Z2921 57),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1000 u116 116),Z3875,(R Z1000 u116 116),(R Z1000 u116 116)⟩,(R u65 Z1684 65),(R u46 Z2343 46)⟩,⟨⟨(R Z469 u66 66),(R u124 Z3297 124),(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u71 Z1155 71),(R (R Z4070 u27 27) u91 91),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1832,(R u57 Z2490 57)⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z3481,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,⟨Z1387,Z4141,Z1387,Z1387⟩,Z2017,Z2666⟩,⟨⟨(R u65 Z828 65),Z3715,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1528,Z2201,Z2807⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u124 Z3097 124),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1041,Z4019,Z1041,Z1041⟩,Z1722,Z2396⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3319,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,⟨Z1194,Z4088,Z1194,Z1194⟩,(R Z1874 u5 5),(R u121 Z2529 121)⟩,⟨⟨(R u7 Z700 7),Z3540,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1451,Z4161,Z1451,Z1451⟩,(R Z2059 u72 72),Z2745⟩,⟨⟨(R Z868 u2 2),Z3759,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1563,Z2236,Z2835⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u57 Z3124 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z4036,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1751,Z2420⟩,⟨⟨Z561,Z3359,Z561,Z561⟩,⟨(R u57 Z1235 57),Z4105,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1924 6),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z739,Z3614,Z739,Z739⟩,Z1481,(R u121 Z2098 121),Z2764⟩,⟨⟨Z899,Z3787,Z899,Z899⟩,(R Z1611 u64 64),(R u124 Z2265 124),Z2855⟩⟩,⟨⟨⟨Z431,(R Z3236 u64 64),Z431,Z431⟩,⟨(R u7 Z1120 7),Z4053,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1794 u67 67),(R u46 Z2450 46)⟩,⟨⟨Z607,Z3422,Z607,Z607⟩,⟨Z1297,Z4123,Z1297,Z1297⟩,(R u7 Z1977 7),Z2636⟩,⟨⟨(R Z786 u72 72),Z3654,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1508,(R (R Z2164 u110 110) u122 122),Z2787⟩,⟨⟨Z962,Z3830,Z962,Z962⟩,Z1638,(R (R Z2325 u110 110) u125 125),(R Z2885 u64 64)⟩⟩⟩,⟨⟨⟨⟨Z141,(R u57 Z2925 57),Z141,Z141⟩,⟨Z1004,Z3879,Z1004,Z1004⟩,Z1695,(R u46 Z2351 46)⟩,⟨⟨Z474,(R u124 Z3302 124),Z474,Z474⟩,⟨Z1168,(R (R Z4075 u27 27) u91 91),Z1168,Z1168⟩,Z1840,(R u57 Z2499 57)⟩,⟨⟨(R u70 Z664 70),Z3498,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u124 Z1414 124),Z4146,(R u124 Z1414 124),(R u124 Z1414 124)⟩,Z2028,Z2706⟩,⟨⟨(R u65 Z835 65),Z3721,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1532,(R Z2219 u123 123),Z2811⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1051 u69 69),Z4023,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1730,Z2404⟩,⟨⟨Z529,Z3327,Z529,Z529⟩,⟨Z1202,Z4092,Z1202,Z1202⟩,Z1883,Z2541⟩,⟨⟨(R u7 Z706 7),Z3564,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1459,Z2064,(R Z2751 u125 125)⟩,⟨⟨Z876,Z3763,Z876,Z876⟩,Z1575,Z2251,Z2839⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3199,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),Z4040,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1763,Z2425⟩,⟨⟨Z570,Z3376,Z570,Z570⟩,⟨(R u121 Z1260 121),Z4109,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u70 Z1941 70),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z751,Z3618,Z751,Z751⟩,Z1485,(R u121 Z2106 121),Z2768⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3793,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1618,Z2271,Z2859⟩⟩,⟨⟨⟨Z440,Z3257,Z440,Z440⟩,⟨(R u7 Z1127 7),Z4057,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1798 u67 67),Z2468⟩,⟨⟨Z613,Z3433,Z613,Z613⟩,⟨Z1303,Z4127,Z1303,Z1303⟩,(R u71 Z1991 71),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R Z791 u72 72),Z3661,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1512,(R (R Z2169 u110 110) u122 122),Z2792⟩,⟨⟨Z975,Z3835,Z975,Z975⟩,(R u1 Z1650 1),(R u46 Z2330 46),Z2893⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R (R u57 Z2929 57) u58 58),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z1022,Z3883,Z1022,Z1022⟩,Z1704,Z2385⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3306,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨Z1176,Z4079,Z1176,Z1176⟩,(R Z1849 u116 116),(R u57 Z2506 57)⟩,⟨⟨(R u70 Z676 70),Z3510,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u124 Z1419 124),Z4151,(R u124 Z1419 124),(R u124 Z1419 124)⟩,Z2039,Z2722⟩,⟨⟨Z847,Z3735,Z847,Z847⟩,Z1537,Z2223,Z2815⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u57 Z3110 57),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1057,Z4027,Z1057,Z1057⟩,(R Z1741 u66 66),Z2411⟩,⟨⟨Z549,Z3335,Z549,Z549⟩,⟨(R Z1212 u72 72),Z4096,(R Z1212 u72 72),(R Z1212 u72 72)⟩,Z1895,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z721 71),Z3570,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1466,(R u57 Z2074 57),Z2755⟩,⟨⟨Z884,Z3775,Z884,Z884⟩,(R Z1583 u91 91),(R u124 Z2255 124),Z2844⟩⟩,⟨⟨⟨(R u65 Z408 65),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u70 Z1100 70),Z4044,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1774,Z2431⟩,⟨⟨Z578,Z3384,Z578,Z578⟩,⟨Z1274,Z4114,Z1274,Z1274⟩,(R Z1952 u110 110),Z2606⟩,⟨⟨(R Z761 u8 8),Z3632,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1490,Z2117,Z2778⟩,⟨⟨Z937,Z3805,Z937,Z937⟩,Z1625,(R u46 Z2283 46),Z2869⟩⟩,⟨⟨⟨Z453,(R Z3262 u123 123),Z453,Z453⟩,⟨(R u71 Z1139 71),Z4062,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1820,Z2479⟩,⟨⟨Z622,Z3439,Z622,Z622⟩,⟨Z1312,Z4132,Z1312,Z1312⟩,(R u71 Z1999 71),Z2650⟩,⟨⟨(R u1 Z804 1),Z3689,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1517,Z2188,Z2797⟩,⟨⟨Z979,Z3841,Z979,Z979⟩,Z1661,(R u46 Z2334 46),(R Z2906 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2911 u116 116),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z994,Z3868,Z994,Z994⟩,(R u65 Z1679 65),(R u46 Z2340 46)⟩,⟨⟨Z463,Z3294,Z463,Z463⟩,⟨(R u71 Z1150 71),(R (R Z4067 u27 27) u91 91),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1827,(R Z2485 u110 110)⟩,⟨⟨(R u6 Z635 6),Z3469,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1321 u122 122),Z4138,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2005,Z2659⟩,⟨⟨(R u65 Z821 65),Z3710,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1523,Z2196,Z2804⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u57 Z3010 57),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1035,Z4016,Z1035,Z1035⟩,(R Z1716 u2 2),Z2392⟩,⟨⟨Z513,Z3314,Z513,Z513⟩,⟨(R Z1187 u8 8),Z4084,(R Z1187 u8 8),(R Z1187 u8 8)⟩,Z1860,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z694 7),Z3519,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1430,Z4157,Z1430,Z1430⟩,Z2049,Z2729⟩,⟨⟨Z860,Z3756,Z860,Z860⟩,Z1550,Z2230,Z2824⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u57 Z3118 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),(R (R Z4033 u27 27) u91 91),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1746,Z2416⟩,⟨⟨Z555,Z3352,Z555,Z555⟩,⟨(R u57 Z1225 57),Z4102,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u6 Z1918 6),Z2574⟩,⟨⟨(R u71 Z730 71),Z3596,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1478 u125 125),(R u57 Z2083 57),Z2760⟩,⟨⟨(R Z896 u66 66),Z3783,(R Z896 u66 66),(R Z896 u66 66)⟩,Z1604,(R u124 Z2261 124),Z2850⟩⟩,⟨⟨⟨Z421,(R Z3233 u64 64),Z421,Z421⟩,⟨(R u7 Z1113 7),Z4050,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1784,(R u46 Z2437 46)⟩,⟨⟨Z599,Z3412,Z599,Z599⟩,⟨(R Z1294 u58 58),Z4119,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u7 Z1968 7),Z2618⟩,⟨⟨Z778,Z3651,Z778,Z778⟩,Z1497,Z2145,Z2784⟩,⟨⟨Z951,Z3827,Z951,Z951⟩,Z1635,Z2317,(R Z2881 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u57 Z2922 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1001 u116 116),Z3876,(R Z1001 u116 116),(R Z1001 u116 116)⟩,(R u65 Z1685 65),(R u46 Z2345 46)⟩,⟨⟨(R Z471 u66 66),Z3299,(R Z471 u66 66),(R Z471 u66 66)⟩,⟨(R u71 Z1156 71),(R (R Z4071 u27 27) u91 91),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1834,(R u57 Z2493 57)⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z3489,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,⟨Z1389,Z4142,Z1389,Z1389⟩,Z2019,(R Z2672 u60 60)⟩,⟨⟨(R u65 Z830 65),Z3716,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1529,Z2203,Z2808⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,Z4020,Z1043,Z1043⟩,Z1724,Z2398⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3320,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,⟨Z1196,Z4089,Z1196,Z1196⟩,(R Z1875 u5 5),(R u121 Z2531 121)⟩,⟨⟨(R u7 Z701 7),Z3545,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1452,Z4163,Z1452,Z1452⟩,(R Z2060 u72 72),(R Z2747 u125 125)⟩,⟨⟨(R Z870 u2 2),Z3760,(R Z870 u2 2),(R Z870 u2 2)⟩,Z1564,Z2238,Z2836⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3129,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1086 70),Z4037,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1752,Z2421⟩,⟨⟨Z567,Z3372,Z567,Z567⟩,⟨(R u121 Z1249 121),Z4106,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u46 (R u6 Z1925 6) 46),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z745,Z3615,Z745,Z745⟩,Z1482,(R u121 Z2100 121),Z2765⟩,⟨⟨Z902,Z3789,Z902,Z902⟩,(R Z1612 u64 64),(R u124 Z2266 124),Z2856⟩⟩,⟨⟨⟨Z433,Z3237,Z433,Z433⟩,⟨(R u7 Z1122 7),Z4054,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1795 u67 67),(R Z2460 u64 64)⟩,⟨⟨Z609,Z3424,Z609,Z609⟩,⟨Z1298,Z4124,Z1298,Z1298⟩,(R u7 Z1978 7),Z2639⟩,⟨⟨(R Z787 u72 72),Z3656,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1509,(R (R Z2166 u110 110) u122 122),Z2788⟩,⟨⟨Z964,Z3831,Z964,Z964⟩,Z1639,(R (R Z2326 u110 110) u125 125),Z2887⟩⟩⟩,⟨⟨⟨⟨Z161,(R u57 Z2926 57),Z161,Z161⟩,⟨Z1013,Z3880,Z1013,Z1013⟩,Z1696,(R u46 Z2353 46)⟩,⟨⟨Z478,(R u124 Z3303 124),Z478,Z478⟩,⟨Z1170,(R (R Z4076 u27 27) u91 91),Z1170,Z1170⟩,(R Z1846 u116 116),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z667 70),Z3501,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1415,Z4147,Z1415,Z1415⟩,(R Z2033 u8 8),Z2707⟩,⟨⟨(R u65 Z837 65),Z3722,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1533,(R Z2220 u123 123),Z2812⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u124 (R (R Z3103 u116 116) u123 123) 124),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R Z1053 u69 69),Z4024,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1731,Z2406⟩,⟨⟨Z530,Z3328,Z530,Z530⟩,⟨Z1204,Z4093,Z1204,Z1204⟩,Z1886,Z2548⟩,⟨⟨(R u71 Z714 71),Z3566,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1460,(R u57 Z2067 57),(R Z2752 u125 125)⟩,⟨⟨Z878,Z3764,Z878,Z878⟩,Z1576,(R u124 Z2252 124),Z2840⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1095 70),Z4041,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1768 u3 3),Z2427⟩,⟨⟨Z574,Z3378,Z574,Z574⟩,⟨(R u121 Z1261 121),Z4111,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u70 Z1944 70),Z2594⟩,⟨⟨Z755,Z3619,Z755,Z755⟩,Z1486,(R u121 Z2107 121),Z2770⟩,⟨⟨Z925,Z3799,Z925,Z925⟩,Z1619,Z2276,Z2860⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z3258 u123 123) u125 125),(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u7 Z1129 7),Z4058,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1799,Z2469⟩,⟨⟨Z616,Z3434,Z616,Z616⟩,⟨Z1306,Z4128,Z1306,Z1306⟩,(R u71 Z1993 71),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z792,Z3663,Z792,Z792⟩,Z1513,Z2170,Z2793⟩,⟨⟨Z976,Z3837,Z976,Z976⟩,(R u1 Z1653 1),(R u46 Z2331 46),Z2894⟩⟩⟩,⟨⟨⟨⟨Z187,(R u121 Z2942 121),Z187,Z187⟩,⟨(R Z1025 u5 5),Z3884,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1705,Z2387⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R u124 Z3307 124),(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨Z1178,Z4080,Z1178,Z1178⟩,(R Z1850 u116 116),Z2511⟩,⟨⟨(R Z682 u110 110),Z3512,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨(R u124 Z1420 124),Z4152,(R u124 Z1420 124),(R u124 Z1420 124)⟩,Z2042,Z2723⟩,⟨⟨Z849,Z3743,Z849,Z849⟩,Z1538,Z2224,Z2817⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u57 Z3111 57),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1060 6),Z4028,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1742 u66 66),Z2412⟩,⟨⟨Z550,Z3337,Z550,Z550⟩,⟨(R Z1213 u72 72),Z4097,(R Z1213 u72 72),(R Z1213 u72 72)⟩,(R Z1900 u69 69),(R Z2565 u58 58)⟩,⟨⟨(R u71 Z723 71),Z3589,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1471,(R u57 Z2076 57),Z2756⟩,⟨⟨Z886,Z3776,Z886,Z886⟩,(R Z1585 u91 91),(R u124 Z2257 124),Z2845⟩⟩,⟨⟨⟨(R u65 Z409 65),(R (R Z3210 u110 110) u122 122),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u70 Z1102 70),Z4046,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1775,Z2432⟩,⟨⟨Z579,Z3385,Z579,Z579⟩,⟨Z1277,Z4115,Z1277,Z1277⟩,Z1958,Z2607⟩,⟨⟨(R Z763 u8 8),Z3633,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1492,(R u46 Z2124 46),Z2780⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z3806,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,Z1626,(R u46 Z2285 46),Z2871⟩⟩,⟨⟨⟨Z454,(R (R Z3263 u123 123) u125 125),Z454,Z454⟩,⟨(R u71 Z1142 71),(R (R Z4063 u27 27) u91 91),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1823,Z2481⟩,⟨⟨Z625,Z3441,Z625,Z625⟩,⟨(R Z1317 u122 122),Z4133,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u71 Z2000 71),Z2651⟩,⟨⟨(R u1 Z806 1),Z3690,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1518,Z2191,Z2800⟩,⟨⟨Z982,Z3854,Z982,Z982⟩,(R u65 Z1670 65),(R u46 Z2335 46),(R Z2907 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u57 Z2919 57),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z998,Z3873,Z998,Z998⟩,(R u65 Z1681 65),(R u46 Z2341 46)⟩,⟨⟨Z466,(R u124 Z3295 124),Z466,Z466⟩,⟨(R u71 Z1152 71),(R (R Z4068 u27 27) u91 91),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1829,(R Z2487 u110 110)⟩,⟨⟨(R u6 Z638 6),Z3470,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1375,Z4139,Z1375,Z1375⟩,Z2011,Z2660⟩,⟨⟨(R u65 Z824 65),Z3712,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1525,Z2197,Z2805⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u57 Z3011 57),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1037,(R (R Z4017 u27 27) u91 91),Z1037,Z1037⟩,(R Z1718 u2 2),Z2393⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3317,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,⟨Z1190,Z4085,Z1190,Z1190⟩,Z1863,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z695 7),Z3522,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1442,Z4158,Z1442,Z1442⟩,Z2051,Z2730⟩,⟨⟨Z863,Z3757,Z863,Z863⟩,(R Z1555 u27 27),Z2232,Z2833⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u57 Z3122 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z4034,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1748,Z2418⟩,⟨⟨Z556,Z3353,Z556,Z556⟩,⟨(R u57 Z1226 57),Z4103,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u46 (R u6 Z1920 6) 46),Z2577⟩,⟨⟨(R u71 Z732 71),Z3606,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1479 u125 125),(R u121 Z2093 121),Z2761⟩,⟨⟨(R Z897 u66 66),Z3784,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1609 u64 64),Z2262,Z2853⟩⟩,⟨⟨⟨Z424,(R Z3234 u64 64),Z424,Z424⟩,⟨(R u7 Z1116 7),Z4051,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1786,(R u46 Z2439 46)⟩,⟨⟨(R Z601 u5 5),Z3415,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1295 u58 58),Z4121,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1971 7),Z2620⟩,⟨⟨Z781,Z3652,Z781,Z781⟩,Z1499,Z2147,Z2785⟩,⟨⟨Z952,Z3828,Z952,Z952⟩,Z1636,Z2320,(R Z2883 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z2923 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1002 u116 116),Z3877,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1687,(R u46 Z2346 46)⟩,⟨⟨(R Z472 u66 66),Z3300,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1158,(R (R Z4072 u27 27) u91 91),Z1158,Z1158⟩,Z1836,(R u57 Z2496 57)⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z3491,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,⟨Z1392,Z4143,Z1392,Z1392⟩,Z2023,(R Z2673 u60 60)⟩,⟨⟨(R u65 Z832 65),Z3718,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1530,Z2214,Z2809⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z4021,Z1045,Z1045⟩,Z1725,Z2399⟩,⟨⟨Z527,Z3321,Z527,Z527⟩,⟨Z1198,Z4090,Z1198,Z1198⟩,(R Z1876 u5 5),(R u121 Z2532 121)⟩,⟨⟨(R u7 Z703 7),Z3546,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1453,Z4164,Z1453,Z1453⟩,(R Z2061 u72 72),(R Z2748 u125 125)⟩,⟨⟨Z873,Z3761,Z873,Z873⟩,Z1569,Z2241,Z2837⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3158,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1089 70),Z4038,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1754,Z2422⟩,⟨⟨Z568,Z3373,Z568,Z568⟩,⟨(R u121 Z1251 121),Z4107,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u70 Z1935 70),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨Z746,Z3616,Z746,Z746⟩,Z1483,(R u121 Z2102 121),Z2766⟩,⟨⟨Z905,Z3791,Z905,Z905⟩,(R Z1613 u64 64),(R u124 Z2268 124),Z2857⟩⟩,⟨⟨⟨Z434,Z3245,Z434,Z434⟩,⟨(R u7 Z1124 7),Z4055,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1796 u67 67),Z2466⟩,⟨⟨Z610,Z3427,Z610,Z610⟩,⟨Z1300,Z4125,Z1300,Z1300⟩,Z1979,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R Z789 u72 72),Z3658,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1510,(R Z2167 u122 122),Z2790⟩,⟨⟨Z966,Z3832,Z966,Z966⟩,(R u1 Z1644 1),(R (R Z2327 u110 110) u125 125),Z2888⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),(R u57 Z2927 57),(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z1015,Z3881,Z1015,Z1015⟩,Z1699,Z2382⟩,⟨⟨Z481,Z3304,Z481,Z481⟩,⟨Z1172,Z4077,Z1172,Z1172⟩,Z1847,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z670 70),Z3508,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u124 Z1416 124),Z4148,(R u124 Z1416 124),(R u124 Z1416 124)⟩,(R Z2034 u8 8),Z2713⟩,⟨⟨Z840,Z3724,Z840,Z840⟩,Z1534,(R Z2221 u123 123),Z2813⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u124 (R (R Z3104 u116 116) u122 122) 124),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1054 u69 69),Z4025,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1733,Z2409⟩,⟨⟨Z539,Z3331,Z539,Z539⟩,⟨Z1207,Z4094,Z1207,Z1207⟩,Z1889,Z2560⟩,⟨⟨(R u71 Z717 71),Z3568,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1462,(R u57 Z2070 57),Z2753⟩,⟨⟨Z880,Z3767,Z880,Z880⟩,(R Z1581 u91 91),Z2253,Z2841⟩⟩,⟨⟨⟨(R u65 Z403 65),(R (R Z3206 u122 122) u125 125),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1097 70),Z4042,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1769 u3 3),Z2429⟩,⟨⟨Z575,Z3380,Z575,Z575⟩,⟨(R Z1263 u91 91),Z4112,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u70 Z1947 70),Z2595⟩,⟨⟨Z758,Z3620,Z758,Z758⟩,Z1487,(R u121 Z2109 121),Z2771⟩,⟨⟨Z928,Z3801,Z928,Z928⟩,Z1620,(R u46 Z2278 46),Z2862⟩⟩,⟨⟨⟨Z450,(R (R Z3259 u123 123) u125 125),Z450,Z450⟩,⟨(R u7 Z1130 7),Z4059,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1800,Z2470⟩,⟨⟨Z618,Z3436,Z618,Z618⟩,⟨Z1307,Z4130,Z1307,Z1307⟩,(R u71 Z1994 71),(R Z2646 u123 123)⟩,⟨⟨(R u1 Z795 1),Z3670,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1514,Z2171,Z2794⟩,⟨⟨Z977,Z3839,Z977,Z977⟩,(R u1 Z1655 1),(R u46 Z2332 46),Z2895⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u121 Z2943 121),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z1027 u5 5),Z3885,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1707,Z2388⟩,⟨⟨Z501,(R u124 Z3308 124),Z501,Z501⟩,⟨Z1181,Z4081,Z1181,Z1181⟩,(R Z1851 u116 116),(R u121 Z2516 121)⟩,⟨⟨Z686,Z3514,Z686,Z686⟩,⟨(R u124 Z1421 124),Z4153,(R u124 Z1421 124),(R u124 Z1421 124)⟩,Z2043,Z2724⟩,⟨⟨Z854,Z3746,Z854,Z854⟩,Z1543,Z2225,Z2820⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u57 Z3112 57),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u6 Z1063 6),Z4030,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1743 u66 66),Z2413⟩,⟨⟨Z551,Z3339,Z551,Z551⟩,⟨(R Z1215 u72 72),Z4098,(R Z1215 u72 72),(R Z1215 u72 72)⟩,(R Z1901 u69 69),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z726 71),Z3591,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1475,(R u57 Z2078 57),Z2757⟩,⟨⟨Z889,Z3778,Z889,Z889⟩,(R Z1586 u91 91),Z2258,Z2846⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3211,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u70 Z1103 70),Z4047,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1777,Z2433⟩,⟨⟨Z580,Z3386,Z580,Z580⟩,⟨(R Z1291 u58 58),Z4116,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u7 Z1962 7),Z2613⟩,⟨⟨Z769,Z3635,Z769,Z769⟩,Z1493,(R u46 Z2130 46),Z2781⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z3816,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1628,Z2302,Z2875⟩⟩,⟨⟨⟨Z457,(R u124 Z3291 124),Z457,Z457⟩,⟨(R u71 Z1144 71),(R (R Z4064 u27 27) u91 91),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1824,(R Z2482 u110 110)⟩,⟨⟨(R Z627 u69 69),Z3443,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1318 u122 122),Z4134,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u71 Z2002 71),Z2653⟩,⟨⟨(R u1 Z809 1),Z3696,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1519,Z2193,Z2801⟩,⟨⟨Z985,Z3861,Z985,Z985⟩,(R u65 Z1673 65),(R u46 Z2336 46),(R Z2908 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R u57 Z2920 57),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z999 u116 116),Z3874,(R Z999 u116 116),(R Z999 u116 116)⟩,(R u65 Z1682 65),(R u46 Z2342 46)⟩,⟨⟨(R Z468 u66 66),(R u124 Z3296 124),(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u71 Z1153 71),(R (R Z4069 u27 27) u91 91),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1830,Z2488⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z3472,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,⟨Z1386,Z4140,Z1386,Z1386⟩,Z2016,Z2663⟩,⟨⟨(R u65 Z826 65),Z3713,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1526,Z2198,Z2806⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u57 Z3013 57),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1039,Z4018,Z1039,Z1039⟩,Z1721,Z2394⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3318,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,⟨Z1191,Z4086,Z1191,Z1191⟩,Z1866,(R u121 Z2528 121)⟩,⟨⟨(R u7 Z697 7),Z3524,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1450,Z4160,Z1450,Z1450⟩,Z2054,Z2736⟩,⟨⟨(R Z866 u2 2),Z3758,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1562,Z2234,Z2834⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u57 Z3123 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1076 6),Z4035,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1749,Z2419⟩,⟨⟨Z559,Z3357,Z559,Z559⟩,⟨(R u57 Z1234 57),Z4104,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u46 (R u6 Z1923 6) 46),Z2586⟩,⟨⟨Z735,Z3613,Z735,Z735⟩,(R Z1480 u125 125),(R u121 Z2096 121),Z2762⟩,⟨⟨Z898,Z3786,Z898,Z898⟩,(R Z1610 u64 64),(R u124 Z2263 124),Z2854⟩⟩,⟨⟨⟨Z425,(R Z3235 u64 64),Z425,Z425⟩,⟨(R u7 Z1118 7),Z4052,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1789,Z2444⟩,⟨⟨(R Z602 u5 5),Z3417,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1296,Z4122,Z1296,Z1296⟩,(R u7 Z1976 7),Z2633⟩,⟨⟨Z784,Z3653,Z784,Z784⟩,Z1500,Z2158,Z2786⟩,⟨⟨Z954,Z3829,Z954,Z954⟩,Z1637,(R (R Z2323 u110 110) u125 125),(R Z2884 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u57 Z2924 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z1003 u116 116),Z3878,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1693,(R u46 Z2348 46)⟩,⟨⟨(R Z473 u66 66),(R u124 Z3301 124),(R Z473 u66 66),(R Z473 u66 66)⟩,⟨Z1163,(R (R Z4073 u27 27) u91 91),Z1163,Z1163⟩,Z1838,(R u57 Z2497 57)⟩,⟨⟨(R u70 Z661 70),Z3495,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1412,Z4145,Z1412,Z1412⟩,Z2025,Z2700⟩,⟨⟨(R u65 Z834 65),Z3719,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1531,(R Z2217 u123 123),Z2810⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1048,Z4022,Z1048,Z1048⟩,Z1727,Z2401⟩,⟨⟨Z528,Z3323,Z528,Z528⟩,⟨Z1200,Z4091,Z1200,Z1200⟩,Z1880,Z2537⟩,⟨⟨(R u7 Z704 7),Z3563,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1457,Z4167,Z1457,Z1457⟩,(R Z2062 u72 72),(R Z2750 u125 125)⟩,⟨⟨Z875,Z3762,Z875,Z875⟩,Z1570,Z2250,Z2838⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z3180 u58 58) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z4039,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1760,Z2424⟩,⟨⟨Z569,Z3375,Z569,Z569⟩,⟨(R u121 Z1252 121),Z4108,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u70 Z1938 70),(R Z2592 u122 122)⟩,⟨⟨Z749,Z3617,Z749,Z749⟩,Z1484,(R u121 Z2104 121),Z2767⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3792,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1614,(R u124 Z2269 124),Z2858⟩⟩,⟨⟨⟨Z437,Z3246,Z437,Z437⟩,⟨(R u7 Z1126 7),Z4056,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R Z1797 u67 67),Z2467⟩,⟨⟨Z612,Z3432,Z612,Z612⟩,⟨Z1301,Z4126,Z1301,Z1301⟩,(R u71 Z1988 71),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R Z790 u72 72),Z3660,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1511,(R (R Z2168 u110 110) u122 122),Z2791⟩,⟨⟨Z973,Z3833,Z973,Z973⟩,(R u1 Z1647 1),(R Z2328 u125 125),Z2889⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R u57 Z2928 57),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z1019,Z3882,Z1019,Z1019⟩,Z1701,Z2383⟩,⟨⟨Z487,Z3305,Z487,Z487⟩,⟨Z1174,Z4078,Z1174,Z1174⟩,(R Z1848 u116 116),(R u57 Z2505 57)⟩,⟨⟨(R u70 Z673 70),Z3509,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u124 Z1417 124),Z4149,(R u124 Z1417 124),(R u124 Z1417 124)⟩,(R Z2035 u8 8),Z2721⟩,⟨⟨Z845,Z3733,Z845,Z845⟩,Z1536,(R Z2222 u123 123),Z2814⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u57 Z3106 57),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1055 u69 69),Z4026,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1736,Z2410⟩,⟨⟨Z542,Z3333,Z542,Z542⟩,⟨(R Z1210 u72 72),Z4095,(R Z1210 u72 72),(R Z1210 u72 72)⟩,Z1892,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z720 71),Z3569,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1465,(R u57 Z2072 57),Z2754⟩,⟨⟨Z882,Z3769,Z882,Z882⟩,(R Z1582 u91 91),Z2254,Z2843⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1099 70),Z4043,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1773,Z2430⟩,⟨⟨Z577,Z3382,Z577,Z577⟩,⟨Z1269,Z4113,Z1269,Z1269⟩,(R u70 Z1950 70),Z2597⟩,⟨⟨(R Z760 u8 8),Z3623,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1488,Z2112,Z2776⟩,⟨⟨Z931,Z3803,Z931,Z931⟩,Z1621,(R u46 Z2280 46),Z2863⟩⟩,⟨⟨⟨Z451,(R (R Z3260 u123 123) u125 125),Z451,Z451⟩,⟨Z1132,Z4061,Z1132,Z1132⟩,Z1802,Z2471⟩,⟨⟨Z619,Z3437,Z619,Z619⟩,⟨Z1309,Z4131,Z1309,Z1309⟩,(R u71 Z1997 71),Z2648⟩,⟨⟨(R u1 Z798 1),Z3684,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1516,Z2183,Z2796⟩,⟨⟨Z978,Z3840,Z978,Z978⟩,(R u1 Z1656 1),(R u46 Z2333 46),Z2901⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u121 Z2944 121),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1032,Z3886,Z1032,Z1032⟩,Z1710,Z2389⟩,⟨⟨Z504,(R u124 Z3309 124),Z504,Z504⟩,⟨(R Z1184 u8 8),Z4082,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1852,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z688 7),Z3515,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1422 u91 91),Z4154,(R Z1422 u91 91),(R Z1422 u91 91)⟩,Z2045,Z2725⟩,⟨⟨Z856,Z3749,Z856,Z856⟩,Z1544,Z2227,Z2821⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u57 Z3116 57),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1067 6),Z4031,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1744 u66 66),Z2414⟩,⟨⟨Z552,Z3341,Z552,Z552⟩,⟨Z1216,Z4100,Z1216,Z1216⟩,Z1905,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z727 71),Z3593,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1476 u125 125),(R u57 Z2080 57),Z2758⟩,⟨⟨(R Z892 u66 66),Z3780,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1587,(R u124 Z2259 124),Z2847⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3231,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1105,(R (R Z4048 u27 27) u91 91),Z1105,Z1105⟩,Z1778,Z2434⟩,⟨⟨Z590,Z3388,Z590,Z590⟩,⟨(R Z1292 u58 58),Z4117,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u7 Z1965 7),Z2615⟩,⟨⟨Z772,Z3641,Z772,Z772⟩,Z1494,(R u46 Z2135 46),Z2782⟩,⟨⟨(R (R Z949 u67 67) u91 91),Z3823,(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,Z1630,Z2313,Z2878⟩⟩,⟨⟨⟨Z459,Z3292,Z459,Z459⟩,⟨(R u71 Z1146 71),(R (R Z4065 u27 27) u91 91),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1825,(R Z2483 u110 110)⟩,⟨⟨(R Z628 u69 69),Z3445,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1319 u122 122),Z4135,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u71 Z2003 71),Z2654⟩,⟨⟨(R u1 Z811 1),Z3707,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1520,Z2194,Z2802⟩,⟨⟨Z988,Z3865,Z988,Z988⟩,(R u65 Z1675 65),(R u46 Z2337 46),Z2909⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1672688 ok1672688)
