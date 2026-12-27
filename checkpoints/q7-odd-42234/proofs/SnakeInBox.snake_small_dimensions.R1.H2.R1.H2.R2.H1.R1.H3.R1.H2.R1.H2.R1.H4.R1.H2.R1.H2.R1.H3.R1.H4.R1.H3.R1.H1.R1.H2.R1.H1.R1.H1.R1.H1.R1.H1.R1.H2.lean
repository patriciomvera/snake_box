import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1825502 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 117661971955796) (lf 1400875) (lf 1400875)) (lf 96718788228420168508112928) (lf 123710025162959)) (node (node (lf 47832447000599) (lf 3440943) (lf 47832447000599) (lf 47832447000599)) (lf 62126769446959) (lf 981897982156300482) (lf 61029808365639)) (node (node (lf 4093878293) (lf 3375457) (lf 4093878293) (lf 4093878293)) (lf 105015642841239) (lf 14430150867) (lf 69826572574827)) (node (node (lf 15235080355) (lf 139648178307096) (lf 15235080355) (lf 15235080355)) (lf 35738221977645) (lf 51133398212635) (lf 1007715))) (node (node (node (lf 13691617436) (lf 3162383) (lf 13691617436) (lf 13691617436)) (node (lf 129205167022243) (lf 131956025983066) (lf 129205167022243) (lf 129205167022243)) (lf 5033746499) (lf 9371954918370892693662)) (node (node (lf 963857191877664914) (lf 3440955) (lf 963857191877664914) (lf 963857191877664914)) (lf 1080969475564880040) (lf 15906513101) (lf 1071984270166769830)) (node (node (lf 4228112411) (lf 3457383) (lf 4228112411) (lf 4228112411)) (lf 35737953542169) (lf 102762974708232082422267924) (lf 140203907735783)) (node (node (lf 99517413499043) (lf 105565196386356) (lf 99517413499043) (lf 99517413499043)) (lf 12953559197) (lf 122610245001371) (lf 8523800631))) (node (node (node (lf 12013707411) (lf 3490073) (lf 12013707411) (lf 12013707411)) (lf 11879686309) (lf 1459212463857246274) (lf 123709890961617)) (node (node (lf 101715631349909) (lf 3195205) (lf 101715631349909) (lf 101715631349909)) (lf 12282388643) (lf 100949364644900102929465414) (lf 109412288176133265261609034)) (node (node (lf 1318945) (lf 3506545) (lf 1318945) (lf 1318945)) (lf 12416622745) (lf 103367511432038939215151126) (lf 9372026984762097385646)) (node (node (lf 10847144907794660253730) (lf 123157516910646) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 69823216705567) (lf 14832853205) (lf 15906611389))) (node (node (node (lf 99516071190675) (lf 3309861) (lf 99516071190675) (lf 99516071190675)) (lf 7449600047) (lf 126458200121538) (lf 15504007363)) (node (node (lf 50031738707987) (lf 3424597) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163571364) (lf 1513271052884099148) (lf 62129722712109)) (node (node (lf 1008911880453079196) (lf 3473791) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 103916399648923) (lf 999917328870719638) (lf 132507057660081)) (node (node (lf 89464347826477860678582308) (lf 116561118134336) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551866527) (lf 69825498701911) (lf 17114710206)))) (node (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 10994520702001000833058) (lf 128657088397396) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691389105) (lf 140202833862815)) (node (node (lf 10256632915856673923090) (lf 3424565) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 62126769446953) (lf 1679437) (lf 108203214782563847118798886)) (node (node (lf 10537361557) (lf 3490145) (lf 10537361557) (lf 10537361557)) (lf 855785096552530070) (lf 14698602707) (lf 62129856897071)) (node (node (lf 1351717) (lf 105564391079976) (lf 1351717) (lf 1351717)) (lf 106115557187757) (lf 50033349713947) (lf 811059))) (node (node (node (lf 1695919) (lf 3293455) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 131956428636256) (lf 1417261) (lf 1417261)) (lf 13624713411) (lf 53332689952801)) (node (node (lf 1253401) (lf 3244351) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 8707854109071898132676) (lf 7047274537)) (node (node (lf 86441664369572614550798358) (lf 3391851) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 101717107974313) (lf 121510599237781) (lf 140203907735727)) (node (node (lf 98967590576290) (lf 119858847760436) (lf 98967590576290) (lf 98967590576290)) (lf 1564735) (lf 999920078253801626) (lf 15638143161))) (node (node (node (lf 14161207443) (lf 3244315) (lf 14161207443) (lf 14161207443)) (lf 15906218149) (lf 1630279) (lf 1013431976714698912)) (node (node (lf 119307817394313) (lf 3342663) (lf 119307817394313) (lf 119307817394313)) (lf 6863008549520194945170) (lf 16040730831) (lf 131407546245323)) (node (node (lf 53328528777241) (lf 3473779) (lf 53328528777241) (lf 53328528777241)) (lf 7084382990303170461848) (lf 119311441748167) (lf 70926084202545)) (node (node (lf 127004935774371) (lf 139650191573046) (lf 127004935774371) (lf 127004935774371)) (lf 106115691405487) (lf 15101305045) (lf 15839494332))) (node (node (node (lf 99516339658901) (lf 3375401) (lf 99516339658901) (lf 99516339658901)) (lf 12819243183) (lf 58829979639883) (lf 1053968771877191842)) (node (node (lf 120409073885339) (lf 3359063) (lf 120409073885339) (lf 120409073885339)) (lf 846777897163456660) (lf 131956429430990) (lf 7584194605)) (node (node (lf 2885984291) (lf 98966247473176) (lf 2885984291) (lf 2885984291)) (lf 102816351084699) (lf 53332287348761) (lf 1085498367919390896)) (node (node (lf 128104447402149) (lf 126456722931776) (lf 128104447402149) (lf 128104447402149)) (lf 9371810785588751548590) (lf 52232909938767) (lf 70927023743073)))) (node (node (node (node (lf 17717067785) (lf 3227913) (lf 17717067785) (lf 17717067785)) (node (lf 102816082665643) (lf 123159664394326) (lf 102816082665643) (lf 102816082665643)) (lf 869299194305118368) (lf 140202699612367)) (node (node (lf 118207768879251) (lf 3359031) (lf 118207768879251) (lf 118207768879251)) (lf 132504104607919) (lf 6241787981) (lf 131407277777095)) (node (node (lf 12684894365) (lf 3391845) (lf 12684894365) (lf 12684894365)) (lf 1515577) (lf 14698569875) (lf 61030076833871)) (node (node (lf 3557072931) (lf 119858042454056) (lf 3557072931) (lf 3557072931)) (lf 103916399665309) (lf 104576584816600607743361050) (lf 1859763))) (node (node (node (lf 1812111379) (lf 3227925) (lf 1812111379) (lf 1812111379)) (node (lf 4094042157) (lf 139653412798566) (lf 4094042157) (lf 4094042157)) (lf 15235342531) (lf 106389051217826615441096736)) (node (node (lf 84628054252200188107210760) (lf 3440961) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3691405331) (lf 6376005711) (lf 132506789404841)) (node (node (lf 14966595743) (lf 3539307) (lf 14966595743) (lf 14966595743)) (lf 106115288719513) (lf 990909030104334484) (lf 140203773485263)) (node (node (lf 30239321546787) (lf 131953475846196) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956091) (lf 53332555817045) (lf 15571026104))) (node (node (node (lf 1220629) (lf 3522847) (lf 1220629) (lf 1220629)) (lf 3288719403) (lf 1468220762757849154) (lf 843875)) (node (node (lf 7969822186296669536392) (lf 3260747) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 93091568025198314593337364) (lf 14966972615) (lf 129207851638955)) (node (node (lf 10625756950164884652056) (lf 3449251) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 34638576115755) (lf 122609976631495) (lf 111225898279994892218925104)) (node (node (lf 100617059360931) (lf 117660227125306) (lf 100617059360931) (lf 100617059360931)) (lf 106115691372703) (lf 14832803997) (lf 115457138711704186634747998))) (node (node (node (lf 954848893111279762) (lf 3522857) (lf 954848893111279762) (lf 954848893111279762)) (lf 16040452267) (lf 12175328519692063703115) (lf 13134604257418583752772)) (node (node (lf 981871590655615122) (lf 3490135) (lf 981871590655615122) (lf 981871590655615122)) (lf 93696104730989123407855654) (lf 6107603027) (lf 132507057873069)) (node (node (lf 6644097059) (lf 1245208) (lf 6644097059) (lf 6644097059)) (lf 846779546229620890) (lf 119311441764505) (lf 1007733)) (node (node (lf 128104984289445) (lf 1736788) (lf 128104984289445) (lf 128104984289445)) (lf 9371806279240076607646) (lf 69825364451359) (lf 3162371)))) (node (node (node (node (lf 147339658756124) (lf 3244301) (lf 147339658756124) (lf 147339658756124)) (node (lf 129205167038635) (lf 139652339056726) (lf 129205167038635) (lf 129205167038635)) (lf 1597507) (lf 9371954918371161194702)) (node (node (lf 118208171532435) (lf 3506487) (lf 118208171532435) (lf 118208171532435)) (lf 132504104607913) (lf 14832738507) (lf 131407143297191)) (node (node (lf 14832607389) (lf 3539301) (lf 14832607389) (lf 14832607389)) (lf 35737953558569) (lf 48933972254741) (lf 132507192090855)) (node (node (lf 3557138469) (lf 131952670539816) (lf 3557138469) (lf 3557138469)) (lf 106115557138605) (lf 121510733439179) (lf 958517))) (node (node (node (lf 3422773267) (lf 3227927) (lf 3422773267) (lf 3422773267)) (lf 11879686315) (lf 1613893) (lf 123710025212121)) (node (node (lf 119307280507029) (lf 3547567) (lf 119307280507029) (lf 119307280507029)) (lf 12550840499) (lf 7449731147) (lf 1925227)) (node (node (lf 12819095703) (lf 3408241) (lf 12819095703) (lf 12819095703)) (lf 12416639129) (lf 52232641470487) (lf 9372026984762366017742)) (node (node (lf 56628540153895) (lf 1490998) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956079) (lf 53332555767885) (lf 8523833403))) (node (node (node (lf 46731190542357) (lf 3457315) (lf 46731190542357) (lf 46731190542357)) (lf 3154468903) (lf 127008023044291) (lf 7181492323)) (node (node (lf 50029725442067) (lf 3293521) (lf 50029725442067) (lf 50029725442067)) (lf 103916265447603) (lf 1712209) (lf 1062978719843958954)) (node (node (lf 123705863938201) (lf 3359103) (lf 123705863938201) (lf 123705863938201)) (lf 94905178115550791936065562) (lf 999917878962176198) (lf 132507192074449)) (node (node (lf 819750800968704162) (lf 128655343566906) (lf 819750800968704162) (lf 819750800968704162)) (lf 105015911309487) (lf 53332690034767) (lf 115457138711701987074490430))) (node (node (node (lf 30238247673875) (lf 3260715) (lf 30238247673875) (lf 30238247673875)) (lf 8781505959783715651750) (lf 120410416439491) (lf 13134604257418180853796)) (node (node (lf 1946378261) (lf 3440987) (lf 1946378261) (lf 1946378261)) (lf 101717107957911) (lf 5839151171) (lf 16175177901)) (node (node (lf 11476967587) (lf 123155503644696) (lf 11476967587) (lf 11476967587)) (lf 35738222026797) (lf 14564368537) (lf 1007735)) (node (node (lf 8560118009301034123428) (lf 1884262) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 96716463925156082222497824) (lf 123710025195735) (lf 3227907))))) (node (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 119860995244116) (lf 58827831877675) (lf 58827831877675)) (lf 106115691421881) (lf 140202833862871)) (node (node (lf 47830836371475) (lf 3211569) (lf 47830836371475) (lf 47830836371475)) (lf 35737416605737) (lf 1053955576194228418) (lf 61029808365607)) (node (node (lf 6241361941) (lf 3408225) (lf 6241361941) (lf 6241361941)) (lf 100617327796375) (lf 14698586323) (lf 62129856929839)) (node (node (lf 12013887651) (lf 98967321215016) (lf 12013887651) (lf 12013887651)) (lf 35738221977629) (lf 52232909905995) (lf 1007699))) (node (node (node (lf 148439304618014) (lf 3211535) (lf 148439304618014) (lf 148439304618014)) (node (lf 837765199746654370) (lf 139652607492186) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644392003) (lf 1843297)) (node (node (lf 963870386017198226) (lf 3522875) (lf 963870386017198226) (lf 963870386017198226)) (lf 1466419) (lf 14832738501) (lf 1071983720075411622)) (node (node (lf 6375596059) (lf 3506535) (lf 6375596059) (lf 6375596059)) (lf 31339638497305) (lf 121510599237843) (lf 132507192058063)) (node (node (lf 99517413531813) (lf 1474612) (lf 99517413531813) (lf 99517413531813)) (lf 12685058221) (lf 120410684874907) (lf 7986798679))) (node (node (node (lf 14161191059) (lf 3522841) (lf 14161191059) (lf 14161191059)) (lf 12685025453) (lf 13691822274) (lf 123709890961569)) (node (node (lf 119307817394325) (lf 3342661) (lf 119307817394325) (lf 119307817394325)) (lf 12282388627) (lf 14027448523) (lf 109412288176133265261609002)) (node (node (lf 35736342749209) (lf 3359091) (lf 35736342749209) (lf 35736342749209)) (lf 12953526441) (lf 103367511405016791359471638) (lf 9372022478413690945710)) (node (node (lf 10847144912193109418018) (lf 126456051843126) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 69823216672799) (lf 121510733455517) (lf 1933532))) (node (node (node (lf 117108257235091) (lf 3211559) (lf 117108257235091) (lf 117108257235091)) (lf 91277957943850287122169894) (lf 1663051) (lf 15504007331)) (node (node (lf 10404224882845128286226) (lf 3473749) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 846777897163571348) (lf 132506252353743) (lf 7315742797)) (node (node (lf 1008911880453062808) (lf 3506559) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 103916399583387) (lf 1777753) (lf 132506789224625)) (node (node (lf 89464347826474012186542088) (lf 117660629778496) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 140200551833775) (lf 53332690001951) (lf 17114579134)))) (node (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 10994736874783114616866) (lf 131955623329876) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115557171377) (lf 122610245099727)) (node (node (lf 10256777031044749778962) (lf 3473717) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 11216124826914795126824) (lf 5436448843) (lf 108203214755541699262988326)) (node (node (lf 12684861595) (lf 3514795) (lf 12684861595) (lf 12684861595)) (lf 828762948696850582) (lf 14430134467) (lf 69826572574799)) (node (node (lf 29139809902627) (lf 1376296) (lf 29139809902627) (lf 29139809902627)) (lf 106115557187741) (lf 104576584825608357357961290) (lf 679987))) (node (node (node (lf 13825851550) (lf 3326223) (lf 13825851550) (lf 13825851550)) (node (lf 3288703019) (lf 139653010145376) (lf 3288703019) (lf 3288703019)) (lf 15235326147) (lf 53332555800657)) (node (node (lf 18143619768341) (lf 3350935) (lf 18143619768341) (lf 18143619768341)) (lf 3557187603) (lf 1695823) (lf 62129454243881)) (node (node (lf 10805829787) (lf 3441003) (lf 10805829787) (lf 10805829787)) (lf 101717107974297) (lf 990910679573217476) (lf 140203773485287)) (node (node (lf 98967590600869) (lf 123157382692916) (lf 98967590600869) (lf 98967590600869)) (lf 35738356244535) (lf 990912328639266970) (lf 1900760))) (node (node (node (lf 12013756563) (lf 3277083) (lf 12013756563) (lf 12013756563)) (lf 15906349229) (lf 47834057990211) (lf 1013431976446263456)) (node (node (lf 6789122479188201341064) (lf 3162443) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1482805) (lf 13893198023) (lf 131407546245291)) (node (node (lf 53330676293661) (lf 3506547) (lf 53330676293661) (lf 53330676293661)) (lf 1531963) (lf 122610110881991) (lf 111225898279995991999184976)) (node (node (lf 100617059377319) (lf 105565599039546) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405471) (lf 15101305037) (lf 15839494332))) (node (node (node (lf 117110136316053) (lf 3408169) (lf 117110136316053) (lf 117110136316053)) (lf 16040468655) (lf 58829979607107) (lf 6644342821)) (node (node (lf 120409073901723) (lf 3408215) (lf 120409073901723) (lf 120409073901723)) (lf 1499191) (lf 131956429430988) (lf 13429734148749316948012)) (node (node (lf 6644080675) (lf 100065759117336) (lf 6644080675) (lf 6644080675)) (lf 855787295844221098) (lf 53332287332377) (lf 1085498367650955440)) (node (node (lf 128104984289447) (lf 128655746220096) (lf 128104984289447) (lf 128104984289447)) (lf 9371810785588751548574) (lf 69825364451415) (lf 70927023743041)))) (node (node (node (node (lf 11275534473) (lf 3326217) (lf 11275534473) (lf 11275534473)) (node (lf 129204361732267) (lf 126458199326806) (lf 129204361732267) (lf 129204361732267)) (lf 869299194305052832) (lf 140202699612319)) (node (node (lf 100615985504407) (lf 3408183) (lf 100615985504407) (lf 100615985504407)) (lf 106114751766697) (lf 6241755205) (lf 131407277777063)) (node (node (lf 14832378013) (lf 3424613) (lf 14832378013) (lf 14832378013)) (lf 35737953558581) (lf 8043744303020015894674) (lf 69826438324303)) (node (node (lf 29140078370853) (lf 123156577386536) (lf 29140078370853) (lf 29140078370853)) (lf 12685107381) (lf 104576584825607806998102042) (lf 1728691))) (node (node (node (lf 3422724115) (lf 3277077) (lf 3422724115) (lf 3422724115)) (node (lf 7315267629) (lf 131957099724906) (lf 7315267629) (lf 7315267629)) (lf 14161633475) (lf 106390194929471084095537184)) (node (node (lf 84628054252200188107194376) (lf 3473729) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3959840803) (lf 7449747535) (lf 15638257833)) (node (node (lf 10671579287) (lf 3342701) (lf 10671579287) (lf 10671579287)) (lf 12953526455) (lf 990910679573102740) (lf 140203773485231)) (node (node (lf 56627600613411) (lf 139650057355316) (lf 56627600613411) (lf 56627600613411)) (lf 35738356211759) (lf 53332555817037) (lf 15571026104))) (node (node (node (lf 29138736029715) (lf 3178785) (lf 29138736029715) (lf 29138736029715)) (lf 3288719399) (lf 1468229558850871362) (lf 876643)) (node (node (lf 7969822190145161576584) (lf 3342667) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 93091568007182266614972436) (lf 16040714439) (lf 1071986469458690250)) (node (node (lf 106113677910169) (lf 3187075) (lf 106113677910169) (lf 106113677910169)) (lf 34638576115739) (lf 122609976631447) (lf 132507192107241)) (node (node (lf 127005338427555) (lf 119859250413626) (lf 127005338427555) (lf 127005338427555)) (lf 140200686117047) (lf 8265136760400524181660) (lf 115457138711704186634747966))) (node (node (node (lf 954862087519248530) (lf 3162411) (lf 954862087519248530) (lf 954862087519248530)) (lf 12819226791) (lf 120410416455883) (lf 13134604257418583752740)) (node (node (lf 981886983818403986) (lf 3539287) (lf 981886983818403986) (lf 981886983818403986)) (lf 93696104730989123407855638) (lf 5704933443) (lf 15906726093)) (node (node (lf 6644129827) (lf 116558433779736) (lf 6644129827) (lf 6644129827)) (lf 855786745484361882) (lf 15101272279) (lf 958563)) (node (node (lf 128105521160357) (lf 1753174) (lf 128105521160357) (lf 128105521160357)) (lf 1581121) (lf 69825364418639) (lf 3187075)))) (node (node (node (node (lf 1417373) (lf 3260685) (lf 1417373) (lf 1417373)) (node (lf 102816082649251) (lf 123159932829786) (lf 102816082649251) (lf 102816082649251)) (lf 4765294659) (lf 8265145767599913156766)) (node (node (lf 118209782145171) (lf 3522871) (lf 118209782145171) (lf 118209782145171)) (lf 864788446912544936) (lf 15906480331) (lf 1071984270166999238)) (node (node (lf 1302559) (lf 3359079) (lf 1302559) (lf 1302559)) (lf 35737953558553) (lf 51132995510293) (lf 140203907735787)) (node (node (lf 10773132750418941878306) (lf 139649252048936) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 106115557138589) (lf 121510733439131) (lf 7852433461))) (node (node (node (lf 82814444134824463330082835) (lf 3277079) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11611234469) (lf 46734412128323) (lf 123710025179345)) (node (node (lf 119307817394327) (lf 3424579) (lf 119307817394327) (lf 119307817394327)) (lf 12148170915) (lf 6375989319) (lf 67627415085163)) (node (node (lf 14966579351) (lf 3441009) (lf 14966579351) (lf 14966579351)) (lf 106115288703145) (lf 52232641372183) (lf 9372026984762366017710)) (node (node (lf 56628003266595) (lf 116560447045686) (lf 56628003266595) (lf 56628003266595)) (lf 69823350956063) (lf 53332555767837) (lf 8255266907))) (node (node (node (lf 46732801155093) (lf 3522851) (lf 46732801155093) (lf 46732801155093)) (lf 7449468971) (lf 127008023109831) (lf 6913024067)) (node (node (lf 50031738724379) (lf 3342673) (lf 50031738724379) (lf 50031738724379)) (lf 101716973740181) (lf 62128917192783) (lf 1071985919098699946)) (node (node (lf 123708011454617) (lf 3383707) (lf 123708011454617) (lf 123708011454617)) (lf 94905178124557991190806554) (lf 999917878962176150) (lf 132507192074417)) (node (node (lf 1035923583082487970) (lf 131953878499386) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 105015911309471) (lf 69825498701915) (lf 115457101795695841518534718))) (node (node (node (lf 47830433718291) (lf 3309867) (lf 47830433718291) (lf 47830433718291)) (lf 1450033) (lf 129206509461699) (lf 13134604257418583506980)) (node (node (lf 2214830101) (lf 3490139) (lf 2214830101) (lf 2214830101)) (lf 105015777091751) (lf 5839151123) (lf 1080994218401956012)) (node (node (lf 15235063971) (lf 126454038577176) (lf 15235063971) (lf 15235063971)) (lf 35738222026781) (lf 15101272217) (lf 974947)) (node (node (lf 8560081976655523119240) (lf 1917034) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 96718788228421268288241712) (lf 123710025195727) (lf 3293443))))) (node (node (node (node (node (lf 141841429446674) (lf 3482023) (lf 141841429446674) (lf 141841429446674)) (node (lf 58827831894059) (lf 123159530176596) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421873) (lf 123710025162911)) (node (node (lf 47832446984211) (lf 3375413) (lf 47832446984211) (lf 47832446984211)) (lf 62125695672361) (lf 1053962173398221003) (lf 56631493189671)) (node (node (lf 6241624093) (lf 3440993) (lf 6241624093) (lf 6241624093)) (lf 105015642742935) (lf 14295916739) (lf 69826572574823)) (node (node (lf 15235113123) (lf 100066832859176) (lf 15235113123) (lf 15235113123)) (lf 11658630518499585654812) (lf 52232909905947) (lf 1007667))) (node (node (node (lf 1433759) (lf 3244303) (lf 1433759) (lf 1433759)) (node (lf 1053937981860438178) (lf 126458870415456) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97322144410151951708749891) (lf 53332690051153)) (node (node (lf 963870386419859607) (lf 3178813) (lf 963870386419859607) (lf 963870386419859607)) (lf 3691421747) (lf 15906480325) (lf 1908841)) (node (node (lf 4228112407) (lf 3539303) (lf 4228112407) (lf 4228112407)) (lf 35737953443865) (lf 119311307530437) (lf 132507192058031)) (node (node (lf 94569275629730) (lf 116560312827956) (lf 94569275629730) (lf 94569275629730)) (lf 12685058205) (lf 999920078253867210) (lf 7986798647))) (node (node (node (lf 10403111059) (lf 3162395) (lf 10403111059) (lf 10403111059)) (lf 15906250925) (lf 14228693186) (lf 1013431976714764496)) (node (node (lf 119307280490633) (lf 3227975) (lf 119307280490633) (lf 119307280490633)) (lf 12550824099) (lf 14027448519) (lf 109411845445267746617638954)) (node (node (lf 53328528793625) (lf 3391859) (lf 53328528793625) (lf 53328528793625)) (lf 12953526425) (lf 103367511432038939215052822) (lf 1974385)) (node (node (lf 96218610196643) (lf 128655075131446) (lf 96218610196643) (lf 96218610196643)) (lf 96114251527134608856825886) (lf 14832853197) (lf 1933500))) (node (node (node (lf 117108525670547) (lf 3227943) (lf 117108525670547) (lf 117108525670547)) (lf 11879702699) (lf 58829979623499) (lf 15772442819)) (node (node (lf 10404368998033204142098) (lf 3490133) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 828761849185206420) (lf 123159329751244) (lf 7315742765)) (node (node (lf 1335331) (lf 3539327) (lf 1335331) (lf 1335331)) (lf 105015911276715) (lf 53332287348821) (lf 1085498367919587536)) (node (node (lf 89464347826477860678582280) (lf 119859653066816) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 140200551833759) (lf 69825498701903) (lf 140203706269886)))) (node (node (node (node (lf 13020446866) (lf 3178761) (lf 13020446866) (lf 13020446866)) (node (lf 10994736881380318609451) (lf 139652204838996) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 106115557171361) (lf 140202699612375)) (node (node (lf 10256777044239291965458) (lf 3506485) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 106114751783081) (lf 5167996997) (lf 128108608643271)) (node (node (lf 14832345243) (lf 3539297) (lf 14832345243) (lf 14832345243)) (lf 855785096552431766) (lf 14430134419) (lf 69826572574767)) (node (node (lf 2751766563) (lf 116559507521576) (lf 2751766563) (lf 2751766563)) (lf 12953559227) (lf 104576584825608357357961242) (lf 111830139851395718072385586))) (node (node (node (lf 1204243) (lf 3490067) (lf 1204243) (lf 1204243)) (node (lf 3020251173) (lf 128658296356966) (lf 3020251173) (lf 3020251173)) (lf 13624729795) (lf 53332555735073)) (node (node (lf 18143619751945) (lf 3375425) (lf 18143619751945) (lf 18143619751945)) (lf 3959873587) (lf 5436465227) (lf 7584161833)) (node (node (lf 10805829783) (lf 3457387) (lf 10805829783) (lf 10805829783)) (lf 12416639157) (lf 990910679573217428) (lf 131407411994831)) (node (node (lf 1368103) (lf 126455917625396) (lf 1368103) (lf 1368103)) (lf 35738356244527) (lf 999919527894007962) (lf 1900728))) (node (node (node (lf 14161240211) (lf 3408159) (lf 14161240211) (lf 14161240211)) (lf 8707709976289488486564) (lf 56630687883331) (lf 1013430876934635680)) (node (node (lf 7969714099905612644488) (lf 3195211) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93089501971846011145191444) (lf 14966972619) (lf 130307900334283)) (node (node (lf 53330676293657) (lf 3539315) (lf 53330676293657) (lf 53330676293657)) (lf 34638710399019) (lf 122610110881943) (lf 111225898279995991999184944)) (node (node (lf 127005338443943) (lf 1523770) (lf 127005338443943) (lf 127005338443943)) (lf 140200686117051) (lf 15101304989) (lf 2089087))) (node (node (node (lf 117110136348821) (lf 3424553) (lf 117110136348821) (lf 117110136348821)) (lf 11745452199) (lf 12175256455500821782594) (lf 7046996005)) (node (node (lf 120409073868947) (lf 3424599) (lf 120409073868947) (lf 120409073868947)) (lf 31339772698647) (lf 1728595) (lf 16175177963)) (node (node (lf 2886000675) (lf 102264782405656) (lf 2886000675) (lf 2886000675)) (lf 855787295844221082) (lf 123709622509781) (lf 1085497268139327664)) (node (node (lf 128105521160359) (lf 131954281152576) (lf 128105521160359) (lf 128105521160359)) (lf 9371810785588751483038) (lf 52232909938719) (lf 70927023611969)))) (node (node (node (node (lf 1245321) (lf 3178765) (lf 1245321) (lf 1245321)) (node (lf 102815948431523) (lf 128657222615126) (lf 102815948431523) (lf 102815948431523)) (lf 869299194036617376) (lf 140202699579599)) (node (node (lf 118208171548823) (lf 3424567) (lf 118208171548823) (lf 118208171548823)) (lf 132503030833321) (lf 7315628109) (lf 128108608413863)) (node (node (lf 12684861589) (lf 3457381) (lf 12684861589) (lf 12684861589)) (lf 31339772813353) (lf 1744981) (lf 69826438291535)) (node (node (lf 3020234789) (lf 126455112319016) (lf 3020234789) (lf 3020234789)) (lf 12685107373) (lf 122610379350219) (lf 15168323762))) (node (node (node (lf 1812127763) (lf 3162391) (lf 1812127763) (lf 1812127763)) (node (lf 7315365933) (lf 139653681234026) (lf 7315365933) (lf 7315365933)) (lf 15235375299) (lf 106390194929471083827036192)) (node (node (lf 88520954929301) (lf 3506497) (lf 88520954929301) (lf 88520954929301)) (lf 3959840787) (lf 5302214727) (lf 16175145129)) (node (node (lf 12819095707) (lf 3285391) (lf 12819095707) (lf 12819095707)) (lf 101717107875993) (lf 1761367) (lf 140203773452495)) (node (node (lf 30239724216359) (lf 102266795671606) (lf 30239724216359) (lf 30239724216359)) (lf 35738356211743) (lf 53332555816989) (lf 8523833451))) (node (node (node (lf 46730922074131) (lf 3211553) (lf 46730922074131) (lf 46730922074131)) (lf 4228259887) (lf 118211393151171) (lf 811075)) (node (node (lf 7969822190145161560200) (lf 3440975) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 93091568025196665124454420) (lf 16040845519) (lf 1071986469458690218)) (node (node (lf 123708011454623) (lf 3219847) (lf 123708011454623) (lf 123708011454623)) (lf 94905178124558541550665770) (lf 118211661586583) (lf 132507192107217)) (node (node (lf 127005875298467) (lf 123157785346106) (lf 127005875298467) (lf 127005875298467)) (lf 140200686117039) (lf 1826911) (lf 115457138711704186634616894))) (node (node (node (lf 954862087519273109) (lf 3195179) (lf 954862087519273109) (lf 954862087519273109)) (lf 16040452263) (lf 120410282221763) (lf 13134568226422138634276)) (node (node (lf 1286173) (lf 3359067) (lf 1286173) (lf 1286173)) (lf 93696104703966975552176150) (lf 5704933395) (lf 15906726061)) (node (node (lf 87650737709102135901454371) (lf 117657945423896) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1548349) (lf 14564384921) (lf 958547)) (node (node (lf 128104984289417) (lf 1785946) (lf 128104984289417) (lf 128104984289417)) (lf 35738356260913) (lf 69825364418591) (lf 3195139)))) (node (node (node (node (lf 1679517) (lf 3293453) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 126458467762266) (lf 129204361715875) (lf 129204361715875)) (lf 5033730115) (lf 9371954918371161194654)) (node (node (lf 118209782210711) (lf 3359035) (lf 118209782210711) (lf 118209782210711)) (lf 1080961229026328744) (lf 14027432133) (lf 1071984270166999206)) (node (node (lf 2214846487) (lf 3408231) (lf 2214846487) (lf 2214846487)) (lf 31339772715033) (lf 102762974726248130400632900) (lf 132507192090831)) (node (node (lf 95119098552483) (lf 100067638165556) (lf 95119098552483) (lf 95119098552483)) (lf 12953559221) (lf 121510733373595) (lf 8523800679))) (node (node (node (lf 10134659219) (lf 3293463) (lf 10134659219) (lf 10134659219)) (lf 12684992683) (lf 5704818755) (lf 123710025179297)) (node (node (lf 119307280507017) (lf 3490115) (lf 119307280507017) (lf 119307280507017)) (lf 12148170899) (lf 7449731143) (lf 61030211084363)) (node (node (lf 14966841503) (lf 3457393) (lf 14966841503) (lf 14966841503)) (lf 12953526453) (lf 103367511432038939215151174) (lf 8855513644349823500462)) (node (node (lf 56628540137507) (lf 117659958689846) (lf 56628540137507) (lf 56628540137507)) (lf 69823216705591) (lf 15101305051) (lf 8255266875))) (node (node (node (lf 46732801187861) (lf 3178789) (lf 46732801187861) (lf 46732801187861)) (lf 4228243495) (lf 117661570228418) (lf 6913024035)) (node (node (lf 50029859659795) (lf 3375445) (lf 50029859659795) (lf 50029859659795)) (lf 103916265447589) (lf 62128917192781) (lf 1941613)) (node (node (lf 864779649745649816) (lf 3408255) (lf 864779649745649816) (lf 864779649745649816)) (lf 105016045559963) (lf 972895731106496662) (lf 132507057856721)) (node (node (lf 1035927981531652258) (lf 139650460008506) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 140200551866551) (lf 53332690034719) (lf 140203773386943))) (node (node (node (lf 30238650343447) (lf 3440941) (lf 30238650343447) (lf 30238650343447)) (lf 35737416622121) (lf 129207314800843) (lf 1892455)) (node (node (lf 4093911069) (lf 3318163) (lf 4093911069) (lf 4093911069)) (lf 105015777091735) (lf 6107586627) (lf 1957999)) (node (node (lf 11476983971) (lf 128653061865496) (lf 11476983971) (lf 11476983971)) (lf 33539064504365) (lf 1008925627905638552) (lf 974931)) (node (node (lf 8560118005452542083208) (lf 1966192) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 96718788228421268288241696) (lf 140202833862875) (lf 3326211))))) (node (node (node (node (node (lf 1335443) (lf 3514795) (lf 1335443) (lf 1335443)) (node (lf 58827831861283) (lf 126458065109076) (lf 58827831861283) (lf 58827831861283)) (lf 106115691421857) (lf 140202833862863)) (node (node (lf 47832447049751) (lf 3391797) (lf 47832447049751) (lf 47832447049751)) (lf 62126769446957) (lf 1053962173263995074) (lf 108203214782563847118798918)) (node (node (lf 10805813403) (lf 3473761) (lf 10805813403) (lf 10805813403)) (lf 855785096552530086) (lf 14295916691) (lf 62129856897103)) (node (node (lf 8338730055520019054755) (lf 102265856147496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 106115557187765) (lf 52232909840411) (lf 811091))) (node (node (node (lf 1695903) (lf 3260687) (lf 1695903) (lf 1695903)) (node (lf 1053944579064430763) (lf 128657893703776) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13356277955) (lf 70925010329693)) (node (node (lf 963870386419851410) (lf 3309885) (lf 963870386419851410) (lf 963870386419851410)) (lf 3959857203) (lf 15906611405) (lf 7584161895)) (node (node (lf 6375596055) (lf 3359083) (lf 6375596055) (lf 6375596055)) (lf 106115288719541) (lf 119311307530389) (lf 140203907735759)) (node (node (lf 98967322140834) (lf 117659824472116) (lf 98967322140834) (lf 98967322140834)) (lf 7084401006900703232156) (lf 999920078253867162) (lf 7986667575))) (node (node (node (lf 12013723795) (lf 3195163) (lf 12013723795) (lf 12013723795)) (lf 12684992677) (lf 14228750533) (lf 1013431976714764448)) (node (node (lf 119309428007061) (lf 3293511) (lf 119309428007061) (lf 119309428007061)) (lf 12550824083) (lf 14966989007) (lf 109412288176132714901618730)) (node (node (lf 53330676293663) (lf 3424627) (lf 53330676293663) (lf 53330676293663)) (lf 12416524441) (lf 122610110882003) (lf 62129856946257)) (node (node (lf 100616656707747) (lf 131953610063926) (lf 100616656707747) (lf 100616656707747)) (lf 106115691405495) (lf 14832853149) (lf 1802428))) (node (node (node (lf 117110136283283) (lf 3309863) (lf 117110136283283) (lf 117110136283283)) (lf 11879702695) (lf 50033081278531) (lf 15772442787)) (node (node (lf 102814874558611) (lf 3539285) (lf 102814874558611) (lf 102814874558611)) (lf 846776247694688404) (lf 131955422773452) (lf 7584194637)) (node (node (lf 2617548835) (lf 92369177608216) (lf 2617548835) (lf 2617548835)) (lf 105015911276699) (lf 48934106603545) (lf 1085498367919587504)) (node (node (lf 89464347826477860678565896) (lf 123158187999296) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 7084410014100092207262) (lf 69825498701855) (lf 140203706269886)))) (node (node (node (node (lf 17716936713) (lf 3211529) (lf 17716936713) (lf 17716936713)) (node (lf 96218878664867) (lf 119861129461846) (lf 96218878664867) (lf 96218878664867)) (lf 869299194305118384) (lf 122610245099679)) (node (node (lf 100615582834835) (lf 3522869) (lf 100615582834835) (lf 100615582834835)) (lf 132503030849705) (lf 5436448837) (lf 128108608643239)) (node (node (lf 10805813397) (lf 3375461) (lf 10805813397) (lf 10805813397)) (lf 855784546461073558) (lf 14698569923) (lf 69826438324327)) (node (node (lf 29140078338083) (lf 117659019165736) (lf 29140078338083) (lf 29140078338083)) (lf 103916399665325) (lf 104576584825608357357895706) (lf 1859795))) (node (node (node (lf 1543675923) (lf 3178773) (lf 1543675923) (lf 1543675923)) (node (lf 3288703013) (lf 131956831289446) (lf 3288703013) (lf 3288703013)) (lf 14161600707) (lf 106390194929471084095537232)) (node (node (lf 84628054252200188107210772) (lf 3408193) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3691405347) (lf 5436465223) (lf 16175145191)) (node (node (lf 12819112095) (lf 3506539) (lf 12819112095) (lf 12819112095)) (lf 106115288719529) (lf 972894631594852500) (lf 131407411994799)) (node (node (lf 25841275035683) (lf 128654940913716) (lf 25841275035683) (lf 25841275035683)) (lf 35738356244511) (lf 1810525) (lf 1769656))) (node (node (node (lf 7748434236364146507923) (lf 3440927) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1433647) (lf 56630687948871) (lf 1859683)) (node (node (lf 7969822190145161576596) (lf 3244363) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 93091568025198314593337380) (lf 16040714443) (lf 130307900334251)) (node (node (lf 10625612834976808796184) (lf 3252619) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 34638710399003) (lf 119311441649815) (lf 111225898279995991730552880)) (node (node (lf 127005875314855) (lf 116560715481146) (lf 127005875314855) (lf 127005875314855)) (lf 106115691372719) (lf 14832804045) (lf 69826438225983))) (node (node (node (lf 810733705035423890) (lf 3457321) (lf 810733705035423890) (lf 810733705035423890)) (lf 12819226795) (lf 12175328513094859710530) (lf 7315431461)) (node (node (lf 837756402579759250) (lf 3473751) (lf 837756402579759250) (lf 837756402579759250)) (lf 30239992635415) (lf 5839167571) (lf 132507057873101)) (node (node (lf 3422871587) (lf 105563317338136) (lf 3422871587) (lf 3422871587)) (lf 855787295844155546) (lf 14564384981) (lf 974965)) (node (node (lf 128104447402121) (lf 139650862661696) (lf 128104447402121) (lf 128104447402121)) (lf 9371810785588483047582) (lf 69825364451407) (lf 70926084087873)))) (node (node (node (node (lf 1376393) (lf 3195149) (lf 1376393) (lf 1376393)) (node (lf 129204227498147) (lf 131955757547606) (lf 129204227498147) (lf 129204227498147)) (lf 869298094524989600) (lf 140202699579551)) (node (node (lf 118209782161559) (lf 3473719) (lf 118209782161559) (lf 118209782161559)) (lf 132504104607917) (lf 13758980293) (lf 131407143526599)) (node (node (lf 14832345237) (lf 3506533) (lf 14832345237) (lf 14832345237)) (lf 31339772813337) (lf 46734814781461) (lf 69826438291503)) (node (node (lf 3557105701) (lf 128654135607336) (lf 3557105701) (lf 3557105701)) (lf 12685107357) (lf 122610379350171) (lf 958549))) (node (node (node (lf 5570224147) (lf 3211543) (lf 5570224147) (lf 5570224147)) (node (lf 90673421238059478307651620) (lf 139654083887216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 8338874188302428700867) (lf 106390194929469984315408416)) (node (node (lf 101715094462613) (lf 3522881) (lf 101715094462613) (lf 101715094462613)) (lf 12282405043) (lf 6375989323) (lf 131957033582760)) (node (node (lf 14966579355) (lf 3375473) (lf 14966579355) (lf 14966579355)) (lf 12416639145) (lf 48934106488855) (lf 140203773452463)) (node (node (lf 56628003282983) (lf 105565330604086) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956087) (lf 51133398294557) (lf 8523833435))) (node (node (node (lf 46732801122323) (lf 3277089) (lf 46732801122323) (lf 46732801122323)) (lf 7449485359) (lf 127007486173379) (lf 811043)) (node (node (lf 1269787) (lf 3211601) (lf 1269787) (lf 1269787)) (lf 93091568025198314593222676) (lf 8781650092566125297862) (lf 1071986469458493610)) (node (node (lf 106113677893785) (lf 3416479) (lf 106113677893785) (lf 106113677893785)) (lf 94905178124558541550665754) (lf 122609976533143) (lf 132507192107185)) (node (node (lf 127005875364007) (lf 126456320278586) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117023) (lf 53332690034775) (lf 115457138711704186097745982))) (node (node (node (lf 1237015) (lf 3244331) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 129207314784459) (lf 13134604255219157598244)) (node (node (lf 2214830107) (lf 3391835) (lf 2214830107) (lf 2214830107)) (lf 93696104730989123407757334) (lf 6107619411) (lf 16175177933)) (node (node (lf 11208532131) (lf 119856968712216) (lf 11208532131) (lf 11208532131)) (lf 35738222026805) (lf 15101272277) (lf 958515)) (node (node (lf 6789194545579406164104) (lf 1835104) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356260897) (lf 105784551419033653416149022) (lf 3219847)))) (node (node (node (node (lf 1679533) (lf 3326221) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 128657491050586) (lf 129205167055019) (lf 129205167055019)) (lf 6644342851) (lf 9371954918371161129118)) (node (node (lf 819742003801809042) (lf 3391803) (lf 819742003801809042) (lf 819742003801809042)) (lf 1080969475564880044) (lf 14832771277) (lf 1044962122311188646)) (node (node (lf 2080595991) (lf 3424615) (lf 2080595991) (lf 2080595991)) (lf 35737953542185) (lf 102762974726248130400632852) (lf 132507192090799)) (node (node (lf 99517145063587) (lf 102266661453876) (lf 99517145063587) (lf 99517145063587)) (lf 12953559213) (lf 122610245066907) (lf 8523800663))) (node (node (node (lf 10403094675) (lf 3424537) (lf 10403094675) (lf 10403094675)) (lf 15906218155) (lf 5704884293) (lf 123710025113761)) (node (node (lf 119309428007063) (lf 3178821) (lf 119309428007063) (lf 119309428007063)) (lf 12550856883) (lf 7449862223) (lf 61030076801067)) (node (node (lf 8191210140627843104918) (lf 3482023) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12416622761) (lf 103366625961301253300994070) (lf 9372026984762365821102)) (node (node (lf 56628540203047) (lf 119858981978166) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705583) (lf 121510733455565) (lf 8255135803))) (node (node (node (lf 10182981046451145187346) (lf 3195173) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 7449468967) (lf 126457663250626) (lf 15772475619)) (node (node (lf 50031738740763) (lf 3391829) (lf 50031738740763) (lf 50031738740763)) (lf 103915996881045) (lf 1513262256791076940) (lf 7584194667)) (node (node (lf 1008894837821505688) (lf 3441023) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 103916399648939) (lf 999917878962077846) (lf 132507057856689)) (node (node (lf 1384489) (lf 1572928) (lf 1384489) (lf 1384489)) (lf 140200551866543) (lf 53332690001999) (lf 17114710238))) (node (node (node (lf 47830836387863) (lf 3457325) (lf 47830836387863) (lf 47830836387863)) (lf 62125695688745) (lf 129207314768067) (lf 61029942616103)) (node (node (lf 6241394717) (lf 3342687) (lf 6241394717) (lf 6241394717)) (lf 105015642841255) (lf 6107586579) (lf 62129856929895)) (node (node (lf 12013854883) (lf 131951596797976) (lf 12013854883) (lf 12013854883)) (lf 33539064504349) (lf 1794139) (lf 974899)) (node (node (lf 8560118009301034123400) (lf 2080894) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 96718788228421268019740704) (lf 123710025195679) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p1825502 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb4a604c1b90d11301e0dc878d180b1a24400c8011289300e3f583b716c630061788bff92be22564a8889497fb257c48fc951123d2fee32f86d297f3032c2be4bf791e2242c44c40c7818e02fc0274bf5800e00243344bf391d6255c4a24bf1832e0b325f6c7a717d92fbe3cd8bb297db02042a0480b91ba1e9c040880b11d215025f5cbe105a12fa6144874c97cf0dd41674be58b5e1f0a5f1c4ef0a392f865af888497bf1c043e84bdd8a2203ba5b3c7ed16cd2d4632986df0e021fa45a8867297b72d1c3394bd98dfa1f7a5ebc33706152f561ba87c897a713bc28f4bd183aa1a8a5e7c1d50d3d2f362de87c69797120c2d648b78cd21e52404c809116d2f263878686978f0ab41794bc5865a0adc1704bc38e1e1a225e0c6530dc610fc3384bbf8d5e1eb253cc7bd055a1e323fac9550fe91fde3fb843d14f1208e4118022977b020417a4bbb854a0bca5dcc147076a0ffa5dbc37707f9205640a8018976b17543244bb389de2b9e02d851e8fe72b9c33847f18fe61fc25d8c05b05a12ebe10182070b1a162c5d6c0db01c211ac2328a5297571dec3b78197174e2b5c3394ba98fd60ec43eb4ba78efe1dbc5d2c05b032e0c8c16948cb92a6232a5d1c5030b4d2c2e5d08aef0dee2c2a5d0c7c70f8a17445a24047808e027a5cfc1cf03fd2bbe1d08aee973b1c940e9869c96f3116c5bc4b9b894e2e662e68020972f142c22c8b950d3615843928723013a00aa5cac00b08b21a6c34f872503b12e4e4fb8b918ae627ca5c7c9fd0d5a262a5c6c7250ed52e2e3538a1297132e1437c86f7124e00845c3c3a10f8d2e163e187c5073e249a538c9f90d52262a493c5c714e1160e405892712861b042c1878c97070f4c3f14b81873a0b8a595c113094e2caa5bfc28f0ed52df63db8b6296f7071c1854b798e461a6a5bbc1d506152dd622486a296e70ef459f4b718c9e06b434e4b6f86821eb25b6c65f0d352dae2ba87b096d31c6c3ef4b678bc22d8a5b2c95b121d2d8e3d083b70fa92d86563853c91db25444764b5f92b623a25aec3410f5d2d6e1a087b096b315d43d74b579572243a5aac3a507462d5241ac83512a6214a598c4b116612d5637b802096a70ae41c382e0905723fc3ffc0230ffe20aa5a8cb470fa12cb62848b2c969f0c443d748df91be255c4814b4d884e117a38ac79d0e2a1f425a5c0ed06e52d261ce87c690e32024438486d92a221b25a3cad3121d2d1637b8b2a96871c1433dc6510d0d19d633a87730cf52c5e1e38b169683073c34e4b3f8bc21e7c3ea4b3d89a61daa59dc61516731cd43ef4b3795a62402579c7e115e61f8a59ac27300552cce44388ae966312cc3e848a5914a0e12597c33d0f5d221e4ab8886965b17e42ad491192ae2442595c6f900412106485884096532244593c95b115921164a98844964b1f5425f87d2964716bc590c3750f8d211e4aa8846963f0afc1c6836c963b11fc2d54b1b873a0c9c2084b1987260db258bc2bf061121be15b832d06112016402886e962b1e34589c88512b6250a588c6030fc52c3e3598adc961b1c843f04b0b8b9e1f0a584cad311092c1e19687ae960b15bc3d54b038d662bfa580ca4f11092bfe19f87ac9003200448e4afd8ae6180c325855b0abe1314285845e95f717542ad4af9856e0c9c1844af7866e1eb257ac809111d2bce30b8af18e5200aa577c39f00412bb615b83290615201e40388e495d715bc3d74ae988921572573c52115cb245449f88e295c70b4c570c8e515bf242c4464add86861eb256dc95711bd2b6619f87b095af2a0c4454ad58ae61eaa569c95b12b12b463068560959f15dc3d54865929e219216bc3330f590b36166877705ad2276405889c959b0ccc3d74acb889e14f425f8686959314f43ed8ac791da25444af4ac5867a1eb2462c825129e23122f4c7a309ee17a4227853c95870adc196830a95831abc3d54abf873a1f1243cc93510f12af6152831503720b4c3458abb910a2ae64ad891a956f19443394ab58af61eba559c7bb09e21e3254ec49915392ac6280856f0ab5200e152895912be202c4018885115a225416883fd01560bca128c25104112abe2698aa2955b1cdc269802a9557088436d4aa98ca61b7c3614aa783921acc34f4aa592b6249a551c27700552a8618986a70f021de414481b9032e1a2454fc1e11236256c4344a9d89361f0a54dc79306c2169a54cc21106dd2a5e1f083df00552a5611f87c49527198c3ca4a918e4e1f7a544c087010a2a22547c2f10d122a3644b8a8b927e2482544c1bd037e291e5238004950f0f8430b87e6950b03b42d34a83900a2452540c08105e529fe0dc82f094ef29dc4744a7d8c2618440154a7b8cbe1e5253cc7f5000929de40588dc94a300140cc8a5094eb1444539c50f001929c62e2802094df0e5c5264a6d872e0e540104a6b858a0b1c0064a698daa1b6c125849b0041299e52687c494cb03a45264a638312061a530c4770041297e3998a5d8e6200aa411c823102f00643fb881694b71bfc3444a598fe6015c3f8c7f10009295e332847f0db12956333800c94a70014528c0190fe2254c40a4a4f92b62242526c6f50de6008251ec7911479292e3d083bd0fa5292623c8436948f008c3fa89551045291641180229487142c520c50d001928fe04b855c947b073c34f4a3b833e0b9251cc06b0a5d) (ReplayFast.packedGroup 6 0x1da43768bf3075231dc292853505e2224c4ab8945151e31ac5a28119174227c2547c797156627d253cc659151d0b6629282d90d6a1eb4400c33f13450b66589802b0c2e2da46468bf302720b64285845f0abe15d43ef86fd15620f941eb8a97075229c440089cf13c2281c4dd8973131a0c9415687a503722a3a400cc8d162600ac30b87df16d229c45f984ed0dfa1e5c4fc89fb139a262c4dc87a50372301453c42d98c2e1f7c37e813915622da41f283d716262a5c1d48c77191a311c2ad85610aea112422f84310f2a0a8c64c87c505b21eb435286b517e627e463189851322265c4c687a50f2e1a1c4008ab298c732744ef89b9064a318a64ec96b12de0c646314c998dfa1d4c3d68311067e2fcc538898b137227e4631c7a50372318c3434c779626183428487e30fbe2da4394802b026a04e42d385ad0ac2171464c4525991a2c4c16585250c1a14243f187df152e1ca401583e50272311a292cc8d18ee1492646cb130e42312c56086af0fc2185c644c54b166a1a8263bcb130dda1c6c3e287e1152e3232292cb130a4a15bc63b8c9e8a4b2c4c2928c7798ee31f6394888f87be1f82292c799193e14942ba86b50f5a0c441a18337111d2c4e30a8a90911f27c45f98c8b13f227344fa89df137225c427883770f4a016c5898c7c851f0a3c394876a8a4b327c29287c50dba223c3908c4b0d5e1f842a587ad0d361a84331827305f60762447c79914e2327465087e31522223c0158a7107ae0f946444c9d8e5232743f04ca18c2e18540154c9f8a4a1f1436e8ac10f561a9435a87530fbe1f8430a8617005632763cc83d507c6322c644cc89139a2bf61bb89de8a4b323439487270e36149457e860d0a1217143f1802b026a04e42d68561193310b42414afd8a4a046464687270e521c8464c801f0056185c3f1812f02722bf455885d29933149408c8c8d0e521c9c16583a71932326e30b802a99331c9c3948c978fc632461eb802a8a4b32343938729111e14d43e187530f5a1eac18885750a4932061f287e2911f0a9c1528c808a4b223c2924b1396260b42646c7df0fc2180c30a8617190a32343d687ab0aea324419b83e7192b09a4649c7670ed61bdc2724c918596323c1a44c8d8fc21f7c30a8617190a180c35286af0d6a321c6468c8f87c600aa646c37507ce09a43b486dd0f323224645c2a7054a26d2644c98b19120c7c18a89b6991331e44fc4c6f8a0231ba643c75d09ca127c3e14c8587aa00aa641c49f0ed132066408c7780562a5c63b4c81936a31fe01583e518ef185c3f1488f8ac61f0c37b879b06ea1ca4393871b172625c45a2805b02160b4463b888f13ea22e427885b111ce147a292c52513e21f0c3a987ab0ade27ca63cc19718f22d9263dc1390ac1311e623856098db00240058c448a4b1c8438d8bf318da1ca439386fd0a4a2824503802b0f461f0c08d86dd0ea61bdc5a287ab01ea0e5c0858563139e0a9c3de8c77140613dc63d4c7794fa298e2d385a90866120a292c7210e362fcc393852514c61f0a5f9c6510ca628b2531cc730dee140c2988c75168a245608585aa8a4b1bf4390871b0e4e31b43e18c7718e61d4c39485250a6214cc3c787930a0a141c48a89f892431e9c53c8bf317d924563d685770af2158c12586dd168a0e5c11389f50f4631f43d18949128a24fc4ab8915124223ac63f8689035a00345318ab698ff29c44b889f7066e175c5f689b898f71e344a48945127e255c49688eb0d821b0c2f48465040631fa292c7210e361c9c63687c318ee1bdc3a986dd06ea2d141cb8c7b0f4614943d54c7f840a208a410c9531041149621c82cb13ea149463e8949127e2454338844314e21eb4004800b08560cdc6224c7d93f627343dd82a70f1931ee21c82cb13ae1eac3d682a70a4a0c442218009001610ac3ca82c9066e265453881970ce231e656b82ce98ef31cc37b84ed09ee14c45a28c75021616ac4fa4c758852120a639c115168931c63c68bf30a7931b63cc87c30f8e2d544d14c6b8f861f1c6358c6d168a140408a8c6f8ade14b2636cb55134d31ae5aa89a498d3008c0448827126a20ea633c2a7059d319628e8ae50ced31263d18c4898c72a341784c61854a2a0262fc2890ea13176353867091c325444704c5b857e1e52489c951122531661a0857c907f254441f4c57912a0bca44dc8b9113531563da87d28da31b441b94c53809603ba628c72b0fbd313e022836c989b065c1694c4b8e421f7a624c53d0d0e2a2c4774c4788be00240058431188b0b243ca4c4387260f9a620cc3b116530fe353879d16862ff43ea4c3d97fa1f4261dc93f127930e615e879495bf14042ac48e591ca2b7c1684c3787621f4a61ac6df185d30ce040831b17da0edc5fb82f28a27001c005851298630dd43e24c2f8ca619ca616c2f315120bc2412c82500452f2e59b86329213242c4844a57801203b45e543698f2611fc52b83690b5930a60a68bed185218ca615c333082930a65af890092b32564613c95b126d309615c836c98470ce40694c218dfe19643434ae980ee2ba260fc6b70f55307615282ce98371b743e24c1987521f8260ac0511829305e1d4874d0dfa1f8260ac4390a5d304e5fa879496cb1e640cb8ab691232d944484c118aea2d725efc7b517bd303e36e8670918b23140114c0d8ad605343194c0b80b6)) (q (ReplayFast.packedGroup 6 0x23e44038af50b1a162c5e9894718ce036c245805b06fa34d60a78d338ffa215a698c5b109e20a9c56d8887117222ec28e8bd3128e16342c586510caa195c329843f00ba016c02b80df1a5e14f45af89010c5e18cc256814f08de233442b4d2f896a23262298005800a23225f2c6dd17c934b61538adb110e22ec1698c670caa195c02e805706fa1fc440a8d2b8b7234a621f851c9a4f26ac692c9a90bae269a691ca051406175c5004d2186fa294a598c4f10b6218bc3198b311036215c0a780f701f6163428f88e111f1347e1d8894716121f5268ecd1b194d251e1bb89469a371ee43db89d29a331ee46534d159a2a345c50d85eb1421345e2ed85e1141d34565158a190bae288a67cc2ad05e1329e6538cf88427084c36b4d138a5e109c2ae4a69844229a2688c4dd09b6208a2a2c0810a89341e68389809a1f04c40af4d0d84e209d40c34d0b83a61a8a684c029099a1b6c48582229a0f25b467b896a9a0b131c2744bc38cb21e745e14d0399f2329c67b879d138534061d883bd136d329e3ea8cf7194d33fe67b89c717be271267ec6ff0d8133ee09b80ee99f3272c5b189b499ef1e841de87d498f30094310461d8cce0aec3ca46198c3a009c30c4c658a0a19943ca4b97827602825cac7830f0a15045a1cbf705e92c7e330869a92b70aec3ca817b05c1255e17182e9057606924aac955130a0c6c4b34955864a0c644b5495392ee02044df49518a5e045c295494f81360c224a5c007057a252a4a6c969067226724a5c06712930b9417182470349251e1538945863e250e0cb82ce927f0eac18c83fa926b11fc21b490b8da608fc36d48fb8f4a23ea47ec14d064a100247dc2ad07560c640dc82f116520fea0f2c31903720794007856917d923de0ca8ab691eb1aa463248f18cc22e5a46cc661172923563538b4291570f1c58f423984ca08e200cc8ab003100164558004902722ac409402391fa008a3fdc8fd0ff5234647e88d8918f23f4463483d91fa20f240dc93510351ff649a87fc919b24d446847f9929e1fe241cc94f107120c64a788309023253c40848bd92aa233243ac95510e9217e4aa885e90e7254c439485992a22162212c951084922ee4ab89449173255c47b489f92ae227a428c95b10a1228e4ad88f4905322e44144129917204a2440c8b91145210e45c8842909b242c426403b921600ea43fc90b11f521f648588f0846f24fc11b4175927e05d23c6c94d0f19216e4a5878c90b3251c3c6485192861e32427c9490f19130646a84c0884b22ec212484d917a1092131c88104c508de43f8236905b21f411b417590b205d2414c85b02e904a64288128904f2134094481f909e04a201dc82d0075008e41480229037209c0114019903e006240cc81900311ff640d8018800b1ff400247fb8ff600123fcc7f900092aae3338aaa985b1e946164baf8f7a2eba5a8c7b516a12af63d28abc90070c5c4014c338f4e30ca601c7a1180531963cc8c7898271e5c6324acb8f462b2a025c04b1825295e2888a5696871e745a14ba98f722ea25b9c7b916e532c63538cb0993f0b0464f4b1985722c625b2c6a916c92e763318b9c97831e5c5e04a4b8f72292a553c663154d332e11d8cca96a70cf45a942518456094263ac49718e908e611c829e99eb053419083fc99e725643e94cf18dda1f12677c38d0de31bc420b4ced89aa131c3b54ceb8ece13243b64ce98a121562496c93f1259339e08985d291132544444492992ae24a2672c1070821338e086836c965704dc1b646f18f8a2cac3e346ef8dde1bc40104ce184320daa66fc45b09ad2086410802299bb08fc1124cdb84c2097c1784cd98bce1f5240ec01911fa207266bc5eb09ee14f266ac7870ce124f63b384a10ed5241e49e893f120d334e08980208feb1fd4002425584aa094c178478b8f162fb2460c955118133461c687c4999f1b7c5044ccd807e04240394ccb82f206a2664c17f02fa0daa663c9590e9933163828a0699871a7c0d682f499831e940de865d0d1132fe38787d0997b08841b54387870e1042627c2c7189d32ee2848794984f04ac083815e9237309c48d41eb83d6105265cc47b086d32de27b8a0294d30dcc1b5810b14d132d601188211019304e0268c12996719cc33a8655088132c6328879d0e0a1a22657c1cf060d32b63568be899570ab41de83569953292c3e98ca7876226da652cca50f421e9c50c4ca5937a1e7c4e44ca394621e7c5094c9f83aa0c3a64ec01d00361bea64cc5030b821f1c5d18b278b4a092c0858a9d00410fae2d785c10c66175c4d443e987d600941f448e9863605345f683fd164e23a25e7c663179d32364c98a291456275414483b107f5321e2e885cf00412e662e58b9898ef177c31a84af0a7931ae00e801f074d318e09e83ec988f15945f14c4385ca0b84602c11500e12c4e1ce8c4295e70c64559c2ad151f0eac17845258d6a2bfa16ccb1315e62c4c16c872904d21f7c3018c930d6a32344fc82d907c614943d289b88a4b0b641f189b916262a5c4e68b13191a149463b83a905b21ca413483d50fbe180c6498c870ed21bb45f982ad131606e454789eb135e287c5a283190f7e0e941788ba1112628244ab879709e225164a2878c951f0b641ea8a8f06220c6418e87af0aea25ba547c1b9191a0b6413487290fbe180c5898c93190e) (ReplayFast.packedGroup 6 0x257c47688590a820a8c03b83088a7f1f445ef870f13621abc4d643eb89ee1e2432a86570ca626bc69489a107622cfc4af895d12c2258c476889f117230ec484853d0a7e16bc1f58c870b1618bc2c6814b0452122c417c0e114a514fe3e387c306ea1b74376835706aa26c406f80e1195a1fe425e825b1049098e27b8d3b054e098c4cd82d5117625743ea83b1131234a44cb8b0b17be266216ac2a70a2a195432b8653132e34a44c483b106ee2cfc4af895d12ca222444f880906ae33d406d80e112ce1fc42bc882f0f5e017c18882d084c734ec29f8831054e13dc16a885110b622ec42c8c711202221443e887f11262574450862f0c66251c2a0858d0b161f54257848b028204744f780db01c210846aa8baf06aa0dd41be841108262054188833304f620843f889c919b606bc13142d589ee193c32982d50ba234bc3ea8d55146a321c4a38a4d110a1f14451823d0b16118c36c4d2f8cae195432884f712be257447688b90a7a16342c580e11a5d20c615384f70a2a350c428885b1176243c442887d12ba15043ea88309a8716bc16a4d21864601ec6908c6685ab194c16a8d55146a251c18f8377110e1f0c45786ed07f60a2451b42d58cae19540cb82a709ee2cfc4af895d111223b444f85410f8e0dd416a8c6706ae00bc18a832301be1fd441b8088918b15e46a048579a5225f229fc197054e13dc28a8d3b118a214442d88bb109e31c44878901110a21f443f895d128e150442b89ef1062251c0cb82a709ee16342c58633069e0b5463380ab06220c5429f4831928e27bc0cb82a709ee16bc2da85b31a86272418a8bed010a319c169805f06fa20c440c4d4386661eb43528d370ce5215e09283bf0fa212f440d88211066215c6a8858d0c66036c6a14d51854e16d42d9881506fa0b54633802f0646017a462c6570caa065c15384f70a2a34ec4628887117235442c680db01c20d3c16a8c670646355e02f87f1105d355651a8d2913dd35462d789470ca6065c6a787c706ea319c18883230f5e15e44b74d4f9a5227ea6a1c34f029e0c8c63348c589ee23ac2a0853d1a7604944ae86550ca227fc229c3bf0fa212f446284529a631abc5124d299a9617442e78d23949a2bbc3e2435386a60ea46a18d231399349e45c858d19ce162a691cd311a46349c69487bf0f7a353c4c84d299a4e35444f982a7075213bc4fb85d71322065c6944d319a621efc3de89911352353e50f87df16d209dc39587311442287401583d707ca27946aa89be9a6334c42b18d51131a28145018a01134a15a427b82a70fbe25cc3d78d4f068a21444f08885128d35466a889f29aab0ddc6a9c28911f535462b289f69a6334c44f84d4f8ca2194c503872b141134c64f983a909de34c44c889a9032e0a9c694c7df1aa221443c6890f11ba22144a38d4f13ca14741e9843d137e0c5469481b111360bc26a8c6510ca628743958a1e9a6327dc4d18d311315353e2d787c30f8e1b741ba86790a360b526a1cd431399353615388ba9a87345469d8d43141a26345028a03140226943ea8d1f09ee0a9c4af895d13c223b442c88b90ca2195432b86531412352c2d7858d0b1603846978d4d0a79350e68a89f31a7627d46a785651326350c4d54d4f89de35444d9898313561f542d8895f12ba258c47088ed1172242428e8bd30a7a15042c58633087e10f407d802f1a9d35466a887d5145634c44cd4d51854e13bc4af895d11c223b442c88b90a7a27dc2d8858b096a23221a9c7e306a535264518aa5175e1b0a1a9c3531399339e29e85411a92047c45d80e305521fe44244835823a00d407b80e286a720d41a94855941a1e7c500483593e61e7c4ff453f81b6037c47589030c5e18cc0a0848b095a053c41a885310aa14fc20884151196208440b842106ea09ec2378205046f1b9411b4b3186721eb21a9cd3b1a2a339c4d989a5130626ac4d489a70b6213c42b28b3115b622e428e858d0b1610fc21e80df01b603846a7853d10fa258c3ea87d1077e0d4c25c8a451176195c3fa4d4f922212d46a488bb05661fe469788cf10321aa423786e511ed352632886571a5d2cc64d289ab134e159427885b111d6240c4ae85410c661f5467b811d077e0ec44ce8b311a92268269dc7b90f7e288a673c2a71a2a34ec506898d140a280468f89e119ce35362b185691a8225ca673ca0309ee339c45c88bb0ca2195432b86531412352c2d7858d0b16037c07087f51a5e14f443e89630faa1f441df84b91489352e3e187c707422932673ca0309ee23ac4ae853d0a8233dc224807719ce26ea41cc839104934ee4fa8d3b1315352619980a91a8f15f43d74d458582076a69dcd151a76158c6a18a191422347c2b589e31a8225d26a1c5630ace15944bc8a2b1a3e279c6a0c3450f5d34fe67b8d3d9176257269dcd1513e634c44fb4ce786660c243c8879305820b0c0068d3915de1f1c67384109a732a7421b84a509461f0a69bc6dd0f8534a615382d318ce017402b837506fa1fe43e388190b5e34a2698c4f1054e16c469888eb120614f42a0862f0c6612bc08e8d37062a0c7c19188350b1a23e447088c910b120d608e80db01c2053c41a80889a6f12bc0cb84f11a6e195432b88c911ba239c4518af50b1a162c63380db01c2122c69048c98cae19543288bd300ae232269bc19709e20a9c42c885b0f1a))) (q (q (ReplayFast.packedGroup 6 0xa9c1bf8b5180ba0b421a9c05f06960d4c3dc8b5086b3211c43a820b06b200c40724d1d8dce13743a54d07832e19d264cc19718cd0d4e02f834b06a62d4648a8a0c86a732644c68b510bc228041a9831106461ebc2ba897286a72d442ea85e11402142459389270b8e171468388b11276257c1a986dd049629345a282451412282c38087d3149632b41d489bb13c2344e199840e86a71f141ba8aef048627841d883fb19ea1f4c14489730dfa282c2ba876906a61562593c7c70f862c9c2d34d07832e244c4448c67128e0dd44f087c50f8e2e2436e85c7141629343568c2f14112d460cb8d1f13c22e2450586ad16a2282467dcd4b0b8a171c6914c99869624562e087c70f86092c2818c99122a04540108a9d0b5600fc67d49158496140c2e08531094a110c01084291229017e02f89a2991b1c6434d405f80be27da42bc88112c908de0cb8237054e0b4c4a3805b13ce21e44bc423786220c8c3d7857512f105d651287051451017e02f81751a7608dc5118a0d0b6213c44cd82a7032e30544c085750f561ebc1888339068a27244f783ab128e0ddc442888710a222bc32883fb14620a243578a36846f017c0ba8d3b10ae08da573c5bb0b72205a28bc2d30f0e145c33b48579a76215c35e89f51a761f541d882a7069627c427885b1032e2b9c2ba8971182b0c8c5714ae78f5e0c4457182631a0e0d1468e4ae380b62b8c41948578d7a215c4fa493389e613d43f848798aea350242bcd1f10ae0c4419187af0aea25c242bc19712ba0a9c42b895d0f0e21e42b18d2d13e121e64af8889054e0b4c3d789f100b6277c1a2897090af22ec375c4f113e108de4c885db131a16c427882a7046e262437588dd11462b4c428858d0b161f543e880e101be108c1df84b9104a195c3fc46eb8dd61ebc1a28967106715ac57346eb8ac615d428f805b12cd08de2ed82a70a6a0ec41bb87d512be25744b2889510b2227c45c880906ae0d542c58cf501c2037c0b9842312ce1fd42ba88370f5e022c188833905e6261202fc1751a76017c50d89ab054e264c515834b0ade1ebc5828311046e289c69489e70762251c1bb8d1f110a221c44e8ad3115e0d5c1aa87d3191a161410086fd0dda214432786d4846f1a94188856f054e264c0cb8a2b0a02194c60a8893115e257411b89e70666270467b83bd05e61b8e2ea8077156108de515834b07620ddc3e98c8d0e1e34c202fc05f134508be27f87f880bf27fc0ba8237045e017a2b8c7c50f8e174452642558dd60064499422f845e0a9c2ea85db143e15bc3d78ab11a520c4403b89e50762251c1bb8885110e293c45782f319ea26fc19c8976845f34ec68f885680bf08dc15389ff0a2a05d469d8991132e176c694898907620ddc3ea895f12ba25944448895113e20241ab835519ea036c07089670ae2259c1bb82a70f5e0c4419c83fb18ce0b444c2822f04aa064402f820b10f220ca11bc98b13fe05d411b86bd8bb627d211bc2370d4a2c1211bc19716a235f44ae8d3b1a3e1f4438787130faa0efc1e081970ca61ae42808d131116221454188a30ce619dc37186e50d7a10e42b7852b0b5e08dc2c780db1045344e6bf8d3b0fa21bf4153850105a601442b78c6f0a5e1ebc2e885cf190e110c2138d1315be04ec30f84c71a5e2b045a28769052e27a26becd7d1aff0c445754d7d832e194c15385010ade305648888870cee30541694d7b812e156a6bcc4fd117535de0db81b3148d136626c876c9aeb0a241fd4d73812e0c2247ec28911f935c60dc8bc29adf277c19989b89adb24243174d6b8f8635a63e28a9d1acd09f63ea827d0762278a11bc7d5046e0ec44f24d678232174a6b2c9f70aca27c26b1cac70fa1358659f8cf51abf20244b24d5d85120c7c1fd4d5b868a1eca6acc3bd05e5355632c870f117635464ae87d09a87134c22e4d2f99fe0ccc4f64d2197da271a42bcd4f13bd0d4e26284e482eb18641a5817506a50fae1e083bf10450b5632988ba82eb34540ba89f284fb33dc3e88bdf137a1c3c50b8333177e284a0bac17513e908de67b87d117be26fc3878a2106662efc50e417582ea268c2b184f71a760a9c11b856907d6266c16a88bb12ba1f5413e83b104c50fae4ff82a71a76347c131827d12be21641f589de84fb34ec1a58d1d118a341a131c7af06660ce44b74237854e28ac4c98d1f13ce34a45138653117625743e88bdf0e1e28a45608a2482eb34ec4fb826302ea268a0d7c19506f20a0c101823682eb0ea427b82a704fa214442d88bb109e31c44878901110a21f443f895d0a821f544cd8197128e355442b85af190e162c319858d175e08a4234842108ca047406d80e1102e20643fc8a45035e05d242bc94713de065c462898106462fb463389c906ea0ccc3e587ad0dba1a94339427d84fa0b544cd427d8ca6195c32a82a70752215c6aa8947063e0ddc4428887113a22bc1ab835507f6038413e82830ff221dc1054857832e195c32a83a909ee0d2c68f8b3f12be34bc44488ed0b6a16cc2a08d2107d60fa44b788318af214fe19c87ae87d7194c462885684c713dc69d82631366260c1f5853f167e257c4b1896511da216448488090a820a8c1568077133a0c241888333129a268403f814d0c6a31dc1fe83ff06f209f441086330922041440a453f877a0ec44ce89a1066634a43d689af0a7e) (ReplayFast.packedGroup 6 0x257c4898889112a37a42bd8577186a25f45d28a089bd337741538de9186a37ae56689c5142a14640cb831505a6014402d8ddf141137a66f48c35832e30d26f4cacd054e27141de831505e61ebc040834512f9379e5ef89fa9bcb15dc3d74ddd9a9617346ee4de3832e0a9c1be837f05a6205c02b8dd102a23786541884e877f1ee41df870d0fa5377e2e485010a5937766a58a671bb70e7c5cc4dd989e20a9c02b80e10075375e2e487c69bab196445d4dd38032236a52cca591029374621f86e71a0d373e3dc83b11b9a357c3ea4dcd86ee35d26e5c94713c137264a389e49b430b046d040ab91da238469880ab17a5371e192814d07fd37160dc8cf89b871ba43a641b38cba06cc34444978852125c22148c19182205c0ca8cb29b370ec46cd41038296040c3194dc18a0617042964dbf86462ec26cacd95140536f628085031a2936761908d9c9b7713bc29e4c23812e15d46114db9914624026dbc3b11abb0ddc6ae4db58ca221626d4c3b10fa936966d285a49a6714441618794829f16d46d4411d8c6618bc08e814f09ba34ca626c051189936ce1d88db186ee33d26d7c4d10c3d36b61608dab8cce1e526d4c0db0b192dd60d68b749b4f367c2d54da5826e16aa6d1c635092218ca6d0c1d1060d367e084803f00dd082e43a820a9b3b0a9c68943c187820efc5224d59855a35626cdc14d07f9366608f803501c9365e01784fb0a8136564dd89731b1e28026c9cc6706fa062c5294d9189f600d42a04d8f8a1215d46bd4d8d89ea015c28f4d8b9516213a38ac5f316c21c5213ec82104fa291202fc05f1345361e32f86a291ff194c4d7485393621c144d647ff935e1c044d847f799d6139213ec81504fa1fd211bc15110a219dc15987f682a3195c32a87f4811b1784698405f80be0d2c0468151122a28120a8ca2b132615fc11b89e7128e048e18f837707621ee41538885111a221c44e8ad3100e22bc1ab83550fa61f541fe83fb0246096c25f80f70506208452287ff10a6205442388ff02a203942fb805b0ace13ec5e984930a4108de3dc82a7032e2e245c28cfb14521b7451386ad0ca619cc487891910a22bd427782371421360e57388331b0313cc27a87f49a6b06c4696c821148a20943fc881515ce09f257dc17d04450d4e449895d05e61f5403b8afa811b0d4c02f808d0f7227fa691c8110366003c0f1408d811a27fa689c3771af930562778a18907327bc1d589c88f9f23945e9468190a2243c33944538aea14fa21dc2c10586003212fc45b0055095e12b825f03c109f6279843b0a3902561798cdb1072022a046c2a70696262c046831f0646277c5c387cf04fa17542f0819717122e1452680950bce1464593890f0ca613b4428427d854e262c3e78323032e2e142f3890f16be2b4c3ea83c104fa1594277853d10a21a04229427d970e2e2452685190e0209f443c897e8f9f2e1c1918311170a1f3c2ea85e1032e179c4878ad30fa60ea452685190ca621442768d35164d1f3e3e8895f12262e140cb85e78dba2e1c69186730ca629344fd4519942a21e44be408d931602340cb8d2d0a3217542f087cf170a0a9c1a585e70f8e0dd46338885113a0d5c06b85a9153a2bba2f3c5af0dba2e1c5c4809500b63054169878711162a0c5c78672812b293449385c50dfa179c3808a150b8a249c526809512f914665c286dd0a32344c3e3837518ce222c5c48a831a9633fc16b86a50ce635fe32989fa9a272e1428c8b890f821f541d48b87124e29341228d1319fd146636e82a712be257448988890a320b4a696c98b011a065c1538d2d0baa17843e78d811afe22844588d830f8e0dd41ab80d70b4e14244f94d838dfa0d2c2e285c70bca0ddc5a28d83124d36061a586fd054e1f143e1837518d6171c63383a7110a221c121823d113a22bc1ab80d71b021bf46c189ed0e021c144f589e90cbe1b526c1ccf507f60a242f34d818ece1da435784e5098616b436b84ed17e62142696c98b032e36044c58d7f12be34b2229c65508a517965a28a4d0bc935fe489888918ce0dd41bb8d7f0f8d36063e2837518ce22145698d2d9b0a1f5233ac70513d1179e4bf8095142d17964f5870113d902364c586750baa179c2f285e11b0636043e98a4b07520efc6c382a7170a34b4442888d10822e145c38a4d011a2c9c276850910a220ee3298a14811b16bc3e08927048a103c2098d89028215ac02d8c15015e206c27a883b011934b61538c6705a60dd402d87c71a5a36261a2833312d5361e3e98d858762277a6c0c95f1112319c1ba87c50dba0ddc3e389131afe171c1be837f12c230ec69186730ca61b745c48a4d1b0228ca6c1c197131534d63e08d2d881e09144934b878b8e2e1a33ac98b054e1f444af895d12ca244c444880906fa34d41e08d2f032e319c16983750f8e1f1436e8d7f0a33348c33986750f0e1464696437d86fa064c6334d3593161f444af88891a6a32661ba8c989a6b262c3e8895f1a3e22241bf82a712261f1c3e285af1afe065c1698d2300b61b744b1890912be244c33a8519087e34d43194d818e9a1d2c13f8d109aff1b742e38a4d168a27ac4f68653032e1ab43394d7d80b633d46a0cb3305a1025628485750ab6156404a809101de16b4265842d090600345268667042e1b52698c4ef0a8134be1bb814707f9348e5c48b8e86ff)) (q (ReplayFast.packedGroup 6 0x10f42f942338ca214840c68bb50465063655b88f7031908ce6bb8a4503c208cc40b4bb5836e095c34440af8a822ed40574521832a06360c68a52846b13bc29081971ce610f416982cd0f120aac70d86730ff208d440c4e7383220aa41694e71810202ba70ac65f0e5e3852737c13301411d563aa86489cdb0e040cc82cc9cd701dc1874e6981be0ebc0944e67850606540f04e6586ee0a9c47a4e63813a0c3a71fc1db04ea38fa72fc4f71cbd39861e880a09cbf17ac2a04e5d829a02ba72dc7850fa139663db85eb0fa9395e27b85d70a8139562ea87e2811b1e7c04641fd8d6607f2729c269053d39463ce805e9c9f09cc0ed4e4d84ea076a724c3d30fc1097612e8e489c9705bc0b382ce9c93094c1fd4e47856213d445d4e458c0e1f7a5dac1411769390e1c982e69053159c5f641938702064c167420d90520e041064e41843e0dca71fc26d0da938f64498651117538ee11283709c731e9c1528313076a021c179418f8702063c1674b518f360e0c5a84bb786260eac5db4e378e02315271ac12d014d38ce35987b097671eec32c885a91cb016c2b388e51765202e278879b0ace2ecc2f5880a901b07643514441917e2034007805b08810f0e3d083c305e6049c3ea4e318a0614c2717c65118e138b61798e2b96020b42714c41d08d9389e0438540974b1ab45d24e2587ae1f8a711c6ff1c4319646034e1f84d60a72697c3af1a5d03f61ff80fd07f53876247849117c503fe70d83fd01fe03ec5e94e1b820a04045e94bd58dba2f5270cc28d04f1385e0e583cf0619385610f86d49c270edc1784c378f7230da708c51b05a5383e09e813706dd38363038a90926715cc597485d926621740cd4e0b8aea38261a387ae9c0f180c3ef4e05851224fa5f5c79b09de159c02d8beb17d9380e2b38c329c03065c356828915c222c41fd4dff8f6e300a6fec7a7150137ee06a80d1025a05826fcc8df0c6537de39587e085ff0bfc3514df5879a1f8a6f9c43f087a294a6f8c56509de2fb453b88329bdf13342d54ded82c6057431e812f0fc537ae09881609bd31fb42f08d18985f06646174de380d60b8a6f0c44d089e291a6ecc3a3074a00826e5c395072e372a6e6c89b0f19372e6438021094a1f0a6e4c9150b821f1c3e18395072e12940104dbf821a0dc264cc36d047a0dca646c25902da082262bcc2506e209bc66e4c4d8d5a194c3808671186b32b45d8c91112712e963cc86531bc230d2460c4df1182235a5a7c2f306b20ed44104ae1922622243398789059d25663f58ba912b232b2091c5c90f861f1c125812300421284322864d081a296e098815c8247044408a812294a30f741b5482b891a110235fcde10ce117ce0c88a508bcf197c6464591865a0c1a2c2c2d115c2147a2c1c133013d0efe330837d8cc600321acc2f304ba0bd20fec1cf066e07f21a6c05305560b4214bc65914b5098e2ae84d1169908de278858c84170a5c3b440038006262a0c5c80710b505ce1908bb082471724299864d0c8e131c24e84e6816b13bc4c6400380be2e941a685d5054e0d2c09180030af615dc2b980b502e6278c500897506ee0c7c1318b331b7d02d62de87c30f8e31ac12583a7021604442d486490986139a001c1230baa1ee4153834b0b0605cc5a7818b1116221444688871506228c56988af077e098c4f289e30bde17c452281970d5a30d445e89eb016a27842788dd1046e21440018dd901c21944237807713d216442af845b0b5e19143e186f309cd02d62e48ddf1562082c05a864684c70ec46e6420b8b92377c5588647007a043c037418b82e637242f785f10316372c2788947054e1ee40cb86ad1bc60b4c41b8a450782016c02b808b077e098c4af8c57136d062e153894713c631346ef41738f720a9c2fa85f30bd627941d88377063e373445888af115a222444f8ad318ce0b441be8357077e1f4c0c580f9148a1c041ac4123854e188c4f6837702e615ec2bb857312fe282c50b8dbf0bd6048a0b9c9ed063e0ddc1d885d50f720a9c1a58583144217bc2f88947110a221c44e8ad3115e0d541ab87d307f6161412d828310a2291435f81730415160e2de86470f861f1c088853984960e9a28cc42708850d3615389fd0a3215ec2bb8573171e0d344ba8a01032e0c8c02d8ddd05a6160c50a434d8a3215dc2bd87b9054e17ac1a6832312e625dc0cb8ddd09de2e144be85e70ca637821a6c539069a160e4458a8318690d361a6895f122630d21a6c7010f721f4c0cb8c3518ce243c1a68aa5155114e66ee89fa8a331ee41538acd0b060c541538acd0a7214644af8913111220ac2fbc6ad186914661538acd0f72160c1de85390baa0efc5258b250e02065c35685f70be220ac44588851506293c1798a4500ee377450a85190ab62ac403c84ed046e2822415cddd1bd517de15386231932221452782f3024e20ac2fb45838baa37a46ee86ad138a1c0432986df186a160c48745398baa1ee415385eb1bd20ef46f7895f11122254179853910b2194c64ccc991bd937be1de85eb0be617d43dc82a7077e292c38081971bda0dd46338885149e0bcc5228539010a05444284ded9bba2f3450f4de9937e16f45c287c70c8a12845774dcf9a7a1f4a5d2cba51b9d379e53385cd0f8d373e6f389df063e373a6f3c7b91a3e27b25d2c05f13fa0a9c5c78ddd1bce) (q (ReplayFast.packedGroup 6 0x2b442d284bd821a3c7a1fac03d013d049609e8b2a82030c540dc87a50d5219443cc81970cee243c48c8ab9149e21c457a8ee10d160bc417a8bb503c20b3c16984bd024a08c41fa81011042229258fc7910d3e2c7c7a8c27503b13d3e161800715860cb401e89489dc71e743828ee319613d361db87d89e971e143c185e11865370e1438dc29e931b4c36b866704de088a7a3c5c50b8e37645334e979d2e1f0a7a2c4cb085a12027a1c09b061d3d0600480a09e7f1cdc3f34f1f82663c7a79ec70f135d3cee1f28c8e9e73139c3224f3789de13c44d3860d13513cd60a38d109e6715cc2ac4f31917625743ed4f2f8e1e3b62796c333060d3cae23f845c9e53267c156899c9e4f12642414f258aca175c3174f2386260c7c4c24f2182720f9a78fc04501dd3c763f18f050fbd3c6e35389fc9e2f194478b4f198ca2317278bc6871e2b1aa435389989e2709ec0fc4d8b8f7630866c58c209bf315ac0a68df9106539760e58306876b016c1908e5c841b0c4c152856509de1a9c3288e2f0f1a213c45d8f11089e113457a8a8b11d60eac1d983b51a622094011808515121fe443d8ee103221bfc10682ce9e2313bc2b28c710f1a113c226889b18593c3e1f18f089e1b1854785c7310fbd3c2639987e09e0f09dc39e40af854a13bc040805b0ace0c5c6fe889311322b6c420887d0a3e16bc0574e2b9c5637f20ffc26903fd3c1609c8aae9df7065c5714ecb84ea00aa693c7991a4d388e3558e229c031e64700400383be000a68fc7991a3d313636f8c4c9bd30fcc6f44eab8f9a3c126c8c2cb1df535563ce8d5498c30c6c7654beb854a2faa617c7e91d552f2618b8c608dcb1b9461745f78f3217da4a7c79d17911cee161894e8e731ce4014873a99cf36446734d2789ee349a464c7731191388e3d28e229c030c7c70040038f9a000a68fc7b91a3d23a62b488e8989b1fac6264de98f3e37a2055c56701553c16165800295c71e6c5714efb8f9a017a6aac7b51aa933fe3dc8cfe99ab1e5c66a4ecb8f3e3b2a472c79b11c92b863cc8ae09be31e6c6f84beb862e2faa6cdc7ed1b3536763cd8d9c972b1e9c5ca4d1986963462654c7b919513aae3cf8efa9d4b194c75545f58f3e17d2605c79b181536a63dc8da89c271e847094c618f4e3182732c31f1cc9064e18f81929ba31ab46e84c2f8f3230ba6d9c7ed1b6520ce3cd8832829f1efc0a748f78d5223da684c4d51a112f2632c8bc89d431c3c75246b18e4a1ac272cc79f1cb1397e3cf8e5e9ce71e647394d8d8f3636321bfc79b06fd342e3318d0a99ef1ee467b49478f32251a655c7b91955385e3338ea09bbf1cac6c3432f865e385a2b6c56d1bbd20ae20e882a94a30afc5284afb84da2bea76ac4cb1da9160e02285829cdf01147374f03871a1f1a60ec31318393c0616287949dff14043ca4efd8a921eaa5adc57516b53bee2f08bde9df30afc1ee83069def0adc04b832b06153bd6003806e9de70adc6218ec5000e393a778c05b062e0b42777c3b71d1d05fe0bf81d89ddb05e40d24ad18a122b4266acadb122233525e3c1c7060d220e1d58bc68517220c1454eeb879a1f8266accd50a393ba615282f482cf195c0b386728e9f1c2c3a74ee7801201ba772cacd10f2027a771cbfd0fb1203e407800e9dc319443444edf8356061a2c8c2b70b213b762d88632811b15940464edb8dd2205276cc3190f420edc32886a903721a244928a8b1136258470987850fa53b5e4af88ed1a6133ce3808cf319592df63f685db16f93b56216845e9da71bb43e14a8191da257c5b345458f4217842b48a8117ee1512768c3390f61360e1408d829a8b0c246a2830c9d9f0fbc0be8372950b143c3ca45f580fe17d42a044bf8a222a12258c4b1097e1d2a766c189156d3b2e1db8a809d9311fc2d24c17982e0fea763c28908013b16172803d18853b0e218845e83db0c3c0f683089d8306b40fd4ebf81da0dc26e9c0fb1ba6138275ec14d17953aee07685aa9d7310ac2214eb79176224c5404eb589ee34f472c4eb381aa034c01e80a69d6301ac2964eaf8d6a2bda756c39305720daa755c6df0d813aa64da89dd1ae22762753c96510120fea727c30b1c9e0c22752c79d18a93a8e00480709d43088436c439185ca0b8408a8ea0871f0e3c1c880209d43092c0104e9f8d662b625f7c33d1b12267440dc56717dd13f6280856f0a5512e62538119004108be27e822e824322e43cb87b70b1608dc3ea84b9024200c407c826110362094522884b0ff2054407182b311753a7674c85cd17322d1474dc3950f893a663e387c3072e2d1274bca4d074a1f1a358c6b11d2b073434e4e93967637bc01586171c4937be39b83d50fc135263dd8d489747140c6f78ba291bf15943cd805d1d1a237c5e948cd88de23344254e9180922e5a717c2a50f4e1e647174e8f854a0c4c1784d7789ba16e46bb4e8d829616ec3194e8b8f260c1c185813901413a2608a806e91f7260c4d6899d136226844cf89ab05121fbc47d4dc5942627443d28dc480870b940218c429d0f07ec3d481f69b070a1c41140b380b605347398e6d0166360c40780109d0b0464086836e9d0712942214e818f6e17ac3e84e7f84860a7a73ec10b01dd39ee1ce81130f8d39e6089815e9cef04340784e7585c60b9c19f81a49c3717d41dd87d89aef178431745f3887e) (ReplayFast.packedGroup 6 0x27a47638994a0d7263c50b8ec713c533960858ce483a31e4c0e8830ea0d31e4c6868a74a0c7418c4dd50678056342c0065065837e02146f0506387562782830d0610e0a271c67b89daa0c3275c67b89c2833b06740c3505f804a1d02804c02b03960c1c1878335201141760d182e0a0b7272c1db89b4a0b300f400642178cce085c36c4a558aba1e5404d8a549fd716947f585aa9e53322c7945057942a289c8298b3ea0ab0ef44dd4feb826e3faa71ac44d0a7936865fe87da9297182c307873b0056368400640d181aa252c71a80d0a0a727641d889eaa0a30a443b4504fa09e1c143808a2ca09f28bc3878a32a09b09bc134824c9c770f6415f8e3aa097086436c504994d61e52812c2b92049411e5948c3ca08b0b8417482bd00e140b6287800908fe40b2820d041208628a43f589e6a0871fa43f689eca08328ac51b87ef13dd404e4ee8a0d202626ca81fc13d0c162cd401582770d4540f617382e1065601c281dc11702320b9a818c027206140e619482e4a06f2744040896ca06b09dc3ef4399856e0e62819ca0b140a1fbc4f0502b8f861704815503180520fc2817c0cd069140b607785aca0571f0c814c4a3088d409e6ec8c4481df043409a80eea04b0e3c1735023826a003428885a6a0432ff4750501f8056133475dc5111d7540064ee8a35141a28dc4cd89b3146228644e482a72001400e80f9003134d407e6458eab13b23f4c4da89d7130e388c4ed50039362267c4ce89af134a260c80189aca03b15842ac85750b053aa64eb8ea9130d406e27584d68fff1ffc4d9501993ae1c144ed5017937a37144c75015854e0ddc1ab50138f36017a808c02907cd403e38787da885310a400642e5856e0b9279ecf3d13594036305802aa0170cdc3d75009808a0282406c6b31019401e0dc829697030adc5c05005a00a1ee43da89d8a00b27743de8a349fd700fc7f55003855a40062778e229fff1e744fc4fef9fde27243d28a309ffb152c22e4ffb85fa1eba7fcc7a113713fde10d81869feb0f840154ff397fa35c27ebc7d50fa63f543828fd69fe309dc13786d49fdf1e743d089c29fdb04f409a85a89fd704240774fe9932a275c4f48d5d13593f9e06880d3021e01ca7f2c6590d113f8e51289d713d226b46d8897a9fc3276c4f689b1145236744bf4fdf941613bc50b4f579eae264a1ccc3991fbb0c9c1704fd393a213bc4e74ca39fa6328c50c4fdb88121da20cfc33f033d3f6619f82e082030a940804fd7944a17845094fd5946e285c2f08a2899471e746514fd38f46328a5a3cb470ce13f467e88fd312e615a45024fd38aca159c4bc4fd1942228042b589749f9f3f3c3d387a514253f3e4de87a313853f361cb80209f9704e409983729d93143c7644c218cb23082455c3cf08290cc6493839f0b8e16f445583c701d6103c209833102bd3f261d186f90f89390e15c8e428fe71e5c3f94c758a062e8c63a85aa9f8f1e547e2c2bb057a003279acf3507fd20be06d882e9f8709cc0ec4fb395b6147261ac77b0ede065c339423d8bee1b7c61a4125826e0afc1b98125047a08927d8c6170c2a3f040eb8fb30f220b047d84fb383ae0c3c7d985571a153f06161802b03ae3d0a7dfc5b110653ef639487e092a30f94015406f8a5e25440374fbb83960c327dccd9d12f53ede1f2809306193ed622c800c9f2302747c84fb39cc63d0c7c883bf1f633eac0064e6387ca398a7d7c3d907b600aa7d6c3d1079e097a7d5c4590d453ea61e3836c9f4f139c3264fa581360efa5d5c6df17553e8e26a813d15453e36397872d00551c8e3918725005529063b58765048a0a6a34cc617013a0f940128c9f0d323e3452085609f4304440ae4f9f856e0ca41cd4f9d822e01c27cdc2b7065239727cccc4300e2006c0d24f9784820a727cac4c508b93e4e0eb83e3060d3e4639a873700553e3e00b80d29f1b328428585608cff096c0b6867f03813e2e277879f18e13e262538f890826103c0898345004208fc1b7836b184e04ac16385bd01e13e26253824500420434742836d04ca0b1414e86ed0449334e1a1840f08220a4c66942238dae1b4c0c282229f0f31f43f0872700553e163e082e300d22d121cdc1cf06150e661cd8399004129862d385a501d229827c1c89510b2196c616404d872a1e4c3e2823f1cee01341b84f818d6e2dba7bfc3fb16660b3a7bec56f15bd33861ca8ce094b7193452d86449ef71ef43dd89d29ef33a2c7bbc1c700192d565d08b551eeb1f143e18f738b9e3762113c23d044d30f63f78f7297871c3c61e8bc29ee70a246e3419f833e0b827b8c7c716aa1f0a7b7cd9b1abe2df27b6c9470f323dae3288b149a871a746a1869e843b08740154c858fbe1f8409e860719093da63c981a107460b9a7b3c7370fc10e2e1b8813501e10e261c5838900413d9623288229ec70e546434f6181e2008409a8395042a0daa73bc37106d604d473b45c38dda1b5a2dfc5c30b7e00826f1c06b0222044c6f187930a593d7e12381a8928b1dfc3b789449ebb37643e2824905cd0aa63fa88170552064a7adc7e11d960c3a7acca37076e27b27abc9c1037228927aac6470c96127c2734f538c062c443ef83e1155e15642af850d013d3c16125824905d12ed652686d496570e5c1ca835d0042249c23b85a8914b0c2c34f8f050d3919de26785090b5a))))) (q (q (q (ReplayFast.packedGroup 6 0x12f279ecf3d136546264fd870f13fd461e504870f141946163c6889b21c519de33b87de897b169425e85ac952b0c7417a46778cee3c1c3f1459990121e320cec1c7033a089c54a4217924e166437a8216a3070a040df83fb1dc22ae4456514980ba45228c0caa5126d38b604280571c5945fe4ca89970cb226344c78997130613bc896517d93aa273c4cf89cb076a25b28bdc4cf090545e64f689c715e626628bbca2d13d627145798996a2eb28546fe897ca2e7289c0a6897ca2e316f43ef916322e614445e687e31cfa45c478351738b7a2c9a8b8c4cf0b5140460139010a2df1f0c52686c90b52042c3e3516d875637f28b5c9c113762674419896aa2d319444d6516793da0ddc4d8516589a6133c21b800ca2c7009c012873c8cef134c33b4cfd8cb233f28b0c65110a1457e227844d151107b60158093056e07b28aecfdf22aa271a8adc01d094e2f728acc12f07cd40964e7902519f226ea8abc983037226b25deca07204a2ef274dce99124e1be474d45c384de170c2ca8ed2a25b1ef48965155855a22ea8a9c7df0ea61f0a8a8c3e30fc1453e30690fd827204d487e85aca29b29a4006514b8c1a1f7a49ac50f1269094e5458c3b0e123b84129874ca293015c2f94e318b82140c3e387c307263764252849b1fd638c2002c00508a119c63288670a28f29342e3914594de1f1a338cab70be619c28a1c4ef1aa145062e28a6d0f8944fe4938293081d3b3636f87b521822f0c663895f035a09ec4898ecd03ed35463dc8d4d1aa144f65fe88d4a27703b40064d4d8f723532890c1c703ed0e664948ea486770cec1ce85c5124e068c149912107320b8415d81dd04e6103a89cc33b073a170449385c7208b068c82251378a120adc6bd8ef71ae6182c3078b349e8f3d1c74b45bf9e0a16fa7bcc50f0a223de289ac221030d44ce087811105c544c61628370a22316f43e1875d8eba44445a24517854a1ed43288197062a35c428b891ca25f09bc1b6512d854e21425eec5a517ba16a2895c05117a544a6108836a98eb17045d08ed30f862d14639810b18ea38c2893c4ef13751bbe37c839f0f95084e377871f042544961c483c90825145e48888870a2e22ea891c00700e1448619d81a303ed447e5fa90baa23b17042818b268a57140c2954cbf8f6a32fa88dc9d1054e269a88cc9d5054e26aa88bc9f30bc227da5e3c2c1178d44564cf8da91341444e0e5802aa22304443244a698cce0b14534510d801e079a7e6c4af0d0d374e2d789270a3e18cc31782291ba533868868ce11f99443e6ec87c8a21b0db41b580e9221924d63328934836f06dc38b8ee0a21b08640104a61924e2982776c4770951303e3528439181e40aa11dc23b1dd938a625b8e289497276c52589c6a21724b44b0510980f6378251cc08f001912ee2818a38896312c425d893b123e253a883c7d50fa23d6438290b49f530afc7d4501fa03e12fa882c6111521440e1b384790b593afe1638ebea203143c2d385a501d211d401050ff8f260dca87eced50ac143ee1ec802aa1f311e401550f78a1e00ac07585aca1eb009c879c12d1ea940f66ec903ca1e3340441c4fe5931e284c50a89bd03723f92877c7930b363262812c98d037226ea1c7d025057208ec1c744298b5a437c64c82c7085143b651387ef13d543ae1a186b6a1d33fbc518899b146a27bc4e489dd200e2a3457950e7931a28244f0823d1349421e809908721cb1e643cb89a4a1c727344c589f913722bcc4ef50e184e209b43514a99872a2a6286fc2c5042a0dca86ec7c90b5636943ca83611cf9436e305860f0055436626a873ea1af17ec86ac5ff0055434e5058a17138e2fac4bf50d199464302867c56712e12ef64dd8bbd12e5414e82987d0a19b26940cb898ca19726bc50489eb144e0ed44be438f871e0daa864c7d5218e2f7c7ac50c793d62d8c4e250c5938a28545f5897c8da31e442d086d0997b0b1465e50c386c61b62859c2c52165430682787d0a17f27141db89eaa17b03ac1b950bb858e1e52663cbdf0e02331a85cc4d109aa1a8a780c6631e0142de1528e229eb33d644e350b593d20edc4e14ff78f261e3c7fb50b384420dca7fbc02b038a3fda797ca13131e278c50a8f2f137942c6503898d13c2282479789baa15f03ac2ff85a89fef3fdc015508780be42148438987133e272c380823ca15b1c044ec507da0fa028263cc02918f142ae3828ed8a153075c18350a786861eba852c98318122672851c9eb138a28b46a9899685cb26544f48947135905ee15b832d05ca1e540bd8948a14327a41d589c2a13f13bc2b28c12a13b35944f9509b86720c2284cc2e705c20d040384c538f2616ac6d28c52a12f13bc29b851ca12b117c2af4af383722bca849c0930055424628485f90b49423e21d87948ceb1ee46d486750fa142363b184149b0b36144e650538faa414c3879080a117156c83dc4d108bd33fe67f907b13b1422628881d0a10f276c75589b0a10b276475589aea1070114006483990722772840c9d7076227a283ec13b20f941fe1db89caa0fb04cc2d44c15982a283283cc5ff20f216a283dcbdf13b541e60958648820f041c62946758cea27b2194c2b706520b8283bc10b18a541d66978a44a0e7284c5f6897aa0e328545f6897ca0df388c4b341d180560744006506d92e6263447e89e09d8f) (ReplayFast.packedGroup 6 0x47c603082e2a3df1eac598857ca3db0d1c3d651eb940a28044f08a0d134a25cc1d891e99b66357c59f51e792de0eac4b54f338ae6156c78e8f329ab715ec6ad51e5865a1eb28b6c2ad063645b28e6c313062e25ba8c8c2ad1b9a2bca87ec50921fa00aa8c1c2ad1176224c630515b9a9a2572745c2b70a22143c74591911885454e01f810900e140be4cd8d5913092af66f0853c8ebb266c4c089c90ca21aa455e433b940a28ac4d58993144e270435485168653129c24f876c81df2454077427d93a2280450889e322a625d2077c33b065203bc2de8bcd0f86092c3ae8f79074e45c408591e081df0ca419d87df0fc609dc1d486fd0d4a40bc35a867722b603bc794918d07ce046c09a91e10b5e171c4938a67134627e44fe827d22df27dc55dc7ef13bd09f63cc837504523f3c84e89f113ee277c13e8a5d89de27ca13ec9f3033b19444dc83131c5a1f3c8c1805d1576378413e868681df1ad43ef80ef0f861f1c635824b22de1bea077c7e307ca1ad43ef82770b8a249c52e8f0723a2133c07785ad0f1e1e4c0ce8a7494bb09dc52e515ba05e1ad419d867706521f8c3ef86fd0d4a2e0c5c2834319f60f5c7948fcf0f5e2fcc783857d099e47348ad89270f824744149824901de105c2d680c909da07dc0d689a30f3227e4344891d139a22ec3de89faa05f40bc35b51e3942223944bc51e18fbe1f0c36485a89fd33fa48efcb3305c92aee0c88cc11576307213ecc49123a177c56d827ca2f30a240cb8f7e960326644ed8a2f136227b45809178a3bb28943f789e8a3b70a9c3de89e313121e8c5d2519b93421fbc4d551679332276c4d889ed22ce0c7c153919aa3b3261c4cf89cb047a27628ebc9a713c6263c11e8a14a3ab1b7c4d751d1809647428e9c983195a26827f0cfe11415454e3f78d9ca05f0ca419d87df0fc609dc16c8b6917122a4400b91530b8a171c79d83e71e4204bc09a91d100e62fe43d4902e97f32fe43d751d1801214448bd85ac86530cec3f187df235a3d1c78384cf239a17148e48dd923a20314194918ca3a30cec8d68f470fbe1f8c78384cf239a47247c091b1231a0cb477951cd8fc61f0c64e91b2a39317144938dd9238b09243e251bb8216044453185a909861922596c09b1c9d0cee19d8b2d0b7a2f343e1875d04963de463583a70df611f608581110b52192423e84e69ef32f342de8b8715de2a74250907917b92cb6596833b0afe471429a8f790d6a468425e87a90aea00548dd90411eb227fc8e490b513ae3ee650389ad144a3ee44f451c99fde43948e689ff0e0a418c8e489d5135625e44f383bd23a1418e4e789a513c2418c4b991d199520ddc4014f59a082282c7ac8fe0a377249c2e28b8515de0a4c124913f03ee444620b9031025e2cd27bccb2d1fde0cec8dd86b69a3f1fb468f4b2da2220cdc59691111ef20bac19d857f238a14d42848d8f164e471c8e6c745208227fc8e689d7239f281c4d68a2512f627a48408d9ca39b1e743828d95239727dc8e4c9cd134636144b88d9d13bd36564e789a5140a27846ca8c371abe36ca8e3c9270b8e171419b8aef052644fc20b83d102bd47167bc833b13f2328c4ff91c1a1ca1c144d189f12382470e3f489f6a38319448a1c9cd13e6445c8a14f79a2221ad44fe4b2d8b7a2cb47bc511193f2444419d86b7165a12f45c491c1207a1e744ff51c193fe14d48d78b92a37f062c28e51118d6e46fc8888bcca37f1adc5c48ca3067646da8dec98b134639944ef51bb971246da8dcc7ed1b2146de81e91b593fe27dc8d7c7ed13bd457e5068a050fda278281ed0e50723017c4e6433b8d4a44e41c891b5235e40f44fc91ad018a0cea1c8c39113f144e62de8bcd0f86376424d84a120f2456a19dd04122bd031619f8b85169244e419d892716ba0314782515f9fde27fc4e690458e0a194484e8ca912be23b448f89f10d0e1a2488b89f31372457c698503d867e468425e85c50b8e249c2ba8dd920890e468d7833f03be46b43528391207a46d47a391b70b7a3de629f8f79164d46de7f98bf3200a328c165904113f627fc4ef914f00ee273436f909d186e257c4ae891311da247c49489f10d122aa43cb816704062adc88b89f310ba1502776ceed221d40f615b850919763d1c5938bf50b8a171c49381a3207946d68d689fca3673fb45ee51b1a35a2e1419e8b87073a2d244938f812353092478291a905c146be8d686b687230adc1968b851692129c1c88249124d42ae5158993138242ac4f351ad9f92249c7b851ab85123dfa8d4c04100e1469e7e78fe5151a405a8d2c7e30fbe468e78783e514b919de284867696032c044a351a18a12169c2d28ed52039417e013905ea33f282c4cc89c712fe26c455ec19700b62af28ceca0d143223944c0519b942e282c472897ea31b1f8c3ef90111e0d3fce82786ff1469292e5198999138e3fcc525514f958621bc0d683a920420a5a551c32d231919de3f186770fbe453c7868aa2a33341644a451979fe20fb28cac999138e45744f6889315e5034603583410af203428c9c885128d14fe2bd853ea11b21f442d40d38d6a005c1a2815b0af6034c3258eb3027242328c8c177001902d605a898e897b142425e855aa31f0cb430e82b702f61e54727866520b146366c78ef2a317002404f5055a0aa273a596c5730a122cb425ec5591daa)) (q (ReplayFast.packedGroup 6 0x3d840794e2b8f3e3ad2091c57702451c5622787148987159426148578f72215a6adc79b1c552cb61618b2c84a71a9c12940d381a6356a7c4c4b9227d3d7639b8fb09c0713bc7014125804a04925e1c79d17852eae3568baa8f831f047c44d77803e3d7246fc5bb11bd315e2b28d7697df0ccc5f7465d8572315a001c2cb000506ee32e81ba833b1e740ce41738f3605ca803c27712a130263d28c08836f1aa40db4d2b8f2e34aa1c7c01f071d3ff6330903e9fe71e948034fb9827a408a7a5c50f21110ed62b583b4963f002c58f4f258b623c92748c5691e95386e3cf8e1a9bd30d2c6f44e29865644da109c01b042532fe3ce8cbe9b2b18247124d598cfa3fca105c6f9041531de8168ec895e71e94579419f8576067a5e8c4f11f7d2e063318bd0957b1e846ac48cb869643c2426c3f318ed14ae2e0852a8e2f1234714468b8f1e41a2193c32717010d862688ffc82570d8483b41078256041a2a9c5531d2112e612584b88c53205c40a8a4503761fc2261c79b00ba16ec3e744bd828e18a455e447d8bc611c60a3863283771c240dd8688884b1c2412e868887731fbc1bb8815102e232c3f8844d077222c4697842512461a2c343825d0e0e2912212c87d109a14f42ef847087731134476891f084a2b2c238419d87721c5c3ec40ef81de3d1c4e691eb098603bc23e91c1097a15d40ce8cfb2082473c7dc82eb098603bc67d847d033a41048e084bd0aea47ac7f085350afe1e743828d951b0a27dc4ef89a323f336744b84fb9898603bc67d847d033a41048e084bd0aea47ac7f08fef21e23ee43828ca912ca20248f7c9f713be268c6d9897088fb33ec2de9139179a1f0c635847d1499411678d9044a383130c0ce91eb23de328c4fe91c113f147be7a380ee9fc33f844ed51eb833a27fa42bc3b1186e215c80a51bb865a46ea8f0c3b104f946ee2be87b0a34b454c2d34d219fa23f7c50b897f1faa34828aec79722b941ce83989c2a33b278c50889bd12ea0c6c6cd518d940227844b9916d137545ee50c8a0d13ba26044f78c1513921e5c1568dcd22d9432e24d86faa00747045094fe193da292e1d88fe081df067426180ef1602292c16b91e50f5a0cdc820908720033ffc4ff4b018b7a44e45e687c304963de463591bb074d292e5258b0098b326044d98d9d13dd2c060778b270f561eb43e187c70496142426186fb220a31646354a4b898606740778a4b16de3fbc80290e5160221e486590010676400c874c7e913f92c067f7904123da421a525c4c3033a03bc5808aff23623fbc8029041171e292c874904f22e236143e9517192be22548714a4b946e28bc8278a4a960316bc0ce8fef098603bc58090cb22230cec4ff89fd0fd240f2865c927170a091412485c515de0d0c89f911103f12c068728bf3033a401426180ef16021eac2b189ff139a130c8278509033a3d648208fef200a43c4654895f12ba259441f891f125220247f188d5089240742b085ad00ee118c75290ca96033d648208f291fde3f4458091eb21e209f427788bb10a2257446e8fd70a3e260402d89b2898703bc26190279da6298e2de917089872e248d684c30b7a2f343e18c6b168a0444085864909c6298a261c0ef098614248b88b26898703bc8f780ef204e45c45c487c3164e1f1c5a286f70a1e042c3d685a914c60d1c8bd8029098629028b8c5c50b8e249c5a287c504861fda19dd0e51fde0cec5125027971246b407790270a121eb459383490b8a171c4938295168a1fde3fb876ca04f03bc6754fe993c61fb4508474397121d0c8f54ceb8afa1eaa3a1d0e517e63fbc5c485af0b8e249c5a282950f8a1d9c6758375048e1bf43a1827503f20c447f489a7135625a44d0899d136613bc2f088e89fd346743e9895f1112216416884ef00b625d2580c9cf13aa27447e989cb13ba25b44da85e11c0519de4d589a10fda26ca0cec0ef0f5a409c0ce8f47067a0cb48c6419d833a46940ce80ef16621eac813867722e215f20cec0ef0f56409c33b85630f5a0c443ef87e304ee0ea437e8fcf1e5247e467d83e7023604d48f085af0b8e249c2de8a6704520dd4872857d068e2c0447d89f1171e45bc7f489d713aa27447e9819d13953fa67948fcf1fd2277c8fe9179131d47f62779179033a264a8fdd19b136109f613e89a6a3f303bc3d590270cee1eb48b8918d220b0d142be50278fbe1f8c13b910517123cec1f39027025e16f43aa87c2a04f2e248d68b6905b203bc3d587ad0fbe1f8c13b83e7026a409c27691fd0af9189e8728bf31f9e189c4dd89b7133a25ac4e291d186ee47fa313d0e517e647e48e8862713c647ec4b751d1934e25a44d791d11bf9189e5f98377240238ac313897aa4030ddc50a897523ff44b444281728c4f38ac716897912fa1ef48968f1111ba2214313837f18ce17cc62351f9940226944b991f9141147f68728347139a2fcc7948fcf13f61ef48c251fb93d647e65e491d18f7a3732689c9bb133a2704689896aa04f44145b48b270b5a17142e391d109062d140058435204e1f1287ec7df0fc6441439490fc9c57016c18b8e2aa3ef09dc3a147b38af61eca768c57b1da11ece1a387b298ef473418d8968875b0ddc15384ef0aca053402d83211b3a05cc3e783af075a2214446888716be24244578c77080229141438ae6a3eb2b2c8f9ce391489) (q (ReplayFast.packedGroup 6 0xe9c08884af13e2139c326857b051a0a9c50c89e3142e25d4382817316122ea2146c79b051a27f44ef84f58fd627fa257c5bd0f8e0b2c3e1824b074e03d41ba86dd054e328c3768799200a12bc4f984ef117625744ef89ff23120ec43ed44af8f320a9c4f08a01141a461c73283b1131a1f6c757895f1376222444a8859062637f427c84fb0c610a3665184ef13fa43244ff4005800a09f632889f883ef0d143d640c999f62fca002c9f901de175413e8b890192328c0fb89d1143228045088a170f721c143f4879b0fa235444af896109ea13cc489891f18762e145c586dd196223543a58167095e00120fbc9cd13e213bc3cd80c919462e241538cfb200a21644af89fd03ee470c4ff41f79946175486089fe8193184430980c91f9e0ccc1e98acd00561f84765826b060e0c3420a82c301762e5a064c9cd1712184430989f1164627cc1a2879b09de1eb435b802b068a1ebc3d686a5170a1b7467d82cb07aa227414687e101923b2c0fb818913f644b44878ab697c30f547844b238c2618441658b871a1e00ac44ecb8519f60f543f0826b082a104c1a18aef073e12e40d5849b0d16012e2d5804b1cf91e0e1ea8fbc84fb09f4145c7a313e509f64e6828b04fa0ee68b789fc875b1fbc4fb427d81de0a2c4f885d5059609f41d68a17200628621d6c79b09de27fc8ad867484fb03bc14589f10baa1844309827d13e6277c2bf879b054e0eb419c8b31213a1adc277802b07c63c3c0e589fb061a1ef403b88bb11d634c21d6c3770f3627f41d68f230f06354c1dc89928f070ddc153802b130a41a473283a90dbe1f8439990a28773237c2b2837709de0a9c1d58e2d0056083412786a70f7a1e0c1dc8be10a790eb61a387ad213a1a944fb89b9075a1ae418983ab06ee0a9c71688df09de0ee44458885111a221c5418a8b149e2d7c40388af15ce10948fa43b989de22741bb879b054e0b441679149032206641dc489d8dce34ac5728670875b27ec3de820c84fb03bc3098611051627c42ea82cb075a285c4f1827d00560ea41d587e1137a1bf4399862723ad0eb627783ad13ce25bc4f6802b0e8626dc3138f0f23b627aa3a1cbeb164637c21d6c89d0c4e2f94277879b0ece22148968c19075a1d0c5134c1980563c3c4be4be5859626648b38be51cc922761bb8fd121a622741898af1864225aa44ec89d06ee2fac1d689c0913b1a9c27789790056479c4b5824f0f06312429e870711d623cc4888adb11362b9c8f947838d4e13bc153844f089a30b4449889512222b6c4588ae720e918c61898c1d05a206446ab4627866e351a26ccb33128d0a2e4e689f10c620a2c1fc89df09de1e6c15384d90d6a3abc8139005117625744dc89ff16ce27da26cc2cb236d0fe67f48a18852b25e43f68980851703bc60c80ef054e27c431886110c261d1416582951422278c015897506ee093c3948fbd064205340b983a907c6170c4428887137a189c50a8a4f113a22bc6e287831d1e0d541fc81bd0406360414542958c26184415385d5059613bc14a802b0e523ef41d483e30b8626dc8e68626852b0a5435a8af0852b13bc15382cb0f5a0a541a484d90e873c3c01544d99fa21e6c1658767110a44b48bf917309b2289a14ac7ad06223abc14a862707523ef4015463181de27c43cd85d5059618c402f91430f360a9c165805f1d5e232c35a9027200a1d0c8bd87c71a060dd44af896510b22024277919c8c6303bc4f886311833450c308861315e330642e285c7124e13945a287c504862bc43b44c1985961f0c36e91bc8c63184c308879b0baa3f4431889e3005625bc27787291f7a0f8c2e189b7124227aa318c2a706ee18c42be87ab0f5e1ad41888c188c632844015863112e9306627783771fa21e6c15387450ece22144468b5f100e242429e844f183216bc8f18d2b1ba5306616587c31da61b74732917e8ecf0ddc1538173128e259a14aced30dda1c6c49382950ecd18c66be8729183113664a38e65111a1b7448487c30f8a16bc4938631048613628a1c6b523d944fe6c68670a26f002400582c8a1e313e42268c709de31e6c7784f799ef22e12868c79b00ba16ec28f50c98e0a3542573c79b1a56422440b8ae700ba147a844c6e903322ada059c79b016504862788120846b1e6c11a420d8f36083225ec7a309790eb63cd83aca0d30ddc834418d8d520632811c7b9204538b63cd8e2c8a2f1e6c28b4fb18f9a3ec2057c79b015d33ce36f8cf29afb1e6c6be50878b7a471a0f6cf9b03d9252e4a58ce881e7001c0794e2b8f6e38aa38ac7a30e29356e1528d5a9d1714247454b2d800e2cb27aec3e31eb9049609e812497871ed45e147c18f82334262bc7e918ad36de3f58db6836f1e740db4ffd88b23ff27f9c6ab1fe535663a28d589e870b0c7a14f458e56452c32f8df716761f7c30b8f44a0ef3f245cc8f709fe31cac3ef85fd0cbe181c3f0813d1e8b2cd4351802b04de1b6c7f8849b1e8908ce354823299cf1e6467340b3864202ca788c7a71e2108363d3820c9f071e9c7c143ad8fde0eb2834c31f22f140fe3cd914286a71e841a946718f3219c2816d041210d408e3d391829c5b1e9c71645178f4a145a7f2c79d229d3f5e3e690c89f63328c7eb4d8b8cb2362a057c7a7015d33ce3da8cf29afb0c846be47cf8f361f3a7b0c7cd21a13ad67e78fe481e7) (ReplayFast.packedGroup 6 0x2fbe20b83cb1cf107b660087d28157062c419400180022e2405580c5000102ae00081ed01560f341c68f030b8a0cc666987c0815727dc4f8800103da3c0c5c28927048a0cc462e80ab13fd2b9e4cd8efb130102ae2b284ef1e0616bc65190e50bc2374c1a183450f820ea457387e91b0202ac4af88ed20e52b9e4d889c70e8625fa055c345068617842b284ef194636046e2895f11c223b448f80ab17de2b9c6904dd38aca3c0c2d7838d1946103c20b83a9028243a46e2c5e11796360262eccfb000300048d68c5c95cb2b9428f4c5d98ba07b400082b907261f143e38c9d124e472411f8ebf2131370e00385c7124e068484c4d818bc234fa6acc9e1141628345048cf31319355e8208a25215628a269fd04f0fb131767a3800098af08ec0d282471d7d2d5e1448cc695cf41c47f98966959716741b74ab9870234424a6c64f10b1234e64c8224901f0d243d647f38706344238bc3b305020ffa362c2bf060d17d62f08f4c846b184c1f087e283671d346208400800307b469f80011946410411a89ad134e26944d589a122d226c44d986a709de159442985e1189206cc4828e8d18ad06ce226844f0aca13bc35388ed123e02346588077035a2a244ce82bf107e0c2c4c1894d036e06cc2fa9108846b08d44ef4149829218ca11ac9f313f227dc3f989f11a7e000482081ed11a627fc2f0870511be315c48f8cb1035a23b40468077112a1a9c2b2865109de17843828c49089a113c38b82350d8a26144b382bf06720c2a11ac31f0512065c27786a70aca244c470886d1112374411a8ae703ce016c40748d393e21fcc69f8001208207b446989ff0bc21c1446f8c5691a71594353865109de23b448f8acb13fe023446a8cb100ee11340d68a89137220fe15f8bd68fe734fc4fe4717854a0edc1898c2c8003268c0f6846d228e1b7469f857f13be27dc00089f28d8b238441f8889016500064f88bf321ca0d2c3628905125624ec4fe89f90d4e1fbc38b89fb00021bfc2ddc2810e9900062dd85b909de159435387a30fde27ec37f874d0e960a1c26d862500011c5e35387ef0aca11f44fd86ff0e9a1d2c14382810e2d1b165f9891311c220fc444891f13fa27e42b284ef21a21e8c5b28c5d0d4e19cc36285af0a361f1c1ba89fb131619c40598297055625c40d682d1068e0c4c77c89b88d8b36342f9446da2821f0a000cc49103a0064226887b11a611b43628209191a00043448b570ce11c5e26d86ff0d4e19443d1856509de29146888875117a017446f90d10fe61c5c46e86c51572323414b4d4788fe1b6a62bc6510aca13bc3538c49089e241449d895f18ae067470d88211b86205269fce9b03d934c6184830f066e076a65ac313112a23b471c8e8f05e6419429e4a698faa1f441d486fd14d112f625e8632950b19945424c8fa2920b3a4acc57b1d6521764e689a301de17f465185d510ba281c50989e9146213bc3cb91ad0b7a32d45178e9713861fac5f98c0490bb268c07785fd194617544f891ad0b7a1f0c74b86dd17e640144ff904f196a232c64787db13c6285c50a89bd12be1fac3cb86a712b20ab4489891f1aaa331c55b8cc1050e217265ac5bd0f8e376454e8e9701de17fc196853f1d16012a647c4ef0f2e232c3ed895f10b2306615689b8980b1ee41568d3e83db00140f68be5818a268a48dc8e10a3d031606291b08b870a8c7968f2883db00140f6891b0b8626b248dc65103d9170e7a38bf283db27e44e6800513e2246c4f985c303da03bc63c8c6317ca41042ea89a30b2221bc0d68c051456279c1d88ee2980b01dc2779041194617542b2854111da257c33a89fe97cb41044d889ed145228dc43787b907622cfc03b895f11da02325e0c9891fe626da48dc00501de27c42e181ed2082328c2ea891b208a27fa48dcca3146e1ee4883915d12b907b62e181ed01dd189e1f18f9a83db175430886131236268c0f68f47056e0cb47c08ef31d1647243ca817b0f8e2fd460241eda3ca189c64781ec92370ee448d4b8b8fde285a591cabb13f9246e4f989f709de3f3c4d18f4716463e0448d89ed131226dc4f582ad0f7a1e5c711491b8f2e15942778b8b123627144c286a70dbe1bfc3de856509de31245f4844d12762504489885912122f0433982b51d1a148248dcb0912ce00ac127891a971728cc3de919496470cfc3d686a50f2e159427789fd137227ec15687bd184222ec878844f11d624746988a89052d2c265f68bf722d9246e355828915e60c6444b8899112a2014545887d11622b2c0f2c1e5177232d22e1c0ef0baa170c65191ad1366269c33b90e50f724454277805f12be3abc7948858913b0ab48468bec8b8703bc2ea86110c2646b44d389ab13423cdc01590e50aca3ef439484fb0752170c794899d135e1ef44908f1112d20c648a1898289f70f8c7de44af835a164219ac6a7195a246c604428d866a3eea002c0ef000a0a34257865113ad12be06487890bfa328c2fd85d5059616f45e687c306ea092c63583a7022212bc3288a2f140e28c44f487eb0cea257c444817312f615ec7d344af9da62fca146c9f9139a03bc00285fd194617ec2ff85d5054e0a3467d8b890f32401439c89f113e613bc4fe884f11763564545892d12ba27ec4ff802b174a2aa43ed8cb1131608041d481ad1c310a362de87c30f8e092c1ba82cb18d6)))) (q (q (ReplayFast.packedGroup 6 0x432c025432f8c1e182c56682d70a9a1adc197802a852733ec0e5423985220f3c60040c9847200040e5887905260b241e5850919f6447c04f83c90192112480685608193072c5c4829308620b241d480c5047233ec19d80c9140e282c5068a090fd2253a064c1cb17120a4c21882c90752031411c8cfb0676000443c80c908f227e4872919f0fd21d744d944799b1e27fa149c1cb05260002180c3430d6a1eb2149c343170a0e347818879124e3e241498bee8473072c1e38239057e0ccc0008d730d8a142462d818103b6099c1368373184e1052164c7c11e0508e600081cb06662c5c04e83c70e760afc6b98509047239745e3802b001a11e484385a48427025c19c8d211ae5072e0e591ad00022a8c077860b03962bb410982c914c61ad418042c98a121f1c3e18c6b168a042c2d584830012002c21a82c919752bb655181cb1d5e0c068da830113fd084e0008aa301de183c30581cb1da6249c2ca821300552ba6897837095473a6c0e547658eda1d94135829a8e7302442ae46cd8a1240742d6456b858a36aa11cc3371cba436a0eec9f10ad625c20e5c1dd039608e439c8d570d9a277441c8a3113de28dc4e4899b1302411c5794739800215d411c81cb1fde077482086cd20260d0439c46cd8472072c0ee80ef0baa3fbc82091710d9920fe1798abd20fd20064ea8a0513ce25e44d5837702e51b368308d1920b61f62146c34716d508e60e58fef03ba03bc2ea904110020a342b189f70d9a40144ff89b91a06257c4ae8963047227e2366c1dd039620047a3883e851b20040e5800103ba03bc30785d50a120a347a684490aba027c0238bf519750a364fb81dd100203bc68281cb1fde000430785d5208220fc4ff89f113f227f44b889df0ad614240a689cd0f7234641d88c3f12c61124484855d0c66160c02385af0b5632ec366828c907f410441f89dd10723164506483f9eb243947f79041107e281c4dd870520c520fe82091ca9003382c000439193c22eec4d2428da0563bb20e5c1cb051a00040ee80ef0c1e182c2ea88010aea15341c881ff83fe2b0a400c1cb002e0a340ee80ef0baa000441f8391065a1ce635b87b0872327fc8208391100228144d5879b0e710e464f089a10f360e42400c9f1200a4104400879d2182252e4b2880923de273241fce29012e0ce45968fe683970cdc146800103ba03bc307860b0baa402c2ba854d002a072c352883f15da07fe59a886e839700ac0e581ff061920fe00a904113fe27e43ce90e51fc23b344fd473993aa39445124391939639444f4428d83ba0004284828d231e27fc8208301a1ca3ffc1c8428d80020774077860f0c160cdc146854d22260c2c186879105820b0c1f6826f04ee351c006428d866e00040ee80ef0c16175428490db0f62072c14683010c3a0adc5768a850137026c0064301a08243944ff8fe1107e0c0439c89f68603281c18089ce907f272c4f483018f721e74180473990021e7439c8300900342044bd89ad1b3a275a180c6a50a121c1432887d112be244c48f8c0f0d0e112449a855d14aa0c044a547398f722732146c097051a157413782771daa3b0c36d44319e2a27e21c7c5ad1e4e169a0eecd8120820004284911f15d227fc82789f9071e26e40ee89df1db2262a0eec001137227e43ce85750ac607742ea8d3f12be25744b182399226242411c438fa08236040008509223e2ba44ff904f13f21e742ba8739057e10c45c78801071e17542a689fb178606b46e2830e871f2e3c4fc838f13bd200615f8a0b1ab2439c1d4839302f6454c1b6438fa09e00044fd89fd0f2e1b7c1c7898b127608f448989a3156e0624551438f8dbe32b44c54239802a2fcc4ef89fb13e21ed43cb8e4713ee3a344fe87971e361b7c76686711001077600085750a12447c8d085c50b8e249c11c8a6d00e211240ee42399372277c4fc8f1b13f60edc4a741dd8aea005480e8561013e009409c836f21be0e3c665823903ba3a1a218c50918b60cdc72e843121b633a2218c54f08623ddc41f4ce9866e39742848c5b057e158404e802b09d611cc21a8a6d001a06141b8859d164d13ae2d284d70b8a13aa574cd81000214245748ce91c361754307809f0aba11247a64f239e4628b27a6cfef208227fc69f895f123e413c5f98f4c816715ac0594f4d93f23c6c3434e1b8a12156c70d8583013e16b42d380271e4d33a66748c1e9e6f439c5054f2d93d22f0c4f54ce98002142462d8d81066e1ec43528e5d21b6410467489fe9cbb0afc1ec8e5c99d333a42248431001a2f1c1d48d8f93f627e44a7d021129d2ba66c080010a1238246c78ae89e4728bc4ca86df19593c26189831913053be64ce89c5136e271c11e898495d33fbc8208bf3171e1adc4ff87b1209e0c441a089df13720edc77c85d51a7e257c44a891f13f242943438ae917753be61db85590ab6112403b8ef91776455c17b4ef9a09e225c44a8a8b12be3c5c62a8a2c9de71f242548a6c9d6747544d84bbb86262eea73ec11500e934fe69f90b51a7e32fc85f4b57938a26dc4e38b57130938b686e87c908ea29b270dc5090ab2156c21685830b59386612381aa9ba709240d54b7b812e2dea252c4a5088d363e15f8d8f067235cc6e2c60b1f5d36068a3846c9a432cd41854c5d98762fa2565cacb2095300620a840f0222057a000c00113e5) (ReplayFast.packedGroup 6 0x23b4494847513f61c045544475942e3f7c29e412b8002012c2238795001a00ac09586211f6a3ff487085a115320dbc493847514d9168622385970b4238b42528436825716f45e68a6d025611d623a85aa843700ac10d837304ee299622e8d0a84bf188412f8ce891a7234c1b94a5784d6099c34e4a4984da09c434e40a78096000401490b909a2135434d86b3014e1e5462d817e814f00a4013879314ea167c0ea8ece8097012c053469585f61eb22d4ca19136627245e489808b3b475c50b459b93e6206c4b8447393fa1c044fd40a79d36029a10bc9e713823a3c4d540a7842e029c3c780010cc6198400680ed0b5a12fc24c865f005229b4236cebf19ba11b2053c473058a1e540538f030b3611da053c0a708e600041628795042e00a401383ef09d616741ae859b0f8d167623b85a889d7133c2658b8088ef0b142e2892714da085610a837088e7029c10b8a75088e1e54881800c86cf33a459a8aaf0d3909e61e583c90055085e0008279014e0004223836700160b145498cbb042e10a422e90670d4603ac0be837114da171454e85a8885309dc39f43698f6a1b048858c54842f0b14595821704421f24532837086cf111c539844708521e5462d83670b4e16b42e38369001a10b4551827704e61a8a1b4c3690019111e28890ba88530034287879508520d9c2e385ad06d210b42d140a79d36029a214c5a50b4e03ac674842d0019029e000819f014d084622b8a48833f2c3c16440e993e627dc4fe8c2f13f5029e00080a7042214242e28a6d033e116c2b08c4f077e03a20cfc5c5033e197c23b419f924e17142848a6118b632ec52b82c514d6067c7da84290b3a168a108c509097e169c1df819f8f2a316c1628fb52039029e00080a70f221984331800d01da12fc64c8926814f084405380e9800200a401385c5124e111c8778795058a0b1c535916508ae43e427540a78422029c01480270a1e43e42d240a78002084456584bf14d6003422280a71f2a132c77985a908e60e4c0cf80e888e711243ca84ed08e61acc34a8bce8bcb26f44e085e116ad11ce00281ad039233240ea83750f5a0c444ff8ca5193a1b7484e90410eba2c7c3ff85e508e6285c7ea853d158e3f5a239cb61217e38044cb40a7897e00340008aa7014e0e4c07440a7842212fc0008a6b001a029c55384730d26133c2d48bcf8f8e0e541b18ede88e7084425f8001001a1a8c6648a6d08e6135c25087c296c31c0458f40a7800212fc108800d154e005c565802720820014077869b179e06b466485a90dfa32940538393072e277c666816117f20c4458f8a37136628d411e899a963f277c77c83b70eba07b4576c2a513452b2e25f872d1d9245322d1c69f0d3609d439f42118002084413cc65f04f2171423bca57077d09e600084bf077d084623b8001124e43bc3ca8a6b058a17145368c5b088e168c2ce86950d2210b487b821104f209143e2459d924e43bc53084370b3a2a64551c73f1019168e23b8a610002249c877879514d62d841518c5b0b8a29b40748b1f0892168c2fac9fd13f61c044ff45a3994a410479b85a313c627bc4c489a113da27ac27787b51749168e4fb90411e6e427465285a3142e3f7c51b85f5138d168e84e8ca523ae26e427785f513fd11de0008477097e2d842748b270f26143c22e8445001a2a6c39f8aed15461a2c2d18ef31d5a374a54dc6a320ce05f485e4a618b8a29b449385c7149a086456545f58bc217d223bca610f26338437984770f92430c2d44a618f2a298454d8ccb8dea1f225b0c00116c2197c1df8a570b8a12fa5b0c0010d66332c2e385c5124e111c877879505460b1416382b9001a0da45b08927085a167434d8a990e7d2d8621b844921ca27c44fd909d0ca627fc4f991170f6a3e2a2facb610be9340e36f89fa86d329341b44ccb8d6612fc665850f0b4a169c21680eb19d31a7c765869a99971174553800c81df133c265869a800b1a74269869e8003000400285fd01dd2bc64268af0956b0d0455a4c59a31227e23d9c6b50f6530fe19b8e5c800b000400285f901df012c0774c27825e192a612c6590d85303e3558be898030a9469e4bf59cfa2ba25f7c9e3136e25bc277882896970034197c2c7169500160008005065e3a7400040e9857230941b580e901da08ec84c4be59cde0dca5c4c9e9131226844f58517136d18ee31d87aa95e709240d44aed954643fc2d34aa3897e086c10891010019298e2bd87aa90bb154c7a5432f80020cbc002c00517ca2172197c0010b7a3c0c1974959868a056c4ac410f821e105a19dcacd078e0ccc31e84150d8a099c015432f800216f419785d5067600043e383750726253c4f889a313e626e45f58970929f15ec24dce09183d0cee6c0832f13fe00043e387c30a7e29b424d833b0f8327f43f589de8ebb1ed44fd433b9d762e5c2ea89ff057e00042ff85fb067616ac1ae830f201206b421889fb178627e223cc88518390cee2a98faf1e950cbe02580008527449c4de40c9854a3bc2062d04f0fa5012e2de8bcd08da3c0c1cb8a6d09422a743248645215e15ec0ae40018002012c30690fd0002012c30680ef0c1a1f7c6c087e3046a0f747838aaf099e1b32025c1cb17120a4c00080c901de183c0e58509170a03145c388791a1e0cbc7f7804b124e12e4122841706864442025c7c7073e)) (q (ReplayFast.packedGroup 6 0x40ec84c41cd885a117207fc32f000207343ef87e30e56374c5688dd3065e00040e687df0e561f8c62584350f26143c288800d16a616bc07f89270746370a07fc32f000207343ef872b0fc6374c1f28c4b0dfa168c21a85110a1e00345568aa713e202944e689f713be005c84e816509da1e3c097813907523ca48728539124e171c114807317f20c441a480cd0f521a7c0d6859d1df21e9c5478893112a2b6c4588d2b188e03fc40a843d0fe236344d14435839a1f8c6e9813507ca168c19780010fbe1cac37e8b39014a32545938435071e16b449385c72392002423183a321321f1415186dd13e227343cb8a5d13f61ef432986c1125621644f987a71371374e1978001039a2ce464a802a955b0cbc00081cd0fbe1cac59c87e3155a2b4409a84cb0a1e11725a9c7c30f8e2d4c7f64dcb93c627ac6e2c7a71b8a37f26e4ca111382289c4f389790f4e0ab43de916d0f2e37163298dcc9b5721f42a14d8f913e40521c8c391137536068508fe295a3142409c813509962b42647cadb110e323c28e4d058e1234126abc17d03b1351e33189489a7f03f479a4d21850e1b843a64d198e9a1d2c70e8d829a0b06fc7704ce18dbe1ef4381820517d246045544bef856e024c5f74cdd87ba1f8a666c14d12e1332633181c9000932560e6832f1656000253ec5e31c4d184639487de8c1b0de440b45a18f7a194c638426f851244320e6ca7d065e0734000826f1bed09ce32f86b30b4109be19780010cbe1ccc308860d04e609bc6ef8f2b0db5073619781cd1bde00020e6c611065e073439480011f7a1abc64a424f939644b44d041cd8c2218341978001039a093a657c967161226120e6c1cd171d093e12789fc94931e9c4e3424f93f60cbc306909d065e00043068611014a32bc52485d51932093c0e689cd13e6277c3cb8cc896eb1e9c277889511da21641788dbb0c9e2dd2664c9b90dbe194c27787bd055a1e9c3c68859109e27dc4c58809120a24ec0d7828906322ee47468d1118bd29260e68a4913e613bc79489a3139a262c4dc87bd0f4e2e92657c32f13e1326619682b71f25073635981cc98af289c4d585f7132514e63e385390f85132e2d684cb085a0e3a62ac3df2251313e0a6831b1ce1123e249848f0c5d3116327879497eb196c8784bef86560c225e7c01503f52e7600b80ca8a73327429c4b618f8e2d4e12590ca9697372c3e34b2b8e6e1f7a0e6c737039a1a74551caa30d412c7e4ef89b91c0a262a108c661042200aa4a3c94715ae17da58ecab11e3a3df253ac6af0e421eac31f87df0fc2184c1f3827314ea0d9a565c14b07f92a8e330845c865f0cbc48a4a9b8cc21e52197d11d065e086c53e4a758d4219841b04a738d661eb2530c02b14930f8c7b3493d85822a4a452c68f0615223e18f89668b7f1e9478b44bb8af2140c758806b068216fc2bc902b09750cbe1978d8112290cbe197861122391cfe2bc8e08865f0cbc63a873d0fbe184c015443587ce1f7409a85ad071e0024005843518890cbe63a832e89370b944eb432f865e1f841ef8914865f126c197472f9b9214aa24dc57909350cbe13b8271065e1c9628185c11c621f1c6e48e890a610cbe197891483670a240a681b28c7f184459c45f987a60ccc6a245a38c2638922d0c72f1d29165e22e8ce888eb073c19b88a5195d11b63598af6888f129481543c99f32252219dc9d1139e3f4c4da882912d908d65f789e0814b012c11a804b014a1844000802b04371cdc44740eba2660582052c00100960294053cb39005502961ef8f3e8097000402580a70cc2198c32f80a501d604f423a40a59d36086c000804b014a182c01583c9033d029600080a50436029c32f86630cc2012c63c800d170a0e3466e8ebe814b086c00080a70cc61e443c7804b0bf217ec19d8b0f002e256405283bf01da315c015804f16a62fd210dc001014e012c10d868f077e165c223860b21f63d0a223c001014e111c1df804b18f2407c05380010cbe0efc331804b18f2249c1ca846c8b2f000405383bf01da197c33187910b2e2ba400080a7077e29b41ca892704bd167e44a8bba8b2f0fbc4694447809617ec00080a70f220efc076802b15d216f4536825f953a3aea10dc04b04be086c26886210a961eaa10dc001014e197c33186610f22012c10d802909aa003435080ed11a61a541f7425f8002029c32f86630cc2012c2fc85fb08ba086e10d8b3508521a8210dc21b00561a84006826d065d086e86c82711695029e00080a7088e086c02585ff0c1e097a23bcbeb12f111d6012800d058e234a12fc6af158244143d6421b8002012c22386af0256086c5ce802a8437029c00084470d5e012c0958ce908ea188422c836704be086c0064475825643543928291171a24f431f9124888f012c2238001027a067c053423b84760dc2223c0a719f6029c0258001033e3c0c1e383c90b2e00ac86c847709a2203409540a79d36029a10dca49065d04ae26884d50d35029e0258001014e111c095800b058a2a4c65d859f0436009409e90b30e7e117454d412b888e29cc0008447014e012c2ea8c5b025600942ff860f01d604f40069041194a168c39f85a108ea20322d1ca611639168662d804b014e04ac3078ca50bfe41040008447001a17542d18475889210b46d285c514da383c10089ff0eba42747eb895f12ba) (q (ReplayFast.packedGroup 6 0xe2e1c58eac9ac70cf44ef4d419a8610bc34f4d35939a27cc4b889f11d8626e20f7cb5b01d63bdc0f78016992b176c6d445a38c06168a631c3a30f89308e3dd8dd4965729343e448278b6213c457143af875e2dc23a4c86b123a07843a48ee0875f29bc64a41438f7e037c0a183af0bda01fc6c78826869b0a9c27b80e100f6014c1a6803b11192be61538f6c95cb1e7c72f85eb1ac52ae61998a8187a60c32046c0811d222a040464a87a28633aa52cc6511a99290627b8ba48ef717ac6ff44e597721c5c55c8400895f14bc2518c6e870f324c2728a408363268c4ef851521ca06c42ba89710a4203fc4fa84f10b622f446fc88e710120b641c389fd1caa262c1d48c3c836306c456089fc836314548728623095e277c4d189ff0a4215d43d586b31316114c4dc87a11b22273402589f509e21edc2ed831f0512065c3d083b716c60a94601895f1efe06c4489888910b20e041c18dd105a6195452c452193fe268c4ef85150c4625c48e5804b13ea13c42d885db1bf112be87289df134612bc7a289fb047a251c4e686fd0fc22a1c1ef8b3b005512be4d1898b070f1acc07f89f50b6213c4539828d16760c4419b89711372016c0a68df91a82175472a89cd050b2cac7fa427f96922afc0f1cc9d15590156581805480b3016428f40558e8a2e3c2d8879709e230440ee897113fe262c3db87e90bb612bc319862f029205140a684dd09b6277c19e80551372078c1d48fad04fe257c470851f00a20c9a13fc2b70fd21e5c3ea87d70ef61bf43868747170234444a4819500a22b9433941e3856e0cf42c88af9015b07546314055829a277c0a085db0fd21edc3d0805512ba33dc3ea89cd07520e1a02ac7a1063a05142ed87e90b621e5c2788adb0a3a147c21e8055015a1484090895f10da079c0f1828504fe34d2090c7b7024112be2ed87e90f6e16c43cb84f1120a240c480890d11c221b456988090a3a147c695843d00a2016402a8521095e277c19389b90f42048609087d0895f1fa4144832516c630f40f089b9075212ba5e5cbbf1b960cb45e540eb86820adc6118d73025e03aa767c6b3056e3e7c7d284749d9b3d4434f42f78fda27444b682f71d2222544af8b3e93bb272450c8a0d130227bc4ee8ec38ace2c2275fc6450c963aee089815c8e2311a438886c09d6317842eb89c901fe26fa6b6cd6d12c53a6e35b8b0489cb139400f829a8c1b0dec3064e95a2e627aa631c949007a0f225cbc2b7065a31e4631859110de07548cc8009172d3a263c7850f0a2200340e48d428f17257c44a88ed0f163182743c9e1137625cc50689cf1ede280a6e5c5af1ee137266e489d49797372c5608563235a1abc5ad8535158a277c5e58b929bd3194c4f54bcb92e2179c38cc7ed13fd179e4fa814d13fe176c319890115a62df44dc4095806a025211dc2b91d320e4c3e28b452076043411d454596ea34547e888390bce151438c8bcb0f2e278238cc7971401179e4e889cf136a27744e589d30fda16c461445459fa234ec38c89b713de278c31f82ad0bce11242a247199a76345438c8bcb96122f2c4dd4719994a28644de83f9055a30145b1883b12be257438c88950b592f2e0a68b09139226fc3f68de90b622f2a5bacd151fa220e44b5898112da25e44b7897312ea25dc68d82ad0fda2d9c3cb8e2b12be194c5ba871912f939f650884ef1409372e3578b6f20ee1abc6754dbb8bd636ea60acc1501fe232a65bc65313892a7e6e5896e919732dc54f8a00907320e4465905a85ef33e481b82f6941f254c5074e7180e2045c3e54e5d937e0edc4f24cb7953e32da728ca571719350615283771a81391e2e48b4a8b3f2d8c1db859f12bd38b64e085db137d38a67eb90c70f42271c4db89b50e022ea26f1c5010aba156409d8de29a8335045db4e279c4e2702654cca920b61f4a713c99d12d626dc6d989b4969b15bc0378b4d04c538964d589e713820edc5dd4e1d8f6a1edc50f4215858a085270dd05d0041383e3cc82d09b83357c6d84da79b8217046d342638ade14041314e018ade140458287af0e7e1acc19f833700de2d34131c26315612d362b785011bc6009c09d8b4d1ef9378e1fa809f0a5a00242e784429ba71ad4582406f8a0214bc037803d00122ac483d855c9b8702043d385691cad35663738eda992b1f1c37a8b989903025c7f341498b6a05225efc1dd13ed2dc63e287c3072a2e625a9c65f168f1acc23a4b19941a41546ac4ad18276186a310c7910f2610da30dc61b01fe1882556c4a70ba52a7e27884ef141d29d63e184a10c99035626484d50c9501b603683410af2378c06a484185360994134836a8bc70c640dc8a9f1811177e2788a2281db1f143e180b18b963762008c9c913de260418d814d0102188c8d68a37208203b453a89dd22da2c2444c88950bbe178c42088b101621c5c61e88251022004253ace31009503b61d488391632012c076872494c3070443188670fea008c27c85df089614f22fec1ad0d410cbe32986df168e2f7a07fc32f01fe17f400080a51fe22c0231fc9b712de0ab46e5461392da03244cf45ad91762dc417845a3a06a2c4207fc32f01fe168c000863f14c1168e3098c8081ff0cbc000863f01fe168c6f7802a81ff0cbc00085ad14ea03fa524ca49142d03fe1dc80fe951f27dc3dec7ef13f916b619780a4886b) (ReplayFast.packedGroup 6 0xbac000862302f20cfc18581e91fb237642e5803d9d2e401435986b50a6a05e42b189f713fa27e44fa89b913fe15ec2f58705007a1f046c28ee315ca06b403b8ac2807b0adc19f839d064e0b840f881e9081e00f456146278d6a0cfc37d86070c12189c01546fb81da15ec5c187df0fc6401c39884c9193a37b432484b90df51c664b88179139a1efc156889d117617ac44989ff22da277c0768b491db60e7437dc5cb0df513763d28d04895b022478143f782f2268a1f7cdf912e90e261b8836b026a0fba12dc7051d01063e424884b0ff2063c3fe420d88fa18bc07184ad1199049e4f189a1136e37c44b74089814a16bc0bc8389024e02240ce86b5150d067635a8eaf1c160b643d58563033a27845028a03137625cc8af8a0d1d7a2df20cec2d91c163abc4fb819d134227944db896f13de1e6c15284f117a21edc3d088dd11ce214457a80c906ea1f143768de8833b1c64290408993ee02940448e0b13e20834093838902f216bc12d83f7033a271c3f789b6833b30fc0ce43f793ea268c4b884f119e9096e8208520833b328466e408993ee02243598a730f560d1c2be408993f2427405288cb041a27c4093838902f216bc4fe89f513be26e487289a313e61fbc15f83370f461eb43528089120a240c48088e111da2b4c5e9851d1cae10f403b812104b60c22044c7ef11be37e43d182bf08fa3c9404488dd11c62b4c5af8a831cae422403b8d110612067412dc3dd13fd02263f78f2509b611f426e8d830ca2363428e843d0be60224844891304b502263d188170c5220dc491808910fa395a12dc93b0f461fbc84486e9070220b4487874d04b62d7c6348e56841b27c40938389014a05e42d788531576382c84e88cb1346382c4fb82eb1f9e0d1c15289f913fa27d44ef89f3041a0c4c3f789ff11be1eb43528c311126240c71c8f2507ee18ca618c79b15b631ec6188bd287ef137426d8d830fde22bc48e8939185a34141fb8d110dd2305a55dc9f1024e0e2405281790b5e27dc4b889a3076a27f455d8cf59bf2277a106c7b7041930c636e8c31191d30b644988eb1c6a30b263dc91115b644fa429c6b314e61eac1a388530af92ece1628513152529de64e87c4905326ac5088979103629dc414485393e20e240bc87f32082214a578c3b713bd214e0d889f68e2f2cec38b47f396762a5c38bc7e31ece326a31bc7331941049e4f885d5071202940bc85af18f61f7c66e87e304ee0ea41f0802b0e6a2a44398812713ee27d42eb89f2824f214c7058127076b13c44fa41279ae6239c56d88071086202448189a30f363b24118812713ed08c64bb896b12f62ecc4be41279df22bc41da814d0fde049c4dc83ff19ea18dc38b82310fe53be63cd89e913ca26dc4f587a50cb20a943dd80aa9d9328844e38a2f14662ece15287a5176535ce4d189f7106720cc4b84c7b98f627fa669c78f0f22013c1df4c7b814a26064fa85db13ed214e2b18e0917bd0e2605289f513ee3344253838d19a60f3463d89f1071202942d78179161e3344253838d19a60ea41e683c70686174c0898417053227e44c0895f13fe13c47f787b71ae61f6c3f490e50ca2214c4e382a50155260647087d797a2268a1c4c9f109e202940bc8b0f19a2129c1c68cd307520f341e38fef0686174c0898417053227e41c4897f12d225ac4c087050fd20a943cd87b70bb61f5c6da895e871327c40528b0f19a2129c1c68cd307520f341e383430ba6044c20b829913f221e468a838912be27fc4fe87e91ae50e267f78179137219444d184f1054a1e6c42c87b713fd0cc61c483309cc30e347818cd105921bcc669406580ca0032727c001140e287440585af1e0512fe76484bf0019380e15b832d1c9e009409c81db0b21377e899815e9af30884898465b8cb635e266dc02b03b242e20d2c2490349010e3c9804295f7197c3958afb1bbd329e2ed8a04991727dc63dc5db13fd2cd67da86a3104a2cd201ec03d1cc12dd668d87d0904b04f463d46fb993a46a437d471387120f2c209454599b61c4c412408d8f32346c3e688391916345404683f922be15145ba89c10fda26da5bad1cd16ea27a44f386511e212dd63e68e03052915163e68d1511961abc5df83110a8a2dd44f38e031381023646587cd1a2a1e6468d8c8b0596329c4af8965111223b442c8809100208d419d86511c4e02344268eed0a893aee3cf853d219e27c2322cebb0c893bde72c8ac71cbd3bce3dc87bf1de327bc07f89e495f72bec36d4eed8d5e1acc7554edb9b2a2f8476cc02b0c0e3c2a76ac3cd05913b0e8ac8f549d5b265c19b89c49ceb37746f38375075e322c73b8885149e1e641658623139a277c4dc8e7522da2e4c3d54e7782e603244db4e75949e02a428a89b922da2e4c3d783490d6600044fa89b913f213c43df87a522c137fe16590e506ee0b3c3b390cc9bab40443f084d50fc53746221852e9b9700a41f74d738f3a1f646b987d495b315f456c4d918ad230a24e1c97d143e27142b484f7185102364bd8a311426281c4e1808d144935ce3db87051441197678d868882f30e4c3e3865d02f203fc533c5c1009519761c987c50f8e129c15c80071ae6299c010865d1b1f00fc6bb4d738036045c73a417987261f143e384a7057239dc11f8c87004210d408b81791ce90e2e15c839307151f663ec87790fad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39b42d786dd0f9a0b642098c1503060b1c37e872117e63f3c45d878d109e216442d889311d62bd4440892d11f2201c400916b046a17546f687e307520bcc54f9175141e40dc3608587202908d63208235067641c444186c3175e283a163c7e1027a1f7a0c1c02b0c36184205fc2c708260b6405f85e70f561eb408c86f9190e1bb45cd84b9168a15f41a2833919261ca401589b905b2321c4d18927054a060a112ca07119a26320c1cfcf0f9a30545f98e6d03061f8c1f08224830704f40c1840a882733b4548440b9f9e2fcc73682258c8246120c1c10d1d0a0db40c18224858f046437680bf0bce1eac3d686f9190e2d14089810d124e2e6c25c85af0dee1b740d88fef14e20b1c1a28575119634544ff89a30eca38744dc82a508160edc5c4440b97e639b462c8f30858f27fc3d683490826102c81883a90f5615f47f78311058e38b44fb85db135228744668990881747dc64942c788260ea48928713005633b416384ed223e027c2b084c5155e1daa163ce1d1fde2fcc3ec82a306e208041638c590fb50b1e4af895d11c224a48b582a5081506c608c86ed0bce1eb418886f9190e2d140868927173612e42d786dd05ae2cc480081b109da177c4fb85cb058e27e44d189df1cca27322e5c2bf06da0dc462d81851c7506c64ff81b1057e0db41b883a9040227dc4fa85db0fee281c2e58a088fef46bc29047d993fe38745388bf30f6727dc3b6ce6d109e2a0c33987b3219906c6736864113ee273402f867722be0a9c3b640bf82321be405f8b3105ae179c3d58c87173606c42be43cb879628ac3cf8a10879721541da82c70f3e269c77d8974876b2b9c4d941b18df2321c5cd82d913fe06c44fb42c79312260c4c38967131a0ec43f68d9c8363277c4f887ed036102fe2f387ad06221eac08c8b450226043437c8c87124e1bb45cd84b90b5e02fc1a484130afa0b64163872307963ca432089b913ee115c73689f1076a1ece4d1876d8eda265c4b387818ca602aa3b6c19715c625c222bc7a113fd0b1e649802908b62de4350866303b105fe3299174817f1eac2b187ad1cda15d405f88cb0eda1e443c982a302fe3c041638e71001a112422b8c930dfa1c843918d15194a186409f83a913fe1e0470e8f308f031e04564883a8edb1db400586610f2a10bc738476d950e1db43c78663018e00323b6c7950a2639c20bfc791226e2a1c6a1869b04ea05fa2f3c7ab0f5a046437c8c87124e1bb45cd8b450dba2b1419681790a4a2dbc68285e68c833dec4ec87bf143d179e2b185af1796179c32082a3207606245388fef17e639b4339890f149e438a2f3c5df0eca13c44f28a1b12ee1fb42f34765a2be42c22efc5df141919067f78bf3200a39b48c2460d9c9e25ea2e5c7b50e1e1f6c8858c24881726bc79e86c2872727144f58a2716fa287a1c5c3bd201d0ca65ce857c85731ecc5e741198f861f1408c87ab05720084121876d0c821fda15cc7ad0232007c19485cb0b9e127c2058765011214941d34109936625a44d089a9133e269c4ce85eb161100fe36f86ad0fd62fa4679876f0f6a24e44948ea5189a12343bf893715a61f6425b8aa9113e15fc2f885db0b0e00fc10283570c1a291201fc6df0d5a1fac5f4893b1226194c679876f0ce606243d0879f0f6a24e44948aa904023af401f89d1136a27542b98b06807f0ae41c98e4306e200fc084838a9d7b08f44d14e8b8c061f7c348855e96373d5400e81131e7108e60128238825b0adc1848b1b025a377a6f8c4fb1be139ce5e987e082b7056c7c748ab852222aa6f8cb831b2a37c2738cecd0d35371e1d88c951abe371a3e5c39d0f95036e1bd80db06ad2ab63e38aad0f8929de1d28a769cdb1e5c4f84e4180ee3f9271acabb0df537c6303802a9adb35b46d44c7f9e1a3c3c63f4ded934e34942f080ff136537a6040831d17da2fdc55e4dcb88b23f1a16fc2df1ce1333666689de98531fbc6144dab9e0e1f7c09e861a9ae71fac61b4d67867a348e1ce87c5021f0e745a286f90ebe043c4ab4b4381022d0c6e146e18f86359c3e2432b8ee61dc437082030d850b8e03482e280c30184171c32b05c5341616c857c9577181c55d42fd962215cc30185a30fe62cec17e8ec298d31adc3d64c3f8fc61f848b18bd389aa186a5cbc6b723c90bf658885730c060f943d787df05fa2cf6557855e853b104420b826905392b66359828c9577182401543698ede1dcc1b44a8788ba3e5459e4a3d9b56216a50cc00b0cc6350a38fc71d0e3e00aa4a9c7971cda0b4c73982cd05560e0c6f948d58d5220646918df28e0f1a9c3838fcd0e95233e0138dca919b0c54448c2a516ca224453f4877855a373467c485398022d8a425c53d0a86175c4a9483787b23902416c2890d5a07823feca6d0b9e3a62008c62300220e6c3598ad887370cb4745817902f62e5c8d241e9804e00a41f64011982a28640bc862313ba004468a416f947a0e6a01cc651087a10fc48f84f10f6e1e74658870511aa21643e8816f12ba22e449482370b1600e425a87f910ee233c23786df198e2aa45d78250807b1acc35a833f007a07a4058ce970162379a313d1a918c507a65f985351f9e15dc000857b0ac614d446589f113ea26e43cb8718807b1acc2bb80010af6188c0bc833f05d60adc31381e91d8a068c5cc803c83d31acc2bb8627056e) (ReplayFast.packedGroup 6 0x3dc43d68119168a1f1c1d087ab0af20d242bb831118e61bb436e808d13163dc44d18e99139a277c0cb87990f8e0dd46338ad7014502363278bf30ca628d427d8721011a312a051ce65032e1e6433c843913fe27e429884fb0e42312c3c7808d82560e1a045c64106221f3468a894b011602344f981970f3219043cf87d5014627944f589cb09ee194c127888518cd028e3f689f6811b1f344d489a70cee3962045c993131e26243f68b3e806f3abc08c80990f8e31cc7b88e990dee022c27682990146022c2768119168a02643e383a11d323abc05f86ed1ee2042c37b81110bbe260404c8e991ee204645a287c707423abc8a187ad062202fc41c80a301161bb437b810b09da04442ef816d0f56158c046877d200a3ca4639837501ea067409f82f305e201dc0d680370fb605a437e8cd30d3900de01b88390bbe05b43ba8f2912be2574444889f100206c46558e870b6216e408f84f313ca26a40c780e482d3177c3be87db0faa0e4c387915f09e2287209fc8391e52224c44a888712be20043ea8e870b621fb44f2404f809e0032088c1cb0b56169c26684830cc231b2051c08b0f56026474c81190dda15cc2bb88cb160217fc00085fb0c761c8c5bf802a811704645a280990f8e0e8474c8eaf017e20e437690050f561eb418891431ee23ca4088837501ea022c2b98577194a39b409f888510a2028c65b413fa00a20e47368ca51e5206c405988590f1a228444d83550b524634132818902d208b409f899d1cee25aa09fc85911420d541ab878d1136077c36e887705e645d40d6811f006a0ae43b086490baa37cc79886bf0a8a219433f40a39e52293c0bf8850811704645a280990f8e0e8474c8eaf017e20e41f486ed200a1eac3d6831122863dc479481df0222042c1ba80f5014615f429a89ff02da1e84045864f17e62de4358802b0166221452782f305e201dc0d6813f0a961a7a059c8ff0ca627ac4be81731411022e059867d011505b67368f29136e27044da87ed1a25022e73688391e5221643c6885b114222c457a889b100e0a3c40081b105e60bc41ab8355006a047c0b682590382218c433884710be20f46cc808b0afe3a1c1328bd1045a066a059ce6d1e523fbc000878d10b6210c57a880710023a1c4d189710166277a147ce271391099663389a2814704645a280990f8e0e8474c8eaf017e20e41f486ed200a1eac2b187ad0622450c7b88f290222042c63986f718ea374c14c81091a2a18643c785050a0e00340518799027e0a3c5f989b904ca2732147ccc90b2d099665288590f1a216c43b895f113621f40d685a922ea28641c59072817f1eac2b187ad0622450c04c8f711d323abc08c8b450f8e044463983a106ea1bdc37686dd01fe0b646ea8265030602fc16386fd0e422fcc7e7829909da26e44e68291051e0ea48f383ab0fc61e644f589e30baa248214cc5311d063ae4636428f8c823ca414787990523269c4d58d2513422c244b4428f90b21e3431f8877114224ac44d888306ae0d548ba8a0f02da1b041018bac84cb09943aa87de84cb2aec31d828e846b3ef4112cabb0fc502fe3e682d9182a39b407f86411baa3ca40c182c70dfa1c845f98fcf0f1a216c57a889b10fa06c48c680bf0752479c3f18e770baa269c5f6899c817f3ca43208e6d0f1a2bd4400889b017e031c2d889a9137e283c5dd41b1936a184c4e740c78c7e272a05fcf290c8239b43c68af51002216c43e88071136216449588f9044a45ac42582f30a7608d204cc1190df22e6c64380bf0eae026416c87e10fbe0b1c3d6840904d2186c14d80891d5e375204cc0bf02321be4643892717360264063808905323abc3d585e72286158c04640c782321bb437c89270132321c05f8b45021a12e436e80c70362179c1328ca317e6232c19d89b3144628d43dd829086772fcc4658e6d1c3a22ec48e8291135e260c4d6899d0d5235c2148ce6d109e2a0c133c98b16ca27e2132c2a31e5221041b684090f5906c60d880c782321bb437c8b9b124e026468a8c87119602fc3ab8e6d168a045c08685af177e2b045e5909d06220a4414d826904ce099452b86a11d0a193c3c787910cc20df42248641009e031c03b833b0efe446c29e88f3108645f402f82a70ced0cee73683cb147a0892148c3111a2a232c1998409068a32941648f290c82089419d829114560ed4506433b866639b44ce89c11b1227143c089ba85233ca4736829117da23ac4798adb1176226c47f881b20aa16b2148c96d12fa0ef432985a110ee11242fe42259cda269c5008a1112ea20ec0554099823202fc3b08757168a044c08686f9190e249c3768b9b0b5e1bdc36e87ad0f56179c188857506760ccc180829108120b244dc89ff08ae089446c809906c21a8434d818103b108963208f29044a102c4fb4225934a4154112440b934629c45f9840b09e21db2205ca1f143a145c4c8409991e2121c66f802b027e153c04c83bf0d350cee2f381190df2321c4938b9b0b5e27fc19d898103390cee3d585750bce1eb405f81190df20a6c1a48029004a09a40d88fc1077e295a05fc1190df2321c4938b9b0b5e1eb43d585630bce02fc8a18089066e0c0419d808d033a26044ff408d919634546528109011a277219dc1190dda1be44938c87173602fc04486410bce1eb419b8f290602450c3d585630622)) (q (ReplayFast.packedGroup 6 0x262c4ef89f513f227cc32887a3023204044e687bf031e060c8c889b8836f0eac43b41839f923dc41a08ab505b205b401b86b5056e13ec7c2829b0dc2127c3b487270306401c5f74101806e0b644f9816d13ea1ad474e823b13ee175c0808cdd06720afc1ee830902763e1a08cc0370d5e27e4328800f05b227cc0b689f513be1ad44c5851504aa1a944b890cf064a046474e823b1d3227dc4d185af032e2f4402d8c1311ce2bd44a94119806e1abc4fc89f30f4605b44fa89df04aa1ad44e687bf031e41dc4fb857d0bae2c1c69a400f8a2a05b401b86af13be27d44fc89ff0f3a003c4b8811917be27dc64585b10fda0534290863302f224044e68ad31929046601b86b502da27d44ff87b70d5e27e43ce82551d3a41dc0c7400f806e05b44fa89ff0f6e1abc4fc879d04aa1ad40078e9d156a063a007c0a9006e05b44fa89ff0f6e1abc4fc879d0ca2277c35a898b0a2a0954352874513ee322c2d887ed036e0d2c11d81191346114c0cb89f3213a304c38a88df087a10fc00784e11e4a241448188e111da3634693400f863e145473688d711b6205c4098283001e079c4358adb110e363415441b793be27dc3f689f90f3a19444c58e6d139a063c6d48c1112be258c4f9909d11da247c42c89091ada06dc15a82b3097909560b68255051d0a466538a02851f1bac4fa4267932213c44c6426392e613c44bb4259803e006c2e986ee821f0c9c15b810f05be310a12acb0b04aa09642b784ed006e1abc4188b0700de04fc3d7826305f22e843ca8c6b1d7109965098bc3142909660b6822c84ab13b40b68b0b04aa02dc116c22d13e502de2bc8c110f5e04042ea8ab115be02dc296852f0b9e146212ac0370d5e05b411689f316aa2d32127c5590aba378c09d83f50a5d08b627b89f48397040458580370d5e0a940e581011fde093c12c822d0d6a095212cc9ff077a273212acfef054a262c18a8a7f13f1093e0b680370d5e1ad474e8f0319a216bc36e86ed0ebe33bc18883450fb108b608080370d5e1ad44498911045a334436e8266845b1e6401b8893110e2b6c35781cb1fde0a94080816d0d6a082c6ee8d4b19e242744f889f70b5e0dd44e6898b1b1a4344695851d13fe353418a841f1b25072e1528799020205b401b86af0d6a0b645858ed51f9e232c0e5889304163774376871b16d233c43f082c70c3613341cf8f4884172fcc32088ba83970b640b68101161600dc35786b51daa1e0c15286a503960ea41eb802b09561c9c5488e0d098e13341058235045a0c544c5422da13a232c7e782a5202e0bc41798f57010e08b48128a06846b1bb47a4422d854a1e645f986410f1a213c42889cd15ea2a0c46e89fb06fe34ac78886e5104606d44ca41cb85b205b458588cb006e1abc7e786b51daa1e643f187e1046a135430d87530eb61c6c09887c317e6190420a85af10a20c441a288dd13e6166c5de4101806e1ad4357810105b204667f789a31316277c4dc89f913fe1e641528197062a06e41db8e131122224c36e888717ce1f12080c16d006e1abc35a8fcf020204fc79489a313e627344fa89f921c61e6427b87bf1c7904064f881cb1d3216bc01b8e9d213a0d2c0b688cb1cda046405486af1f9e1ad43528745134627cc4c589df137227e44fb82a5062a06e40808651087e08b44458885111a2a0c4028a8b10a2201c5b28e671dc21aec8688254845b10fc0cb819316a20b4c618805710d623520e5c16d006e1abc35a89cd11963f3c4fa81b18f7e063a0cec9d1134e278c4c78af91425063e4d189cd1316277c57c89f882ff273c4c68a07134a2be44f0416d806e1abc63a8000823300dc35a83490f5e04642be88cb1d3a05a669a89de823300dc2b186af0d6a1a942bb813f023237540c182c70dfa1c6c4fa89b913be27344aa86410756469c7e784f7195e0a445848af912f504662b1811913e904fe3fe8ba082333f3c4e68169027e27bc4c4811913c504fe7e789cd13fe05a469d8f29027e039427b805f18660a520b4c9b7133a26144e08d1f139104fe41c89d1142225d41fc89a713c626f46e08b62823313dc6f4897082231e1c41d8653011903963cc89a2817f262c4d18197104e27da04cc3bd1bf902364e289d9132e37a44be408b832e209a01bc08b0f561eb401b8119168a02643e383a11ee23a64376808d017e15ec2ba8339182a27fc7948e6d01fe37543208183058e1c845f98fcf230902fe1a480bf0afa27fc706823509f6254205fc2d913fd023604587ad0f5600dc08c8b4501321f1c1d08f711d3202342b989f70aea0d2417589f11ade1fb48e5408d8f5a02643e38f71006e0464376808b0eba1f3473687ab168a042c1d08e990dee02342bd83391e52329405f80e510a2268c4e6898b2326277a072c4ed0222232a05fc8ff0ca627ac4ec91b9144d02363d680990f8e3dc401b81190dda022c3ae8b4507423a644fd808d11960d241758e6d0ca6268c4f989f1139a35bc3cf8767054e2c52046c08b0f5615f401b80991ee21eb408c8b450f8e0e841a48e990dda2c04000808d21ae18ec1348b8c811b2cc40458119168a02643e3810b1d321bdc3768b010bfe000486b863b0bf6217472885ab0cc2120a045c7ab0f5a00dc08c8b4501321f1c1d083751ee23a643768c750ade15dc2bc808d1b0a022a051c9e50762274a046c0370132) (q (ReplayFast.packedGroup 6 0x56c2b986030b461f7c12c8f3b09a608ea12cc6031ea63c84808909482b71424280812303a2003c0ad83dd18fe06c212acc0f131508ee7fd855e83c7078c29c415b8246056c105c00f0771056e0c181d102b62a5c786823b17e6082a11dc501024614240e8815b152e3c3411d83a90f0a27dc12a89a3011227ec4ef87c70f760dd46be897684ab003c0918183069231a2105c1830a0214244fc84ed047626e43d289a31cda0a9442888dd13ee082c4fa423b8a0227c20adc5010246060c28489f909da07441d48e6d1e52056c4f08a0512e6280c4dd89a5139e36c43df87a50ca216620adc9f9139a08ec328815a84773bcc3df8977143636744d4415b9e5239b40ad89cd12e208ec4d1415b93ce056c4db423b9b3a27da0e8c1d10c2a1f8a0e8c7e303a2048c52187930f1e151c30b802b0fc21eac3d78d0d03e60d2211cc9c11326289c85b8a2883a3143428587e30c2e18542a981d08307060c38b42359e76116c5c041cb88b6027c2af418382462cec79d818306921ebc2a3812303060d243d785731e8a1fcc62589f70a12140431181b18a72078c08c418fa066439a0c1ca430d663bf455341239d2606c40c785010a12290c3c984ed0f1e27dc11a85d50a8e185c30a87ab0f5e00ac352831106862f841ea87830fc21bf41388d0d031227d40918a0912fa26bc4e282a5104d048e73687bb024626b44d88983133a388c76a8f2882471eec09189bb054a060a091c7bb1cda16c411c812322d6196415281ca84732374473880711462bd411882371816035c1b98f28846b063c4dc818f0fc60f5c1ea802b1e1a37d428081b113ee142427689f90c823ca473687a517e6214446e8223934627d44f8820b97a225c20e5c7a51176214448e88dd181242944b38bd1132106c62868d95162215cc3018c851dca2cf20c7cacd0a8e2e0a0c5c97d20de25ea0c1ce6d141626345048a071c4626ea0b6c52113e1056e4b789a113ca27a45e884f10f4a062a09fc84d239a2682091c97b143a28947df89ac81a70adc15e8fb51ce102fe2348f64817327bc3cf89e2816f197c6fb872b18a204f430d8dd51a1213445c04037801e048c6f2400f801e2c2c069400f816e003c05c8037160e15bc4f8403781720b64007825502da00dc35786b513ea27e44f889ff027e1edc3ce818e8173003c05f80b8821f1e64153885a8173003c12a816d006e1abc35a89f513f227c44e689f30f7e1e8c5aa818e816f09540b680370d6a005c35780b9021e034c09f80b71f9e03444fa813183622732087c0b9001e23144f840b78172140405b40b981722d5406941018ade093a069c00f13e102e600780b9017f04fc4f840b9806e1abc4fc800f13e209540b680370d5e1ad45a68fcf017e26144df89b50172267205fc0370d6a262c01b86af169a3f3c3288f2904aa05b40dc89f513e627344d1897101021efc3cc83151b9a0bd205cc7bf15f22c2c4ef400f84aa05b401b86af0d6a1a9428a8e6d001e02fc05c8fef0202043c74e8ddd1e52082c449891d1d52034c4ff89f913ea04c42b987af062226e41de8a7f131504c64fc89f31316433c2f5808d1ae226e2069c10f0172003c01b86b5002e21e41a289590af6034c09d815a821f040405f80b9001e09540b6810f10f23454098410f820202e44dc8aed006e1abc4fc8651006e095408080bf0a2a27fc05c816d13ea1edc3578fef1cda08d2080c037001e1ad46b340b9801e0ccc01b81010f8a1f0c6ed8037001e0ccc08087c3159a14540b686af0d6a02e422982390dc22a7424f810f1a8a153404e854f005639e426b875b0829043e01b82550172114c05f86b50a2a003c19986af165a043c4ff816d0202334468d8fff1cda0ea41e881830dfa1c7c5f981cb044608d642d880702ae27da111c6bd2231072e68d85151cda3cc43ed911912be23840abc9710fae27d2080c6f70ebe2bbc37840b982da1454007825906662b3405f80371a2a18642be810102ae02e405d8093064e22ac01581cb03061bdc3af8aef082d072e0078333115600dc35780bf159a158c28a8e6d02da1ad41648411082a2bbc3b1875f153a088c26b8bf30c8227fc22484610016076c2e18f8b13e5055e080800f066614540b680370d5e1ad40ab87c30dc2060c24f90511a89055e0078acd0a2a15f45a28157006e1d7c00783330a2a1ad400b8bf918e6105a0c1c00f0a2a05b43e287c30dc210146414101801e2b3401b85150afa05b405f8d150d5e328c2b183331cda095435a80170dfa1d4c3ad8abf19a21f143e185af0306040438e8bf30c8227fc0e58d450752101c3ed8bf912be014448d41cb8ac614547368077017610541d48f310fb63b5c88d418384ee09d445580bb06190406015809307a2351205fc00f006e1abc35a82d90f0602fc5c18e491be217e43938ad0817f003c01b86b502020d14691800f0f0602fc0158a9105b2175412a81319372072c4d14101806e1ad40078ed502da1e0c05f802b0e4e1f8428a8e0d04b22a4426682350c82040426382d90d5e3f3c12a86a50afa1ebc597831108063f6c79487c70dba16bc3d940bf806e1ad40078ed502da0b1c1eb8d950ea61d6c3f18abf02623ca420a8311068a27d405f897082331f1463586e0820305b401b86af0c9e2fcc76986ed0e3635a4369400f801e0b6428a8e6d04aa05b401b86af0d6a) (ReplayFast.packedGroup 6 0x7607f902d194a142400b8cbb00e60244020801c80e703fc8168ca50a12005c039801d1e3e023c2658558811f01dc82085d513be03b451b89c703e626c200ec55b1bd60332008c00f041e03fc0258011003a15ec3d78b5d068a14e200ec08f041e004400e81ff0672003c00080ff00961e3c3c9850f0a2200340ea830b060e024c11d84eb03d242e45c391b2847711742149066811f0074008820f0002023c3ca82b70475023e19c8791077e023c185868f0f5908ee007820f0f2a03fc02587c70a722bbc1d08a9d18a507fe19c80010a1221e42ba8ad9012e28fc0f78b6b002e3f9c3468d32803b03fc107804b0022007443c800f00022b644fe80ed9072410407689fe803b0044107800103a60072088c839194a39b40ff86531a7a044210ec9b9055a273200ec0ff194a083c0258e6d001e05b410e8b491e52273402f89fd044e305400e42278fd239f43f489ab13262e94513421d81fe003c107804b02c620e48208ca5043a27644ed89cb19e6261a10ed041107203b40ffcca51cda28cc4e38fd51fbe194c602416381fe27fa088ce3720ad03b64ef89fb1372262c3d08cf280430cdc7194011801e083c00080ff00220024010804b0a723f1458185110f861f1c12590cb1fd630e46a383110b56035c0bd864f164e175436e837502da03b48488ca51ac604440b18c1513b9058e5c787eb19fe2d5c4ae889f19562732088ce6d146e276c50b897f138e3f7c81140eda08227fc4e68e2912ba25944ef89f7113e20246558d9b12d500860088511001e083c00080ff009639b45c28b0f0dba32743e38b49164e0dd45778a9d0b56314c06b8f1f0f2a01c40109091016b27fc7fc89cd00be43a44fb402180e2175465289ff00e23ca401089cc80e30ccc45282d68043193c587816d00e20b5c5c7802080e3193c0b686a50d1e0084199830a804339b40108293016a0ef465588a1113e244c4ae87db0ce6065c3ff40219cda21644508cab13710046007820f000203fc025821d077e00445c28b0f193a1f1c5a48c531c3232ec3ca850f001a27cc4ff879f00e200844e640718f2a143c65d8f7921ae17ec6868a648043003c4fe8e6d2386017a00eca35136628dc5d2899a8023003c10780ff009614e410e800f041e000407f804b003a01c462980110476004a00ec01d193a443a008c21d041e000407f804b18a60044009c00d0a1e2a6a008c7c7041e01c4000821d01fe012c6298a931ed200843318cbb20fa13b40058e6d02da0a64352801101da44e436e84a10baa17ec2ff8a5b08ba07fc01590670ac6329441c89dd0d161bf40c487db02222f6a008c20f001e000400580ff0096314c5498f6900420a6422286a509da198c65d80131cda05b482081631fa20e6c14d8ca51072089c58c8dc900220a1425486dd0bca2fe418882dd018e061c0d6825f05ee17840888876853703fc0128c7917b90a66007820f000203fc0258c53152613b43318cbb00161f0c25091e50f560a6c82080ff041e012c652800f16320a646e4429ba27241e42fd85968533188c2be425f937a20ec12f428589d2009c2638bdc84bf21dc4e8423b867e28ea10ec7c3001e2d82107c1e1122907ce3d0859e82db05b407f900503c303fc53380a50e5e1f1c2bc8a6d04be1c920e9c34714e5072e3f18b390509060e14481b90d560c4c3c28779030507167818cd1079a129c198416d838a05b450f41c58f7627ea0c1c1971542078437e88690fc2293c1d48a7e808b0afc1ee8cdd0fc213548b1873d1eb609c45288373072e0114078409f93420a9404f416d8f7627d20aac00f183d048e04e8a430f260ce40918b7b002d027e4c48e2313d5013604e85751c12027c4fb800f13fa027400b81231372262c0aa804d13bd055656a800f05fa1ada026c9a3013a15d43d783110a02142427a800f1cda27fc15287a1076e3aac8bc83751bce1f1c5cc804d215a4762091c5750a02143419c8c80813f21e404ec09d13ee048c4ff850113e214244fa84ed14861404091800f1346027c04e87b70b62176c0aa8e6d1066237447188e715a62a0c57a89fd0fd225c44c58ba70bee017c4fd8a69139905562d884ed068620cc46e8ad302aa43a42ed87b713f23ffc3e8815b8e0a27f20aaca43154e1524719409f801e027409190410a0205b44fb809d801e02742b987af06862b3456a850d0d6e055404f86010305027e04f8a430f261e3c01581d3030e4384107855117323d5420687c682ab06ac70c91c4813f009c0aa86051ea9027656a809d0c021814015857314861e4c3c7809f0d6a07143d781f3030e3fdc10e820f173214e204fc00f0d6e027430086050aa61544286850b1486419c7d18c9f047502762b9809d03962b5414c809d0ae6143428586b502b6157c87a809e853315cc3d58573013a1acc0e5423b8ae6072e1a487ae8307009c0e5409d8ae6048c0c18ad5013a0a647d7845b047505764d789a1136200fc4d4409d8d5e290c2b98c9f0aaa02745c0815d01ab0354264864485331abc2b981e9052b0574141c12f1ea909663c9878f168d07460e8896f111e25a20e8c1d106460c844c441d193420c944c141838ae6142c3d7833702b6157c04e8183001e05767aa8b1b02b9060e2b981830c8e3e843e341838ae61eac2e6815d0c96138c35b415b88be13140138ebe8247142c091818303a2)))) (q (q (ReplayFast.packedGroup 6 0x12867a28df707a602da23ac6b308ea3b4416082b7002a004a113c65f044d127e03080d0890f0cb415b81d5090d127615b893d0f2a19840064487860e2b0c050c139014110d624e8434812f15d404b44838ae23dcc74b44799d222d9c2b485e10f1511c62ed85b109e21a9c3f4825b0073257c47080390a39118642888dd0a3d117e2bc87b088af12ec00042ab8556015c169429f853e3c3c11244038d5a0a245dc80fd080620846ac8c5e88a722240b9444582763e3221ac4e7098a180456f441380ce1e52206c7a51969102e3cc863088131e9461644078fde1392202c797191d100e3f78d3e812f034c04b42558fde095202ac51500a9061e3cc818682c71e640b1404581fe01121fcc6a70e910fc66c089d681571e6c05543e98f4e22721eac7cd220d0aa629a82a8879f194438343cd8fda35b21e5c00f187d07b63d081ec866b194419a43c98876295201fc701007d0efe00786b6877b1e8441f43b58ca219721d2c6ad19c10e8e3d18bf487434464400439f8f4230121cdc7eb19e5096e3ce825a843b1cac10e4099855a02621c9c7a511990e3e32c871087171e9453f43878f3e36ea1bfc5031b4d0df63f68c9486c31424744433b8ad2313a198c7a714f90c9e353908885c70adc17143258f3e3a0217ec6a709b90be615f883685ef1cac5fd40f199f60042033c50501e10036033800c81cf039c006406380c60032078c50700190126024800c805b00b40064009801203c2003c00701e1028600380a085d325fc4b789671aba25b216fc5b108e10b763e8867520310b664f284f113c10b0e50986ab131d0af65f082bd1e1a326a15ecbe10fbe1f8c3988c9085732fa44ef42a99f9e26e42a0808112e10a7e78783e51db10a6e19e829c853325544b78989063a26da149c9fd13ee27cc4b889df185226e2142c25f07c20f7c76c4269963e273212fc7e30fc21ccc55d42518bd626f41db89e2849328bc4eb8a1d132a25ec4f48a250512371a11dc5db143903ae20b80eb0821045e08b80ca844f34cc6d6800c842314d431185d704223f5210ec65f12162bea075c2691f2d025e04b8339002e2cb40758fe6842715e43d5421181fe28820ffc341020d034600b8c1101a1075e2b8839514de321c3e141a98f6e214a0d1c3a512ad06867a38010830f0a940cb885108f1058e15281970d01044632f872b1bee3fc462880b7058e0f7c66d861b099a2aaa083c5790f5d03b62ba87aa81a70ce404b80d30f262ddc52140d3867215d46bd8a3f08b6034c09e80ed0f22084a069c73b01a503b62ba8a3f08b635ec09e8213155e0b041618b3481a73ed42ab8c9e819b04f41b340bb917e230c43988210fe2006412885dd09fe053a035c06b1bf502d614f802904d62a8c52b40138d660cdc0094091827e25ac4ce8321136d01c64e08eb1137901862bc83471c65012e3598337127a0054009c1fd173e09040d44011841e0044493801301220e8c02581a3067e3f6417482bd1f39012e1078011124e02441d1806100e2004c2de85c7001e000407f804b02da02ec06980cd016a03b42ad85590b06132a076c3a30f52189a069c32d056e24f41e487950d1e3d3a05dc013041e004404885bd017646ec008820f001e05b407f804b0b7a01c405d80cd81fe41046528b1913fe087406640bb8122083c00080bb0f22030e15d80d2817702ec05a820f0022249c04883a300c2000454980c30052116c0ec86cd099e1a82061c20f000232ec1df8661016a00444938091074601846c7838e817702d41078011124e02441d1806100e2004c00080ff00960cb415b817b127a0f2439d9153001207a41c740b5841e004449380910746018403880130b7a16bc007800101fe012c0b685d50c1e182c01580b5065a075c7a782b7127a0f2205ac9ff208238a44b1890913ee077431980ed13da05344bf409182c601c400885bd002603fc0079041041e012c8e589f080e741044f68a371496276a038c013002217142de8927001e083c00080ff009639b45c28aef048a2c3c00e8333067a02d200ec417081e04bc73c4013802217142de8927001e083c00080ff009600740098b8510f21ebc5779029047e092412281d3082e103c06180bb02a63c1403880730f26041c04883f1206244dc63c838e81231e4c1e78d3305820844006407381fe1e542878511001a08ec0c381d5206101c60b689ff1cda1e440388f29194a273402f822713f9004e00e8011124e083c00080730746004c3c891f1077d004e008892700e60e8c1078001003a01844ad879518723f1481480130aea3ed42ac85950c41004e007820f000200444938073074601843ca82a3002616f407f9041009605b4652809113fe2c64066c0ff208227344f984ef022227ea048c20f03a60002030c7930a1e144421a81a10019004e15b8bc500c206840094073802216f4007820f01fe012c03981ff13e227ec4ff90411cda023c04889ed13b63f547ef89b11b52194c8ad40918e02194c81f89a2811f1e7c4f94073802216f4007820f000203fc025816d00e62b644ff80ff13f63ca44e6904113e22974088407380e63fe40768a36803b00442de80ff041e012c0078345068e0ce41a08073194a15d400e4073a08240f200ec34106720d1c1a280110b7a171c007820f000203fc025816d0f5640b46528509003a01061df868d0e71) (ReplayFast.packedGroup 6 0x37f200ecc87097200720d7c029014e05e453b8b131baa343c3e387c505360cf400ec245003904b637e89ff058e1f843ef801122a20f4c1ee8ca100562734268812d13fa0ce44188c1504622e0417f89f513e6029c84e82310d6627dc73686fd0fbe17540b689fb1316277c4f88b230e06251c2d889a31292014428f88dd11c62b6c45181af1206053c2c5847d017d04b609686b304b5097e03f8e6884b708c44fe412d8dfa1f7c1639151005613443f083dd139a32841e986b7170204b4033817b13f627f44c589df128e268a096c0a7002215f458381b081d70adc09680eb07a2377a036c577165d01ae1a0857900da01aa118c9f90dfe27ea0bdc49d02f5089e15f8a850a06316c6d684bf22760be42d58ba300563ee43684225899a1b6a10dc447044e116449a41698cbe32ec7e2847f08b2111c31041558f6a1c0475240eb873a03ac170413f8bae178477840c184b62ff4658404b84b2012a057c7df0fc20f7c6504095951a0e2a026c3f523163742020c57316ba21e44fe80a90ae614d40538623009a2b5429f87af129e382c1888041015e031c73680c1139a3ca441c87b9027e26844c1899d0fd60a243d083530736227c8428de706ea24fc1ab88b1115a225456983bd078635cc5928094827f27344ef8e6d0fd603567fc8eec818315cc5b881e1094a0ebc82484590ab234e406040c7814e27fa060c4370c021212057c5730ada1724060864d086a13f2053c0af01aa1cdc55d80c7156a029c597873520ee0a543f140d5818e029c3d7833f02a9031e05780a7018e1c8439b873509c22aec01580270505031e05780a70f56031c3f1827701aa1c9c3ac8c270055035605387af0f5602bc4a786b706860a5401380d4818f02bc55d87dd0e661ca409f80a70f5e1eac35b8337129e031c0b489f112e227cc2b3823082d3253c01b413f815e2aec394894f0c12029c3d787ab0d6e0cdc1a187dd0baa02bc13880c701fe00dc2e68b99027e05a44e6839515320dac0048a6a82d30d2c0b440c7814e02bc56a80c70c06086c39b87351d1643cc015421b814e02bc56a80c70f5e180c31186b7067e013479940c78c061ca439387590056192c0978b10815f381c05380af160e26e405780a7165e277c4f980af156a04fc10d89cd014e1eac3d7833f06220efc7f8816d006e39b40638970827f03fc1f240c787560ab426440af818e27e405387af0f56031c0578343077d02be4d180a70f5604fc11280c7043603fc12f86b5129e0a1430180af07cb00dc46540af939a26e4328879913be029c3d7831101fe0eac4f989f512e202bc14f42858fca404414a425f814e1eac06383be844b089410dc7e10fbe0f7c55d40c78436031c112c13f1e51031e063813f9c8a0b1c8a8802a818f26e406380a70f561acc4c540c7818e04fc10d89cd1fe2029c5608e07142a285c72282c7128e00ac6f789e2827f381c4d340c793461e9c29a821b1fe205b43e6800f0fbe2aec6f7853913fa172460a8ba513f502ce5368533018229d2057c16d0f7e0a144e640a7815e029c83b82250aee0f8c1968e34815f15cc2bb8225075202bc4e6825f1fe205b40538b030f9a305473680c713e626e41568d7f053e0c744c540a784be089405983e307ca2aec05340b3815e097c7f8822507521f342b98577182a15ec059864f018e26e4794816d1cda13a4587813f053e27ca059c0af1e52097c7f8816d044a0ea43e685730aee30540598a73018e26e4274c4e9063a0c5c4c144e993e639b4264cdc513f50a7e3d38eb6816702bc12f8ff1044a15cc2bb857b018e27cc2b1816d06221ea405989cc818f15ec4b840b393723ca41d487cd182a39b43d380811bfa13a4449889911fe221c43e8bed0a8617542248b3919d20f5c06383770165097e2b989f3015e273411285770af6097c1e9829f07c62aec00784c9066e1bec29c89f10b5e13ae4b889df13460a9c1bb832111c91326112825f001e0a7c1e980af139a1f342b98577182a39b42bd8b9713e227e43d1897113be27ec4d18659054e474212fc00f04bd09ae4fa89b90f7e455212fc9f901fe15cc2bb8e6d0f9a305405789cd1f9e19444dc82ad04be22ec3df89f484bf02bc4e680ff0ac615cc2bb857b0f9a30547e78e6d13720ab432882250752224c4fa8971179237f44d183110e3102be11283e107be00ac55d87df09920f741d485770af62e440bc89a313e225c405789b8844b15cc2bb857b0ac6097c5c8826b04361f8411287e322c62aec303863904e213ac0bc82318f9a30543f185d5055221f44f88e6d01fe268c11887c706ea2fac4dc44eb857e2f947ad426b972213ac3d184e109ca097c0b687cd0ae615dc60a8e6d0af6158c3f087e30baa2aec31c863d04d609d43e3837509e60aa44f888eb09ea2d240b444f59e52268c45d8659218913ce3a28591185614e2275c4e113f113a63d3878d147a226c2248cc289cb003c4fe44e3837206da112cc7d044913867b382248437072c10d8aba89bb1acc5a040b98f9a268405c8eaa89af197c15f8c5b1c2a019c70b822109d63ebc0158fcb193d132e27b85ed00fe1502263c3bb19b1128e2518eb881931e941528b15019113163cf8cd6897b2e0404d83050cc21a8a17fc79105fd12ee5ff8b728877116421d4133897604cc00344bba10604cc00444a98cd63842253cecf0095)) (q (ReplayFast.packedGroup 6 0x2c141fa87ad002a084c1888269001e0d240e48af3048e1f1c12580b5035a083c11540b5816a07ea123c2691cda1704643822b048a3b02109c31104d239b43e187c50b9e17046438aef0456091c1218ec1069108461098e6c82ef1e648e940c38f3226a2038ce6d00e20d0422f407195fe05dc0068795018605dc57f800d0f2a3f141ab82bb1ce2109c73680710a620b6c3d6407182ee00343ca8e6d00e20b6c29487b080e339b42318acf02ee103c57f800d0f2a3f141ab82bb1ce2109c2248ac50a5e158c0bc800f1cda120c1dc8070827f003c3de4071801e39b464382290b5e0a644e68775052612dc09f807113ee08444f983ab0eea1dbc42585d711de23cc4c88a1f187620241d284028423084450b4293801e0a4a006ce6d0f22198c330800d0a1239b42988e830f85103e0bc8e6d0b8200442d2840f0cbe1874684440f8b82103a1abc1771cda039457f817a82ef39b4233817685cf1e644d541779cda14042818acf001e12d43b887ab0af211fc1f581ad02ee34a43d68ac506220fd4134822b052a28a2134c799133908ae3bb876f0f3226a45a1896882ef39b428087ab07d615e44078e6d0a021eac1f585790532019c23f8177035a149c29185050f261e3c567800f02f20b9c4e683751bb2122424187c3018e1b7428689ff1baa165c08d89f7137208ac3de8e6d0a02140c3bb876f12de27945a189e28457003c06389cd1cda15e44dc89fd053239b4280876f045604fc5598895116209a2115c2991cda019c0b285030ede0d5c4b791e712ee08ac559435793be39b428085030eea0eac474814d06ae41aa286c2990eee1dc43e68d01208207b44dc450b987623ba284cd77190d141e826912889fb25e450889c10102389227dc61b005640d43f143578eee1dd43b98771116222bc4568895113e45d41ab89f50b023522174c9cd076236cc17444b581ca1a940078aff171d12c645e8a4488cf019c28081d508fd0fae03381c9839228621adce6d0f861f142e78aee810711943ba832b175e1604041415f840a081c0af40838eee1dc440a83eb06b60814103882101061fc2115c7770eea1dc44498895113e22e4458835706aa053c1fd822b1b06119c41744a38cb21ed4382879d09621f444af895d123e24a434384b519f90c2e15f802b07b6234a184c79d06160c240d684a289eb1c242dd422f8b26163c11785b5103113ce6608de10cf513a62bc897a89c327fc68a91b507aa257c47688cb13e639b442c8963121227f484e89f113ee14f44fa85b1086a268c4af88e111910e462a08e250aca27841db839088f311e44f944dd87062b2a26dc00f0ca228ba264c651140d12fe3288a1289470ea4251410993fe0edc86781091ab625c2251cda11dc112660dc82a912e214dc54a413f93ce04fc4f1447993be11e44b844718aca11c2161ce1709320b0a050c30b01420c1a105c20b014e27fc00787c084ff03fc13f4417873a0a7420b8c62893b06d40df8994882f105c122829c84b700042bb825a846308c44d54389940216c45084239804a009c11c838885373634042829a84a309440528ca8890b1acc1e8c72b0cbe076634d83d103b1120615f8b5288ff1e3c6a04475856e0e747ee40d18af22c1c068447399ca04ca222c65f08b21a8c2ac84450ab904ae32f8f8d0d45033609580cc888f1e8c4f444378cbe11d221ac4db0bb218ba03dc14900f618a2207cda50c36169216fc5dd05bd0e168a287c284df207440c88a7102209bc1c243efa152424c18442c38016199c16142518fa209443e943e59442176c514425184a239721f1c3ef134d0f0e4148a0485c326644bf89c71bd2285a09ac87923690136280856f1efa157409d804c800f04d400342c38daa1b64267848084b71cbc00042399f5e0daa118c239144908b61618eb482bf01fc03d8a46825f0cf41ce840f082e04bc73d815e818f11cc063810083b31f7c06687e082030f0c37e810104b60b842fa83e301fe05b43ef87e1075204f43d6861b062200a4268812b1baa1a84327866302f206b40ec81d3045a0a0c1f2877707ea1e6411843f58f32269a1f2c28313e60fd41f289f487eb25bc4b589690f4e0a946e68e8e87cb268c1f288f31b8626e21f2c89b179226e2141ca111382286c4d5828312f107f601084dd039e07f42be8791017a2f5a1f1c6fd0202096c2fa83df8fbe1f841f1813d0f5a00ac17d84d10d41090619c845e83fb07f426e81cf066e2e7c3c883070482394a1e1c10115ba0f0a1e8c4d10fbd0f0e5c782e108e604040b689ff01fe2b1416b828485ff14042b78c6f094614ba170c25b08e6040437e89ff0f561f7c3f082c71676322214dc8dd16be397a0d7c6610cc60032059c5770f5e17247238dd7016600da080c473020104b60538011077e0cfc13f8b49157e1cfc00e410184b604b437e89ff0fc20ea43ef85d5014e004435981af015e32844e68def13fa27d44fd89f71316277c59189471346304414d89711a16053461e8a43116a04044848bdf053f3b744f8429b88b215443468fc6835f1acc09686fd13fe1f8416387df014e0044352816d0c3606bc142c9fd13ea27ec4c589f31a0626e44d184f7050906be053801102f206bc068827f1ba90a5650d8993144e27044d584f70dbe0a1632987a702c50a0e3cc84f7062e0a9414f4231935225a44ce8dc317ee) (q (ReplayFast.packedGroup 6 0x32942b18e6d001e031c4ff89cd0f7201042f5803d011a0b8432986df1176213c798895d125a41540ac89708407010401b89cd13e201044b880a701e227d42788e6d001e377406389ff0f7227f44d189fb1a060a9c329820313162eac5d2420389e21ee41a18b0f0f5e27e42b1879d1846213c4ae892d02b31ee436086c308d211ac2328205040e080c0ac885111ba0d4440b85b700b10d463dc83c1148a17c479841598f720ad41a887f50fb617c45224151954a214436086c3056611ac232820314a5010605389ff001e15ec55a80410a7e27f470487af194a0c441a2815913ea0e6c26b8245136e26244d089e3054a065c27b85eb174a27ac6f383af06ea273441c8c67110a2b4c52788510fb60ef4386870b010e02140a841598af61ebc1a28ab5001e16f400881e1179a1f0c6358a4d02b2191c32685fb09cd135e00789fd014e253c2bd87af068a0c4429f804114c61a947048ab50736135c1d7828489af029c4fa89ff0fd632944e688390a0a260c26b89a7051226bc6f38e5906ea3a9a282c7991dd9135e38089a10fd63af2268c651180d132e45d83f882431e7c47588ed15b6257c5f1851f087a0482263c6fd16da031a08ac95d1172257c47085b70a3e03e42c64043856e0cdc81c8bc5022a010c8918ea3116d06d638681b503d905460a88a44897712ec55e44b79af628fc2ea8449227a1f4225acbb71652220a258c7a50d4e194445d884f1b16216c35f891d127224b4129841b10fe33041e78d21017509b61368d5683cb0c64491892510fa21c440481e488ff2bac8758b0488e71cdc5828ca10d223df21f0c02507c2234a237cca500bd119e43a8a448217042c099405d9b06100202bc05700ba294a22ac0010a06463a213c993081e263a1b4c00d06d1103e2f085d707db27fc07f89f48573072c68a423b8572262a0bac17507ca1c1411d421588aa32e2079c5cf190e170453680f3042902ee3dd86ff19fa309468e874d017620aa1e3cae1116224ec60b43a786ea0e963e28c9d1559020e0538abf01060b0413f433386662c5c1e384731f510e6e4ff816d075e346a1adc2bf02f2197c26b84130dea07541108ede86571e842638d5f17710b06007833d073a105c74b811315590aa662f8bb11a0d004e12c893d002509a61a3845e807733745b4803a8497029c00783d317062b343f08c3f1942153413a8ab880773c3c3ef803b0fc500a601480250c35087626684d1043907c6289861c829f47740078a2e8293053c6dc8148825f081410180be81d7003c1968475025e07c4075422b912a31844ef407b80f625c2109ccf70dc62af201dd1a30075028616080a0809b146402641ff8e7e39b20a2c1ff1cd904a6258846e81870ec44ff400d9cda003424180e480f715a415440718dfa1c143f089fe8077417c1f6400d801e0034736821100760e6c1e583a9018601ec36e8f7504561b7c03840c39cda1ddc2bc8b5d0e7e27f4083883100e2083c18882690496025604a8ff280f7030c006803b07360d5c255821107960ea4008800f01ca05e44e69011160e27f42b180c7001a27cc03d80db93ea175c4fb407b93f212d43ba87730ede31241dc89f513ee277c4fd8971084211940a6807b1a421d2c3a684f501b6243447981490996344206dc7770ee2220412f80db1b0501ee3ba87730ede24ec49c894111da247c49489090a82132c195807a8187003401d839b06ae12ac10883cb0752004400780c71cda1dd43b9877106b623140e2808307a61b744e6822b00e2030c1fa82e704d211ac23285d7042623ac47988b91252053c19586c3102a08141038799104220bc4b48087028a04a21cdc00f001a39b40f4ce011d3505de7b187c28147352449b403b842239b401d8e0102ee034400782111cda00ec2b78177165e05e47008011001a12d44fe9041139a27fc063876f0ee207a454589610fa21f4c6b980a30bb6279a0f4c9ff20821dbc12489cd1cda15bc28080c70ee61a1c3448449035a2b7c2ae85d5027601dc33a861f12be07a444a859122ee20e414c8bc1073640ba0bbce6d042200ec2b78e0113fe004400780c7001a12d43b9876f0ee208ac06182e7041e1fa42ed90c112be247c0bb8acd04d23024125c799135905de17387e900e21dbc3b890c112c230ec36f81768423003c73685c90aee02cc6eb87c3006e092c64e8b5d118a0e9a01dce6d00760d6c0728083918a084201dc01113fe003c063800d2082277c3cc89fd134605e44e68d03096a1dc468a8f6112be27dc4b08c3b1a3a257449488b9113e23b44b187770eea1dcc3b789f513f61d343a5846b08d2053c69086c3102a360c5d789f3040e1fc406f862b0106365c01d4357814e0f2c0078daa8577019c29842458f322682006c00d01c901c63cc89ae801b39b400682bb0aee01c47ba8211825e2d241228c8680e339b403886b3057600342b782930d5e39b42b78e6d1c62120c7ba86dd04210aee00685791cd9003600687ae852705ec2438066801b01c435786b31cda0cf419683411c62120c7ba86dd04221404127800d1b950846736803707720842123c9790f7a25ba108c9b9018e25c44fe89f313ea262c4ef89f71b86142c6564071896a39b43b8800f06ae01c41088b05016a03c45878d29050908ae3cc89b08427030c1348dc30f3225a2107c799130502d67368acf05ce) (ReplayFast.packedGroup 6 0x5e43e18b4b0dba32742728271002a0ea41374045801e011213ac48106b509ce2bf8d15018e27fc3db9041064a3d848eb8061018e27fc8208d151ec2012c8eb426f80960cdc1378bc7057500564b08c3b018e41043a6827b12be244c4ff801513f60da4138804b066e2fcc13786730a620624890806684e3258461d823a84df3bd477386690825098e4fb82618b6227c212dc7030b75095e1c182d08067360c3a6402f806600ba121c2b71bb20b8c70d42359bde3282115cdef1672325a079c5d101e504de09b83e082770f4c540813b01f5080e00689290d8d042e15f827104ea0be41b5810b061d040e081820284230b1489a42058db21b5482f84cf1d95080e688863483cf37541ab41c3987a0d3c47e41bf921e24646a48af50b5e2c84633419399fa0e3c05dc46b0175041615b8a7a81f739cc5c1407d837e0ecc1784019801e28bc07d807d145e03ec0ef8431032e0c7c3cc85af07e6000c51286250c5a064c51880190dba1d1c3e483751d8e22c4456888915a60b3c4a28e5a803318b424880fb0512065c18f81df07e6070c08283810032230c0f388b112760ffc6568261077634420f3c197063e1e6448988891966341c28d895283873b1c57088b0832728bc07d828903be10c40cb831f0b5e1f0c3e386dd06ea0f1a07dc3f30fd647740538a3080fb28bc0ef84310b5e08140c9807d145e0a240ef8431032e0c7c3cc85af01f61d44154893b0872124c4898ae10ce604141c087890cae1954254881905a61fe4503805100a613a429940fb832e0c7c0ef87990b5e0fcc36e84950dd2070c49d886d105a1f241ba825d01f5070e2d781e681f73b1c1668e4b01f6070c4328818832728bc0ef84310b5e080c459407d945e077c21883f30006477403e85af0326081644582039876079e69b8c5e8327065c3cc85af1642307203ec289063e000c5128203116630ec45888890b5e065c3cc807d183a2f54656407d8e8e12cc3cc819709220a9418f82cb0512077c1f9891310da222444a8ae1186a19cc68381e704ae0b941698193020a1954254844111823444137807d169d080e3168401020a101a0fdc2a506b1073656384c481df03bc0e6402f805e0bca003c00706e106962b283150349072607f89f509e225ac4bd896912ce0a9445d8c71112623ac24c41a5854a0e8c3288e2f032e22ec427878d10a246fc227886b11d624745418af511ba10fc19882ab21a208ca0b9c7a7109505661a284150822090c70f415581a60ce45e98b310d263eda084cf5d194103e639a87371f223cec0158c9f0d32290c731843b0ac102b664c8ca1015a3cec39a80d4815b0cb415b809d10de02b42c840d59e7608d422d8a43097a1582058c44713c5027612c80d3094d022e191808a80f3268c02d8970806300c407c80e28083139428a83ab17be1fbc6ce89a300822c0c4fc40418fde053418d83ab055a1efc2d882eb0a2a39b4278857f0f4a1944135885b036e224c4578903100e06fc0de82f307fa0b7c21a807906f20dec696403f934625c41bb87bf06963ca44f88e6d09e23dac0b9403d8742264c62e888a806f1adc25085388007010401e81590006139401b80a713fe1fac4e683b10c4639b44d180b1002227ec4fa828f007e27e43ce86591d4225741358b0723ca158c5c986a51c823bda01fc0b10022029c4fa89fb13fe27341d88b03007e262a047cd8307f5000e01e81590082139401b89cd014e27fc007808f018e00444fa800317e63ffc73687eb054e1ee46b9885712be257442c892909e216240aa8a088007029c00889f51cda27fc3f582a707620fcc020800f013a1e7c7158e591d56000c329895f14e625f41158eac813b029c4ff87eb013a035456a89f281ab39b406a409d859601044f9809d094e27ec4a3898a811f39b405389ff0fd6273400781a513e204240e48437011e3aaa0e4c377054e029c4ff83b10082096c4fa89f31c563964328895f08a625ea084c9cd06ee0b2c1f98041014e39d4048896b194a25d427781c904b604220e4c00f014e27fc3f58eab1bce0a9c16587b907e6010400a8eed04e6072473f8f5f03f606b4601877b0baa27d42de8361164d069673680a713fe1fac1bb82a705960ec40208ad50ae61ebc18881a504060cdc86691ab1319080e4b98e6d0fd60ddc16583b107e626ec1a487a110061acc6628d72834b15cc3d783110596010404e8ad51cda029c4ff87eb06ee0a9c1d887b9034a37fc0b983370d6625ac12d8fef12f60d4c1318a58834b15cc3d783110596010404e80a713fe1fac15383b10f72221c45783531b6e262c19b8e7512d5056601e80a713fe003c0bc83af03c202cc0b680c7042227d40ac89b9134627f41db87a10fd61f4c4fd87a112ba27c415284f105a9056605381e113ea0ebc0bc803d13fe188c15f8159001e031c0b683f313fa27ec3e08ebd13160cdc53987af13f2158c5c985eb15ca01dc1844159801e01b63528af7171d00f601e806d13be02360f0838d066501b60bc89b915da07844fa80b30dd605e44d180b3075e05b44f880a713fe1e840f089f50082188c00789fd13f6277c4b88ba51e06262c2d7834310162e4c3d7403d93be03c44fa8ddd139a080c0368b2f158a24cc465803d1832023201ec933158a2cbc19e8041001e11d44f9803d0d6e105c2438643034a1f2a046c9f3014e))))) (q (q (q (ReplayFast.packedGroup 6 0x31c15f80070826198400a808d02f227d44ff87b70b3a13dc192895d1172163406b802502c2011419c8a3900c615e40674045801e05e40468015000a002413a80c700ca16740018239190e08a42d789ff13ea0d2c027804480cb001415f800708260024330827500ce000c2b78064809f003c0bc808d002a00140048275018e012c027800304720afc00384130cc2019c2b185690b3a019604d8ab10aba04946d7404f92de259c4fe8ebd12f901162ed84f70f6e0c944b1887f0b1616344848ae50c6618bc07b88350916211440a4009800a01142b781d700120012022d00b0006001c0028067002a02340bc800f13ea27fc3db82bf034e1adc12081d1009e31940228167190e14b40288d9f00ca416417c8b2b1a620dd41d48fb112be22244fb89a317e226244c78d6112cd013e00282bf082605e4334842b00de0022022c3950dea086412685070541001e00282bf01e600540468179001e000c4fa800704ea3c042808259003327f40078b8f1a6e0112003c019000a001c700833710620282003c019000a0afc0798015011a05e4007800313fe27d403680c70472176c00389e9009e2652036c10b1c32332c0d5404f801e28bc0638ebd1459001e00c8015011a05e400789f513fe1edc3ce806d12ba001c4888e190216013c4c489ed134202ee2fb89ea809f00640bc801513fe27d43db800f0f3a01b40038e19021603044ae891112c230ec49488b914e2059400180050a2a013c4c18999041e264c3828327132e1b7c75284a304b602ec197410b8cce0842003c95d1252001415f80f302f21f2400386f50cce06ac10840c1857e0e5c1ae8133061d01b653490c0809f00640bc804f0cce35e470c8210809f00540468179001e27d44ff87b7057e031c860895d12ca24a4404800706ea013c1b983a902ba0c7c6ba89fc809f001415f81851dfe0022003cbf3000a0afc079800f0f9232740034019802a02340bc800f000627d44ff87b7000a0afc0d681d5030205f40e3879509da36f42808ca314e20124534820512ba29bc45c8cbd1af20c1417d80d70b1a164c23186db0dfa0c244f489ad00322652024ca71001e27fc3db80c71ec23cb44fe826512c2030461d8f22808b04041388272800b000c4fb8005001e000c080808d02f201b402290331e6d0116027800509ca02944fa8e6d009201144ff89f908e227ca012c027004a0c2a024c005009e000c05282bf0092042c1ee87e119ba04dc5e9410b822a27fa024c0a5176500160278005009208f40078003014a0afc3f089ff002a042c4fe870513f1042e4fa89f30f6e42745728077061e06b44fe80c113f10126052804f022e0014024800300da042c0ed823d0d8a0ce4675423d8006003c05289f51cda0f744ff89f313fa27dc0e6c9f108e227e2085c3d90215045e2898dac800b0124027800507a227fc001909d014a232c046817913ea0afc3e680151a2a27cc1318e6d13e227dc4fa89a313be04846fc8e5f12e201dc84d40058cbe01241ed83670d2a0012049c1cd1cb10126052804f0006003c03689f5057e08f453d865f0a26005c1c28093067208fc1ed83d907ba00ac4ff80150c321cb4024812b155a044c08b423f870a197c15f830702721a4c0954093809e08f415f83850006427432f80a513ea15f44f987af012637dc4ff80150f6e04e409586fd0d2639ac572413999c62ab2095ca6d14de2a743694093814a232c00189f507520f6c1ec83dd05f600ac4ff80151a2a1cb472c8d8712be11244768eba8093427432f82bf009210bc2198139012604ac7c683050da60fbc379901a827301dc3db89f31cde3d0457281390dfa0db453786d2847b003c03686b681cf13c42ed89a319ea25c203ac6650d9e039c1b8404f80ea08f4027407580da000c046809702f2003c05289f502da040403a804513fe00547ff82390bb64304111c95f11c2088a03ac00f00060404046817900da029411f404f82f2048c62d806d0006023404b80a5057e29ec2b5866501361f143708397153a01d4027835d06c60c3c72686d6847b05e40918c5b0006003c05282bf0dba08f425c83a5155a1b3c6df423d870a01b4001808d02f2003c0528101047a08fe3f989ff002a045479b423d801e000c080816d00da2e3c0468179014a27d40ab89f913fe00543ce82390bb643040c9c27113f901b60528003011211b40ab838500d9059e0bc812318b615ac332809b21160f220abc385008901b600189f7001e00540468e6d13ea27fc3db85db00da27845058a09140e333c3538cbf0f3a2f0c663832f12be25744b08253050e244c45c89291876059c0c9406d93fe27d42ed800f018e00540bc87b713f21e743e8895f11c227f40368157024615d425b42399452279c11c89aa822b00540468179000627d4036809d01a6268c4b88c8b001e27d427889fd0006031c4ef81150b6208e64fd823d132504560018cf513ed01b600780c702f20d2c00185151cda27d427887b71a2a42744f98ae50f3e0c944af895d022a238447688b913ee0e1c2d890970b1a162c21e8ce713450056001808d2369001e00780c702da004415f87c90dba001c10086c313f5001e003836a8013011400882bf011a005464385d101e60e5420987c50cd208fc1b88239001100560088003008a3454651800f02da27fc0469041218201b441880c7057e) (ReplayFast.packedGroup 6 0xe12023c9ff13ea1edc4dc804516c62594404895f112a22241db83890f4e39b402389ab09fa085c1528c1d062613841a381ad03120fec3598f12808f077c4fa83891372232c3d389ff0f6e01145b1895f11da22541c88085010e259440488891cda16c44d282a5183a0c4c0d48eef008e05ac12e909d14c101164f085b113cd009e0eb802701120e1201ac0a5119627d4736800513720d2c4fe89df005b00c44d140278032075c052802d004e27e46b582f6804f0fdc013806303ae0294465800f13ea39b400289b9069627fc6528035006227f201ac1d7014a27d44ff87b7000a32944dc83f7054a00b401380631196006466880151cda0d2c4f089e313ce27a42b2829b0cbe385401a88eb12ba0e1c12884490dfa011201ac5650f6e2b6c45d8c4721a2107c0908d2680631edc152831316c607cc0d48c0312be25740b88889117216342c58035023e108c3fc88490062095c071402d804e018c0eb80a5003233440bc8005005a268a032c9830d560a243d290a5066a178c48e866f1f6500b63e286e106ea1224016406383ae02942ea8d1500971f7c03787e2805b003c4fe89b9054a232c023802d13c2012c4c640478cfa011a016c00f13720a9433e88cb13ea29c402389fd13720a943d28e6d005a02a402789e313ce26242b281a503720c5447a8585172a130c374840512060472027c2a50f4a0c4c0258993131e159426187cf080a224c45788eb127201f471c85e91042360c6ac8c16809719443d28183030d00b632889b9054a1e9433e8e6d1fa202441e18585024e016c4ba81c90306259a013c1d7014a232c00c8cd102f2003c7368005137240cc82091fb070a1f14044837502223f3c0a789fd054a0eb44f189e7131215940dc8315032e161420283f8803300540bc800f03ae029400289b90dba29bc52686f501ea018c1c285af0112044c08680190f2a04e41b88ae909da290c1d486cb13fa009c77587df152e04442ea84ab14e200b48cd91dd054a0e4c0328992805b075c1c28089001e05e400a8a6f0dea293403185af0226001408680a5003204e4574879509da290c1b886cb004e3bac0888a711f9e2a5c25587df0baa0ea44fe80f50dba27d473686b913720d2c4fc802d0832013c02586510562216442786bf11f2094c2c6858b01ba1234094404f8f0a27dc0278065134a26844d389831e12159404281b9172901961c9898d131e26242b2831318f61022016c0051372075c0078179070a16bc00a8a6f149a018c00c879514861bd40448113021a029409c8ae909da0dc436580271dd604443ef85d513f229c47e78a9709560ea44fe80f50dba27d435c834b005a012c4fb804f8f0a39b402789a51342269c4c18f090aca06e41448335071610245ca8709112e244456d8cd5010e07944028d2b087a08ca027c393131a263c4c486710aca0c4c488840880973f3c73686510096244c42c8f19156e0a9415790cd130623dc6f9404b8ca222c447c8905127616342c5804b054a26944d089a71356260c78484f50aca100c0ca909f083a1234106404b8ca239b442886bf121e10742468ab7031a43342f98982804f0294002802704f2012a013c9f513fe1edc68a8ca5075227f44dc88cf053a0d141e187e904461f5200cca4d070a0434537800f000a1e4c02786cb06de09dc037806500da009c26a84d3003101b63648a6b03ae01b43a0406583ae02944fa804f149a0e140868a6f0d960dbc03789ff04ee0ea43648a6b0546044c04486f500ea1cb484e8279236a01944f98449012501d60528d15119627d44ff87b70dfa05e40078e6d000a26e47e780470e820a741a284ab1e621f6c18884bf22d2257c7c1860c80df1cc454b404f854629341c281d701120054537806302f2003c0528005009e01bc03a80470fc21f7c1b28225152d01d653582c906ca09e423d86da80df013c5358005002a29bc0eb838501122934086806f00c605e400780a50d4610b436d821f06ca067c3f0804ba36a012a027ca6b000a005453781d7070a0224526810d00de018c0578fab009d01be1368fc306dd013e53581d7070a022400a8a6f149a018c0bc800f000a31a4027842d0d6e1b6c3d583650aea39841a4404f85461e4c52680f50dba05e400781d7014a001403780750236209473091b5009d01d63c9861f003101be0eb8a6b0f2600545378a4d00c6129410a406d88b20196252862080c71e4403a404f93ea27fc3db89b90f4239b402785db02ea0a444f38a2509e20edc3288dce809f27d43db89b90f4239b41ea895f12c2244c44a8c3b13fa013c50289a513c2281c189807d0d4e0c9c0ad8d110e95013e4fa87b70f4239b4278827d10b1012e4ff89f51cda26e40258047054a26944d389ab135a11c44d8404b93720114224909d13e62bc4049404793ea27fc3db89b90f421382022c80d0d3500662ac85610aea011a00ac01514de29346bc810d070900560eb80a504420b0c3e1400989ee42342a040078ade12ba002c005000e00242e0822680130044003c00707ba001415f8009002a1f8466e8c8703ae135409b839518aa00aa00ac009000a0afc0794009800e0f7405380050fc233740ab81d708e61cd45e98ad1193e0492003c005001205e4012800713ea003c13a8015011a01940018018804b01840254007800a17442d7800300ca3454007800904ea)) (q (ReplayFast.packedGroup 6 0x74001800513720fdc1528019004e3f3c00a816d001e004478181c50592031c4fa85af13fe34541d489fd0fb6257c4ae891f117208b427b858b001a2fcc7984023803a000c00289b907ee0a940118027003200544f189eb13d2279c4c48315001e27b45e0809515160ea44b083cb185e27fa00ec02313be000c25680310af2000c01189df06863c0c00e8cd08063008c85389de8047003c0118003151d008e03780490006022402b8d37004600544fd4023802a013c00780c700de029400189fd02f201244fa8027119639b400c8bf3000a3f3c0b689b9069600c41e58357075212ac1d28a6d09122bb43538d8b10b21afc45d884f083624ac49d891d04a62aa43a58d21052e3304646887b118e23443fd8023103a114426f808501b217b40a3881e809f01bc05289f5004e232c7368019002a05b400289b91412281c00781790006031c50589a5140a333c036404980de0fcc0248015001e05e40638f3680930124053806f014a27d401388cb1cda005400c8bf307e600144dc8a71001e05e406389fd04720e942ce85b10aca0dd453689f90912013c032404980de02944fa8027119639b400a801917e60fcc0028fcf02da26e44ff83b71e5e17ac3ea8e2b12be000c024889511da05e4177839080df003c001802713e6005400889f509ee015c4fe86a700de031c00c8bf3000a009c7e7816d13720d2c0bc8075144e26ac17382a510b222ec4278c21125624ec449891d04a6113c6128d211c723304233820880eb05e400a801113ea13dc4fe806f018e015c28a816d000a26e407289fb00da268a037c9fd002a340a036c2a50961015e00c89f8806b11e44fb4027801e00d400c8e9b000627f40368015018e00d40bc818f02f227f405289f51cda01b401a8019002a05b400289b909e208c4013814f0fde027a013c035000a006400a816d02f239b405289f509e229c44fe802700da031c5f989b913f20e943d7809f06ea29b4188848900ae260c759833480af1e941528c07109e1e344cb8a83151624b457a8c210dbe0c9c7078cc119fa108402b4027806a15cc2ba802680db006400a8011071a000c23f83a4806b38044f8801913f2000c0448179014a006400a8bf302da00144dc8e0b0f8e0dd44d189f509e239b40648970806300144dc87a5000602247818015001e05e405289f509e200640b689ff236a39b45f989df076e268c60080c4804f02944fa8e6d003200540b680051372031c2188179134627e415287a5004e282c519899909e23882013c7a513460a9473689f109e208c40c585b10156009c32c8996804f1bac73689a3054a388c4fd40198032306c0134019804e1b740bb8018804f003c00a8011004e05e401a8030804f009c0f089f4804f1fcc00289b913fe1e840138015018e000c0bc803502da2e3c03682390bb6064c3e8406d803214042b78035000a0b2443c806c804f000c01a8019002a001400880270a0215bc3f9813520820b24036c24f08b609e2013c035171e0054001817902da00144dc806f13fe3b544fa91fb00da01d4013406d9466285c524806d133101d615287ef21da26244f187a7148101be01a8b8f02f200540b6800513fa1fa4013406d89ee194c0b140638176262201ac179161e00d2026c56f0a02001c026852e80a73334319404b91da13dc6e188590ca625f201ac0150022006470080b300c2001404886b30f5602d42b180350096018c0e589f313460064030800513720a943e68e010d660fac00a801113ea02cc0ef867d02da0d2c3d389710102370c00488f30c9e3114421889b03b229ac17981fb1dd22f4c20c81710236070443188650fea22a4029833b0789018e00289b908f227fa025c5d5057100d64fa801502da00144dc8a27135628444bc82a50ca61e9c040828300120ea42ea87e31a29006600289b913e2000c0bc8019038a1fcc84e81cb0baa00d40448a7303a61f1c3e1831106ea1b7402589ab08ee2842025c179001e02944fa8e6d002a05b400289b90b62049c3de89f50b6213c41f187a71b22270c0258969054a194c3c691bf15ea19b4167404b93ea16c427887a71b22270c4b482a50ca61f3c42791bf15064524339403580321fcc00a800f02f20294018c16d000a00b65c78284804f0a545084019801e000c052801500320e341d2401993be27c40078003208200144dc89ff0f4200540638179014a27d42788e6d02da0d2c1db87d312be27f400c85b10bb600b200cc00f02f2000c4fe89130032005462b401993fe003c0018b0f20822c3c4ef86b313e22c3c00189f7014a003c0bc801502da031c00289b90f420edc3e989fd12c624244fa84f11cda0d2c2d885db181a00d4018828d12d10056001801919a2009c02591b5002a075c05289f5004e012c4ff87b7000a26e43d08063003233440bc800f070a1f14044837500da0f543e8865f0dfa04aa036c0a51cda00144dc834b12be2594444880913fa01b44d08989054a0c544a1406d8f4227d473683b71e120fec144898304ce00c2025c0af00de18dc3f140158baa005402589fe802b00643e280051372006466881d7014a27d42ed89e7076e05e44d58313054a17c42f7800f07ca0a443db87a106ea29b424480150fa6257c4b2888910122d440474015872e00540138a43001e075c05286fd02ea197c3ca835f1769009e01380638b5e) (q (ReplayFast.packedGroup 6 0x3a3468c4019806a005c000828f00362fcc4fa8e6d001a000c00289cd13fe0134645839f1371005e006800300d61cfc00b400d80320034700801b002227d4027826113e2013c00c801b001e00444fa8003006a07744ef80330bba1754736833f001a00ac5f980c702da00144e687df1caa2bfc1d2916304ee1a945898043031200ec278897113f619cc4878917154a201c02c804a8067006c008804f13ea098400780030772013c00d800f018e00d400889f113ea2fcc00289cd006600ee68189fc806713c44b889fb181a3524480402b95d600ea006c00f00d2006c01a802b194600140b689ff003200cc82989611876257c48f804f018e277c00889f513f225c44fe89f31a063c6c1e78569001900ce02780111a2d00ae00d80190a4a031c01a800301fe27d44ef806900560cfc02783cb1e762bfc3d784ab0d4a158c2be8f750dba27cc4fc800d97e6077c0b682cb000a273420784f70f463124272844d12e227ec0a6814900e20034752892f126224a4484825f1272368c019407189ee01c415982b50ff60544430890f126e19cc690819a80e313dc004885900fe24ac02540698032000c29283b88057006c01a801d0055006600d816d006a00144e6800f002210c403489b905320ab4038801d0a6a27e40138e6d00320b644f589891c4627b200cc005139a0ab400780c70756262c0dc801913f501c600289cd00d226e415682990036004401a800f018e05b400189ff236a20e47f781ed049206e44c54069801e00d45cb40558f4a13444c4404189e2013c2d88005139a26e415687bf0f4a36d447c89050b16163431789fd086a122c06f8651109e46fc545843d05fa04a200dc0551372006c4b889df0636277c01a801b090600044fa805512e201a473689b9000a27341d584f1009e003c15687bf000601044fc87a51b6a22c403884db09c62662038cc3d131501a624189f080ab003c19680350906006c001803b00a71ebc63f857c807700044fa804f000600144e689ff236a00ec2ed81dd0f7e16c40228a0712e60ec43ce814d053e2cdc3ea403b809e00044fa89ff0bb6000c8da81dd000a27343df89f90f3a0b744b1890900a500ae4ff804f08f226e200dc341020e013c608801b003f103c4f9401b80360d043d686a50006304484e80ff119600d40078f8113fa39b400289cd13ea1efc4fc89f30f46194402a8c49089e1134015801f0fc2297c5f789b904d60ab448e800915120ed2015c6510f4600144e680ff13ea1efc01d87df137209ac52f82ad123a046c00482fd010a13ca00fc029027a1f7400f802a80ab000c00d8035001e3e0460889fd0682001437e807117b20b1c01484fb003f0f9c2668243003e1bcc7a4401b800a27344ff8003236a00d4027801b08ae27d42ed804d1372051439f827d051e0e7a026c03508ae27d400181ef1062003c736804f13fe27f40e689f280370d0401a8005009a015422a80d10036463c0f88a4d0f1e38fc70191970b2101560028839006a013465189cd13fe1ee400191b5001e45c47d8404d806a0efc5ad4035806a3044026401b803601a40d1404d806a015400780c7009a02342724065845e16cc2c7405589ca00d46088065006a003c0278003011e00444fa8b03171e01544ff80ad074a0a641ba83b913be25c44c58d0303650246044890700a5015601a804f0f9a0152047c065011b00d40b489f5009e3d1402ac05513e102265c78d030475019601a8089009b14042b78aeb160e0132025c6c3025e1b0201ac9f30006003c1dc800f13fa14d401a800300963f4400289cd034227d43df804f081e15f474f89f10b62014c481890d1172202411b89711316070c4ef404b801e14d401a81a1119627d4027840f000600144e689fd00961e7c3d389ff13722cc40e980570d4a031c1dc808d13bd012e00780030772277c29a81d3006a000c84e800f13fa068446589f5009e103c00289cd00960a7c4808ad306fa0194047404b8a6a074c00789fd006a068446589f5009e000c00289cd0282023c02580570185023e5c7840f000a2734063808d93e2019e2d88d0313f6262c5f486530145012e5ae81d3006a000c29a909d068206844fa8e6d009e103c00289cd1d2e015c2d789ff1b523bdc4f8895f00ee23848958328806b012c07f89ff0006140c04485350022041401a89b88097120c044804b0f4e26e40448535090e019c236817a811320c424f404b809e012c037c56912e1012e29a808900ee012c7cf8292809702244fa804f137202044b7897d001e27f45818967000a273415687bf0e8a1fbc36f80c7195a24ec49c806f009502265818535052627d40278e5711e6226c4758929081e00144e689b905320ab455e888305e627fc4f5896f07522c344f680c709ee1efc3298ea5001a0fa203ec4d91b6d01d608480f901aa1f9a026c04d05b606bc3ca406f801a0e62036c79d1b6e1c146af8d7280cb27fc02bcf45016d013e00189f6807b27e44f987a301fe27d427b8005026100c600780030622074404b86b708bd005600a80ff13f2003c2188003000a025c5ef8c7f018e012436e803d04aa310401840498006001408c40318062277c1058003012e268c73680ff13ea00144e682a706ee41b427885b100f21612018c00f172d009e4f98023801e07a200ec00503cd00663d28a78802b003c74d40058046) (ReplayFast.packedGroup 6 0x1efc007800d000e000c4fe80150a2a3ca4027801d1baa15c453884fb06ea046c16388fb0dfa00641d58f091aa6263c213820f09ee23a43288013117606dc042891d037a12746f085be80331e944f18989048a13dc2684017802226e43d28005139a03fc4fa87bf001e0034003800313fa3ca402791fb0fde278c4c4824509ee06e418a8651032e132a00ac007001a00140088f291372013c00189cd1cda002c3e680ff13ea30543df80171baa29c427d8015058e04fc0a786fd00a900560088007002e3f3c00a89f8802f39b400580ff000e0044007800d00060014024811103c5005600289cd1cda002c07f89f50f7e001c3e68c15001a0044007804f0cfa007435c819d02fe103c2b280408017001c008800d000600144e691b508dd001e005867d0022003c006800718d21adc0768348800f382c4ef800d000a00444e68007001619f400089f513721e9401f400b93f2001c7368015002e002c00889b9001a000c00289cd13fe1e8402f400b9e8a002a00bc007001e00340018005236a3d1407f81b0802b277c00689a3000a2734001804f0022001c00a91b510722b648fc89f0802b1214005c0ff000e003c0068003000a06c2003c9df000e14d433e8026800f00d4006800500223ca44dc800f139a0ddc189801509ca38044fc8b8f0016383c02880068017013c3f780111372003c00289cd1116221461d8ad3149e084c4ff8f45018e265c36f823a800f14042b78011001a001417f80070a5e110c00591370825005600789fd002226e400289cd0756013c3f784d91ab9004e32883770f4a0eac3df8bbb096a224c0a588871176196c27f840a8023082c00b804f0a2a004400089f50b62004c00680030032025c01884e501ce27fc00a89de8033004c00c801700260cdc28a80110002003c0068003000a007c0154011801a268c00980d312e200144e682a70026003400b85150246034c04e81d1009e0774736805b002227d427885b115fa1612008c21b0021005e009800f001a013c0018005139a005c2728021134a40cc4f08a07054e0ddc069809d03a241b401b88b08043004c011807509ca005c006804f000600144e689ad13d247741bb802512f6053419080211d8e2ccc24d40258026003c12080190d6d008e272801713f2004c00780d3004a000c8da89ff0ade00340278005139a008c01e80c713ea176c4d18089127624dc4898ad31752018a01ec5010ade197c53d908f08b21114181855c804700341bf84970a5500867008012803f012402981e280330cdc5ac401793e219f40118013802e27c40098019051627e200cc01313f227cc00b8013000227d402785b10416003c00c89fd067200144e687bf119600d41538e6d001a103c2b289df11be1eb402486a50dba194463d884f12062a0c129847d1e4a0c9c6884019800a273400b8013000227d43df88cb006a0a9c007804f000600648198247029e16c400f80ab0f462e2c058401f800600640098651029d006600289cd002e004c00089f50f7e232c01a82a7009e000c00c89e912de278402280b10ca202aa00cc01700063f440098001119627d401a8e6d000a273400c897514020e24190803c803300144e6803506ee005c0018fd1002600044fa87bf11960a9c736800f009e103c00c8a0b140e25cc26487a3029a0c840a1878d109e21643538af510122a0c545890505a2109419381028033005c01a8013000227d4465804f0b6237e44b84013802e27c400b8003213a39b4007800d000a012c19c89fd041601344ff80190d66073c01081fd002602f400f830d08921a5c269845d075203342148c7713ea024c4f9401993fe00340018005139a017c3cf8018809b003c4fe804f000600144e687cd01fe27d402b8c150f5a074c06389f30d4a277c20780668097005c00780030afa00841dc800d009e00144e6804b01fe27d42d884eb13e5012e736800f001a000c00289cd13fe01cc02f80b90f3e4782021c9e1140225cc1bb801a807b0a9c4ba89e300b60ddc2c24037911237fa01ac00d1345007e19b86b302dd005e00689a3001e000c1dc800f002e27f200dc7b90762358200bc0170e7e00144e68035002e0cdc006804f003600dc07f89f50f5a1a9400f89f30f7e0a9c3d184f712e2277c072803d0642050c0a483770746194437386e91ab20d3445d8c71102e1fc448e844f0376291201ec4f70f461efc153897113be0394190814d028605241bb8651021e1afc42c8c711212123c458844f00b9007e00f804e806f27fc00289cd0f72013c4b889df13e636148f44035802e27e4012c00d0049005e4188016806720bc032401793be00344d1804f0066103c0068017007a003c0278003000a27344ff91b5194619d46af82e88067005c007800d000a273450989a713c6263c50b806d007a27fa00bc005139a005c4ff8003236a003c00689fd00321e7c072805e8033269c4f1807d131d005e418801900060014250804f0036003c0068003000a00dc2d789f3081e005a00dc06f13e500660068241001e00141e887ab0ac60f7c39a8f3b1caa14e42d780178416003c063804f012227f2006c00f006a013c00b800113ea09840068b6f0d4a013c00d800d13fa005c01a800113ea2fcc73680c7000600144e689f113be27ec14783b91a0600646088357213a27cc255840f1a92240449b88dd08fa)))) (q (q (ReplayFast.packedGroup 5 0x226c5e480991a522c3c1d483cb13fd00064ef80150022001c476804f000227fc07f89f5081e13dc00b807b002e00144e6801113720eac01a8313000e22543d38cf9000227fc07f89f509ee00340058f29002600640ff88590d0a27e200cc01113721e9c027840f123e23b4005800d000a3ca4009853d0aca006407288588033132413486a513f21a0c33d4017800a273400889b9075600d41898007112a1e9c67c81ad000227fc07f89f509ee013c20788ed00160034794800300261acc00b80611cda2164327869f0892359429e4017800227fc00586b3000a273400889b9075600d41898007112a1e9c67c81ad01fe27d427b804f11da003479480130f56158c0b984490d3e02d44a64007809e003c0068007000a27340088003000227fc07f89fd0fde27d44dc803506260ddc1d5800b1e52004c45088b111f20d5469784dd176e0fec14382811baa005427d840f09ee0b1c37e8017090a074c74a8baf017e081c68885b30066360c22584c0802f00044ff8005009e00d44e6837701fe27d4007800d000e004400189fd0fde375427d82c70dfa26e41d588b1002a13dc3d3831307f60a0400988a1202a03846978f29002e0fc43cc86510d4e22ec48e84f2802f00044ff8005009e00d44e680ff13ea003400380110006375427d82c70dfa26e41d5801509ee1e9c207831300163ca400983470e7e1eb47368d6513f209f43528c491176113c2044015800e27ca000c011137200d400289cd06ee0eac003800d1e52003c02780030026410c3d08799000222844af83551f6230dc1008eed0dfa031c263865f01de1b6a000c00713e600d400889b906261e6400289cd06ee22246338191075622543d0800d1e52383c0178e13009e003c821800b03be001c001840f00362dcc4ae89651012137400080150a2a102c27c86551a99000600889b9006a0c4c00289cd0756013c007904306ee2dcc4b2880907f609ec5db814111121e646338199112a38e40068f291c2609744fe84dd1a22103c0d68abd00ee062470780510f421f34005800700060d1c06781f90ac615e435983cd0002011a00acb7312ca2024189837704ba257c47684bb010a021c3d083ab00863f442778014802700144e687bf0f720fb2005c007001a00140088f291372003c0278003139a004c4ff91b51072002c3dc83f5041e09144fe8b7306320a240da896112ca0cac61d88090d5a381407e83791a221d3c2014015881a2982009c013000a273407f89f50f7e003c00680070022044401640138026003c0068005139a004400189fd135a27a4850899523ba477c6ae4013802e00444dc87a50cfa00144e680ff13ea) (ReplayFast.packedGroup 4 0x36005800713e2000443c89f30f4e000c84e834503ee00144e682ad01e227d44fb85b1051e003c73680130fc21f8c26a8bd315a2054c20a815903ea1acc06589f900a21944230400b8002000c1f989b91ade0f4c16b8b830fc21354005887902aa03ec56880290276054c0f58d448017000400389b9159a0f4c1f98d6f0006014c2be87170495001e00389f30ade002c56080268017000400389f300162c7411a847e8017001c4f9856f000227fc5978005139a268c00189f7000e27cc2b78001159a2bac4dc83430f42003c4fe87e901ca3aaa003c04f0002001c20786230a6a004c00289cd001e03c469488c51a9e0b5c08089fd13ea01bc4b886a501d613dc4d182a7001627e41258659189227fc227844d0fd203a45728d5512ba057c101400b800a27344d1800101e227d427b800f13fa2c3c4c5803b01ca0c8c2fb8653032e06fa003c001118a26e400387a7000a2734156840f0a6a262c037897101020c7400589f509ee395c6f488f313fe226c6fe82f5075206e44fc8df70002004c0078b8f01060a12005c0f10001001e000806f12e2020400389a30016000418089fd0f4e00144e68e5711da257c00689ff0fd22dca006c00106020d0c58787ad1a5204b2003c0010c46001c6e1800b81e227d2003c3170a6a000400289cd11e6)) (q (ReplayFast.packedGroup 3 0x3c44fa8c8b0b620a3c73680050f3a1c1401c8b7480130004003800f0006003415e827f0002003415e800713e2000c0048bdf12e200144e6800b055a03c44fa89f70b620a3c0078e6d134601e418b83a70b09003600489710016001c4f8800313ee000407889f30afa036c3a18b2f1345002600582eb000203c400780030026001443c81f70d4a00341eb84fb00121acc1158083043a0a12004c00713e2000c0008879001a0f5c27d84ab075203c44f980db03ee1a9484e8005139a002c156828f13ea003c4fe89f71cda004c4fc83a30f4e16c432880091176216c78891bf010e0bb448e887f087e0bf414b81290b15) (q (ReplayFast.packedGroup 2 0x1fa400589a3001a27e43ce87050ca23542006c005139a002c4d182a7000e27c400189f7001e27f400489ff0fd2000407889f51cda2c3c4c5805f0f3e27cc43c808b12e1002e000800701e2003c0018ac5073a002c4fc86b305820e92005c001000e27c45978563158a1a9400189f7001e27f400489ff0fd2) (ReplayFast.packedGroup 0 0x8005139a001c7368003001e03c44fb89fd13ea0a3c00489ff1916)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1825502 : (runProg 6 (evenMask 217) (s1825502,get4 s1825502 0) p1825502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h36 h50 h60 h62 h100 h114 h122 h123 h125 h128
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have u126 := (R (R (R Z4111 u36 36) u62 62) u100 100)
  have good : Claims4 f s1825502 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3331,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1004,Z4113,Z1004,Z1004⟩,Z1613,Z2413⟩,⟨⟨Z484,Z3539,Z484,Z484⟩,Z1172,(R Z1900 u69 69),Z2606⟩,⟨⟨(R u6 Z650 6),Z3758,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1360,(R u121 Z2093 121),Z2808⟩,⟨⟨(R u65 Z834 65),Z4031,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1492,Z2285,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3382,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z1048,Z4136,Z1048,Z1048⟩,(R u1 Z1653 1),Z2433⟩,⟨⟨(R Z522 u67 67),Z3593,(R Z522 u67 67),(R Z522 u67 67)⟩,(R Z1214 u72 72),(R u70 Z1947 70),(R Z2645 u123 123)⟩,⟨⟨(R u7 Z700 7),Z3789,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1387,Z2141,Z2837⟩,⟨⟨Z876,Z4050,Z876,Z876⟩,(R u126 Z1523 126),Z2317,(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3437,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u70 Z1095 70),(R (R Z1715 u2 2) u36 36),Z2472⟩,⟨⟨Z565,Z3633,Z565,Z565⟩,(R u121 Z1257 121),Z1979,Z2721⟩,⟨⟨Z739,Z3831,Z739,Z739⟩,(R u124 Z1417 124),Z2193,Z2857⟩,⟨⟨(R Z921 u3 3),Z4069,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1550,(R u126 Z2361 126),(R u126 Z3204 126)⟩⟩,⟨⟨⟨Z450,Z3495,Z450,Z450⟩,(R u7 Z1130 7),(R (R Z1796 u67 67) u100 100),(R u121 Z2528 121)⟩,⟨⟨Z599,Z3710,Z599,Z599⟩,(R Z1317 u122 122),(R (R Z2034 u8 8) u36 36),Z2757⟩,⟨⟨(R Z789 u72 72),Z3884,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1460,(R Z2222 u123 123),Z2901⟩,⟨⟨Z973,Z4091,Z973,Z973⟩,Z1576,Z2388,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3339,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1025 u5 5),Z4118,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1618,Z2418⟩,⟨⟨(R Z495 u3 3),Z3566,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1181,Z1905,Z2616⟩,⟨⟨(R u70 Z664 70),Z3762,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1371 u123 123),(R u121 Z2102 121),Z2813⟩,⟨⟨Z845,Z4035,Z845,Z845⟩,Z1509,Z2294,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3388,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z4143,Z1057,Z1057⟩,(R u65 Z1673 65),Z2444⟩,⟨⟨Z527,Z3609,Z527,Z527⟩,(R u57 Z1225 57),Z1952,(R u50 Z2651 50)⟩,⟨⟨Z709,Z3803,Z709,Z709⟩,Z1403,Z2156,Z2841⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4054,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1534,(R Z2326 u125 125),(R u124 Z3098 124)⟩⟩,⟨⟨⟨(R u65 Z409 65),Z3445,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u70 Z1102 70),Z1746,(R Z2485 u128 128)⟩,⟨⟨Z571,Z3651,Z571,Z571⟩,Z1263,(R u71 Z1994 71),Z2729⟩,⟨⟨Z752,Z3839,Z752,Z752⟩,Z1422,Z2198,Z2868⟩,⟨⟨Z928,Z4076,Z928,Z928⟩,Z1562,(R u126 Z2367 126),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨Z459,Z3508,Z459,Z459⟩,(R u71 Z1144 71),Z1866,(R Z2537 u114 114)⟩,⟨⟨Z616,Z3716,Z616,Z616⟩,(R Z1321 u122 122),(R (R Z2062 u72 72) u100 100),(R u50 Z2766 50)⟩,⟨⟨(R u1 Z798 1),Z4016,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1471,Z2230,(R Z2909 u128 128)⟩,⟨⟨Z981,Z4096,Z981,Z981⟩,Z1582,Z2393,Z3272⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3353,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z1032,Z4124,Z1032,Z1032⟩,(R Z1636 u128 128),Z2422⟩,⟨⟨Z504,Z3572,Z504,Z504⟩,Z1198,(R u6 Z1920 6),Z2626⟩,⟨⟨(R u70 Z673 70),Z3776,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1375,(R u121 Z2109 121),Z2818⟩,⟨⟨(R u50 Z854 50),Z4039,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1513,Z2301,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3415,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1071 6),Z4157,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1682 65),Z2457⟩,⟨⟨Z552,Z3616,Z552,Z552⟩,(R u57 Z1232 57),(R u7 Z1967 7),Z2680⟩,⟨⟨(R u71 Z721 71),Z3809,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1407,(R Z2168 u122 122),Z2846⟩,⟨⟨Z900,Z4059,Z900,Z900⟩,Z1538,Z2330,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨⟨Z421,Z3467,Z421,Z421⟩,(R u7 Z1113 7),(R (R Z1768 u3 3) u36 36),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z577,Z3666,Z577,Z577⟩,Z1292,(R u71 Z2002 71),Z2745⟩,⟨⟨(R Z761 u8 8),Z3861,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1439,Z2207,Z2885⟩,⟨⟨Z935,Z4080,Z935,Z935⟩,Z1566,(R u126 Z2374 126),Z3232⟩⟩,⟨⟨⟨(R Z469 u66 66),Z3515,(R Z469 u66 66),(R Z469 u66 66)⟩,(R u71 Z1152 71),(R Z1876 u5 5),(R u50 Z2562 50)⟩,⟨⟨(R Z628 u69 69),Z3722,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1344,(R u57 Z2070 57),Z2783⟩,⟨⟨(R u1 Z808 1),(R (R Z4020 u36 36) u100 100),(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1479 u125 125),Z2253,(R u57 Z2915 57)⟩,⟨⟨Z990,(R (R Z4102 u36 36) u100 100),Z990,Z990⟩,Z1586,Z2398,Z3317⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3375,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1039,Z4131,Z1039,Z1039⟩,Z1640,Z2429⟩,⟨⟨Z513,Z3578,Z513,Z513⟩,Z1207,(R u70 Z1940 70),Z2639⟩,⟨⟨(R u70 Z679 70),Z3783,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1380,Z2132,Z2833⟩,⟨⟨(R u50 Z863 50),Z4044,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1518,Z2307,(R u57 (R u50 Z2955 50) 57)⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3425,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u70 Z1086 70),Z1693,Z2462⟩,⟨⟨Z557,Z3620,Z557,Z557⟩,(R u121 Z1249 121),(R u7 Z1974 7),Z2700⟩,⟨⟨(R u71 Z729 71),Z3827,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u124 Z1411 124),Z2183,Z2853⟩,⟨⟨Z907,(R (R Z4065 u36 36) u100 100),Z907,Z907⟩,Z1543,Z2340,(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z434,Z3483,Z434,Z434⟩,(R u7 Z1122 7),Z1786,(R u57 Z2499 57)⟩,⟨⟨Z587,Z3694,Z587,Z587⟩,Z1296,Z2011,(R Z2751 u125 125)⟩,⟨⟨Z778,Z3880,Z778,Z778⟩,Z1453,(R Z2217 u123 123),Z2891⟩,⟨⟨(R Z945 u67 67),Z4085,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1571,Z2384,Z3236⟩⟩,⟨⟨⟨Z477,Z3522,Z477,Z477⟩,Z1158,Z1889,(R u50 Z2566 50)⟩,⟨⟨(R u6 Z638 6),Z3737,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1351,(R u57 Z2078 57),(R u126 Z2794 126)⟩,⟨⟨(R u65 Z824 65),Z4024,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1483,(R u124 Z2265 124),(R u57 Z2919 57)⟩,⟨⟨Z999,(R (R Z4107 u36 36) u100 100),Z999,Z999⟩,Z1608,Z2409,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3333,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1013,Z4114,Z1013,Z1013⟩,Z1614,Z2414⟩,⟨⟨Z487,Z3546,Z487,Z487⟩,Z1174,(R Z1901 u69 69),Z2607⟩,⟨⟨(R u6 Z651 6),Z3759,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1362,(R u121 Z2096 121),Z2810⟩,⟨⟨(R u65 Z835 65),Z4032,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1493,Z2287,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3384,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R Z1051 u69 69),Z4139,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1659 1),Z2435⟩,⟨⟨(R Z524 u67 67),Z3596,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1216,(R u70 Z1949 70),(R Z2646 u123 123)⟩,⟨⟨(R u7 Z701 7),Z3791,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1389,Z2144,Z2838⟩,⟨⟨Z882,(R (R Z4051 u36 36) u100 100),Z882,Z882⟩,(R u126 Z1525 126),Z2320,(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z3439,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u70 Z1097 70),(R (R (R Z1742 u66 66) u100 100) u114 114),Z2474⟩,⟨⟨Z566,Z3641,Z566,Z566⟩,(R u121 Z1258 121),(R u71 Z1988 71),Z2722⟩,⟨⟨Z745,Z3833,Z745,Z745⟩,(R u124 Z1419 124),Z2194,Z2858⟩,⟨⟨(R Z924 u3 3),Z4071,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1553,Z2362,(R (R u126 (R (R Z3205 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨Z451,Z3500,Z451,Z451⟩,Z1132,Z1852,(R u121 Z2529 121)⟩,⟨⟨(R Z601 u5 5),Z3712,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1318 u122 122),Z2045,(R u50 Z2759 50)⟩,⟨⟨(R Z791 u72 72),Z3885,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1462,Z2223,Z2904⟩,⟨⟨Z975,Z4092,Z975,Z975⟩,Z1578,Z2389,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3341,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1027 u5 5),Z4119,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1624,Z2419⟩,⟨⟨(R Z496 u3 3),Z3568,(R Z496 u3 3),(R Z496 u3 3)⟩,(R Z1186 u8 8),(R u6 Z1909 6),Z2618⟩,⟨⟨(R u70 Z667 70),Z3763,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1372 u123 123),(R u121 Z2104 121),Z2814⟩,⟨⟨Z847,(R (R Z4036 u36 36) u100 100),Z847,Z847⟩,Z1510,Z2297,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3390,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u6 Z1060 6),Z4146,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u65 Z1676 65),Z2446⟩,⟨⟨Z528,Z3613,Z528,Z528⟩,(R u57 Z1226 57),Z1958,Z2654⟩,⟨⟨(R u71 Z714 71),Z3805,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1404,(R Z2164 u122 122),Z2843⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4055,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1535,(R Z2327 u125 125),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3446,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1103 70),Z1757,(R Z2486 u128 128)⟩,⟨⟨Z574,Z3661,Z574,Z574⟩,Z1269,(R u71 Z1997 71),Z2730⟩,⟨⟨Z755,Z3840,Z755,Z755⟩,Z1428,Z2201,Z2880⟩,⟨⟨Z929,Z4077,Z929,Z929⟩,Z1563,(R u126 Z2369 126),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩⟩,⟨⟨⟨Z463,Z3509,Z463,Z463⟩,(R u71 Z1146 71),Z1869,(R u50 Z2551 50)⟩,⟨⟨Z622,Z3718,Z622,Z622⟩,Z1322,(R (R Z2063 u72 72) u100 100),(R Z2777 u62 62)⟩,⟨⟨(R u1 Z802 1),Z4017,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1476 u125 125),Z2236,(R Z2910 u128 128)⟩,⟨⟨Z984,Z4097,Z984,Z984⟩,Z1583,Z2394,Z3273⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3359,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z1034,Z4126,Z1034,Z1034⟩,(R Z1637 u128 128),Z2424⟩,⟨⟨Z506,Z3574,Z506,Z506⟩,Z1200,(R u6 Z1923 6),Z2627⟩,⟨⟨(R u70 Z674 70),Z3778,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1376,Z2112,Z2820⟩,⟨⟨Z856,Z4040,Z856,Z856⟩,(R u126 Z1514 126),Z2302,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3417,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1073 6),Z4158,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1684 65),Z2458⟩,⟨⟨Z553,Z3617,Z553,Z553⟩,(R u57 Z1234 57),(R u7 Z1968 7),(R u124 Z2682 124)⟩,⟨⟨(R u71 Z723 71),Z3817,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u124 Z1408 124),(R Z2169 u122 122),Z2847⟩,⟨⟨Z902,Z4062,Z902,Z902⟩,Z1539,Z2331,(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨⟨Z424,Z3469,Z424,Z424⟩,(R u7 Z1116 7),(R (R Z1769 u3 3) u36 36),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z578,Z3670,Z578,Z578⟩,Z1293,(R u71 Z2003 71),(R Z2747 u125 125)⟩,⟨⟨Z771,Z3866,Z771,Z771⟩,Z1440,Z2209,Z2886⟩,⟨⟨Z937,Z4081,Z937,Z937⟩,Z1567,Z2377,Z3233⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3517,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u71 Z1153 71),Z1880,(R u50 Z2563 50)⟩,⟨⟨(R Z631 u69 69),Z3724,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1345,(R u57 Z2072 57),(R u126 Z2787 126)⟩,⟨⟨(R u1 Z811 1),Z4021,(R u1 Z811 1),(R u1 Z811 1)⟩,(R Z1480 u125 125),(R u124 Z2255 124),(R u57 Z2916 57)⟩,⟨⟨Z992,(R (R Z4103 u36 36) u100 100),Z992,Z992⟩,Z1587,Z2399,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3376,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1041,Z4132,Z1041,Z1041⟩,(R u1 Z1644 1),Z2430⟩,⟨⟨Z516,Z3579,Z516,Z516⟩,(R Z1210 u72 72),(R u70 Z1941 70),(R Z2641 u123 123)⟩,⟨⟨Z686,Z3784,Z686,Z686⟩,Z1381,Z2135,Z2834⟩,⟨⟨(R Z866 u2 2),Z4047,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1519,Z2309,(R u57 Z2956 57)⟩⟩,⟨⟨⟨Z391,Z3427,Z391,Z391⟩,(R u70 Z1089 70),Z1698,Z2466⟩,⟨⟨Z560,Z3625,Z560,Z560⟩,(R u121 Z1251 121),(R u7 Z1976 7),Z2702⟩,⟨⟨(R u71 Z730 71),Z3828,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1412,Z2188,Z2854⟩,⟨⟨Z911,Z4066,Z911,Z911⟩,Z1544,Z2342,(R u57 Z3122 57)⟩⟩,⟨⟨⟨Z437,Z3486,Z437,Z437⟩,(R u7 Z1126 7),Z1789,(R u57 Z2502 57)⟩,⟨⟨Z590,Z3696,Z590,Z590⟩,Z1298,Z2019,(R Z2752 u125 125)⟩,⟨⟨Z784,Z3881,Z784,Z784⟩,Z1454,(R Z2219 u123 123),Z2892⟩,⟨⟨(R Z947 u67 67),Z4086,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1572,Z2385,Z3237⟩⟩,⟨⟨⟨Z478,Z3524,Z478,Z478⟩,Z1163,Z1890,(R u50 Z2567 50)⟩,⟨⟨(R u6 Z644 6),Z3739,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1353,(R u57 Z2080 57),(R Z2802 u114 114)⟩,⟨⟨(R u65 Z828 65),Z4026,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1484,(R u124 Z2268 124),(R u57 Z2920 57)⟩,⟨⟨Z1000,(R (R Z4108 u36 36) u100 100),Z1000,Z1000⟩,Z1609,Z2410,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3335,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1019,Z4115,Z1019,Z1019⟩,Z1615,Z2415⟩,⟨⟨Z490,Z3563,Z490,Z490⟩,Z1176,(R Z1902 u69 69),Z2610⟩,⟨⟨(R u6 Z653 6),Z3760,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1365,(R u121 Z2098 121),Z2811⟩,⟨⟨(R u65 Z837 65),Z4033,(R u65 Z837 65),(R u65 Z837 65)⟩,(R Z1505 u62 62),Z2289,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3385,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1053 u69 69),Z4141,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1661,Z2437⟩,⟨⟨(R Z525 u67 67),Z3598,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u57 Z1220 57),(R u70 Z1950 70),Z2647⟩,⟨⟨(R u7 Z703 7),Z3792,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1392,Z2145,Z2839⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4052,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,(R u126 Z1526 126),(R Z2323 u125 125),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3441,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u70 Z1099 70),(R (R (R Z1743 u66 66) u100 100) u114 114),(R Z2482 u128 128)⟩,⟨⟨Z568,Z3645,Z568,Z568⟩,(R u121 Z1260 121),(R u71 Z1991 71),Z2723⟩,⟨⟨Z746,Z3835,Z746,Z746⟩,(R u124 Z1420 124),Z2195,Z2859⟩,⟨⟨Z925,Z4072,Z925,Z925⟩,Z1558,(R u126 Z2363 126),(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨Z454,Z3501,Z454,Z454⟩,(R u71 Z1139 71),Z1860,(R u121 Z2531 121)⟩,⟨⟨(R Z602 u5 5),Z3713,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1319 u122 122),(R (R Z2059 u72 72) u100 100),(R u50 Z2760 50)⟩,⟨⟨Z792,Z3886,Z792,Z792⟩,Z1465,Z2224,(R Z2906 u128 128)⟩,⟨⟨Z976,Z4093,Z976,Z976⟩,Z1579,Z2390,(R (R Z3262 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3351,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z1028 u5 5),Z4122,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1625,Z2420⟩,⟨⟨(R Z500 u3 3),Z3569,(R Z500 u3 3),(R Z500 u3 3)⟩,Z1194,(R u6 Z1912 6),Z2623⟩,⟨⟨(R u70 Z668 70),Z3764,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1373 u123 123),(R u121 Z2106 121),Z2815⟩,⟨⟨(R u50 Z849 50),Z4037,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u126 Z1511 126),Z2299,(R u57 Z2929 57)⟩⟩,⟨⟨⟨Z368,Z3408,Z368,Z368⟩,⟨(R u6 Z1063 6),Z4153,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1679 65),Z2450⟩,⟨⟨Z538,Z3614,Z538,Z538⟩,(R u57 Z1229 57),(R u7 Z1962 7),(R u50 Z2660 50)⟩,⟨⟨(R u71 Z717 71),Z3806,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u124 Z1405 124),(R Z2166 u122 122),Z2844⟩,⟨⟨Z898,Z4057,Z898,Z898⟩,Z1536,(R Z2328 u125 125),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3462,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1105,Z1760,(R Z2487 u128 128)⟩,⟨⟨Z575,Z3663,Z575,Z575⟩,Z1290,(R u71 Z1999 71),Z2732⟩,⟨⟨Z758,Z3841,Z758,Z758⟩,Z1430,Z2203,Z2881⟩,⟨⟨Z931,(R (R Z4078 u36 36) u100 100),Z931,Z931⟩,Z1564,(R u126 Z2371 126),Z3211⟩⟩,⟨⟨⟨Z466,Z3510,Z466,Z466⟩,(R u71 Z1148 71),(R Z1874 u5 5),(R u50 Z2557 50)⟩,⟨⟨Z625,Z3719,Z625,Z625⟩,Z1330,Z2064,(R u126 Z2781 126)⟩,⟨⟨(R u1 Z804 1),Z4018,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1477 u125 125),Z2250,(R Z2911 u128 128)⟩,⟨⟨Z986,Z4098,Z986,Z986⟩,Z1584,Z2395,Z3274⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z3372,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z1035,Z4127,Z1035,Z1035⟩,(R Z1638 u128 128),Z2425⟩,⟨⟨Z507,Z3575,Z507,Z507⟩,Z1202,(R u6 Z1925 6),Z2630⟩,⟨⟨(R u70 Z676 70),Z3780,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1377,Z2117,Z2823⟩,⟨⟨(R u50 Z858 50),Z4042,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u126 Z1516 126),Z2304,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3422,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1077 6),Z4161,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u65 Z1685 65),Z2460⟩,⟨⟨Z554,Z3618,Z554,Z554⟩,(R u57 Z1235 57),(R u7 Z1971 7),(R u124 Z2691 124)⟩,⟨⟨(R u71 Z726 71),Z3823,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1409,Z2170,Z2849⟩,⟨⟨Z903,Z4063,Z903,Z903⟩,Z1540,Z2333,(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z425,Z3470,Z425,Z425⟩,(R u7 Z1118 7),Z1783,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z579,Z3683,Z579,Z579⟩,Z1294,(R u71 Z2004 71),(R Z2748 u125 125)⟩,⟨⟨Z775,Z3868,Z775,Z775⟩,Z1450,Z2211,Z2888⟩,⟨⟨Z939,Z4082,Z939,Z939⟩,Z1569,Z2382,Z3234⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3519,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u71 Z1155 71),Z1883,(R u50 Z2564 50)⟩,⟨⟨Z633,Z3733,Z633,Z633⟩,Z1346,(R u57 Z2074 57),(R u126 Z2788 126)⟩,⟨⟨Z814,Z4022,Z814,Z814⟩,Z1481,(R u124 Z2259 124),(R u57 Z2917 57)⟩,⟨⟨Z996,(R (R Z4104 u36 36) u100 100),Z996,Z996⟩,Z1589,Z2401,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3378,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,Z4134,Z1043,Z1043⟩,(R u1 Z1647 1),Z2431⟩,⟨⟨Z519,Z3589,Z519,Z519⟩,(R Z1212 u72 72),(R u70 Z1944 70),(R Z2642 u123 123)⟩,⟨⟨(R u7 Z691 7),Z3786,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1383,Z2138,Z2835⟩,⟨⟨Z872,Z4048,Z872,Z872⟩,(R u126 Z1520 126),Z2311,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3428,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1091 70),(R u50 Z1701 50),Z2468⟩,⟨⟨Z562,Z3629,Z562,Z562⟩,(R u121 Z1252 121),(R u7 Z1977 7),Z2703⟩,⟨⟨(R u71 Z732 71),Z3829,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u124 Z1414 124),Z2191,Z2855⟩,⟨⟨Z913,Z4067,Z913,Z913⟩,Z1547,(R u126 Z2358 126),(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z440,Z3488,Z440,Z440⟩,(R u7 Z1127 7),(R (R Z1794 u67 67) u100 100),(R u57 Z2503 57)⟩,⟨⟨Z593,Z3707,Z593,Z593⟩,Z1306,Z2025,Z2753⟩,⟨⟨(R Z786 u72 72),Z3882,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1457,(R Z2220 u123 123),Z2897⟩,⟨⟨(R Z950 u67 67),Z4089,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1573,Z2386,Z3257⟩⟩,⟨⟨⟨Z480,Z3530,Z480,Z480⟩,Z1168,Z1892,Z2594⟩,⟨⟨(R u6 Z647 6),Z3756,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1354,(R u57 Z2081 57),Z2806⟩,⟨⟨(R u65 Z830 65),Z4027,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1486,(R Z2271 u100 100),(R u57 Z2921 57)⟩,⟨⟨Z1001,(R (R Z4109 u36 36) u100 100),Z1001,Z1001⟩,Z1610,Z2411,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3337,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1022,Z4117,Z1022,Z1022⟩,Z1616,Z2416⟩,⟨⟨Z493,Z3564,Z493,Z493⟩,Z1178,(R Z1903 u69 69),Z2615⟩,⟨⟨(R u70 Z661 70),Z3761,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1370 u123 123),(R u121 Z2100 121),Z2812⟩,⟨⟨Z840,Z4034,Z840,Z840⟩,Z1508,Z2291,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3386,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1054 u69 69),Z4142,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1670 65),Z2438⟩,⟨⟨(R Z526 u67 67),Z3603,(R Z526 u67 67),(R Z526 u67 67)⟩,(R u57 Z1223 57),(R u70 Z1951 70),(R u50 Z2648 50)⟩,⟨⟨(R u7 Z704 7),Z3801,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1402,Z2147,Z2840⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4053,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1528,(R Z2325 u125 125),(R u57 Z3015 57)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3443,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1100 70),(R (R (R Z1745 u66 66) u100 100) u114 114),(R Z2484 u128 128)⟩,⟨⟨Z569,Z3649,Z569,Z569⟩,(R u121 Z1261 121),(R u71 Z1993 71),Z2726⟩,⟨⟨Z749,Z3837,Z749,Z749⟩,(R u124 Z1421 124),Z2197,Z2862⟩,⟨⟨Z926,Z4073,Z926,Z926⟩,Z1561,(R u126 Z2365 126),(R (R u126 (R (R Z3207 u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨⟨Z457,Z3505,Z457,Z457⟩,(R u71 Z1142 71),Z1863,(R u121 Z2532 121)⟩,⟨⟨Z612,Z3715,Z612,Z612⟩,(R Z1320 u122 122),(R (R Z2060 u72 72) u100 100),(R u50 Z2765 50)⟩,⟨⟨(R u1 Z795 1),Z4015,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1466,Z2227,(R Z2907 u128 128)⟩,⟨⟨Z977,Z4094,Z977,Z977⟩,Z1581,Z2392,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3352,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨Z1031,Z4123,Z1031,Z1031⟩,(R Z1635 u128 128),Z2421⟩,⟨⟨Z503,Z3570,Z503,Z503⟩,Z1196,(R u6 Z1918 6),Z2624⟩,⟨⟨(R u70 Z670 70),Z3775,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1374 u123 123),(R u121 Z2107 121),Z2817⟩,⟨⟨Z850,Z4038,Z850,Z850⟩,Z1512,Z2300,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3412,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1069 6),Z4154,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1681 65),Z2456⟩,⟨⟨Z550,Z3615,Z550,Z550⟩,(R u57 Z1231 57),(R u7 Z1965 7),(R u124 Z2678 124)⟩,⟨⟨(R u71 Z720 71),Z3808,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1406,(R Z2167 u122 122),Z2845⟩,⟨⟨Z899,Z4058,Z899,Z899⟩,Z1537,Z2329,(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨⟨Z417,Z3463,Z417,Z417⟩,Z1110,Z1763,Z2488⟩,⟨⟨Z576,Z3665,Z576,Z576⟩,Z1291,(R u71 Z2000 71),Z2733⟩,⟨⟨(R Z760 u8 8),Z3854,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1431,Z2205,Z2884⟩,⟨⟨Z933,Z4079,Z933,Z933⟩,Z1565,(R u126 Z2372 126),Z3231⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3512,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u71 Z1150 71),(R Z1875 u5 5),(R u50 Z2560 50)⟩,⟨⟨(R Z627 u69 69),Z3721,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1336,(R u57 Z2067 57),Z2782⟩,⟨⟨(R u1 Z806 1),Z4019,(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1478 u125 125),(R u124 Z2252 124),(R u57 Z2914 57)⟩,⟨⟨Z987,Z4101,Z987,Z987⟩,Z1585,Z2396,Z3284⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z3373,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨Z1037,Z4128,Z1037,Z1037⟩,(R Z1639 u128 128),Z2427⟩,⟨⟨Z510,Z3577,Z510,Z510⟩,Z1204,(R u70 Z1938 70),Z2632⟩,⟨⟨(R u70 Z677 70),Z3782,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1378,Z2126,Z2824⟩,⟨⟨(R u50 Z860 50),Z4043,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u126 Z1517 126),Z2306,(R u57 (R u50 Z2954 50) 57)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3424,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨Z1079,Z4164,Z1079,Z1079⟩,Z1687,Z2461⟩,⟨⟨Z556,Z3619,Z556,Z556⟩,(R u121 Z1246 121),(R u7 Z1973 7),(R (R Z2696 u100 100) u114 114)⟩,⟨⟨(R u71 Z727 71),Z3826,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u124 Z1410 124),Z2179,Z2850⟩,⟨⟨Z905,Z4064,Z905,Z905⟩,Z1541,Z2336,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z431,Z3472,Z431,Z431⟩,(R u7 Z1120 7),Z1784,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z580,Z3690,Z580,Z580⟩,Z1295,Z2005,(R Z2750 u125 125)⟩,⟨⟨Z777,Z3875,Z777,Z777⟩,Z1451,Z2214,Z2889⟩,⟨⟨Z942,Z4084,Z942,Z942⟩,Z1570,Z2383,Z3235⟩⟩,⟨⟨⟨Z474,Z3521,Z474,Z474⟩,(R u71 Z1156 71),Z1886,(R u50 Z2565 50)⟩,⟨⟨(R u6 Z635 6),Z3735,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1347,(R u57 Z2076 57),(R u126 Z2793 126)⟩,⟨⟨(R u65 Z821 65),Z4023,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1482,(R u124 Z2261 124),(R u57 Z2918 57)⟩,⟨⟨Z998,(R (R Z4105 u36 36) u100 100),Z998,Z998⟩,Z1590,Z2404,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z3380,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z4135,Z1045,Z1045⟩,(R u1 Z1650 1),Z2432⟩,⟨⟨(R Z521 u67 67),Z3591,(R Z521 u67 67),(R Z521 u67 67)⟩,(R Z1213 u72 72),(R u70 Z1946 70),(R Z2644 u123 123)⟩,⟨⟨(R u7 Z697 7),Z3787,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1386,Z2140,Z2836⟩,⟨⟨Z873,Z4049,Z873,Z873⟩,(R u126 Z1522 126),Z2315,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3434,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1093 70),(R u50 Z1710 50),Z2470⟩,⟨⟨Z563,Z3632,Z563,Z563⟩,(R u121 Z1255 121),(R u7 Z1978 7),Z2713⟩,⟨⟨Z735,Z3830,Z735,Z735⟩,(R u124 Z1416 124),Z2192,Z2856⟩,⟨⟨Z916,Z4068,Z916,Z916⟩,Z1549,Z2360,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3489,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u7 Z1129 7),(R (R Z1795 u67 67) u100 100),(R u121 Z2525 121)⟩,⟨⟨Z596,Z3708,Z596,Z596⟩,Z1312,(R (R Z2033 u8 8) u36 36),(R u50 Z2754 50)⟩,⟨⟨(R Z787 u72 72),Z3883,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1459,(R Z2221 u123 123),Z2898⟩,⟨⟨Z951,(R (R Z4090 u36 36) u100 100),Z951,Z951⟩,Z1575,Z2387,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z481,Z3531,Z481,Z481⟩,Z1170,Z1895,Z2601⟩,⟨⟨(R u6 Z648 6),Z3757,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1359,(R u57 Z2083 57),Z2807⟩,⟨⟨(R u65 Z832 65),Z4028,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1487,Z2276,(R u57 Z2922 57)⟩,⟨⟨Z1002,(R (R Z4112 u36 36) u100 100),Z1002,Z1002⟩,Z1612,Z2412,Z3328⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1825502 ok1825502)
