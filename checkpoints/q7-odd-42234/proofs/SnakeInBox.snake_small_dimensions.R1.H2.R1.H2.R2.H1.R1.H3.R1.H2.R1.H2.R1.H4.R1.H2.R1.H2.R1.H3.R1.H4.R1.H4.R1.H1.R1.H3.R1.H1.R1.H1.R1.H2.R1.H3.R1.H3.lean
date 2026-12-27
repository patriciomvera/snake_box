import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2454279 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 16040960209) (lf 286725) (lf 286725)) (node (lf 8412526037914533249156) (lf 3359063) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9298023808194401697964) (lf 119860995244116) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 8120967253)) (node (node (lf 1302663) (lf 1153060608667254972) (lf 1302663) (lf 1302663)) (node (lf 129205167055019) (lf 3391869) (lf 129205167055019) (lf 129205167055019)) (lf 106115288670369) (lf 69825498701915)) (node (node (lf 2214797335) (lf 3178765) (lf 2214797335) (lf 2214797335)) (node (lf 3691421747) (lf 14227767303) (lf 3691421747) (lf 3691421747)) (lf 127556637982856) (lf 59930162520133)) (node (node (lf 12819095707) (lf 3211569) (lf 12819095707) (lf 12819095707)) (node (lf 106115288719541) (lf 16643981336) (lf 106115288719541) (lf 106115288719541)) (lf 16040845519) (lf 61030211084387))) (node (node (node (lf 1597603) (lf 1071986469257216176) (lf 1597603) (lf 1597603)) (node (lf 100616656707747) (lf 3408225) (lf 100616656707747) (lf 100616656707747)) (node (lf 34638576148511) (lf 123159932829786) (lf 34638576148511) (lf 34638576148511)) (lf 12765570287955625001034)) (node (node (lf 1812111379) (lf 140203773386943) (lf 1812111379) (lf 1812111379)) (node (lf 90673421238059478307651620) (lf 1089543) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 13356277955) (lf 123710025162959)) (node (node (lf 102815008792731) (lf 3227925) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464594523139899412) (lf 16912449543) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 129207314784459) (lf 127558718357668)) (node (node (lf 87046200935750735069642768) (lf 3522871) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 34638710399019) (lf 139649252048936) (lf 34638710399019) (lf 34638710399019)) (lf 5704933443) (lf 59930565189709))) (node (node (node (lf 1368199) (lf 17181909176) (lf 1368199) (lf 1368199)) (node (lf 57727112241189) (lf 3178857) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015911309487) (lf 138553766936676) (lf 105015911309487) (lf 105015911309487)) (lf 68725718605901)) (node (node (lf 29139004465171) (lf 141304358969569) (lf 29139004465171) (lf 29139004465171)) (node (lf 3154468903) (lf 14362001413) (lf 3154468903) (lf 3154468903)) (lf 125907840311491) (lf 6510338129)) (node (node (lf 6241394717) (lf 3178785) (lf 6241394717) (lf 6241394717)) (node (lf 11437260579116744491030) (lf 14227767313) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7315628109) (lf 130857454854310)) (node (node (lf 6644097059) (lf 3408193) (lf 6644097059) (lf 6644097059)) (node (lf 35738222026797) (lf 116560447045686) (lf 35738222026797) (lf 35738222026797)) (lf 6241820693) (lf 15906676909))) (node (node (node (lf 1679517) (lf 70926889492573) (lf 1679517) (lf 1679517)) (node (lf 8560081976655523119240) (lf 3391859) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 96718788228421268288176160) (lf 123709890928845)) (node (node (lf 30238247673875) (lf 3187075) (lf 30238247673875) (lf 30238247673875)) (node (lf 8781505959783715651750) (lf 17046683653) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15503777987) (lf 9445746397716005126304)) (node (node (lf 2214846491) (lf 3309863) (lf 2214846491) (lf 2214846491)) (node (lf 35737953558553) (lf 16912449553) (lf 35737953558553) (lf 35737953558553)) (lf 7449747535) (lf 1908967)) (node (node (lf 55528894341157) (lf 3293515) (lf 55528894341157) (lf 55528894341157)) (node (lf 95509714830349899919622172) (lf 126456320278586) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 52232641470535) (lf 16040943847)))) (node (node (node (node (lf 286739) (lf 17248936145) (lf 286739) (lf 286739)) (node (lf 30239321546787) (lf 3277145) (lf 30239321546787) (lf 30239321546787)) (node (lf 9298023808193998979228) (lf 128657088397396) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1549291054145634328)) (node (node (lf 1695903) (lf 69826438225983) (lf 1695903) (lf 1695903)) (node (lf 1053944579064422562) (lf 3506557) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 9445602264933595480224) (lf 69825498701855)) (node (node (lf 1677893641) (lf 3293453) (lf 1677893641) (lf 1677893641)) (node (lf 3959873587) (lf 14630469639) (lf 3959873587) (lf 3959873587)) (lf 50033081294923) (lf 57731139018789)) (node (node (lf 14966841503) (lf 3195187) (lf 14966841503) (lf 14966841503)) (node (lf 136902151184567) (lf 100066832859176) (lf 136902151184567) (lf 136902151184567)) (lf 1513254010252525584) (lf 59930565173291))) (node (node (node (lf 303109) (lf 811091) (lf 303109) (lf 303109)) (node (lf 127005875314855) (lf 3309923) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216672815) (lf 136354072559706) (lf 69823216672815) (lf 69823216672815)) (lf 12765570287405265141786)) (node (node (lf 5570224147) (lf 70927023841377) (lf 5570224147) (lf 5570224147)) (node (lf 11879686309) (lf 1089560) (lf 11879686309) (lf 11879686309)) (lf 1613893) (lf 140202833862815)) (node (node (lf 102815008776339) (lf 3424537) (lf 102815008776339) (lf 102815008776339)) (node (lf 103915996881045) (lf 196625) (lf 103915996881045) (lf 103915996881045)) (lf 1053955576194228418) (lf 61029942616163)) (node (node (lf 123708011454621) (lf 3440955) (lf 123708011454621) (lf 123708011454621)) (node (lf 33539064422427) (lf 116560312827956) (lf 33539064422427) (lf 33539064422427)) (lf 5839151123) (lf 68726792429645))) (node (node (node (lf 756683911430455428) (lf 2089213) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727649128485) (lf 3457387) (lf 57727649128485) (lf 57727649128485)) (node (lf 140200551833775) (lf 138553901154406) (lf 140200551833775) (lf 140200551833775)) (lf 68725987057693)) (node (node (lf 46732801155093) (lf 141304358772929) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 15033171973) (lf 7449468967) (lf 7449468967)) (lf 15369674949) (lf 106390194929471084095471648)) (node (node (lf 85837127663781805736280084) (lf 3359011) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105015642742935) (lf 14630469649) (lf 105015642742935) (lf 105015642742935)) (lf 14832738507) (lf 130857387475110)) (node (node (lf 11208532131) (lf 3490115) (lf 11208532131) (lf 11208532131)) (node (lf 33539064504349) (lf 125356540198966) (lf 33539064504349) (lf 33539064504349)) (lf 121510330671253) (lf 139104127590573))) (node (node (node (lf 385041) (lf 1711438235534458972) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 3539315) (lf 58827831877675) (lf 58827831877675)) (lf 106115691421873) (lf 139103322218653)) (node (node (lf 84022336846697872777953286) (lf 3260675) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35737416605737) (lf 1187975) (lf 35737416605737) (lf 35737416605737)) (lf 118211393151171) (lf 7181475939)) (node (node (lf 2080595991) (lf 3457321) (lf 2080595991) (lf 2080595991)) (node (lf 66524279136281) (lf 11274616856) (lf 66524279136281) (lf 66524279136281)) (lf 6375989319) (lf 15638257833)) (node (node (lf 95119098552483) (lf 3408207) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472891) (lf 139650460008506) (lf 139101174472891) (lf 139101174472891)) (lf 122609976533143) (lf 17114718439)))) (node (node (node (node (lf 1204357) (lf 15906709713) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 3490139) (lf 56628540153895) (lf 56628540153895)) (node (lf 35738356244511) (lf 119861129461846) (lf 35738356244511) (lf 35738356244511)) (lf 52233044189211)) (node (node (lf 270353) (lf 14093889002892771967038) (lf 270353) (lf 270353)) (node (lf 4094009387) (lf 3408255) (lf 4094009387) (lf 4094009387)) (lf 4765294659) (lf 69825364451359)) (node (node (lf 50029725442067) (lf 3244303) (lf 50029725442067) (lf 50029725442067)) (node (lf 3959840787) (lf 15301640199) (lf 3959840787) (lf 3959840787)) (lf 58829979639883) (lf 13134568224772871192612)) (node (node (lf 35736342749209) (lf 3424565) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614280873) (lf 117659019165736) (lf 136901614280873) (lf 136901614280873)) (lf 1712335) (lf 58830516477995))) (node (node (node (lf 1351813) (lf 2039929) (lf 1351813) (lf 1351813)) (node (lf 127005875364007) (lf 3457381) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115691405487) (lf 126458870415456) (lf 106115691405487) (lf 106115691405487)) (lf 1810525)) (node (node (lf 10134659219) (lf 70927023611969) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 12214255621) (lf 15906218149) (lf 15906218149)) (lf 11953868503918561476612) (lf 140202699579599)) (node (node (lf 981886983952629915) (lf 3244315) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103366241058964) (lf 12080021521) (lf 103366241058964) (lf 103366241058964)) (lf 1679437) (lf 61029808136231)) (node (node (lf 1008911880453062800) (lf 3178813) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 11584834534455804051498) (lf 125356405981236) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1744981) (lf 13429788191944442740780))) (node (node (node (lf 368669) (lf 2089195) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582280) (lf 3342701) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 9371810785588751548574) (lf 139653681234026) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 105181121531399715324264476)) (node (node (lf 117108525670547) (lf 17249050817) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819243183) (lf 15435874309) (lf 12819243183) (lf 12819243183)) (lf 56630151012419) (lf 141302345490641)) (node (node (lf 10805813397) (lf 3522851) (lf 10805813397) (lf 10805813397)) (node (lf 855785096552431766) (lf 15301640209) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906513101) (lf 66527500754985)) (node (node (lf 1351717) (lf 3293509) (lf 1351717) (lf 1351717)) (node (lf 35738221977645) (lf 138550679928886) (lf 35738221977645) (lf 35738221977645)) (lf 120960574849172) (lf 61030076833871))) (node (node (node (lf 647175) (lf 1711436585126035516) (lf 647175) (lf 647175)) (node (lf 10994736874783114616866) (lf 3424633) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691389089) (lf 8265136760400524181660)) (node (node (lf 118208171532435) (lf 3416479) (lf 118208171532435) (lf 118208171532435)) (node (lf 11879702701) (lf 12080021511) (lf 11879702701) (lf 11879702701)) (lf 14027382981) (lf 6913024067)) (node (node (lf 6375596055) (lf 3195179) (lf 6375596055) (lf 6375596055)) (node (lf 31339638497305) (lf 12885426200) (lf 31339638497305) (lf 31339638497305)) (lf 14027448523) (lf 16712016101)) (node (node (lf 125905692565667) (lf 3162451) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115557138605) (lf 123158187999296) (lf 106115557138605) (lf 106115557138605)) (lf 122060220711062) (lf 17114718383)))) (node (node (node (node (lf 1335431) (lf 17248886961) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 3277151) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823350956087) (lf 128657222615126) (lf 69823350956087) (lf 69823350956087)) (lf 52232909905995)) (node (node (lf 1319057) (lf 141304358756543) (lf 1319057) (lf 1319057)) (node (lf 7315267629) (lf 3539327) (lf 7315267629) (lf 7315267629)) (lf 5570617411) (lf 123710025195735)) (node (node (lf 10404224882845128286226) (lf 3391763) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538930286629) (lf 15704342535) (lf 33538930286629) (lf 33538930286629)) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 53328528777241) (lf 3359031) (lf 53328528777241) (lf 53328528777241)) (node (lf 1116998273120780456) (lf 126455112319016) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 15101206733) (lf 13355938164155175485482))) (node (node (node (lf 319495) (lf 1693423836756508728) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 3408231) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691372703) (lf 139653010145376) (lf 106115691372703) (lf 106115691372703)) (lf 53332555816989)) (node (node (lf 1220629) (lf 70926620958785) (lf 1220629) (lf 1220629)) (node (lf 3288719403) (lf 12885426181) (lf 3288719403) (lf 3288719403)) (lf 13758931139) (lf 9371954918370892693662)) (node (node (lf 4093878299) (lf 3522845) (lf 4093878299) (lf 4093878299)) (node (lf 11437260579666835947558) (lf 12482723857) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 7315497035) (lf 13208364209366475784230)) (node (node (lf 3422855203) (lf 3277119) (lf 3422855203) (lf 3422855203)) (node (lf 11584834533905444192282) (lf 138550545711156) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 51132995625029) (lf 15906726061))) (node (node (node (lf 1286289) (lf 1925307) (lf 1286289) (lf 1286289)) (node (lf 101716168335497) (lf 3309935) (lf 101716168335497) (lf 101716168335497)) (lf 1581121) (lf 123709890977949)) (node (node (lf 954848892909928580) (lf 141303956119745) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16040452267) (lf 16643981317) (lf 16040452267) (lf 16040452267)) (lf 12027736546106338197510) (lf 123709890896033)) (node (node (lf 14832345237) (lf 3309861) (lf 14832345237) (lf 14832345237)) (node (lf 31339772813353) (lf 15704342545) (lf 31339772813353) (lf 31339772813353)) (lf 8707854109071898132676) (lf 136904835916005)) (node (node (lf 55528894275619) (lf 3227975) (lf 55528894275619) (lf 55528894275619)) (node (lf 68723839311901) (lf 117660227125306) (lf 68723839311901) (lf 68723839311901)) (lf 5839151175) (lf 69826438291535))) (node (node (node (lf 9961593105864873607174) (lf 16980484317) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102815948431523) (lf 3539321) (lf 102815948431523) (lf 102815948431523)) (lf 106115557171377) (lf 9298167940976408625308)) (node (node (lf 963857191810515078) (lf 3547567) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11879686313) (lf 12482723847) (lf 11879686313) (lf 11879686313)) (lf 14027366537) (lf 106993846205060452603936802)) (node (node (lf 10805829783) (lf 3326251) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023593) (lf 15033171992) (lf 66524816023593) (lf 66524816023593)) (lf 14966972619) (lf 16712016041)) (node (node (lf 125906229469349) (lf 3375445) (lf 125906229469349) (lf 125906229469349)) (node (lf 139101174472861) (lf 136352327729216) (lf 139101174472861) (lf 139101174472861)) (lf 5839167513) (lf 140203773452463))))) (node (node (node (node (node (lf 155655) (lf 16040960177) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 3424599) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9298023808194401697948) (lf 123159530176596) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 6510256153)) (node (node (lf 1433735) (lf 2089087) (lf 1433735) (lf 1433735)) (node (lf 837765199746654370) (lf 3416479) (lf 837765199746654370) (lf 837765199746654370)) (lf 7121298999747529801888) (lf 53332690034719)) (node (node (lf 1677910025) (lf 3195149) (lf 1677910025) (lf 1677910025)) (node (lf 3959857203) (lf 14228185172) (lf 3959857203) (lf 3959857203)) (lf 127557309087880) (lf 59930162520101)) (node (node (lf 14966579355) (lf 3244337) (lf 14966579355) (lf 14966579355)) (node (lf 101717107974313) (lf 16912449560) (lf 101717107974313) (lf 101717107974313)) (lf 8781650092566125297862) (lf 61030211084363))) (node (node (node (lf 873787397950718084) (lf 1153052362329948336) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127004935774371) (lf 3440993) (lf 127004935774371) (lf 127004935774371)) (node (lf 69823216705591) (lf 125358956118106) (lf 69823216705591) (lf 69823216705591)) (lf 12765570287955625000986)) (node (node (lf 3422724115) (lf 1153061708313116862) (lf 3422724115) (lf 3422724115)) (node (lf 11879686315) (lf 139269) (lf 11879686315) (lf 11879686315)) (lf 13624713411) (lf 140202833862871)) (node (node (lf 120407194837147) (lf 3277077) (lf 120407194837147) (lf 120407194837147)) (node (lf 11363464596172608667668) (lf 16912539772) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 120410416439491) (lf 129757741613220)) (node (node (lf 106113677910173) (lf 3211577) (lf 106113677910173) (lf 106113677910173)) (node (lf 34638710399003) (lf 100067638165556) (lf 34638710399003) (lf 34638710399003)) (lf 5704933395) (lf 59930565189677))) (node (node (node (lf 1630343) (lf 16712007864) (lf 1630343) (lf 1630343)) (node (lf 57727649128487) (lf 3359083) (lf 57727649128487) (lf 57727649128487)) (node (lf 105015911309471) (lf 139653278580836) (lf 105015911309471) (lf 105015911309471)) (lf 68725718605853)) (node (node (lf 46732801122323) (lf 141304358969537) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243499) (lf 14362386518) (lf 4228243499) (lf 4228243499)) (lf 125908377182403) (lf 6510338081)) (node (node (lf 4093878293) (lf 3211553) (lf 4093878293) (lf 4093878293)) (node (lf 105015777091751) (lf 14228267092) (lf 105015777091751) (lf 105015777091751)) (lf 100344827939109294114947140) (lf 1071984270166769830)) (node (node (lf 3422904355) (lf 3440961) (lf 3422904355) (lf 3422904355)) (node (lf 35738222026781) (lf 117659958689846) (lf 35738222026781) (lf 35738222026781)) (lf 5704818709) (lf 16980484301))) (node (node (node (lf 1679533) (lf 70926889492541) (lf 1679533) (lf 1679533)) (node (lf 8560118009301034123400) (lf 3424627) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 96718788228421268019740704) (lf 139103322218709)) (node (node (lf 30238650343447) (lf 3195139) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450033) (lf 17046741118) (lf 1450033) (lf 1450033)) (lf 14430101703) (lf 1153045214564843680)) (node (node (lf 2214846487) (lf 3375401) (lf 2214846487) (lf 2214846487)) (node (lf 66524816023607) (lf 16912621692) (lf 66524816023607) (lf 66524816023607)) (lf 5302214727) (lf 15638257833)) (node (node (lf 88253503491431971867082756) (lf 3342667) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557187765) (lf 128655343566906) (lf 106115557187765) (lf 106115557187765)) (lf 52232641470487) (lf 17114718443)))) (node (node (node (node (lf 548883) (lf 17248936113) (lf 548883) (lf 548883)) (node (lf 56627600613411) (lf 3359067) (lf 56627600613411) (lf 56627600613411)) (node (lf 1564735) (lf 136353669906516) (lf 1564735) (lf 1564735)) (lf 1794139)) (node (node (lf 1695919) (lf 1720445434923434078) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 3539325) (lf 1417261) (lf 1417261)) (lf 9445602264933327044768) (lf 69825364451415)) (node (node (lf 3825410069) (lf 3326221) (lf 3825410069) (lf 3825410069)) (node (lf 3691405347) (lf 14630838362) (lf 3691405347) (lf 3691405347)) (lf 58829979623499) (lf 13134568226422340206660)) (node (node (lf 8191210140627843104918) (lf 3277107) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 136901614297257) (lf 102265856147496) (lf 136901614297257) (lf 136901614297257)) (lf 123709085573325) (lf 59930564976683))) (node (node (node (lf 565253) (lf 811059) (lf 565253) (lf 565253)) (node (lf 100617059360931) (lf 3375461) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216672799) (lf 138553095848026) (lf 69823216672799) (lf 69823216672799)) (lf 14967087323)) (node (node (lf 3422773267) (lf 70927023841345) (lf 3422773267) (lf 3422773267)) (node (lf 12685025453) (lf 11274616837) (lf 12685025453) (lf 12685025453)) (lf 55530505150531) (lf 122610245099727)) (node (node (lf 120407194820755) (lf 3490073) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366442524836) (lf 1187864) (lf 103366442524836) (lf 103366442524836)) (lf 1053962173398221003) (lf 57731273482279)) (node (node (lf 864779649745649808) (lf 3473723) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 34638576115755) (lf 117659824472116) (lf 34638576115755) (lf 34638576115755)) (lf 6107586627) (lf 68726792429613))) (node (node (node (lf 237585) (lf 2072811) (lf 237585) (lf 237585)) (node (lf 89462576903014139050622984) (lf 3506539) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 140200551833759) (lf 139653412798566) (lf 140200551833759) (lf 140200551833759)) (lf 68725718556749)) (node (node (lf 46732801187861) (lf 17249050873) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 15033475168) (lf 7449600047) (lf 7449600047)) (lf 125908377247941) (lf 123710025212113)) (node (node (lf 10805813403) (lf 3391779) (lf 10805813403) (lf 10805813403)) (node (lf 104465954168998) (lf 14630920282) (lf 104465954168998) (lf 104465954168998)) (lf 15906480331) (lf 1908841)) (node (node (lf 11476967587) (lf 3539267) (lf 11476967587) (lf 11476967587)) (node (lf 68723570860085) (lf 126456051843126) (lf 68723570860085) (lf 68723570860085)) (lf 14765695172) (lf 9298226494919463764140))) (node (node (node (lf 647185) (lf 1711438235534458940) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 3252619) (lf 58827831894059) (lf 58827831894059)) (lf 106115691421857) (lf 139103053717709)) (node (node (lf 84023517438318590189256710) (lf 3293443) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11215841098488869093392) (lf 196615) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 127008023044291) (lf 6778806339)) (node (node (lf 4228112411) (lf 3506473) (lf 4228112411) (lf 4228112411)) (node (lf 35737953542185) (lf 12080021528) (lf 35737953542185) (lf 35737953542185)) (lf 7449731143) (lf 16712016101)) (node (node (lf 99517145063587) (lf 3490127) (lf 99517145063587) (lf 99517145063587)) (node (lf 103916399665325) (lf 116561118134336) (lf 103916399665325) (lf 103916399665325)) (lf 14899929286) (lf 16040911055)))) (node (node (node (node (lf 1335429) (lf 17248919761) (lf 1335429) (lf 1335429)) (node (lf 56628003266595) (lf 3539291) (lf 56628003266595) (lf 56628003266595)) (node (lf 69823350956091) (lf 123159664394326) (lf 69823350956091) (lf 69823350956091)) (lf 51133398278219)) (node (node (lf 401425) (lf 1720444884026638398) (lf 401425) (lf 401425)) (node (lf 7315234859) (lf 3441023) (lf 7315234859) (lf 7315234859)) (lf 5033730115) (lf 69825364418639)) (node (node (lf 50031738724379) (lf 3260687) (lf 50031738724379) (lf 50031738724379)) (node (lf 92484965266054652776169490) (lf 15301927012) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 58829979607107) (lf 13134568226422339960868)) (node (node (lf 53328528793625) (lf 3473717) (lf 53328528793625) (lf 53328528793625)) (node (lf 136902151184553) (lf 119858042454056) (lf 136902151184553) (lf 136902151184553)) (lf 15101206735) (lf 13355938164705535475786))) (node (node (node (lf 1613957) (lf 70926621024313) (lf 1613957) (lf 1613957)) (node (lf 6715398561535624495238) (lf 3506533) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 106115691405471) (lf 128657893703776) (lf 106115691405471) (lf 106115691405471)) (lf 53332555817045)) (node (node (lf 10403094675) (lf 70926889590881) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 12214902838) (lf 15906349229) (lf 15906349229)) (lf 11953940561512599404548) (lf 140202699579551)) (node (node (lf 1286173) (lf 3277083) (lf 1286173) (lf 1286173)) (node (lf 846777897163456660) (lf 12080783412) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448843) (lf 13208364209916567371846)) (node (node (lf 1335331) (lf 3277117) (lf 1335331) (lf 1335331)) (node (lf 11584834534455804051482) (lf 126455917625396) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 6241820755) (lf 15906726117))) (node (node (node (lf 630813) (lf 2089179) (lf 630813) (lf 630813)) (node (lf 89464347826477860678565896) (lf 3162479) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 9371810785588751483038) (lf 138555109113976) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 123709890978005)) (node (node (lf 117110136283283) (lf 141304224555201) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040468655) (lf 15436128358) (lf 16040468655) (lf 16040468655)) (lf 56630687883331) (lf 123710025113761)) (node (node (lf 12684894365) (lf 3178789) (lf 12684894365) (lf 12684894365)) (node (lf 104465886920854) (lf 15302008932) (lf 104465886920854) (lf 104465886920854)) (lf 14832738501) (lf 66527500738601)) (node (node (lf 29139809902627) (lf 3342661) (lf 29139809902627) (lf 29139809902627)) (node (lf 35738221977629) (lf 139650191573046) (lf 35738221977629) (lf 35738221977629)) (lf 120960574849172) (lf 61030076833839))) (node (node (node (lf 385055) (lf 17249050861) (lf 385055) (lf 385055)) (node (lf 10994736881380318609451) (lf 3449251) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197744825) (lf 9298167940976811344028)) (node (node (lf 118209782145171) (lf 3449251) (lf 118209782145171) (lf 118209782145171)) (node (lf 106114751783081) (lf 12080701492) (lf 106114751783081) (lf 106114751783081)) (lf 15637995717) (lf 6913024035)) (node (node (lf 6375858207) (lf 3244331) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119913) (lf 14227767320) (lf 66524279119913) (lf 66524279119913)) (lf 14966989007) (lf 136904835899561)) (node (node (lf 125906229436579) (lf 3227987) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115557138589) (lf 125357211287616) (lf 106115557138589) (lf 106115557138589)) (lf 122060220711062) (lf 131407411994831)))) (node (node (node (node (lf 1597575) (lf 15638077617) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 3318163) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823350956079) (lf 136353804124246) (lf 69823350956079) (lf 69823350956079)) (lf 52232909905947)) (node (node (lf 1450129) (lf 17114718431) (lf 1450129) (lf 1450129)) (node (lf 4094009381) (lf 3178881) (lf 4094009381) (lf 4094009381)) (lf 5570650179) (lf 123710025195727)) (node (node (lf 10404368998033204142098) (lf 3490067) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782372) (lf 15704580202) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 129206509478091) (lf 130307497435301)) (node (node (lf 53330676293661) (lf 3408183) (lf 53330676293661) (lf 53330676293661)) (node (lf 1116998273120764072) (lf 128654135607336) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 1843409) (lf 1071986469458493610))) (node (node (node (lf 581639) (lf 141303956185273) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 3424615) (lf 1384489) (lf 1384489)) (node (lf 140200686117047) (lf 126459138850916) (lf 140200686117047) (lf 140200686117047)) (lf 51133398294605)) (node (node (lf 15944596496403) (lf 14167680481138641207360) (lf 15944596496403) (lf 15944596496403)) (node (lf 3288719399) (lf 12885991488) (lf 3288719399) (lf 3288719399)) (lf 14295802051) (lf 9371950412022486253726)) (node (node (lf 6241361947) (lf 3408159) (lf 6241361947) (lf 6241361947)) (node (lf 11437260579666835947542) (lf 12483436602) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7315529805) (lf 131407277777063)) (node (node (lf 6644080675) (lf 3309887) (lf 6644080675) (lf 6644080675)) (node (lf 855787295844155546) (lf 139650057355316) (lf 855787295844155546) (lf 855787295844155546)) (lf 51132995624981) (lf 130307900350637))) (node (node (node (lf 1417361) (lf 1794235) (lf 1417361) (lf 1417361)) (node (lf 128105521160359) (lf 3342703) (lf 128105521160359) (lf 128105521160359)) (lf 35738221944865) (lf 121510733455565)) (node (node (lf 954862087519248516) (lf 17248821441) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819226791) (lf 16644087928) (lf 12819226791) (lf 12819226791)) (lf 12027736550504384708614) (lf 1153045214564942032)) (node (node (lf 14832607389) (lf 3162407) (lf 14832607389) (lf 14832607389)) (node (lf 31339772813337) (lf 15704662122) (lf 31339772813337) (lf 31339772813337)) (lf 1695823) (lf 15638257893)) (node (node (lf 29140078370853) (lf 3342663) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570810925) (lf 119859250413626) (lf 68723570810925) (lf 68723570810925)) (lf 6376054855) (lf 69826438291503))) (node (node (node (lf 1302673) (lf 16980484285) (lf 1302673) (lf 1302673)) (node (lf 129204227498147) (lf 3187075) (lf 129204227498147) (lf 129204227498147)) (lf 106115557171361) (lf 1826911)) (node (node (lf 963870386419851398) (lf 3383707) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953460909) (lf 12483354682) (lf 12953460909) (lf 12953460909)) (lf 127557309087940) (lf 1876069)) (node (node (lf 12819112095) (lf 3457325) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023577) (lf 15301640216) (lf 66524816023577) (lf 66524816023577)) (lf 16040714443) (lf 1908905)) (node (node (lf 125906229502117) (lf 3391829) (lf 125906229502117) (lf 125906229502117)) (node (lf 139100905971885) (lf 138551351017536) (lf 139100905971885) (lf 139100905971885)) (lf 8120967255) (lf 9372022478413690945710))))) (node (node (node (node (node (lf 286727) (lf 17248936169) (lf 286727) (lf 286727)) (node (lf 8412526040113757855876) (lf 3178841) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 9298023808194401632412) (lf 125358553464916) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 8120868889)) (node (node (lf 1695879) (lf 70927023726655) (lf 1695879) (lf 1695879)) (node (lf 1053937981860438178) (lf 3441021) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9445602264933595545776) (lf 69825498701911)) (node (node (lf 3825410071) (lf 3244301) (lf 3825410071) (lf 3825410071)) (node (lf 3557187619) (lf 14362001415) (lf 3557187619) (lf 3557187619)) (lf 127557309071496) (lf 59930430971973)) (node (node (lf 12819095703) (lf 3260721) (lf 12819095703) (lf 12819095703)) (node (lf 136901614297269) (lf 17046683672) (lf 136901614297269) (lf 136901614297269)) (lf 1712209) (lf 61030211084331))) (node (node (node (lf 73733) (lf 1153052362061512880) (lf 73733) (lf 73733)) (node (lf 100617059377319) (lf 3490145) (lf 100617059377319) (lf 100617059377319)) (node (lf 69823216705583) (lf 126458467762266) (lf 69823216705583) (lf 69823216705583)) (lf 12765570287955624935450)) (node (node (lf 5570207763) (lf 2105473) (lf 5570207763) (lf 5570207763)) (node (lf 11611234469) (lf 1187973) (lf 11611234469) (lf 11611234469)) (lf 13624729795) (lf 123710025162911)) (node (node (lf 102814874558611) (lf 3211543) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447573) (lf 17046683655) (lf 103916265447573) (lf 103916265447573)) (lf 129206509461699) (lf 1062977070777794724)) (node (node (lf 123705863954589) (lf 3359035) (lf 123705863954589) (lf 123705863954589)) (node (lf 33539064487979) (lf 102266661453876) (lf 33539064487979) (lf 33539064487979)) (lf 6107619411) (lf 68726792478797))) (node (node (node (lf 1122313) (lf 140754200363192) (lf 1122313) (lf 1122313)) (node (lf 57728185999399) (lf 3391851) (lf 57728185999399) (lf 57728185999399)) (node (lf 140200551866551) (lf 128658296356966) (lf 140200551866551) (lf 140200551866551)) (lf 68725987057749)) (node (node (lf 29139004497941) (lf 17249067233) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 14630469637) (lf 7449468971) (lf 7449468971)) (lf 14295867589) (lf 6510321745)) (node (node (lf 6241361941) (lf 3244321) (lf 6241361941) (lf 6241361941)) (node (lf 105015777091735) (lf 14362001425) (lf 105015777091735) (lf 105015777091735)) (lf 14027432139) (lf 127558852591782)) (node (node (lf 6644129827) (lf 3522881) (lf 6644129827) (lf 6644129827)) (node (lf 68723839311931) (lf 119858981978166) (lf 68723839311931) (lf 68723839311931)) (lf 51132995510293) (lf 16980484269))) (node (node (node (lf 918828892453732484) (lf 70926889361469) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118009301034107016) (lf 3473779) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 96718788228420168508112928) (lf 123709890928797)) (node (node (lf 47830836387863) (lf 3219847) (lf 47830836387863) (lf 47830836387863)) (node (lf 26941189365801) (lf 139271) (lf 26941189365801) (lf 26941189365801)) (lf 15503843527) (lf 1153045214430625952)) (node (node (lf 4228128799) (lf 3408169) (lf 4228128799) (lf 4228128799)) (node (lf 31339772715033) (lf 17046683665) (lf 31339772715033) (lf 31339772715033)) (lf 6375989323) (lf 16712016103)) (node (node (lf 88255274378863047984037892) (lf 3457357) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115557187757) (lf 136351925076026) (lf 106115557187757) (lf 106115557187757)) (lf 47834326425623) (lf 16040943823)))) (node (node (node (node (lf 548899) (lf 16040730801) (lf 548899) (lf 548899)) (node (lf 30239724216359) (lf 3391835) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738356244535) (lf 138552693194836) (lf 35738356244535) (lf 35738356244535)) (lf 52233044189267)) (node (node (lf 927837191354318982) (lf 1720445434923434046) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703019) (lf 3359103) (lf 3288703019) (lf 3288703019)) (lf 9445602263833815416992) (lf 52232909938719)) (node (node (lf 84626873552489231146975240) (lf 3162383) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3691405331) (lf 15033171975) (lf 3691405331) (lf 3691405331)) (lf 50033081278531) (lf 13134568226422340206628)) (node (node (lf 1318945) (lf 3375413) (lf 1318945) (lf 1318945)) (node (lf 106115288703145) (lf 105564391079976) (lf 106115288703145) (lf 106115288703145)) (lf 14027448525) (lf 61030076801067))) (node (node (node (lf 1122437) (lf 679987) (lf 1122437) (lf 1122437)) (node (lf 127005338427555) (lf 3391845) (lf 127005338427555) (lf 127005338427555)) (node (lf 96111964126363120197550110) (lf 139652607492186) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 14967070875)) (node (node (lf 5570256915) (lf 70927023808609) (lf 5570256915) (lf 5570256915)) (node (lf 15906250925) (lf 12080021509) (lf 15906250925) (lf 15906250925)) (lf 55531042021443) (lf 140202699612375)) (node (node (lf 837756402579759250) (lf 3162395) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103366442524820) (lf 11274616849) (lf 103366442524820) (lf 103366442524820)) (lf 1053962173263995074) (lf 61029942616103)) (node (node (lf 1008894837821505680) (lf 3506491) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 34638576115739) (lf 119858847760436) (lf 34638576115739) (lf 34638576115739)) (lf 6107586579) (lf 13429720636300764741676))) (node (node (node (lf 368657) (lf 2072795) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582308) (lf 3178861) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 7084410014100092207262) (lf 136355146301546) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 68725718556701)) (node (node (lf 83418980732527781374738436) (lf 141304224751841) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702699) (lf 15301640197) (lf 11879702699) (lf 11879702699)) (lf 8412670172895966150788) (lf 141302345490653)) (node (node (lf 10537361557) (lf 3424547) (lf 10537361557) (lf 10537361557)) (node (lf 104465954168982) (lf 15033171985) (lf 104465954168982) (lf 104465954168982)) (lf 14027432133) (lf 66527500755045)) (node (node (lf 11476983971) (lf 3178821) (lf 11476983971) (lf 11476983971)) (node (lf 68723570860077) (lf 128655075131446) (lf 68723570860077) (lf 68723570860077)) (lf 14765695124) (lf 1957999))) (node (node (node (lf 253959) (lf 1711438235534327868) (lf 253959) (lf 253959)) (node (lf 58827831861283) (lf 3375481) (lf 58827831861283) (lf 58827831861283)) (lf 141300197744829) (lf 139103053717661)) (node (node (lf 84023517546408279781031942) (lf 3326211) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11215908654132681342992) (lf 1105944) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 127008023109831) (lf 6778806307)) (node (node (lf 6375596059) (lf 3522857) (lf 6375596059) (lf 6375596059)) (node (lf 35737953542169) (lf 12214255640) (lf 35737953542169) (lf 35737953542169)) (lf 7449862223) (lf 1908965)) (node (node (lf 125905424130211) (lf 3178833) (lf 125905424130211) (lf 125905424130211)) (node (lf 103916399665309) (lf 117660629778496) (lf 103916399665309) (lf 103916399665309)) (lf 14899929238) (lf 16040911023)))) (node (node (node (node (lf 1597573) (lf 15906513073) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 3277149) (lf 56628540137507) (lf 56628540137507)) (node (lf 35738356211759) (lf 125358687682646) (lf 35738356211759) (lf 35738356211759)) (lf 51133398278171)) (node (node (lf 663569) (lf 17249067247) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 3473791) (lf 3288703013) (lf 3288703013)) (lf 5570601027) (lf 69825364418591)) (node (node (lf 50031738740763) (lf 3293455) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 15435874311) (lf 1482805) (lf 1482805)) (lf 12175256455500821782594) (lf 130307766132933)) (node (node (lf 53330676293663) (lf 3506485) (lf 53330676293663) (lf 53330676293663)) (node (lf 864792845495992488) (lf 123156577386536) (lf 864792845495992488) (lf 864792845495992488)) (lf 15101206733) (lf 13355938164705535475754))) (node (node (node (lf 73735) (lf 8658034745) (lf 73735) (lf 73735)) (node (lf 8486285992611741450374) (lf 3539301) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200686117051) (lf 136354475212896) (lf 140200686117051) (lf 140200686117051)) (lf 53332555817037)) (node (node (lf 10403111059) (lf 70926889590849) (lf 10403111059) (lf 10403111059)) (node (lf 8707709976289488486564) (lf 12482723845) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 11953940565910645915652) (lf 8265145767599913156766)) (node (node (lf 2214830107) (lf 3440925) (lf 2214830107) (lf 2214830107)) (node (lf 1499191) (lf 12214255633) (lf 1499191) (lf 1499191)) (lf 5167996997) (lf 13208364209916567371814)) (node (node (lf 2617548835) (lf 3309885) (lf 2617548835) (lf 2617548835)) (node (lf 11584834534455803985946) (lf 128654940913716) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 5704933445) (lf 16980484331))) (node (node (node (lf 630829) (lf 2089147) (lf 630829) (lf 630829)) (node (lf 101716705222823) (lf 3211631) (lf 101716705222823) (lf 101716705222823)) (node (lf 9371810785588483047582) (lf 139654620758136) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 123709890977997)) (node (node (lf 117110136348821) (lf 17249018081) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 15704342533) (lf 11745452199) (lf 11745452199)) (lf 56630687948871) (lf 141302345490593)) (node (node (lf 14832378013) (lf 3195173) (lf 14832378013) (lf 14832378013)) (node (lf 1515577) (lf 15435874321) (lf 1515577) (lf 1515577)) (lf 15906480325) (lf 1621361843598311464)) (node (node (lf 55528088969251) (lf 3162439) (lf 55528088969251) (lf 55528088969251)) (node (lf 68723839311925) (lf 105565599039546) (lf 68723839311925) (lf 68723839311925)) (lf 1761367) (lf 69826438324303))) (node (node (node (lf 647199) (lf 17249050845) (lf 647199) (lf 647199)) (node (lf 96218878664867) (lf 3473785) (lf 96218878664867) (lf 96218878664867)) (lf 106115691323553) (lf 9298167940976811278492)) (node (node (lf 118209782210711) (lf 3482023) (lf 118209782210711) (lf 118209782210711)) (node (lf 11879702697) (lf 12214255623) (lf 11879702697) (lf 11879702697)) (lf 13356277897) (lf 7181459523)) (node (node (lf 86441664369572614550798358) (lf 3260715) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279119897) (lf 14362001432) (lf 66524279119897) (lf 66524279119897)) (lf 16040730831) (lf 15638241449)) (node (node (lf 99517413531813) (lf 3277139) (lf 99517413531813) (lf 99517413531813)) (node (lf 139101174472885) (lf 126456722931776) (lf 139101174472885) (lf 139101174472885)) (lf 6510272597) (lf 131407411994799)))) (node (node (node (node (lf 1335443) (lf 1153052362330144976) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 3342687) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 69823350956063) (lf 138552827412566) (lf 69823350956063) (lf 69823350956063)) (lf 52232909840411)) (node (node (lf 1712273) (lf 17114718399) (lf 1712273) (lf 1712273)) (node (lf 7315234853) (lf 3211649) (lf 7315234853) (lf 7315234853)) (lf 6644392003) (lf 140202833862875)) (node (node (lf 10404369013426501156891) (lf 3178773) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11363464596172608782356) (lf 16643981319) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 120410282221763) (lf 129757943210180)) (node (node (lf 53330676293657) (lf 3424567) (lf 53330676293657) (lf 53330676293657)) (node (lf 1531963) (lf 136350717116456) (lf 1531963) (lf 1531963)) (lf 5839167571) (lf 1941613))) (node (node (node (lf 1122439) (lf 17181909224) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 3457383) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200686117039) (lf 128658162139236) (lf 140200686117039) (lf 140200686117039)) (lf 68725718605909)) (node (node (lf 29138736029715) (lf 17249067261) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 14227767301) (lf 4228259887) (lf 4228259887)) (lf 15369543875) (lf 1843297)) (node (node (lf 2214830101) (lf 3440927) (lf 2214830101) (lf 2214830101)) (node (lf 11437233557518980268054) (lf 12885426193) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6241755205) (lf 131407143297191)) (node (node (lf 2886000675) (lf 3350935) (lf 2886000675) (lf 2886000675)) (node (lf 1548349) (lf 102266795671606) (lf 1548349) (lf 1548349)) (lf 46734814781461) (lf 16980484325))) (node (node (node (lf 1679505) (lf 1144052859522465978) (lf 1679505) (lf 1679505)) (node (lf 101716705222821) (lf 3482023) (lf 101716705222821) (lf 101716705222821)) (lf 96718788228421268288241712) (lf 139103053766869)) (node (node (lf 1237015) (lf 9482770506747171569856) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 16912449541) (lf 16040452263) (lf 16040452263)) (lf 13893165251) (lf 1013431976714698912)) (node (node (lf 8117414157133615939732) (lf 3211559) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 66524279136309) (lf 16643981329) (lf 66524279136309) (lf 66524279136309)) (lf 5436465227) (lf 128108608659625)) (node (node (lf 55528357437477) (lf 3162443) (lf 55528357437477) (lf 55528357437477)) (node (lf 68723570810909) (lf 123157785346106) (lf 68723570810909) (lf 68723570810909)) (lf 6376054807) (lf 13503516619794991923246))) (node (node (node (lf 1433745) (lf 16980353213) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 3219847) (lf 102816082649251) (lf 102816082649251)) (lf 106115557105825) (lf 53332690034775)) (node (node (lf 18143619768341) (lf 3211529) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460905) (lf 12885426183) (lf 12953460905) (lf 12953460905)) (lf 114362498449544) (lf 59930430972003)) (node (node (lf 14966595743) (lf 3522861) (lf 14966595743) (lf 14966595743)) (node (lf 66524279021593) (lf 15435874328) (lf 66524279021593) (lf 66524279021593)) (lf 14966972615) (lf 16712016041)) (node (node (lf 6641602578041397330052) (lf 3424597) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139100905971869) (lf 139650862661696) (lf 139100905971869) (lf 139100905971869)) (lf 6510272537) (lf 16040960233))))) (node (node (node (node (node (lf 548871) (lf 16040927441) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 3227993) (lf 1368103) (lf 1368103)) (node (lf 9298010295745849426076) (lf 126458065109076) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8120967193)) (node (node (lf 1433759) (lf 70927023595583) (lf 1433759) (lf 1433759)) (node (lf 1053944579064430763) (lf 3473789) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 9445602264933595545760) (lf 69825498701903)) (node (node (lf 2214797333) (lf 3260685) (lf 2214797333) (lf 2214797333)) (node (lf 3557187603) (lf 14362402902) (lf 3557187603) (lf 3557187603)) (lf 1663051) (lf 59930430971941)) (node (node (lf 14966579351) (lf 3309873) (lf 14966579351) (lf 14966579351)) (node (lf 106115288719529) (lf 98967321215016) (lf 106115288719529) (lf 106115288719529)) (lf 53331750412365) (lf 59930565173323))) (node (node (node (lf 172037) (lf 1153051262549885104) (lf 172037) (lf 172037)) (node (lf 127005338443943) (lf 3514795) (lf 127005338443943) (lf 127005338443943)) (node (lf 69823216705567) (lf 128657491050586) (lf 69823216705567) (lf 69823216705567)) (lf 12765561280206010400794)) (node (node (lf 1812127763) (lf 70927023841401) (lf 1812127763) (lf 1812127763)) (node (lf 15906218155) (lf 196613) (lf 15906218155) (lf 15906218155)) (lf 111063963566275) (lf 140202833862863)) (node (node (lf 120407060603027) (lf 3227927) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973625493) (lf 17046757502) (lf 101716973625493) (lf 101716973625493)) (lf 981897982156300482) (lf 1892455)) (node (node (lf 123708011454623) (lf 3391803) (lf 123708011454623) (lf 123708011454623)) (node (lf 33539064487963) (lf 105565196386356) (lf 33539064487963) (lf 33539064487963)) (lf 5839151171) (lf 68726792478765))) (node (node (node (lf 9739988966106397196292) (lf 140754200363192) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26940786647049) (lf 3441003) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200551866543) (lf 136354877866086) (lf 140200551866543) (lf 140200551866543)) (lf 68725987057741)) (node (node (lf 46731190542357) (lf 17249067201) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 14630821978) (lf 4228243495) (lf 4228243495)) (lf 15369609413) (lf 6510321697)) (node (node (lf 6241624093) (lf 3277089) (lf 6241624093) (lf 6241624093)) (node (lf 101717107859607) (lf 14362484822) (lf 101717107859607) (lf 101717107859607)) (lf 13758980293) (lf 1071984270166769830)) (node (node (lf 87650737709102135901454371) (lf 3547567) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 33539064504365) (lf 123157516910646) (lf 33539064504365) (lf 33539064504365)) (lf 12544200348022960848916) (lf 139104127590605))) (node (node (node (lf 253969) (lf 68726792364093) (lf 253969) (lf 253969)) (node (lf 1400875) (lf 3506547) (lf 1400875) (lf 1400875)) (lf 106115691421881) (lf 139103322218701)) (node (node (lf 47832447000599) (lf 3227907) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737416622121) (lf 1187847) (lf 35737416622121) (lf 35737416622121)) (lf 15503909063) (lf 6913040483)) (node (node (lf 6375612447) (lf 3424553) (lf 6375612447) (lf 6375612447)) (node (lf 66524279136297) (lf 17046839422) (lf 66524279136297) (lf 66524279136297)) (lf 7449731147) (lf 136904835915945)) (node (node (lf 88255274414894044026257412) (lf 3490125) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557187741) (lf 138550948364346) (lf 106115557187741) (lf 106115557187741)) (lf 12617996332616565440534) (lf 16040943791)))) (node (node (node (node (lf 9518817198302440767492) (lf 17248919785) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003282983) (lf 3440987) (lf 56628003282983) (lf 56628003282983)) (node (lf 35738356244527) (lf 139652204838996) (lf 35738356244527) (lf 35738356244527)) (lf 52233044189259)) (node (node (lf 139273) (lf 1720445434923302974) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 3383707) (lf 3020251173) (lf 3020251173)) (lf 1597507) (lf 69825364451407)) (node (node (lf 1269787) (lf 3211535) (lf 1269787) (lf 1269787)) (node (lf 3959840803) (lf 15033491552) (lf 3959840803) (lf 3959840803)) (lf 58829174300739) (lf 13134550210374361710628)) (node (node (lf 35736342749213) (lf 3391797) (lf 35736342749213) (lf 35736342749213)) (node (lf 136902151184565) (lf 116559507521576) (lf 136902151184565) (lf 136902151184565)) (lf 15101206735) (lf 61030076604459))) (node (node (node (lf 1220741) (lf 203416228479026) (lf 1220741) (lf 1220741)) (node (lf 127005875298467) (lf 3424613) (lf 127005875298467) (lf 127005875298467)) (node (lf 106115691405495) (lf 125359358771296) (lf 106115691405495) (lf 106115691405495)) (lf 999920078253801626)) (node (node (lf 82814444134824463330082835) (lf 70927023808577) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992677) (lf 12080685108) (lf 12684992677) (lf 12684992677)) (lf 55531042086981) (lf 122610245099679)) (node (node (lf 981871590655615122) (lf 3195163) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101167217803412) (lf 11275477032) (lf 101167217803412) (lf 101167217803412)) (lf 1053962173398212802) (lf 61029808365607)) (node (node (lf 1008911880453079184) (lf 3522875) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 34638576050203) (lf 123157382692916) (lf 34638576050203) (lf 34638576050203)) (lf 102157552558725185994768402) (lf 13429788191944845393964))) (node (node (node (lf 630801) (lf 2072763) (lf 630801) (lf 630801)) (node (lf 89464347826474012186542088) (lf 3309933) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 9371810785588751548590) (lf 138554169589866) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 105180088500219139439820828)) (node (node (lf 99516339626131) (lf 17249050849) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702695) (lf 15301910628) (lf 11879702695) (lf 11879702695)) (lf 1630279) (lf 123710025212065)) (node (node (lf 14832345243) (lf 3457315) (lf 14832345243) (lf 14832345243)) (node (lf 101167352037526) (lf 15033573472) (lf 101167352037526) (lf 101167352037526)) (lf 14832771277) (lf 57731273498665)) (node (node (lf 93469629776035) (lf 3227973) (lf 93469629776035) (lf 93469629776035)) (node (lf 68723570860061) (lf 136351656640566) (lf 68723570860061) (lf 68723570860061)) (lf 14295793812) (lf 69826438324327))) (node (node (node (lf 385031) (lf 14020102025498287898684) (lf 385031) (lf 385031)) (node (lf 10994520702001000833058) (lf 3408249) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691389105) (lf 9298167940976811344076)) (node (node (lf 100615985488019) (lf 3350935) (lf 100615985488019) (lf 100615985488019)) (node (lf 106114751783085) (lf 11274616839) (lf 106114751783085) (lf 106114751783085)) (lf 8486466157489704943750) (lf 7181492323)) (node (node (lf 4228112407) (lf 3162411) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023605) (lf 12482723864) (lf 66524816023605) (lf 66524816023605)) (lf 100949364644900102929465414) (lf 15638241449)) (node (node (lf 99517413499043) (lf 3211601) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100906021037) (lf 119859653066816) (lf 139100906021037) (lf 139100906021037)) (lf 14430027926) (lf 17114718415)))) (node (node (node (node (lf 1204359) (lf 17248886993) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 3342685) (lf 56628540203047) (lf 56628540203047)) (node (lf 35738356211743) (lf 126458199326806) (lf 35738356211743) (lf 35738356211743)) (lf 51133398212635)) (node (node (lf 1187977) (lf 141304358887647) (lf 1187977) (lf 1187977)) (node (lf 4094042157) (lf 3506559) (lf 4094042157) (lf 4094042157)) (lf 5033746499) (lf 105784551419033653416149022)) (node (node (lf 50031738707987) (lf 3326223) (lf 50031738707987) (lf 50031738707987)) (node (lf 33538661834789) (lf 15436144742) (lf 33538661834789) (lf 33538661834789)) (lf 12175328513094859710530) (lf 130307766132901)) (node (node (lf 35736342732825) (lf 3522869) (lf 35736342732825) (lf 35736342732825)) (node (lf 1116994424628740264) (lf 125355600674856) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 1712333) (lf 13355929156955920744490))) (node (node (node (lf 188423) (lf 8121032761) (lf 188423) (lf 188423)) (node (lf 8486322024707362447494) (lf 3359079) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 106115691372719) (lf 138553498501216) (lf 106115691372719) (lf 106115691372719)) (lf 68725987057755)) (node (node (lf 84672462880915) (lf 70926889394241) (lf 84672462880915) (lf 84672462880915)) (node (lf 1433647) (lf 12483338298) (lf 1433647) (lf 1433647)) (lf 11953940565911115702276) (lf 9371954918371161129118)) (node (node (lf 1946378261) (lf 3490077) (lf 1946378261) (lf 1946378261)) (node (lf 30239992635415) (lf 12215001142) (lf 30239992635415) (lf 30239992635415)) (lf 6241755211) (lf 13208337187768711561254)) (node (node (lf 2885984291) (lf 3162431) (lf 2885984291) (lf 2885984291)) (node (lf 11584825526706189451290) (lf 136351522422836) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 5704933397) (lf 15906726093))) (node (node (node (lf 9887797121271134814212) (lf 1925339) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128104984289447) (lf 3285391) (lf 128104984289447) (lf 128104984289447)) (node (lf 9371806279240076607646) (lf 139654889193596) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 139103322218715)) (node (node (lf 810733704834072708) (lf 17249018049) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12819226795) (lf 15704563818) (lf 12819226795) (lf 12819226795)) (lf 12027664488512300269574) (lf 141302345474257)) (node (node (lf 12684861589) (lf 3227941) (lf 12684861589) (lf 12684861589)) (node (lf 35737953558581) (lf 15436226662) (lf 35737953558581) (lf 35737953558581)) (lf 15906611405) (lf 15638257893)) (node (node (lf 29140078338083) (lf 3211591) (lf 29140078338083) (lf 29140078338083)) (node (lf 68723839311917) (lf 116560715481146) (lf 68723839311917) (lf 68723839311917)) (lf 6376054867) (lf 69826438324271))) (node (node (node (lf 647215) (lf 17249050813) (lf 647215) (lf 647215)) (node (lf 102816082665643) (lf 3506553) (lf 102816082665643) (lf 102816082665643)) (lf 141300197744817) (lf 9298154428528259072156)) (node (node (lf 819742003734659206) (lf 3514795) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953460911) (lf 12214919222) (lf 12953460911) (lf 12953460911)) (lf 15638077637) (lf 7181459491)) (node (node (lf 10805829787) (lf 3309867) (lf 10805829787) (lf 10805829787)) (node (lf 35737953443865) (lf 14630469656) (lf 35737953443865) (lf 35737953443865)) (lf 13893198023) (lf 2040041)) (node (node (lf 125905692598437) (lf 3342675) (lf 125905692598437) (lf 125905692598437)) (node (lf 139101174472877) (lf 128655746220096) (lf 139101174472877) (lf 139101174472877)) (lf 8120885333) (lf 140203773452495)))) (node (node (node (node (lf 1597587) (lf 1153052362330144944) (lf 1597587) (lf 1597587)) (node (lf 96218610196643) (lf 3375457) (lf 96218610196643) (lf 96218610196643)) (node (lf 34638576148527) (lf 139652339056726) (lf 34638576148527) (lf 34638576148527)) (lf 50033349713947)) (node (node (lf 1543675923) (lf 17114587327) (lf 1543675923) (lf 1543675923)) (node (lf 7315365933) (lf 3309953) (lf 7315365933) (lf 7315365933)) (lf 97322144410151951708749891) (lf 123710025195679)) (node (node (lf 87421711769747) (lf 3195157) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363446580124630417428) (lf 16644104312) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 129206375243971) (lf 129757943210148)) (node (node (lf 87045020344130017658339344) (lf 3473719) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 34638710399027) (lf 138549740404776) (lf 34638710399027) (lf 34638710399027)) (lf 6107603027) (lf 68726792478821))) (node (node (node (lf 1237127) (lf 140754200363192) (lf 1237127) (lf 1237127)) (node (lf 31338833174565) (lf 3539303) (lf 31338833174565) (lf 31338833174565)) (node (lf 140200686117023) (lf 136354743648356) (lf 140200686117023) (lf 140200686117023)) (lf 51133398294557)) (node (node (lf 46730922074131) (lf 17249067257) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449485359) (lf 14228168788) (lf 7449485359) (lf 7449485359)) (lf 117111747289283) (lf 6510338141)) (node (node (lf 4093911069) (lf 3522847) (lf 4093911069) (lf 4093911069)) (node (lf 11437260579666835849238) (lf 12886089792) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 7315497029) (lf 130857454854342)) (node (node (lf 3422871587) (lf 3375425) (lf 3422871587) (lf 3422871587)) (node (lf 35738222026805) (lf 105565330604086) (lf 35738222026805) (lf 35738222026805)) (lf 6241820741) (lf 15906676941))) (node (node (node (lf 1417373) (lf 2072701) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123428) (lf 3359091) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 96718788228421268288241696) (lf 121510733455517)) (node (node (lf 17044108140563) (lf 3162371) (lf 17044108140563) (lf 17044108140563)) (node (lf 16040583343) (lf 16912523388) (lf 16040583343) (lf 16040583343)) (lf 14430036163) (lf 1153045214564941984)) (node (node (lf 1302559) (lf 3227943) (lf 1302559) (lf 1302559)) (node (lf 35737953558569) (lf 16644186232) (lf 35737953558569) (lf 35737953558569)) (lf 6376005711) (lf 16712016103)) (node (node (lf 55528894308389) (lf 3195211) (lf 55528894308389) (lf 55528894308389)) (node (lf 95507501207548606221221916) (lf 125356808634426) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 5839052823) (lf 13503584176538449985582))) (node (node (node (lf 1695889) (lf 141304224653533) (lf 1695889) (lf 1695889)) (node (lf 129204361715875) (lf 3375485) (lf 129204361715875) (lf 129204361715875)) (lf 141300197728417) (lf 53332690034767)) (node (node (lf 1677910037) (lf 3227913) (lf 1677910037) (lf 1677910037)) (node (lf 7084346957107568115856) (lf 12886007872) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1044949476048404616) (lf 57731139264549)) (node (node (lf 10671579287) (lf 3178801) (lf 10671579287) (lf 10671579287)) (node (lf 94300641436780481642561560) (lf 15704342552) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (lf 16040714439) (lf 1925227)) (node (node (lf 8412490009117514285188) (lf 3490133) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7084401006900703232156) (lf 117661971955796) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 8120885273) (lf 17248936173))))))
set_option maxRecDepth 524288 in
private def p2454279 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c32721c22f0e91390611787449c7f213c4268b3b1696342e2098d0a9c7b2a644e2c45f11f323e44e24e3b8f9e1cca71cc685111538de184833a9c6b21c4632cc65145d38ce1c2832a9c63026c04b838b04c938be3e787349c5b0e042464e2b8f9a1cd2714c6310ba1389e2d388e09c4b144c3144e2381ce3886206833a9c3f22d470d4e1d919e220270dc79f10d53216108873691c729f44714c83833a1192472c8e5095a32124bccc8300f123be4bc851511de278a70cc29b052a119270bc301067538563cc87950a7214526dfc7cf1b7d384e062831c9c230efc22f4e0f86de0c0c1df831a9c1b1da439f49019202015a705c67b112531fe46d8b3e91c3238463f4e0988160ef42444e078876122a702c3d5116a21b2701c0c90639380603c87dd122a286c52c4dff84d209b431186210226045c289850b18f9277653d89dc8807128c2a384cc8803100c02f84009bfb1b9c3748c470fc231326fdc86d14fe23ec5468c6e9ae716646b94df98452098a67dc3f919f537de3f6822d0e8137d61c3834a9be706a433486de9b8f13b46e34df18aae019433487ca9bdf048c3174ded89d637b439f85f30fda1fac07a808c9bdb0084275873f0e8a1fb41194deb8aa613326f4c7ed1049379e04c809d0dc62d3a6f2c05b00ba02743e588269bc721244268c550d0230a26f0c179030a12222b8c57b0ae22092521c87114fe23ec5218a5f0f2618644174ddf8fde37762c888249bb70fd41964dd989ca1cfa6ebc6a10db537563f68cac9ba71d843a04dd194ea20e26cec9971b3a20e26e7c2fd090937362cd86da9b97209c169881c9b931a8427185f09b8f1fac39f4dc58992174a6e1c4231ac9370656a879f159936fe20c888c9b7b081c3a04dbb8992173a6dcc355108136de1aa88469b6b21a46d9ccef14fd36c668c888a9b5f2a3c5154dad8832223a501ca73140528065478a009b5728dc5154da995a235f456649b980f210b44898a571371369e0fc8da58ede1c7a6d1c1f90ede15863d9871e8abf157c2b04d31871a34c26d0c59b1995367e27385029a070e346814d9d91f229e26cdc3e3065536661c682fd0905365e50e891780f223bc48b4d9587960eca6c9cd83111536462d2867d0c45363e67e83229b1b1f644454d8b86020c7a6c4c3851085361e33d888e9b0b1efc032496d91f225b24b3ca7312cd360e6778a2a9b0335bc4364d7f90261c926bec02b005233a26bdc7bd1af3132438e4d778f861f140a880649aeb1f0c4134d738f7e209a6a5c7c31a9535c621d8d089adf31944c84d6d8dce1cca6b5c6e70e6d35a6217834c9acf08a43a04d658d0a223a6b1c8d51a91358651689649abf139c39f4d5d99de287a6adc2db011935663b5883c9aaf1d7c41e4d558d1e1f544494d53870a21026a8c98f138115862b0888a9a9f0e3c420498f9506263a6a6c6990bd928b65418a2c9a971f14032492b944e24aa69ecd3d107135263bb883c9a8f1f3c39c4d458cc2350e26285ca9a83266454789be9a7f23cc538492d94f624b269eca7114e6270a69dc60715b134e6447856d111934de03c811b121e24be53e892e9a6b33c44474d3387ea0e042434d3185fa122a697c385069925a61e2886c91eb23d44b44d2d905e26345478a5e9a5712fc2e54d298f920192693c7671a4b0e4c41f4d2383960a12690c86d1a3f29bc68eca831501346e46c883c9a3333bc4c64d17871e20fa68ac8bf1079344e63a898c9a231de467b4d0f91e228e2686c8ad1a171a044474d0987020d32683c59b0dc5341635185ec99cf339c4b44d0385fa1232680c7cd0e8133fe1df83b099fb23e44cb4cfb87ee019267cca6f1506263c18f49ff87060d3a47bc8f713fd27ee54189fa99ef0e444214cf59462264a679c38d03f2097a678ca6d19df2a3c5464ced946e29b2675c63710d933a6373870e99cf297453a495f94d6257a672c389107d338e1d889a591f62692670c30319bf00a4013831e99bb0e244204cdb89ce17ba66cc4cf0bdd335e3b68cd589921412669c38f11ae20fa668c6a50dc5333e273874493b329ac4ec4ccd8dde20ba665c8c90d461b8a64ccc99131d33262cf8abc998f0e141a74cc58ebe330e46a883c9983139c3b28744997f24cc4baca5712e932f618183cb063532ee4538838946f2a3c51b4cb98dce1c3265bc8c1108132d606985cc81fb0c045468a9311f623cc4c689bf133a0c7422f80fd067532ce15c826e9963277453d89cc995f1c8438f85550f820192650c57f194132b63f5808c9957229c4464ca98dd21e7c3c94ca78dd21e7c64f8793194b29fc651ca8f1485328616f808c993f0f54455886a993b1ba43cc4c9b945a32665418a6e992f2de40648bae992b0ce439a8c93933e28f652e8a3c9923085410b8c6998d2003a647c1d10e45323605c831e946323d45184c8b81ce0cea644c2110671321e478898f06393216471800e98f7003c0f08c7a9907243c640c05711ca240a63fc8df001d31f60078c7b80ae237c53d890098f30ce463bca6d18eb2a3c4cc4c7198e22432639c9dd18e329ec4f64c6f88462232636c3d510d531ae27385ea98d301e44718a7d121d319e487807898cb23cc5424c63899e1cda630c4e718bf08a43a24c5d86de2efa62dc35d06c62e9a62ccc5918b62ffc2fd8c0298b718042fb8c1298b3302c60d85f51869) (ReplayFast.packedGroup 6 0x117c6a0833a8cf31ad47718b5f00b3027404c805900ba3b0c33c4ec586023af41ab8eca954b3b8c5af86b51d8a2d1c7718b5f1c921ad402c805d0c6219e42f685eb01e63b9c5528e8590a62d9a574c76b10852a965b18b2b169e2cfc0ce8ae91d2a2d5c02c8aa5070a0e2c59980d7165e3af42e78a85095229cc7608a2f16a63a0e373874f1d092ba64418b3f00fa01ec5528ae909d6008c117885b1676114c4b483c508260d2c540835515063a0a773c3891dcb235c4204ee39c922cac3038605169e194c5a14e7d881639f2770c4231db93b7e37787cf1ce13b7642d8b3a9d972a14734833a9343271c4d04eb78e663ace26785ea99ab1d3466a8b529d5f102c2444e498d6a027404c805900ba39243388eb30ced392635a8eb71c9231ac5a34e499c922d7c76586631d5d3b6604e809715d201fc2818505097613ba75bced91d6d3b6e678888a9db321d47654ed79d72223a75bce4916be2d5c75b8b530dce1d347658663169e2d2c35a8ed3115a1a0476a888b152629cc51d8733099e17ec2f58b469dab027404d87cd0f9e208c3da8b5a9c933b2c7248ed390922d9a724ced31d96220c4258879013a026c03e807f1aae392272dc74b0ef2396a769c8cb1d953b46733888a9d971ad404e809900b2017433a86e31d96236c46a8b3f1cb22d7a765c6b5013a026402c805d0cea1b8c46a8b5f1d961d2c04e8eb716a6025c3a68b570a06139c751cea3168d3b3e04e809b0f3a1e7c41087e116b53b2e35a809d0132016402e86750dc63b2c75d4ecd84461d02765c6b500b2017433a8eb716a62d8c318809d01321b8c452883914de2a0c46d8a81167e21a44b4879f16763b2642c8b5a9d8f347c41c4cd58e963352762c09d01323b0e46a86e29d7f102c1a54eb79d6e017402c8ebf0ced3b063b88cd49d7f1db466a4ebd87aa21b275dc8d516bd3ae667888389cb7396c39a4eb78d6a027404c805900ba1ef475986711d6b1db46bc4eb3919e1b8a758c1f90eba1c82756c41311193aae3b688269d531ba43864911922201e274cc7570e393a3e3e68822944b289c5124e8b8172173a741c9c108bd329665287949cfb037419d4e6f8f3a1c7a728c8c30136026421d8389091523c61e5886c8d6b3a2c73e8b470d6a1b3445f8b4f114317ec5af46b59d561ad47458e7d168e394431888a1167e39bc5b1809b11e21f8c5ad8e831bca335604e809719a93a0e7418e8e91e3027404d882510461e744788e8f8e9620e41bc8e8e91e329bc4788a8110d13a0e53788f115023aa443448fb8ef220f2479c8510f9522865b1809d013602647568b3711e623ec245848d11420ef441288230f3a21bc54088f114de3a0c3a5883906ce3a3e3bd8b2e91f70e3c74c48f39d5a2cdc5b1809d0136026402d805916663ac4450843510462cec203879d079612344388a8511f623cc5af8a2f07263a3c5974eb18136026402d8059091221542034e5396b61f8c41148fb94fe23ec7298b4b0d3a3abe2fd8b4e9d5b026c04c843b09160e2474c4eab9cfa2d1c7498e999d462d7a729c5a51d32394a754c79f0eda2d4a751c5ff1655394e52f882f0612394a74cce990fd21f8c5ab86ef16b53a6604e809b104a3a5e3b0876d16ae1b9c5a946b59cfa394403f807b0cba198c35a4e93914a3522745ce7d1ca201fc03d86b90ca61aea73ece7d16ce3a2c5b18e93114a229c7374e939d2e3aa4749884116bd3a4e74b8e93166e39f47458b6316ce19ec3188e991d453aa674b8e7d1d162d8c5b3867b0c620d546a48b5f1d47027404d8ea30e9620e45368a6f11f623c45468a81111621a43e6879d10453a8e04e809b1d4532163738c849d4f28dc53f4e9d951633f418d4e979cfa01fc03d8e969d330da45954e939cfa2d9c7458b630cf618c47498b5f114e3a641aa8e59167e3a7404d80990916123420583bd111e3a966d9886c9d333a6473e8e8b16c63a4c5af8b67114e19ec318809d013632ec3a58e9d1d47209c412879d0f9a3a864348e9f9b66222a74ece9316be1b3474dcb4f0c0e2caa74cce7d1d162d8c7498b5f16ce229c33d8631013a026c03f807b14da29bc47d88f1151a2a0444588690f9a1e744118e978d9a3a42749ce931d2b1ddc4214e939cfa2d9c7458b630cf618c403f807b07120e141c58b3f16662cbc45583d510da29fc54288fb11e62a34517888b0f9a3a3c46a8e918c561ada747c09d013620f43a5875f10461dac5ab879d1b5e2d4a746c96d04a53a2e728807f00f6197433186b699b3037466c4e8986020c6a726c4cf1c993a1e05c8e609cfb016402e86a30d5a212433a4e618952173a6d7c1df197126666d789989ca339445a18e611cfa2d3a742c1df0e1d3a0e3bb8b5e9d03027404d88cb1cff1d7c4124e7d8c022d7c73dc8cb1a9139e63ce870a9cef027404b8e7589ce1d942814e7381920c7a738c2110e6939863668e611cdf35245af4d0f842220bc39a8d0f14c139b619c8e6b952639a6539899c9ccf2a4c732ca731475398e4178a5f11f62634515831f0b861c3a730cb431cbf18145954e519ca2017402c86790d3219da72ec3851665396e1088b2e9cb30dec5954e5783be0c8a674c1df19d139562fa8b4e9ca32d0c7288b469ca7215459d4e518bf22caa727c7cd104139363e687329c97026c04b838b1bf139263fd88229c8f0e4441f4e459936)) (q (ReplayFast.packedGroup 6 0x3d347a88f69107229c67918a709ed32d0c55f874b0e9a34946c28c049ec718342178f5597820da45b94f5196862afc3e687cf10463e446044f4d87ce06a42464f379e6e0e4c5464f379e962a32693c5810ae62092692c81f0aea209a546cf991815265e1ad8c8a8c1b265c452860d0e96349460588551f26303a4cbc2fd132d292652e8a48932f349c1f28b43157e0f9c0328f611ee618343a58f9f18163cdc6078f630b2e29fc4138a8f0aaa155c5468997111611ec33d86df1ef1265e7b08f9f1ea2349c1f28b43157e0f9c03289970c1a1d2c2ca890f1e993d467b0848b132e3e7c69383e71686316427381ad1ed23d160bc85f29e6f265c3f48f749a4f0bf44cb8f611a4e3dd42448b03168637546f0817d1e9a3c7e27385f2950333bc44549978c1a1d2c5a18abf180e265c54083e707ca019478f8c0b0e9a0bf42cb8f3718093c7e3a58d249503265c603860d0e962d0c55f8a8118161d3417e8c0509122dcc7a88f5495030e4c6e749979e8a2f046038f751ee618343a58b43157e235c605874d118e234446d87ff180a303c6068c0315023c7c1de83e307ce0f945d480650602131c39281d10636265c4e38a8b153221b435f888a9e3f301c30688d718161d346028f750ffe1d2c5818b43157e1c7438f84bd098e07dc0f6802300ca049478f4f759ec218343a58b43157e34946058f7507ce0f940328f9b1abe3d327cdc2fd1f353dd617e8f610c1a12141c98c0b16e61d2c7ba4f9f87262112540c35506ba2a027cec31b132329cc4c84f9b8e962d0c55f8c070e9a165c6028d8510413e263458c00948b2a0c5224f7385fa3e6c3e6860d0e962d0c55f8f7307ce0f9465680649ee73e6c2428b730726302c3e6860d0e9621546078f890e7e139c7b94f898f9a1d2c60387cf0e9a207c60487b31809243e27384fa92073e343ea8079121e29f44818f890f4e1e9402b4f9b918e303c46d88d70f9a18343a5885918121f3c603873f09ce31627ccc60716e53e5e25e84a69f2b131c3924f93914e213c6064f918f6e1ee4032490d921a01e27c7c2a705093e363248f8b87ba21b27c4c86b10d20f741ed864700ad3e1e16582c906713e162158f838d12223a7c0c0c507ba0c727bfc1450639242602b8a1b12113d5e3ce87229e7318dc6004cad903e15444124a819eb22ea2306cf3906aa0e4c6058f5710aa303c5818b430c1a301c3b482fd1502229c4568c0d18060fa4656848895032c0c5a1883914de2a0c5408f6309123de4656c59b1e7a069c6f48cac9ef33d545b9460d9ef23d145e08f3906aa0e4c605838d17523d5c17e877b16e60c0442a860d181d3d8e5a18abf1ec518365a18abf0c0e300c2cd88270f3a3dfc60688a7197629bc538885b10b22a0c5398c0118122a045308a93199a21a4306888a9eff0fa46a58f7d835212227bdc6e718093de679c839318162dcc7bbc7cd05fa1dec7bacf3d1ea9238e471800e93a3286c4e84f738bfe2ffa7abcf3907263d5a4e7ca6b139d3dc615e82bb06713dbe05c831c9edb18dc4344f6b95062a044354f69890a122c1f3817d03593d9e10a86f30e693d962ca86dc9e733d145e08b43157e2dcc7b0884518160da442a8c0f1e7220e453782fd0ef62a0c2428a811ec70ef41f483e707ca3034032859710d61e744134f6191ae3d5a7afc7cf11153d762c48c7198e201e27adc4bd0e393d660fc8d9a9eaf302c5b988db1eab181c6014f538cf617aa7a8c59b03523cda7a7c177029606b27a6cf4718153d161c38f4518163d2e46b88449e931dcc41f48458efa21127a2c387069608841128d691e8a3d1e5ff85ff16e53d165818b43157e03d40798b73011a008c30384e918061a842f54f4389d217aa7a0c525094d3cfe2d28c009e7b236c79dc59b10493ce645288a7181a0bf41f484849e6f36144134f35898e1c726c2c7c11b09275653d89d49e6708a41a54a3b94e628ec39a4f318612108c1d94f2f98de2234796c413177d3cae117835288a306140c485ec889f1144043844e9e5310ac793c695111d3c9651d8f2394e62a4c4464f218886328278fc3bb10b20b641424c9999320c6a78ec66d0cd6019278dc6670cd2019278cc74d107233b439b4f17865e0cac0ab80d89e2b214c42d8be89e2730b442a8bda9e232f8c1e28bf69e1f00cc3904f0d916e3af2785c35f1e130c24783c40d06713c16530882e9e07084464ac6ef19293c060f6871e9dff06142f64efd917e355a6adc0411ab53bee17a87f110493be601780330b9d3bde3b587249deb0c0c1808bbc9de3077c7788dae9de71b9c3748c44921b29ec4864ef199ea0c6a777c4a30a513a163998dab0e15294e53d8a529cab0c0c18d40599c92016432e8b430cf2195c72a40598cf23a1402c85d51db31ddc76c4eeb8f3e21a202cc6b500b13b8e2fa8b4293fb29cc4fe4e858ebe19e441e88d5169e379e2fe8b2a945f29cc51746798cf221347244aa58c062caa494ca73125119e672486b516c619e44528de711523a1233ccaa5166e2d8c5a38ee316be392435a86310bda037433c8eeb16653bb620c8ec49dd7215c42d8b5b16763a141e58dfb08461f3c7628b57167e3b8646b8d569d870e5442146799c9219e43298b4f1dc62d7c35a8b47154a2cac7428b371dc217b406e8b631d863ba646b8d4e9d872cdc59f819d06c2216c59d83c50612) (ReplayFast.packedGroup 6 0x34644474faf925e319a7d6cfad06f20dbc5c34fad971a0dcc5d34fab9f560d9c1b98ba29f572e1c1ae8b8894f70efc53d4fa99f523eac610868b18253eae340868518213ea661c8c1f0cfa30b26f1cde318693e9e18483389f4b30d431b8c289f4710341e2845c9f432e545c68c8316d13e6e06a83f3065915e62bc8b849f273e4c5c4837d16d93e4e1b4836716d13de65e6879f17913dde61c863718593dd6621875317413dce0be81ac9ed3361403284cb0e453d8e16c82dd039d08b611687489ec330fc70d8c4c9eb31d8439f4f4f808600fc2f7457996de2c4c5b6452f8af214ba7a6c19d0d913cb62be84ee9c5f1bbc7174f0f986618dc6134b1b9de22c6a782c41308462efa778c88f16263cb2642cc851c7f31443cf8c42990b314458b8c42964f3bcc591c79f0e152c7e6288c4317fa0f1470d4b1b97aa36b45de4b178dd21c2a018c0311e1d2c4e211888e961f2f845e5830908460ec2585cc431742312c6428bd2960f061c07c4b03898a13f257fc4bb09f92ade5678ab695f72bec5c4836116d12bee1bb835f16d92bde617860716f52bce617863718452bb65bb80e717892b3e5618c130bfe2de2532ca65159e21a256bc5cf02b2172a569c0f306992b3e43583cb175e18dc5d64ac38bf6181c5ba4a8f803a2a3a55bcc35183617f45c04ab3808601043a445e58bca0cf2535c1cb14d52abe0ef8cbc951f034c541c32f065a0abc0ff4a6594ca21a253ec765108529ee181836b03be0c6a539c19d06ee1192535c2a503f929a6184840d06be084419c8a679a821172532cbdd0c6e2f6a531c1dd1971297e3a78ef094bb22c471f4a57915238e2011cac3004528a655f8a56944f2aec5144a1b9566289a508cadf143528365658a1094172b6c5064a0795c6282a4fbcad7140d27d655789f693e72aa44fa49f195a627ca4f5cacf13e126f655b89ea811b2b1c4de403d805a00f2024c02d0091009604780350049006e00d808c803300640464017802e0232011cb070045295e581802294532bfc0114a2795ee008a50dcb23004528465878022941b2c7c0114a0b964e008a503cb1b004527de579802293eb2bb401149f3962e008a4f8cb13004527ae57d8022937b2c2c01140838106008a040c0810045010e021802280830104011403d807a008a042c085004500fe01f802280af26f402b400f937a003a03cca1b00f123ae50d88ea93c3286c4f0490794ae241a476ca5711d923a652b88e8930b295c4c2494f94d6253a473ca6b11cd27a65358a0692af29ac4ab492794d6249a490ca6b124123fe53588fe927f29f449f49df94fa277a4b8ca7d12e1255653e8954923f29f448f497b94f625ea4dbca7b136d25be53d896e92b729ec4ad498b94e6262a49cca731271279e5418f0492772a0c49d40af950602ba4f2ca831419269e54189a693132a3c4c44935951e24d24e3ca8f14150a864e382a0926f271c49b4175938e05d20a4c9c7029126be4e389ae8adf289c2b7494b944e252a4a4ca271291245651389149217289c48549cb944e28422a1ca5d0a8524f652e893c838f29740e3482f94d220ba4e4ca67105d262e531882e9313297c417497d94ca20ba37cca290df116be4fa85ae92f727c42d7495193ee16ba4a7c9f30b5d15be4f5856e929b27a42b7454393ca150a4a5c9e70a85127e4e5849e9293272424f431393160c4a49fc98906250a864be82a0927b25ec15041c7929e071a49dc94b038d24e64a681c6926f25440e349359292071a0bac93f02e9246e49d8174923324f40ba41499272052248ac9370291244e49a8148815f2464057490b923602ba03cc91500f1241e489807880af242c02b4905920a015a476c90700ad003e476800e91d723ac00748e991d2003a473c8e7001d3c86264872081fb0d6c07e4e858dce3a126f6c01b1bd9324601c8c9091bf00a446f4f198dce3c626f2c09b1bc937ce4578dbe9a8f1bbc6a34daf80863c822c4c74f1b5d136e4698df281d700dc07542ed81260bb2175c09305d5067e048819e834302440d040cd804e03320f3c02903cd078e01481e283cb00a40f240ed806e03b2074c03701d1086e01c821a843300e410c421d8072087226bc03b09ad136601d84da896b00ec26c44b3805612ca258c02b0961011e01584b4804b00940234095812a162225bc02b096d3cde1c78d9a9e470e347ac4e4b8ece392a6f5c0331bd513be02184ee81af00bc06b40d9805e036217fc09b05fd06ae04c81aa835f02640d74049807a01220d8c099036132ce1468cb2835b02640d64ca18086328207bc03f01ed03e601f80f881f700fc07d4237808208da119c0410465036e01780da840b00c41024239808208e211ac0410469133601984cc840700c410141ff806207fa100c031040107f601881fc9e2702647a74eef8a8e3bba6eecf151e25100e01984029bab1dcc42148df8dce1bc4379800f03ca237c53d8952933b06741b6845e8c1b18345818b43086210cc0468f61133a0bf46ea87631bb93336276874894c32a0c5308ccc933b26747b0860d086a303c7cf8f93181526766038f610c1a10bc5e08435181e2c0c5a18431086602342058f371806164c7cf8c0b1ec63d34238838d16e62ea41808f771e46267419d80e717fe3d4635086e29e9b3d8c5818b430c1a10c4219808d0b260bf421a8c0f0816))) (q (q (ReplayFast.packedGroup 6 0x2d2a4bdc715205625ec5d88bb9175a38944258bb49c4b1a045c38d49176e1d4c7128839207b0df45b54e258ea61ba45988af1155a16c45378a6d145a33bc447888b084e10943ea8911139e389400681d50e1a1c3c3d084b09c4b279481e882d06220eb471288e6a07b406c4f38fe98b5a239a76bc41306f23b5a7e9c3891746108c7d382111aae2eca4bdd02b0e2a3ee44bd8fd31fd2410481f81df06e60c0c3a9883914de263c18d8a6d19de223c1d1903d1856410e4c7831f017227942e690250c6220a4311503d83be0dcc3a9898f063e02e44f285cd204a18c4414862320791ebe3d7805714a13fa67f49041988240be4258c3c9fd340fc7f4874b0e9e20f4817503f8d0230ac81ec84b184d3fa67e58fe918a6355c6244fe99fb6355c7f44fcb9a323fe47e58c53202b2fec66e8bd09f973f6c3738d1903be0c0c4208355204a2a444478fcb071240527e9c97b1fa62e7a7d0c27112ea248a4bdd02b0e2a3ee44bd8b9717263e843a5883d173a1d348088b989f431a047ff8b9d10823e846ab8b989f430d543748aef15560c0c3e78fed111616b42d58a9315222a647348e65204a23e4717873303b2133c47185ef12ba03747f78355171208641c482bb171a0efc7d0503184da24ea7ffc60716d125ee815871512f63ee27f0cfe10e961d4c41e8c529fc334645fd8add16c22c847f08c531aae210462483891ffd3f860ef86e906e620e45378a6d145a263c677870d1fc239524bdc30312f640c433d8681184630a437481df107a17ac420874b099e0d548128a391c7640ee6ab8c24a06325ec818874b107a30fc3a7902ea06325ec8188a9111161f3c6a4902fa05e311a81bcb55162a25e2818c97b206240dc1aa903986e221045c0503783be1ba41819024a06b06b424450319a9230fa4bdc3030b6217541b990310d02308c5628b490dd2077c3a9883914de28b44c789e70e1a1c3c18d831f014a1e843d18495079225ec4805031a0621d2c3a98751202230ea818c373060620e45378a6d19de222c3e790310dd240ce0ef9024a06330ec817c761202140b63188624a0571c5462b8bbb1f9a40ac6a48c54a057310c37483031742077c7ba8373204f20e45379025945a263c3878e87063d3986730870e8e2b3ee46ac87150cf6409c61c8b0d186e2b245a68b95184230d45d7884b06e61a3c3488c3318d6409461850298e3e40845f850278e2a19ec6ac8fb9204e1a045c98bad185630a41b9884b184e31ac61287510f9e1bbc41c8a75147a3ada813c7150cf635647dc8c5515c22c945b28ba118ae30b45dd884b06e619fc3418c5118d6312c812c7511072407e53781c714e9406e37a90178b56279a0e3ca3d06061bbc4f385ad0b562b8c39a87d31222239c13681d3038d2b8e107820b18d11c566ac8fb9203e2b8c5b38c571776406c38a9016a0470efc18e471598aa2e841b98c4b0ea220e4537898f06062d9c57184c90b9e1c5405c8f1d063e1f24647502183a2383a76dcedb1071407e6ac8fb91af62ee45cf8c5306e6406c6248751107229b4677888b0f9e313c80ec7b31d69406e3ab9010a033181c5b54d7b8eda35ea80bc4c90b963c743e4871ca02b212c5fb501383a21c7a808cc6b19b6357c2c081870d6d403e1e3900d83b60c6a805c5ad0b56045463450099fba2db2803c9dd12011c562e685cb01721c5418e83bd110140165e08beb0f7a207c3a0871f05f608bc0fe50039352283c6ff83b0a003223c5898413174633945d34fb99f72356455b4fff9ff22f427fec8f915313fe6589842306b208447fc4ffb975e3f567ea8baa9ff339ac7d34ff78ed61c7a7fac75910793fce18e83b3133a117c09a80a102c23fc608d80cd124224c27f7c42306753fb637787cf13ce3fae548888a9fd3212c6224fe798aa30e42fd8c1e9f733ee47f2cc2f1fc730542fe8b7a9f733efc7dc8ab69fc3223c44587d50f421e8c1e48fdf884e10944bc4fdb909631327dcc5b11f523ee460f8c1d17222b045828c11175634640ef830317da212c60c86e91fb62a4c4c88e69131616b42d58fdf1786108c1ac83390676395418f82090792238448e80ff01993f7e66e8bec9fb72c4c4458bc30f9e0e247e88c169f7316c47dc8c2d158a2c245c98bad185634640ef830317de212c61386e91fb62a4c4c88e691316169c2d48fdf178a108c1ac83390676395418f820901ce0f2406688e912453f7e66e8bee9fb72c4c4458bc50f9e0e246128fd18ebe20fa7dcc5a51fa230dc5dc8b9f18ae17f41818d191fba355c5e88fb918913f467e88baf1fab17f45b54fd18b4a0c0c7ed85fd1fa22e847ea89e71522223c7ef84131fb93f465c283031a323f747ef8a931fa2262a7efc39d0af13f76420838916e13f6e1818c39109630cc37489e71522222c3e78fd99aae30c249ec1dd07820ba4134893c9fa31ba47e84fd7822e31f27eac6e91fa7212c5cd4fd190962dfa7e7c92112093f364258c509f97108c4258bcc9f9329643ee4b4b8ebe30c2046cb4b0036005c00c808c9f8f268419c4fc58606279a7e1c9c7194637fc3ca4fc18bea2f627d7cfaf023124f63d1893c9f7f3eec6018bff0bfa2dca7dec92712213eee7dd8c130c062dd27ddc5f90bea2de27dcc6e71f6f2c4c7dac9e7152112d601d8563096a003c4ed4fb3975a19f45d54fb19286067a68cc41314f6) (ReplayFast.packedGroup 6 0x18c41e58b8116e636745bd90cb8992172a861ce55201e42ee0e98c7ca0bb0c0c807831d11da0284499811a8b5f002400685ae8af30b942bc8c39174236e66dc904d86e22e126dcc64511e22a144c88601155e413462a457985ca15e46dc8b9520ba42ec86383030796430c4478a931522264468e831d0b8223c2861c303079605b41d989a9132241565579054a17741745ca860b2186431c5a68ac906060f2c86490bb1119432618183cb0fb60b1461883b10ebe26a44d7899115163954557886b03a239bc61750c3972a2d345648b0d0c16430c863c37116f143161818a8514fe26444c589a507660ec40e2878d04e201440ed811b01860c82861c3030796402469c90bb95262a444c88d1d134e41f480788f10766192c85d892d1201402618183cb120e2434499900911e221ac325864d1202338e807829319c62632804c303150a29fc4c889a521760eca6dcc60b06060f2c32288f1150a29fc4c889a519de0ecc1d8888d111e0b1434486871f72180c8048b2d15de241c4998db921754026542860b0796430c1ac836b2011430e162899106063954807831d2176074c2db8933131625d4860c78d04e142f606583209f7318047dc50bb860641f418e80c3023515e61728423082615e485d90bd178d42fe51e897ca17b33745f850bb9b722d2e32288f1150a2644209842306060f2c18e80c9201115e62bc8b4b172915e62bc905da0ba30d22bcc57921730dcc85bc371170115e632288f1150a264418183cb063a03243008b8085cb0b942bc884d177142d63748bb4a167180c5b550b18ec2357a857c9df18cd239685689890e1e0c3c47250ad8dda1bac471457985ca15e44268c36a1471f3c6194a1d86d60efc2098303131a263c4d28cef13820ecc1d8888d111e117c0b682c50ada04d44868917128228740d085f90d2d15e62bc90a32157180c5c150a98b42168c47140ed814e03b2853c1cd050542964cd8a91067640ac44750a3909a0b92843c3bf210d42862ce8c1ea13f2ff42068bd2a13b0c7c3748d2ca1372624515870ca13308bc2769078a12f023c0498252a12b0afc164824ca1273ef405383b29f7b0cec7c38fbd01d54246848860117f142465498991201e41f41818cdf153223e454889a708260efc841845d07660ec472a831d05ce06dc061860102362c74498893311ce25d484482708d871b0c22f508f823632fc138508d8c062dc2845c76b17e53f767ee8bbea113168437a898aa10f03244ce90859aa20c72841c3bf032a117a840c0e716d12616050811b12662614175507f8b3a262a83ec3030792032c18e457985ca15e4839c84d20e541ee0be8488a0f3006c00b8040a0ef0c7409b83b29c4b389419d50758f2a14e43cc5073a0d2314a838c92f12e209c41db80a1023541be3d9906d8eae1c7a835c857189d41a63038b82a0cf1ba43d087949fb30c0c20983bf1fb136760ef87531b3a3952832c1df0e25418e549906193223f8618e8fcb817217322bcc2e5109a30345cf8c570af219ec3428c1d107a17b406e8fcb0ed631027e5c74b10823f8418181df1f962fec1c48bd108460cec4cd90250dce41827e5c41314f60efc4c789c1133a2e0a2bccfcb0af13f861ac836b1fc13fce54c88f91522269c54989910606104c1df8ff29fc30dc47ee8bd09f972e7c6068831107a3f843a58fcb20c31d7c6244ff1858a34da7ecc31d076611744ce845f014204d417380cd1242244238ac0a11fe10b9638a82e517522ebc6a48601176d27b64f6809485cb1c541728fd920bf30d4601905d8c0a2de282dc6f711c6319c21287d711194166273876120af1f8439f4fd98e2a0b946018c210b3e3f6482acd59185d414e4d78a989fb32e541819053131a26243738fd8a0a7077c6dc8303063e41460648b7885cb1c54172904f92f6303a826cd59188525ee3018b8485cb1c544bd8f9905c9412e1b9900f8606403a7ccc6011f31405618f85bd905216f438742e585ca30346158c530d02412c4478b1308264052825c6810c66167c56e8b2106062a4c5488a971316279451286030c42188c0898117022a41342bccd5918810b96172904b0af23f6e6058fb98c062e022bcc88f08260e747dc86031fba15e27dcc88f08262c4c5f58cdd17810b9654889e515260c0c7dc8c0b15b22c745ae8c290b3e18cc340898b0c46188408982a1822e04547ed849d1522279454c8dff0dee142c288878711c623844808c67078e076c17282a0a09b127468c86e90dda238c007894313c6067c36485330aba145a7dccfb920971a048254fb99f72412e7fc8c00a08f16842d188e09ff3180c5bb4fb99f723fe2822c84b16313fe6823883d10823fe430190449ff330145f587590712301c7fc8bc0a08f2a6447c8413077e267441e90458ed62dea7dccfb91b72077c1819047208941263a5883ca08f1b9c549899106060c7c82380c91aae2df2823cd57180d411654889e70b3e41064258c089f732a4418186e913ce167c68c8beb107a21041c48bc11ff21d7c6034b4b8c022e724bdcb8f0c062da238acfb90e2a25ec61b8b95185e2ebc0ef8303169630d41b98753107229bc4258c330dd240925a5c841107a2d2c81fc84b18652d2e3a5835506062e540ef8c390dd240944cd8a9116962fc41c48bc71626108c19d902b8cf6389606e85ec969730e4209888d0f9e)) (q (ReplayFast.packedGroup 6 0x30bc8288d3719fa2a2c53c8a6519761e7487dc74b1af134de1e58c351b3a30bc61090511caa074469b8a851a7e32ec861c74b1e4134de1e58e5503a60744181831d201e30d46ce8c2f18422d345648b0d073a2994478879d0a82190c4848977149e43ec69b90c320361eb287dca6f19761d2c38f4d37934e34da828c3030796300c31e88f1150a2644828831c833f001c0cf82e4a1f3223c5488d1d20c515e665d85fb0e961d4460890111849067e6a4857906060f2c868863711e22a144c8831d155e02e40cf90f78c0e36ec5bd50d19852181c5bb457986060f2c2bc8b4b158a2c245a48c010c8a23c453f89a519de0ec4446888f1a720b143449008969718dc34088f11b66223a2bcc423082615e45a58c0117822fac31b88f1150a264455790d08af315e46008c0b0c6e1a044788a8514fe34fc6778cbb111631643a587510f9a357c6034579884a109c18183cb0c8a23c43008a8514fe30a456c8b1d16ba26444e38cef0d02167c72a831d111618844c581d3018612762b3849d18d1001e0038ba1209a15e287ac169014e046a879c3cb060643c618e80b91d0623c2871cd9d18860c0c8704e838c6217322bcc579000e2e8418182e507963a0c5428991063a2abc62180b91b76303a741cc0f17423fd462a83cb11e2438c4c98a31181e18c42e584a92196355c6218e83189543be373874f0e1d438e31890e69feb303c18183cb1b3a310c87183cb1b3a310c7fa8c0ea1cf0c0c7f04d37814202941db89e705860302003c5790c160b940038b9521ce431c671cb4d15922c3418183cb21a630d46718a8514fe26444d28cef063a0ecc446888f1a7204dc05090c902da34da876c92f0235338e18183cb11e221ac2a08ce321ca04ec0a283b321d70c74874c9911351439e863841317e2108c5e390d319ba30d2872c64f11da2852869cc0306060f2c6ce8c2f21a6438e542899121c30c7486fc0b91b75434e60183cb1b3a30bc7fac8f10d8b18c486540078af2182c17286c5000e3fd41aa9039a07243361ba8b68a07321045ce4ff595562cb418183cb20ee3fd44478a931522264468e89a71caa0c7447883b307620a3c0db80a10c8e241448488ed12ae25dc49981e50236386c03982709feb41dc5778b2d06060f2c344868721be2a1453f8991134a33bc18e83b3076222340508ff0800f001c1aa8373207125d605080cc929f00645054007a1a6182c18183cb20ee13648318a8514fe26444d28cef19be3954807831d155e0ecc1d88d65111a223c0e980a1058a1a2408d8931126624844ba80cd04e21f3c3c6898b129e001c86b8b511fea2d52831c303079623c431890df20c6223a83bc303079641da26cc60b06060f2c26c8a8514fe26444d28cef19be3954807831d07660ec46b2888d111e074c05082c50d12046c4988933124225d406682710f1a262c4a7800721ae181c5ae44d986060f2c478886b0c62191c67190cd21be223c5498a911322269c66f831d155e0ecc47680b90142248c066860709b1437e35f88f0a1a72a3486990db86e22dca869c3030796436c5e090d320ef3e345428a7f1322269483b50d396822af430583030796434c4478a93152226447348d1d134e0cec47883b302d2191c82e50d396022d0455e860b06061a148698bff21bb347485250db96022d0455e860b0606436c4478b7321b2435a86dcff319ba2faa86ccf8d1ade3e0286bc6870d120c0c1e590d3150a29fc4c889a519de0c741d983b1111a435605e8ff0a1a71a1c3448303079623c4435864719c632044848c67149e434c4468a93152226444d3905d0765434e18183cb0fae0b141d887ad135226445574ce38606338a7e7cfcf01991b1621184130d8a2e245c68fff20e333745ce46c58af20b943628355108241c2868cc05219f1dac672507185ca15e485c86c49f630dcc5c04f5d85f6209a69dc7cf188d1be67e583208d8b352400146c187122ba2060c78904e1000e0018b5d008f181c594400387960c0c0018a8513220c7405c8e5503a60744557900f19be2a245128a7f19de26945438a491a7e1094213860b09b232ec30380470ea2014c32480c1027a04dc1db8aeb0d821b242af8f5c8d8334fc65d874b0c0e17ec33d8687111201e4488897711ce09c437a898b09361e4c3ce8b730d8231ac5be46c1982a150e264872489b3302c0cfcdbb187d011e3038aeb07962a144c88e5503a62abc181831d201e337c5448a2514fe33bc4d28a87084a109c02386470d7e4174640890111160edc633896f0faa09c2023c6070826109421380471902250c633819f0d0e157c36440478c0e104c212842706060f2c023888b09b2161c3ea86c920e23ec226cc90718ce248c83880cd014a02844c5878d076d011e3038425084e0c0c1e586870d82241c48b8c671246274c83880cd0f4a002c05280a1008e262c1db87910a85000e212842706060f2c4788f8d10d618c432390cd1a76264469f8cdf1caa403c18e8aaf03a6320448488ed0172275c49186bf0d8a15bc30380cd001602944c5800309b2319a2b7c5cd1815136665d85fb0ea2136437c89030f0e222c2b78a96a19b0f2c5ae8b411b3a432c5a84d3ba19a34ec86690cf0c0e2c72867d0cd15260f2c4788f8d084a109c323863110d6181c35f8ab71816222c86587cd187e1eac6408c671b1a42c462350cd91e2) (ReplayFast.packedGroup 6 0xf2c181890315023f6c4454a8186060dc486c884308262bf459e8ab907960c0c3af908b17ea297c3d587d90f523f7a481c413167e2aec1e583031076240c18e8cbd155e02e40e88bf30b9a197c6574903931a2a042098afd167a2ae4212842719fa2a2c481885717ed40fe013802906413e662f685cd01623e62814c63711e14006414870e9fb72a4c54889911a3a43c27dcc75910853e861b6908685430a84003800311962e7a150c003000e0a844658c0d11ae2fec209836b210e2e0a150c3030b620a847dc8b2115ba30ac3408fd917f6104c1df836b111e2a4c5488a991322269c47c8e55063a403c1d883b3222e11740e98113022e0b9c7d04fd98006235c0034fb98006232c0034fa1819a24744b788e1203609c2546c413111d0a8600185b1000e182c150884d1f42071c5464fa19706223c3448d39111a2d84590860b06060dc446b8bfb077e445c88489c3138226444d38e13063a43541d842a1800e000c20982a09f3317342e5910b01ae1284317806110ae34662bb8528951b235c5fd42a191ae232c5fd419f98163ee461a400385422e740cf90b7000515e63d9871c89b324840664003986a3f6c61a8b9d07960c0c0018fa511e22a144c8831d155e437c61f42a1833e0a845ca905f0b620dcc86942a185420b961ba837316d10a860cf83cb0c020a845498a91132234fc68e8cbd197621ac0e887070e961e741728b8f0a862e5a172c601151a067c1508a911a3a23c431b8a931a7e000c2bc42a19ffe1804546819f05421a0486880038b62000c83b85b100061362150c5b107963674181888f0006434431b88f1150a264418e80b921ed067e003819f1526264469f82a1186e2e5461a837310721d2c3a98c2f0f7a234481442a1800e0b947cc8b9d18a64004172819f1f32302c5ae8b1d15b2314c5ce8a9113ca2a4c4c8830320fa34648678c290b3e18cc4f386210542188a68cc19f05ca001c7cc8c0b173a314c30588d121210b960cf80070b620b9434090f5173a40fc62942e5833e001c83990f5173a314c61482e51a32311c8008b5d163a314c2d88a9911f22a444d38a931cca2644181900f11a22fe420983bf21063f641d983b108ba395418e80770226045c0e98249047a03347178fa09a332e745498991000e23445fc83bf06d6346472a8c3f03a2446e3ab87bd0e3d441631c9104a23331343748c3e85cb2a6447c800705ca445e2099115877e267287ad073033e181c5498d3f16d20dcc41c8acf0e961d448088b7ca07f071c1724ce98b96432c2548ce9187d071e1b58ff2833f067c61b8b9521ea21347d4867b109a3084348868f186a0dcc5a68ac9161a31ac6188751107229bc53a81c7207d444e88585cca1eb43d400351058226188a7e9c6230a6e18a20cfc007220a223c209819f1fa503a607485e6a223060c05b510f920e251a0cfd105111e001c303819ea21b08ac1a5510b829a02cc06b5105a20a378c629510986060efc4ce83b3134e2702882c607220a2e0a883c751042220e463b8fa6a20b1a04882419f8826067a882c84d16ed3dfe1818f7ea1eb43d444751038eb6357a7f8c303063a0ecc1d880c302da3fc287ac41311a22fc2867c681180218046144f7f87923dfa85cc5411901384e18183c91c25421e1819086a0030dac1724fd398a60b964688bf8833f2e0c4688b70800f0b940038bbb170e2ebc0cf8bad0c6e41c48008a93152239a47e95001975e2eb434090ce833f001c1728bbb16622bc45568baf170e182c85c819f15262a4454c8e691a3a269c5228fd30c8e19248008ba30612108c8808c81120224b44b78b6b06ca0cec7d380e301c243d4104820d07660ee44708c6710ce09c437a87d50a1e1e4a880c3cd10d60a4c1d8500191f22dac8008840a1fb109c2128c66a0030d541c48d37174d3f4e68e8969174e21041aa8fd2833f001c1728bbb21722ebc0cf86bf219d067e5d78b6b033e2a145458e6911f24004867cb13111e2e8c2098cdd174d430e3d58a62a00319ec3428bab0bda210406e83551a6e2e9c1c48ba31fdf0c247f74d37882641320cfcb3115e22ab4436886912d20f341e78ba71a6e2c4c44790011746109c212819f1902319c3af8d8d176534de4b48ba71a6e31bc66e8ba2a173001c838cbb7203340645d7505587620ed4188811aa0a31d2c3a98d79176134de4368869079a0f3c69b504d878a36e60ce845e93eb2ccc00b801b003227d269bcbaf0d0e1a245988af1155a36e46338c810f4a34da6dcc7d71a6f215c5da419f8f52433c5d8400785ca001c0cf8ba1209a2e841e58f7711e234dc6078a851a7e264472a8aaf03a2310c6dc8d5918a940e607f833a9b73430c41c4d379b7230e20cfc19f06aa34dc81c4f399a3a23c269bc19f06aa210485c819e94cb191479c419f800e0b940cf8b9517262d2c211841317122e345329070893b167c061898b0c4206ec24e4a659ffe2e520cfc00706060b941e5819f1842299469b898d19fa26946778a8b0766223c30888f09a6f299482a8c2106060f2c61a90511a6e23c4879898d134a43f269bca8514fe34fc6778cbb111a223c3a587510f9a34dc7d450ff94de29b44d390fd99de0ecc308888ea0a330d4601863d11e22a1453f8d3f19de316465d888d0e961d443e68d379abe30c2532c42308262f1c5f88cdd18420f2c1ce8c351b3a)))) (q (q (q (ReplayFast.packedGroup 6 0x44fc8a0c50b1fbd40b68168c490fc2313a816c663205944fe28881c4a1b343646248c412206307286cc8cf0cc622043de8c3b1abe3052573c37315ba2af466f88cf0cc633f44408a790f7a20e43a98acc95432a845738b2116022bf446786631102352c2e6904182a240be24488150dc940b646788810f7a40ba802ca9311161f345238a0f07420e8c1e383c9077a0dcc20984250846109c82088390e961d443a9913f200a40b47ef89171fa6296c41490d8a05b1f542b3902d228140166068c07180a233c8025141a276432c817513fa27e44e689b9140a0832a4c4458a47141e0e841d183c707921094213830314de29b44c79139208243f47ef891714b63f4c41485ad0b56238c0e9893515c643663ee850b0f2e150431250419526222c50783a30faa159c312863121b202e42e69040a1b30dcc181831f03be4364820d0411819436689d837321b144e689f9139227e44dc537898f077a0dcc181831f03be450643f88cf110221343de8c2290ff30ac43f8c40a27302e489c513f981a2134600513d843a0bb4126513ba196310289cc5cd226f198c3298c2aa26b0ec4899c1b7051e09c2898c1bb03c944be09d90e4a25b0744737512793522a4c893512b8de2262a894c8d919b9449e1d88785111944962e0831ca24718c4478512194fe271c310511f935e2a2a88ec11702260332701c36d1c05443e32985cc9b2f365c34b510b8d4a1a8483c5109946225f287dc03500722c44694c1df049d1f1e3e38d28a1f3425c0ef8b50a1eb054437246b58d6a43d2017c02f00662afc33185d28d6b026404e86b50dc943de2cf83030186045c48550f58132027437150f18cc61732875c253049e0aec17650e38c52188408b81130c7631f285ec303079242f286cc3030cc6432c81781df1f960c7a86bc1a7091143567fe888ea1a70dcc1b58bf8a0e32fd46358bec963f198c865487f8ca6432a003c007163e2eec5c38baf10fe41c446b8ba721aa19ec3408685175a2eac86b896921a62a2a86bc6310c8a2ea47cccf990bd5435646b8ba708262ebc5c3888f1532434e47c90cf16d51b1e363845ea19f0ddc69b50c98c9243161e7886ca0e32c7c8385091853a21aa845c3cd10d521fe58f80071772232c43f508386220eca83bc377033a118a43fcb1f17722ebc5db887f0c022ea2828c2111f4d3fd6379820b0e6921fe58f8007176e2e1c43f8bb10ea6234458f8bbb175e2e1c5d38ed70d0221345d6487f963e2eec5c38007176e2ebc865865d10fe2eb482886811dae3fd26dcc4131b713fd64688ba699c71d6c6bc4b1f800e000c5d08ce31fea315458f836b21052c7e5d08ff518aa41dc6218aaf19fa235c54588f1163e215c7bb5077987241dc67e8a8b11e218c432290cb181d41de5d083cb060641dc607908795022e12841c8d717f941de5d08ff518aa32f4839c1d11e414176640819505ce319a804ca250d913c863b88f209feb30e41b986011fe9338e001800718ae232c6714ff3833a0332671c003187231546718601181d3f6e37a88e699c7000c5d08c5506e6315c00388d117fa0efc6ce8c430f7a3f6c537898f19c53f6e87d883899c72e8462a837317fa0efc8714c8d8172174250ec09f01d51c560e88c8c838f0af412841c5948a279431488290f31000e18180070006071c5868ac9169a2e544658c370796235c5f8841306d61c546018ce3111e34e444690c9038a28745428a7f151626444d288f920fa0ecc22f816d1e73443c0d04a1d969a0dac1e58b0d11e221ac31e879d143a29ec65e8c2f03a23fda671c36b07960c0c5498a911532264468e89a711f241f447883b308be18f4325816120b91c561b5841307960c0c2d88f3919c61c544788a8515163f664c888f9063a117c0838b789e730dac20983cb06063f6c44741c587960c0c1b88a81131a33f44d28a8b076623c40b6863d201103060e280c08e2b0c0c31886110b9a0ecc05c90ea8543264418e41c78006001c0e382a1171e1c5446b8b8d1f422da2150c1c70542000c0038fd916962e4c46b8b8d1fe6223c6b2867b17222da42f5836d209a3e644e086311e713fce46b8b8d172616c41e58a911fe634741aa88430ed62e5c70d88571735418e68e899a9fb3000c0e380070e2b104c46b8b8c838f0a841e580030606001c0e38fd91696235c38a90630c8a23c453f89a519de0ecc4478d39111a05b4839506396e61c561e5830320c60dc45a58beb0e2a3fcc447507395d62ca41818a7f134a0ec416283b3150a264481f8079120e319c4bb8933218a168c854811b03a642f2831c6451502417e6b788f08e2b0dc438a830321b22d2c55e8b0121ad3f661e583030826235c5f5864511e22a144c88b7115030dc470149039ade0c7238ac6031681071e15083cb00060c0c00385b11fb2071c33d86810d121a144818a8120be41dc8318a8514fe26444d2831d0e2a0eca82fc36b16e12a061b8906306060dc486c868107962a14545899111f240fc8268b3d15fa435a481c41315762cfc5f78bed0bd62dc47cc83710c62197c4788a8513222abc65e8bf303a21dac65741c78b620f2c181890315022d2c4478a931522071c4c88d1d11e218c483185cd06aa02e419081df2116210a540c41316e1240e1b890f906060dc41e5841312062fbc31b88f1150a264418e8aaf017236ec5f9490386e2) (ReplayFast.packedGroup 6 0x236c35a804906e2166c3b68adf0a062aec5428d3f19761d442ff8c0709ce2ffa55dc3cb20c2001a018cabb005e0f2c0188fb109b70f2c1818605150233f454588f11ec218f424ec857185100c655d90051702104c5b88373005e0f2c212842708160c0c003901f150a29fc4c889c719de40fc65e831d224a074446d86b50eda166c38f803109b636140aa86590dc619ec4458aeb165212745bb501f800e236c35a83cb11e221ac318879d009240ba802cabb005e0f2c2098303000e18145408b5f17f233f4024909c9b3b0dcc6ce4abf8fc21d0255dc02f0796104c0038abf21a62aec59f8bf917d636745f9876d0992432c318866511e2361454287251322074465e4abf805e0f2c55f8ce91f632dec7d88d9d170133a600388db0d6a00bc1e583710092407c2cd8ce9200a18c454288f0a03f302c6ce8c04a00b0dc44c88d3f155e30fc65d874b0ea217fc2818c3b09ce3052674c59b06e2236c1e586db0cf640144c9898d19fa28c46778a8b14f2222c43587cd0f3a20743a58761197633a4623500586e2407a55fc007157e40145b950e19a3a263c879501f86060f2c7f0500591b61ad48024abf800e236c35a8049203e2b7c55f501f800e236c35a8049005e0f2c80f8cfd213b2a2c830c8f110d618c43ce902ea0b7164c36d4dd78b26375a821c85720833bbc317502f91b61ad42cd876d0a061b94413881d0e3e15fc0d382f705f600640fe501f800e236c35a804906e200bc1e58303197a40fc18e81d103a602f446d86b5084e102c2cd876d15be2d04580871f0f3a1ecc6c284db203e21ac6048659035218c45428a7f18021b8c4c589c719de19ec37a86211116159c82d501f96022d0446d86b508161e743d98d8509b621ac6048659035229fc60086e319de16ac33d88e311161f5487e402f800e358c0174db18952172a56dc31f19ea43ba563c4cb1d312576347888a838b12a4646402f8826102c1818007005e071456d8b5f18a62fe4467895d077a33ec33385990f861b6c372867b08fa208c5c087cd1b622a024aecb8101920dc4426884b185231342cf895d187e077c84e495d96be2b1a0e2c1c50c0a2e0c1b983bd0c0a36744ae8b7a9d1f1664372495d90fa0c0c1b9860508262dc446786b512ba20e43a5803119f616646b98d7788fa1b924aec8cf0f7a1ad41de8a6f14da263c677831b03a21c8c0198cfb0b321b6c372867b08fa3a3c44541c586e607146ce860517062dec302841308162dc446786b5158d07160e288e58c0a2e0a26dc8db11ca36120e2c423084a104c1e384db038923960d4902e89b70dcc18186fb03be1d4c41c8a6f14ea29b4516898f11ea337c18f90fb018616f447289e712ba260437686e72279071646786b5038a136c550c60516f5136e1b984130816136c53788390c0a1d2c5508b7089b7233c3de88810c62212c1d183c70792104c181898f13ca337c30284db0b3e1a3c3138d77167a2bf48a08bf69aef102c563c76d1543233c3de888100623c6c17d84890db2209a26dc65716ed07161b981c5107218143a58b7b0826102c3de803120c22dc20e2c8cf07460f1c1e4841308160c0c5378a6d131e27946778cdf11160714318865710fe308c3de84da90ff167c31144db97de2b1c83041c59102213442587bd184630f45888b510b3e1f547e98fde805f104c211840b000e00bc56d8b5f18a6302c5e78bf9119e198c2e681c519f60fe42cc86e508f60d3405880d6838b233c44090411a9500be209800706e6071433d802f181a2d0c55f8beb119e136c6a58aa11b3a301443f887d19f62b9e2cc86da954330341b983bd07920f1c1d0887f180a1d4c41c8a6f148a2af45808b41111221344258c0118121a3c8338fde90ff233c2098beb157e2d0c55e8b0116820dcc213840b109621346048c0111021a3c78d82fb09121b64413874b0eae20e480f8c06805f19ec1b9802f1b3a21ec6208aa110721d4443f8c490d1631ac60e4aa186e60c0c537898f21c121ee46786631b9900be1b9841308160c0c1de8aa115ce00bc0ef8753107229bc53a898f11ea0c7c84b80b921e22e0c05e8303131e0c7c05c910f18561a3c87e90ad204900be1de867b2272233c331802f21e21ad436f8d77110107161b98303000e07145b08b41119e198c4268b49208636745a8887b0f7a2202821c37306060ef41d188810f7a2d440ef8753208640b65378838838b0dcc20984230816001c0e28d9d205a30345a18abf17822fac60288cf0f7a212c83083f719f63c6c2cc86e50db611ec23e834b1ae6208c39d82dd21b316043fd5061919e220478d82fb09121b6441188270f9a1d2c76d502d86e60c0c003902d10f60dcc6ce913890f7233c331802f0d6a21ec83085cd152602e40ab888b063a1f3467e8a7910721d2c40f881d05561664032502d86e6367486c8b830cc640b286cc3731b3a0c0c89f88390bfe1d2c3a890d90f9a222c5498991227544fe1b98d9d060629bc4c7913b863a02e4878913996c63104802c04915bd335e17d882295bf166c66b41c586e6104c2058303077a0f241e383a307422a8457390051a7e20e43a587510ea607145a18b73180e17fc2cd80491b3e2ffa0e2c40b08262a8489c860b038a43642ff913b0cc619947248adf189231046c28ce2a27744ec816c8cf11021ef45bd41c58f9a222c548902d038a)) (q (ReplayFast.packedGroup 6 0x96e1a9825b069948e60c8845ea46f1e7c386523593de0252919c07d00f601fc35686a3011a18dc5a75231a34e117a729c09d01361e743cf8e52a45f0d6452f522d86060dc452f522b93ce266c64552298d6a17f45a752278b4a3ed48d95225918a1ad2911c8e906254886387882b063d13be28184ef0a09348e217838100be487c0a681510776120c42c82cd1a460caa90fc3810659487617e881e8bcb20b42f2521b977a2fa476f8be2a4330d3c8d6834ca42f007c06c520d865e0cac0ab920ca42b0cac909c3eb07da0192907c32f06561c7c39081570aaa48361598064a4171d9c67b5209872201228ffc9cb152d3fa62ab815b00c93d162d58fe8943718bc42d8177029604b2487c59b0ec22cdc273890f241648349048a1b099a100c2aa920f242247fc3528f450db948463f586a10b05483e3f687478e8e0b3c4104a1b966e1d842739209241a336c63581870d4247fc6fb8a1b01621732906d20b166e1d84273859b121e48242a98deb0cca336c6358065030e1b3435091ff05e237a2905cb370ec2139c2cd92090a06440c6e387450fda47fc35285f101e20124111803ca413008439f85eb0e8a1fb48854faf8c5218840b5813b1f5d481e44085d10e360cc2902ca2f132244ec38752038ec648061138740936f0f2c1ed842d136e24028ffcb370032005c00d8a1aa3fb31ac66d818701ed47ee46891f985fa209a361c6c30d7e21b2361ca8b11f21b0a8fbc88d1a7246c415f8c66a3eb47cc5fd88af18ad47ce45388b517f93c1e5fd8be71e0e2f428f8c59b11b61b928f7c02b00521c4a8f6caa7165224228f5c05714a21eb28f4c703227527ce59580190036005c4f951e786020d5c19c514da0a20ce419d821101ce2df2828cc1720a22f62008c0112299442e008910a8063004401847c780221f1a84cc011213141e600890789ed300447b440838022020a040c011010100fe008803e810b00440424041802201027a7c0111e9d010e0088042956700445594f1d80223c726c2c0111b093c6e0088f1a9f2300447c84f1780223c5a6f8c0111be1352e0088d4a99f7004467d4caf802232ba032c01100c94796345888aa3c7151c2934283854a0a0a8f0c3f508e2054419651df82a212228eec849109e115a8edc155035932661ae8301193220e263dc4af095a31ea554ccb914c62aa28ecc20f212a1cd277cc1dd1553075463e4a0b83b20c1418f402d870e0d4200ac0f50699004e1c588448023005400980111df200b45058605155100b60168ef8a3af1de4661505fa0be32f28eac8010dc1474e3b18d66a3a3233441e51cf87a207841914175822a10440ba51cd832e031c0a451cb877e47261818a5ea38f0f64321886ca38b1a4444751c381ea0d4a8e0c3dd018a0c8a8dfc6931b1946f60d3848a9033121c40c8482a3771f3c44651b985c620828dbc593103946d620e8978a3671a2c44751b182ca059c44751af83561b8a8d6c2db046946ae16e8234a35321ac8d3cd1d13814696318886885770b1c15d51a3837e06d418d42bb857611728d0c30d0b46279a8cfc09f18f9467631e886ca337232c6ab500d87a240328ccc3d106360a5614a845ca32f1d8c3a049258ad21cca075c92501d53f1e41782111f8d465616f8454a327264473488f906360ce411e919187aa22ac22e50bb83b642ea708c357081a38428c7c97f05d546363b38842a317223c69c8d969597063436f402d802a004400989f30c062b2c3bb802ca313240c4355187877a18c443651858faa24328c1c5670c514606215833b22ff05c4447517d8f5241948bdc53d10d145e60508118806710ac071833a805b00cc0169160a2ef0f8447689b29b9f23446e74ef98026004400a8ef888cf0cbc2338330a2eb124c28a517393420cf28b8c8ed13660f7a8b7c839131229b28b6c3f5066145ae2138f82a2d3118c09f845ca2cf1f3444842f3844e0bcc170516588523e1c446516388320ce28b0c59b0a0939163a981df1c8a20e277ccef91451457e4a981e2a2bb1cfc8adc7450fda08ca8acc6eb0dda23828abc1df15b5353e46c8d4ea2ab12bc2568c7ca2a7262453f4ea983c23aa28a8c7770a09453e26984d518d145361fd83fd00c9452e206833b2293268441751478b36140a277c4a109dd321e643899aa28b0b040de826ea28707e438f514187aa0dac0ef913e9d9710641808ecb193d44fe5178991227b1c3489dc82b063544e60be81aaa24b14d42585109a2121c2a506cb4f0032005c5064c7b83b231ea879c88d213b081c75f506187b61eac435503f8dda0c144f3502f870a0d2a80fc03b19023d827d8c17f01ed3d862b4817318cd367e19d82c7067933a605e830706391c5e38b87190ab12b7e3a98838957718c426dc67b0db500c600c801b007d00be55d802f07963ec455d839d005e217c018840109b633a255dcabb17022aec017803115be0dcc003839d10be100446d86b50b361db480f8a851a7e32ec3a885f700922df46cf8b7495bf0dcc55d802f0062001c1ce885f0802236c35a83cb0606407c5428991197a0c740e880b916e61db456f84c9005a174c39286651b092aee003839d005e217c018840111b61ad41e5830300923d845408cfd15162aea7b0c007073a00bc42f80310802236c35a80491ec22b7c60550058d1e36327b0c39d005e217c0188401000e) (ReplayFast.packedGroup 6 0x16400c8017003627c2513c0590032005c00d8a269bb33764559c059002e006c00c8ab29cb3061c1a94d5b80b2356a729c01920f13946184833c9bcf0e0421d834a9bcb108c7d34dd1803a07cc78b4b4f87aa2d0e1ab8e88954b007406b40999e2e48fc00e921880b301645a18099154a2d3a5b3c8a910d12d8e1e5918896bf03241ad831c96af106407e8dac96a71a1c6c64b47879621aa35ac41923cd0a5e14d82970499016602c86b4967f081c6804b37a2e628fa02cc0591d822d4a595c1cb03fd23ce0ff833080b30164595467987aa450404eca8510d5026e5188dd080f708841a5405d881a38da02dca2d131e44f202cce7f1cee2d8c729807b16ce02645a786791462181c5af8059150e016c301922916862d1c2e5883d09e617ac919886880b701ec5b38099169e379c5ab86791cee2d8c3038b5f1cfe28ac51b86e70df6027404d805b00ba22dc59f8de51ca22cdc72d87cd11e6208a729c07b1ca62d9a33cc07b16ce214433c4b5b88be119415e82ea8cf32d6c04c8b4f0bfa19e25adce7716c62d6c3cf8e591bce2d5c3738e7f1cba379273fc07b16ce02645a788bf247939de03d8ed29cbb1d2c6d8870a9bcb01ec5b386fb013a026c41287e31bc939665a180990c062d3a725c01d03923c5a724c0210999379e04c8b4f1bce48f2718c4bb0b9537e6180833c9bcf01ec5b388bf1cfd374e37681b50e1931fe21d8df498c31fa46e9407b80f61ad259dc7db19560b1c5384b33945a1c2a4cbc301132d2cbe00f80d680f701ec59f8a5d91ae352238acea51119025e3bc884280ff1914434407b8e2a025c03d86b480fb03e490c407b81322d3c6f38099169e22c403e807b00fe2d1c73b8b570f9e39245ad8b6310b2215c3bb8b3b011a210c2098b4b1cb9228614c829f08c91ad65af80991d35098e14b82ea812f1c5404c8b4f14ba025c5a388a10e2a297404b8b4701322d3c342874b116201f403d807f04c636244fa888b23362a445b18d1d1d9e327a131c71501322d3c52e80970d6a2d1a04bc74b0df6016c04b8b3316be31845ab874f165e0e2c7188263040531865998e7716bd2cce3a587530e9a2cbc6308b56812f1d2c04d809716662d7c3a9874d165e2d5c1c18df896671d2c6c44a718dce1cd252ec099169e22c452e8413167602645a7807d00f601fc427885b16c6023476486811d3d29765388b5f14ba2d5c373871501322d3c4588b2b18fe2a4c5488a991cca347447c8735040e2ccc4278ec916c52cce04c8b4f11621164441807d00f62cec2299117205e2cca538c099169e22c45384a5d8e2a02645a788b114ba2cbc7258b5f14e329c472c883894bb1c5404c8b4f116231fc5498a911a7e347451d8b5f14ba2d8c7678c6d16663b661c28a7c9d9f1d7c7674ed78f3e1ba470d870d077a3b560e8832a9d9302645a7807d00f601fc42c885b16b6023475dc6371dd53a061a58cd5839207fa52ec099169e22c463f8a931a7e28ec8cd8b5e94770de456f471581322d3c4588b370e2a2cbc1af8a5d1cbe2d5c51d8b5f15be29b46778cd49cbf1064373874f04223c9439a4a3ba33628ea52eca3b166e1c54597835f01322d3c45887cd14ba2a4c69f8adf16be39247408b569c93232c76a4a5d94ba28ee59b8715165e106404c8b4f11621164441809d01362d8c7248e5f0f3e2d6c51d88211d47208c3bb88dc9cbf39245b18b37083201f403d845901322d3c458807f04ca023472f8b5b1d4622345488d1d10d60f1476e4ea39106026404e809b0f9a1f3c410882316ae1d7c46e4e5f80f601f403f8099169e3a8c59b4e4996c61bec02d805d0f962cdc03d807d00fe02645a7879d1cbd28ee3e687e1111a2d5c54986e70e9e084451d4715966e1bec04c8b4f013a026c03e807b00b601fc02e87150f9a39245af8779104a2084465879d0f963a8e5b18e5f84ca215c0464265916218dc6da8e9684c7026c04b82650392098a724c7150f9a20c422c88831c922d5c3e78b5b0ef6397a52ec09914ba2d3a74bc8b10d0236b272fc099013a026c41288210f6a2372724c4591106026404e809b0ec62094410887311b91c5659b8099169e22c404e80970e2a2d7c1b18cd5152634fc41c874b0e9a17ec5ab850309ce2d1a66acb37083231fe04c8b4f1162223238acb37083202645a788b1111a1de459b841915261c5467b8b328e2b39a44c880590136025c1ab830123ce31fc1038b4304c21c542e64c7f9cd2264404d809706ae0c048f3820704c207447398b2a8d6b3b6477140998d6a3aec35a80991cb231fa04cce5f1686392404c809d0dba489403f807b16ce3a8c35d90cb16a649045b1867b0d6a494c46d8b3f1d2e133c2f484e716ae335478c8cbb040e29b46778dad111e2cdc20583529d2f1ad446d8b3f1cbe2d0c7248099013a1b749128b6721962d4c9208b630cf6494c04b84fd0a0612a43a58e970ef632ec5978a6f1dae28b459d870b0f3e3b2292ec14108bd496e1ea83010639392672f8b430ca6392292cc3d924af1934436525586c60cfa929c8a50d6939fe04e809b0fd239fa928c759107d493e0648322a49b0e1c799524b83e60cc272fce5f16be235435a5249878a21aa923c3d708b9491620c8c8aa487104c69a4c5f8eba317a751c09d01321b7434c8ea2a483233c35a523f865e02c478b523d8c0e2d7a91dc29908b9))) (q (q (ReplayFast.packedGroup 6 0x10dc24553579046207416682a30ede0bfa9aac3bd260e21b48f9d1f317f222ac62a535396da17fc5e153518ede4af29a7c31113114d3607885f2a6971d743a04fd782263f5a989c4e726254cf63ad929c91371acc358889f11362acc1188353267a17a41165349a23e0eca9a3c22506a5035e2e78ad701ad4d1668f9248a6874d0c99e8449113a4ca43a452cf8fee4b3a8cbc7e9232d1fe607a87f8a67b4d0c1a992970ff24cf401f53438896470a9a0c3d508bd4cfe07a843906a54cf62758748a49b08a41c3876324994cee67d8880a49b4134926533998d615cc57f533785a2208a503c0170036281a99ac4391ab60e0421b90e3069d4cce276801926514cc6412881d055a0bfa997c95712094cb63f488c711454cae1c18f32a65313ac276801700854c9e0a981aa8047006c00b801900454c962f984ed15654c8e45a8c48a6431fbc729531f87e606b2978c3c51dba4bc44e0531d8706429a98dc0652633132c2e54f179e2e036402f81fea62f34747b653158e8208c46ec53138ed21d0a988d2a70b994c3e118844906951fe63fb87f921c54c36197832d15061c5c983495b8fce0bd441042c1836a0b04147895aa30b1f5c8c2530b915a000a984c83906ea2dea983c3f307e20192982c5cd1809467e1ea82bb08ba0c6c8cc823d12b7086c4ad81e4a17322ac20c872f0de2467a14cc3d51156270c5428a932322117c64f8ebd053247dc0a090b89aa311746a8831aa6070e2c02453018efa4bfe1c58842a5fb0e0c90652fba5f62dc41b18b6ca5f70dec1b48bbea5f32dfc1bd8bf6a2731b9489c86daa5ef1ddc68a5029916e40a28cfc3d506ae0c044468a9315222a644c88e691a3a23e419c833b1d7a31b48cc831d234605142a0919ea5eb0e3c65b4ed18f9e3b4471752f38cca3e42978cd1d19d54bbe0f5832aa5db29ec3738d2ca5d7166c974c1a70dc54b9e69f8838902f1b7440b86dea5cb0f9c1f28064a5c71d6c6ec52e18a1625e296fc399065532963748e1b0f3e329296ec42f069538064468d391c0148ee14f923a852b0a6c14a52db86be0c2c1049162a5b34b645cb875118754b663a6875317313fa66208753173d016602c8fe8a4130164904520d80b2483290ac0592429483e02c920e80230164008510b80b2442a018c05900611f1e02c87c6a133016484c4f6980b23da200cc0590031005e02c80168037016400d4f1d80b23c726c2c0591b0936be02c8dae9e37016478d4f9180b23e426f6c0591bd937c602c8df09a9701646a54cfb80b233ea657c059195d012602c804899430164650406580b2019296bc29f22e131e63a8821118f220e296ac74d03c232e414f831aa5a71d84968c7eb259f13943a152cd8fd2318439f84e51ab54b2e373874d0e15197e02c865f0cb60192964c849109a30b291bc6e9246d4b1e1578202a58b0db467452c385620cc24a7c0590036253a960c57d0b02390a95fc8e319020c1476452bd80b207e48a187210aaa483295dc82b06794ae65e382111861484e02c9212a56f0abc0ad8404a56b34dc959d1a724914ac648f8942a55f191477551d58ffe475203fc8a900fd4ab602c80110f7a3cd2826c059069e1d148268740a4e349c476e52ab8bda4aa605880f6a54f0164330866500c94a9644892a39cce29c24dec0590032005c00d89bca54347d4629529f97aa22bc5f2529d80b21324865871d0e422b5c2ab82b100c93d2e1c98f4aa53715dc2528526a5331d9c3a04ccf8ed2333a94bc0f306a54a560f68f62a527007c07c40b582fe02d2948c6df10261b72908c4ed0b264842947c15103554a363ab8740a51718f443452898d424a1e27185eaa50b1f3c5da528386d22e8a940c59b0db949fe46d921ca4fb0b8c8b4495b92b6254a93dc96f120145e6313862102da45e293cc77b104d49de178882293eb10fc21e89f4a4eb016440f881d05f6166478d8cfb110149ce0788080a4e3469c4b4526f8612279c852526d952231ba935c42306120d02934c1a70dbd499e0038ba4a4cb21a46d98daca4c7016436981a91f22208a930c2251be9497e0558118a4a73ab46d99248a48b08c43a05241884648f64f392339522224a74fce9f1dd548a634a888f02de179a912d249240736cc54651cb8f9e397a8c4ccef138e223c44586210596159c7004b238dd22c8a8b9cba506122e8a710c3571c41453e2ce9141a2a621a289ecbdf03be2e2a05ac0b5025944965d38ba316d62e9488bc361081a3b72871c059002e00c2867cc071862430e3018b7c94cb2994601863d1841429e112834a990f321c64550799a5a29ea508c0590032006c00b8a10a09b0614650503789521402729c2dd1ca5403607a85ec9ca7016472949b787aa26da017c315005d2d2e4548b4a80070c540014ea986c24912593c77f164d19ce3d18ea88cdf19bc03086729f63167c87149b787ba26da017c23b005d3be60148ef898f700a463d4f618076453a001c88300052b8e01c8ae29d970d5c7654e4586e63912771c8b1219d36e64588db89a6f22dc69b4edd916e4132769cad1206d3b3e1b591ca9d930dac8064ac78f7e2b1a760c8b1222d298e3a78a62896b125c25a4e3b8dde38ea74dc74f21853a263f692029cff00ec7b04e7791563af20b4c493224903b60b480ec81830a4c0604e5d85aa429a141c1cb0505396e05a8fb093e3) (ReplayFast.packedGroup 6 0x115c04586b90b9a13cc25d85ef0162020a9d9cea3025a1ab4116843727664f247738ab6a7931aac00d80171e9d4ece77386ad08164f242e684a9016618bc77784a3010a034c9d953c9886e4f1e2f693bf8bd6438c07984e900853a8e3bb812d0d5a214c22982df05a23174205844f1d461a6433d82db254212a43a5846f06aa17341a780b101f13a8e27b8ea2a72b4f6454646ad81121ab262ec12d0116021c7778c5d0c5d4e164539384a61b313c8d6c7cf1891317605985cc825b216c0964c5b84020ad2316c62d179e0d5c5fc462d98b63172237d3bf1daa223c5498d3f10724e52096c12d09ee13cc201822d09524f1c3bb862d030202cc2f5885308a6115c20587610ef646b42378583100a1b6c9d98381261911be87187fb08de0d3a9e3c12d080608b4317877710a60624229845709ee102c25493790036005c6ad90e3266a0d3c9cc8f4f2767214c3a587610ef64eca9d7c8d110454e662399398816702cc9d7539988e21b929c9c84d10a63c5462b8bfd1c7e3b546329248825b1ddc096538f8c062dba096c84d09e60b6c16f874910a60b4427b840b09521d2c41188a51b0604b49c78437279a4e4c33d9399111e2a4c69f877b278d4f166068601186d4e664299362a727214c27984a90e961dec2f593b2a71f1d2c2548853109a22943bd846c9dab321462b446d9b063bcc7d69393107229bc5368a2d131e33bc446938d27322f9c5dc8bfb14f62e7a096c2df05a213dc41188a510a604b476a844f08da214c27982db05be1d24426840b09521d2c6c1877b1de6102c254874b09ee11bc19581d127a64f249e84ed590a604b422788f385a20b7c27984f70bd64f3462c446d85a20b7c983846d0a9a208a096c4f305b60b7c3a4884d10a60b440438403045a102c254874b086e4a849e2806100c615349dc882311ba04b4317938f0d320e0c76a93ce825b04b405a80b313fe23ca9e2c4f30e92213442984030952133400f84f70ef6208c46e938f14361b729c7c74b10a621349508d83271e19ec9e281d1111e2a4c69f883906aa48fc1a753df9dae4f2c2fb8c08a77301840318404845b216c11652c1945e1c2a821cbf307aa2ec2116d2c10d5a006416b8d5b045a1c640e746ad83120604821422d90ae1ddc356808705b60b5c0e7801d25823bbc9dc84f7045a214c25482d105be1d2c9ef88a510454f7e42681d10cf63bcc2058d8327be4f8c4478a93145e1c3c9f3cc1527cb17fc5bd53e3983e4f862ff8b84a7bf102c4268d8303a219ec779869927ba223c5498a2f0e1e2bda9eecc3927b7181c5c253b9a77218ba9eccffd1dc508b616f84f304591ab642d86ac84fb09f40e753d7983617e45c053d5a5f620e29c7cc5718864e3c9dd53d39886314462a86e927914f465cb8c3b187a2f248dd93c39cce3b7a9e0d2a11b063bcc9e1870f145628c46778a3714ea4eec44793cb2782176c6048e3b180d4f2e5c88a3b17d94eee5d08a3b17f91ab696086ad0e324eec42b8eeea78f001c7d58be4a77b2f5c3028b6e8d5b4b0427b84f3004212a42668403277a01849dd8063003a04b431788570d5a006416882df278e113c00e93cb279a1ae29e7cef31b064f249e153cd91b6208a9e5c0f70bdd4f2633d870f145633bc4479361a6c2303a9e3c2df045a0b442058437278e1dec1024d839b0631529e3c84d03a207ac3bb93c59de619ec3a58823114a237434c93c30e1e28ac5188cef14ea223c5d08bfd147631529e1cc05182a310c9e0c5f71b054efe5158a3119de29d4447883918a91ab600e812d0c5e1a743568fbea7774eec9dec189030218ba9ddc0191ab60b5c0e7539b8896112400c52c18952216c9cd885309e6132426288570112022c22b845308164b029dcd3af0b994ede0018be717162f7c9c88be2a583022400e874b0b9a4ebc96093b1276e1aac34d93b90eee4eca9dbc5cd276217ac3bb93b6a7730074110838701f20d3a9dbc74b0ef64ecc9dac8db1b994ece4268fe7270e360c0038bd90bf62f729d8d3a301aa07bc03252c19c864b042bd862ea75f053409653ad800e2f9a9ced38718aa4e7462b53ab98ae313c7688c489b2b0c0c6ca53a98dde1cd29d3cc090dde301a95cd2b917294e967688c06a7474c1c9d0c38106554e7e27985eaa7371db49cd539d916630e29cdc77727354dd69ba8c04a737216c0448403003a00842668061025a4de431753999de64e5e3878b27176a077c5cd4fab9f5620e29cacc4d187e2c8c629446f88e611bc4115387a72a4e1c6295395914e22b461b539398aa2e846288c5718862eec9c8c79f1c894a868f992a09b07313461f8c4718a646ec6c18b26a71f326c6424d3b9a7631329c6cc3d0f9e30ea9c5cc5526c74d8c6075389983a17ec61b5383a706315a9c3c8a918694e166268b27187d4e0e61c8c551742310c71f8bbb116639129c0c2111da14dde9bb8c14a6ff30c43428c169de73bcc61e86ef18754de63559378a6fb306c3428c34a6f7223c6c1870aa6f31a6c62c53778d0a30ba9bac645185d4dce1b79371860231e29b7cbeb26db18145b8536b8ca637342cd88db221e4a3c36e5369989218f4612536780c2018c203536583be0dac1274ced8e9a29c46768838a6c7180461c53618c0217dc61c8699183d4d7e20f842118cd4d76107935b8fa61cd2503c019140d3a3e46d8e8ea6b3)) (q (ReplayFast.packedGroup 6 0x73a9fec57b1ddd00c642b8030a76f2f5420c8bbca70b069c8f84c9b99364d869ce800699372f945ef8b8b045a2f9c5d28be117d20dcc64d52e787960eda8d6c5ef01623d3a63cc42318f1326e64d8cbaa2e70e6c1a54e3997fa2fb471c8bf09937326c8774ef59dea45ca6d5cc191866507c6b2422b869a0d2c01f822b21c500c64268030899b108c5e04403a6c23152018c85300fa12a43a584030cf600c434c84f70ec21dec26685e51d0230fc6268b9d18a62f3c6238dab164d3a062f28e811dab2c8c2f2cef318862fa462a8c1f18ae3b5471f8c4b17422f4c1848a2b04220d9c8848a3718ea179439b44cd9de61a6433d84a9276e13347408ad9163a2d745f28c3f189a2e746298c4718364e143cf87cf14563a146778a371946134c26a88931fea1e5487e83ab11c616a48844e81914e364e60e8a8f8bfe2e0a266c4a90d324edc33d84cd187e31346298c47164e1f3c6c944cda82a1a7c34d8699276e19ec26684c5151e236c8f881a900ca4b9c66b4a8f895211bc1aa8fad151e03e41a644cd8952505434f869b0d324edc33d84cd00c63a0446d91f1235a208c973c7cd1ca6222c1a58a9306aa4b9a8d6c48105ee438c1a64e8188de0d547d68e81013111be2378839283e504c5378a6d145a33bc59391ad11154ede9f18c548063214c201867b00fa12a43a584f30ec21dec018938ba73a2c8c9c1d3dd18a92c8ea0d8b231f2620e2018cef30c564e7433d84a9271613142e69383156e1aac35785ef01e600c401f910d04560d549db8be51b064ec400353b79de612a49db8af7107229bc5368a2d19de1c3c44581d113d6073c06a827500c94e0e9ce939328464e0a9c5c4a9099a4e2c55b939d0cf61aac35785ef01e600c401f910d033e0d540308ef3276e20e457b8a6f14da28b4677870f111607444f593fd07024ee2591ca6f14da28b4677942b1646223aa17cbe708462f42591d42908462c8aa13cc4318a2315c76a8c651dd5100e2019415284d100e201942711b650b627b86daa8572f9c6248c4f17a21f3c6374b2396462f7aa14d42917912c8e5918be2a8532f347bc8b16a84734249d880d3007d11b69cf8c588807214ca1394150e9612a4950939309ee1d843bd86dd1de6360c201936b08da3eb4a0f883914de28b4a09870f164e508c116541397be104c5f9536b8b9a034c50d941326d5100e266840300c218bc0bb81aaa84f4e7c55b542597ce508e2098bfaa8431f3c7564d83a5422f945fc84131b05507e5f1841317ed507605a85eca8372f945e784231b0550660ef8bb8a82f0bdc41154158ca637aa479cbe718a62e7c5e88bfb06ce1034479541381123bba788c40d17e504b6096886d1dd63c42a08cbe7186e2fec5dc91151705503e8928bae80fb216c03e42d785ae0b4415a540d981218145bf540b97920d745d84dab9b563b7a9b8cc4517364dc45e65409a81230dc62988b917f55026a048bf9116e30d2a04c8b3116a2fc2a03c18521c5295e52b8bd8a80b2f944788bb6a8070d9c63c50879742421c5dd54018cb201929fccc0927f2303a9ffc7cd0e914ff606c8330a7f346ec603415b82b2056c19844578112115a9ebc383065d4f065ec80e716dd01f63b6807c88e711c423986e2a75f18142fb8b74a6f34f5c605407d90ae01f299bc185030202dc040510787960f145d348f397ce2f446248c53220e2e7a096cbdf12d22fca03ec12d0c5601f246ec2df266d01f63bb807c900b201461b88b117f5201645588a917e101f603e812d09e617ac3298ab688af022c22b407d909a01f235cc2fb275d01f60968deb09ee13cc254885300fa062435c801b0eee4de235cc77705a20b7c0458189100a1ae43668822900b0b4416d82df0cf6102c3a586990e924e746c1846f0ef6208c46e84371f2501f6254812d080613cc27b8deb11e61ddc2f588530c624d54010801f08161d2c3b0877b27f21f343fd88050112114c22b93c1273a1b8c238807ca783360c9e08e3f111a2a4c69f8cbb06aa01f29fcc0210b06006c0bd93f9114a1b8c9ce53f9830a102c6c193c11c7e4fe421c93d10f3e30249fdc5f718314fe671f840b089e48641aa8cbb14de29b468e8cef10da32ac788879f271923ce3bb88f2a7833bcc4348a8514fe28bc6778ed50e164e3444648f389e617ac4799355981a30742fb8c5291e704b42a982df09e60b6c3a482d105ae17ac25484f710a6102c3a5877b104623cc4528d830c624e4c9e088dd08da074432c8065056a4d545428a7f145e34fc6778cbb142232ac1bc938d164e2e6a096c85702594fde9098330a7eb0d8c41c53f397920da45bd53f19cce46ea8cfd1a3233d4fbe2e680b10bdd4fb68dd8be106060f2c8938b46a7d7313c5e88c491dbe2e7a90dcbe124362e2a828cbc320a22e429f4d30706614f667d68838825b1db409653d3981e4f3e2fb8c1ea767033c05b537b97b217fc5b7528586060efc1d9513d8dde3ed48dd4ea3800e2fa2670cce1156928465fb91bb17e904b642d812c8d5b1f3c449412d909a04b2116d13d174904b675188530d5a04b446d822d08ae0b7c16884f7104527ae9428bb2845b04b475188530d5a08b420584a90e9610dc89493b30cf61a6c503801b002e28444f5894f13ee229c374879f26f54ece75193b5025931761c08a82825b214c09686ad045a4ecc22b8c5d0d5a) (ReplayFast.packedGroup 6 0x2ed45cd9065272e0f540ef86310952323419148898c161d2c3b6888927b229d451e8a6f1a3a524c20589b722e738bc10391728b8b1d2c3b693d914da33bc537898f1a3a28b47d685c5136e1f3c9b88ead220e2fcc5c68d9d174d4dc63b6874b27b229bc68e8fad145a263c2e2949310b6504c11692368b8b3bcc61e8bf7176a2e6c6049065272e0f540ef85c5064526de5d98bf518760f5470f48ef90d221b477587a516a226dc5d84889a7b229b46778a75147a29bc5228d1d145a524c77993d126e23c14a53949f27d64e5c59d923711121e7c7178e3b1dd6386c248853d053606d465487950ad223bc13750f38f9e2a1453f8e6519de43cc9d454dba66a0d329dcd2fd27724ebaa6ccbe10f9e2f8aa6bc37906f62da2a6acbd71d5a2faaa3bd4771749534e5248a9491bf237c4f34c8f931e34745a38cbd0f3a323aa68c3cb06060ec281ec3732079071e10781c6a8eb1a5444953ed97ca2e746268c47179e0c2476f8211084628fc4d0947506713eae0cb897898f33eac5378a7514da34fc68e8a3d19de486c63c8bb517662e8c76f8b8698f331e45cc94d1188931e663c87cf27da31bc0178b88a9a300bc9f654cf948a1e4aa5cd4b918a9533617b82e0a99739a48f354c98fde208aa63c7ef114552ee2c68822a6e33eb4a5d94a726e153161088edf0602324c8b15371a6e22ed26dacdb51119530ea0086de88ff1b6c23f86dc929f005c4a754018caa500240cc43110315296486897f05d9526e32985ca926b074c182820b1269524e7d693d914da34fc6779492a92f335c0325493942222344f5949323762d5458a8ad105323122a49cb5916322b5414c8c4ea6e731245cf8c5317f62f449b98bb888130abc204544f988e38ec626407da97a3012018c777006201f49cf8f46a7bf2fe41ea8bb6a78b17e45b753ab9e0a427a9c9c8070dc54e2e36c8488a17f2e3c1088bc0a0cb31445da8e7717ed00c642d84bb00613dce37787369dab1e7c5f94e81808600fc2f84d8385f64b9415a407d8c5601f264dcc0d164742ac61b4b07a92e30ca50dca1b162e2ed250dcb1720ca2e6a40cc2f7091117964028c57187222dc5fe407d8eee01f2236c88b0f9e52c203ed49b00fa11b400f84a31436513a236c4bb08d9100e17e8387090501f6426885b0cf6526c00f807d09521d2c201885310ae4e74950869b0d321a7c00d82f7097a13dc25d87610ef64f347298b0706a6179474090be88df1a647a3440390ae214c42d867b293612a43a584bd080612ec3b0877b193620649c98d8308de51a4a49835515262a445178d3f1a3a4f1476b949090331d2c254885310ae12f43b0877b193612ec25c802100fa4c1c62c86af10322c8c62e81511ee52c8e33d938a8807526c42d885310ae12f433d801f00fa12a43a5869b0d321a7c00d84f709761d843bd84032726524c6c1846f28d2529476a835515262a441a58a2f1a7e347410393df2755100e34f86990d3619ec46d82f71046394c07c83531646100a788cf1117bd206633d874b298620643b0877b19360e049c554c391b61a6c24482f7003551a6a34888aa98352fc62a8bf9116230d2a5fd4bf115e22b45f854bf987222e45fe54bd9752077c5c754bb907229b46778edb111e1f3ca4f54b9979e10645fc54b797e636b45e454b583be2e72a59c5730b02208aa58cbf71b5a2f32a57cc190bf22dfaa52d3d914de28b477994a5292627ac38781df295b2e643e78b9aa82f1fc44639416a957303ca54c6051709529e5e6841917ed52967d68edaa94709e40e754a1914e19ec76d5419a8322e7aa4fcbf508322f2aa4eca450f29526e42d8030a7a32f245f9841927a152665f9879f17ed525e3228c08a92b2c9c6328e1aa90f314c5cf8c4917f61f3ca435493987e2e5c5f9938d290d52466268bf714762e6aa47cc07171e2fac60491cb17815236603948b8bee305aa44cc050bee305213ec27d0031521e1bc8eda80631ddc018548584620d2a9c9c8572725520e61d8b9917ea29ec5d950639e16418c4b4548197ea10345e55441980e510462440318eda00c2901d20312d151fe2f584cf1c7551f64b48db31d5951ee436910717d22e9473b8bd49e170844785547990da441c5ee8ba51e1a2f52a2ad10728aa2e92a3bcead174d51d61b28b80a8e7039c7f754719dbe399c6374c7997c62e6c63c8bcca17f2f946268b9d188e302c5e78c1b06123b7c377859d217d51be6188bdd28422fc2a36cbe3189e30cc5fb8b9b1dc62dfaa35cc070c0230c2a34c88f283e1f3ca2f546781720cc2a32ca931a7e4f52a31cbed0bee2faa84fd09f17d151865f38bdd0c8a2f5aa2fcbe108262fd2a2ec41917a94df69be8c54a14342846074e398da6122252bce391d5a2f9c52b8bdc98f30c241b38c78a8b700fc020802ca8b32eec1b78bfc944f289c4de8a8d140d4ebe1c1832aa6f305ac08d4f47a6f24ebc7a35457876e0ecc1618270a8ab0f545ea54538fc6228aa28cbd917862fb42069050a89f13dc36e51df82ae477aa26ce691351512e99781e2a88b51145e0544986122f3aa23c0b1007d51162068beaa8870e6454154418c8a30c2a1fcbab0bfe2daaa1ec35d06ea2db2a1dcbdf18de2f22a1ccbe116262f2aa1bc1e9039d50d60958080a86731945a3543183ea0caaa11c6990bd511be2378d82a8372d1c5d75415850e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e7c62387cf29ea2fe228acc47189a1f3c5ae8ad90a2a222c733944e9553302c3b68c3f18a631343cf8b9d188e1d2ca7b8bf910b62f945548bb728661622554cad9163a2d746238c4d15522f3c1c089b7213b28e45488e2f213a46ea554c79f0dce3b7c51c8a2d1a3a468459383a51dd612b43268aa8a9ef1db461f8c53189a1e7c62387cf29eb494c42d8be4a9e746c436454f1950a0a64477c41b11dd53be3ec84d50e6553b61c0834aa9d7081c1a554e9886210cc4a754e7888611044a7419598ce02540ca86c8a9cb3a6c632925ca9c703542e654e190b22f82a6fc60716f9525ea4b8bf0a9bb2f74a61c60716dd525e3038b70a92702440498462a0d341a461b54898b2e1562a43c1d504a54fee8648fdea7b33e44a4b536ba12a32ac15e82c70499461e8c386e08a431edc0188520a4bb1eac1eb886aa4af17ac115c38109c6137c99a8ad30455491e343868918ce32048dac64907b221b28bdc20f0fb629c283ac5410e15401e2cd88db200e419e3dc8cd6a00f01940d494c28a431edc29086550ab13afe53c88f914de34741ec925d10d935f668e8a2d0f5245ec9654c8d807600e439b4c798c0a2daa005c85700152cae1749246885b0f7492b400b8eda3bcc0058c3d281a2cac5cd874b08592cae5378a2d13762dfca4d8607186526ee3a584a91cf200c24d9c2a5165523be92c91b4885b10b441c45e18ca6323440b442d86fa2dfa1d2c4af0f521c2a005c3a50eda1d2c0058b99187610b42f089b311dd17863a58a6f0bc126ce5688b1516aa0c545168d1d246e2c9c7758e1b03ba14f40a389b3152634fc2f049b391da26cc480888b111e1f548c28fdf083a0f7a216cc3b1de61d2c30585e114de10b4477c84d1891178641c837d16f910b63cf867b15a22c545aa8a2d1a3a291491b8b271dd6386c14d81d50c6214f40a3890900ae24044bb89e3047e32a43cb87d7230a09bc34483c518624ed45fa423f8aca45d2005c3a50eda1d2c30587cf001608fc5558b2d085a222c5498e651c7614544268b9e8a2b222c5488a451a3a2a4c5178e9f246e2c9c70d8ca90a7a0a6c0a38563200e45d2216c84d0cf62cb45558b9f085a20e41aa89b7147238ec26785db0bd62e42216ca6f14ea29b45168d1d147a33bc91b8b271dd6386c71d8b3b23760a6c29e8147203d08fe77988ef109a0d9c1aa823f085a2cd463c8b60847f0df43e7888b1da22a4c11f8a2f1d7d10b61b383790f9e3bcc305851514722a4471d91bb20ce28ac5188ca3085914561be860b145a34746be8b83164e3a6c7758e1b0a7a1afc2df814721c910b62b485db085a0b0c64e9075092e135c28a89df13ad10b62b4803b02e601e448889bb13b210b42f084d712fa125c1d58798a0cf0df4717823f1d7f48dc5c14c7998f226de5168d1d1dad23be42688ee927f213c59c48ef907229b467791bb14ea28f471d8a6f145a35f468e87cf19da082c108820f1db60c54477845926d605cc2b48a450422083c01c8079122226ec4ec842d0bc23afc4f348ef8c1626dc0b98569148a347401c8e7f122225c44ec85e113ce24fc477805504de419a2f0c5690bc24e5e24c84d6a6d72cd45b083811dad3afe18883ab15c6125c64e49b7967a3ab442d8b38927f0e741cf8e1b284923be4ef897111dd002e426876d172e1f3c1d28ef30e96182c620800b127e32ec76d8a750cf628f44db93770b36194c36e8c8da6d6172a005c00b127f0df45bd400b980a31045888b51159a1f3c7798cbb1db629d45368a3d19de38ec9ae8ff5237615a40b9891113b2002c7b08c8c8017301400585f709ad0fa61f4888082ef05dc0a581aa874b21341d248ef927e002c28a87930f321e8c8a245c5a28a1e621d2c76d0e96171422c83a516422d846248c41189e2e7c9868bb906e620e476d8ced14ea29b41078211147a33bc75f8e3a874b171422c876d0e960e944778c3d176a2e6c1b98cbb14de263c557885b17c54e464e984b0a247236c4eec6531b9926de76d93090e6523be77988ef136e0cd42d88ef30c161f3c891879f13ba28e454893711c76222c2ed8b911c8a2eaa4eeca2d1a3a29149cb92371afa3bac70d8ca90a7a0a6c0a38169139a274c4ee805700d645d29b8c7cf14722a4471d888b2613133c7a951238f9e2d445888b9717620dcc65d8edb14ea29b451e8cef1c764d7475fd1bb0ad205cc01789b8874b3bcc1d28b59163230f46228bb5173630241b98e4503be32ec3ce8a7511ea28f48ec860118664fec30585d522461f3475f512391b6166c34c8cd728021b6a75fccbb14da33bc53a8a3d1db61ccc655856902e632363008d96874b3bcc1d288ef97322ecc9c88c3a874b26dc19a8ef30f9e216c63c8a2d1a3a291447783a5291131e651c8a6f152238bc41c91bb040e0d5475f48ef8f9e3bcc5168d1d148a23bc1d2c79f272e48dc7758e1b0f2a52f411683a50b722982477cbb111de2f7c46d859b0d32448c36d48ef8f9e2b345cb8bb1185e4dd4984837314ea29b476d8a3d19de1a249ae88ef237526de42d8c789113077c91b45c58eda3bcc3a5860b29264f645378a75145a291451e85c516c231246208c4f284a2fec5cf9487261a2ee47178e3b28320e7420d86731c8a15a473f870f0f4225c44ef8491228a145464e45c58e961db49ec8a6f131e34745168fad1de617144448c3d17ee) (ReplayFast.packedGroup 6 0x3b14abd85e52b12553c4bd85e50c8a51e454588f906aa17b406e8cbf174e2e9469b8b6aab130d541c283912b0e418c5f48bdf17aa2ef45c58e5f10ae5362831c6452b122ff45e9906317415626322908d12d22a145458e6911f234dc5b68f0b16d1561e7718bd6ab0b262c14c5583853239a4710558186da0324150c2a1053155fe1ab90a4aafb16745468fc51521553e42b954eaaf75534abcc8d7107955de3a792369d8b55344214cbf8c1655dc9c7957706aa1794003838b2ad21b9c65f8c5717fa2f4c84f8ec4aaef1794abb8bd6a93717945f08c49189630c45fa945f16fa14548d38edc997f17947828cbf17062fec7d08bb8997f3c1477a947b220e2a1453f8a8b1322262c67789a511f2168c8dd916b111a0ec41d9912529361f6c899907d197d55de6068c0f16e62fac5d4947b234e3b02771cc0d181e51145c78b7317d654946a08ee2aaeb0d8476e55738bea2f0a8e5cc2f18722e545f88c3323962f1aab8c5570a9e209aab7d54d107955b65f5956ba11a2fc2ab4cbf317be2ec46218c05185e2dec2098fa0aacf22c4001556585620caa533ca6723cd41e61819078aac729fc438556197ce303462b8c3717062fec5dc94251f4150eea1d8c42aabf511c541555d85520aac198555b87222102aacc8a9000d555e6a08f0aaaab39ac19f55538bd63072aa8c9b714722a4471791bb040e102c817554f981a2fac5eb8c09180a303caa3879f24a722ac929554d8eee5002917cbd718122f046028b8f17521e7c91744cd899a2f5aaa5c9eb177555269c68c42aa8f30243e78c0eaa8b0aa41578488aa872f9c4598bdcaa8330c44598c48966f0c2459b553f81ce0d9419e553d93520ecaa9dc43d087e253a8a7c645229d4d2618483c5249210349a4507fa0fe306aa9cc1fb0e4554de5da8e0f17ed54d62bd8528aa6731145fb8bcd1e162e6aa98c3fb2a51423e22e845f057205848474cbf997e046aa97c60316d941d629e9074aa5b2ec43738bb2aa570b5c226552983ea4eba753cea714e15486a908c46aa4f1fc421e88a2aa4b2f5c85f8fa7178141468288b9106ce2f0aa91c5550b9548be18483cb245d54867858bceaa3f0c244f3551d8fe2438aa8dc373155d54663d18a62866f1cdc19b8988960f2c1c62755178112022c3f7844d11454abe096946126ea2c1c3cf924917d64abc5f85515972e2fcc7858bc8aa1b06a437054e9a3be1732a6fd10710d5526e65e940ea89f2fc44b48bdca803214c005416382c6068271ece3d23754fb65be8605180d4f669ec8b730c022de29ecc6070c0a300a9ddcba506ea2dba9c1c2d5039a08e29a7cfc51fd54bae5fa836f1765495ea6f8c30a45b2a84602512386ba385a83dc15102a60cb2714cb6f16e225a45c1446f814a0332005c00b08de31549ee869927c5363e7148e0488df002c9c18d8f224611ba803d047269e23826c7c00b181e52a462a4521899e35aa237c84d08de2a140058c5725422ff43b6885b17d2492442b8e3e88df4a843b6800b1886315469f877b2775002e426800a85c3062483d400b8eda543461f800b114a4e749508c5308de363c34f869b129e1a641de8c470ef6166c5ce8521189a1e7c1708be517023d1c803922d176d401e98384c52935141e181898885c31f3c17b86e70e960f9497283e329d250045db8589145628dc6518e2f0f261e54103850704ce0b843fe80310ab114862cd869f0d36253c29087e724c64f6432c91f09b1f11bca86800b25424e743b68c3f114a363a7e3cca30f25363e6298c470e961dec4ee8b9d1816401c626879f24ae0ef41f18bb703be16245c08a3501920dc46c7446f80164a849ce876d2a1a30fc452846f1f8e1a7c34d894f05ee194c6298c470e961dec2cd8b9d0dca2e049318c4d0f3e216c5f2944f27da0e0421b8484a4c70bdc3f392629f8f002c9ce846f114a2772237c00b273a11bca86800b25424e74452876d1f8e30fc42d874b0ef6495e7a38be5173a166c6298c4d0f3e311c37181a71702513c92b93ec9f8f5434605800b25424e743b68c3f188e1b9c452852125d61a6434d869f1836253c2ce82f70fce498c3bd848d091254445ce8355081610dc5f28bcf06123f1a975c00b273a543495088a5200f148480387e50fce4bac4a7550d909a543400588a7114a4e744ee86991b25544e6518a2a87ef1f141fb8880941b006c5065511a5ca10c4244550d909a543280aca2d131e40544f3550f803a0362a86c00b114e23946064dcf8816104c2118bf91b9e2f3aa2dc38700f62b4ca2d550b877e0dbc22e550997b20c0c5d5550797ba0c0c5d75505969a365a6e7ccfb070e373aa81c88b0f9e2dfaa80c14116b553fe0ec9456a7f7422c9fd54fd85fa0e3446d9307090914862cc852080171dec00554fb8ce6319483054f986962f3aa7bc6470f5221a2a7aca71058e22329cfc3eb2861422e3d5908a9ccf0dd45bf4aa9a3460862407d0611201178646d8d028a2b2f844b48bf486670564199400b909a399c407800b0eda30fc623874b0c16314c42d8be510ae145433d8aa913ba4df4003939f0bc1513e5db83cb245905960b286c8832b27bc0ca4e67909a399aa19c5c3063d399e018800b0eda30fc623874b0c16314c42b85150cf62aa4733885b17ca178489193608bc319ec626874b0bc24df42e586311dd634749b84e67989a)) (q (ReplayFast.packedGroup 6 0x3eda12ed11716e9002ead7825d1816311c5f284ef0d3e1a6c34e894f0016168426a86e70dde30fc62688db05ee1ecc3f3881e89ab1a7400583031836311c83f8a47150a213434e8c550d3e1a6c4a7867b18a60f2c2ce8fc5060626244c68a9114720adc58e8b5d15b2236c17b859b1e7a209c3e687e70f3a224c62688710f2a108c325864d04d209b44848fdf12c21354a7785c10e720c8412082188b430974ad784ef0d3a2f946058c1b0b3a311c33d85a10dce1bc4379884d18aa2fe420983bf06062c745ae8ad918a64a849129203151a15043268a931522264468e89a72202569a2d0cc5517f23f145488a8d109a4a82277cc5904bb56bc7df869f0d3613bc12e8be1137a1b9c3778bdf14522f8a12ec69d0d361a7c12e85a1109a0c543778a2710ae52ba12ec84d10561a7434d869f0d7a19ec3058cbf04ba2b445aa89f118962fd462482b728be480c91288ab111e192c3268a911a3a269c88094d1121225dc060425d8c1619ec35e869d197e1a6c34f86ef0dce0c54503922f04ba1e743d98c4f244a2fda12ec8d50eee211c2cd8dcb104e1c7c00c82a904ba07f2917c6e718822fcc5a88b11159a56545bd50b9a172458a503ca0718863144514c7b31b9516866039593182d13be2778bd9278a2f5a277c84d2b5e3efc34f869b0d3a19ec2d087770b363d2c02484ee944f28a46068bff144e301436088572b39289e37d82f711b21ddc79e88471e961f9c1c4922e8b430c0c35e860b197e289c5a28c1f15822c145f68c1d2406104c1df88ab0c9619345468a93152226444c58d1d134e168c2d085bb22020ec41908905036e239a513c59d144e55ec5fd8c5708263f14548889310ae4c32abdc59d06060f2c4c4898d2afa22acabd557d97fa380c5c24a278b3a0c0c18a957d1312279c53f8a9129be289c3ce8dcb91aa1ddc2cd8dca997f0c0c5f58b41157a303c60683bf1156480c2099225151a15045488d1d134e32fa514c017003628a2ad8c36d16d928a600c8a28aafb2fec60e957d18ad56be4618f46ab5b29244be55ab898e0192ad3c901120a23844ab80c3063a0c841b581e4ab0310449424d758b2e35d2a82c3d52b0123be45588ee94af201452b4c878602321a6bec8a71af94f2635793c8a6171af498552ad8eda4ab292ec8ab24b9348e1f68d229fe315b47f854f1915653c29fdc8a927f5491e458924694af220c52b50b9807242e2978c8b725e11b0e45986c2a3ef024c8fb4a6786ae299a9cac8a927294ad645492b4805f220c01754e5961a5412a52c093294953161b594c4a8fb22aca725265915651f2901c8ab240548964559224a4c722ac9324b3b8e9a2cea36ac6d524c545ee3a7917a9b07018c6c1533989c64ce29aec6ef26b949d646d9274a59b1d849664b6386062d8a710c3011c4124d637989348d731f1435c52e786064b9a84cc23121314eae1ce93aaab331164acc43f791a20fdaa93c8c72a4d498621b9260847f14d411f462d862a18b28f1c3811bb545d629a91748947128c8f1405985660162ad1c09101261192ab7c7d3042e4ea2a15c6851ebd11861758460a20f0284a2b505388263ab48299284918721344614fa1975e2e9c4588bba9e0b0c74283898c91875534661954d2af2230a762cc031152303a461cec52ade229488383851186553445f88571e0a2f9c5fd8c57285639acad54f05aa9a230cac88ec52ade215c45f85ed01ba22948838391070a0d547828fa11d893c16ac38f0517aa2fa45f18bbd17161064108955523753c16ac18f052b4630ccad38e6b28dd568e32291a72b453c167828bbf142239ac7f751a792d2469c69b5587ab0e300aac1cbfd18722e1484f8bd31742555c76e5107aa9a20f445288bf10ae558476295911f4217b406e954d107a2294883838b12f6499e933800317ae56b45ee51079dea25ecac195ad17ba441c5bc55ad8c8a180cad18b6eab072f5c55e8b4116022fac5d48bc1099a560a4bdc97b181d56ae624959b2b532f447858b9eab4f30c4acd95a5978e3c2c5ca55a396e22dfc3e7947c92f725ec61c55a191b2211a713c5a91c4d483e0f9920eab3f154c38e559dab3a303a643c0c906b6321aacecef5180e2af45a08b0117522f042668c092a8e2dcc1e5899706b6266c734898f134e29845498ce9197a53442d38893036e09ac349869518d1566e0fc8391241d5646ac88fbeab2b104caca5599a25e0d845b5558b8552209a883d10715922c345a68bf1175e562c61c4d6598062ffc5f58c0f17522dcc2098ec11ffa3592acbd44517822fac5b9836118062ffc5f58bc116e63b746a08e22ab070c241ab9582ab2b0f1418195809c470c241b08e22ab2717e45be48c39186564646a956eab1f2354423558d8dce266c4cf8e6913ce28f454985a70b5253bc6b58f291921562e2099580a25f0d5c1ad8b70997f440489783b29187214c65f483f918620faac4ca8b11f2445aabacbeb288a55d45e0557b8bf22dc2aa7c60316f5418e18491491e153b8e1aa83850722418c7714cbfaaf617947628fa1197e30dc5648b0d169a300c5ee8c3917e2104c1e2954f175e541cac08b78aa9f0e141c8885723953e861aa9441293532fe7df8ec52af6179465f8be7181a310462b8bfb284a553c5dc8fa11705553e3738be7070a0e445e88b9f0e9e3c2c108899f147a3acc39b4cbf9f7e) (ReplayFast.packedGroup 6 0x5a2e0fd8064ad1308a466751d1932227f41b68c0f16be380c0648bd3105a0c0c1918be903a2216c616860318724c045d081df18861dc48e88c570c7a171c2548720ad0f124426b568594ca30ac61b863318195a0e47083d312015a0681f83050f5a59fe37b89e6acfb040422f567b9e8a2442150c3d5054140de2679036acf3004426285d2acef2f4c5f4934917f959d65e18bd926922fb2b39d5a90a513eae22e845f05ce3eaab38c439194159be27084bd09fd59b603287c71e6959ae235832cacd3138c35885eaaccf137427e56658b3e16746085663918e340a207c2e7081e41dab30c375060e02f418f565f945a48dc0ec86731a3a1ba47758e1b20ea0c5c1ee89e72cbb24147a290e48aeb15d42c086e29a9b132456b4c87919a463446148cd87160e4c466885b213e2ff41c88bbb17a6303c5c28be9077e321c6a68c1e919b23346164d4d97762f4c1808bfd170a303c42d8be9077e380c4c68c751c4203746a6897a919b33dc1c58bd307260d5441e8bbb0602303c5c280c917fa22948278c39119a315c1ea863d1205596e196921501aa0ac40325659963636cca3d519387aa106473b829923262a2ab2bc8b707aa116418a8ceb28f6214c5ed565586da106475496539cd20a62b28cbdb168e2eb2b27cbe516c62edab26c4cf040e1ce2b25c26f0f2d59268978338ac8f0d845c05645855a0acc244564383f61c7ab20d143166158fe3ae91429e73058409a8f38ac7b1e943d3890493ef006c00b801913ed58ee5c6837d16e158e63c483b0ac6f07cc38f4dbd9b7a0ce2b1ac991168558ceac48968ac631f04410562f8eae1cfab16c223232d3a0600b8e80ac57046c0db83b6a8a7231ca29562982360eda152c2a505094d2e114934aac4f2f8c2068bcc9e233c445e45625980e2fac5e08c050e9a4fd2b11d0211765588665781f700c9587e1e08c80ac3b1d64ad8561b890a122c97293070566054c20356198c8a51e2acbcbd72b2e3032b0bc3bf1b39579eaf38c36abeb57d45ee56158a0e29b2af6c7692bd9584e61788b3188158468ed8488ac1f4b6441c52cf84524b3ab06c2f10ef6087c0f4825eac172cc487c8b2c89e7356cae584f30e91320e5ee8b6f19062f52b04cc4121de2e7a961c0592585581e6208d6d18914a0ea1e928316d558160f98722996305a46589174ac07313c3748c40894f138425356018ed2097aaffc2cd0505389e71389e6a6f34de41db55fd859a2082991d32317e944b68968cbcabf707c438f55f99dde172aafbcc41177239145cf55f5978e3c245f8541ba8362f72af9cc4d187e1e7c62955f197da57be2fe8b70abdb089c3a155eb917e3f4262dc28918b557a61b58b68ab6b0f54ada55e798262f1c5ee8b791c463dae1e28f6b1335578e77a8a851516264447c95e3281d579619d8d412681520ea418be0abc70f5418d52018fea4802799d04d1e6557863b392fe9e2f3c5c54155df91ae3392aeece691c2d37de6fb80189d4b3a9444555db8f3a41b2aeccbfb08322f42aebcbb90d6a2feaaeac57d0b021cfaae9c2d3059e1d02ae8c2d505b21d02ae7cc1f17762f4c4cb8b84ab9b23642818f9f0091572ead88d5b19421d02a69c79329a62232020c04100861d12ae4cb5f16f13a0600d80191d0156c63a28e530e7d56a62bd85770e7d5646acc95b0918756a4ac8869910b6230aae3c5930dc556ee8ca95bb08a957163778794ab873df46c255c183521b92adfc88f1b6621aa76acf79294e106476a42038562080aadec0e716e13bb64558eecab770b4441242ef85de5442adcc98d16852d7e1808b5eab6f46c422f55b586020d5c48155a990a6297450355a587263752acec0c9064152be17b8437295d551eaa38c06a937235c6ac544195aa2c645ac897896472b345888b5112f1281e42d88c30cf6281c426944129362c8aac3c2111719433e62b95051dc739ac58d4b238eee433c42183552b0e2c8c7719583ab062fa2771d0cf06aa561c59185e516362a4c7348ee317ba56945f84ee39dc64e3aa82cbe72b522feaa4dcd11140d51065039267870a3a52867cbf517322df4a2083772935281e42d88c30cf6281c42685e512f65584a828b1b15222a6468e88f928f61914ace4a0790b6230c33d8a0710ae39ec2f29301275a4abcada897a940f216c503884d10ae27c49d6897b24ce433aadaca7f19de433c7af8c091866180c5bf55b3904e207416982fea6eb1e7c5da50e381ea438a855d0ab18192c1e436886b160e1e7c9ba55af98ca1c42236c46d293e223aad3d08d17d554166018ac9161a2d345f88c37178e2de45d7841906025412a2ec33b1fde5172acec4cd17d62dcc5d4911517ad566e5f58b7306c22f0206dc15901b53d261c58f48ab272fd47688bf6a7931aac35780192791429e22090a6a7e34fc471d5585988a397c5cd557b86ae0d7c5c34e1786ae385a9c0cbf5171a4e045fb555183ee1c7aa57c48b090a054c0d64e6d9cda2232481c90310d9491e20c8f851b5a319c9238c811516066c1ec89c49f6f315c9868fb6a78b1d3caa8522f861a239a85cc5e511153ede6248bfb1882315c5cf8e5f17a1372e2cb8826997f1efc79a4c5980be07ec6574a298ee6566a513c72300621c7a503c84d0bc927c61c58dd4937b0c041ab90b90d3b0c0420c83572b0916867c893cc89df0e1457444d58612))) (q (q (ReplayFast.packedGroup 6 0x3bf45c285fd198219ec1208c6b183d33061208a7d2412424c078875f19a63a446608efd17fa310c60f819d1fc6288468e89691dd65a3a7f1c6c90b0a39d2748c2410ebe17f468a8b849983090477e8b84848329f484980f10ebe334c12093ef19823a447f153ef86aa1c9c33d86810d0a31ac8388c1116ea469c42d8bd89d23090453e838519823a445b693b38bfa2f0a748c88314fa0e14660824106aa424c3af8cd31d223bac9d98a931cd2565c3f08741040e4fbc84f8fc0a7df2164acb53b396362164a584e9194fe33bc6d695f0998329f41c8838510be220c6609209198a39d463584e719b647f42c881871d224fba120ca7d070a424c66280f10ebe334c5f88c2f178e09049d98c6b14fe19ec6778dacab2f30642fe8b7eaa6b1a0490154e584d60ec29dbc3c32c3d49c662b8681185535766ae8daca3372fc45e38b791c462f72849c75f1b12424a7bbcf7718ad3c5e6098c1d0c6e3042058ca8301623c5a849c75f19ee1d7c68a86312126466ca9a9271170653949db557599de3a5a9dbc5fd183949c631890932a6a18dcaba95970c62424ca9a95750ebe334c662919b01e2172c25d84c510ae59cc42d909f1fc64edc087862f0cf6579c2fe85e5170a2dc49388b6eabcf179460f8bed17b249c61e29270a76f3f8c84f85e5276e57d4af395eeabeb30643cf9674abcf1afc9388867078a59d4ad3c5fd16dd565e60885fd16ed55d631894e5212554d63af80f1048253962e680d323f94ede71f9676a4e3223cadf8a990f3e23e4a3650ab883256fa250c4a122b9424e6628e2910a62124b424e29a33633069388cc11c5242ac827875f19a6569c662968501e2424c5b68b7b16ee1a0413292030f3e2dbc9c7c85916fd424e07890930c062f02849c75f0c06301460082650f3e302427390569c5333043af8cd3198a1794078927110b64edc42b9093150a38a409694e2a12742ac2f294e5271e17948498bfd17a658cc5c250938bca539473485d5211a427c2f28afb078a25a4b4e91a71bf629fc1848fef15d62ca467789a5240605c469c9092a9cb2fac5b98c0f2b36469c5eb53b78ebe334c42d8cc1198a1794078946129ca19149db8beb13820f1468e8b0790ae2c1aa72d0ab1981538e3018c0ca76f1914aba8b7299831d7c6698cc50bca03c493885d515922c345a68bf118722e545bc8bc7180630bc61b836108324edc305885b17ba0c241e294e30c9633044d489c315260ecc5958b1b1a7205b47d54cc1978e2de45f883611cd257d41038cc0a9c72f1c1848bf106c24ecc9019265150a15b473480331f0e53929dbc75f19a633145f88bc7083230dc0788c2f2d0a4ecc53f8cef111a1f3485853b3a89e3bac9d5c859186549c66628fbea14342844298eb19d6259945ff509fa13e4eac9db515b97be2fa45f38be31c3644465ea88ab17cd3de67bc8bd09f833e9c9e0833e9c7f38fc62b4fb9984630ac3cf8c269e7f2bb4608415b8b3256ca07dcbc508322fba078cd5711aa03c40f9906d0ebe32bc3ff910302b6538c7df40f18ebe3624078875f01f53ac6b328f3e81f712f42708eb101f53cd65fd863d17d537a69d58fa681e31d7c078883c9197574c6f440fba2b658ba078c8d5117e232c45280f10ebe01045148c5919a603ec0438f3500c2047c9d980dd030a061c07782330e821f343f087ff2a6a0a146bc934d2b2e2174af38a7d1bde0d54318969d24e2295c5498e691fde3f0279ac75f18b23cd207dc75f008231647dc911101f63cd66c28f3500c944463a092d10fda005a7dcd62f0fd6587207dc75f0082033c03088bf119603c4514873d1f720e1411980fb0116574405b8125024e149c42e87b30f3503c63af80411b8e03c4888969a90df0f14437527198ae2ff478a8c39170a427c938569d978e2efc5e98bd116da469c5de534d87da0eea888ca29010e4d3488140f18ebe01043a087450fda4ca407893b31b0a44429d9c11f276544463af911114f94d36078873d04664d340c48d2eabcf20f446a87ff04821c742648fbe848320f446a919b186e36245e3884316f2304c0738d1518720e3c5f8841919ee2e545a68b0d15920d544528c2f2bce1f343f08241111a30cc5498a910f3e1ba47348d1d1b6a534c96d8c8b24ba386c0a3853d09260c3463e55e7907a23548cd8843071e2fc46c48d1506aa22945e38b791826039c61c84190e82081c19f8e69152636b47d48c2f186e215c42d8c330f3e579a120c7cd0fc222346198a930f3e1ba45178e69162e1c44120833ea22341b46e381f3064e0104888969b89ce56c2888c0f1222217b2b2cc6a30db54216180908498ff089463f55dd90d221b429c813925ad408e6d684192bba2a4a689cef5204619ec2f680dd2cb251ec31885cd1f3202e468996992d2f2f1c3408bc49a275a54689969aacb32a14b4b8a8aa047408c05c85cd0c625962a08cc57186e2e0c5e88bb917f62f9cb4c8ec0a0473bd4a0889c32d3226445d18bbf20462ef2a08cb1b15262644b4d942528215a6e77a940f063a0f541e58bd4ad3326fc67789c31cd22c6c815945cad2f39a447c9694a10b0efc8428e10ad275a4c5e356959dea5a52797cf2f276e2232b4ace1728ba5a4e5d18b6d177e3b045de4e17975e2fc45e384191c2d50c6a188064ad231de4465883cad1f2fa442c8c50ad1b2f4c62582111bf1) (ReplayFast.packedGroup 6 0x300ab5cd1ef15995ade11181ce9bb710cc00b40d99bb62344a2683f5071a0cb406c907b1a05376e1c68ddb019e352ab58cb8506d22f4ab57c76305fa097ab53d335265551367f394318aaa155c2e54fe7871a3e6c98394309e773cec3f090b11fcd15163f080630f6e20842a296a69e771d8c3f096af18aa3cecb58944d0f6e1664410544d98aa3cecb528bd311b62ff41b187630fc251343dc96b7254e303c2fb90b1183d5adeb528bd311b62ff41b18763157e3a24a268f9110261f84b5b8dd89ed73dac6f456b7834a088c36e910b27c5513646788db10ae2afc10387e10e7e315c5fe8bd3253621643cd8be9213e099c18483c51bd251341d856b191b65ac2b5ac5ff183d5a9e42c96a70f355ac63f087630e820b8cb5296b0ad6718f46074f3b8fc21d8c3a096a51e760bf4b578c5505c65ac65e98bfd06c6081c5fe8bd31096216462b8be91f4635046f44f3b8ec61f8479d56af90964a849ce87e100795ab6972843309115a9e72e8abead4b08a43b18abead47302c31e8c28ac3f1fb43f58016a8eb43f4a3a8c66aa2f13947ac4a5b98ce245c6408a5b1afa1f72908cc531d4a31528fac6b10d66139caf68016a35f502442494c0a2df596468286a30cca03d48d74e7d8b96173426280d500c922565df92fb23ea5a845f68e7d17de214c42d909f17fa2f54184885717ee225489e921117e939f644a96a117da47d497d8bbf1cfa2fec425884f10922fdc5ea909f17fa0c248b79211a162139c3b087cd0e8a081c736516f97ea28447dac6ef1f6939f69088bf72d422fb473e905917e939f65df921117ee21645ea8309112a47d497d8e7d17e61b9c3a6916e9cfb48445fb87b31cf94846b5091f525f64844a8b8a851a7e20e49b7874b2d4a2fb2908c77f10be182cb508bed23ea4bec3188f350c6e2fc42e584a92196131425d8bf30a5a1e7c9088bf52d5a026c965521199b631ac3b092112c65545e8fa8eeb10d22fcc3ce8e7d9d6a4dba44ad2fb112a2f54427885b17de2154b508bfd10b22fdc5fd859f17d62fb473e8bf520e2336c3b096a29cfb1f3cb56961e912b20b4b508bed23ea4bec5df839d2d4e2ff4429884910a22fbc5fd859f17d65aac5fa88952d5a20e45378a6d1a3a31d4a8b8bf11a0a39f4b5456ad8e961d3494e8bf2aa2f18dc7b6812d0f3a3ad244ad6a117da5a9c5fe87f1112a545ca4b56ab8fd242c2b54c8c50d46228ab53d6a117da47d497d8bbf2d4e29b4b4dccef18ea5a6c58956a7ad422fb48fa92fb10721d2c9b68beb2d4b4a745f9874d17ea41c466d96a39b8e58cab50c5ff16e15a6e8158feea3eb47d4418969aabcf1db494e54bf8b36579a8facb71114a52fc8fa860517d65a7e33190f10b3643d489c569da0f606aab4dcb71114a2124a04859b2d36579e35195172cb21b8c04395e6ad3717fc5f655178b36215435195170bda1b8c0bc8016ad1f1ef46d34233839208cab2ac59f2281324e76f8c9306cd3f3e0ec800914160c6c0a18fcea59f2ff44298bee98bf112422592cf002d01069a580410452317c6508185069d575e35986b1002d568601b80391bf22bd2165c88b0596223aa82c11728ad2b6e0ef866321e2172c05c84a915b550461c795a0a5db1dc457484c91ab2482428286d7219547f6626885118a945de2258016835f2fbc5c98a7b184502160d7815c81070e141964081810a020c0408016a19f1d4c4444f4f8f4e0f6c4354ebb863e0c6c0a1829f22ed0d9e1b382111bc92836313853910d127ce1b7829885470a8c130404391663aea01ec2fd0ef63cf2011c88d1ffa464200dc30325d900661809654802f27cc00b80190036253c7a78023008600f42fe9023141941ae20c835706020a82811c777228d39d62ca8b02929f39d44a74fb78b3613f273ac0190036005c4f985ff1e9e008a2c2c59b0ec2140a290c4cf0be10f4664d83d10a421d7c53e858523fa17321e8cd111aba0f42284c859189d0f461e88c492d3646321e8cc410dce2f445dc8bfb06ae179461b8b832d1e50441ce8e75042a085c42d830106ae315c20c8b6116422b7461592711d2e42944f3902301fa27940548f4501c60f441e989311222241408c86350a12189273acbfb17a230dc2f28c570832575c7348a931d2e46ec8358c2a8a4330dcb4785211abb1dac94e4521989217946208fb710b22e7c3a78bd10422433ca82867b133e17ac51e85208b0b30dcb478843170618c42f28c5717f62f44b4d804918d639d433d85851aba3d32b4dc75f17a23d2c1c88bfb177255e441e8d15114a315c66d8c6b01ba19ec81154118bca2f445dc8301282155e66ab968f11aa30da8fed1fd01a655e28feccc5186e47f4b475579aaf20e52b47cc1d0bfa2e0a65ac187196a03e2b3bc54d0aa61b82b3ac6611ec959ce6a580d521e15996607864518ad3c1e7838be706122f42b19c5e9030e56c2714ca7d070a38a2959d2b31f45587e4538cbb1db629d433d8a3d28fd5876416837506390d0e1a189a7131e102c70783bf060607441d8831d04ce4a5e05c81cf266d010662f84eb04521d74968934b252e0104795929521c557d6ad38bd8abe31b6c37195e782aa06aaacbc57f0a054fbe28887d10f25348669088389fc70e349cf4e919692214c5b24cc18d0a19f45e988531789027689f809c848333143af82411982345461c4cc18482)) (q (ReplayFast.packedGroup 6 0x3a8631b8ea0a81f0c0437383590e9e40ca694c21106b21d3c6945309ae022a42957c11512f14176373821106be21b45428a8b145e399447c8e9b1ce235ac22f845d0ad6066c82e518daca6479a851c35f0602428a8a7c6230c4204dc2498c7ca25f39ac64447dd80e601d43ee50a383be3a727e0c30103be2624adc4f9d8602077c84d47658eca36aa6c0cd8106353a7614c83d51f3913ae27596cc9bdf18c47e54cf78312572a660cc3114af428c61c465f8bfa2df2315cf5f261238ea29dc6530d3233dc7cc44e196f20d6c5e341e9a25e2db45d1836d177d06c65d38419177504ae5e38cc11785035e5fe8bbb1c7e31b205bc4e10ece20f48c68809016e096439e8502816f1d9c6b284e1107a2134429918d072614ec40496d92e0e202cb0f838b07a21f34452835524161d14315885b01ae02040d8812b09ea295c13086310b920744a3d80b7150a2a2caf180dd1cd223e4b4a8bfc81af007406b93fd098a13d40f4865f1bde0192315c7671aca138441e884d10a646341c9880b07160f443e688a506aa482c3158a5790a6172c2e684f50172216c1308ef503a23f0452b8bfd177638fc74e4fc19dea2a4c54c899111f20c7ca07453b8ece330a270cd65231a0e2c1c9835524161d9c8a792af002e36ac3a0873f040e088c12a84e1010204ac7e086530d3e14ea7e0c853107a229442683d1036213c4410879d10b63f04a0d94df2be93f0684f8a85151639a447c8fc12b9d06c6040812b10a6172c2e78ad7288e06c442d862b089e062a957c4e50e86096494cc5910a05453e11392989b575c1c6af4d659e96230c6b28dab18d64c4c357961e9b57214c42d88c32e6a578484f8ef50ece21341038cc30bca25ecab092af150a2a2c73488f92d265924a074d65918635944528d569acb2134b9a95911186214c42d8cc52ad255849578a8514fe33bc6d586e90f3e453cb9b8d6517ad5cdeb9b860318255cde2ce898b0c06541a8a7cb7316de2de45b58b750606453aac8c8c30ece321e4298c869d3b31b41ea95911d395cd690588c2a3b71234242817b23b55cce275873e87ff055c157832907fd464e180836b23255cc61c9918cae5f108c5a5572d87aa2ea2af4c2df002d5666acc8b712bd22daaaccd59906e20db45c65599974e0ddc5c3539ba73613b4721512fab3244bc5d3572b8d023d7ab94c223199d58665fd8beb17e21794b0c52e18a224b82b93c30313915c964248b84ae47199c67d5031841640c2b5dd6bb18015c86612859f180d5c7e5c9859f171d5c765b9859f16ed5c6e95485ce899b133460757199de6279ab8bc84f1de95c563318fcaae27022404387faaacf42d43748bf717c6559c619571197de104c5ed570f931a3952b86c0b7010142d685a8bb0ae1710fc24440ef97d20c0c5dd403f81de00fa356c4230d593f067e09692ae130b74167881eae0f1d942738c6b0b025b324f0cb3915f201e211fc56504de25dc4f080790d2208faa57c087295d32fe3b68cbeae0b155c1588f911b0a1f2a65ac43b069632d46d788a3265a1fbc7298235034e072424593a30132203433086e0996b10ec6b882f72a4e4d6488684850d461b4c0a986cf282e32d46c296c3247d5c0e17b843d09155c0668e89e510da188c1de810f07755bfe5cd879f172d5bf62618722a19b43345c3535985ee4d62b41ca0b239e5a0c1914e1d8cc63872b7dc3b9129a189ab7cc9cb14955bde1fa96f391a622027d9cbab1f661a144298bbaa3ff47fc311557da3fe1882260c4c100c94b4615482fea52f233c78d95b31102166400847b194a21ec2067c0cf01011f263e496429b5f1a9c6d750418d16224a7fbc7b31fed36be3548016929b272c4d6453ba082172a1a2c57d0687061c00b42878ec608a4799838b170a0a1c1a98c550e82587c07a96b4850f5bccb7a8f33070e2ff41c58c5506aa310c5dd96a518a21ba4114876308160d143a2874125a23a24ae587cd1b5e06045f48303077e0d0c94b853b1c1e0c74abe81d10172303c99b80b7039e0a1c0f484f501ad14ee2678c510dd22d945928ae1132626344c88a49134a2a141d983b11c3e09b4134826b18ae4b2480585ab0c36187c4a68fd70a761e4a94bc3bf0606102c4c58989135226341d88e0f063a099c0e8929686870d541a14f3384521d8c79956f584521d8c1c1904d26555bce3b1822909c21d12affc90d12fe2d6a251c81d103e164c25195ff0f355bc6372817d0db55bbe3f287e7002d5bb60bd817906a55bae890886893330d644cc44ab91c612ac6404999860216244cc8c88add30f2c52f56e7861245247d34ccd984222a461647f38fe63332b72c189002d493e1ea924eadc70e1c6b444538112022c22956e19ff23082750c8a90d023a82068c0d101015b7e6258bfd17a62e847858be8adbb0e1490c8087030a08d4817507ba0f606b2b6dc7db084a2232a86c8db2a1950de42b929b0f35405e3789016854710fc21e801683d307a41519436adb31384b6bc4bb09f55b566298c5517f249945f256d389d65b462f586a12d995b3e031827924260eeab66c5ef2c6617aa98dd2a726355b2e35285ed2d9305e436e56c7a67a5af2b62c71f0e3a07ec2658064a7b3035433285cc833f4f640cf56bdad7a3d1c2f585ef030e1d84b6056c3856207fab60d5d52b615afe3ae92bcad7b139c7a356bb8d02) (ReplayFast.packedGroup 6 0x381e4648e06a1271b2c27885caa0e7069cb85504da82e36ba7ccc2f924f136363e08eb4924b36343ec89249e4f41341a54e8d86ba0c048c04db1883227ca641c691083a223a2ecc3d5233900665b78019198a2f742ec860317ad17662ec80190092320c6ab84c919c6204c8a845d99cf6006464187591e4e2f545b78e8d174a36c45f394551f322f742ec9657151623e44ce95e11a2a427a7ccccc50031320e00c8cc51e4e3a3473d8be728aa320c5d28b6f17aa36c45ee85d92cae2a2c47c899d26024bdc84f4dd58cf631aa641d07319062f6c4298e8d045a2dbc5d28f2717aa0db467e8e7b17ce515419180b9221e173c25488571ba9320e746822d17162e945b78f2717aa0db400c907319fa23e473d8be71f3251548e08a7f063620b46ab89c716de3a345d28f2717aa0db46d880190e4e2ad459c8af9114a235445f8c8317ba2fa417382e9133a1a0420e862125c24622839ca8b1cf63e667938bd51d1a2e946d8801917ce39dc77e8be89e4f3b8400c4ee5a0e63602746c019198a3a3275bc4170322118a746ce8d071e2f5400c8bdd0bb239ec1208be69d1b29f400c4df9830a03e26d8c019198a37e45de8bdd1cf62f9c31b8bdb10a62fa46d88bd70032424c5d2875f0c622ad459c8af9107a173446b80b920d62f526fccbdd1cf62f9c31b8bdb0032424c3af8db117ae18c46fc8f990d5e4f24b0f92449bf32f64ad38bdc9bab2f8c5f3945517d22f7cab3915b045a1e7cad74db18b625d6c35e8e7b28c125e67468a348bbf23646ab401980325d7229dc7711af10e4e3b58cc28033006429d8d5909921dc40248505102635e200cc53b0ee6177c00c8bd92d2220f45f388a51a2a344c5f440198bbe25e41c88ba507262ef429d877316de2f5455a8b3915f239ec5f380192e7d25e66ea853a8bbf27c429d45db8c6236c22ecc8b72eb114ee97b8e9312f22ef429d8bd91cf62f9c5f48ab516722be47938bdd11aa17643bc8f4b108e2f545b7839100322e922eccbdf171625e429d8bd90bb22a4c7938bdd11aa5d744bc853b17b22fa45ef8be10bb6427c58d91b32e99176e46a8777108e0d542cd8bbd04221d3c5ec8ab516725734a0893c1099e2e9477a958d1bf117665f08bbd04221d3c3738e651ad6176c2ef85d91d6e262c772838f1de93c9e29d95f492f32974a11853b17b22fa45f08d4911aa2f743428e7b22222f545f38bdf0e9e51f44bc914f17b525e65f0975d17d214ec5ec8d4911aa2f7473d911117ce25e4743d54d1b1125e65ea8bdf28fa1d3c11d8ab516722be45d2822d28aa19e41b587a912f226449028cdd9d0e0c8a4bcc685150a2a4c7c691bf1e4e0b2c4bc453b9cf62f8429d8bdb253e3b9c6b18cdd28474c045c54cdd97ce2f745f4868117aa33745ef874f28fa453e933823b17ce2f7431b8bd517be2ce457c8ba5045a5154a3c867906d636045428a7f0f5220b41838305132248144e3914f064533764528cdd22214a7e7498bdf1cf62f9c5f4975d17c2344c5c5874f253d344e73d8d111e961de40f48cc31a254a7e5f08bdf17d22ef41088777253d3ade5f08bbd04222fa45ea909f16360d7caaa453baeba2f7c5f48be11d6e2ef429d8b8b0e9e0844aa6929f908620f41aa88a511ae427c94f8d6b099e17ac2f7867b01ba555458d529f947e28f44d08a95067e40ac58d453b9cf62f9c5f48d111e961de40f4929f0a76344a75bd3012eba2f7c73d8be717c22fa43738b8b0e9e215c5f194d90f3e3adc2e584a90e163a145158cef099e508c2f58bdd0cf622a47af4eb78f3e1b9c318865317ba22a45b38e9f150a19ec7328eb6aebb2dbc5eb86032eb7358c5ee57599cf62f9aba0c1d92e8240fababc77b1df55d562b682bf12194c7e17e88c7087635c4ba98d3102f24c7ab35c43b087e1b8c23992ab2cd55d4e21d838709091ed617e859b0ef600f441387b50f7a1f146a58df12ea354340d485812bd30b84af48488ae9f35cc3de8cfb20da22040fb8f1aae9b2f6c33d89dcae971f6cba357499afa2cec4bc4f27883a3c9aba3c41b11195d1633d85e927fe222aba1c30701860c7aba0c829105a405294fcbd5253e5cfe68a8be8a53f11648888e7b253d5cf64b0821aa15b42b4386870b03b212aa88fd11f29a1129e25e84a6a9cb0c2447388e312224d7ca7256d189ce5b42275c08909d649cab9dc03f2d33047cb8642ef8cc24a9c36686cf05dd491e4549246a29f009c8a74fab86ee3eaa7f8d07d1fe1579619a9698a31b0d5c8c653ef8602579285cc8832171469e45491a6a10b0d5c842524f906200ba6f4c3351bd1128601084a09b9f39ec6e74c938ea2324a714c36d249d342e37793ee940f22c4685412fa41638a2069c853140d02060698080824b0494040411f823e0202094c129010103ce0798080803f007c097401d803a04ba07bc01d01ed03e600e80f8ae73112c6ad573796e62ddc8ce8b82ae6b3cd45f757078c0a2df2b66c1ed0eea097ab4ac18d0db9163e2c784e309f5599642c8bd6aca721645ed55d9abb2315ab24c1b11745578e5f7859f17d556e620692f0ab232bec5b88b8d06ca2efaab4c1f3039d55866068c0117ae2dcc5f592f118054da69b48c06a8f7599461c4ad395a601ec0404127824e0202907d20f019e0cb22dcc82910d216e438541558aae121c2428155055a0192a0dc0dd1bf1)))) (q (q (q (ReplayFast.packedGroup 6 0x27444c690e52b1a33bc802449fa2b6166c61e87a7025a4e345a88b110e6a526445a8d651de63704bb3882d060a0c1c24f81e513a25634480805712de23844e9826f0a1e134425b87991292292a4e8c133238206ac4c6899119de2a147af886d0cf618c436e449f92a625644ab890d11c2274448489830a1e134425b819716b623e424f576d916a27cc71e81411322041c482831d0646255c18281e4aebb1a94806565d8e6a410c9ba8c3d0f4e04b49c68b511622526445a8d651de63704bb3885f1ef23b54bae869d0e2a050410a965cae9b15fc3fd56af8e6a52648fc8cbaab6f1cdc1648732a4631074adb51f986f6456a8c3c85f1ef21cd4a4c88ab1daa4374436504da46221b24e2c85b00311cd642f849b14ba57ca24dd76d0f3a1cd42cd904d0f3a04b446d859b23f2271442f90c5240a20e45368cef00921cd433d88311c7e222c3e693cd103a335c17b94011f72126c9e492a70dca4e140d4801700ca15f4581473590be1cd48ad88db138a04b43ce859b23f24314902883914de34748c382fb2e99461ea9388db24fa005c0d3918720e5431646d82fd24f11cd646d8831138a11646b2812d1de61e7442f8e3f2ab25bfc90292d9107229bc53a8a6d1a3a28f46778c8d124a166cbb982fb19ae209c3e694011db6223439a8e711f725abc10794230096190c86289b8aee7456c46d974dabd655d2b57c8310f3a05cc348888d1f721f34a00881cac4f1e9c7af91bb203e38eaa11c12d1de635946468dc12ece5634a11935d187957ae9538dcca4f3166c93c55598b3655627c5c6431f1535960968d64aab30bf446d879d24f1553666b92a68937167c31e89c52ece217c67789c71116223c165887f0c421f340b58567007a5634902849a938b217c4e295f3114e38fcaa6955905ee36bc17d88a50b36456c36d92a72aeb18149e4555990be2714af988a71c7e5534452879d24fa53246d78017034e1b8c42f89c52be6166caa654c98b36505aa30c01724fb164ca644d2d871a0bf421d92611c0e44441a581a7264132d61c08cb4938b358c4e24a678e9e0c040ef831b1326263451e8c751ce2221464449c5a8f2217c454975e8e8f0c046968b5e825b217c09695f32c4e3de43a38e3f14ce229446b88d5293251e493e8fb90c6e3a5c5488d1d1e1a271293ec85f025a57cc3af8a6711ae589c42188a5016e09041ca4dbdaaea29fa533c85f025a355caf949c584824dd23a3c85f025a57cc4298fb90e8e51e442a80192bd6456c1aa885f025a57cc3af96271ef2299c9ba8cd32b7252623a3c85f2d5e04b642f96271ef25184a4c87471c7e2154bb4840d28c25264ba6885f0e8e38fc3f488552ed2589c7bc8309116a0d8c09689c31cd234fc9fa874b1b7904b63ce949928f2231442f88531f72271442a9769116a0d8c6e09767292648ec640894324fa1d2c41c8a6f14da347463a812d10ce017422f80dd02c6039c6829410a4fb23143ce881f05c63e8c42a9768938b22d41b18ebf07b2190c9fa886d0e962a2c40f88f924f905061ec88b519561c5454c814113891d1ea3096272e9a51e4a4c88b510be3de43ce9559152634fc9fa874b22b617fca0887472ee31a8463547478b36139c63586a52c3e1d1c00b576f85d6118aaacd4612c4e3b5465587cd21625564a085461a8c25db6a3c974d8c0e456ab85cf8d26e951863b0970b2e9a5182bb5c1a711b620342cc96acae7f1aa4b9f50af90b65da224dc04b0c86348409c86250c46126c2b387830a2e2c64857576997c61e7c5ef57678f521e9461e474986921d22bb2c6a10d4a005abb1c76304521d0abb0c85b1f715abe66295f2ac4f589ca08885f22b617fcaf98cc5282217f4a3c56278ec2139c7208cdb01ea5abaaacc5ff22b5532646394c8aaab207c69287fa94cf1ddc68a8a669acb30ec3cf8c4494cf217c53383150d7a5562533c85f073a1de45338e3f11525554a088f4b2932589c7dc8d6525ff4bfc6894a6794ce22dcbb04a6794ce5d867a5949894cf217c4298fb9117e1de41e58303073a589c5339410ac4f5d841b6915a94cf217c4298fb919d629fc4e38a850c6e1e742d2867d1316188477987870fd2465c40f91d3040e0b8c7bc962714cd555635e885f115255549808f7908462c4c5498e69132e456abb0c63707960c0c1ce8a5d293222dc4819761279203248ad576190be4bdc9808d131c7d5566a3c95591c7d370ea398e6b1b8547e63a591f925b15d7e97b8e3eaebb2fcc42f8f7916a22b345888ed523195d6e3a58842aeb3001c00c574d8f3a46dc0d388db0b36209c372965785f64a9a8dbc8db2c3e46dcb2b570b89ce5c2ab9fc43f26595c2e3ce967f0bd55abeb0f973301e559fe46d86a10d4a595eb0f801705ee207aafac4ed01ea37dc07955cd861659faad7c1eb2d5d569eb0f8820a8f351e4617558daace30f43d59440aacf1e9c3cf8b22aaab1754342947926ed5536b0988b328f31e7c6195461a82217dc9e454238f3e1eac5ac97491889504660c879f18294f26604879f18094f0646b8fd0a53f10dc21c8016a40b4a7cb7f915b06ee52649028f79253e456cb7f837d1dce57ca9bad37517614a7e9028f79173e2e0c1b8837706fa2ee45fd95f311ae354a902d205173e0d945c15205adfe0d948adcb7f0f3e2dea8a7c8db260e121c24281a905f60192888cdaf1145) (ReplayFast.packedGroup 6 0x4f12857cbf5162a2d545688bcb293e428a848c3cb16bd09f630a83b6843f022c10f827c85cf0f6c848913a80470dac173841b0fae008a4aecc83121a46144ae50238cfa1a149674809819a0024883434799b6139c281834710121d0a4e2c9c524ce2efa4e2cbf510a60cd48118a931cd23444ac88b8d042237a44e2502390a62ff4749885708d9407e78e83fb1e3a07ec1988f1d03f619b43e385c90e4506c65d18ba7170e407c5db9023176606c45dc90af177659244579717280542be0d8905d90922ee20d8cb87203e2edc8118bb30ea22e8c5b58ba72af622d49ea8bb720ba29b46778ba7176e22d40d8867b215e36b45dd41b1976e29d451e8a6d18ea435406e8ba71e162e943a8821103620ce441585210e6d43565d38f0b174a084419f81b190aa06c23f9c2070fe542be3518607175d408e80f8bb716d6408c82ec5ff1755408e80f8bb700922dac3038baf0b0b139c2c2501f872a3a527cfcb2f154a46b27c1c301083243746364f798c8624122a6c065254e1b6c2a685ca9dab0b7ca034dc18b4a48aa6b2c1a7002d33762c995f0918323046a44cb7a48a4442638d11f11e10af677380b7896e2f245e680b7057a33145e58f4b00922e243a78c7117a61f3c2cd902322a2133c2548e8498e33d2c5c48cc517964bd442a8cdd196d0af646b8d5711ae2f2c15e874f1f3e2e2215ec2bd1e962e2215ecbcb178e0af46b28bd3115231c26b2c8d710aa3ba44208cdd80323bd45d183552dd10af65e58a2d0b123ba45d140b797922f3437484b7177e02dc74a82bd072a358c5e388b704822f2c97b8bd30bb631c65488a390c5650ac5e145db945a347438585db10d10af674a8355016e2efc5b68af515622cd45e68bc9096e08ec3bc839117460af46618bc6857b0f5437488b7033a53ec6368a85150e2a2c5178991227e292447c870b258a07644ce8b5b08ca25fc4c082bd12de238485684931c26592a05bd75b179231c497b8bd31a9212dc1c88ba3177e327c54588f914fe33bc45583d516da2f3446a8bc72d26267405b8f5f10b65a5a05bc41b083a08ec57a8b35179a2f244188bcb0eaa02dc5208bc5230a24342888ca698e31d2c1ca8b890e9e2f2c41e88a5048128865428a2f1322337438849ef952250aa25bd15b10be0504af9975f10be0504af98735293235944558a211ef23b541b08f8311aa51e40ce85fd282231c49ba8d112dfe084480f905d053e0f6425b91bb152639a4732833f19b2351a25bcdc12ece12dc64089ef0e6a52644558d65025a2c6461e95850fb61f649239441012a2a5c3449008a0bb1cd4a4c88ab1aca3704bb38e3d16322d6461e874f20b9407e45588670d7e435422f4c7190be0504af98f8311aa51e42fe94110e6a52645108f7906c23b54455812d07aa0c0407e91870d7e11b2510c7352932217c0a095f30eee36249ba83d51156359444197671f064c0446a9479000e006442d8fb90c6e1a0475e8ea5144229fc3e787db0fb23d346778b1916b202542e28c7094431cd4a4c88ab1aca217c0a095f30eee04b4bb38a21143e347467782cb08da17145a9958d1b125c2a7c1c85f02823524af94eb7ab2e1fea0a0d15b2aea456c42f81411c7e1cd430385ff28f250442cd88c522de52fa25bd76700ce01a4035958c82831cd4a4c88b5106235940968ef310be05045378a7514da347451e8cef096e1d2ca00877b124a3ee4b7f8c83238e508a25bceb728f2166c0a08a7911f229b46778a75147a29bc39a9499116a35940968ef30f3a217c25b96ff240a4b647c18925284610748d88cab08c61f348dc4f8390be05045378d1d0e6a526445a83d910da190c7dc8f83082642ba25bc735293247e425b4f83828229b46778735293222d46b291bb25f23afa75bcd650e6a526445a814114da33bcba58a6f1a3a5d9c5a985c5236a56322e2c41d1f0512de6b28735293222d40a08a6d19de5d2c53a8a3d14de29140968ef31b825d9c25b874d187a2d449c687a723763d7c756841d1d6e2404ac6901f12de15942e28d469d6f1cd4a4c8d65096e1d3461e88b5028229b46778a6f1a3a46eca09885f07b221b43219760896f08ec6b28735293222d40a08a6d19de5d2c53c88f914ea28f40968ef32ece323449284b7083a56348ad805100960f640cb95fe896f359439a9499116a05045368cef2e9629e447c8dc12ece524c75f923b190256344c091b12edd127e1ec86491a4105060a093c90c0a456a0a0d6af1aca1d3457b88371aca1d3461e8751025a4b643a588830e6a526445a88310f3a217c2cd915b0bfe504424f84b71ef23b546f98a9911f20504b8986a510420b8c17c8463254e5a520a0c59b22b617fca08814113a34a2400b41419b8235943a68b512ece30f43d38735293204b49c688371daa0504640898110be3de46f98a9911f22a444f28a931cd21d4496c874b110622d43ce82b705ea0bac4108eb708ba118c7d1919505b256341de886702025da41dd833b10b6043c4168fb90d1e188a25bc59b2eba4a244a782f5263a0b7c410449f8b36456c2ff94110a1e1af461e87a7025a4e345a88b110b6220c439a94991aca3704bb3879d26ea410cb2e975d2512253c15b82f5044a208416f82d92eda10742098353093e12dc0e881cf01e5143e26f96d6896f456c2cd86bd0f4e1cd4a4c88b51aca3704bb3831b1b02)) (q (ReplayFast.packedGroup 6 0x954af1973517de2fac4388a27035e2ae457e85bc84ab06bc4418d1d0796217c12a9685142e21c447888a91d8a2c34564859f0b7a289a12ac5df035e220c4c78d1d07960c0c12a8ccd1802308c5f78a1711b22ddc8488a81178a3d245c94a1790be5a1450b4ccd84aa06bc6668beb180a1dac3608bc12e5e346c6014ccd835e289e1e58d1d233a229431e8303144e2fcc4c78f4b172e2a045bd4a279a3a0f2c438879d131e1dac38f81d11b6e395212acd1d0796217c12a8ad1180e2c5461293692e4221c42dec79f0f521eac41a89a7131e0f2c1818fc5207e1bac3818fd728ae42f493d4255835e0f2c18186e713ce578c12a8c010b7a3d2cb8f4a17999a23c22dec98f145a077c3a785bd064109564c783cb062a167c7a594bd171e436c72a41af934e347418188ab193e104c73b879d29a236541338a170df612dc5138255035e301c46186e728f630020d7cd1d193e285c37d84b710ae06ba713c8430b9a29f61aa8f6e835f347473b8c9f0f3a269c20994d104ce285c37d84b704aa365422c8a7d0df6263c1818315073a06bca4c948294fb22ac1ce87791c4e330c53e4e278ef2220c97f4a7d8ef2347473b888310be3ea478b930111562a345498e69142e347473b89a70826365409d8c9f0a8253441819101106a263c1e5884306aa337c65e91e92b4224040db8e2684ab11643af87e1157e415ca1b80630a8a0b3c17f825514f9289e4c783cb060616c470188571a3a0f2c42f9736942f347473b89a70826365409d8c9f0a821e7418188ab220220d44c783cb10be289c66f8cbd063a24240e88a4f0f5a1dfc25b906d142e16c42dd88c3227a4da250bcd1d193e0c0c4d384131156440473b8541106a365409d898f144e337c4848a4f0f5a32f4a68878912b206dc0f2823b00ae285c327cd1d1cee269c2098d950276327c2a088ab0606000c4f386bd0c2a193a513c35506d6289c5748b96944f0d5404b48359a3a289c5ae942b167a20d45b28e91118240a45a64835a8562cf441a8b41144e2d74048898f1a3a22ac64f8e770f3a18c4aba8b2d0b9a02e48429301166955d620988ab00d601a4033804f0122012c02683cb14f60dac5a88cbd03a23fdc83694411c7a3b4aa15ca2716ba263c46b942b197a3d2c59681df1ab22d42a82cb6511822d32a15cf4b16520dc45964a27931e0f2c1818a27017250ac18e54fb92e6515aa4cc6e728f718544f34a2787963474513883516821734318887111e20504a3cc8a710a22d92873c76324392a8e741886c944f20d45a0898f1a3a0f2c1818aa316923a444538b4710da1e7431885cd01720c840e88a26a1bf18c44c790e695cb22cc6754aa3954620d45a0898f0796437cb0e8b28954720d45a0898f1a3a0f2c1818aa310e218c4a158fe095471e7418189e70df62b94035806900ce013c551804b009a269c4c783cb285632f40e881bb20da3b4c80b8a610f5a29344b7950511c150ae1ba8b28906b34741e5830328f221c4478942b16ba229c748859f13ce20d45a8947b0eda2d4241ac98f106a47a2a3dd42b16ba3474a3c88f1079621c43ce898f0e3e074441a8e54a85750ac5a68603165150aea158b490b3e3474a3c806b00d2019c027804b009a0c0c4608b651cee2cf4a3d8ed313ce1b9c5a8876b1a3551ee68e947911822d9473b8b3d131e0f2c1818b2915025cc4596542b931e50aaa3cc98f0c7a2d24a138b5d285750ac0648b28a8570f2c181831d165216c4461837121222cb4af08b34a84f181459451318e0644c2a11c53f0a7a21c2a08c26d1269503e3218d20a8033b1c43453c990a6035c3bc8c8710a6194c61c8e7b18ae4f2406b86311e962ff42f2940106aa0e445c28bbb033a0f5442d909f2099501e25d8b2f0b9d5006429809701ad4f26429930101ad4f161e28d20a6eb035c5d0837318a94bd63ab9400a59f1d8ca0052478792515a904cc6b19b6061c07b52079102481c06a87c6a40b1bb48fcc30f131147467bb886d18ad456ebae8016a1bb1e94b13504f855e055c0324f89883246ca792d17b0fb6106c7924ef78f5243741d24ea3832e0f648264c639b664a2a581c33f01fe171a409cc270c7a3022362c595098e141229dcf8917fd1406939969881af035c3b88501177625ec2648ae91a9a48246c285051dee165cb4545018a0229745fe45019cf6315c06b8d6318720f54280947b1e1a2a148e88b848a0339ec62b8c39116e14045e983010d89140657484c91ab21dc49818505102614ea06bcd631742310c2808bbb01ae312c3a78a5d17fa47d473d8b0318ae310c71f867881af358c61c904f0a022eec7708bfd1cf6315c1ea8d630bca2e841b58c4303be318c6288e3f01ae1ba45104c639ac63b8473d85e50a022c0e42c8ea28a0314046ab88a51cf6090462b450194ba2ff46258d631742499c5e9835f0a02560c8ad450192f6358c6218c4b14ba499c5e98ba1042201243a7884f0bca2164280885b1eed140662b8c430dce12dca1387770bb612a451c8c630a0125ee6b1897a8a9f133c2a78b02a3eb39ec2f251c7a81e28e28c3c599230d46d605c8e8310e125164a281a0a32b069cb5651878cc244e28adce7b18ad3b962ba87fa8d8b1b141ea83571dc9317e62f932aa23f47d4635483f8b3e29820bac38f107d03960728174a20f2fbc31b8bfaa1bb319443450d5870a) (ReplayFast.packedGroup 6 0x5aa435188c5116a2254a93843f13ee3a0211bcccd0efe004c4c78303046e2984200971919ee311a200cccd00260c0c11b89e70dd21dfc01888c510a6263c68e83cb062a3c3c3ab84b7187e308ca058871063a18c431e80b9260908de01888c510a608dc2008f0f8b362072200c013131e1d5c3b182d70b4a306c5c8951b18290b5e009898f18522e4ca8d8c22846f220c8508031131e0f2c1818a7d11064284666877f0062231400989a7131e34741e5885f06060c541ce84010c5a32f418e81d101723c3c451840b29a23654133810f0b9a18c495388712a560ad416b84b7030a0be439184c3046e073cb864f0f910642844628daf0b9a1b2c93b92a69b8b22d460d4a7d918a37146d794170d961b4c2e68a7d2e05371646288a3054649f42c982fb08ea4a9c3704cf797960d7465e81d119cb1db438f4ccd8026101c4288a17989a22d45fb44078062214c0098835134e263c68e83cb0606101c4288c4d096e309c58c8ad5187a285ca8d8871197a2e6c320864303c2241427097190ec65cfc8db44078026263c1e5840703a239544288a179cce3132203c031118a101c21f843d002e36bc4fbd27d0b26210623a86e2880f00c446284072a4e514c45187ef13ee20ce38f88c5034e4e4a203c031299236ba018c40700622144619403199ca263c1e583030026101c61a8841172a0dcc18e8cbd03a6403c4198031185e33345648b0d10a6285c41a8d1d203633dc43887a50df2279c2d690bb018a2de267bcac9161a20d44d383030c82190c482906d09c229846184ce5880e21045ca898f002630d41b98cbd03a6403c0188c2f15922c344298833142e217ca04883513ca269c68e83cb06061e743d98d8510e23c3c0998641203624147eb84e107664b9c53089e7081655043c8932d0cf618a2420c85f002600c42038c2f131e30d466688531a3a0f2c181831510820c7405c8ce50f3a21c43188dc52d0933966728c97180533361e581d110823952203c013106622cc2038cf6990f1dbc90e44079e2e33341aa8d1d0796004c4298833142e18dc43888b310be50244528315073a1e943d38c872a763f44245848502a60abc2034fd186aa0c5417e82fb173a07f41ac81c929f1321e0188013187e214c4198a17114a0c0c2ad87ef1ede102c45186b10afa306cb178c869edf004c56c8b1d106a269ca688d9504d6044c9574f17999a34741e5801310a620cc50b863710e21e7401888b31e2e30fa7a4cc1b190f321c6234f178e3e1dbc6dbd0b71739333600988331166333467bc8511899333668e83cb0026214c4198a170c6e21c44c78cbd053a07443ce8031116630fc56c8b1d106a27944d387a5199a167c2d585ad181633945ce81d31fae238c973878b0c4a09ac341867f18cd33963b78542999b263c65e81d107960c0c68e801310a620cc50b863710e21e7401888b3187e41b4647ca61188d285e61488b3184120ce4298013131e34741e5885f060621b431896851f4a20cc7f0885313770dd45bb483390a6004c68e83cb10da3e940188af310be5a14675883310830dd45bc48338992323a37cc9a720361e2442044e18c2a3d140db92e68063214c37d8d1d002600c46148c21116626ea018c6fb1a3a0f2c01886370df100c6009803110a6263c68e8a2d079630d42708871142e078472a88330ce621447874a179a3a0f2c27088710c82190c5648b0d10a620d45228303120a214478786e913ce184c7a2826d0f2d138637d84e090833f5c1db40318df6285a009c013006234741e586f906060f2c4c788cd160e229431885cd14fa2102643c5a514c12c1e0098031142f34744ddc4e1168d095614e932f2261004e12a80131a3a0f2c42f80d71376475c8e849bb81ae229447d48cd84aa004c68e83cb1376035c6168c0f233a22943bc88cd108d26ee12a80311a3a0f2c42f88c12d0a1be643884e190a212da12ac01310a6035c12a8767190e004c42980d704aa1d9c9e4898f07960c0c71342558062004c4298c432792263c51683cb0606312c46186e70b9626ec71341afabaa33da018c98f1a3a1dac41e8843114a0d548968b468027004c0d78a5d00620e4c5f94031802606bc52e88d5131e475c5c68aaf06e20d647ee4013835e263c1e5803117e2235c12a8c2f0df239548638b950026138237cc1df1e962e5212ac1af0062526c5f840319a3a22a45a3879d00621dac8098d1d079622a4436863104aa263c18186f8806334741e588a910da18c45a385410f3a3e346758255035e20d44d3898f060612dc3bf8a1717e6308c56688d723d60a748808321084602e45e485d10062339250bcd1d11522d1c25b877f079621b42a08f8d19d609540d7883520c2285c5628bef121223b446b897712462c1c0ef8f4b17252c1e2d889a7131e0f2c1818e55064220241ad8371178a004c5c94a179a3a22a446ccb470bbf215c25b45bd80e6046a12ac98f1a3a0f2c2de85df11b2095450b8a278c8a22a44784a17985e1b04ae48bc684ab16f446b898f04aa230c68e86fb0bbe16f450b88a91fa23d2c1aa8aaf1729285e1e5885f160d23662ef85bd04aa220c68e83cb10be3b1446c86fb160d236668e83cb168e1e74461898f180a1d6438f81d11caa0d5446b92508bbf16f412a85df118516f612a81af1106347442f8315073a586466288c284ab06bc68e83cb10be))) (q (q (ReplayFast.packedGroup 6 0x190c5a38541106a269c18184e103750b5e89994d0837709544f3407d906a34741e58b4710da190c200963c806300c44298835131e34741e5830300fa2d1c436879d0a8206ec203877f0f4e12dc16b86a719be32f418e8f7f2c7a015c52886f90e7e201c584919d1601201e1818401180216ec0618fdb13cd1cfe3d38541000a5a0420085bb18011be60188d1d00fa2d1c3ce81bb080e1dfc25b82d721c21a9e462831506aa0dcc86682fd0ede49f440f87f1002e10fc8de44018a8220d44d383cb0606100427089e685af347403e8b470f3a06ec203877f096e0f2c43686310062214c009898f06065a8c7f0835505ae0b9e5e7835b17010b5e462843b06961be4429898f19ee29f4bae93208377004c35381bb05ae34741e5807d10da214c00981bb21be5a8a16bc36d170106ee35382d71a3a0f2c03e886d168e150401888c5106a269c4c7830306de383c4f38cdf063a3dfc17391e9037624148f5877f14c21bd43c484b707620edc205840d0142239c58a8af50df31fa43ab8cb68d4f0b5c68e83cb00fa21b45a3854110a620d41818ab915fa2fbc4f3840110a22fda200c6f70f4e1be216bcd1d079601f443686310062231442989a706060b5c5f785a50c2a2fb41d986a31a0a102cb2c86df2d52164c0bc951c85af34741e5807d10da2d1c2a080310d7a214c0098835134e263c18182d72d460dbc7078cdf063a3dfc14e85bb21ca241458084e085af34741e5807d10da18c401888c50b620b5c3518d050dbe05e494785cc85af00c435e88530026204c68e83cb10da2d1c2a08835134e263c181836f1c1e337c7bf829d21ca24142d28b0509c101f60188853002634741e5807d0f3a21c431882d7080218b42d288071b8a3bfa11bc237163910062008d1d079601f43ce88710c6200c4462885f06060c541ce86a71b5e10f417b881106aa1cfa409cc290b4a306a408c48526ce586a39fc98f1fc11a9e68e83cb00fa1e74438863100622314a9388110aa3549c2a8440185ae34741e5807d0f3a21c4318803110a6220c009885f21425a8c35188b52e6a549c20085518fde35948ea440190a634741e5807d0f3a21c400996a3116a00c444182d72142269c4c796a910a2102c2008d950c2a2f146008b5f2e390b5e181807d0e7e279c45a80311a3a0f2c3ce887105ae18c4429885f0aa25cd450b9369113e214440986e90d4e1d5c6c28c691b5e0bdc79e4c69918a228ca8685932b95285e37786e710261ecc353cc050c7a308a2a8c30300fa1cfc4f388b5002600c468e83cb0f3a21c416b8631118a1a9c50b85512a4e2046451843f18d115464628daf0aa21b9436a81a91b0a3bca2a8cdaf087a154440a86d31021285e5fa86ef0dce285c3d98bf290232314b2294e900c91a9e181807d0e7e22d40188d1d07961e7443882d7118a227c63e86a71b5e1d8440888ca98fb00c4181807d1a3a0f2c3ce887105ae1cfc45a889f0c622314451885108022254a938c688803269c2058d950276214c009843b0c5a2ae450b8641080131a682d8016913f2314043973f2222112c44a473f8606004c0188d1d07961e7443882d70c6223144298835134e2c7456c8c292d461904321880710661cfc043911108162144a688d95189a09b41348117203631f2419cc4719ee31344f387b30dce30fa39fc853002630a401888c5134e1cfc045855b222221442058c4d29a209a47b7473f8062231400980171d122e7441988cb2b961cfc84988a29067220c0098a2d0e961d5c61f888923f9204640890932b61201e46286a31b990b5e31888c50fc61fa43f787f1100236bc00b86e1034a3614b8c407d8062214c0098303199a01f43f482d719ee1fbc3f880171b5e231468281791a0d0b5e03e87ef0fe2005c3f48ccd0062214c0098303116a0b5c76a843f17ea29846828efe85af22d403e87ef0fe2005c018880705ae20ccbae8894906700c43f887ef002e069c6d0480780fa1fbc3f880170fd233343bf8031118a263c1e5885f06060c5453097192646069c27981d11caa0d541b9848b05fa4332279c7f11b5e1fbc419801685af22d403e8ccd10a6004c77f8883214200c43f88daf118a214c27990c52bd6363416b44f38efe169401887ef0fe2005c0d38883214236bc462898f1a3a0f2c5ba83752c3a32f405c81d10dc6173440386310e3e12dc438407d999a00c446288531106004c4c783cb060601f4279889f22225aa46348cf71d0229848508a7d1dff18b42d28bec9d03217ca64932299ef3d246144c6988b222d47a4862c913f00c4462843b0892112c44f8cdd002d2ace58e8ad918d118b661488b517dd13ce03e8031118a1d8440e8741196e164cb9c4401906a269c205843b0892112ca688d95002e09ac13481150ab632047b78c67046f22d457e41858d465aa4224844b27364c941a4934280fb33343bf8031118a214c68e83cb073a08dc35196a9080233dc3ab8763096e0b5c43886310c7a061403e882311ba1b8423a844c80fb00c4b5481850d46004c4c783cb06060c542c98ab309e6549c3168cbd063a02e42e8807c830b00c40c28d0499ef00c435196a9118a207c6e395d31dfe005a200cccd134e00c411b96a908165344134826d1b2a214c009883507960c0c20089f7948a269c58e8ad918522f3c623901b022a045c7eb94e50f4a342a200c031046e) (ReplayFast.packedGroup 6 0x39bc438456f9816194c2b745719816077c61f8b1d0052074485d8571221e30a22b8d0172036311c8378c4c8017004c2518b810016217c18a839d173a16ec5e7835b0ae116ee46d83870b7915c668e83cb0606004c251898f17020c740648c0b236a55645ce44a380161af44c78d1d0796217c1ce88a710da0a3c25184e19efe0d22251c8db062a0d54a1e85bd21990d261818835018200a468e83cb10da2d1c2a0825513ce0a7435e898f063a16ec87281bb21c22c02147c0c11a3a229c5a3829d079621b42a08029106a269c4c783032a36493c1b98d95063a3dfc8f584e10b761a9a03ec6bd018200a441a898f1a3a0f2c181874b00fa229c5a3886d0a820a74147951b249e0dcc7bf8cbb23d634fc893428f914e004c1478aeb16d206ec9678b768377030468e8b47053a0f2c4368541005220d40dd8f78851f030468e88a7168e0a741e5886d0a8200a441a898f06060dd43028f81094643944828071037501f6009807d0ef62e7203ec0130182077c3b68c3e80171af406080131a3a0f2c2ad800b00fa0d24438828f1852101e97a92cf296a30fa147c013163a03040148835134e0f2c18186430c82101c1d992e7051e3f7a203c6410c86004c58e80c1106a0c0c30a8117080e2e743b78763187e311c0f088de880f2c7401481df217630fc3ab9017188d0d2646d859300161af403e857100262e0458e855b0112263c1e583030f3a21841a48c290bbe044c20387a50f52313461f96ef0ede335c5ce837115020c7460580b92621177e0608029106a27944d383cb06060ecc9738887084e10940db967b0c45101e060829d0f3a004c58e8029106a101a2b8c013163a156c04480c1005220d468e83cb168e21b43ce8541053a0d246148643080f3f7c7b78c4d23d65bbc0ef882305fa2e7203ec74b0ab603040148013106a34741e588a7168e21b42a0829d0692101c2d884a315d62ddc03e864323d624140ef81ba8947030468e88a7168e0a741e5886d0a821d2c0148013106a263c18183751f0232ec8728a7521fe28f4213802f1fbe109412a8c8d15de1d8c7694407818234744538b47053a0f2c4368541005220d44c7885f06065cdc1ba86051f0232ec5808c011fbe43fa1a4d2f50bbd002e2c988db1a3a0f2c00588a7168e21b43ce863105cf20742c086da8017164c46d80c103a2004c4c78d1d0796217c1818315073a2e041738c0b01922a04848831d173a2f3c1aa82fd04be209c114879d102221c41a496a31b92002a173c0131702164c04488db0182074441a89a7131e34741e5830305ce2f3c798842306b6043ca6881b7051e128c2038c3f155e2e7417e8571104e20943ce87e52c3e21c462686310c5e27da251c8db0afa349c17e8049228d0b9e2c988db03a20b9c5ce81df187e101c34d85810d4230a440e8c1b0b4a575441944078b26236c2518d250e4a0bec26592a72a1a0192173c59311b60bf41c38d2704be209411487e52512277467b8c4c818300c4009898f0796217c1818315073a39541908355018222948f9939d080e0b9c5c0835b01920dc45e78c0b173a0bf43b785bd1a4a349c2c984a38f823614953950c85cf00c400983cb131e3954060840705ce004c01883cb131e39540608407187e36dc018801306060f2c4c78e55064202e4060840710be4e7435e91f3114a009c1aa8835134e34745168315073a0bf45c080c9018a302c25185bd0b263494412879d10221f946fe88710e22102c62689e7284653446ca82690d4f185487245bd85fa4a7c40890c4894728b43a58763188e1b9c730440786ea229c5c244018b2634944128d2700b24752060c98f06060f2c19080271caa20d44d38d1d168e21b42a0814501821bec20084a311da47ac49989230b7a0dd44f3878907620edc0b580a1080e046a2dec3030026100441a8d1d079621b45a38541131e0c8401380c10df6051425191eb191e1e745c080c919c6302a270cd1d168e004c4d3830313ce00bc3c494d08947263c18183cb0642347443685c1131e0c0c1e58321134e34745a38293076e0284087910102d61e9c060886d028a1e7405c8e55062a13841b98e0f06ea4334066891d125a046c3058ceb287a2dcc3b7839d0e3e1c740f684c32e1a00fc5bc8b7f16e25bbc46d84a289c3004c6058d1d168e1e7475a80c08803263c18183cb0642347443681450c622d1c05c8e55002620d44d385bb014a13841499101076e05ac30a811b1262248420044e1814a16ec0a286310a8202e401388ed1246100606683750add03064c7830307960c8468e886d028a009c72a80c10b760294200810b0199127630a849c880334741e5886d168e15040188835134e0c0c48e8923125a23b483082932202310c1db84270c2a046a060c98f06060f2c1908d1d10da05145a38541004e3954009883513ce03041ba80bd163a30fc8ac880e81830c0c4f38d1d168e12dc3bf898f07960c8443681450a82009c72a8031002620d44d38315080230fc5888c4323d60dcca05829322024334b5283b71876028437986f111d223ac499892312ee0304203d19d0199100668e83cb10da05145a38541004e20d44d3830320c240fc47689091266248c4bb880928ae18f468e842d079621b45a389a7060616ec06189e7023605ac20040c1884a109c0609628880353446ca85bd018106ee68e83cb10da)) (q (ReplayFast.packedGroup 6 0x16f484b8965145a1c343ce804711022d3433196bc8e8b0134027806700d201ac0258b230ea61d12443c04d009e019c034806b009608cc591881316ba1d4c2dd81d10402510491b8a3512da16f484b481384020134027806700d201ac0258233288239ec5b095671aae39ec5b088a511ae090459e881316611d6645288af115a229c59e8b4d16c2198c3de933a8e8b16f43274233847616ec3ac888716ba1d6c7ac87452c3e1fb411988d9100d07f6aa281fc91b303d42f748878eb6331499e8b4d168217d46d58b448eb3139c5a2875916ba33145a6933d0bea2d023acc4e7100d16ee026806b009e01a40258067040251042dd8b310eb22d744438b6111be23645a848df86e6077c3a990cf1ac2425a46cc75916ba1d5c39084c9284e2d0244fc8cb1bb1221e2dd8b310eb22d741b9804d00d6013c034804b00ce080488d8b2303be1d4c84b886192ca213c026806b009e01a4025806728821ba4516870f0952263c59c8303202a0c7c7458b408eb31d64419ce7b16c11d6610085bb16620134035804f00d2012c03394410eb2204c7708b3c90270f541b58809102322dc4559504901346a4ad1475980d601a4033804f00961e74ab387590e3d16ee2dd8b5d101239ec3af8cc519a62d845a688b7167920262dd8b5d1cf609045b046a7916a20445b045bb8b7a1a9c40485bb168a02e44098b3d1062023c035806900ce013c048804b009a2ca4b638b2319b628ec06e8a7712560432409c6a70b762d1427388310476011c5a680492d7a31ac66d8e750d4a4e8c95448098b762d144048b61114e22d44598b65167a2d34b9f86a32a4e4ccc2f548098b762d144188811167a0fd4023832b169a0e04b5e86630b96139c90484bb23591a9e353880916c20cc41fa8b3d102322bc407c84916c9202641888b511662cf45a6832f06624fa41f8847b1d1e4a9cb5e46a790621a9c3a996c716a11a9e10086a716c20cc41de83f5167a34f4ad146a7809a01ac02780690096019ca20883914de347419883bd1c3621acaed8b508403212c5b0876104021a9c1208b5d0e7e2d74b6888078b762d1239fc0471699193e32788388d4f2d843538b3d116a22dc5ae8cc516991a9e4528d1728f22d72100c2010d4e41bc5a8470390aa2d92378c373114e2b7a353cb3110962d8435382070de2259441a86f990b22ce2378c1df0126023c125837116511a9e3b08abe84031d8411d8a6b0d4e080410281c900c60ac43f094370e851a9e11d8a6b0ec215e43b0871b0a8f1f8442b879b0a8e4a6c82b464f99ce425a2efc207157d16f61be8b288b7717fc594458798ae4c34b034571970a035c62a8605181d15be03e83732059138604085cc882f3fd41058d6b0ad6135a20ac1a70db25bbc9e642d7871a366a147c28f0c861904484428f90da21a41ec87a91211095603281bba54e350a06bc1bb23ae035a0ddc97b04aa30e406b8f4b17fa2e140ce91f517760a3c9e485cd017206ec78a428f81ae2e149808bd3060239ec62b8f4b17fa0f541b68c39033a138462891f504762b845928b65185a3ddc16b828f23a241346c080c515122a2c20a841711f2119470c85cf05d64b84254897f1302243464085870f4a252a270c0d71e9647d45fe8e7b18ae30e442b8f77170a09540ce8bbb06da4c041ea904d0693216484f42d781720a3e73d8f7701ae3d2c8fa8bfd18ae09545dd93012b6a2f4a12acd1101ad06ee06b9301210a2f4a060c98705d501f64c783cb060600c4056807d002631545d0951b18864dd418e80b9062a36ec8438c0e80fb00c400980ad18aa0c5411d828f00fa06ec8f99459069101f6147823b0062004c0568c55018200a441a89a71a3a0f2c42f830318724e745728b4710da0a742a088ed04aa24cc4f382d700fa00240db9378837700c4056801318aa06ec1818013006202b44c783cb063a28b468e8c550172431401e879d10e22e1431880c9181e36ec62185d3270a12a4b0f92cb1895128e862805923e10a3e01880ad131e0a3c7098b84851f00c4056801318aa06ee1ba8b84815b06ec0568d1d0796004c018800b23e621b44c7831526163eb4001828f09c106ee0568d1d0796004c018800b23e621b44c7823b03763dfc203c37506de2dc20ddcd1d002600c400591f3168e0f2c436854101820a740148835134e0c0c47682551266279c16b842708262bf40dd807d001258aa16bcd1d079621b406089a729a236540db861500f902b668e80130062002c8f98b47079621b42a080c1053a00a441a89a706062c745fc841329a236540db813b121223b44808a4f142a02b44f38615208e01f411d864e815b0a7438187890f5901f60608d1d168e0a741e5886d0a8220d4014890912ee24144ab88ed1266269c18181e51c36515c056811b00e605ac16b400b802634741e5885f00164e1c03e80030476101c2518ceb161a06ea251cb77093b181c61044078016004c42f9387000634745a3879d01820744967871f1a3a004c42f800b270e236203ecd1d0026217c0059387168e0f2c436854101820a743ce802903a200c441a89a706063e9461a8407144e3e34605890912ee01f412a89e70a8630fcaf981d91c361274a2b407d862a08ec9b0400b802601f42518b810016004c1e58d1d018207440ef8c3f131e0c0c5408371063a02e46748f81106a15c42b78c290c82) (q (ReplayFast.packedGroup 6 0x222a07fc01f165a1ed45b0877b01fe126c46d873e81ff007c59687b516c20bf43bd8041166a08cc4188839008e1d345a68b51218a33cc3ce8b3116522d8c41a824b01fe266c7f78b648937007c59682fd00822cd4035806900ce013c025804d14de29b4516807d19de2cc41c68cf304be2c8c0e8874d19721e7424d921d0f9a1f8c6378b648f6b23443da8cfb07f2007c596877b05fa352c6e547b5803e2cb446887b50e7d221e0fc832a8e8b229400f8b2d115a22bc4538b4d167a2d84353d0c50f6a1f0c67d432f8f9a00f2047c6a716790106403873f00822cf41978b310466007c596808f01222ca43028b4125125d7400b82250e8a2ce4220885506a62d9406e88af110e270c4e089291a3a043405c90f116c23a0c73b48879662020c407c84f16c11d1639f8041167a0cbc5988233077e1d1435395a28e8b0c0c4e189c1132220d418e971516c10106403873f00ce01a4026806b0096013c3a2801f165a0e1c0208ed3101e2d8446f8745065e2cc400f8b2d081610bc21d929f16722d9400588a7152246ec3b782fd11b634943d98b58901f203c3a2c047169a1d1444348df803e2cb41a6834b00f603d446cc22522164f1a443c01f165a0e1c59486050bfe2d045a2877b0b36143c5694745809a013c033806900d6012c5918047169a0cbc5988233003e2cb4217843b253e2ce45b287451da61d34373859311b229bc65d8b61110e160401e48d98b2601f47e28b61110e1a8434d8b450b4a2d22443c8db0db623645944745803e4934596473587064d42197c01f165a0e0c119808f01222ca430386050bfe2d345a08b452eba4a2400b90a7263a0894224840b253e27fc5b28b3d01ba22bca4989c31252043405c85cd21e20cbc95b832c846708cc39f46f98fd65a9a327c8db05fa29bc5368d1d19de22342058d31229e12140d383bd2dde21ac39a85bd8ede35ca2ddc8db05fa204c1fa81f51c5a119e78d81a91a965bda13fc8c9087631fc888423384662cf41bd8b2884672ca400f8b2d06ea18145988b41040335147f3401f803e2d742de823300ce01a4026806b0096013c1008ed3003e2d743a885bb16c2229c65d8a7911f209fc3e78b5908ce2cf4ad183c50df1119e119806700d20134035804b009e0804769827f0f9e2d64049808f003e2d743a885bb16c232ec53a88f504a2084459a88a708ce0e04598856f0df1119e594806700d20134035804b009e08047698093011e007c5ae8751046616ec5b08cbb14ea23d41288211166a081c53b892b114e193c0e8809125ba2ce42b78b3106960d3c06e810d0172119a13fcb29003e2d742ff8b4500ce01a4026806b0096013c1008ed30126023c00f8b5d0ea208cc2dd8b61197629d447a825104222cd44538edb0cf6081c51e864f03a217ac2f684cf09be138c07a8e3b01e6253c5ac827f039d16ee119801f16ba019c034804d00d6012c02782011da6213c4258b3928821f3c2dd8b3d115e3ab467888868b7708cc026806b009e01a402580670b762cc44259441003e2d741008ed3109e2ce46498b350ea2023c04891e30702204c05c81d1212e258c4b58a37125638bc1038745069d221e0338069009a01ac025804f04023b4c00f8b5d10c31d4441c481387ea4e822ddc06700d20134035804b009e0804769801f16ba1d4411d83150b7629d447a960b0466007c5ae823b10262d34985893e9027007c5ae880f9652181458f8b408b77007c5ae83150466019c034804d00d6012c02782011da61d4411d8839115a2d34426884b109e2d24a208b39060616ec84b960b03a21ef467245bb8466019c034804d00d6012c02782011da6007c5ae8751011e02444b2896312d6298451b892b0b4a167c71d8b451682133c87885bb0bdd1d1659480dd02190b564248b60846708cc4078b6084672d9400f8b5d046622d44598b3d169a2ca4125cb5d0bfe2d142cd8d050d464a1c665952702f2253a119c01f16ba019c034804d00d6012c02782011da61d4411985bd107108ce00f8b5d0b7a08cc5988a7911f229d447a8b6500ce01a4026806b0096013c1008ed3003e2d743a88093011e09441038211166a379c59e95a3078a0532119cb6500ce01a4026806b0096013c1008ed3003e2d743a8856f029b215459c401f803e20ca041c3d52b45007e00f8a5d1679007e00f83771651007e1198b311022080411d824b2b46524c1de83c508162ce400f8b3508321c0a00fce33010640bc69781c9046a5b74a2382d50776216c0a6801e849708cc598881100ce01a4026806b0096013c1008ed30126023c4e189bf12ce33bc3a2874b0e9e2d4468a8b65102636240e88b350422092a409c06700d20134035804b009e08047698ff7288236246df8b348e8b259c4948b3100ce01a4026806b0096013c1008ed30126023c048909704a207441038211166a0e14663832f0b77037405c810d165108ce408806700d20134035804b009e0804769823b062a0dac1ea95a31386259c1198b230e9e582a119c3d506d62044ad189c11a3a217c1008ebd0c62358c86588c32d0908064438b61009a013c033806900d6012c1198b2310262d743a985bb03a208043a28b3106e6218487c48d98c0e18145a6866316811d164438b61009a013c033806900d6012c1198b2310262d743a9820128821ba42dd81d10e8a22943538b3d07ea) (ReplayFast.packedGroup 6 0x216457c41ed807600e40238b1d114a3c6458887b301062c1441c874b0ea215e438f8aef03da166c25e895b01e65d746e480168e8b1cfc586803b0072011c58e88a506de3c645888af52b42266c4cf89a1131e28f453c8d4727ea2c643a587b3119e1c7c59081d1169d1cfe0238703963a1ad63038aea8473213c57c40478e0622fc11c8b11114a39ec46b88d5161a2bf45908b25007200d401d80471ad628fc4b689a126ca1ad4577930115e9011e01b874b0e9e2bbc421838b15d62bd40ce8419008d1c0e45f8b2504722c44452803900762bc446b88d515fa2c3438187cf16321cfc6b5874f1a222bba39fcb250e4e00e401b8a3f147a268454a885915f2281c9358b091d0e2bd2381c6e7007200ec39c8a3d152a3ab444580190d021d1211cc73f0e0608e44528e7b11ae220c01c803b0ed6330c00380190ee61ed66a3885916311dce3b58cc3161a2bc457e8b211472347478686370e8b216c58447038e0639ec59047038e061cfe45f8b248e071c0c46a8b0c8e072bac381883b15d11c0e01c80370076210c6c48355071e2bd457e8419067e267c7348a3d1386351c69b8b190bbb216400c4239847228a457842399cf62c8445f8b250e4e08e458088c3161218f42ee88d715f9177673d8b21006e3bb44f88af4847339ec5908773006e210c4f895a506aa2bd4ad08afd06023bb44cd83d50c62263c713423390922c920a6c54303ee3c7207fc8491641020e04980831639024e0498cc3161a17f4575409381061ddc58e409195de43ec1b88aea811f2c14041c5ff15d501ae185922e80d31d844654067adc23002027cfb3175d01363bd921c809739ec614404191e20f2c54289912b39007e0208b5d1066007c596804116ba013c1c88b3107162cd41808b2906aa013459e804b07aa020c4e189c11322347418e8e0301722a8c5a0404f80822d7400f80971659013600f8b2d00823d2c5ae404b80822d74419804116ba007c59688111e962cf2023c35727dd010639f804d009e019c034806b00960244591808f0e9a2d5400f8b2d0b36010459e88db007a1ed4b0f404184722d84047859b0e96010459a8233012622d40a6804716ca231442a881d16721e74959404784722d8445a804d009e019c034806b00960244591808f0e9a2d54023820700822cd411980ff0832270c4df8e6919de0cfc6d680dd0cf6177478f8b448473213c467801f165a1a9c59e8047040e010459a8233167221247848b651cd222bc4e180fe829b0134027806700d201ac02580911646023c3a68b550f9a1fa45b288af0e05023e0a6808f029a08e45b288a5003e2cb44248b611166092c5a642398e8a0536026804f00ce01a4035804b01222c8c119883914de29b45168d1d18ea0534a2086e90472216c4278b4916c20504775870b251618c425485cb16811d6646d8489104a069c2fd4239809a013c033806900d6012c0488b2328821ba468e8047040e010459a823316720c246f2833d13ce2d9474880dd0b4a2d146828849169a010c5b0414d846620e45368c75008e081c0208b3510b2214459c8de516c902460208b350466007c5968093284e2d043ac8b3d011e02443ce87bd0f7e36145b0880925660f5459c8b3103f203549fb40918eb2023c59e880f003e2cb43b78047040e010459a8233012602444038b650472102c23189c31cd23c240a648078eb2023c59e801f165a1dbc41a964084732314b8491110fd2201c11c4759803e2cb440788db0eb2092c5b24759901e509c5a0801f165a1dbc46d82fd1ae61d6446f87c11b0a4a9c49fc1a923e124ae5378a6d1a3a33bc4358e09195523a640086e491bf236c00f8b2d05fa011c1038041166a08cc90e8d25104e1f34729976b16720c242118e6c906b011c1038041166a03fc20c94cb1385203e5a6801f165a1dbc300929d1681201e0e4871e8fc7164c69386da8bf7164c00b42d58cc23a3a07fc041166a08cc04980910832118a023c01f165a011c5aa80ff169a17ec6678b4481ff007c596804716aa1da407f961f0e8103fe00f8b2d008e2d543b48c6116ca03fc16a88db167a340438142d5808e2d546308b650b3603fc16a87cd0e062cf43dac1a7165217fc37186a516891c0e0208b3504661064a498ffd11190b5600f8b2d008e2d54989880681ff011c5aa874518c22d92023c04701fe2d343a28b65114a007c596824b167a22d416a424b8ef6166c77d8daf007a431417e87ef002e069c83980590dc103fe3a28b6511660b52023c01f165a011c3bd80ff169a1c0c0238b3d01fe2d341258b6500822cd41198093012229e447c8463081a0532381c2330c0220e45a0874d253a2d42125c041166a08cc20c9493137e33bc74b8df31692215c5ac40ff803e2cb43bd8b3d00822cd4119859b01fe2d841258b650832524c4df8cef1be6212c5ac424b967a007c596877b0b360b5407fc233003e2cb407f89c3138226fc7348d3f1a3a33bc41c824b16ca231477d88551b5e2ce436d863112d1092e3a68b5100822cd400f8b2d083237cc6558b590e5a1ecc8f3964081ff010459a8233012602442318fa308321c0c59c404781fe2ce4407801f165a2ca4119824b1072011c302874d169a2d045a890c50f82126e95390ca8497007c5968b29106229bc5368d1d19de011c5a688db007a43142cd824b0f9a1e745b288691576))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x139c66d8c6b1cea1a9498393a325520cc201bc03715de1c0c586823780de2bf40028b1505fa236c2cd803d2c3e069c251823385c21b8a01bc03700762c743a98185162100de01d8b1d006e2c840378afd000a2c5465d8839164a22944598b0d0ec2166c3f4973f113d047e068811f02b900de07f8005162a00dc67187bd006d061607f8005267a2c5201bc03715de01bc57e8703161a050646986a6806f01bc57e8703161a03fc331884f15f22c444258b190dd200ec58e8039006a1d4c575837d02822bc4b7b83f510921e745928037049e07448b680d51a9500de0378afd007200dc4b28963145a31d4386926b03a24e8457a414180762c741be8b110ea603fc18181df010640944b24083962200ec58e875321f501be01d8b1d02822c8403789a114f2020c4578232810703fc0a08b2100762c740418aeb0c0e2c343318459000a061458a414181fe00ec58e808315d6181c5868459046e001458a814100de268453c8185a7aa17fc3a58b050b9a482427396d3235901be01d8b1d01062bd41b18039006e01ba0a0c03b163a020c57a8363007200dc318806f00762c7422c8237000a2c544cd8d1d12d221a457c96c710b20502041caeb0b7600ec58e823901062c940028b151a0a1fe40c2408380762c7445786b515de0de40418b050e062c3407f975d000a2c5401d8b1d09ce31ac944933d0cf6005c58882310ea64ffc76d470380761c0a35ac1e715d616ee5828445807617fc58e41e7800a5a2458a40ff80762c740f38b0081271a94b0f409185fa1d8cba7406d85f63c6a023d61f262900ee01d8093160900ee00287651629001601d8005209200ec00280470dce35645884047991a28fc4b6804700da02440368c8d147e268401d8005108a0d541c595a080db00ec0028af12ab600ec5788c8d147e0014577806d1aa62bd2036c03b15d626844b68039006a00dc1b2833d067e093c18481d100323cdc57e841900d9011e01d80051ab100ee5758b1d008e2c9401d8afd0c0e2c3442a844515f22bd420680fe888b020c5828005163a011c59284450d625aa43f8915a888b2c7401d8afd000a011c59285bb10a62c240418b05081603fc57a844b088a112457c95d7002e212459092f119ba2c3207fcb1d0d6a2c740028047164a16ec01d8083160a1a8c42a8af901fe00dc01c833f1cd2270c4cd8d1d15fa08dc4b483c50c622b2c22f403b800a011c59285bb01062c1401c80370d6a1a8c42a8af90076102c21d82a315ea21242c9833f1642266c03e966b15e100ee0418b0510aa2be43519527000a214458c86ef007200dc01d86b12d52212400b87cd1642069c39c8a39147e01f44d08af11a6232d47288af48d6b181c58646b18d62531a2ddc36906ea0dec1be8af515e22bf45778d2d263d011e0238af515d60da435a8aef0ea216ea35ac3690e8a1ad22ddc039006e00ec2dd8d470e6e2c64415884b067a2c844d08a7919751d1601c803b0e9a35ac2ddca3f147a268453a8037007249ac57c8cbb109e2c82023c03900762bac0238aef0ea20df42dd8af10c0e18145868b010e8a2c4478c88a7115e2c8457e876b8cc659ccb7b4745a7b22c7c26490cb26362c8431881fb114e3d5ca0045bb95d60df43a886070c0a2c3458085bb114e2c8458f884f16222be41818ada8b772bac3028b010c0e2c3401c803b1e3220e45888a6f14ea2c7c8658d1d147a2c8431888f10e89011e57580390076011c57883750b763c6435acb110c0a07b458045bb800a229c45688af16422c343538afc808f011c2dd8083160a00e401d8607161a1cd49448b11266a3c641bd8afc8b77229c45688af16422c342dd8afc808f0e0c0418b05069a4c7403d80f5002e03cc27486070bd61a845864005800a011c58e88db04731ad45864071871a221c3b781f907e632ba005c7bf1f2900160058af1008e2c74452803900762bf40028b2104722bd41b18f19162201c43a5875115de1ef446781f90a861dca038cafd008e2c7411c8af506c601c211cc005164222f40028b210472011c5928b1d0ed62bbc3a8800516422bf4452803b08264fc4822476b80162bc43b58b11000a2c840fc8877275d1dae57e8047163a229401c803b0ed51dce586860116011dae3b98f18800b00145808047163a079e3028aea80e3011c58e88a5007200dc41c8a7514da28f463a92bb191900160238b1d15fa229401c80370076201c78c8b110ed629b463a800515ea01be92a805d08322be4036c855164900160238b1d007600e44528f1916221dac53a8a3d11ea1ed44d4800b15e201c40378035000a01b439a8aef0ea209441278c8d05d220ac37781e71632254c4ac885110b225bc4f08b252266104c1e283b0900f2bf43b98b1c8f6b011c58e80390076399469f87b516221d346b547b5808e2c743b5877386f62baa3b5c047163a229441c873f8e964a72005c047163a002c59288531612231446388bd161a2bf4590863706de38145428d3f0e7d002e0238b1d00160dd457541ed8eea4a72005c1ed15fa00e401d88db11a22c34590873f14de29d40058a3d0e8b1ed457c473f807600e40238b1d114a3c6458888390c021d2c94e8b0083db011c58e88a5007200ec1b78f1916221cfc5868745119e2c840f68b191a8e28e468e8e770c622bac30290cb160107b60238b1d06de2c840f68a6f00fa) (ReplayFast.packedGroup 6 0x18b44578c2b108f212461641758ec21fa4034933080cf05d45d6884717262ddc1b88e7b185628846ff888300ce308c4288ddd184e2abc67a888882eb3ba451088bf17de05d46a98bc482eb371400c8175184a39ec6158a21118230844238b93116e2dda6e2ca21073a371245bd557222d05d673d8c2b14422304610875f02ea090445b8bee9bff019c4238a211726308c45f874f207528860258d631841235e9e685930b32465400b404b8d7a035c4238831009630ac45488d70032001c5bb80d700ce308c418804b185622a41208c2511ae00644238b93158a3ba45f7939528fa3c941bb899da34e1a1c34486470c922cf246bca5d11ad23fe45494f691af035c418804b185622a40338c231ff230044238b9317de235c5d681df06d60f5442c8c271f721ba45108e1a91af2fbc06b8831009630ac4548241184a37644238b9300ce308c3e790d51cbe2f12423c8310096235c4ce96851182035c6158c01158a1de446a8e4716ee2eb40648f4b108e2fbc1c58dfe91f723fc44348d791f6235c6888bac91af26743188ac52d22173461580b911ae22fc5f780d7260237fe57c8bc4933b23ec6888bad114a39ec46b88bf11aa30ac5f780d718420f5473b8a8b11f22ddc4ce930101f537f6951888c9bf31f6c44640679ab223546ae80669bb321646134dc5910637726dfc88712be08626dbc365191136c672e879b0e7646aa6d0cb1f1011366e67d96f29b2f42c46358cdb0ec21facb194d95ace638726b0d3c30d59355e1358269164535364e981689a7b05e41a64d37989230c45be8b99272a2fd2697d2730bd9345e5b88b7916da2df46798b7699ef03cc90c47c7888244320a6c7751a9a1f1c0a64cf38422338a4f6c87713d933c620593f099d707ac9eb4ce784da285a672cb7918262f1c0738e168e4b19ac3e184c5291115766a588811e3a0bec8ed40d987ea0364440866b1fcd14ce2658724832b3d34299855d101e0652060c0790181338e74b8e6b22c50f4641e88d51a2a0f4266fc05f2c620aa46574cdd87064af2669d68b2745333e2249176999b0354a9c8064998f371cb0f9245002d002e0fc838300164852392c7bf0e4932de5708ad10f9e2b52648c1eb05ad323e5be85ff182d323614d8c81828e240263ed2d9280131ee25b886898d331546218ced1895319e6298e1b187d3186463843b11452d96053898896c35cec84c4b5d8f4e1e944044b59986a306c9be867d10a630a25aac6290c4a259c31c881096a317f46174b4d91be221a5a4cf7b180d2bc65078a851526188c3108b1315e126f61ab82991cd226f25a2c8bd10112d0651c8a3d1a3a2a5492c8c83167b21dc40445bb8b7630ea59cc7790722563a147d2e5090901ae0738365067d0016002806a803f007c1474ab3803e2aca4fbc01f13ed2cd600f91ea9663001400f8db0965b007c86e4b29800a007c8c5495d800a007c4ae4b25800a007ca724b23803e00149704b21803e00148564b1f803e0014baa49b9800a007c4dc4b1d803e0014ba44b19803e00148514b15800a007c8c64b11803e001474e423f800a007c11f4b0d803e4eda255c01f000a12aa584c01f1f9d2c1600f800528e92c0600f80052d05296e002801f14b527ce00f800513e52bf6002801f22a92be6002801f20d50a86002801f05412bd6002801f1f552bc600f95dc95df007c002965e95d7007c75d4ae3800a007c79c4adb803e512a565c01f2c791ebe00f87ae8d3b007c002869c937b001400f89bc9577001400f9594954700148034a81803e00149fd4a7d803e45c2528c0052949293e002801f29e10656002801f032928ee00f80051b2d23be002801f11dd28a600f80051c01289e00f800526bd285e002801f1fad0a6600f8005053127fe002915893e3001400f918493c3007c96b49dd800a007c8c449c5803e001495f497b800a007c7d7496b800a007c7e14967800a3d124b1c00523ed254e002801f1df1253e002801f18f5252e00f8e7e922f001400f8fb09223007c7b0490d800a42a2484c01f000a3fc2483c005003e43f2482c01f000a3f7a480c01f21c923b6002801f1f7923ae00288ea801f001400748e3800a238a473c01f000a400a470c005003e402a46fc00511cd22f600288e0913f001400f8c66910f001400f891090ef007c002890c908b001400f89169077001400f890680f3001400f8078906b007c4764833803e242202bc01f00ad204600f8904901f007c6404809803e2402403c01f15c51fe6002801f1bfd1ed600f8c908ee727143a2cbf120462fb2381cd852d891ad62c086ba8d4f007c0028ac117562e445f68c1d23262f0a2ddcbb3173242bc624456d800a488a07fcc3f1816311c373859f01fd128e3f896a8888b1d84b684239869e37e41a54237a54e39f20ffd1af109247d20f3cbc7177e22dc0c2ce7b17a103fe5f28bf9173a418c5e740a7a8922f92047d4391895020e3bd84fa80df31545f28c47187e2f3c37384d48077485ca23403983060eea01bce4903fd00d600f8005134e0c246378b1308463fbc8b291810ada3ef403c80a9014e25dc4f38f3107720a44860400580762c74047800500762c74575837d06d22bbc0f38af4800b00ec58e8239030a2bac11b8aef162200dc53a88f5006a00e401d8b1d0ea6093c0e880ff01062bc40378afd000a2c540248445160a)) (q (ReplayFast.packedGroup 6 0x24bc73b8a89144a29fc4e38a851322223c20e82cb07aa012c004830502320c7418d8625019a075c0ca477d96a61f54622404b9cee29fc4e3888f083a0b2c1ea8947110e24bc4b386230bea240c18381188027035c6b1885f0bca000c1ea80852602004c4618b7317825aec5ab401390be358c98080d70bca000c1ea804b04ba004c00c8d5d10b212dc85580b68097217c6b1877d2602025c1aa85e501ae000c6898859253a12dc7c180b68007358c042885f17e22fac5fa92f701ae17947238bed1cc2000c6898e490095000e0428beb0eee358c5fa8e61253a2fcc5df92f7171a1d3c001404b862a02145f587771cc24a7442f92f71d2a035c2f28bf1072a344c42c8bf718f6012c06b4e61810a2fac97b80d710be17945f883152602001c00c885917ee3924730804b94fe33bcb95885b009539866ae8c7a9c93216c8834e479ac657bc5f8401381ae217c2f28315073a001c009930115222c6a001cd6310be179406b8003003221645c68bf504220d6406b8d6310be17945fb93811dbe19ec12e8a3f0bda2684a0d4e298322107471e4e2787aa22ac5428a931cee21ac64b864316b936f67e58af89aff2f0485f8d1788322c5264bcc83200a21da5b3c4191781027e04f833a82b7018c0ad4a65802e1a84af8499590b22c6a380c31f131a26544c488f70e02171a042cd630109295e18084192afd23ee01580270b8d1dc647d80248e932da4adc8b8c8adb13b43a485f281e3285c2b64085a5ee03c477380f124ce02148598a57010a191406b956b0ee2019c3409203003222a473b860314fe2164677950316f9295eab580850c8a035c3b880670d0222a452b87cd1d4a0f548594a578b6242c47df477181e2021406b88a90b62230c42d812f00321dc400346a799de271c44786a7111523363408cef138e223c1658b530c4605ac4dc46a785961884311816b0ace26e22fac0a1026e046208dc11b125e227a280c55f0d9103c6042952f10be140452e8ae901e202142fa835501ae16c446180670d0222a432286a700322c6c84f8d3724060c245498b71171a39a46db46a78df61a042cf88a90c8a1a9c5488d1d13ca2d9c8ce86210c46180c14f853902722a9c5b48b351022345c28980048d4f21642364501810a553c04285f5218602142fa80d70b62230c03386810b3e22a437385011dd21a9c26a8019211a0994421c859096d1a9ea9780848a0302142fa80d70b62230c0338a5d0a0242ca337c85918f517d652e876501e2021406b885f0b62191409785f50d4d1406337908c81e316c4280885b00ce03c404280d70cde3d2cab6450181e2021406b88a90b6200644668a911086295c34085011ff1295e06b8f4b1635210e04280f101ae16c44668a9111520974589957281e3021468890b281a7034c46180f11fa919be3228e771b7a54ba042c5b11f760214280c765118502163bb8d1510be29740429301172a210c1c28baf192e2de498185e517e220f42d8806714ca167c2ec8a8513fa26442e38e29095207440ef91511afe30ba042cbc714ae0c2400c87771086389c5d783911a2a16c40978c3110be29742f2808510b2472a042cbc714ae0c2400c885f0b621ddc7dd8d151c4e2ebc09788c30cde299406b8a5d17e210642f28c59197e484c03280850f3a1ecc6608db4810b210c38e871f097a07cc19381250a02021252bc5b10eee34547138baf025e230c532884307224ae45ca8c3116f2035c52e8bf1178e10641aa885f0bca39b46db8a571336347442c944e9c4f1ddc68a80d714ba2fc45e38ac9062a325c57c4e1197e217945464dab909e0f426a4c3110756238c4498691113d2c1e289850b04d22d124f6ce7b07a1251e64182cb113d1dc6af088c28d0b251c0d043d18d0a29743bb83d08d0b1a146b18c368d0b4bdc62b89ed18921a1462086bd1dce4c044028b9f00921ddc3b8874f1b124eb4a0c8859189e4c347af8a93145e3994b0490371ad91dc697b93010eee36246a4877110b649c24f6cb0713da2e7a672c9f110112c1e7a595e1160d27b63af823b009233945e89579068f20f41a388428abf157c4f64d4193fe1c3a672c3351dc22c1e3af83d0928f20ec4a347bf8dce471c7384771a5ee229446a93ac8e8b21645f346858ee2330c61b8b831aba538a069c7711b56034a11ace111a8201720e4c1c9046919f63df959e84bb2974027412b92e2227a027c04f25ee3ea2061c0c301962d12027c8530d0a04ac42d801901ae1d147138e47009e2c1c4cd89c119ca19f412e4e479a22216c00c868502560c24429874501ae104c42f8e271c8e0d7c724824126fe08447858e6d1cd2270c42b87cf28d9392671380068d0b392442b86849c931d1442980d710b6006420983c51c4e39249bf91bb1522347403e8e1b009e13bc9bb4e49a602214c06b885b0032389c76c8003009d391e5ca867d172138ce475973c8d0b30cc60c867d8d0a19f406b885300cd389e7138e3310be4bdc2f24e3394ba389e5678b589c3313a47a04e1798d6139c35796c090e721cc70e8ace90e721cc56786630b3643d46a54e098c620712701c82b060a0c1c387800f272138063368d4a99f30dcc0ef8cf915bd37fe3e68d6c9b8b21645ec4d8f9066261a272c4e52531354e1ea8323227602e438784a91b1d28862628064917f42c461248b78bee3042316cc2917de) (ReplayFast.packedGroup 6 0x30ac11c8813178a212c613806718520fd442792c917b60cac1c68dd2847330ac6cf88d307ea08e444091371e360aa40fa81ef1d3a2f141c08e4901621ae4413834f0e76486211cc2b11b3e21e446984671d3a352cb618cd5178a06a41c08e4926b208e4bb2950c9d3b212c61383f500ce30a442792c917b6119c6e9cb93192630946ca96bc88cf0fd42f081f508cd367e4258c272592367c0fd8f1b0f7a5bda6cfc84f17b60fd40338c2910260cac5e2838d1726324c88d8c249b1b31ac66d85cd0d4a4aa26a2cbdb18ea33bc0338c291b3e0c248b241bb8376127677c8c0083772ddc0338c2903761272610c381253e120c83d817929b506ee1c08f9b0376487c19580491a8a4ec4669806501025b0c15484bb1c924f347db9671229d06ee1f881bb260d2b8e2ff8c1092eb25d478b8ef918022b8c5f7835500ce30a45bb836906fa2f145c9846b9fce198472488db1d1e1b6c610846b00f634ae69584e086530ca42e64c219fce0bf4242929f2a4652ca571c0671d3a30a2327c7cd0c9d28663738925163925d60338c2913762eb218cc70d063221aa484c067185230442fb89091b1a3002484c067185230442fb8acf0936300234bc69718211fd662c95b28d2f019c61485f71d6a300234ac39d1bb90dbe6e9830b06710d0e2c082290fea0d0c1a94235877e0c0c1ce806718520dbc22c8235185a5c444c28ead151a34e408d845f08ba46c458f82bf123a20ec50c8ae314de1a544c789a70d2e0c744849285033606744ba4ae380ce30a411a8c2d073a1164b8889851d5a0efc1b78a8d1a72046c22e82bf08be46c441c8f0f15c62ca46ce87510bee308c612933d1801046e1df8303138627044c889a7063a0ec494282c502da028409b811a95c7019c6148235185a0e7422c9711130a34e45468ead077e0dbc8d88f0f15c6270422e8b1f057e25044bf8b2905d617fc02881a095c70efc181898f134e0c741d89285020e0b145714985877e0c0c1b78a9315222a644c88d3f134e23e4707831d10720ec4942845f23321174124813d057205844c24235846a3c3c61086a3108f211c6084f378ea2309211ac235031a3c3c61088c51a0d08d60338c29108e08d478fceed180108d660882351e2f3c3c610423580ce30a41b78459118a341406e8235178a166c8b7484780ce30a42ff8b768d2b211c78b806718520dbc5ed8303077e29bc4c7831d14f223e45368cef134e116461697110d2a117422f9285027a258c05090ec9e2f2f6c537807d1e2b21246154f0f80ce4342423cbdb14de29b403e8cef18562a344234f0b8de6237a77fc74d18453be60338c291ddb18145bb4ee780ce30a475dc8391d3b0dec5bb4d5f9896214c612489d9846214c621475b913a1d6c99e8d5f1f7e23047a34285850a0eea748ca8514fe39a4677888f2b9d35aeb0f92e2850b57441424a0d871a4af24fbd1b3175526763f088209153061cb6440d18b96173426280d100c9151617e85451fcd177617e84851a0648740bd961e83cf1b9c6b595b71b7d06163208a0c816f02dc97b8bd2816f06146b18e9d13ee079c5e580b717923a445c48b6d15622f1c4548a5d177e5644a3e8f250bba26749ca4e9d9aba27da0f3cee103ce3a4473d875f17a209047614e9196da475c5e393b31d2239ec5e8808517824cf473d8bd1010a2f047489059016d3a467a58e7b17a234445d192f70025079e5df81e713da23044558bd293ef2f04042818480973af46b783d51b02417c191882d060a188c3108ea5026e159c025491b93ee2144626891b1d2246bcb34953a93ef2144626889d235e10fc21e86ef22324b8c623491b913a46bca9d891b2a2e311a48dc851189a2124629889d10a646bc21a8be50876029c5e7953b0ab610fc20588a50e4e3a7448d95f310c61e9c5c08c87173a36dc4cd89a707660ec413689f6923746bc21d8bcf10a621246298fa510a23134614843517ca029ca9d855b087e102c48d4e9d90a621246298fa510a23134614879d12373a7448d8b811d762e7410883652dcd246e4298c291f4a3a7461a8b8112363aec5ce8db71336269c52283b91da7187c3cb4ebb871a41ecb31491b8b5a16ac56c826904d609b44b38ab311c21a0c0718193123634744f288710c4a0f3c28588109d3b2b645db83cb10e22a1453f898b134a16ac2d683b329a204541368b249d23214c6148c1b0b4a46bc21d8b5908d210d40538be52a7622943f78e9119f61f0ca5d4e91877a30a42058ad918a63e94745c98b11cd3a1e3de911b0eae07ec94b483f907e302a741c86b10e247cc42996a29d03535cb1d4a0d941e2a145064cc99992259a63bc3790ea2084441c8c7724a939fe27387611c825b4c07985ee9b3f2ddc5ed836928e6108c184803316511b1e54c88f90d8d34b646282f71006444265acd2d19691c9617d96ac8a5f0c046cf43f78b36233c33186e510f6212c1fb85cd03522cbc032852f0e4939be2cd94171b5e57ac37182fb034e5182730c76d0992166c24d850503ee012231dc50b0c761882724c3810b32164c94f914e9c8f166c8f88b578d723c6a48fca6d18ea33bc5378de5041200d2461c8db0ede0bf4ae1921c8efb000c06b8d6310be179444583150026001c00c959900ce216466080d71cee2a24512888b111e10741658085196e1df40eb8053033614020ebc947123e))) (q (q (ReplayFast.packedGroup 6 0x14dc2fb8c808aa3019c61483738d9a432c78f412585be5b92057c5a913cd00c601888db015e20041fb8c2b06e618c436d80310cf6049424ecc2d0fe236ba092c031015e0fdc61583730c6225d446d87cd00ce30a445388e9024a3b6a1fbc8011006236c3e18d4b19f619a4ba84373806202bc40188db00ce30a41b988a7185a1fc43f78daf002e154402c907286e725d401880af1002200c3ce88db00ce30a4a0081250dca15d437180592bd10496057803100ce30a40d481a71b0a587c09240af91b600c40338c29218a2e4c0578751184a587c0d38d0700ce30a48628b93015e1d44612875318461d2cb3f8696815f1a5431883f71856166c46d8067185202bc5d6837314de347403e8bdb093a39bc9538c2d05f6229c43488270eda210a1b9c3f71856019c61480af175a43145c9837311b632ec6168e6f1e3d1a561fb8c2b00ce30a40578bad218a2e4c1b988db16ee1b4c34a8cbb185a18147378c008d2b0fdc61580af175a29bc03e8bdb0da60fdc6158067185202bc5d690c517260dcc2cd88db00621f3434a94a10db51b4e5bb90c51726019c614811d0c9d0fde0338c29015e2ddc1fb864f8c0a30022dec2fd0b7911de7f7803301c21ed2233c30122c905c60b982c7147500c60b888db006210d62cd876d10390a063a8935d0dde229c4928edf23763d7c0b989b8806300c4140817111862e4c0338c29086a1d4408e8c25180242c445b443580ce30a421a8c2b0062236c14081711b0a06a42448d2d185a229c40a879d12ea119ca004171984611dc21a8c2b015e2eb401e8b9302e229bc516807d111237645ed4171886a30ac01880af175a019c61486f102e111de0338c290ea6193a140c59b077a236c23b879d00b20a0461195c11b090a06140864f807a2e4a140c435185625d40188067185202bc5d6875303be44fc542828110d511de1de8435185625d446d803100ce30a440e88230e9611f417b9111185a229c69084678c621b9221ac03108ee236c327843508ce1b4c40a8488886b193c46d8b57086a2202327c8db19f6199c2cc87c31aee208a23bc8db08ee33ec33385990f861b8423e882288ef236c11c84671a9620547be44678b32236c93a8d9b10364e2a11cc8db16ae2204a868d4a8063019c61480af175a26ec2cd88db00ce30a40188c2d08ce30ac4538239081602bc5d686bd279a20943ce874b197629bc5368d1d19de31d4b288cab085e2f14180918122463e1c5768b2888cf08e4469859b279a2d5c21ad5c11a9510c62188dda8063102c21d843517b621245e28067185202bc5d68c2b0062266c89180dd1a0a3cfa11cc59b04720b44bb28846847311d423b86e2815f236c0338c29047202bc4538c2d08ce1fc43f78daf002e069c3718599101a4c1c839446791b6019c6148239015e229c6168467087e10f40dd8daf1082019c6148239015e229c616843d1b5e10fc0dd88db10be4f3477c86db08e6300433280592e0a0caa233c067185208e40578281914e05c661696a90fe502be46d897500ce30a40578c2d196a2f140b88b93050230943a88211107229d45368a3d18ea119c32786a30fe5193e45194530f9a4ea46134467881610d47d38bda8503236c0578c2d0fd25cfc0dd828105ee36bc4209110850302bc616973f03761fa446d8761104906ee46d85930b32005c9839527087a0bdc71c417191b602bc1258c2c815f236c11c897500ce30a40578bc51c920a0465d8a6f14da347467781bb05fa05c49e6882515c61d8c1ef85e1184a102c0d491bb1f22309a0ddc0af03762f12140ce490702236c0338c290e960a045c987510ea630946118cbf119635ac21c914e8503019c61482fd05021be461280711dfd02be11c897500ce30a40578a931a7e32ec77c8c01023a08045c9412598461d34612411d80ce30a43a88753184a4cf461140af91b6019c61480af0f9a222c4468c6f0cf6102c5ed83e307be2e4c08e8751024a309440190d72c3d0f7e17e838d090904963a583e311b608e442f806718522e4c3a88753184a308c2cd961f0fc235e402481a7197e1c7c62c966f0dc219dc0f98125050904760578067185208e44ba8cbb02e204745c94171871a193a08ec067185208e44ba8cbb14ea28f405787cd111619ec46d859b25d25bbcb0f811c815f05c445f859b00ce30a411c897508ce32ec53686bd14de34745718d45073a2ddc53a8a3d11b6116441293cd0f3a500443580af18463c8c3ab87b3172604766128edf184d02be0a38a2d062a2b146cf81d1053629f41ef9075136220a441586ed0dd624b445e811d01c2519c0574d9f99721d846124ae3877a4c1c43585990f3a4f3246bc7a9101d22fe17e8b9305ee0bec0338c29047225d42338cbb14ea28f446d859b108e5d9485886e3184a06a40d38edf00ca005c613851b09c6160a3f9cae316ed119e0338c2905020bf45c987510ea63094b638c2282e308e40338c291e5210ac6088cab0f9a05c414082fd17261d4445f42818e963cf20b8c067185208e4215888f02e232ac3e68f291822057c4ba8cbb14da31d47f7833f17b6081c3f98467002e10c414094cc8fe7019c6148cab0f9a309c8dd88be88cf019c61482390856223c5bb808b02e225d47f78bdb07c60cfc65587cd11b6119c612821117260bf42f088d703523e42233cf2901c630443f9833e8473) (ReplayFast.packedGroup 6 0x4cf408883892781044642c803101ae358c4218ed910be20142048a7f138e33bc5428991145e074caf095990b620cd41ce8347009e14ec0888baf159230bc5ca8bf116f2304c61983d503be33a42d291b30faa1ba43eb804b0e2247044a3897b0c82124c4e24111938e33bcacc863702222fb42d286a682233f5431b83d50d2a012c2fe8b97182a30f42d281108bfb077c5b485fd172114ee42f90b888133db44358baf07aa2fc21a3c75f2bc201241a3436b94d610241dd41d78bb64dc20e9c85910aa39ec1e8885b03a6075c1b58d6301ae0f4404296852d76035c04287650eee551c6c4972d1d490dae73d83d103ae035c0428c0910b62fac894838925ba5aec10395df27821d2c9d241d781ae02144558ec522522faa0e9c39d10b64c0473d8d6307a2021406b853b1d6230245c78abd00625a146018ec503a604449338ba883a7021419a86a717d629fc3608c7a822339dc1ea836b14fe3a9467789c70faa075c31186210096251c088851303a6238a35ac303022a262ca9e4695804e00a4191464f80322f92316c0d718a915f6289850b1689154678e80d08a870be415a449d869e392c90c4483901e48d2057c911060e02ba22dc219037a003470a445584761d448b9409f8146027a01ac41312c6116c497880f051a4152004cd39061200d400488ec889f104c45c86c70d7e2a32224c4e3002d003e0078950888f0c1c46f43738d121f7444542db83be4daa163c2c7137108d64f88c6e84630e04684848301ea41ea0bad4af2bad00c60188f1682974594514412d896e4922033c59b2be100c60338c291dda00c208ecf9f0b99034671880d0806330040188c2300731db486592a71cc21f042a140318072300443d8c2b12ea019c61480310c5a04746128bef0d7a2b143a686e7107229bc68e812d029621ac69087ab0f5218c44808dcd1d7e231461688592e21052e35e803100ce18b401c8c0110f630ac614811d184a1d34373812d17de0f14b29412d80ce30a44ba883914de347451686fb158a309c63d92371c3641d464641258b3623140ba411d80ce30a401c8c6b0fe503ee040839a811b38c4270403980ce30a43f98125185625d40338c290d4630b40188bef115e5d9401c867b025a1d2c0468bc501f636b45498a91153228bc68e88f902960f641eb8b770c0a300408e8b9304620bd43ce8092846330040338c290d7a2b1443486311202432c6c6853d18464b2c612414b90d611743ce82e30127207c3688820811b04b43a5806718525d940468039029617a40498b7718464a74327414b80ce30a49a38353172608c479b412d824a25d40338c290d4630b40188bef115e5d94046867b10723b6c0a58a6d01f65c446778859184e1f3c61282312e8a0d4a092c03117de019c61486a3185a22bcbb2808d0cf6233c0928bc5046a2eb498e884f025a535c5ed9243107108d60188bef00ce30a43518c2d115e08d2092c03117de019c61486a3185a22bc0928bad046b08d44278bda824b019c614803117de0d8c46786a3185a22bc01c867b1b5a213c5498bdb1cd234fc7848839040e1154096968f18450236046840b00622fbc0338c29024a22642248447178a2f6c184859b2eae01a45c98c25280622d478a4125811a0b6c0458189007219ec0188bef00ce30a461686bb115e049422a8c2306e62f6c2278235175a4a3461287510e6a2e4a22ac06718521d4c3a68b93262630921b9c067185200c433d808d03120494220874b0b360dccadd412580622fbc0338c29185a22bc2058125178a113c1b1884f0297019c6148c2b1a6a32ea092c03117de019c61488af08822f6c5468a931a7e3aea046c189081600e40188daf2eca023422a857d1212308c049803117de019c6148c2d115e19ec69a8ee68127019c61487530e9a2e4cbb18c2480731604092849d0072024c5c9412d972600c40338c290e961d4c3a88c23184a166c3de911b2b1656ca049c03117de019c6148379115e1f3433d8edb0ea61d446118c250126242201cc03117de019c61488af025a1f3433d803917b6222cb888a9911f2052c6158975078a494c22e879d06870b8c93c414b80ce30a40188bef115e00e45ed8235175a5a3c3e68067185219ec0188bef115e00e44458a931a7e39947348bdb046a2eb4611814b178a4cac1c18c250e9a53ac538414b80ce30a4611803117de22bc19a83631fde4fd43a68c25088a3cfa01cc03117de019c61488af0f9a19ec1a18bc501f622445498d3f0d2a00e42a887e1184900e60968343178a19ec3e6803117de019c61488af01f622445498d3f1522291468e8581184e052c4278c2b0d6a308c7dc8e1f0dd21e54b0f83bd04ce00e235ac0672d8d1a5e1ea8b150602467a34ac067185200c45f788af27e9052e0338c2900622fbc4578883184a1fec16982d927ea00c45f78067185222bc3e6874d1846213c93c8c2b0f3a36146da8c9f0c622eb4474814b26990d0e0188bef00ce30a445788830b021f3433d89751db61d2c1a18695184a5c4c3fd874d0d6a308c9a392950b3617a407984bd09f51a561148e592c3d0d0e2a88343184915460338c290e9a308c3f39765121104b644b8c2d114a1f3433d803117de1af40338c29158a222c5498a911a7e347452288cf185625d465d855118461d3492e8c252c3e1f8409686a5184e31ec4358c111952)) (q (ReplayFast.packedGroup 6 0x30bc73682e908be3dac3ec81910f522bd21c4c0030032358c5f880971cf60f4408892f701ae104c8fa8e95068e2e541bb875f0712541c5d7839500fa2a441c588910cf637b42f595f50bd90e2e3af8e7b07a2000c00c83c50f9a5ccc1c5899114f60c7465e8c2f01720744946962f195e08bc5b0438b8ebe000c00c84131cf60f440428c03078a26a454283b1193e39dc13387850f3a18c461985470b950e2673d824107a104466b18e7b07a209741c48a9325ee358c001811100310e2673d8d6307a20214601834717e2025c5ca83771322000c00c8e95182639a48cd8385175e32f40e88a7b1e4230ba088ce1101ad025e04b89ed1ac60e2c0888003010a300c3bc8d1501ae47d468941118222025a1afc07d1521044673d83d11ac6304c001801907160e44088919a868f358c5bc42a5822a0ed20ebc003003202dc184914d1fde4204a284111975e01f44cd404f8612064c0718421022a0cf47348918800729740888347009e000c4f6411182220a941a3835f16722e9a088c34706be0a944f6808517d62e9c0278bf503ae2fb474988c101ae044442c80b7171a084442d80310d16564c3a792ed17e50d7e74982a51182035c0eb804f10b2044405b8d4f17562ed45d98d1b1e961d2c5c382111da21a2c09742a5854a0e247748392854b29740eb8347009e2e9c3b980311cf60f44042834717d62fc40278bf510b22fdc97b877701ae1f3c204929d096d072e0e582a4868f0d1c22c835f07134bdc8fa435f918227b445580d6868f0d7c418838903ae39ec1e88d6304ba21641a386fb096e044405b84192b7e34441ea8ffa86bf39ec1e88d6310b20d1c37d84b7071e116408880b725ee035c1af91ca825704ac137438f9ac6013c0eb8c170cbe30c21a3c831068e0e2697b862c868f27b41a3838910b2357425b438983ae358c7df434788b2044405b841907122a4468e8a931cca021402781d710b20d1c1c7845110b6300455e8c09180e2ffc9d3886910d6489c7b394d30c860f5c186857c88a3216422c8111016e10641c48a911a3a31b41a3804f1aba4f446888bb08727075c7fd438f9106013c42c95490726330498b812e8713220c027811103ae2164446846d2a920e4c12e4347952234740428111016e1064441804f03ae2164434886b028e0f5c1a3885b2a8e300455e8c0917fe4e9ca6986410a26489c0028810868f2a4468e88690c621d2c41e90cb03ae30545bd88d516a1075e0278859022202dc1c783471cf621541e880d7096e3a4c52e81d717e655249e884190e9636d4661885b15e5075e52e85e51d2621641c78e7b07a212dc42a80d7068e013c08880b70a6e2fd40eb874b19861a9c1afc265025d075e1a3885910aa035c02781d7295a044405b8a5d0a6e2fd41af8c450faa1f5ca4f8e7b071e16ec65b83d10bca3a4c25b8ef30bb6266c4e08a91214a4b6c595846d061a19ec2f680dd067e0e245188a8710d218c42e685cb01aa4aac72d84c5011a1144b67806487131c34385823d08c645a48d883888a6f0d1c42c885501ae013c0eb94ad14ba1794749838f1cf60f4425b81111de602dc3e782110e9e2fdca5385db06be266c548833f205652c20ebca5d0bca3a4c42c838f1cf60f4425b885501ae0d1c0278ef30bfa14dc5fb81d7171914de2fe8e7b07a217947498859071e12dc027811110aa035c1a38ef3016e106472f95851b6a2234a698aab0c622a4c54885370b9636f45178d1d148a12a4435925d0f2a1c440a381b715b517f673d83d114ba17947498859071e12dc027811110aa035c1a38ef317ea2e64a4f8db5111a18c45498a911532172c51785db11f212a45be87111ac6092483b86a68bcb3a4c42c838f1cf60f4425b8085009e044442a80d7068e3bcc05b885b2a8e300455e8c09180e2e3c6028ea10e9e39c4a478c031472353c5778ba8868f17941c791d710b25a441e884b702223d2c688885503d23e841a3812e8bcb5a441e8804f1e9617921c7ca5d1aba013c1c78e7b1a220f440428ba90bcb2154009438f95d20d546ac88a51aba216c018804f10b2044405b884f1ac60f44b428085157a30246038b8f18062fac42a80d72a8e1024b5d972b19e61e9c7528a91105a0c2c18683d913ca15f43104347809e044406b8859016e0d1c7c18002868f552c2048bae809f3b8408883470ebe013c7614347998a0d1c1c793c088131a0498b8fea868f213c1e888550bca0902097c85b0061013e90597310eca1d9c41e8cc510b62294097884f07a2216401884b708120d1c1038a7f19de013c3b388310e821f3485c88550c590d1e42c83d1006212dc204804f10aa0d1a2a4c1d90af90d1e5428e69022207a405b80d71d220d1c1809648825f4cf4097808513d904be4f6885510be3b845f5885b0062044405b80d7198a300cb428e97152234740978f0d17510e26255889e868f458c19e95bd17d90af60a885cc83a7155c2a4879a8223216c42a8dab02220e24574811103a60cd442c82bc82230d1c42f8d6301ae2014088803103a621642fe93010d4e1a0401880d710be201425b9317152218dc445877d24ce27aa353cef3096e30bc6198c31172a075e3a781d68bfb12dc42f80d7100a00c42fe8a911a3a499c20445fd809e217c06b88051116330493380310c6e035c445877d2a9514ee909965a868f35740e9411183a6) (ReplayFast.packedGroup 6 0x2ecc2cd80691b5e4cb221fc6f9250630043a5843d1b5e27d421f88c90df221443f78593104a207423a82fd05f61b845c38df10ea235ac5d94c0184962e1c37c8ba3287e21445da88550d4617b45d285eb01ba133c59b8bb3265a13b44fa4b3784222cdc7b94bf9abae03d49df4bef862a0dd4535807d17052f962cf915323392f6e3a487650c9e230c2d296e6961317ac350819e94cf0c0c78246bb845e3c9a32fcbed2d421dca20bc74f082d0d661ac8a6680030c1400045dd905a197a0c8c7630bb903960c880e48c17182c35d46758c1619d242ec60b10b91ade30586b68cef182c33b46718c1619c200ec60b003914b6305852c8a57182c29545278c16149a098c60b026100c6a1a8030824f049c01845238a4600c232dc65b0061048e09180308cbb1974018451d8a3a00c2357c6af00611a7e34f80308d371a6c01846998d3200c232cc6590061195e32b80308cab195401846538ca600c2355c6ab0061146628c8030909b2134018485790ae00c23dfc74f0f7d26f620c89bc882f003420b492b914e24aa000c0011611119e46294be866f28dc19b435d86ba119a2eec38d0bb92c868f78b20950323fc5404bcf8c6e54d22a2c77b0a890d861b095b888d70e34235468d9c2e4042072c68d01c901061818040978b01848c34bb7856655925d6d6250e812e76afb875e972741443a44b0b93622c2a458c76f2c4118ee2cf863a8187009c061400b8eda002a2e2c8b10b892e06457974a96ef2d5498f44ab805612aa57ec02b15f92b6e0148ada96cb54dc3b34b61a7961d22272c76109c92d663b48c5e86af0d5c92d424b918e092a5aac8c51969087e043821e96a323248394b398702536a0aac05902a9243e73f890e966741a43af4b2b8fd24a3258ad3e70d8d2bce3358d4295db323c36847bb8f76590a574cd4b2e0922fe42888be95c74e243af4ad9a8c61dca562d6130d8d2ade99186d095674bac3684a6ba776193a534d5430c9d2976aa086d093db406437c49c5a5f21d9a4ddcfe90ebd26c67ba862c92eb2bdc3634895912a1dca4a8d0cd0ef9251eb0f91d28c5f18bc0184407880e24be5d3837b16d511560de908e85a30b441a940ad962602b454840038006115248dc0031d0524660018d3a9223000c48d40fb800603ea41fc003107d242600191ae91e7000c63448ed80062d62474c00318cd23560018b6491a7000ca2140a78006029a465c003156501be001806e9187000c88c48c180065b5245fc0031e7522e60019210916f000cb5e489980065b1a44bc0032c9d216e00195f290a7000ca73484780065482421c00320fd2106001953a907b000c9b94831800652e240dc00327bd205600194c0901b000c9ce4805800623ca401c00326c1200600194908fe7000ca0247f180064b7a3f3c003270d1f7e00192a08f83000c869402f800600ba3dac0031bc50e6600183988737000c1cd477d80062e723bcc00318691dde0018ad88ee7000c5fc4767800631321cbc003072d1d960018bce8ebf000c62947498006306a3a0c00318151be60018bb68da7000c5c046d18006311a363c003187d1b0651686bf8b961a9e25492ca8cbf1884313816d24bd18d65dc8637175d17f60018ab68bcb08547b38f190ad61f7a2edc00318a62f9c6209617173d03fe00180fe8b7716948a0438f871e20e22cac003186a314c5f292f11701151e07985ec8a6f279c80b8c890b5a22f48af44ef916a4f12236c00325f62f3cb238bf888a32f7c5bd8bc9172e0c246db44098006214c0188c1b0b4a2d646298fa50c410f460018c53189a30fc9ef9494872b3bccb078a6f148a1e545cd8c3d1c8a2ed21c9c00318a631346528c3e87232bdc1c7c74d24ad0e2e2ca84fe870b000c7a3419f8006067a1afc4a9166509761bd8b848483000c9aa41d7ad521ac43f8801681e31a8c1c382fd0876381ca9386b11ac9035e3f491d2815702ac289850b01e1034e0018ad917ca313408b81130af902de61c93db0c59025e184914a810b0fd480f92068033476c440400394ba000a009ca170711000e009875f1a2a000c00c80d31ac647d400380d71cf60f4404280030032034c04b80b717522fac03e89c11d822dca05bc0132bc2358c8fa80d7000639ec1e88d130481004e0018e7b07a2034c04b8d6325ee035c8fa81d7260202dc77a81e90482579400991248483034c04b8d630006006412e8fd506be3bc20ebcd6325ee47d406980032eb10446429803081a704442778111062a025c6b18e7b1aba034c1204111871e044404b80030032075c5fa8b7d24ce02dc1b08e7b07a212dc95a95b91abd075e0eb838b0061075e1c781111ac6000c00c8853109a035c8fa8d1107a23a5425b8355070a02dc84f81d706125794852946d1a3a1f3c73692492b0d0e2e9338d110c16044473d92f7071509061e88241010a566a0ebc3d125ee358c12e91f503ad0e3e688811124ce39ec97b88570717000c84f8d6323ea035c1e88019016e0c24ac8809700621a0469b8b1b225e1d220ebc0d70006427cac88ee303ad0e265aa86350c49044673d8110868f1e546ab879284830f440428d6300060064a22956082230f446b18efd23ea090204bce95068e358c5f88097172a0ddc5648003003239ec1e88085078a300c08892f701ae47d420983891862001c1c280b71aba4ae41848a692bca)))) (q (q (q (ReplayFast.packedGroup 6 0x2b2e02e80971cd21e045498c6e87ff17e43a441e583ca255c56541578ee621243318e1d109e18b42e590f109960ffc0ab80111162446c65786f90efa1b443a594c4980352cc36d487b8352199424486df0816382a1adc35b0da51fb65e280108ebb004c3ce875d10b605f643d88cf0cc638742cd85cb0dca17340ab84c502fa366c0d5475d8072004a319c1110c66167c33d95d710fe188488282b7022a2c8a250c75709421c72113c75d0fda089c17a8743104213c438e4327864e1c7a152c741054a1de2586c3650da52a962118f0288b70844a9f42138dde38bc7b394ef0426116a095c2c30255292e261871c942710bc20149ad8eba55424d5c77308da0ddc39a877c8027004c363879d1d6a067a4c9c84f0ebd23be47791ba929b0c0c44d492f90aa029a44dc8550c9d1ec602b87b08cd71d2c3ab866a8fef0e047cd931919a51abe416868123fe222a335cedf0da10fa646883e8848b09b44654013848a004a30fc6af0d56005a27bc59f10991096136842488c31ba413681d9084b085449b43a386e21b4a190c937147d0a9630186d2848b16c40cf40138fee1bec42d87670f3a1d0423088d1109e193c27b824511023c7417d8013014e0c0c37c83810031004e37d84610e82216c468879d0ece1fdc27b824511023c7417d8631109e193c42687b50c5a1e8c3d086e90ef21ddc15286f900320e043b284230642224c5498a91134e2794522801313161e2c30f432185f623443ce87cd0ec2207a152c6fb10b61184468879d0ece1fdc27b8245110218c43a0884f0c9e21343da862d0f461e843bb82a50792202419087d50f0a30044f88905142604544d783b886432344440866b109e193c42687b50ece18b437483211b9e226c91e43218eee213c32783c910220c5446888811e3a0bec318884d0f6a1d9c31686e907460c844d589a714922a443cc8511120a224a1d1c84d04da0e844b3923c8643193c3b383210a2232745258a4913962a5431283a311250c863bb88111012193c3b386fb120a0ee408b811510ee0adc62d81b312ce15f464e96f90c410a96468879d11023c7417d866b0c62213c327884d0f6a18b43d187a10dd21de43bb8321084a1df40ef892f0636264c4c68a49134a271c00985110f160a92497c355090a102c33644258c5a1ddc6e7866c86431f543c28c01129a0a92122c741109e193c42687b511a218b43d187a10ef21ddc3ce83bd10fa0fd437c8303084a1f343ea8785054a26b44e58245009a1df2152c3b70762044c482424583be1e0c3c287d70faa0c0c3d187a10dd2300431c880f1012241444f82a5022a26a41c48991064224e412291a2884b109444dc5a51b2e1d22212c62d0f461e843bb8424864328bc4c8870f038a0c82212c3030dd219b4b93898b084a109c55244f78df6216c3a084610fee1e74497889b09ed2a964e58a47220a2c8c3cc83af0c5119b6449923d152216ac4d383b319ce0ec227bc62d12321b44427864f0f6a234437d8767110219b478e82fb161a022404397131bc2555466b874b09ee1dec2e7877d1ac21d9459c8aa518b52c3646888811e3a0bec336884f0c9e21343da86e9161a022c60d81ad091238b420586f906064a1c91e85a50e91306e8ee9034961b23444408f1d05f619b4368884f0c9e21343da86e9161a1d242d28c1b0eca308e0539240961b0bec2f685eb161a1df43a78d610eca306e94f9034961b005c9308f9909e25c6a497c6fb10b61d04230884d11a21fdc3ce892f11023c7417d94b305c21ada497c6fb10b61d04230889b95e633ea230c6fb10b6213437d885b08c22246427864e8c2f259c40844618ef21fdc316877308c2226a2b6c3b107722c3449744618fee18b43b984130ef21d9c3d187a10eee11844f289a70d021f543eb87850f06300431c880f113e0454314882d0771118652289e50fee18b43b984130ef21a0448487670f461e84374877711222a6447c856d0f32004c135826d0c720e2441983a9130e1b4c6dc819d06ee11822b6c9e5134e1fdc316877308261de434087670f461ba43bb878b0c3e44142b6861707720c44187857c8adb1de431686810ee6104c4d3861f13ca0e74311856d2479187e416861f0771004e3cc862104da16ac0094c018faa1f5c3c18625022a044c59e492f822a227a152c785054a27c244dca91140d1fde37d884910b515b6327830f01a514de4f285370a26188229bc9e513ce21fc1878a1682eb31841c088c716aa05d221fc8c522210a3666787f7113615b20c7c43f174e1be4146818f0a6e2ebc42a8ba5118a1fa421f8ba7024a1d842cd884901ae20744128bb903d22e8c3ce82e3256514de0c787e90d7a42c47fd418f90a2063a1dac339042a0a5429b428d916a41720c7c43f18022ec442a8849125d059e2088115076a0ecc22e845f051a09b44168311031e059c601c57d0c5124be5da86f917661d345d38bb9125e22d4a2a8ec71c3530066008c0300722ea2608c6ef05764d6a605c76f05f257ec40f8c0b03ee150a605c2d90511300e63c86f898031be45d786012bce2ea22eec9e52b9a2984186857d0bb910fe21f89ec919310eca938c61002e1f3407a91c32c9a17ca21fc43f11921aa4806943f0df12326464843f08761be40eb943e93eb0e1c17e92611aca122a21fc43f04962e1a21fc6f9087e4a0c60088c90ea2) (ReplayFast.packedGroup 6 0x1e9c31e81630c5a07943be822711b60a745ae892d094204840d481a7236e1b4410885dd1472351c267859b104e13ec17d95aa8243089c00987670eca1d74061839d0e82167c25b87a70c7a058c31681e50efa0a743bb8b5d125a12843ce84a511b6166c41382fb236e32fc21992e500ca121c0908397064e492c14244a58ece1d941ce859f0c7a18b43be84a111b615a497288191dca10d2250c7770eae19ac36885dd14710a760b182270026079425b879d02660a742508065094a1db42b4c59911b6209c40e82f72e26005c2c0857f2cee13ea252c59911b6069c024876d098e10d4413838b05ee15fc00b44a191b60bec160c59b1d550a760998013044e236c25b80c30f3a1d5c8db81a7053a1c94032429d997e12da113c1e502c618b43ae87410c7a1d9c25b885f0b3e030c1ce87770f3a1dcc41887df15f6089c48c87831d3212a414e8b5d24b20f64542904d13fa04f42e3429d8fae27c44ae86912af9089e42f87df10621dcc316863d0f4e167c3b287770f3a0a7438a888d0da20f645498a911d322d744fe8e6913ca5734254892d0b8e027c2be917883cb058c31684b70eba1d042cf80c30eca004c3b387770f3a1dbc0f28749058224643c0963f044e371c37c80170d3a10943b942c183ca1d2425b876f02c618b43ae87410c7a217c06180130f3a0b04b1f82271b8e005c21288310fbe206c38a44258ede236c17e81a71ae65ab2160c1630eba1d0431e859f01860e7400987670f3a1b44862829d8c5a1e9c42f87650eee1dcc41887df0e2a22341ec8a9116ba24b42ee41e58eba05b6075874082c7215406140eb8bf21b4a061c75d00261e7406181e510b603ac46d859b086a505c3f78017034e332c1c240eb8ece07943af87a50f4e029c327875d0e821d943bb862d084603ac31e8163152603fc43183cf18de2c4c69c8b5d0fae1a4443b40eb83ca216c061875d00261e74075875702da46da11ac0a10b8d05b634f8c6b070903ae075864f0eca18b4211876703ca1d7c06180a70eba004c35e879d0da22464377913d14c248f44178863147226bc79883b102da09ac1c285d5147615a439c8211218a1df2075c62d03ca1d7c42d80c30026236c053864f0eba1d043b287670f3a16743a48235088a1b4448c80eb086a4ff414e40eb8b3a168c41484230eee1e74391871d03a21d2c3b7877d042219ac55294711ac228e451f836510c6269c4d084251e620d04486816d01d50a7636886990c9e18b43b386d3053a1954a0e862e853b108c03288b10efa0a746db423580261d743a0859d0e921a6406188db04690a764cd899f00fa28f437c866b18b108d60d486590dbd07a62528d1883cb030c00980a70c9e1d743a087650ece079436388c3109a08d42cf81e8846b108c14941e993162a4c41789af0f461e8442f84590d7a1ddc0f483b9076204e408a8809101e2a7445d8849046a18b20f4c85f08b21af40f48293909218b20f4c78503d107960f286d283d3262c91e8a930d221a3c0f441e58c9e1d940618013109218b4211879d10be213437d80a70eba1d043b38777053a0794145829f05263c6c1d896f713521be44c88b5e853b1e7400980c3053a193c3b288490c5a108c3ae874111b6217c426859f08b2029c35e87670a62150429f8d9b19f63c6c605877d06ca0b0454989fd1cd240e42e342c186ca108c2cf8777112631bc348868f11762a6c54f8877041a3e9cb73899b0dea1bdc4fd88eb017e171a14ec8490c5a1f3448c875724e907a63c2826b18de21dc54d88ba83cb167c3d8863f0226058c4d48a0f07721e2c31341638b3e42244c586f70f121e1c50b96fa81ff26a454984a0818703fc0f486f90eca193c3b9840d0eba1d043b380c310b61d7c37d807d13822a440b181110b3e01f44cd87a70df60efc3b2840d0eee479c1038b2b0da2211c37782150a0e299c4c680cb03ca2d3a0b1c75f0ee61d943bb862d0fbe0a648dd89910d2d030e426864f0ee603fc37c83bf03d21d9420680a70eba1d043b387770f3a167c0b182c10da21bbc41f88d50d6a299c4c596e71472263406589a9042e08545a183b103a20a743c28c1b0f421c1c06188090e66134443b4c1b9b4a1b1a160c16304761d743a0859f0c9e1dcc07f86f9077e07a43b2840d014e1d9c3bb8727109218b460d8fc50a0e262cb738a91131a26a45a183b1053a0b043d084a09837193c3b980ff0df20efc3b2840d014e1d9c461878922360ec40e896351351058e3ae87410b3e193c3b980ff0df20efc3b2840d014e1d9c3be816315961b4488d81d1168626344d296390a0d2b2e377906282c71df43a0859f0c9e1dcc1df87650d8e230c7e040ff8eca193c3b9840d014e1d743a080130ece1ddc3ce816310b61b1c46188cf109221343d087a30c5a167c4c589a9152612841de88811e362b2c07f87f10552166c3b0882695970be493c44a187660ec408a81130f0a09ac40488930d1e21da0b1c64f0eba1d043b3879d02c641b42508da70ef9058e0fc877d0c9e1d743a0876702c612863b28773081a1b4442386ef20c639a42cf8a930222213431687df2375058e3b981f915f607cc0fd87650c9e10343ae874100261af43b387771d0e1d7c3d387a5078a12840928cbf0c5a1f7c0328133019e203c4a184450e92167456580dd01ce058cb86904d0c7a049a250c79d0941)) (q (ReplayFast.packedGroup 6 0x1d0422183bb01d6060c0bf85f30e9106060448eef0e7a02d422182f1077502d642e869f0c5e048c05a818106a5047e525811e89431d5c219808723a60bfc2cd88208867587c8e99245002e164c968882087df03fcaed885a85e305fc1a9418981fe216c3ce906d01fe216c061802d0f3a3a640c480891dde129c15781890eae32fc82780652e7607cc780839b0d7506263ab804681ff062c01680130f3a233c44081890e821fb4009879d03121d04426802d0316233c440884f1b2e1d242d288490c5a1dcc3278413077a00e437c83030ece1ddc36388c30f421e8c4c580fe831313dc0c5879d0026233c440802d03120fbc15783fb0556193c88d86f90d8e230c17892790ef90bc683c87728313004c2cd879d0316004c46780c305e2208c413961f0e765bb437081891cb10bc63ce8013005a233c0c5888105e210cc17a96f1002d10ce3ce8013005a233c3b095b285e3022c2c987eb10462074155876305fd062e009818b08660bc401688cf08f111f62cf841311262a444f2863b0a6d0bc600984330cc60bc2219c0130316164c01680c30f3a216c219808b0fd61d5c9a5882119be0bfa23dc1bf08973acc6a344338ece1b4437784330c5a24643af87a50f4e00b43ef885b0026062c2c9855b0c621dcc06187770f3a00e43a088c1089604bc31888c10e821db42ad808b04b6167c4c5847b00160bfc410857f0092140a23dc75f0c5a1dcc93287df0df2206c73b8307060a22e438a8a870d22106c524812b1196144c3cc44798112019a225ca85152623ba219c01303161e7446288490fde10d442d418b802611ec0c5434f8eae562c836418b8026062c178c6cb0d9a19ec318802d0ee61d9c3bb879d0e8208e434c86a32eca1a942cf862d069e3c6c14582f11046209c3e6961f0da21bbc3b686c70f4210ca1a7c79d11ba18b401680c30ece216c3af87df069e1b4448c8f5f11822a44b8082d926ad10ce427864f082614dc919428da3f22a8a12dc06300be19da0c5c433031608e60b68748839304bc327418b805a030c009818b10b65d740e4418b8186004c0c5915b002600b404381c9919e019a0c5c0c308661d04318802d0ee6004c3b3879d0ebe11e4234818b002e0d3c15b82390da218b43ef89191182214c36981c905b20b342f584cf0eda096c36b881e83931ddc75981c884b70adc3a087770f3a1db40e482d92bf9072693286ef0b3e1e943d381c91a8e031c984888a818f1e9c347869100f221dc4bb8b5d228a0f6492c80c7032e2a1c5448915149218743cc41c98b3e28e45a0868f2e01062e009879d018600b4219847908d21d7c31887730ece021c07a828d031619dc2a9844b199e1c8c38e91c304b60722225c6d10ebe1d9c31687df123223044298353069a081c225886d150a39942908d468897206c1c181c90e45062e0af86310eee04cc0d2814f16ba062c429844b0c9e18b44f89264851b030c07a815f0866004c016875f0c621dcc3b3877708fa04cc0d2814f16ba062c2058853051a193c31687df078a27c438a447d8eae11e4234867d0ced11e6318806300be19dcbae81110c5a0d3c48c812f118110ce23d8012869f1d5c6634239999e128a078c68b11563a92058c8c5114500b6009802d094a1d02016c013094210cc016801311b6030c3b3879d0c6203c432b8f1b0cce19a42cf82fb072e11e436c86d3047202c42428355070e0e043be86f901921db436381df0e020c0c44840b1834e587c36886ef10921f3431685b1081610bc21b929f08e23284327847d0df2478c40981f519a6543c0e480b1069d11f62cf85b1060648f43458b090e9111e600980f11e360bec0618433005a236c24495c7253d0e5e46d88271a4a1b641cb40f18b62004c06180f11cfe0e12234c6550cb20192078c85b0b6200b400980c30f3a0e143b688db0b36209c17b90c5009210d40788eb6886700b400988db0f3a10ccb91885b0b361db4413847d0dc510ce0618569002639fc2ee85a30ad200b400988db01861e740788433086e11a4aaa44338bba030c2b4801311b61e74219881d103e164c17b8479002b005400b44338f3a004c06185690b4600b407885dd11b65c4c219802d002616f400b40f191b610ec45181d72a4e03c427981c9238517763b685a28b7b236c82d45a3805a004c46d885b15ce33ea2bdd42d0af615622b4c1fd0e82004c252c4a508f7198c23d44a58026128601693b4890f069cb0f447b802600e442d41fd8b620e12016c01301861e74016885b118607f21cbd29f091107f646d83972eca10dc17b81fd1b3622042cc82dd069611ec8f8439790921b4c427864f109a1b1c46d87490b4a0e5c94f89f50c161df40d381871a660d3437c83550606141c0ef898d063639cc1de8e1d0e810e5e369884f0c9e236c2c994b30b020bf45ab877d2dee220437c83bd0a0e077c1b8970e83fb1b3c43e848880db236c2cd876d197e209c0368d9a805b1db4061879d0026236c1cb802d03fa005c219c2f70b36209a1cbc5930b0220720fec8db0d525c4c21a402d91b646dc0d781a7030e3424795802d03fa1c7a016c22900590c9e46d85bc85bb0bdc16e8822853b4b9496e847b1d1d048617b82d91045030e0618121025d089e34f926883cb164c34d86e082c70adc13741218186264c3ae87410b3e030c1ce876500261d9c3bb879d096e) (ReplayFast.packedGroup 6 0xcc6dc846307820f0c7b88b230f2e06f41d4838882af212c3b387650ee6129442487bd0c5a055c4278779014e2134b478ce30efa084499e86d0894b2bcc252413180c233ac2e884bf01e62b4cb86933702611296252835500220cb419580d500ca07d474044a58ee612943be83770da512961aa846d2a623c7425280d515e60192252d6790659128e28e8080894334ac032447da7c218b223dce3f18da315a23ac6811db5114e031825488971a0c44f41f18efe004c465844b04da07c451c444b8eee221c40389d909ae1ce2220c82d075a188a1fec77f00261ddc3c98b070f290fe63a0859f0efe004c3bb897d131648f45248a0f084e1e541a3863f0ff10fa63b28c230c9d0e5e05588cf0d5a0d3e33d8dcc855f104c449847d152209a40f8ca452b8902ae1f486d10ec2166c3bf82af118607c4427864f07d21b4478d87c50516198c3a086570c62233c413881d05f61f343b98e7f0eee02ac3a442af83e2213c32783e90da2195c33187410b3e3c6c3e28631119e1ddc88d8757135a3a640e881fb05520abc1a7877d09e21be41cb86cb0bd60c0c3b987c10e92104c1df868b0636264447341f187d21b4478d87c5119e0fe488d8757135a3a640f8834f09e245721fcc84f0c9e1d9421180a707d21b4432b86630e82167c78d87c5119e1dfc461898b15261d842cd8445103a1d243e6904087df057c1a343e99e36198c3a086570c62233c39386ef0f9e02242cd83e9109e1dcc14587770c9e029c23e867b0d161d24bae95f087d31c9c04487731e361f3c37786570cc61d042cf828b0c621dfc009898b1352291cae2884f0efe004c3c985130eee193c209847d04da1a441ad40898da21b4c3bf801307de02246a583f70352391a044c1410efa233cb7b888107d201b404486f9077a193c8e486c687df1b440a080490efa166c46787cf11061dfc00986ef0eee195c3318f1b2e462d5c3a082fb0f8a167c413806d0e961b1c1fc87fb056e0b6415a81d1197228ac6778a371946262471d8ff50f265714685849707dd0fe636387410b3e1f3c3bf80130dde1ddc2ad857f09fa12a46f58b172212123c5158cef146e328c8bd8ff52b8a0fbe6a4889086d720d450a435b8c9e1d9c009879504d61e4c3bb83470a22034c1e1908311950c661f183bb003a04ba178c1a908ea1682173c65508d24c1c17d87b9082a1232166c77b04bd095e97780808487269c80d86410b5a185440888df04da0ee211cc63d2ca907f642b876683ef21643b341cbabce3efa0d2c4290fb6085c6fe418b80fa49b20c4c9672256237a0c0c8590c9d05fe340885682b716ec3a4412382464a0c1ad86f8825328b468e831882474a0c3b240ff87f259b2063c85517cd030e04093d92ad209d498d40ab8d1611f2044c37706e21dccb7b86f8802b521400a40318eea3c042f78f5b01e5004e0618013031600fc07f80390e8200c4462975d2cb2075c2c98cce80631d9c061802d0ee6062c01886d1007e1e7400980890ebe03fc3d381290da618b43ef89190156056c73280c7153223e47598d47039238ec1e2841302461df41bb824308b9056e54980c79d5a0722055c6d301565d7422485ea81571d7c31687730c7a49943ef87a50f4e1bbc3bb82b701561a3c0638b41089502ae3af863d0b3e1f7c3168773066a1ddc7af8fed11722a4c54883d51cca2794310887f08f602aa094c0890ebe1b443b983350ece1ddc33d86a32eca1a6431687df12323d7c5498a911cca34744f280390e8220fc2cf863d0bb2230443f8621088202acb8081bf059a0b649d4874b012503fe009803f03fa03fa091c76f1d5a2a4403e91430df1047e1b686d281ff00e43a040fb9b4e166c3b687f481131d9c36886ef0ee621244678881109e18b43278919109a104c01c87410b3e02243a4868b247a0c0c95686f88113233c3b38881109218b448c80892eba4c9c36f4089909218b43b9884f0c9e104c368867b11262a4401c88cf109a213c3278881107e0c0c37c801107fa166489c403f8f3a004c061802d031600c442d803f01121be42c988490c5a24644678881077a1d9c36387a30f421b4437787730eee213c426864f08260c0c26d866c8113164c04588cf11022124427801107f6114c044815b05fe52cc2bd88228113164c1c1834b1802164c12b82e6807f00c43ce8013005a216c467818b110200fc42487fb0b36208c40e82ab0ef60bfa01fc01310b61e740c5802d119e166c0438881264e1b92018c02d01fe216c1f7811f03ee1d5c154879d0026030c2198087039606240c580310eae3a642cd812503022082018c0ff10b60fbc08f81f103ee1d5c62c805f0f3a004c061802d0866021c044818b2c5e1fa474c8eef006200fcbb28238807f1e7400980c3005a062c07f885b0eae0fbc219811f00be31640fb81f12c5e1fa43b9875f0312021c0e580891d323bbc018862d0efa1be43e081d102fe193c42e8413197a18bc4c6810f134a4a12018c089149600fc09180312e1a18bc07d885d10a60d32018c03102522172091c69f030606bc1b5885c823f0fbc3ce8013018600b407f885b0eae10cc04381cb0312062c25087e91d32048c563806503020694720811e82471e7400980c3005a03fc42d875707de10cc0448189010e072c25087e91d323bbc0c581811c8205fc42e869f0c5e048c260803082ff))) (q (q (ReplayFast.packedGroup 6 0x2f84b0a88388697301460395470e9a101c75c94d485eb213c1cb81c1119e0044290838505ea4b641c1859b2eba5a7453286e5263a21e446e42f5915e1814bae8b7b16fa2dbc2cd80670826299433d86a116fe1f3c9f88edb254a133c1aa8e81040e17bc1a5877b05ea3b54412452da8d21a2c60c8bd92842305a290c8af180a301caa3874d29aa2a4c69f883906f62dca27ccbab2a9647921fdc69b0ff50e5e0e08e7f09f1070642581c10eca20c400887410c5a1dcc3bb80130ece0e5c3de884f0a5a193c053884d0b3e0fec36889190dde2b2c1f488d513161df4348898d148e369c1a3907d0df10fee0088741119e1ef4055884d0b3e22041de884f0c9e1dcc3bb911b0a42074437c8e55131a26944e3850707f63cc41d886f70dea045c1348791164a1a3c48b439783821d9c3b280110c5a150c368884f0c9e029c426883f15220e5a2a1c1c1118618b43b3883100221d043b9884f0a8611143a44543814e167441789c9135e272c426859d014e193c3bb868b07d218ec3ea87d70ada09a43c787f90c5218fc08a8ce48383212c0e04337915e33bc63a814b1e5e34e46418b8128ba0ce444382150e621cbc3968cc9066d052e4578cef18ea320c0a541c183820d8e00894aa8383150c426884f213e00441b1852d03822efc5e08bcd179622bc2cf86ef23762a4c69f898b10723bd43a8968f1711070644a83630a5a1ef427c8543109a213c84f85d5119e1af400888af0a963bd40e088390e9615442cf85691cda3cbc549899113161cac38f962317c115a63e684348aa32af46048bd7180e2ea4aa393f9077e414c07e8e6d152638f40898115022e08540c48944838322bc5378a6d0382263c677876f1e5e1c7ca6c90212a95152e45783630a5a1ef427c8543109a213c2ea80112d1e070441c874b0f924a5a0e0c8af213e29bc536854b19de31d44158c831e5e34e4a2e833922ca536465b80090382221ca9980e10dea237a1b1c543109e427c1b18bbf17922f345e588af0e9a51948dd43638aa20d8c44a45518a863bcc427909f09f200444268895115e152c5d686050b3e49bc5b7454ba13e29bc5368cef27f23cbc2cf951f29b1150e22284f88a6f1ba437f8b6517c514b6091968f2b211486b478e868a1b2d8460a44f980220e1227bc513119513d641c8edb14de29d4536868f0d22298451e8cef060a38bc5c08dbe89e7047c3b944f18d1e158c31042c782e60b1a231c6990bd5098e231826308bd139e27395ed2eca31aa26dc3631e11098635e8b288023212400882611029134620983bf06060c6c6a8898d05c633bc8b38820894b0c0c1e4813d063900466bd8010888f0c1422343fb822a56021adc4d10a1a252215ec30312ce285c4b9924710210aee47c8b5a8573133c6ff4183857638ca008c8490022098405b4011909e098400881830ee61be4327877908262134340888f153223e476086d283070984a4b801104c2213c15e884d07f627b420385b103060d6c5498a91153226444d388f919c2181c5b7830308260efc70792852a160c741d881b7022e0ae488e891d12de22f480d913286b70044130884f057a21341fd818311162c6c3e684a510960d6a252ccdb18d6139c07a8e431c1a1adc07980492671060e203950717ba2ebc0c183bf151a2a4c7ec8a9887f7101c33d868118d6541c5f88c2f17ba2ebc0c18c310e9a1b9c41c8a6f134e279c30d9284875325ec3ea8792857b0984567428980f23f220c1c18317e10986467969e83ff42d49138baa839b59244fb40df8b3644e415e86e480bf017c2a84011802207fc45280de830730e42098bdc81a72dd48d98b848023034c579801081a7212c069409b81361c4a069c84901a643c46bd82610cba3c740e685cf09760cc41d481ef01e617bc2f6970d09c6060c35b426181a617320e6c0d321e217f20abc74d1885034e06984a501aa0fec57980651b2a35ec0e6865d02ae54a46cb960f14da33bc427826127b9055e0e6865d1b2a35ec06a83fb15e6019406984a51c02365c42788750512583c5368cef18ea055cb6f42899b2e07d43bd82f90a86555440f8f63051113065498d3f072220e2144c0810512137c045808725521adc2f841cd9b2a35ec06a83fb15e6019406984a5109e21340e695291b2e583c5368cef016e09861ad946f1865073606a83fb0b962bcc032808d03de48243f88d4b0ef60be42a181cd04ea098427c84f5104243642f543fb90e6034a1e0c82d0c4d0ea619881ef066207d4469436f86de259a1adc68128d106f62a5852c832b259c4434157a13e34346608f2e81a7212c06986630bfa12940ab80d30c62198c32e8f1d07f6407c36388c32a521df43bc87730da62124145884f0c9e365c31684130d0206743b380130eee1b4448c972b1e4a38f4a698a97078628940ca40d3837a034a06fc7ed1b29034e6bd88c310921de43b986d3033a1294427884d0f6a17f43b9862d0c9e104c3b380130eee365c368891928d217340468e7d1c7a534c5488a97017206cc14583c30a26269c522857d01a60d6c18885ad01be242a0abc84b0526055c0dec663119e4f642cd913882af17f40ab87650ee61064252884f0f6a029c58d8a931cd238920abc7790ece1d943b9841902ae230c0098777094a19ec4478a9315222a6473489e5148a23e4427884d014e193c67186d3033a) (ReplayFast.packedGroup 6 0xce419d820d0412038c0ca414f8842107c5138a51290e238a0a6c1d504990246048814d1ffe1a0445694c316262a4c4ba8d3f15bd05363038b6c812330bc5e38c3317ba05345bc86e90612108c6e08d971825001e42480071af60242003c84b000e1be43168779005a048c3b388c300261b1c3b2830100321df43bb884d0d02213c327842313321b440a7874b1b2e1d245ed85a5040e340491e414f88461a040ef83010e1a3e745158a3519de31d44e38cfd1aaa224c6f2900f06361f5c10483c900bd024600382a4809b02443b34007809a001a0a6cb95178e30cc5ee8c39192630c2003c02d0032067c424884f159e05340038607029e310c9858bde829f213c77a884b1092048c00c814f17a62e844d88fcd17d2077c3748d97204a312c4b2899b14721efc64491d91a521f442108770829f22b49858be3171608b43748753204d0536567802d109e212c4248019172a2f1c61c8c3317ba324c6cb8c308283167c0ef87530dd2398a06dc0030702204c1fa88d1003253b424282fb19a900b601680030702067c06cc00307ea23447cd855c81231b4448c86ef07f1001e0038bba80bf16ac2d688e311c215f417a8388805b00b4026cd7b033d00b64278849005a006402f8849005a4f74016884d10960cd4048819f185e212c61986e9005a00645ca87532a0e0b94426804d1092000c8198a390092365c6608c3114e21ccc10384cf267e17bc2f586b7011616442c08aff0d7203cc102941481230064172800308b2217c456930b0d022f7c55a8b8b17c608b43a98adf0dd23b6c5378a6d1c8a1f5c3ea8783131e279467787a11a1a2bac4dc882d02d618a202fcbbb175e001e5d288ad000d0136567802d90961be436388c305261de442685fd112217543408003109600b400c877d1b2e0c0c3b386d1123216245158cef146e328c4c4889322f6342c2d685ab084e07c200cc05f0032212404840198006017c3de876f1e02234442582fd1a4a321c42680191aea33ec2958849110201340a6867101b6587c253814f1bc25c3202fc0030282017c56780d90525006600188d107ea0e3468183df23c2352c00182fd11a21dec6ba8cfb00310366001814101b103fe3b5800281b3036402f8ace81b3017c3a4816d0006212c461805f0e922344427884d0c9e169434582e10eca029c21180ff0da21d8c06c812307d22cfc5ed40ff8e4e03fa170c003109e193c42588c3070e493404482e10df20c0c07f42e180060bf446883f51fce1f0c00c40ff8006212c48c805f0e92213434585a5109e193c17e88d1247a373c3bd8d7480bf2124260805f0f7a212c048804d0982017c3b787bd0006234417e8c872c3e26b407f82e08123000c468876f10961ef4643809107ed130600188d107ea0e341ef8d0323c205ec6a58881065607d478d907a80bf21242dd805f016d11863a68a6f145a19cc53c85a108c21e845a2405f800617c446882fd00be16f400185f1109a213c468884b0b76365c42482fd02463bd4026879d1c02352c2e585cd026612a48ef840b0bf222b42608d0c8bf33bcc6178ac9186230cc6608b79178e2f749658a2b194631d401983468b7b000c46885f11096365c48c86d10b76212417e85bd00bf017c3bd929f1a4e4a1a2dec6d30df2213c32783030f6a1d9c09187650b7a1ab473580328be316ec0cf404d80060bf43bd88d11aea33ec026955511025c4c16f96108bbb399c5da43f780060bf446883f72aaa47ec16f859919f64e2c6cd4089800602243b34439834e10e424545bd8246213442780030eee1be4316802d0ece230c3b286d30f6a193c211889315262a444c88a451c260d1a170cde105c217b22ddc1410005168e21884888b431b9c1808a6f14ea29e4516898f134e279452289e7203628f423092d51a1616b4ab788e311c2289c17a838907660f242be41278986049a2bdd29f002915b64438967147515465b983751751017e001838715a601ec02f94068a9718145b645438ed21a32296c4bb165e1742290d287253d13d681e895088f34a249308016810b0214001444bab5a1e521cbc21504e624ea1b1c1d906350d2e80b8f0b13cd0d0e5a489e685eb19fc22542d392f21c32001c84900050abe6198bc718622f741848a60812b31cc04a41dda3022ca2008c6e90f4607743864003800600440cf40ab9be62f22015c02b004e00a49108aac8007212c00880030e8218b43b988cf0ece02ac1cb86d112322134427864f069e167c3b386ef0826004c3bb82af247a224c31f830f06222a4452283fc8007212c00141c186060efc89a8e0e81f722bca2f8be1176628a444682bf2a15000e1b1801126de233c17a87bd109a07041a5884f115e0d0c07d859f0bee15a427a80030e96166c21a88272e260b4c00b976508f1000e457854b115e29d45368a3d19de3ab400144f58a5a542460b8fb51831000e457833517c62f845d294d92376101c205800309e903ee17a87bd119e03ea1a1c8af03820bd41a5884f0f7a233c0088bd7180e551c20994d515262a6469f88f908662e3cb478ba90686542a219c37910c10d2e3de801122361d5c219975d07090bd6008936f109e21341cb8011115e0bd41a585210c0a2df43a68b7a8a43167c4578ef30c0a14842a58a6f0a862ed47e28be28a97101c41c45438f9e22bc5368cef1d5a2dba290cbb31566)) (q (ReplayFast.packedGroup 6 0x1c3483a829b12010fe63b093850092587c2728f3d06970bdc00b42b98b361d8440e4203918625344c441298b3e0d2a06dc19f01b604a437c84f301b604a437c82b911b6036c09183550ef6431401e82fd070a12bc21c820305625bbc03d8df10fc64a7a17ac0030ebe1c44632891a85771dec18b42b987461df206dc0db02521b443a086f90d8e0ae415d877d00061be4428894d00261d7c3a081110b3e1b44373824b1036454c48d42bb90a2253400981110b3e1b9c0ef82f48573036c09486c70da21b9c3a086f905760ae43a7877d0aba43141fc879d0b6a1c2417a455d80061be43af87df0ee6206c2ae831d120626342d989888abb17042db91531d790fe6001812901b61b44363874f0efa1b9c3a086f90ebe43143ce83850da603242ae81d1095e1d941fc859f0b6616041e581c88b030c746b7887087f3000c3a086f901921d3c3be86e70ebe26241fc874713f221942e344af85fa00f446d8387087212bc166455d863e33d438844af844a394cbb292868573000c15d859b025218b406d86c70da21b9c3a086f90ebe12bc25485b50b8616fc4f38989147229fc4c68e77063e1dcc0ef877d007a0ae404144af80060aec09480db0d8e1b4437387410df21d7c1c286d30192455c3be84af0fbe206c5f2885707a112be37390c5007a1e743e691091d0a167c26784628577000c06d81290da21d0437c86c70ebe1ddc1818301060e193c3b282bb0e961d3c3be855d095a12bc2e187050e120c5c3b9881b123635bc580455d8252036c36886c705761d3c3be874b0df20c043b283030c9e20b42ae80030e821be43af86d301920c5c40d891b150a27f42c2431791b610bc862803d05fa0e1c6fa815508721f8c72942bb8df2160400186d10aba1ddc3a084ad088e260c2df85c3060e1d7c1c286d30b46077c0f08317129e168443887df0ee62a2c0cb82ba8b470c1c1828cb9146a33f419191c107b62bf22d0c3010eca12a418381df129e1df4099877b218a00f4930858f1f221fea2c0c0030df20c0c327882d0da21b9c3a0875f098216043858a3311ee16162e3863d025d160637c855d86061546327852b90b2004a260c0c90da5129e217864e87f3000c3a086f90ebe262453f898d07f2206c48d870706350fe646d90c50f3a08e48a086990c6237321fbc64b1ded032e1ee864d0196240a1fac3db03c20272116c7db29e904a60018129180a036c603874d181a2ea42cd8551045a303c42888c5096e0e1442a965917ae18c418183cb09de297c5c7824b17d508b6001874d181a2af435e88a704590e2681f8b3b114e34748308d7d00fa27943458f8b2366202458e897b117a125c91442db831e0c0c42a8bde825304a44288089096e044431e80db1de6167c0c7860510aa0b6c5b7412982522a82120c85917bd08360018240825331e406d812902460e2404494a9041a229c65d8a6f14ea29b45168d1d147a33bc63a8da920c210b4746860514322df2094d4a9011204a41c4c74d2e0d04a645383350b3608341aa840709ea0dd446d90c505fa00f45be879d0f9a1b9c0948a911956222c205867b090a055423f420d914e32ec5378a7514da34fc5168d1d2e8228f46778da920c210b4106860516fa2da437389251afa2cec8f68a4f12c22dc410c8e2b00790d0e2cd8dcd0dca1b54bb241a391b6431417e803d0f3a3e443e696ef034624aa170c0030eca18b43af877705c10bd64c48a2b131a50cc38842e190622c643b942db8796141cab142a58a0e26345574293918a1fa442887610b3601a4412881d1b5e0ab46f886da845b32ec5378aef00fa5994604420d914e1d4c0ef86f114de28b468e898f2e824184216917d2e86202457e8d40838b0d7416d8b8881ff2cc45e140db888a0e1206cc0070ef9022600188e480db1a64635402d87ce168a00cc00317e6310425b8c6c800f236c17e83870872251a001c019000e000c3de806c8033001c016884b0032212407f862d116e022200cc007005a03fc00c8085109e4ef4003802d1096212406c80db02fb22dca06817d0c0a2e145b68c9316f905f66078bc11926301a06cc007005a000c06c96f681b719a4001801901b6478c1c08e49253e543c90b955f16ae1fac90c4141838a1c42016c02d000e000c331817d01b324fc6a5402d909600b436388c3109a1d0437c80190efa0e8c2cf80190efa22440ef83030a0e263473986d2805b213401680d91092303a06cc6052e4900b600c8085245a00b4a06884f066a3bd400c80490246220c00386e9012205045eb84cd16e6324c6e08c070b0a2ffa048cc79175100b600c802d010b2e3c3028b68805b5034427801909ea00b45b98b6b16f62dbc1818140805b213c0168605180900b600c84f50092001c00184590ea60e14302890f157a2ea45eb94bd180e0c0c01685ad0b5602145158a35282225b467e8cc920960c7c4c1810921d5021618186e90e1e1c3425487a11f6e12c426789cd1c7622f451f826d041624da016cbd70606301c3748343131228e45158e3b0e1e133c2548fb6800f212c003819f000600b44688084805b212442680910ece230c363862d000e067c016876500321df442780a70c9e03641aa86d308461de43408dc10e9208146b08194840b1d3c0cacd970da102460cf8007005a0064424884f01b20d5404893dc82db16ac2d68309029e) (ReplayFast.packedGroup 6 0x58406d802b1882310c5cb805b01e2410c4ba800318822fcc64f8a851a7e29fc6778c83151623e44e389911a3a1c9c2d886bd0286169434585ff019a04d432096eb0a162772066c05103b60ba4764832308ca0c1c0d092b10199050e60a8a57121d04d6001883917e6310456685a50d1646cca0981430c86012c3118249026a11920a1c00318822b3440481c510b230f2078c003188203c43a581bf028630ba0dfc0031882236c1fc81ff0c624a9c02c886905f629fc79e8cef0f9a587c8f28de119b63052078c00318825004318863707f230ba02dc00318822b3439380db0f3a12dc3bf805b0e96416460a85a50d162b3c0ff859b17e6410c0df80f10a8214e48908e04837f2fcc5cb81db09a20902078c68b0b4a2cd43d68f8b0c86293453f80f114a61f744ee405b8006310425b8b970ade0902015c161005626c402d40a19aa62ff202dc00318ae2e8456f8a6f145a2224628856f008b21645f4402b82c2036c2d8802b008a016c3a58753155606fc35e80a1171a0f5464f8a8514fe2a2c51789911a7e33bc4e388f9190608744a0897f02822d6c10d8053034217fc083850d15f2243a0a0c28b03c2473c953913b028108765c681c5100241645c8868b244a099210dc97f140a20245ad8643032e04d430485a50d16188a0e2cc8312ba27c420d8caa837f2e540a1cea10f9a04f68588ace8143236c1fc81ff0c624a9c02c886905f629fc79e8cef0f9a587c8f28de119b62e4202dc7270b6220e4a008a6f0c6e28b403e91ef15de00345c5885917350036a008643107229bc51691ef0c8234748308811139e20cc4c389611012203c6368a6d18ea33bc53a88f513ca263c0ef8e45001a4dac41489ff1d1a362c44f80a10d1e460c76d4045800600ac0b089bb173e50645ce8839013620a441596030dd21bb43758a6f19f2279402d8143008a2fec42c85da808b000c4dd883914da33bc53789a7173e116409e80448287000c29e85350c421a2c82c8c1c827b000c1e38744808b000c0a18add106620244bb89b5117a0f84050924f0772223416282708057058406d85b1008a04f425b802b0ea641645c885ff16d100ae3d487ab0e4e20e45378a6d14f234fc5168d1d131e279403e8cef11f23e2c0158833101e20244c38943125a06fc1ea82991d7a320c598840b083618dc44f855b0d1e3b6c2b381c517122d6c0d08ce90736046400a86290b4a2e420e2c1df1cae0c6c2fa882d0c5106fe3d587a9107229bc68e8f8b1022273c419898712c229b463a8cef14ea23d45168b8d001a0d74164413d800601140b080db0b622b744dd8b9f28322fec41c85db14de29b453b839d145a263c4f28cef144a320c0df813d038a028c0cd81450d0214020dfc0530a7e150429c870f244220a437686eb22f2189c49880a111bd04f600187a30a11028e001883914da33bc6418a7911f229bc4f2898f145a2b740df81c507a647a472b831b0e1e028c09b813d105a0c141e0845f0c46124c20d868f169907160018c8315ba1ebc40489f12e8e25720dfc00315ba05140df404582c21c9c06d85b108b2087441c821b14de29d45368a2d131e23d46778c750056011425b807d038a0994164c7ab107229bc68e8f8b0f5220cc4c382ed1022273c4b0880f0f3e29b463a8cef14ea23d451681df001a093464c8e8d0412219c44f89670d1e2772022c003107229bc516898f005629b463a8cef08b21c9ca0c8bd106023a340228803186e2bac34087a10a7e150480089dc808b000c5e8883914de263c6c58c9902860a7c5368cef18ea3a341ae8b9f14ea23d422c8727008a1e846278a2910b250ba10ec0030f3a26ec25b905903fe2b3a10dc33508b2058439380db0b6220e45378a7514da28b468e898f11ea33bc015821b1f1612dc3d587a900fa20cc4088961130e273c132800d83be4dac176824d043a003437684b10e1d099642c8b8a8437000c599879d03ff236c3b083f90b363d749534045945a1ebc41986e9130e1c3c87584a9008a07363b09160828b05140a38322837f0dac328416182c22dac2ff89ed00da2eaa0d8c40b1ef9058600181b1047616145d18bbb17622ab45dc85b7174e59240df821b039a2a4c5488a991cd234744f28a4511f2497400f94df12ee261c5d2885910d2000c5dc8643155a1904408880904ca2ebc11d8bb5216a0b243e689f10fae139c3488263175607fc0b085a5061a0c2c60142c98f2a1e4c8a28513000a458a0e6cba717462eec0e68dd51b59086e0018bb10b0a16dcb248bbb177212dc37e90591756489c42c8ef4837f000cb248ba717462eec5568bb90e4e20e45378a6d1a3a33bc63a925d039a36b4446801f0cf625842f680dd24aa0cec16481bf043516de0d8876316d617fc4f68bab007a5ca4b6985b599b649ccb0f4487a3e2121c01e45a38b2600b60d4802c8363000c0d88b870b4616d4401812f174916d60018bb917622b7c5378d1d10d61d4ca008a2d155a036c2d886bd0aba215c85a45a380062ee42d0c857096d06c62c281b100062ec45c387531772168c2d094008b47000c22c8bb1170e2b7c53b8a2514da33bc3a9858517462eec5568bb9096e1ea42d18d210b6a200c5d789e10d023e1409f8501859614022dac7e10f3a236c15c45b390b22e922d1c0030b4318c41fc86348b0b406473f943e804b17fc012455d828e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15f44b7964a823b12dc77992d92c1e39145378aab15de2e6a052c4b700564b645dd8bb3176a2e1c4f588a7197633b476d839514de29b4107820b145a34745228cef2596298c4358ca9111a0e8411f40a3800600ac06d8bb91892506462b80a3114a1f7c052811d0451094e1a192a70cc21ee417d8121082a5ab4b77422980061d1208ec0030efe2e7c08e899b06ce2f440ed8c1d2eba5bbc0ffc34325e604862cd954d068504760018add145a263c2c490ef2096395429f83c90f5d02960018c57014622bc3ef88a5283200ac6248bb925b2036c98680a517ce03fc0908a391522161c9f58a71099e081c2f5976505de0bdc14e887b0239048600180a501fe2f9c6278c57261a2e7c6248add25b216c4516898f148a162487795190f3a1e842548aeb06020c145e8842f2eba0124701859b25123edc2478493002e327415b82dd024209bc1a989770bd203cc4198dcd2bd604cc32983e5003a0eea0edc003151d02960018c4f18ae4c3462486e7173e2b7496c830301fe02944b28a3923b2161c7fa84cf08c601245c18fb7095258248ab8a2b146a04242838cfd04a6259c82580f193060bb2052c3030dce28b44c78fc50b1243bca8c8e55063e12543d083c9014a03c207fc0031b2503c6408903111bd028e001802b18921b9ca0c8b9f17724b6435e80db0b62583c5ce8a6f14ea29b4516898f147a33bc05180030efe31245cf941921de14fc5dc874500062b7407f904b0f5d028e0018c49145a43bc29f86e718ae24941168add261a161c6278edb111a39c47fa951902e6493c4dc80af014628ea015c00301b600ac45280f118822b1445388b518862fcc08dc2b302c103c6001802b01e2046c428880c8237000c078802b10a21f7c3f0803d000603c4015885103fe1f7a078c0f102361fa40ed80030056046c078885514d2063c19d88b3186608a45ca433b81e2046c3f490b1050f000c571411b81e200ac452811b116a0a1c06b889505671d8c3f4973f05fa209474485fa850f00ac08d88b501e2063c45280db10aa05845fb8bd504522e32124cb9117b23064114caaf19ea433a08dc00301e2580c114800302222154b16876301ae046c77a85a513ce266c1258f070467081c8cb422981e200ac06d88a502c20492078c0030056229406d880d0fbe03c4453821b82c2033423e8c1e81e3086c001802b101a000c07880da8437000c01587df101a07fe45280db02c31d842cd83f903fe4a9c15982ad104a587c0d38232827b0c0c67f4135800604d2015c13d02c200ac3f481dba23e2b3a0e0c6a318d50586149802a827b00ac0b087e90279058601587e9118a166c09280692e7e4b3421f413594da141c063400192ce181c000411b80061fa460e96a92ee2341427595ca81ff0f246ce40b590aa000c56e8851189e580c5ce87a10f4620444e789bb031e50645cf8adf14de28b4387811101b616c45f38303203612c2028c00317f62f9ca1281c0806b5d942f5402b806a4f74015803500da4f8a01ac13501fe00ac01a8271025e036ca2a87630b36014484f80550cf61a7c34d95bf002e1e744ad84b680ab194c36e81770c5e215cad495f880a3194c001822925a65a948e985cb2c3e3bbc05a403582c200ac07f8135047604bc0018bfb15ba2f9ca128303077e26147568a8d1a72046ca85923108be0afc58f897f05d6014402a919921d200d209ac00301fe00ac0b0813518822e5c5f981db18da2a1454589911a7e23e441c812f17e62f7ca09950b0492383a0edc0030b42310209ac0ff005609c4036816103b6168409a8857095204bca2a886b150a29fc51789911a7e33bc50d86f116c214dc5c68b8b0a0e175c54641db80062fec0b0812f0bb504d602481cc81ff03fc0158d97026a2b3a0d0c1d9025504d606d8653090d03fe6cb8acf01b600ac32983f8805700ac07f8763043a036c9f280cd182903fe001802b02c2036c07f88bf050e31445e986e906024f7409a8bfd08f62a144c585a5034104d60b0828717a60c0445f8c510dd2036c09a81a1819a307a09ac00318ae22fc25b85a5090e18c48a040ff81fe20e43a5821d0056036c066813480a731b40298a85145e26440a041358d7a076c09a802b0476058406d85b10b36197c1ea834918da2a1453f8a2f1322050402981a12d4a0cea0d0cc190bfe2dfa029cc6d14fe33bc64183d5150a264434a8a8b11f2271c5438a490dd207144a0897f04362d6c029850b034232a43cb81070fae1f545b18a0b05d604ac8c84349826a058407f88390e96076c015865f07aa036c2d8879d096e1e7c3d587a90e0e5a944ce82e3067629fc4df898d1f16119434a831b06462044183810709b10cee3938cef18ea320c1a491b314520d745e141db81fe20e43a581350056076c10ec68d159d076e0a181db14fe33bc46d82fd007a431424387cd2c3e016465581a71d5d03fe09a802b02c229bc5368d3f043a09c406d80cd01fd0b163b196d30fc2415c9008ecd26525d9469740ff931e347416284b72d4a03fc0138ab906ae2ac207fccef01fe0b16636865e81ff1c9c25b96a5132a19ec34580ff20e1087609a802b043a150c56742719b2e2b3a10eca6f1a3a050c0edc869037f18c424341438ec61e7425b87e124fd04d6001802b01b62ccc00180f19b2603363b1859b2db25ca42da84e680b7000c599402b8006) (ReplayFast.packedGroup 6 0x1f40978bd4815f1d3441c8a6d19de29d451e822d14de35f43738a2d1a3a0a5c53c88f9015e46c420e8ebf1b1e098a057c74d0dce24941168a1900f20f644c395011a4102863a6883914da33bc53a8a3d0dce08b45378d7d145a347414b86bd0b6209941768ba717aa2bbc42c8bf680a7000c02887df004a00ac06d8bb318962fd405089c10b36014c3298aed0d321b740c69341025e517a029c003005601443ef8025189602845fa89c117660f545489231001a08ec06d80530efe216407d405387aa1af42d884b700a63112050c02b17662fd41ea8d1d00fa386c5f08859188901460508051001a02bc06d429b8b560af2057cb850bfe029460f40a1815e014400680250e9a028214bc7ab10d60a6c38642658e9a32ec5368cef14ea28f453788a7041e0f3ca07420f9a3a229c845874d0dce24946be8b1d120a4712057c051001a036c05280ae8143229c0d1883880a3236c06d820f04ca083c01580250142229c625874d18a22eec25b8ef3001a0a5c51c800301b617546288bbb15c212dc01e90c504261f345c284a9098a1ccc64287cb145628d414582b1194633f42578d0b19522f4c028850b0602275c7c0880e852f1d345708a2d148a32e433981d103b22e1401e84af0f9a2f4c65483010a16263c5308f810c2d00d693080348427166c01e8e4d0105083e01280a1114e4f8a050c025096e036c050874d280220e431886c114dd028610788db01b609940158c4518962ecc56880db001a0bf446d80250b6202844cd8a6f152220e43a58f3d218a1f345be888b111a19ec348840b1b9a57ac318815505163bac1c38a85150e2f2c4c88a49060245946548f811645028677988db0d7a34745228aef18f61d2c3188f3d0fc61f343fd8ca9056e184c050420f804a12dc0158ef30d7a036c2d880af0e9a500441c8a6f14ea29b45168d1d147a33bc5008da9197241d4435829b1902083c5dd8aef18a1083e3a6892509f20b245778c18815f00ac57640a1896e3474522807d207e279c8308c7b1f160c1c320820e804b000c00680250fbe028406d80a501fd028600180250fbe22940158c49001a036c0578a39147a28b454a81db183a099405082b7007a5d3410942658ca605ce34c8dcc8143291451685b10006313c62b930d18921b9c01e90c504265c4c2bf8e530f3a02849658d0b0f2621146a640af8006313c0158c57261a00943ef8c490e9a00342c384cf01fe118c0b980af152628bc109c59b218a020c3ce86a682e70adc01a40af8e9a29c410380a1099e02bc2cd90c501061e7425492cb2a26342a057c5d50e9a1b9c42289db00a3431402884d70f3a28ac2898fc68143000c3488893081610ac6fa8bd080a34314b438e78804b000c0158c490dce1d3462b8bb9001a08ec06d883914ea29b451e8cef045a0094050874d107229b46778a75147a29bc42b800317f61dfc373874d124a08b44d3898f1772320c03c897710b20142050c003047631243a686e7107229b46778c5714ea28f411680250142029646d834325e64312050c003047631243a686e7107229b46778c5714ea28f41168025000631243a6883914da33bc0508653014700f49c296ee8143000c60e832f23c900960018c4918ae20e45368cef14ea28f45378add261a313c2c38edb111a133c33d81731296277caa98925110e257c52291e5042602ba006c0030056036c96c80a3014a0a5c00687df114e312c5d086e7004a28e49f08c1f02de1f34b778e712eba2f4a012c8a700fa0112006c297014a028c01592d901b6583c5378a2d1a3a263c0068ba103be0284b078a6f145a2e8496c807d17d236a453a88f508b2236c097802504a6307a012ca2d03be34748be90611f16203c47e8981004a43aa006c0a3014a0a5c015960f14de4b6403e80db001a099468e807d131e28b40ef8d5303ff21645ea400dac1e29bc96c8a2d1b5229b46778a75147a236c006833b0dce24940ff8d1d20c2057c0d386a5163a1b7c7c586528693236cb77881d103e164c1a5433bac1e29bc03e94e0801b4b64b078a6f145a36a45368a0119de29d451e88f500fa0034373892506762e2c5c882c9025d0ceeb078a6f25b229d447a8a6d19de28b46d4800d0dce28f4492807d1b8a29bc51681df21de12a496c8da914da28046778a75147a0b2432985ca85931b9c2d289e7060e0e22006c45900fa16c45cc8be103be4dac09782c900190a5e05282970b650bb665d8a6d19de229c64b880905670f64a07429781462eec453802b2a5a4b645d98cbb14ea28f45368cef124a2cec5c38a6f145a3a6c53c88f918ea2ab4052877f073a0d9c5d1943f052e2e9ca2a9477082648c475f8a5a852f036c126d75d03ff5bbc0b7c8db03fd043e2d285a70b52194c4718dcd120e361a052c003014600ac96c86bd01b616c477984b7014a047445287df114e22d46288ba1219e077c5158a35146e31d44b68cfd2a364f8460f810f189647645e9968d060208446448e7102de0c6c12682970fa22942087cbe9189628dc8ec89c719462b845c291c12cc2043c18d831f13120424127820b1bba0f6c875822992ce260a087d75d2512005c17b842f105a0c14114853125ca54440d4806504ee0eec087812f1fa6501c00e867b0a8d08a61148653254e0a2c10742299b9a47c434c81a9041e0a2c1ed8323017228842e9420f9012)) (q (ReplayFast.packedGroup 6 0xc0008c4100b2410c5f9800d0d7a310c453802b18762ec456685d5018e55247798c3d096e00645438a7f1516292467788f90f262e047af92310aca221c51d85130c32111c4c440c78006036c2ea8001188201645f9800d0d7a310c453802b18762ec42d880c713822a445c08857192e2814304885900062fcc6208acd17be504c18182198542041c9a040c78006000462080c7176104d686280b5a5e6028a02cc001162a000c05a800d11b600046208c43114e00ac61d8bb1159a036c09a95491de630f425b81730e964b64862859b0a1e066c54891bb1ebe102c33d945b1b9a57aca1d8059054e07fe1dd8e5b0bd9066e25b8d1d148a3e2c63d8f4f0f26190440885130c26111c4f34173914e32ec76d940114de183ca674135801a00ac06d8135014a4b6209ac003000231046218bb1197629bc063c07d048102d6006800101b64f9c022c65311b605ca006c975000300ac006800124ad006e18086e7102220cc4b3897703b20e5a000c003001a2ccc001801b001a00040c7885514d221443a680db116612dc6199507079601142548b17146a28c467e8a87236a0c72022c5cb0b9e18c405c85808037000c00088510dce1d340c78111001a00ac06d85b1107229bc53a8a79145a263c51e88f91b52006c61b8c4f026a19cc416804517f602d41e9819b18220c6c23281df03b208a417540b5800604443a688390dce214409a8a6f145a313c3398a7911f229d451e8a4513ca263c063874d077e383c60881d900be259c68587a11021011600180db0b6200340008111031e1d34428883914de00ac5168da9003630dc4c78d3f10aa2f9c02281330c720f242528113122602e42e785cd0aa619d2022c00301b616c400680010222063c3a68851107229bc0158a2d1b52006c37381350b4a307442a8be7118e16ac2d6882d189e30dc53a8a3d016a11845e8843b18fe1ac4aeb88c88037347425b8f6d15de30ca000c00d0056495c0018001001a2034015874d107229bc5168d1d1b52006c0228c568037000c406874d107229b46778a75147a29bc68e8a2d0dce006c5dc8baf174e0a5c2e2849f1431006e001880d003641a20a2c60700a3000c5c1401b80361d3441c8a6f131e34747c683dd17e2348405781df0289006e3a6883914de34743738a2d052e29b46778a75147a34fc50c801b17e210744f9401b8e9a20e45378d1d0dce28b414b8a6d19de29d451e8a1900fa1a242e28f5f03fe2fda000c003001a203400d800100a208649ee42a39f0e085c47942498f52191ca0042198e9a20e4537807d0dce28b468e8297005636a45368cef14ea28f44f2898f001a036c2d88d7d124a2cec1518f8d143220444198057106a20243448f851242257c4ec897713c6223c7af827302d62b3c2ea82bd04920b242d78219272e3c62164c5ab0c6e145c3124249905a33e4124846e857b036c006874d107200ac5378a2d1b521b9c68e829700fa29b46778a75147a0a8c7c68a191f0a116415e812f29850af631b88cc85471d3441c8a6f00fa16c457793ab17b909260ef893521de598424a88bc812b192434085ab0c4a1b2404a851680a3000c0068baf00021d34015880d107229bc5168da91a3a006c02890c90c9219bc5d2405180062ebc5dd874d0dce203441c8a6f145a347414b8a6d19de29d451e8a190d1245ac76d8ba510b2552a000c00300360034406802b189600040284025870e10bc7a984df15a5000606d85b1005600345d98d1d20c22b4461888ff1f1a00944c78811000201f40978be0804b036c015800d17662b3c618802500a329bc1c74025804a4b645688d1d131e01f447f8f8d20c22f84408805113ce1bf437f88691bde0c7a012cad1197629bc5368d1d00fa23fc7c6906117c2203c52a8025025d01465688301088e2f2c2478387085e2b4a012ccef0d02010c31b837313b9006e02d800d81b600ac006818f004a1d3442888c500a2006c25b82490d4621542f59455099e014c51c8a6f1ada20e43e688b501622254667859322dd09260c788550e9a51540298a6f1072076e45a811dad422fb2029cd1d00fa21ac45a8bd48037000c028800d118a214406d802b031e00943a68c4f17f6006c07f86a31a0a215406e8be706060efc029899b00ba2f44050d75d00cd014e516898f063a02e42e7931109520be458b879d24f1006e0018bfb10a2313c56e86e70e9a063c0888b9f003620b42d285ab183a1a8c42a85eb17ce133c8198a7b077e3b3c51c898d0f421e8c6b689a52822285c3c283b68037000c5cf8bfb031e006c0634051801a036c015818f00a2092c42884b7004a1d340298a3901421a8c2f584cf1ada1f3405892870545028642880a110aa0922050c8550bfe2dbc18183cb14be2da2029ca2d00fa162442a8b8a80a300341258003001a214462780db0056063c012874d173e014451c81db183a1a8c68288550bd603745f384cf166e581c5e887cd18c101460018b9f118a009451685890f3a39ba012c00318921af42d88851118a12dc0128bf5156e31b408e8a851a7e20e43a5859b2eae36bcaf586e305f2377c00b81791a0a2bb2012c24b000621446228c491732433c51a8cfd2a3621545f0400d80060094006802b01b601443ef80530e9a20e45378a2d1a3a36a4050804597762ff403e804508f502863a6883914de08ec05080af174e) (ReplayFast.packedGroup 6 0x1a4484a889e801f00041ae86c710ae1ea43d5877f0df21b44373800f10b203a200dc809034a0c0437380330036266c51c802481d31be41ae87770c9e1fcc181905f150a29fc0ec898b134a0a6a007c6c70da20d743d487ab0eee190c00c800f030100ce417897d13ce268451e8025952200cc4928876801f1b9c03e8a39152224941168905238a227a006c0010df2003c00688511186004c3bc835d022218dc36380250e9216941018a7f10e20f2c42a8464804b21444a6876700261de41ae81110c6e1ddc42a8d970c9e1b441e58871150a2a1c53f8991131629244e386d3197a16b46858f81004900ae181914112ce2384a7d400d80021de41ae800f022218dc37c86c710a2004c461894d18f645045428a8714fe169452489c70e92365c088877906ba18dc42880130df225348a0899110a2004c08887670da2342c2d6877906ba1ddc42a864f0da632f4006802583c2076402f87d307f9003e007800106ba206c1e986f903ee036c00086c70c5a0f4c007802b03420d7440d87730ef21be43bb85b10b8a009447687491b5a2a34165888b0eca193c3e6852b18da2a145438a8b145e26445018a4911f221643b388c30faa27c444f8887139a25c449382050efa077c388831b02d220b41828307088e1e5c659849114e603a2102c74b1acd00963b9862d07a63754102802483430d7440d87730ef21be43bb85b10da21d3c0d08a9315222a644c88d1d11f2418447f8f8d10d601dc41a87071302248c18d832316b60c1c7f941a18ee61de42e286d116a61b9c1ae881b0df216c40d0823f18da2a1451782730ece2464b9591bb194e329420d8cb1113e1c444b881e103b209ba139c6f90ef21dcc0d08180847f06842a8402b805617f20fbca911a3a01f427581f70c9d08166d6888b0eca1f348e941a186ba01f420989c1222a1b4a0cac23f1ebd01de83088ff1f1a203a007c00f0bf90096102877c801f000406d86c7005606541e9862d0ef21be41ae85b10e4e1b9c3a7877d00ee004c3b38919001e3a841ce8025150a2a1c53f8a2f149233bcae28ca916a63d7c8dd8cb10d121c440f081a0804b0e742ea835d0eee418447f8f8d1066015c407897713b600945498a911cca2914ae28ca9228a351c2b1849709ad00965a98f5f23761a24012889f08521d9203bc6d30e9e1df4373874b0df20d743bb877f00ee003c1ce88570d023db47509317150a1f643ed872d13362a444c8888f0816096c3b2830123020cf4443889f01c206244b881d912720c6c148827284b7064ca2d85910a1d003e369874f0efa0bf437386f906ba1ddc3278897060601f45a380bd15222a145a9916b1322262c65e81d103b2062c3b28387059a089400786810b560b2c465400f8baa16c4007861f091e096a0c5c07d1336062c3968de484b71484a2d410186ba01f4548888f015a102c063d45b0ec901de3bf874f0efa11641ae87770e0e096c42b8077150a29fc4c88cef2382031a03bc68106ba18dc3bb825b0c9e1ea43d586e708b23e344368019077a017473480c715222a5c51281010ab601dc0c987650602006c4c54193adc6498487141018eee0d7431b868100ea120c44f86c9031a04042978a130ec901d603a819309061b22063c0190d0218dc3d487ab16a60b2c24180c7113e287ca79405d94462a4c5a982cb00b9096e3d487ab00fa0034548801916a645ac4828df9113d00ae00086c701b600ac0ca40038006096a286c00310b9142600186748a0f000c33b450180062fba27cc0030b291026001840887a3000c1e8439380060e4a275c00311d1139e001858689b3000caec44d180062302252c0031171127e0018f348927000cb0d44878006580a23ec0032c1111ee0018ac488df000c55b4465800629a2230c00314b91016001883c87f3000c9dc43e180064c321edc00319350f4e001880c8793000c9f543c7800620121e0c003285d0ee60019424872f000c9b3439580061f9a1c7c0030fbd0e260018adc86e7000c627436b80062f421aec0030ebd0d5e0018bfa86a7000c5dc433b8006303218fc00318910c760018c3685b7000c62b42c98006307215ec00308090a8600187ca8483000c620422980062e7a09bc00317cd00ae001880d0c5a1de437c875f0e4e00ac009876712323a8409b81c882cb3d7c7688a91228a527209bc6e7060601f41e5818b14be28e4548809d124a38bc116916b03b236fa015c0030c5a20343bc85b10efe216401540c78d0233bc44789c70f521eac31b80570032278c44f8f8502d60b24466405d911e120c0b2889e8057000c37386f90ebe1ddc327830300fa0f2c51c8a91124a08b48b5888700f2227c4908977005601744358897013a2a1453f913313162694973813708dd01761e583030f5600647c6864914fe240c6c089a5026e53fa015c0030ebe1be432783cb0eee003400c886b112e027454280bd03c228bc59040198f56235a006c3cb0606192406289028003000c01580011762310406d800d0222214416d8ef3096e00645f988b518da2a14734898b0b4a30544ba88c51a0a166c42a916f01ba2f7c02e8bc88033000400c8b1480b3000c6208c2f158a3db200cc003005600344288ef3000230ec5d88c4110aa2f7c03e899b14722bdc3518d050bd6037426780190f9a1ccc12592d8803302c4630840b22462f22006c001162a))) (q (q (ReplayFast.packedGroup 6 0xd74015864f062e1dcc40d809f00261d9c48c839318da329c5428a7f151628bc4c88cef11f20504918888b23761594095830506c5027e37c862d0efa0604015c59b06ba1ddc03e83cb1522003c3b988db007a43141c387cd1116223433d840b02aa1b6a003c007071e00041ae881b0ee618b400686bd0df21b1c3bb80db0b6202b4393802b0eca20c417083011a2e2be414c877d162228bc734876303b2027c04e80130ece230c3858aef0d3a270424a8182813b1ddc1ae85df1a2d00ae000877706ba1b1c37c862d000e1dcc40d838f001e193c015800101b60034003877706ba1b1c37c862d0ee6206c1c7800f0c9e02b400a87490d7a16c4b5280130ece230c636809d15de2a145438a7f03b2270454889911492271c91886d3258a04bc34585a52366479416587d509ee0ea200ad7712eba214c00a80171d120e6a056c0010d8e001c1c786f906ba1dcc3bb862d1036003c327885900021b441ae881b0ee6003435e86f90d8e1ddc06d85b100261d9c48c83d107ea02745778ca7072607644e08a39152230440ca402b8efa14ac33c400f860601f420989c11522223c8c8888d162248c458f82bf03be07848c74007800218b400686f901b6003c45280ad005602d43a480e9000e1d940b083010c9e1694363835d028600bc3b388c30da6370484d897d110a10ac0f081d914921e5409585111951001e00788a5000e00aa074c001016a1d2437c835d00fa266c00380e90ec903e6000835d0df201f44cd80e9a8e61b4a003c00d01b6001c0b040d9819a036a05ac0db03420032015c0010c5a003c0568459001a1be4363835d0eee036c36886e7016a004c3b3891900561df40ef8889145628d46778a371946271c67e8e2f1c763b7c9ae8ff51a1657143c98cbd040e133c3b282670a26193c06c87490d161694449909b1372111c0b589730da6188c659886505a6042419140d9885e17acbb282ef053a03e2015c0010c5a02d448c876700261b1c368800f015a229400686f901b21d2434585a50056193c07482bb0ec900ae00087490b4a1a2c48c876700261b1c36886e70df21ddc181802b2e4e112c31889cb0ff10366000862d016a24643b380130da2003c452800d0df2036c06c864f006a1d941808193254e199417e859b218a1dec57481c9081610c464a86a1040e11cc12f41c9854e0f94b2286cf03fd064e006810f01b504ce6eb86df0db606a40d38599002e4b94032827703fd00d601a842f032613a4a2d410f85fa00f4862877b1b9a1f8cbb2843105b203e4a1892e481f3444c1dd40e986021b9c84d923d089625f40f081d9085604ac5248d0a81b3036c00680010d8e1b9c37c835d00fa0f2c51c8a910426031c25486311c6a2c5a063cdcd0b3600f43bd867b2eca143c35682df018d02d600086c70da21b9c316800f015a0d7400686f901b602d43be80d90e921694152818081b3229406c82530c9d03663be86c70da21b9c1ae83cb06b209343b240b5801a036c05a80e8815b000437c86c706ba215c3b380ad004a1df40ef80d911110096000800d004a1d2437c924d0eca0724180835d00fa108c4cd8c8b0da502b6000885700261be4363835d0da202b43be81df0b12036651a8cfd197a0722056c8570002003401280db0ca622940e4802b85fa000436887490ece003437c835d00fa266c51c8e2f040e1dec3f186d3003651cc3b24025808a036a00dc2fd070e4a7c1668351090a10e407c92c6801f0004316800f0e92006c06d85b100021be43bb800d0d7a1b1c1ae876715de2a444cd801307ea230c012868b0b4a46cc8f282cb0f9a24643ea802b0c9e03643be81df1112027484d8a2b07ba0c1418389c70afa25ea012c00d11b6036c2d880010df21ddc35e86c706ba1d9c5778a910026194c01280ad0391036600688db00021be417e8763249a439c3698cad0eca0a844cb92e5054e102c1798758815b236c1a7802a804b1d9c368834f1ebd006e000800f0c5a00043a4800d0df2006c42b868b004a00ac0c0402f8fc2236c17e876321ce20942d18f9080571be41ae83cb015a56fc3b2802f01b10096363835d0eee050c012401b801a236c00087490df21b1c1ae80db0da21b9c015810f0c9e04bc34585a50036190443496eb150a14d4960401b80021d2406d800d0d8e1be446d86d10056043c327812f0b4a0d741fa86e708b21ddc00d877d03be16247ce809d14560f746778a371402262440891b3237e08b422389b909a648a200dc0010e92036c00686c70df21dfc46d86d10056043c327812f06ba0fd43bb82fd01d21b4c7c8813303520f9c00d848d070e1d92087c35d0dce1ddc181807d07962d1c51c8a91013a2a14a7781d9021e262a015c0010d8e1b443bf874906ba1eac3d4885710b200aa074d0c5001900ae2d2868b0dce1be41ae87770c9e03a4181934f0c86489c3ec8904801f0004316800f01b6000400686c711b600ac0d0c1610067036c066800c805716c437c87770d7a0d743b38aef152228e431586d0801f0004316800f001a000437c88570d8e06043bf835d0eee0f2c015809d0da2077c162877c80571b9c181807d07962d1c51c8a91013a2a1453f8925045a07840ec8a2f1316269401590750535003e00680010df21b1c1ae877710ae003c16280258efa06040ef807d20be00bc4b28a910c86223c4468d390032) (ReplayFast.packedGroup 6 0x401c81410c62008c04888a70baa000401c86bd02d60c0c03e83cb11e2417c4818a911a422a1453f8a8903a200a44d2817702fe51a4348815b0d1e06046038c4517ea517c5f292650f1a04f20c0c07d1522229cb6d8181110d056e453860502b506064f4892707960c0c50e860921ee2f94379818882ff1db42b04177800200e49f688a70ea2062c0bb84af010905de2a58bc082d7000401c93bc8283050407c415180720e120a0c09d000200e42cd802302860e3c0a88bbb06a62e945d48ba728aa18f42099203028241320a8c001013a050c1c78039004615c40008039277a0c0c0a8945500fa4fb45378cbb02b618f43028be516e21ca4932415b80fa27041818beb157a2dcc209821882a30c0c01c876d0b360c7c1ab83b906760efc2cf81512a16117c171818d0dba19ec7f683730f665bbc0494151938626fc69f898b19de20e43948eac8287166c46d91f10db606a4bb28d8505ee0b020a0c67b2d29008e0a0802300024cf41c24141813a01b4011c12f004504ce180845a813f027c38a4109997617dc3a88b90802b0cec5c78c090ea2005465d4023805615c4015809d0d7a008c37c86d10e82193c08480ca8237236c3b782fd087202f2084c74100021be4084864e81970d7403e8a9113820f2c1818777071e1dcc0658abb08263ab4918845f1a721f6c342410986ba0f2c36880dd01d21d243b3859d0dde13045334023804603e6015838481d3236c3b6859b0f6602f416081a70d3e0bec23486e0804700ac011808981120cea011c09d0b3603e41c7869928aa008c5d98ba7174a104c42b89eb176a499404fce3d00a718c4b4a402381f251541c7809d0baa00ac35e88570266014c41c810f00fa046c4e08a91188a2e645fa945f00460422029ca6f14ea29b40748d1d131e027c03e8053147a33bc2168ce117c22e2c5f18b810ea22cb2099c85701f202742cd86990002118c27184df197e22c429486590c5e05dc36e411b8ea20212087cbd517c210cc5c54109a4622ca207cc00101ba0272074ca6f14ea29b403e8a3d19de2f845c5828117c5037646d86991b9a037432c8d8481bb236c34c8dcd05820bec23440d9982e38bc60c40c79b0a054494840c58072000205ec7b3069102d65ae88090c8221a2056c4d90809028e1408b68813f0cec03e8bd6813b00ac0cf404b920a46ea019c76f0f66292c0bf8100805f215c5f1402babce000200aca7514da28f46778280801b10bc1c3876f15a6429c03d885914963e3c6c283e708063c4c1dd4007a3763d7c1638e2e8003000437c835d001a001c015801510aa193c03e899b024a2154327877301ae1d941198f08802b00041ae802b1036001c428803f0ece1be44a6800d118a0444363877701b61b4400a877d005e1d2c2cd97571b5e1b6caf5863105160be441287cd016a1b4a017c001000e226c000835d0056206c3b9800710a200fc46186f9129a0444363800d01b601f44cd802f0eca388406e8d050e921694101910914ce29fc25480b90ba618c4438402f80020d7437c86c7000e0034428803f0da200543be802b1036036c428803f118a04441ae877b0b363bec8b78daf0e921b6c2d286310406558a015c001000e003446280db0056046c368402b8002001c428803f0df200343638015004b092c3be4015929a0d7452f83cb1135003e462843b13ea1fbc13f4007800e0004316800d0df21b1c1ae80db00561c9c007838f013e08ec92680330eca193c180802f01b21d9c46180250e921b4c2d28dc112fa22142158429149232a43aa851110ee2902007c02b000e1d2c000862d001a1be4363835d0eee036c05187731036003c327809d002a02b43a4877d03be04bc34588590026230c6368a8514fe28bc4c88cef138e1c4472b8e09009502763bb835d0c5a1dcc3b288310602027414c80131186262c6368ecb2b7e34742f18a570e9102b6000877706ba1b1c37c80a30ee6206c007864f001a5a9400a812f00261d24636868b14fe33bc44587cd0409028e00680010df20d7406d809f028649343b283010066193c01780d9118600940df815a80670004926876501f200cc3a4409f91b60582015c0070e960004316800d0df21b1c1ae877701b61b44373874f0efa00ac452838f007a43143e6879d0da6027c3b283010146193c09a8767025e5c4c0568631254e0a2c05a83dd017a1d2434585a51b82262c2158429141e2c8c31040bda54e07249448430816b21c42c08a85150e02f4062899114920c6c2a48ca8815b0bf42cd810f0db61f8c30540a38df20c04862879d007a1f341ae807d0796108c4cd8a911126322c33d87491b9a0114052863114861d9a04fc00d218a1e7401e87cd05fa000436386e70df20d7406d8387062e10e432796ef060601f41e587671522027c318865302aa290c2058892813f00041ae86f901b6003418b864f00fa2a4401e838705fa10e4b778767018e1f8c00dce53003500ae00086d1000e18b437c86c706ba1ddc01587650602027c3b988311a2e2c443968707111a36cc636409f80020d7437c862d000e1b4401587650316193c180800d01b61b1c3a7877d0dce1ddc46d803d218a1f3404f8767025e066c548888b2376479433d840b0e9204cc0e495ea813f43143ce835d025e0294051863102b500ae00680db0002001c36386d10e9e1df43a5862d0df2)) (q (ReplayFast.packedGroup 6 0xdc41b6877d0ee600cc006819e806701dc316877907a603e4020868106ba18dc37c80010da60db43b983710efa29ac1e584a51232180c0198740808300041aa81230df21b4c1b8877d06da1dcc17e81330ef20d740978a6b03da1d04322804103a20b34112861f02d617cc07a80f3002e148c07540f980ee1de431686f907a6000409180db0da60dc41b6877d0ee605fc34081010ef605ac28785ef0bd6164407c4101a8b60404253417f8df20004369836d0ee60dc43be812302ef05ac2f592610c3d04ce11096cc80ef01dc099819e82d7137c271929f28b504ce00081ed09e901de4f680770002036c20383d302460d541ba8b7b170a2de45be86810e9a04cc96e82071da24e3a099c37500a22de45c284f5080e0f4c0918a6b0a022d2c548840b2e56516c5bf84df097638642f785eb01f303d435b407780ee406204ecd1d219245ac50c407781b6000420383d306ea2dec5c28b7916fa000427a85b10baa048c3bd8077085e096a03bc74d0dce0dd45538051207a048c19a8a6b0a020c0c51c8a9116762d4c8b58887113e20ec4ec8077150a262c2d7939703cd008e3f488c50b361d6c0349110800303e4011809d0002119c01180c5918a1a8c050407d809200ae3b68dbb0992432c0ac85050b2e1422012cd851f2a0192000c023031e0004015816b018a0d743a48765129a072c01288551656193c103807d13360cf407386d2804b04442d288510ece25343688a6113361b4c0998024818b05ac1c280c5159e05ae011815b0139057e088859b028632fc66581a90a0d056e35195270bd603242244141867604f6300831c81f709b476983b6805700ac1c2802b0046067c463843b0192075a075c4df1f2d00a63bf8b34804f12d431040238046009c1c2402380024cf401140278046027401386a518d5009e000961f2205008e011802700520d7437c862d01d60e3c3b9881b10b21b443bb835d0ece004c48c86ef18da2a1c53f8a4919de5714685879319063d7c8dd82c30a26183c4438447148503ae07580f88123318c44540318dde29bc5368d1d148a33bc43487930c1e3d7a014c0f9013a0004056809d000200e49f6809d000200e4044809d000200e4048809d000200e40188029071e009c011936f07aa03ec1cd80fd027a18f469081098c0a050207ec0f508860d3207dc0390eda166cbae80fb01fa167c3028aa7137a2db207ec3d516e62af45e08d1708321cb407e8caa81f70f5465d8d210c7a03ea077c79d280100c6018809d000202b601c94aa8063027400080390122027400080390eda166c014838f004e008c9f680310736012428184e309be005c08480ad013a000401c813d01de181465d81418ea22da209ecbeb157a35fa084c7c719ed00c601c808910b208ec018863d0b3e18145b88b7f154e0f542ec87cf137a2a1453f871513223994677841b083a0422018c85900722fac5b98c0907aa00c45e0841901fa37ca018c03917d60f545b98859181238a455e823b073a0cd401882b71c4e264473292c502122a4454c8d1d13ca23e47c58e0518da3d3c3208b5d164620cc4968877130e04643478b5b0c52041cb0e4109a00a3d7c443867b12be17ac2678aa91a8d00c63b6859b002e5d9453284e30b1e00c425e87ff037a160a07dcabd14de29b453c8d1d19de23e47c58e0518da2e0464b86310c821e745ae8809181222844ad818d2eca1b72077c63d073a29bc53a8a6d1a3a28f46778e05171a0a0442c906480530274000802901d600e49e940eb80020274011802d004d013635281a711b60b5436f96572d5900a604e80270046000401c8029041a00b6064802c805302740008039004e008c01480c9291a02740648001084a229c46d839d009a04245378d1d25161e7421a88592e25013601c88db08b22ffc00a8b8f0d161ecc3a884350f9a3b6a014c039005a5234016876d017a229c01c88db08b20e74014863d009a04245378a7514da347451e8cef25161e742b491e518320a045c8404d91b60c9c86282fd007a4b943ce8d850f9a06c46da402d809a01240a180390eda166c46d85030d8a138c283801705ee00b2026c1430072236c19382fd007a141c0d48575005900a622c839d0c1a0052013c023013a00a4013835d0eee1be431686d10c9e0c0c03e83cb13362704548804d071e1dcc756841316221f6c22e91b3052a325c3a4897f05d65d7442340cb81d61d22013c09d0002009c01c8570804f009c04e813d0001009e065804d071e008c04e9455004e2e9c20980010b361db401c8ba90c7a46749328a8b0f9a27ac47c87b323721172013c0cb009a0e3c014815f0046027403e8a9128aa1af4000803902b603bc01385d50d162a3456c40ef80fa2a444e0830328aa301c5fa945f01f618f45f28ead0f1a31c2013c07d15220c0cb6d900510762824304863d233a240c5428a89004e0602065c16b013903260d388db0b363342026c029013a000401c81a711b6166c6688384805300a43278001013a008c37c835d07960c0c368862d0d7a1db401c87410c7a032c05e87670026246402686ef148500a607c809d000200e40a08631004600a462582db17762fa40778c0f0796167c064838f20be2f940e886ef02fe3142064c2db079600e4607876d017a31443778a6701922e12014c09d000200e40148088827b00e40444029813a) (ReplayFast.packedGroup 6 0x2dc12a828b00c63f9c84f802902ae312a014c101023630ec5e48029150a29fc7348cef1bca1cb47974029959a25a492486430c8200a425b411b878a1d345e58b7d0612046c4cd89c12cfa3fba08dc3c51a3a269c4b4924907661bf4a3d410195722fd41328bf2816f00cc075802f01b602cc41c8a6f14da29e45168d1d134e31d447c8da90202312c5e98c4306121b9c80b8297016e427c6f48bfd076a08541e28969246e006a05bc0b70001040641c8a6f145a36a45368c7519de03ac01780db016617540808009801a09948028bc928760c242118de50012405c23b4101ad362f2a075c001005e036c05993d92eba0e0c080838f01d61d2c12a859b251207d4287801727ae583404040eb806608ec41c8a6f14da28b468e89a71b5203ac6258c430dce0a5c5fe83c512d218c432186410b9612a43878adb061e48140db827c820300041c1975d24c23f9cbb280170cc204c42f5858b09d211fc12b40eb94f223e45368cef14de347407583c512d203e6924841308ba117c32186412476203c4b140eb800203ac132846b17e503ae000846b17e9036e000823b17c22ad45f48bdf114e02bc3a68bd5016f20e417e8a6f1a3a02dc2e58631254e500463d83f10f3a10542f040b78e9a20e45378a2d0952556496540b3800200bc9ec86530d32166c04186dd1fce5b2c0d5404b8ca61a644528dcc8087215c25b8ef328521c2c9c68c6e80831a64bae8463016618bc42b8eef0a3207a2017c0330baa0f4c01780a50096583c96c8a6f14ea29b453b8d3f145a34744f28a3d19de28946d480b700862f845de8be917162f745ef90051afa3b7c74d8f8515ca3a5c31b8681163a04fc09c8040816f4b641e9960f14de28b46d48a6d18ea29d451e8d1d29ba02dc6258bd3187222745d08b0b0dce0c2412490c91d3639c4644880f0ad6289a05bd2d907a6583c5378a2d1b5229b463a8cef14ea28f405b8c3b172e0d9c5e440b79a3a0f4c84580b718622f2c0478249219245ac18491650d0e2cf205bcd1d211602745ca8367178d02961e9831f026e0b6c120831d06d60f043a6883914de29b46778c75111a45ac3038008809708ec1e9804b00ee029457b874d18960f146188b7d089e469a052c3c5005e116484f83d3107213bc5378a6d14f23afc5168d1d19de23e46d4924908ba117c91d8541101e258c05b404b805e012ca4b80950722010e1e9883914da33bc0218c43185e2f242118d0c80870f4c41c8a6f145a36a45368c7519de29d451e8d1d01b60f341e780a518962f4c61c86e70612092402182a313ce2044419896714b21792052c3d304ca30c4340808e812b00047f380838cb6350a025c03307a62f8455a8bbd17d22f745ef86e70e9a20e41248a6f14ea29b453b8d3f145a34744f28a3d19de289414b89251f0a2c743248d2118f63bac09f813910ae1a04020c09515e100be0178145063900be02092d9005e53741e280db005e010496c83d301065372017c04125b20f4cb078a6f145a36a45368cef14ea28f4a4b802f29ba25d49ee826524ad00be017800125b228b46d48d1d07a60e0442b84b71de631ec052886b1876310c6178c3d079e0f344928647009500be5f08be917160a0401740a58002347451683d3136e31146288c33052e0272020c23b07a60104a4b8077078a029406d80eb0e9a312c6188b7d28be4bc2075cc43179e30ba06dc3d3107234845378a7514da18dc3218a3d19de30c45648c39041e30ba052c391010720e45378d1d0b42492203bcbe1156a2fa40578bde808300047f3816b02ee13142f785eb01ea1adc2b9808280670c54000401b8c82190c4048a1712de515a007c2790775003621391c48003000400684070ee6047c37c400d8002048c006924d12a2003c1d186f8801f00040068123249a13d2006c001001a063c019801b001a063c0008123001e01da00dc001001a063c019801b000200340c7804100ef254417283a2808300040918355118e10ec42a82fd2ea6122c1cb81531161006e006818f0002006c019c40709e5006e0008123001a214442a818f02220d54463843b00360d7436887790026193c3638637079621c45428a2f0b121df417e97530916054c69e81ac80370004091800d10aa063c17288c705fa5d4c1cb811106aa10ec24581530a12036c1ba852d16f2516c561400d8002048c1aa803300821be4369837106da1df43b982fd001a0c9c3b790c511b6361424981a9253e1004246400d8066010400686d10c5a1b1c37380db0df20004369836d0ee6236c1b8877d05fa1d243bb835d02460d5409a803d218a1dec18b876714d60c0c1e5801b0fc618c432981550b4a1a2c2058e8a803700041aa88db02460bf421c801a80830034a1f8033001a00041ba8b7d170a00041ba82e5080e014446d82fd02460d54453804102360c9c2ee80770a022a448dd840b0926431203bc42f051d0106000837505ca101c02888a716ea236c06d8b7b0b621d3403b80410cf61a2c3298dcc80ef0dd455380510d7a1404577938e80832a44197888a806717f4006c001001a01dc37c84f30df2000409186d306e21df401986f90002048c369837100821df203bc00d0002048c20384f50066000409184f50083036c2cd80a5218a05ac25780830aaa0ac415040338b3643140b584af0e36020a006c001024601dc37c80f90da6)))) (q (q (q (ReplayFast.packedGroup 6 0x1e014800701fd00a601488a7000e4f8a017c08d000100a600393e7000e2bb400393e300521d3441c8a6f145a36a41328d7d14da33bc3738d1d052e29d451e809d008500a69bd80078052001c044400980020e3434c8dcd218a2edc2344007800e00a40804007805248b400380a5005e427c01480091896303c5f48bfd17a61b9c3a683c506122f9441c8a6f14da29e475f8a2d1a3a269c8d08c7511f20a5c70d83b1076611547d34009800e0294017909f005201dc0048ad117962fd4603812128d6166c08d86bd17ea0f142ea8699008229fc4df851500a7014c22f4009800e02940178077213e00a42ea874d197629bc53a8a6d145a347451e8cef18ea36a48458b3b00120274098804102422efa03bd09f17c22ad45ea8bbd0e9a01dc65d947d18ee29bc53a8a6d1d7e28f4677917f1431029600380290baa0c7c09b82db0482029419d836b0dce1d3435e8309107229bc53689e70b3e0102017c029005e48b2020c423061233bc63a80c1162500be01786bd000e00a40208c4b181e2b845f48bd30dce1d3407c8309107229bc4f3859f02450106014804127d9023e5f08bcb08460c246778c75011e03068b28d3901810106017811f0d7a1d3465d8a6f145a36a46be826502460102098cbc1099a0c240ee412380021a6425b88db0b3603241a186e301c6120417340c1a30228ea003c00700520222003c029245a001c1c7802f0d7a00a40608c4b181e2b845f48bfd0e9a03e427784b70c7a215a060c02901824fb2090c3c5107213bc5378a6d14f23afc3258d1d19de23e48458a8d1d5a48c46d0845c8183001c1c7802f0d7a1d3441c8a6f145a35f46d480c1023f00a49de4007805248b401493ed0052001c080c8a72955001e0148007295503e6373874d107229bc51683a5280218f402040e38f3a12dcb778822800f1d3441c8a6f145a36a401786bd005235f400380c101c503c6000975d0456118a071c00107022e2c24e8099009203d40e890ef095208ac7db40078e9a20e45378d7d145a36a401786bd000e030613280438b4201063a6883914de28b43738d1d052e29b4a00886b25960f3c64084ad101216e4146400794da33bc3738a75147a1d344928459066a001c0d18be2805f067c014c02f00524b64021831f026e0b6c12082290dce01041b583c106120d9c6499403133e0dcc1c78a3d1ce202a63e6816e808308a409b80410152012c1c740a980025d7418f86e705b60e249ec883914de29d45368a3d19de08b4492800d110e012c1ab81ab151a3ab433d87cd07c217ac2f68f91099e1cdc105896713ce0c44403848f01e60954b3a827b286d012e46d80a88087000401492d9005e4f6402188a5071e22d4453804b18962b845f48c4317422e1437380a917a60c2410882550516036c5858e71018215ac5158a3518ea26244b6833d020605b206dc2110dce28e451f89e712da268419e810304a2093c0ea89671912071c07840c197a6312c62186e700922e845858e71099e1f347db816f09523212054c00127b25d74054929f086e1a846eb93c70a9a19840f793a281530004724838127b253b48a780632862153416e9764808700a496c883914de29d45368a2d11ea28f463a8da90182010c62596df17a62fa46218ba11616116418486e704223a6c64482a3067a39c44f384210ad612640548a51110e053446f4043818200a496c883914de28b46d48a6d18ea33bc53a8a3d134e347401785d501b6427c58d8043024200240808bcb0a2a0f143088f3080874b642ea86530b9612a40218be117162f7c5ea8bbd16de2cec63b80e304c1036e060802925b220e45378a2d1b5229b463a8cef005e175407c80db001a00245cc8bcb011e247c1848c6f1bca3fbc347916505120824070889f2036238a06dc0c901b503e65368cef14de28b496c86530b9612a40218a75147a4b6442b921a8183000401492d9107229bc5168da91a3a00bc9ec975d008203e46258be918862e843738e9b01822ff42779249025a18c432186410f3a5bbc2e685cb102212a487781d512ce279c1888953091e020412a84c5251209ec293879a81830004621975d27b20e0446d89b70182314207cc02f008200a496c883914de28b46d48a7911f229b46778d1d023e048408083c501f213ba090d2d914de28b46d48a6d19de29d451e8be117162f7c5ea8d7d16763a6c176411f800200bc020975d00524b6441c8a6f27b20e0406d811f187626dc46d80c11889047e00092d9107229b46778a6f145a36a49ec826511b6392408f840b253e32ac35087cd271a0bc4371411f80020e04229914e81b7000422c8a6d19de29d451e93d917c22e2c46d828117c603067c896ef0241010632985cd0082172a014c001005e4f6405b8029063e0b6c06088a5071e0e3417e80b308d6036a060c2410dce1d3409b83890d7a175441c8a6f14ea29b451e8cef18ea5b6c49280c106d60c245898de52302279c10a856c81830004120874d107229d451e86e714da33bc49281372db629e447c93d9016e08ec9d783bd01d60d5c1dc82bd2462117414580c081d711ac0004029800200bc9ec80b701d600a4452838f071a0bf405980db88ae0b340648d5a816f00040fa81eb254e1282059c00105fa0e34a7e83df1a62166433094310652069c6eb93cd1ca60b32014c00101d600bc06d80b327b2) (ReplayFast.packedGroup 6 0xf841b98fb51e5d02261c782db067617dc1648357063e01f41148433028229b467791bb1d5a0dcc3e687b3010b00043b6859b0af21eec38f8821097a07cc17f82cf01e60b42021c04100520b6c0308357026e0c7c1c780070086000439a8229086629b46778a0700720c72020c0290082022203ec76f021d010601482db00c20ee41ab838f000e0104021c1ed078d010600082db063e1cd4114843314da33bc8dd80c2805300040218061071e001c0148c4b17d22ff41e2807d17a6427c18494031742368c62886ef17ca303c5c28361008101f65fe807d181e18f4277874b0ea2043c5d0407d80021cd45d0875109de18dc020c039187100a60218061071e001c042909f00522f845fa8bcb014a0f141848039180e18f48ce8be524ca29fc4d2814b0f1a2c3a014c061010a427c021838f000e01f4047809f078a01040148cbb020229fc4df919d249225a455e8bc118124fe491d864306122a44121913c8083000404783c50df61dfc6d1804108662e245c78309233a0cdc53f409f80fa4ef2047c00117aa2efc5f583090b3e500c89e8b8d1b462fda03ec00100c2021484f8043071e001c047807d203a00a465d874b020229fc92489690f3a18c4525963709c101f6047800700fa07b404f408f80c2021484f838f000e2f545df8309280607b45c6408580c2001c04280a500724fb2042c04300c20e3c0038085011e4dbc0748029197610cc3a5810f295a2e3c31e9264821f337400040e9a77a023e0008085008601841c780070e6a023c04f8bcf005210cc01c8b948053104c5378a6d14f200a468e8cef11f249244b4900523760034b6d923b0a82510204fc04300c20e3c55a94d917c6043c5c58a7500621d4451e87a70f4a4d74176408f8002001c39a8085008601841c78bf7171a1f3c3a8847500722fc2042c001008601841c780070df61dfc6d1807d011e027c02084330109010620983c514de29e40148d1d11f246749248969157a010204fc04300c20e3c55a8bd7021e2e2c31e859f14de29b469f87511a4250044fd8cef07ae0f648028c8317020bb441d81850a7e24cc11a8118811f2f5455c8beb171a127c2cf87511a42500465d83cd079e29bc5368d3f166a33bc0c29005001a5b6c08b83a70252221a03ed01d000d010e03e80432955014e2089238808701f40218c07291601840218bf517c20f1404f909f01d21af41c785d50d32023c53f89bf0a2a117c318818d2501010e03e838500c2027c84f80e90d7a01f41c785d50d32215c021810114fe26fc030838f213e166c9de936f078a014c4b4410199de31d479791bb14221cb4a6c84db1799027e03e93ed013e01f41c2409f81d21af4030838f000e175442b80430ea2000442b86990b361cd45c68b8b173652b41e28413013d010e030838f000e1bec65d8a7514da28f4677946900861bbc71791bb124a05c2021d41f17c62fdc56a804281d301f40cf40a597c22fd4a2f8c31078a113c361920280fb001c39f8061071e0292030c00100fa0b6c09b831f000e01c411480e9028201841b58c9306e602f4106406180fa001c0748061028103a60038039000201f40038071045203a416d8137063e0f4c18e868102020dac1b38e6b1625040603e80e9000e040414340e9800201f416d8137063e001c038822902420f6c091836b192603a41b94123800e01f409b812100c20f6a090c001063e01c411482db01de0dac64980c390ae0dca03ec00100fa2fa400380710186303c0909363279e2e8405e817c824301f4061800700c24d8a061c07d000e030c01c8ace8187030c9ee4061800239241c080710eda0124090806107e6483c8a784bd253e137427f4121800201c4024876d1c92236c6c28cd3086a0b0426382f709fe15e4ba6411b82460482060c00111b6194c42b81271b0a0304b0281f309963da498382fb056a09d408d8593044e005a08dc8db19ae0fec36d40c1824e046c6c281310002132c2618719018104c600086530e46174466680810b32147438b41278002194c0d483f301aa05742e8924b024d046e381800080fb01f408d8151000d048e00088db070201840d48659229e079494f4121800201c402488570eda392446d8d8519a60b0421a8655098e0bdc1c585590aee1fea08fc5590946174208dc07d159d03be000838101dd01f6000811f00fa1d2c0038071253a01240cf81430b3602f436285050236141c38d815927d1047e03e874b000e037407cd29d033d02763408bc680fb000404e807d197629b463a8a6f1a3a229c0038071033e026402480f9251602f43ce811b91b61db42cd82c1086a140c17b974c81f3301c2669524817b1db406480bc8133000403883811c92374424e809919ee03d428687b3017a5bbc38c93cd1c320d2a04ec09d01ba001a04ec19f00fb0004453800701f201f49ec931b00c6000426490cb013a36ea061c00127b24c6c0318cd307e207ec46d8d8505f65bf415a938327d2030c6669765195e17246eb8d65102d01f6000800700e201f2080c00100e20e047cd8cd31b0a018c265960519ee292c286851f1c3236c494f94ec81f3229c052c0a5000d03be7cd8cd30cb61fda060c08127d1029600084c9219636ec041809d999a18c40774077862222f2021ccbb09de29bc5368a790052347467788f9249246ec020d23b0a822cd2014c4131d7d)) (q (ReplayFast.packedGroup 6 0x1c049835500da20dc2ea83d312ea067c7cd8b7d170a2a9c5bc8b690dce18dc340800d145629fc74d8c7b21922b9447f8809101e20441de89d500ba4e8473281d11366105c38789670952262c2e583a70d5e14243e681d2801b1a0431b86e719de28dc4e38b3b200a00346868845110e11044ed8989082e259a049c37d0c0e2e52036c001033e020c7cd9307274601941548c2100ab1aac943402380021dec0b5819f1fce165c26284fa800f008c07f80552d56001a02ac02300da01541e9838f114a001c074820c80db01541e98445000d01560038899004604dc003805500da0dac1848851090e1fa4120809313ce29bc56f8229223e0a4c14340938fd204442d290b1059101b6b55800116b21d840628125050d015602a8899000d015601182db026e001c02a806d0676167c09e85f705924164487848718d619ec26a406d80aa008c16d80f3077204dc003805b01ee0dac1848d970592489c243810301a50156011800700aa01b40cf8055804603cc003805b01ee024c02a406d80da0832045c8db01d1022600093d9159d01de0008757141901a632180888037190c320880900ee006a033c5450001008e00080070ec2019c2cd80f3011621443f488c5024a008c03482b9104a2d646d7843f055a11340bd8df10dbd022e00380cd116d021e04580870c150336003806701e6040406680d30a1a0156000859b0ec2194c9ec802f0b9609540f7839900aa13143f8920d0d3e0aacad340d38002166c3b080d3133a08dc15582a90fe1034e00093d91f210336000800700ce166c3b096d9267a03cc080909f071e033408184b70126043c069811d0f9a048495381f505f2208415392c32d6e0202090c7611d9a00ba08ec38f1e5e5ad2087c0f3152234749bd92490cbd024e000859b0ec2194c02a93d9005e1a7c05b82550446587c0e782f9054e024a081c0010b361d84b6c87e11d9a00bc04092a72aba4b0c4ce410181e6019c00388b701ef03d4023804909ca143407b40f98b361d84017822f1bee5bb445486dd035e3caa07bc59b0ec2194c02a802f0d3e37da07ad6f50001011e000859b0ec25b6455f8047045e00bc040973b254e3e44aae899c81e7019c00388db116e03a6000820102c1031600087e9070235c4630930f030e0d14b60406784e2001a020c1130c7e0f0c8e640078082019c062800700a2029406dc5ff05910316020800700ce01442ff815b0591019e020805a809f1a0c027404180ce2b3c0a8804080cf019c00380a50082030e3b680f881434d440004067800e019c020803902be0e12033c001008201c40248007022200ac0cf4061811e2b3a020c00710a212dc0208061118a019c3a592d90b363bec6d780c30e9a11bc5f08bf524920f1454588f90dc6063422f948101422bb2061c59b118a214425b8bdf17e622d492483c5151623e4371818d08be3c440508b1480cf01040038851096e019c2378be117ea4d1441c4067800e2144020806100ce02c61c280a5818a119a033c00710a2010403088c5014a02c4033960e8163001c428804100c2036c23380010082029406d839914de29b463a800710a2030ca9995150162047206dc00710a2010403084b7000223142cd916f27b244e431881db2801030e0008d1d145a12dc5ef8bd517c632e470f81d1077a1fc2033c8b516e217fc5f686a31a0a019c2cd817919a102960038851096e01040528060816322d44db40a5918a166cbab8daf1b9a57c4371863102f2500468281da80c3001c0888391121212dc41c940114de18dc68e8bf1025a2f72020c041000e01840ad838480c3067c020c0070082010c96c4041800e214402084b702220184052809f15d9029661884610c6e5002020c001000e214477984b70222018496c804116aa012404f8b1526f64d4c18480b1014a12a496591091456169463a8b92814b00049ec825507e2231c73782b10b36029421e8daf08e60caa052c00127b209541f888c71cde0ab40528488816300045aa935306124f6412a83f10516231c73782ad0092116442881110816122405284a9259644245158a350b4a16b42d58ca318ea25b45608b9118322dd4685814f0422040c72840a58b36172c28286cf0ffa02c204fc00127b22d5446386a31a0a15341f882fb16a206ec0eb92ab01ee11cc541404180c24b6402088b308b2001c4288ef3096e044423d8bdd15922e54567808f25722f1c184804916f2027c5158a3718ea1cdc66c8e50813f4b2c74d84a901b6172c56b87370a9e1422047c001118e10ec6f38d7102ea03d43588e5281130f3c4384061800e010e00082fd118e3f9ca18877b1b95010622c800710a23bcc25b81110082018496c960f18fa29bc53686310c82190c5168d1d18ea36a4435804301121afc2284089948a28b41cf83a113ce405c2d686130f2e30f45cd89531971018600380610e9a092c4ba406180020bf41c680070082231c22c88511de612dc0888839280229bc53686310c6e19043218a2d1a3a31d46d4886b077a598c242817b081610f402183cd102201840dd8daf0db501865168da9185e0abc1b78bc6808700cc5ef829714f901060008851096e04441c08b5500524b64b078c7d14de18dc5168d1d185e3b5c619402996ee0002003c001008200a416d8061077204dc18f838f000e010c19d859f01120dac1e383091b46) (ReplayFast.packedGroup 6 0x3a040448d2118fa0a7cb078a6f145a36a45368cef14ea28f49b783d9245a4fb405594aa81130e3c04496b2815f583c1aa80031f2502ae6418a18806b236c1294033824600cc1c28035071e00cc11d80ab08da4f545378a2d1b5203341c7936f0c0a2e145bd80af16f903360668b72815700cc05540cd871e2fac6078c0503c2301a055c007016a429c07e89d1033d00d60198385000e00cc3068035114e52a201ac0070066183408f8009033e18140668b848067048c079803503be08ec0ee81031de60e3c2d8846d27aa50045378a7514da28b468e8a3d19de36a44358147015641d414b870d006606d40dc8989035a1af42ae85a501b2307a055cc3b0156310a0d6c38f08da3bcc0df8fe4820700d400380b503022b3c953810281e700d408f80070326055c0794035806a048e42a8006806b001c01a838f07a6040608f81ad02ae02da01ac1df006a07747798009021e040423681be820302d4080410f9de6310c61e938d024605ca080c1bf021e27140808185213906fea0088390c6229bc1af85ca81572fcc0558c3c806b077c00382fd036e04740d681d103ba3bcc01a81bf27e61c3451881c7150e46920dfd4010c62071a01ac137085e00d40df41e186f602ba0a9cf1302a5077e25b81dd90b2001a0edcc150d1652da000c319000107664d5800083af369c000417582ea00020e9c49d0001072e6d18000838f34ac00041c587be00020c8c191000106fe1188000837b308400041bbad7e00020dbcc91000106c690f80008017002c00041af9bce0002038c071000106b616b8000834f2d5400040cf819e0002040c0810001068e83d800083434f64000419b9cfa00020cad44d0001064e7f18000831f14ec000403380662b6a0c6cd310001062eaae800083134b0c0004185936e00020c1d55f000106069cf800082ff1784000417d98ba00020bdd3f7000105e63f8800082ef4bf40004171a74600020b7d307000105b66e8800082d7484c0004161a47e00020afcd230001057690a800082b300cc18941579f3600020aacf230001054e6cc800082a335c4000414f8702000206ac0d500010536195800082970c94000414580660dfa0a1c03303c505061988000827f0cb4000413d87d6000209cc3ed000104de1f18000826b07ec000413383de0002098c1f5000104b60fc8000825307ac000411f871a000205ac383000102c65b38bea81432e3c3a88c0681134b6431e849f0c822af45c78c050142301ca3e8f2505d9010e0e280b4801304bc003c0090086001c03dc0b1033d001e0008007008611b47408355001201845678089118a166c5e280b704aa4bf47cc4061800259a4667807b263a2fe41a640438002002402180071f262d540038043001201847c940438012092c0cf8043001103ce12a8ace814302845f5400d971e0df45b9400980120034079411d9fce000203bc001023a0bf403b8763289a151425b8fe70002165c26288210f9a3a8432d811e824f1fac2c68820823b000411195ae8013001c006835500123ccc740400d801a22dc004400d8012022c5678d970013001c004800d08d903ce2368006801b0024003800d1d0102861bc8b8e801b002400380f3023a0e1400383550142001c0048101024e001c004800d021e040408e838f0252001c087823b066a0e3c9b7837b16de2dec5b98413078a1b9c31e871510da2f9490187d9150a0c3c33d86911cca3acc0f34129800e0404000975d08c6215c4e884cf138a33c498e411d80020024003873502020474093c74d02472dec1bd8bf2823b001c004800d02020004003835501fe1cd41c78b150112040c05b877b0b360954318832b07f20be41de82cd104221b410387cd1d4d043e12e8bfc82032df41bd8bf4811b000404693d9044207ac080825482070004044808d04aa02dc110810185f20b3207fc0012eba4f6405b832b057a0be4166822111b10036004800d1d02001a006c009000e0034079c35706f60142006c00d0012001ca4b837b170a2dbc5e78b78801b00040048735000e215c25b9497138a0dec5be8b8516de1f3c92940098012001c028837d04520da41b5800d01d6038e302833a801b016c004c00701c63e4c00380e3009200240068355070a00860008e4900424a9c33083f1229e4e8c90f929f03de1724b3380808043000446d8dcd005e00847968e75260e4ec490f40e98002194c01785cb0b9a13149d8408785fa236c2cd803d0ef604d406995710fc61b6c04387fa81c7002400680370709034e000930729fa178422b82df1ac900de10080008013001c0048f93001200340038355009603c404c80038002012402580c904563edc06980030aa64c1c28380370665034e00080c9045601247db88db1b9a375cbb2929f221a453c25c8cf6818b2e841be8b8480130004006800706aa01c406280092d62229c0598f55019b18f417e88db0b3600f406490c501c61f340488db50cf6102c0aa8dcc8167000417e88db27b202dc05982cd08ae356c0d382d51fcd002600688db0011031617e800d11b6001c1aa80c3887211e2006c00d159d027672e82cc80db1aac7a1405d972a0df45bc40238002438c59c400da9ba001c0068f93033e001c00082fd07a60d543bd96b11fce020c2cb84c52862143c41085cb0b9e1f343188257077a37ec04e8ea4801b537401180c30002))) (q (q (ReplayFast.packedGroup 6 0x2e0978001001a1d0400586d10d8e1b9c316864f001e1d940538423002a1df4108801d0e921674012cb0d2dcd007600086d104221b1c3a78423003a1d9c48c8b0d1929007600086c70e9e108c37386d31b6e267c51e8e710f9a236c2cd834320ce11a200ac0010c5a193c00787650846029c00687410da21b1c373823b10ae1d9c0098919002a1d24421859d148e2a4c46a844b247a1e4c515826904da09ac3498b0512aa277c0a191750e210056007800b0d32236c01e8dcd0caa034a007c00d001603c41c2400d825e000400580450e921b4c32988db0c5a1b4432780e90eca029c42b8767069e1ab45498e6908b600dc3be400b825e067c000800b014e1d9432783d30ef218b436880950efa1b4c000800700121b1c3a781a50422108c1b28db71cda266c73487d9145a34745498e9b11fe43248b58b3c8017067c00083d30c5a1b4404a80010d8e1df43a7814f0ef2002c3a481fd000e06144f7400b829e055c041816f00ca0bec02a81bc801300043bb400786ba000600080510012001c2ff84450591001e02d8001801222640038855001222dc0058001009200243a58007001a003c1cc8d97159e166c0e696d9098a05ac0ae813f01aa02040998254801f002c00681dd096e00044d888a7009200240038d97159e073427284a9098a03e40b586310b9221a40a08a85162a07445178d3f10021ba4388400d8012022c138400b800e215400488b7001200043a58007001a166cb6c800b001e199495380b70282020411194a2801f002c0048007005e04a4111804c8017002c004800702d604f409c84c5178a198405b85d301a204840a5822310165802006c00900021d2c10e400b8012019c00a40098246003400080070012014418f8751045200c40714009801e002400080a102124fb2004c009001a072c0968033001e00043a58007001600940a08721017212a400e803b0b3e171c9b794ab0c0a27e4677802a807700740068007001600cc0e5838f001e00043a58c0f2a8e02c46da879d1e0200ea00ec00d000e04b40128141003a002400780010e9618c431e8b730bfe2ffc01d8f01043e5d94063403b801a04b4000874b004a1c8425e84c70282033c458402580021d2c003813d02720092019c00f001a001c00e8009005a0e1200ec19f001f003439f8000801b0034000922d0e9a4fb2006c00d00022c543a68aec801b000496c874b000e00342cd81a10a1e095405b8063030205ec0408279039e087c9448259002e14142e496ca801b0e44000c00710aa003402880e3000200e402d800d8002003445380ad07a50036000800d06aa007401981bb1f26003c7404033803a0034000803300023a0403e846c80670d540b68007026e055409f8f9302be485ca2381d2803b0034000800700623e4c740815f1b0a3ad2006c00111320032007c007026e053c0af81b102da00ec6b4400d801e16c400681dd2956001c00e812e80572df45bf8df316d9007641c8a6f1a3a27ec31e859f11f64db492c860516fa2dfc3e7801c801f0774006883914da33bc0008007001e00cc018800900920e64021849b0055010e031813502b900ce60780b127f100c6096876f03ae14cc6c280d502f5003e0ee800d1072001c0078c07181e2af45f59547181204bc159801c801f003c000401d94da33bc53a8a3d17022cb4018400f80fa0124003812f007200aa006c8390002001c22c8155001a0774302800e801b0004003815508b20774af3800c801f29b46778a75147a001c1ce8b8516fa028c5bf400180020144071800100a2036c6cb800e802307544b38988801f07740038009001e2154000805106ae0dec16d838f07c220e476d8a750cf61a2c51e82c91d66139a007c00710aa001c09b800900020c7c0ee824100a20b6c008801d009200cc1e48a39145a17fc16481a104aa003c17d84a9097611f496581d10f3a050415a8279010100ce00e8049009600860a78020803b0404003401180b6000600388550002004445288a7071e0f4c10d88b68023000445b80110012077425b8033003a3a0441c8a6f1a3a21ac1de8a6d19de28b4a008631009200040e68d9709ca12a407c8c8502f2076c0e8809a8023077425b8033003a3a04a0080090c6e20e45378d1d10d6051c51696b914da33bc02c8b9518662fc461c8011008500760ee84b70066000400e800701ea11b49ea940114de18c468e802f10d604a411183bd009b0504a5180d504a900ce00088b70002022c00ec2710001005600381370ec606dc08e819305fa065409381910862236c0a982848003048c000800903ba12dc019819f070a0224a558459114e00340578d1f2515000600481dd1de612dc01980011d020e3c0df810e800300240ee8ef3006601240038137002a229445383d31742312c5c285ff183e0684025804d0b3609545e9806305f6003c25484bb190a28ac51b8e710f9a208c153818f056205042e4808127320002007c1a104aa013409b8fb70b9e137c271808108620074007401583ba3bcc25b8033002a2b3c58a81bf00920d540108f92802b077477984b70066005462180c5037d005600481dd1de612dc019801500963e4c0df8c3d271a05ca00ac1dd1de612dc01980cd06aa3e4c02e80931eda2df48798b7e801b001c1ce800d181e005460340cd87a606fc4ba40ab8032227a044c38f0066) (ReplayFast.packedGroup 6 0x33bc3ca8b5304da0eac483890d2281002e000804507a61b4c00180ef025e000400180710efa1d941b286d1042218b432780a7084639b4002d01d1231000e00380010006002c363838f000a1d24316801b0d161d0431e8022801700040038009000a1d24316801b0d161694005839d00060e3c3b986d10d8e1b9c2d888590ece004c48c800f1ebe3fb4321864115262a445178d1d148a497400f87950f26015c4ac89770386144c4e9816509621d3c0a18710800b001c00086c70c5a000c3b9838f0da200143be8f2528fa1d3c00d800b0002001c004839d0da21b1c373862d10b21d9c0098919003a190c320801910121a444b78164803b000400387670d8e18b43688c7b001e2a1433d8e6528fd006600380090c8619044078809113e25bc3478164800b00040038009003600740058003071e1dcc36886c70dce18b400280190eca20c442c8767002624648dd8db529a62a4c54886430c26262c68e95cd061a49742be4019834202dc05a975d0302429c0ae81ab254e5d947b240058002001c11d86d3073a0e3c3b986c70dce18b43a0859f0c7a00ac3b2846d106200c4348868f000a06943ed82171b6a22343828a9313fa39a45814005800e002431e80330b3e221c03c889f130e006411c928b000a2a1454584ad13fa23e42e3810704c500ce75180068063001c004863d0b3e36b49318a9315222a643d587a913fa262c68e89e5234223e4185801f24b221fc4c38afd106a171c4998107023201cc131402b816a5d7485389d08047003c42c800a803b001c000800b00060e3c363862d0ef2006c31b868110b2003a00dc12f00170004003800900060e3c3b986d10d8e1b9c316864f0826002c3be874f28fa3c94369801b0e92007434591b3244a480c5498a990f52190c73280e5101e53bc44f401b8002001c00486d30d8e18b436880030ee6002c3be947d0e9e193c0068413078a0e3c373801b0e820fdc00e863d233a13449018a8b0fb21a4447c8af48037000400380090ee61b4c1bb86c70c5a0e3c792874f0efe193c20983c50dce215c00d84d1240625a482687d90cf61a445428a8b032e17ac44f8a2f1cca23e400c84cf08ba1c3411e87368037002400383771e4a51f420983c50dce18c432186410b96202440884a9192e2a4c5488a97153228bc4d388f921de014c0ea8af512ce0d6c00d400b80021b4436380030476002c3698015000e002400087410c5a1dcc3278413078a0e3c3738be50c7a167c8ce8311061e13449018a8515161f643ed869113fa23e40208887113e232c4ab8019095a0bd42e3814302160a52005c0070002002c00187730c9e18b41c7801d00461d242d2868b240601bc3188025816a0232011c001003a000c3b9864f001a002c3bf86d103423e44011846d0002002400380a70eca18b43b9864f08260f141c7859b0ef6095414582f910421f342688f2f1cda2a4410a89a7202e006a011c0b501fd00760008003002b1dcc327801190ae0032005c00100061dcc327800b001b0004003862d00262464929400b8002001c32787730c5a1de45e788568007000400e874101960004005801d001a004400a862d0002001c00487410b3e1b44363877d0e9e0e74373859b0192012442c87670026246400187651dbe343c51c830b145a291474d8b270f2a12a425684fd000a138c4b98163002d007600080070da21b1c005800d002200543be874f073a1b9c31686d300461d242d2801d0eca084442c87670026246476f8d0f147228fc1858a2d148a268474d87951a1601ac215812a8047000400386d10d8e1df43a7813711b61b9c01a804b0ece004c48c87651dbe28e45168a452aee2c9c3ca81d10952099c0a685cb254e360c0e4843108e2164c7a84015800204dc46d817f038a06a4369843102021d041ff86a1023e236c8628dc91b9a2ba40b0401180220e1400080150efa002c00887410b3e193c00686d10d8e1b9c316800300431d9421182110049000e0a78002802b00040058011001a1b441c280010e82236c3168015004219ec01e90c51b9a155c06940218002167c36386e7065e0fa200ac2fd023e236c06140118002193c006800b0da21b1c373862d0da600443a485a5002a1df400e8765014e108c1b2922a803b012401040158016004400680eb010d0046000800d0da6193c36886c70dce18b40258765014e108c008877d0e9e36dc4cf8a3d1dbe39c405487668023012c08f80b2801b001c000800b0d8e18b43bc83d30c6e1a040078859033e002c00680010efa18b43bc83d30da21b4c000800700121b1c3a7864f0d0218dc37380111d42222c75287ab0f522a4c54883cf1cca2794408917b1fea1ccc4b384f10029004600080070c9e1a0431b87d90fb60054000800700121f6c3ec86c70e9e1a0431b86e71eda4c5c5428a7f152228bc4e3916b111e32e42208011110d0056000800700121b1c3d587a9002a2a4454b8d1d144a432403a80aa802b001c00487a90f5645ac447855f1502241454481992011003600380090002193c36383d300161de431b862d0d02003c22c86d1047600343b280a700de108c58985ad0b562a4c5488e691a3a4c5c47f90c92116006440489a3117a08547d38341020a0512006c00d0bf9003e00080070c5a1d9c48c8e9e801b04743db8063023e0bf493080230fca146c3cd82830139)) (q (ReplayFast.packedGroup 6 0x1d9400887491c46266c7348d1d134e2a4c924925d12d23cc48d987a902762402008cd970005003e006800501ee000a006c0050017022c00140058002001c327862d0da61de4002877d00161dcc2098377256a13e42d0400b800200143be83d30ef2193c31686d30d8e002c3b280a706ca003c0068dc30e91003e003800906ca108c3408b1315262a447348d1d067238dc47f908b2192082407088091022259c4ff84d4801b0004369877d0eca0d943278423014e000c42b8001000e1d94904802f214a18c468e8c7a801700142fe8003029e055c2bd87eb09da390c0be808100da14347c88e190a4a12fc3cd89b302e1001600380010ef2193c31686d300161dcc006876508da0d8400292b4801b03d4001400b8002001c00187790c5a047c03b400590ae00fa001c00d070a002c01c800d070a00040018111001a1d242d280050ee61b4442887670dde1b4c007876508da039c04b864f10aa000a007c00700021b4c3638003022200343a485a5000a1dcc36888510ece1bbc00988550c9e0f140088871150a2a1c53f8a8b145e39944c58a49240a03941888d0b001e1df43a7893d162e4d74254889f0b9e12ac05c8113032e0522007c0030016231400792a70cc204c417c817724f1004631880030016231400280de801f0094005400d8006002c00280a480170004003800302221de431b800512121dcc42880130da6002c3b2889b000e5624437400b8002001c00480050ee61de40ce800b03b2000c088863712121b4442887670dde004c42a807d0c9e1df443783c5150e29fc5458a49134a271c47c8d0b1dba103c5398167110e0ba4006882d01f6259a006c0090002003400785131646044c0a483b701760912007c627075e1e5a006c00106220c3c1d688cb0a26189a005c003000a01ec00080050016000c428876700261dcc48480010ef2044442a8001000e00243b286d10c6e21a45438a491a1629fc4e389a50dde193c05388d5078a10349a483b1022609a4136826b00bd002e00380090002000c428801302221b443b387790c6e00144848869150e29246858a7f138e1b1c37788550c9e002c3a488ed081216946c8896b0a26481408a81170fa6232a005c001000e002400287730006214442a864f078a0cd42d8801302221b443b387790c6e24244348a871492342c54588f914fe271c4d28a85125228bc36385d500161df43a795770da62c9c0ea8377033a103c53984a902ce221c1238927139e259c2e781690172189c076810c8017000c05a8060800b0004001800b034e24bc00086d1000a01c43be800b0006069c3b2800d0e92044401c88510ece20fc4cd800e801b000c0ad800b801a002c7df400f88b61b4a006c001000e002400181110ef218dc46386d110a21d9c377801310aa023c32780a700161d042cf823911aa262c4888a7f141e291c358806910e20f3431995271146005c3e683ee8017579c002c0010da2000c42887670dde044400287490b4a002c0d3876504961b4c3be80e704220d9442a80010eca193c05391491ca1002e2fe80058006056c00380090002000c42a864f022200143a0863d10a2004c36887670dde023c2cf88d514fe21c41e680a71316283c11c87650d8e231c3bc800b122218cc3be88a30e9e1f3468740058006231c002809f0d4604740d080630a99002e0008007000604443bc863710aa023c05388c70da221443b386ef002623548a08a7f122221c41de81c4800b00043bc800310aa1b4c04780a70eca193c2ea86c7118e1b4442887670dde004c088800500161df43a782111ce20d946878c951472013c2d685ab083e291468581f080170bf43bd811d00c655c40cd4005800e000400480032cd2210408887790c6e215436985b1011e029c3b2864f0baa1b1c46386d110a21d9c37780130f9a1f443e988a30cf61acc002877d0e9e08441b2804f110e273c4ec800b12ce075420b826d0641002e00086c72212262c0b48a0f0c41001608f81a30319000e000800700220e3c3b9800b000a1d0431e859f001a0e7400186fb0c5a1b440078767002624643778091251636d411c86910d1e2a145438419083627f4524888710761e543c986d3139e070c285851302b202fc25985c680230044002838480230004003862d0016003c00989191d421de4001802d0019003e42c800d8002001c00580030c5a193c00287410c7a003c3b9838f09a200344b492030f9a1ecc0e5819f150a1a2c3be8e690e920214423400f800a0e1400080070012002c00287410b3e193c001862d0da2003c3b3801312321bbc75087790132029c46a83e9131629fc3488a4700d20d1a007c003000a02f40cf4005800e0004002800b000618b400780131d4200e43bc40058002000c002862c801f4074001400b825e0004327800b00221dca005c0010c9e002c3a480030c5a1b44038877d10ae1d9c37780150e821674007839500320082007c00100161d2400a87410b3a1b4442b87670c5a2464009864f001e1de400c8765014e108c89e40198236000a00ac0010c5a215c48c800300e21df432786d101de1d9405384230422005473680c1072900560008b0c801704bc00080150002000c316800b01ba0e52005c12f0002002c001862d0da2193c42b87670026246400780dd0ef1003e0008009000e1bbc3a0864500fe36d45438a7f1492) (q (ReplayFast.packedGroup 3 0x16004800700021b4c36380030e4e18b40058773071e0014006876508da20c400781b300221d2434585a501ce3e245498a911cd2280c52287611d520cfc2f3830d040e133c25a87430f9a1f846548766801f0004004800b001a1d94002838f0ee618b436980030e4e00443a4868b0b4a039c7c48a93152239a450189e5005e3aa42f38631061a0c2c013400d8002001c002800b071e003431686c700061d8407a8d970b36011c024874909ca14143b3868b01f218c495385c91d3e062c0c48e4e800b04bc002400b8016003600885fc800b000400380090c5a1b4c36385b10c9e001435e800d0ee60e3c1e28413001e) (ReplayFast.packedGroup 2 0x88b70005000600188990002001c3b2800510a2230c00181110da6002c3b9846d0012215432780a7081a37040e087488017000c045800980060014b5585fc800f00140088007000617f406b8124800f000c3f4802918c205d40a881af029e061c11792930305))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454279 : (runProg 6 (evenMask 217) (s2454279,get4 s2454279 0) p2454279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z536 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z542 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3631 := (m.bitC 32 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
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
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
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
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h56 h58 h59 h76 h100 h120 h122 h125
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have good : Claims4 f s2454279 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u120 Z2888 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z895,Z3716,Z895,Z895⟩,⟨Z1529,Z4114,Z1529,Z1529⟩,(R u44 Z2235 44)⟩,⟨⟨(R u71 Z308 71),(R Z3210 u122 122),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1045,Z3874,Z1045,Z1045⟩,Z1630,Z2385⟩,⟨⟨(R u44 Z534 44),Z3372,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R u57 Z1220 57),Z3957,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R (R u100 Z1849 100) u108 108),Z2547⟩,⟨⟨(R u71 Z726 71),Z3546,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1402,(R Z4029 u76 76),Z1402,Z1402⟩,(R u71 Z2004 71),Z2701⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u120 Z2908 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z926,Z3759,Z926,Z926⟩,⟨Z1546,Z4132,Z1546,Z1546⟩,(R Z2297 u61 61)⟩,⟨⟨(R u1 Z373 1),Z3257,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1079,Z3897,Z1079,Z1079⟩,(R u65 Z1670 65),Z2413⟩,⟨⟨Z609,Z3415,Z609,Z609⟩,⟨(R Z1294 u58 58),Z3975,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1886,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z761,Z3579,Z761,Z761⟩,⟨Z1430,Z4047,Z1430,Z1430⟩,(R u57 Z2072 57),Z2759⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3101 u108 108) u122 122) u123 123),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z955,Z3793,Z955,Z955⟩,⟨Z1571,Z4151,Z1571,Z1571⟩,Z2337⟩,⟨⟨Z427,Z3296,Z427,Z427⟩,⟨(R u7 Z1122 7),Z3919,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1725,(R u44 Z2440 44)⟩,⟨⟨(R u6 Z648 6),Z3469,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R Z1348 u59 59),Z3993,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u6 Z1925 6),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z808 1),Z3615,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1483,Z4066,Z1483,Z1483⟩,(R u44 Z2130 44),(R u120 Z2792 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3172,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1000,Z3835,Z1000,Z1000⟩,Z1611,Z2366⟩,⟨⟨Z477,Z3318,Z477,Z477⟩,⟨Z1158,Z3937,Z1158,Z1158⟩,(R u100 Z1775 100),Z2485⟩,⟨⟨(R u7 Z688 7),Z3505,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1381,Z4011,Z1381,Z1381⟩,(R u7 Z1968 7),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z863,Z3668,Z863,Z863⟩,⟨Z1505,Z4084,Z1505,Z1505⟩,Z2181,(R u120 Z2833 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u120 Z2893 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z900,Z3729,Z900,Z900⟩,⟨Z1533,Z4118,Z1533,Z1533⟩,(R u44 (R Z2245 u36 36) 44)⟩,⟨⟨(R u71 Z312 71),Z3231,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z1056 u69 69),Z3878,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1637,Z2392⟩,⟨⟨(R u44 Z542 44),Z3378,(R u44 Z542 44),(R u44 Z542 44)⟩,⟨(R u57 Z1229 57),Z3961,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1854,Z2557⟩,⟨⟨(R u71 Z732 71),Z3555,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1408,Z4033,Z1408,Z1408⟩,(R (R Z2034 u36 36) u56 56),Z2707⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u57 Z2926 57),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z933,Z3773,Z933,Z933⟩,⟨Z1552,Z4137,Z1552,Z1552⟩,(R Z2302 u61 61)⟩,⟨⟨(R u1 Z383 1),Z3267,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1095 70),(R Z3904 u76 76),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1693,Z2418⟩,⟨⟨Z618,Z3434,Z618,Z618⟩,⟨Z1312,(R Z3979 u76 76),Z1312,Z1312⟩,(R Z1901 u69 69),Z2595⟩,⟨⟨Z781,Z3593,Z781,Z781⟩,⟨Z1436,Z4052,Z1436,Z1436⟩,(R u57 Z2080 57),Z2770⟩⟩,⟨⟨⟨(R Z188 u76 76),(R u125 (R u121 Z3132 121) 125),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z964,Z3806,Z964,Z964⟩,⟨Z1578,Z4156,Z1578,Z1578⟩,Z2345⟩,⟨⟨Z437,Z3300,Z437,Z437⟩,⟨(R u7 Z1129 7),Z3923,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1733 100),Z2459⟩,⟨⟨Z656,Z3477,Z656,Z656⟩,⟨Z1365,Z3997,Z1365,Z1365⟩,(R u70 Z1940 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u65 Z821 65),Z3629,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1487,Z4070,Z1487,Z1487⟩,Z2161,Z2797⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3179 u58 58) u61 61),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1013,Z3841,Z1013,Z1013⟩,Z1615,Z2371⟩,⟨⟨Z495,Z3323,Z495,Z495⟩,⟨Z1174,Z3942,Z1174,Z1174⟩,Z1783,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z697 7),Z3512,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1385,(R Z4015 u76 76),Z1385,Z1385⟩,(R u7 Z1976 7),(R u100 Z2683 100)⟩,⟨⟨Z872,Z3682,Z872,Z872⟩,⟨Z1511,Z4089,Z1511,Z1511⟩,Z2214,(R u120 Z2837 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z2897 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z3739,Z907,Z907⟩,⟨Z1537,Z4123,Z1537,Z1537⟩,Z2280⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3236 u59 59),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1065 6),Z3882,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u1 Z1644 1),Z2398⟩,⟨⟨Z587,Z3385,Z587,Z587⟩,⟨(R u57 Z1235 57),Z3965,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1866,(R Z2566 u58 58)⟩,⟨⟨Z745,Z3566,Z745,Z745⟩,⟨Z1416,Z4038,Z1416,Z1416⟩,(R u120 (R u100 Z2043 100) 120),Z2719⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3052,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z942,Z3780,Z942,Z942⟩,⟨Z1562,Z4141,Z1562,Z1562⟩,Z2329⟩,⟨⟨(R u65 Z396 65),Z3274,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z3909,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1715 u36 36),Z2425⟩,⟨⟨(R Z630 u69 69),Z3445,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R Z1320 u89 89) u122 122),Z3983,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1905,Z2613⟩,⟨⟨(R Z791 u76 76),Z3598,(R Z791 u76 76),(R Z791 u76 76)⟩,⟨(R Z1450 u61 61),Z4056,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2117,(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u125 (R u121 Z3142 121) 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z976,Z3817,Z976,Z976⟩,⟨Z1583,Z4161,Z1583,Z1583⟩,Z2355⟩,⟨⟨Z454,(R u120 Z3305 120),Z454,Z454⟩,⟨(R u71 Z1144 71),Z3927,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1758,Z2469⟩,⟨⟨(R u70 Z670 70),Z3486,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1373 u123 123),Z4001,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1947 70),Z2656⟩,⟨⟨Z845,Z3639,Z845,Z845⟩,⟨Z1492,Z4075,Z1492,Z1492⟩,(R (R Z2168 u105 105) u122 122),Z2818⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R Z3183 u58 58) u61 61),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1027 u5 5),Z3860,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1619,Z2377⟩,⟨⟨Z513,Z3331,Z513,Z513⟩,⟨(R u120 Z1193 120),Z3947,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u100 Z1826 100),(R u57 Z2502 57)⟩,⟨⟨(R u7 Z704 7),Z3519,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1389,(R Z4019 u76 76),Z1389,Z1389⟩,(R u71 Z1988 71),(R u100 Z2687 100)⟩,⟨⟨Z878,Z3697,Z878,Z878⟩,⟨Z1518,Z4094,Z1518,Z1518⟩,(R (R Z2221 u108 108) u123 123),(R u120 Z2841 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u120 Z2903 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z919,Z3754,Z919,Z919⟩,⟨Z1541,Z4127,Z1541,Z1541⟩,Z2287⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3247,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1073 6),Z3886,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1655 1),Z2409⟩,⟨⟨(R Z601 u5 5),Z3403,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1280,Z3969,Z1280,Z1280⟩,Z1880,Z2583⟩,⟨⟨Z752,Z3572,Z752,Z752⟩,⟨(R Z1426 u76 76),Z4042,(R Z1426 u76 76),(R Z1426 u76 76)⟩,(R u120 Z2051 120),(R Z2726 u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3074 u58 58) u59 59),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z950,Z3786,Z950,Z950⟩,⟨Z1566,Z4146,Z1566,Z1566⟩,Z2333⟩,⟨⟨Z421,Z3283,Z421,Z421⟩,⟨(R u7 Z1113 7),Z3913,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1720 100),Z2433⟩,⟨⟨(R u6 Z641 6),Z3458,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R Z1344 u59 59),Z3987,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u6 Z1915 6),(R Z2620 u59 59)⟩,⟨⟨(R u1 Z800 1),Z3610,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨(R Z1454 u61 61),Z4061,(R Z1454 u61 61),(R Z1454 u61 61)⟩,Z2122,(R u120 Z2783 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u125 (R u121 Z3149 121) 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z985,Z3824,Z985,Z985⟩,Z1587,Z2359⟩,⟨⟨(R Z469 u76 76),Z3309,(R Z469 u76 76),(R Z469 u76 76)⟩,⟨(R u71 Z1152 71),Z3933,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1769 u36 36),Z2476⟩,⟨⟨(R u70 Z677 70),Z3495,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1377,Z4005,Z1377,Z1377⟩,Z1952,Z2675⟩,⟨⟨Z854,Z3645,Z854,Z854⟩,⟨Z1497,Z4080,Z1497,Z1497⟩,(R u44 Z2172 44),Z2823⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u125 Z3192 125),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1035,Z3864,Z1035,Z1035⟩,Z1624,Z2381⟩,⟨⟨(R Z522 u76 76),Z3339,(R Z522 u76 76),(R Z522 u76 76)⟩,⟨(R u120 Z1202 120),Z3951,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u100 Z1838 100),Z2511⟩,⟨⟨(R u71 Z717 71),Z3525,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1393,(R Z4024 u76 76),Z1393,Z1393⟩,(R u71 Z1999 71),(R u120 Z2691 120)⟩,⟨⟨Z886,Z3707,Z886,Z886⟩,⟨Z1523,Z4099,Z1523,Z1523⟩,(R u44 Z2227 44),Z2850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u120 Z2889 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z896,Z3719,Z896,Z896⟩,⟨Z1530,Z4115,Z1530,Z1530⟩,(R u44 Z2236 44)⟩,⟨⟨(R u71 Z309 71),Z3211,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1051 u69 69),Z3875,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1634,Z2386⟩,⟨⟨(R u44 Z536 44),Z3373,(R u44 Z536 44),(R u44 Z536 44)⟩,⟨(R u57 Z1223 57),Z3958,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R u100 Z1850 100) u108 108),Z2548⟩,⟨⟨(R u71 Z727 71),Z3547,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1403,(R Z4030 u76 76),Z1403,Z1403⟩,Z2005,Z2703⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u120 Z2909 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z928,Z3760,Z928,Z928⟩,⟨Z1547,Z4133,Z1547,Z1547⟩,(R Z2299 u61 61)⟩,⟨⟨(R u1 Z376 1),(R Z3262 u123 123),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1086 70),Z3899,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u65 Z1673 65),Z2414⟩,⟨⟨Z610,Z3417,Z610,Z610⟩,⟨(R Z1295 u58 58),Z3976,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1889,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z768,Z3582,Z768,Z768⟩,⟨Z1431,Z4048,Z1431,Z1431⟩,(R u57 Z2074 57),Z2760⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z3102 u108 108) u122 122) u123 123),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z3801,Z958,Z958⟩,⟨Z1572,Z4152,Z1572,Z1572⟩,Z2339⟩,⟨⟨Z431,Z3297,Z431,Z431⟩,⟨(R u7 Z1124 7),Z3920,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1727,(R u44 Z2442 44)⟩,⟨⟨(R u6 Z650 6),Z3470,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1353,Z3994,Z1353,Z1353⟩,Z1926,(R Z2643 u113 113)⟩,⟨⟨(R u1 Z809 1),Z3616,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1484,Z4067,Z1484,Z1484⟩,(R u44 Z2132 44),(R u120 Z2793 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3173,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1002,Z3837,Z1002,Z1002⟩,Z1612,Z2367⟩,⟨⟨Z480,Z3319,Z480,Z480⟩,⟨Z1163,Z3938,Z1163,Z1163⟩,(R u100 Z1777 100),(R Z2486 u108 108)⟩,⟨⟨(R u7 Z691 7),Z3508,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1382,Z4012,Z1382,Z1382⟩,(R u7 Z1971 7),(R u120 Z2680 120)⟩,⟨⟨Z866,Z3670,Z866,Z866⟩,⟨Z1508,Z4085,Z1508,Z1508⟩,Z2183,(R u120 Z2834 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u120 Z2894 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z902,Z3733,Z902,Z902⟩,⟨Z1534,Z4120,Z1534,Z1534⟩,Z2276⟩,⟨⟨(R u71 Z313 71),(R (R Z3232 u59 59) u61 61),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z3879,Z1057,Z1057⟩,Z1638,Z2394⟩,⟨⟨(R u44 Z543 44),Z3380,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨(R u57 Z1231 57),Z3962,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1860,(R Z2562 u58 58)⟩,⟨⟨Z735,Z3559,Z735,Z735⟩,⟨Z1410,Z4034,Z1410,Z1410⟩,Z2039,Z2710⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u57 Z2927 57),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z935,Z3775,Z935,Z935⟩,⟨Z1553,Z4138,Z1553,Z1553⟩,(R u125 Z2305 125)⟩,⟨⟨(R u1 Z385 1),Z3268,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1097 70),Z3905,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1699,Z2419⟩,⟨⟨Z619,Z3437,Z619,Z619⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z3980 u76 76),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R Z1902 u69 69),Z2598⟩,⟨⟨(R Z786 u76 76),Z3594,(R Z786 u76 76),(R Z786 u76 76)⟩,⟨Z1439,Z4053,Z1439,Z1439⟩,(R u57 Z2081 57),Z2771⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u125 (R u121 Z3136 121) 125),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z972,Z3808,Z972,Z972⟩,⟨Z1579,Z4157,Z1579,Z1579⟩,Z2346⟩,⟨⟨Z440,(R u120 Z3301 120),Z440,Z440⟩,⟨(R u7 Z1130 7),Z3924,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1736,Z2463⟩,⟨⟨(R u70 Z661 70),Z3479,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R (R Z1370 u89 89) u123 123),Z3998,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u70 Z1941 70),Z2647⟩,⟨⟨(R u65 Z824 65),Z3631,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1488,Z4071,Z1488,Z1488⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2804⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3180 u58 58) u61 61),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1019,Z3854,Z1019,Z1019⟩,Z1616,Z2372⟩,⟨⟨Z496,Z3325,Z496,Z496⟩,⟨(R Z1186 u56 56),(R Z3943 u76 76),(R Z1186 u56 56),(R Z1186 u56 56)⟩,Z1786,(R u57 Z2496 57)⟩,⟨⟨(R u7 Z700 7),Z3514,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1386,(R Z4016 u76 76),Z1386,Z1386⟩,(R u7 Z1977 7),(R u120 Z2684 120)⟩,⟨⟨Z873,Z3686,Z873,Z873⟩,⟨Z1512,Z4091,Z1512,Z1512⟩,(R (R (R Z2217 u105 105) u108 108) u123 123),(R u120 Z2838 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u120 Z2899 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z911,Z3741,Z911,Z911⟩,⟨Z1538,Z4124,Z1538,Z1538⟩,Z2281⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1067 6),Z3883,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1647 1),Z2399⟩,⟨⟨Z590,Z3386,Z590,Z590⟩,⟨Z1237,Z3966,Z1237,Z1237⟩,Z1869,(R Z2567 u58 58)⟩,⟨⟨Z746,Z3568,Z746,Z746⟩,⟨Z1419,Z4039,Z1419,Z1419⟩,(R u120 Z2045 120),(R Z2721 u61 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3070,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z945,Z3782,Z945,Z945⟩,⟨Z1563,Z4142,Z1563,Z1563⟩,Z2330⟩,⟨⟨(R u65 Z399 65),Z3276,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z3910,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1716 u36 36),Z2427⟩,⟨⟨Z633,Z3446,Z633,Z633⟩,⟨(R Z1321 u122 122),Z3984,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u6 Z1909 6),(R Z2615 u59 59)⟩,⟨⟨Z792,Z3602,Z792,Z792⟩,⟨(R Z1451 u61 61),Z4057,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u44 Z2118 44),(R u120 Z2780 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u125 (R u121 Z3143 121) 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z977,Z3818,Z977,Z977⟩,⟨Z1584,Z4165,Z1584,Z1584⟩,Z2356⟩,⟨⟨Z457,Z3306,Z457,Z457⟩,⟨(R u71 Z1146 71),Z3928,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1760,Z2470⟩,⟨⟨(R u70 Z673 70),Z3488,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4002,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1949 70),Z2662⟩,⟨⟨Z847,Z3641,Z847,Z847⟩,⟨Z1493,Z4076,Z1493,Z1493⟩,(R (R Z2169 u108 108) u122 122),Z2819⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u125 Z3186 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1028 u5 5),Z3861,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1620,Z2378⟩,⟨⟨Z516,Z3333,Z516,Z516⟩,⟨Z1194,Z3948,Z1194,Z1194⟩,(R u100 Z1828 100),(R u57 Z2503 57)⟩,⟨⟨(R u7 Z706 7),Z3521,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1390,(R Z4021 u76 76),Z1390,Z1390⟩,(R u71 Z1993 71),Z2688⟩,⟨⟨Z880,Z3701,Z880,Z880⟩,⟨Z1519,Z4095,Z1519,Z1519⟩,(R (R Z2222 u105 105) u123 123),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u120 Z2904 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z921,Z3756,Z921,Z921⟩,⟨Z1543,Z4129,Z1543,Z1543⟩,Z2289⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u125 Z3251 125),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1074 6),Z3887,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1658 1),Z2410⟩,⟨⟨(R Z602 u5 5),Z3408,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1291 u58 58),Z3970,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1881,Z2586⟩,⟨⟨Z755,Z3574,Z755,Z755⟩,⟨(R Z1427 u76 76),Z4043,(R Z1427 u76 76),(R Z1427 u76 76)⟩,(R u120 (R u100 Z2054 100) 120),(R Z2749 u113 113)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3096,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z3787,Z951,Z951⟩,⟨Z1567,Z4147,Z1567,Z1567⟩,Z2334⟩,⟨⟨Z422,(R Z3290 u56 56),Z422,Z422⟩,⟨(R u7 Z1116 7),Z3914,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1721 100),Z2434⟩,⟨⟨(R u6 Z642 6),Z3462,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R Z1345 u59 59),Z3988,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u6 Z1921 6),Z2627⟩,⟨⟨(R u1 Z802 1),Z3611,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨(R Z1475 u89 89),Z4062,(R Z1475 u89 89),(R Z1475 u89 89)⟩,Z2124,Z2786⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u125 (R u121 Z3150 121) 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z986,Z3825,Z986,Z986⟩,Z1601,Z2360⟩,⟨⟨(R Z473 u76 76),(R u120 Z3310 120),(R Z473 u76 76),(R Z473 u76 76)⟩,⟨(R u71 Z1153 71),Z3934,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1770 u36 36),(R Z2482 u108 108)⟩,⟨⟨(R u70 Z679 70),Z3498,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1378,Z4006,Z1378,Z1378⟩,Z1958,(R u100 Z2676 100)⟩,⟨⟨Z856,Z3651,Z856,Z856⟩,⟨Z1499,Z4081,Z1499,Z1499⟩,(R u44 Z2175 44),Z2824⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u125 Z3193 125),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1037,Z3866,Z1037,Z1037⟩,Z1625,Z2382⟩,⟨⟨(R Z525 u76 76),Z3341,(R Z525 u76 76),(R Z525 u76 76)⟩,⟨(R u120 Z1204 120),Z3952,(R u120 Z1204 120),(R u120 Z1204 120)⟩,(R (R u100 Z1846 100) u108 108),Z2541⟩,⟨⟨(R u71 Z720 71),Z3531,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1394,(R Z4025 u76 76),Z1394,Z1394⟩,(R u71 Z2000 71),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z889,Z3708,Z889,Z889⟩,⟨Z1525,Z4100,Z1525,Z1525⟩,(R u44 Z2229 44),Z2858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u120 Z2890 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z897,Z3725,Z897,Z897⟩,⟨Z1531,Z4116,Z1531,Z1531⟩,(R u44 Z2239 44)⟩,⟨⟨(R u71 Z310 71),Z3220,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1053 u69 69),Z3876,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1635,Z2388⟩,⟨⟨(R u44 Z537 44),Z3375,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨(R u57 Z1225 57),Z3959,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R u100 Z1851 100) u108 108),Z2553⟩,⟨⟨(R u71 Z729 71),Z3548,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1405,(R Z4031 u76 76),Z1405,Z1405⟩,Z2011,Z2704⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u120 Z2910 120),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z929,Z3762,Z929,Z929⟩,⟨Z1549,Z4134,Z1549,Z1549⟩,(R Z2300 u61 61)⟩,⟨⟨(R u1 Z377 1),Z3264,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1089 70),Z3902,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1679 65),Z2415⟩,⟨⟨Z612,Z3424,Z612,Z612⟩,⟨Z1307,Z3977,Z1307,Z1307⟩,Z1890,(R Z2593 u122 122)⟩,⟨⟨Z769,Z3589,Z769,Z769⟩,⟨Z1433,Z4049,Z1433,Z1433⟩,(R u57 Z2076 57),Z2761⟩⟩,⟨⟨⟨Z141,(R (R Z3103 u108 108) u123 123),Z141,Z141⟩,⟨Z960,Z3803,Z960,Z960⟩,⟨Z1573,Z4153,Z1573,Z1573⟩,Z2341⟩,⟨⟨Z433,(R u120 Z3298 120),Z433,Z433⟩,⟨(R u7 Z1126 7),Z3921,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1730 100),(R u44 Z2446 44)⟩,⟨⟨(R u6 Z651 6),Z3471,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1354,Z3995,Z1354,Z1354⟩,(R u70 Z1935 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u1 Z811 1),Z3619,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1485,Z4068,Z1485,Z1485⟩,Z2135,(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3174,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1003,Z3839,Z1003,Z1003⟩,Z1613,Z2368⟩,⟨⟨Z481,Z3320,Z481,Z481⟩,⟨Z1164,Z3939,Z1164,Z1164⟩,(R u100 Z1778 100),(R Z2487 u108 108)⟩,⟨⟨(R u7 Z694 7),Z3509,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1383,Z4013,Z1383,Z1383⟩,(R u7 Z1973 7),(R u100 Z2681 100)⟩,⟨⟨Z868,Z3675,Z868,Z868⟩,⟨Z1509,Z4087,Z1509,Z1509⟩,Z2185,(R u120 Z2835 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u120 Z2895 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z903,Z3735,Z903,Z903⟩,⟨Z1535,Z4121,Z1535,Z1535⟩,Z2277⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3233 u59 59) u61 61),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1060 6),Z3880,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1639,Z2395⟩,⟨⟨Z548,Z3382,Z548,Z548⟩,⟨(R u57 Z1232 57),Z3963,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1863,(R Z2563 u58 58)⟩,⟨⟨Z739,Z3563,Z739,Z739⟩,⟨Z1412,Z4035,Z1412,Z1412⟩,(R u120 Z2040 120),Z2713⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 Z2928 57),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z937,Z3776,Z937,Z937⟩,⟨Z1555,Z4139,Z1555,Z1555⟩,(R u125 Z2318 125)⟩,⟨⟨(R u1 Z386 1),Z3270,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1099 70),Z3907,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1701,Z2420⟩,⟨⟨(R Z627 u69 69),Z3441,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1318 u89 89) u122 122),Z3981,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R Z1903 u69 69),Z2601⟩,⟨⟨(R Z787 u76 76),Z3595,(R Z787 u76 76),(R Z787 u76 76)⟩,⟨Z1440,Z4054,Z1440,Z1440⟩,(R u57 Z2083 57),(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u125 (R u121 Z3137 121) 125),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z973,Z3810,Z973,Z973⟩,⟨Z1581,Z4159,Z1581,Z1581⟩,Z2348⟩,⟨⟨Z443,Z3302,Z443,Z443⟩,⟨(R u71 Z1139 71),Z3925,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1744,Z2464⟩,⟨⟨(R u70 Z664 70),Z3481,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R (R Z1371 u89 89) u123 123),Z3999,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u70 Z1944 70),Z2649⟩,⟨⟨(R u65 Z830 65),Z3632,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1490,Z4072,Z1490,Z1490⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2806⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R Z3181 u58 58) u61 61),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1022,Z3858,Z1022,Z1022⟩,Z1617,Z2374⟩,⟨⟨Z500,Z3327,Z500,Z500⟩,⟨(R Z1187 u56 56),(R Z3944 u76 76),(R Z1187 u56 56),(R Z1187 u56 56)⟩,Z1789,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z701 7),Z3515,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1387,(R Z4017 u76 76),Z1387,Z1387⟩,(R u7 Z1978 7),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z875,Z3689,Z875,Z875⟩,⟨Z1513,Z4092,Z1513,Z1513⟩,(R (R (R Z2219 u105 105) u108 108) u123 123),(R u120 Z2839 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u120 Z2901 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z913,Z3746,Z913,Z913⟩,⟨Z1539,Z4125,Z1539,Z1539⟩,Z2283⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u125 Z3239 125),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),Z3884,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1649 1),Z2401⟩,⟨⟨Z596,Z3388,Z596,Z596⟩,⟨Z1269,Z3967,Z1269,Z1269⟩,(R Z1874 u5 5),Z2579⟩,⟨⟨Z749,Z3569,Z749,Z749⟩,⟨(R Z1422 u76 76),Z4040,(R Z1422 u76 76),(R Z1422 u76 76)⟩,(R u100 Z2048 100),(R Z2722 u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u44 Z3071 44),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z947,Z3783,Z947,Z947⟩,⟨Z1564,Z4144,Z1564,Z1564⟩,Z2331⟩,⟨⟨(R u65 Z405 65),Z3277,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1105,Z3911,Z1105,Z1105⟩,(R Z1717 u36 36),Z2430⟩,⟨⟨(R u6 Z635 6),Z3454,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1322,Z3985,Z1322,Z1322⟩,(R u6 Z1912 6),(R Z2616 u59 59)⟩,⟨⟨(R u1 Z795 1),Z3603,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨(R Z1452 u61 61),Z4058,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u44 Z2119 44),(R u120 Z2781 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u125 (R u121 Z3144 121) 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z982,Z3820,Z982,Z982⟩,⟨Z1585,Z4166,Z1585,Z1585⟩,Z2357⟩,⟨⟨Z466,(R u120 Z3307 120),Z466,Z466⟩,⟨(R u71 Z1148 71),Z3929,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1763,Z2471⟩,⟨⟨(R u70 Z674 70),Z3489,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1375,Z4003,Z1375,Z1375⟩,(R u70 Z1950 70),(R (R Z2672 u36 36) u56 56)⟩,⟨⟨Z849,Z3642,Z849,Z849⟩,⟨Z1494,Z4077,Z1494,Z1494⟩,Z2170,Z2820⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u125 Z3187 125),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1031,Z3862,Z1031,Z1031⟩,Z1621,Z2379⟩,⟨⟨Z519,Z3335,Z519,Z519⟩,⟨(R u120 Z1196 120),Z3949,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u100 Z1829 100),(R u57 Z2505 57)⟩,⟨⟨Z709,Z3522,Z709,Z709⟩,⟨Z1391,(R Z4022 u76 76),Z1391,Z1391⟩,(R u71 Z1994 71),(R u100 Z2689 100)⟩,⟨⟨Z882,Z3703,Z882,Z882⟩,⟨Z1520,Z4096,Z1520,Z1520⟩,(R u44 Z2224 44),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u120 Z2906 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,Z3757,Z924,Z924⟩,⟨Z1544,Z4130,Z1544,Z1544⟩,Z2291⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u125 Z3252 125),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1076 6),Z3888,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1659 1),Z2411⟩,⟨⟨(R Z604 u5 5),Z3412,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1292 u58 58),Z3973,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1883,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z758,Z3575,Z758,Z758⟩,⟨Z1428,Z4045,Z1428,Z1428⟩,(R u57 Z2067 57),Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3099 u108 108) u122 122) u123 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z3789,Z952,Z952⟩,⟨Z1569,Z4148,Z1569,Z1569⟩,Z2335⟩,⟨⟨Z424,(R u120 Z3292 120),Z424,Z424⟩,⟨(R u7 Z1118 7),Z3917,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1722 100),Z2435⟩,⟨⟨(R u6 Z644 6),Z3463,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R Z1346 u59 59),Z3989,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u6 Z1923 6),Z2639⟩,⟨⟨(R u1 Z804 1),Z3613,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1481,Z4063,Z1481,Z1481⟩,Z2126,(R u120 Z2790 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u125 Z3155 125),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z988,Z3830,Z988,Z988⟩,Z1609,Z2361⟩,⟨⟨Z474,Z3313,Z474,Z474⟩,⟨(R u71 Z1155 71),Z3935,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u100 Z1773 100),(R Z2483 u108 108)⟩,⟨⟨Z682,Z3500,Z682,Z682⟩,⟨Z1379,Z4009,Z1379,Z1379⟩,(R u7 Z1962 7),Z2677⟩,⟨⟨Z858,Z3661,Z858,Z858⟩,⟨Z1500,Z4082,Z1500,Z1500⟩,(R u44 Z2177 44),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u125 Z3194 125),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1041,Z3868,Z1041,Z1041⟩,Z1627,Z2383⟩,⟨⟨Z528,Z3352,Z528,Z528⟩,⟨(R u120 Z1207 120),Z3953,(R u120 Z1207 120),(R u120 Z1207 120)⟩,(R (R u100 Z1847 100) u108 108),Z2542⟩,⟨⟨(R u71 Z721 71),Z3534,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1395,(R Z4026 u76 76),Z1395,Z1395⟩,(R u71 Z2002 71),(R u100 Z2693 100)⟩,⟨⟨Z892,Z3710,Z892,Z892⟩,⟨Z1526,Z4101,Z1526,Z1526⟩,(R u44 Z2230 44),(R u120 Z2886 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u120 Z2891 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z898,Z3727,Z898,Z898⟩,⟨Z1532,Z4117,Z1532,Z1532⟩,(R u44 Z2242 44)⟩,⟨⟨(R u71 Z311 71),Z3221,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1054 u69 69),Z3877,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1636,Z2390⟩,⟨⟨(R u44 Z540 44),Z3376,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R u57 Z1226 57),Z3960,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1852,Z2554⟩,⟨⟨(R u71 Z730 71),Z3550,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1406,Z4032,Z1406,Z1406⟩,Z2013,Z2706⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z2911 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z931,Z3763,Z931,Z931⟩,⟨Z1550,Z4135,Z1550,Z1550⟩,(R Z2301 u61 61)⟩,⟨⟨(R u1 Z379 1),Z3265,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1093 70),(R Z3903 u76 76),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R (R Z1687 u105 105) u113 113),Z2416⟩,⟨⟨Z613,Z3425,Z613,Z613⟩,⟨Z1309,Z3978,Z1309,Z1309⟩,(R Z1900 u69 69),Z2594⟩,⟨⟨Z775,Z3591,Z775,Z775⟩,⟨Z1434,Z4050,Z1434,Z1434⟩,(R u57 Z2078 57),Z2762⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z3104 u108 108) u122 122),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z963,Z3805,Z963,Z963⟩,⟨Z1575,Z4155,Z1575,Z1575⟩,Z2343⟩,⟨⟨Z434,(R u120 Z3299 120),Z434,Z434⟩,⟨(R u7 Z1127 7),Z3922,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1731 100),(R u44 Z2448 44)⟩,⟨⟨(R u6 Z653 6),Z3472,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1356,Z3996,Z1356,Z1356⟩,(R u70 Z1938 70),(R Z2645 u123 123)⟩,⟨⟨Z814,Z3620,Z814,Z814⟩,⟨Z1486,Z4069,Z1486,Z1486⟩,(R Z2142 u58 58),Z2796⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3178,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1004,Z3840,Z1004,Z1004⟩,Z1614,Z2369⟩,⟨⟨Z484,Z3321,Z484,Z484⟩,⟨Z1168,Z3940,Z1168,Z1168⟩,(R u100 Z1780 100),(R u57 Z2490 57)⟩,⟨⟨(R u7 Z695 7),Z3510,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1384,Z4014,Z1384,Z1384⟩,(R u7 Z1974 7),Z2682⟩,⟨⟨Z870,Z3677,Z870,Z870⟩,⟨Z1510,Z4088,Z1510,Z1510⟩,(R Z2196 u59 59),(R u120 Z2836 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u120 Z2896 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z905,Z3737,Z905,Z905⟩,⟨Z1536,Z4122,Z1536,Z1536⟩,Z2278⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R (R Z3234 u59 59) u61 61),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),Z3881,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1640,Z2396⟩,⟨⟨Z580,Z3384,Z580,Z580⟩,⟨(R u57 Z1234 57),Z3964,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1864,(R Z2565 u58 58)⟩,⟨⟨Z742,Z3564,Z742,Z742⟩,⟨Z1414,Z4037,Z1414,Z1414⟩,(R u100 Z2042 100),Z2716⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z939,Z3778,Z939,Z939⟩,⟨Z1561,Z4140,Z1561,Z1561⟩,(R Z2324 u105 105)⟩,⟨⟨Z391,Z3271,Z391,Z391⟩,⟨(R u70 Z1100 70),Z3908,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1710,Z2421⟩,⟨⟨(R Z628 u69 69),Z3443,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1319 u89 89) u122 122),Z3982,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R Z1904 u69 69),Z2607⟩,⟨⟨(R Z790 u76 76),Z3596,(R Z790 u76 76),(R Z790 u76 76)⟩,⟨Z1442,Z4055,Z1442,Z1442⟩,Z2086,(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u125 (R u121 Z3138 121) 125),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z975,Z3816,Z975,Z975⟩,⟨Z1582,Z4160,Z1582,Z1582⟩,Z2351⟩,⟨⟨Z453,(R u120 Z3304 120),Z453,Z453⟩,⟨(R u71 Z1142 71),Z3926,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1746,Z2465⟩,⟨⟨(R u70 Z668 70),Z3483,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R (R Z1372 u89 89) u123 123),Z4000,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1946 70),Z2651⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3635,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1491,Z4074,Z1491,Z1491⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2817⟩⟩,⟨⟨⟨(R u7 Z293 7),(R Z3182 u61 61),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1025 u5 5),Z3859,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1618,Z2376⟩,⟨⟨Z512,Z3328,Z512,Z512⟩,⟨Z1191,Z3945,Z1191,Z1191⟩,Z1798,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z703 7),Z3517,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1388,(R Z4018 u76 76),Z1388,Z1388⟩,Z1979,(R u120 Z2686 120)⟩,⟨⟨Z876,Z3690,Z876,Z876⟩,⟨Z1516,Z4093,Z1516,Z1516⟩,(R (R (R Z2220 u105 105) u108 108) u123 123),(R u120 Z2840 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u120 Z2902 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z916,Z3749,Z916,Z916⟩,⟨Z1540,Z4126,Z1540,Z1540⟩,Z2285⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3245,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1071 6),Z3885,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1653 1),Z2404⟩,⟨⟨Z599,Z3390,Z599,Z599⟩,⟨Z1274,Z3968,Z1274,Z1274⟩,(R Z1875 u5 5),Z2580⟩,⟨⟨Z751,Z3570,Z751,Z751⟩,⟨(R Z1425 u76 76),Z4041,(R Z1425 u76 76),(R Z1425 u76 76)⟩,(R u120 (R u100 Z2049 100) 120),(R Z2725 u61 61)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u44 Z3072 44),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z949,Z3784,Z949,Z949⟩,⟨Z1565,Z4145,Z1565,Z1565⟩,Z2332⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3280,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1110,Z3912,Z1110,Z1110⟩,(R Z1719 u36 36),Z2432⟩,⟨⟨(R u6 Z638 6),Z3456,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1336,Z3986,Z1336,Z1336⟩,(R u6 Z1914 6),(R Z2618 u59 59)⟩,⟨⟨(R u1 Z798 1),Z3606,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨(R Z1453 u61 61),Z4060,(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u44 Z2121 44),(R u120 Z2782 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u125 (R u121 Z3148 121) 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z984,Z3823,Z984,Z984⟩,⟨Z1586,Z4167,Z1586,Z1586⟩,Z2358⟩,⟨⟨(R Z468 u76 76),(R u120 Z3308 120),(R Z468 u76 76),(R Z468 u76 76)⟩,⟨(R u71 Z1150 71),Z3930,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1768 u36 36),Z2475⟩,⟨⟨(R u70 Z676 70),Z3491,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1376,Z4004,Z1376,Z1376⟩,(R u70 Z1951 70),(R u120 Z2674 120)⟩,⟨⟨Z850,Z3644,Z850,Z850⟩,⟨Z1496,Z4079,Z1496,Z1496⟩,(R u44 Z2171 44),Z2821⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u125 Z3188 125),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1032,Z3863,Z1032,Z1032⟩,Z1622,Z2380⟩,⟨⟨(R Z521 u76 76),Z3337,(R Z521 u76 76),(R Z521 u76 76)⟩,⟨(R u120 Z1198 120),Z3950,(R u120 Z1198 120),(R u120 Z1198 120)⟩,(R u100 Z1837 100),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z714 71),Z3524,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1392,(R Z4023 u76 76),Z1392,Z1392⟩,(R u71 Z1997 71),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z884,Z3706,Z884,Z884⟩,⟨Z1522,Z4097,Z1522,Z1522⟩,(R u44 Z2226 44),Z2849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u120 Z2907 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z925,Z3758,Z925,Z925⟩,⟨Z1545,Z4131,Z1545,Z1545⟩,Z2294⟩,⟨⟨(R u1 Z370 1),(R u125 Z3253 125),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1077 6),Z3891,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1661,Z2412⟩,⟨⟨Z607,Z3413,Z607,Z607⟩,⟨(R Z1293 u58 58),Z3974,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1884,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z760,Z3577,Z760,Z760⟩,⟨Z1429,Z4046,Z1429,Z1429⟩,(R u57 Z2070 57),Z2758⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3100 u122 122) u123 123),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z953,Z3792,Z953,Z953⟩,⟨Z1570,Z4150,Z1570,Z1570⟩,Z2336⟩,⟨⟨Z425,(R u120 Z3295 120),Z425,Z425⟩,⟨(R u7 Z1120 7),Z3918,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1724,(R u44 Z2436 44)⟩,⟨⟨(R u6 Z647 6),Z3467,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R Z1347 u59 59),Z3990,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u6 Z1924 6),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z806 1),Z3614,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1482,Z4064,Z1482,Z1482⟩,(R u44 Z2128 44),(R u120 Z2791 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3158,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z999,Z3833,Z999,Z999⟩,Z1610,Z2362⟩,⟨⟨Z475,Z3317,Z475,Z475⟩,⟨(R u71 Z1156 71),Z3936,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z1774 100),(R Z2484 u108 108)⟩,⟨⟨Z686,Z3501,Z686,Z686⟩,⟨Z1380,Z4010,Z1380,Z1380⟩,(R u7 Z1967 7),(R u120 Z2678 120)⟩,⟨⟨Z860,Z3663,Z860,Z860⟩,⟨Z1502,Z4083,Z1502,Z1502⟩,(R u44 Z2179 44),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3198,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1043,Z3873,Z1043,Z1043⟩,Z1629,Z2384⟩,⟨⟨(R u44 Z531 44),Z3353,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1210,Z3954,Z1210,Z1210⟩,(R u100 Z1848 100),Z2545⟩,⟨⟨(R u71 Z723 71),Z3545,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1401,(R Z4027 u76 76),Z1401,Z1401⟩,(R u71 Z2003 71),Z2700⟩,⟨⟨Z894,Z3713,Z894,Z894⟩,⟨Z1528,Z4113,Z1528,Z1528⟩,(R u44 Z2233 44),(R u120 Z2887 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454279 ok2454279)
