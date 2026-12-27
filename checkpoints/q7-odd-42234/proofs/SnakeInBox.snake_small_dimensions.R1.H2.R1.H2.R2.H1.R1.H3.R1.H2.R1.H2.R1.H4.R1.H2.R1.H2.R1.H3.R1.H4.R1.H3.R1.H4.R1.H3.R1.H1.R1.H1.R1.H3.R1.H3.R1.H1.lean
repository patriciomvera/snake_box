import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s2449881 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 128654135607336) (lf 141841429446674) (lf 141841429446674)) (lf 12282405043) (lf 8707854109071898132676) (lf 68726792478765)) (node (node (lf 10330573028833030733832) (lf 139651399532616) (lf 10330573028833030733832) (lf 10330573028833030733832)) (lf 136902151184567) (lf 122609976533143) (lf 2023651)) (node (lf 55528894275619) (lf 69823216705567) (lf 16980353237) (lf 8121098305)) (node (lf 129205167055019) (lf 117111747322053) (lf 13134550210374361710628) (lf 3457353))) (node (node (node (lf 1433759) (lf 136351522422836) (lf 1433759) (lf 1433759)) (lf 101716973740181) (lf 132505178595533) (lf 139104396091597)) (node (node (lf 1946378261) (lf 138552827412566) (lf 1946378261) (lf 1946378261)) (lf 105016045559979) (lf 8120901717) (lf 136905775456473)) (node (lf 1026919682362613922) (lf 140200551833759) (lf 17114587355) (lf 3244301)) (node (lf 15906250925) (lf 117661167575234) (lf 62129454227529) (lf 3514795))) (node (node (node (lf 14161240211) (lf 105565599039546) (lf 14161240211) (lf 14161240211)) (lf 101717107859607) (lf 14698586323) (lf 132507192090799)) (node (node (lf 1302559) (lf 1966192) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 104576584825608357357961290) (lf 8255266907)) (node (lf 57727112241189) (lf 106115557105825) (lf 14967087313) (lf 3277089)) (node (lf 16040468655) (lf 128107668971721) (lf 136905372803241) (lf 3424627))) (node (node (node (lf 116560313417877) (lf 125357211287616) (lf 116560313417877) (lf 116560313417877)) (lf 66524279136297) (lf 121510599237829) (lf 132507191877809)) (node (lf 1297071879269629980) (lf 139101174472885) (lf 51133398294557) (lf 140204310257855)) (node (lf 8560118009301034123400) (lf 1613893) (lf 7181475939) (lf 3506485)) (node (lf 132504104607919) (lf 129207314800843) (lf 130307900137643) (lf 3441021)))) (node (node (node (node (lf 13020446866) (lf 139649252048936) (lf 13020446866) (lf 13020446866)) (lf 12550856883) (lf 14027448519) (lf 132507057873125)) (node (node (lf 50031738707987) (lf 1736788) (lf 50031738707987) (lf 50031738707987)) (lf 136901614280873) (lf 9076770979996205891734) (lf 1859763)) (node (lf 55528894341157) (lf 140200686117051) (lf 139103053717709) (lf 3219847)) (node (lf 1053944579064430763) (lf 954875284611965122) (lf 128108474425509) (lf 3424597))) (node (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (lf 103915996881045) (lf 16174948557) (lf 9298240007368016167116)) (node (node (lf 6241361941) (lf 128657491050586) (lf 6241361941) (lf 6241361941)) (lf 105015911276715) (lf 14564384969) (lf 136905708339416)) (node (lf 30239321546787) (lf 9371810785588751483038) (lf 14967038111) (lf 3162383)) (node (lf 8707709976289488486564) (lf 40136939708425) (lf 57731139051561) (lf 3424613))) (node (node (node (lf 5704425491) (lf 119859250413626) (lf 5704425491) (lf 5704425491)) (lf 9076653869361651925142) (lf 14430134467) (lf 140203773485231)) (node (node (lf 10805829783) (lf 131957099724906) (lf 10805829783) (lf 10805829783)) (lf 95509714830349899919622172) (lf 121510733439179) (lf 8389501021)) (node (lf 89464347826477860678565896) (lf 869299194305052832) (lf 14966988961) (lf 3408169)) (node (lf 12819226791) (lf 8560262142083443769480) (lf 1117024664621449384) (lf 3252619))) (node (node (node (lf 5838725143) (lf 136352327729216) (lf 5838725143) (lf 5838725143)) (lf 66524816023605) (lf 8117540287063797563540) (lf 132506789224625)) (node (lf 105563922088092) (lf 139100905971869) (lf 68725718556701) (lf 140204243140798)) (node (lf 58827831894059) (lf 46734412161093) (lf 7181459491) (lf 3424567)) (node (lf 132504104607913) (lf 1679437) (lf 1071986469458690250) (lf 3408255)))) (node (node (node (node (lf 1638537) (lf 109963242962996) (lf 1638537) (lf 1638537)) (lf 12550824083) (lf 14966972619) (lf 139104127639781)) (node (node (lf 120407060603027) (lf 138552693194836) (lf 120407060603027) (lf 120407060603027)) (lf 1116998273120780456) (lf 48934106603593) (lf 16712130775)) (node (lf 125905692565667) (lf 140200686117039) (lf 52232909938767) (lf 3416479)) (node (lf 7315234853) (lf 1026937276964864197) (lf 128108474179749) (lf 3408215))) (node (node (node (lf 10134659219) (lf 119858981978166) (lf 10134659219) (lf 10134659219)) (lf 846776247694688404) (lf 5839167571) (lf 9298226494919463764140)) (node (node (lf 14832345243) (lf 139652607492186) (lf 14832345243) (lf 14832345243)) (lf 855787295844221098) (lf 16711885013) (lf 136904768684216)) (node (lf 100616656707747) (lf 106115691421881) (lf 140202699612375) (lf 3293455)) (node (lf 4228243499) (lf 128106595147973) (lf 66527500509225) (lf 3359083))) (node (node (node (lf 5704687637) (lf 131953878499386) (lf 5704687637) (lf 5704687637)) (lf 1515577) (lf 1744981) (lf 1144046262788145326)) (node (node (lf 12819095707) (lf 136355548954736) (lf 12819095707) (lf 12819095707)) (lf 139101174472891) (lf 999920078253867210) (lf 16980476092)) (node (lf 128105521160359) (lf 13356277955) (lf 14564335777) (lf 3244331)) (node (lf 1450033) (lf 58829979639883) (lf 1925227) (lf 3473785))) (node (node (node (lf 118209782145171) (lf 117661166649416) (lf 118209782145171) (lf 118209782145171)) (lf 4362543145) (lf 990910679573102740) (lf 1085498367650955440)) (node (lf 11208532131) (lf 1564735) (lf 16980353243) (lf 8523849841)) (node (lf 96218878664867) (lf 11953868503918762827842) (lf 15369789603) (lf 3359035)) (node (lf 3691421747) (lf 14832738507) (lf 1071985919098699946) (lf 102265856147496)))) (node (node (node (node (lf 1679517) (lf 125356405981236) (lf 1679517) (lf 1679517)) (lf 11363464596172608782356) (lf 16040845519) (lf 139104127639725)) (node (node (lf 120409073868947) (lf 1753174) (lf 120409073868947) (lf 120409073868947)) (lf 94905178124558541550665770) (lf 5973401673) (lf 16577650871)) (node (lf 125906229469349) (lf 140200551866551) (lf 69825364418639) (lf 3383707)) (node (lf 12684992683) (lf 118210990497987) (lf 1062975421309026468) (lf 3391835))) (node (node (node (lf 10403111059) (lf 131953610063926) (lf 10403111059) (lf 10403111059)) (lf 11437260579666835947558) (lf 5839151123) (lf 69826438324303)) (node (node (lf 12684861589) (lf 136354743648356) (lf 12684861589) (lf 12684861589)) (lf 855786745484361882) (lf 1794139) (lf 8389615675)) (node (lf 100066833784994) (lf 106115691389089) (lf 140202699579599) (lf 3490073)) (node (lf 7449600047) (lf 119311039013061) (lf 136904835899593) (lf 3285391))) (node (node (node (lf 117110136348821) (lf 109964048269376) (lf 117110136348821) (lf 117110136348821)) (lf 66524279136309) (lf 12544182333624451366932) (lf 132507192107217)) (node (node (lf 14966841503) (lf 139654620758136) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 990912328639266970) (lf 2089087)) (node (lf 6789194545579406164104) (lf 15235342531) (lf 122060556337312) (lf 3375413)) (node (lf 106114751783085) (lf 129206375243971) (lf 131407546245347) (lf 3219847))) (node (node (node (lf 117659959279767) (lf 128656283091016) (lf 117659959279767) (lf 117659959279767)) (lf 106115288719541) (lf 12617969311018801217558) (lf 811091)) (node (lf 12013854883) (lf 34638576148527) (lf 121510733455517) (lf 8523751489)) (node (lf 129204227498147) (lf 125907571876035) (lf 1876069) (lf 3350935)) (node (lf 3959873587) (lf 15906513101) (lf 68726792478821) (lf 117659019165736))))) (node (node (node (node (node (lf 1335443) (lf 131952670539816) (lf 1335443) (lf 1335443)) (lf 12550840499) (lf 5436465223) (lf 68727060930661)) (node (node (lf 1269787) (lf 117661971955796) (lf 1269787) (lf 1269787)) (lf 136901614297257) (lf 9076798002144061571270) (lf 2023635)) (node (lf 29140078370853) (lf 106115691405495) (lf 14832803997) (lf 3162371)) (node (lf 129205167022243) (lf 125907840344261) (lf 13134568224772871192612) (lf 3342673))) (node (node (node (lf 1695903) (lf 138550545711156) (lf 1695903) (lf 1695903)) (lf 99517816152213) (lf 14027448521) (lf 139104396091565)) (node (node (lf 6241361947) (lf 139652339056726) (lf 6241361947) (lf 6241361947)) (lf 105016045559963) (lf 8120901705) (lf 136905775456441)) (node (lf 1026919682631049378) (lf 7084410014100092207262) (lf 14967070879) (lf 3260685)) (node (lf 12684992677) (lf 117661570236615) (lf 62129454227497) (lf 3342691))) (node (node (node (lf 7748434236364146507923) (lf 109963645616186) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 135802505322663) (lf 14295916739) (lf 140203907735759)) (node (node (lf 2080595991) (lf 2031736) (lf 2080595991) (lf 2080595991)) (lf 68723570860085) (lf 104576584825608357357961242) (lf 8255266875)) (node (lf 57727112241161) (lf 106115288670369) (lf 14967087265) (lf 3227941)) (node (lf 11745452199) (lf 7969930299079227113608) (lf 132506789159081) (lf 3473779))) (node (node (node (lf 1237015) (lf 1572928) (lf 1237015) (lf 1237015)) (lf 8120639543) (lf 119311307415701) (lf 132507057856721)) (node (lf 10805829789) (lf 139101174472877) (lf 68725718605901) (lf 140203773386943)) (node (lf 8560118009301034107016) (lf 46734143692867) (lf 6778806339) (lf 3522869)) (node (lf 106114751766697) (lf 129207314768067) (lf 131407411962027) (lf 3506557)))) (node (node (node (node (lf 4899282953) (lf 100067638165556) (lf 4899282953) (lf 4899282953)) (lf 12282388643) (lf 14966989007) (lf 139104396091627)) (node (node (lf 102815008792731) (lf 128657088397396) (lf 102815008792731) (lf 102815008792731)) (lf 136902151184553) (lf 9076798002144061472918) (lf 1728691)) (node (lf 10773348923201055662114) (lf 106115691372719) (lf 139103053717661) (lf 3227907)) (node (lf 1053944579064422562) (lf 1026932878649893058) (lf 130307497681093) (lf 3473749))) (node (node (node (lf 1543675923) (lf 109963377180726) (lf 1543675923) (lf 1543675923)) (lf 846777897163571364) (lf 16174948553) (lf 9298240007368016167084)) (node (node (lf 10805813403) (lf 131956025983066) (lf 10805813403) (lf 10805813403)) (lf 105015911276699) (lf 16711885015) (lf 136905708339384)) (node (lf 1324083581899038754) (lf 9371810785588483047582) (lf 17114587343) (lf 3211535)) (node (lf 1433647) (lf 57729259986953) (lf 66528037642313) (lf 3457381))) (node (node (node (lf 46732801122323) (lf 125356808634426) (lf 46732801122323) (lf 46732801122323)) (lf 9076626847213796245654) (lf 14430134419) (lf 1144046262788374734)) (node (node (lf 12819112095) (lf 136355146301546) (lf 12819112095) (lf 12819112095)) (lf 106115557187765) (lf 122610245066955) (lf 14020088513050138345532)) (node (lf 97318121824421) (lf 869299194036617376) (lf 14832836817) (lf 3424553)) (node (lf 16040452263) (lf 8560262142083443753096) (lf 1080992018976014504) (lf 3375481))) (node (node (node (lf 5838921751) (lf 138551351017536) (lf 5838921751) (lf 5838921751)) (lf 3825639465) (lf 990910679573217428) (lf 1085498367919587536)) (node (lf 2885984291) (lf 7084401006900703232156) (lf 12839492372788972978204) (lf 140203706269886)) (node (lf 58827831861283) (lf 55530505183301) (lf 13060772240729089523746) (lf 3473719)) (node (lf 864788446912544936) (lf 6241755205) (lf 1071986469458690218) (lf 3441023)))) (node (node (node (node (lf 368669) (lf 116560312827956) (lf 368669) (lf 368669)) (lf 6863008549520194945170) (lf 16040714443) (lf 130307900350669)) (node (node (lf 120409073885339) (lf 139652204838996) (lf 120409073885339) (lf 120409073885339)) (lf 1116998273120764072) (lf 66526426882133) (lf 16712130743)) (node (lf 125906229436579) (lf 140200686117023) (lf 69825364451415) (lf 3482023)) (node (lf 7315365933) (lf 1630279) (lf 1062977070778040516) (lf 3424599))) (node (node (node (lf 10403094675) (lf 125356540198966) (lf 10403094675) (lf 10403094675)) (lf 846777897163456660) (lf 6107603027) (lf 9298240007367613317292)) (node (node (lf 10805813397) (lf 1867876) (lf 10805813397) (lf 10805813397)) (lf 855787295844221082) (lf 136903762026697) (lf 8523849851)) (node (lf 100617059377319) (lf 106115691421873) (lf 122610245099679) (lf 3490067)) (node (lf 7449468971) (lf 128107132035271) (lf 136905372803301) (lf 3391851))) (node (node (node (lf 46732801187861) (lf 136351925076026) (lf 46732801187861) (lf 46732801187861)) (lf 35737953558581) (lf 48933972254741) (lf 1144045712696787118)) (node (node (lf 14966579355) (lf 138554572243056) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 8191345281055680184474) (lf 16980345020)) (node (lf 101716705222821) (lf 13624713411) (lf 122060556402896) (lf 3309867)) (node (lf 35737416622121) (lf 58829979607107) (lf 59930565173291) (lf 3506553))) (node (node (node (lf 118209782210711) (lf 119860189937736) (lf 118209782210711) (lf 118209782210711)) (lf 66524816023593) (lf 1761367) (lf 1085497268139327664)) (node (lf 11476967587) (lf 35738356244535) (lf 14832853149) (lf 8523849793)) (node (lf 102816082665643) (lf 11953940561512800755778) (lf 15772442819) (lf 3391803)) (node (lf 3959857203) (lf 15906480331) (lf 1941613) (lf 105564391079976)))) (node (node (node (node (lf 1679533) (lf 1474612) (lf 1679533) (lf 1679533)) (lf 11363446580124630417428) (lf 8781650092566125297862) (lf 139104396091621)) (node (node (lf 837756402579759250) (lf 128657222615126) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178124558541550665754) (lf 8120901719) (lf 1144050661371592886)) (node (lf 125906229502117) (lf 140200551866543) (lf 69825364418591) (lf 3326217)) (node (lf 15906218155) (lf 118211393167559) (lf 1062977070777794724) (lf 3440987))) (node (node (node (lf 12013723795) (lf 136351656640566) (lf 12013723795) (lf 12013723795)) (lf 11437260579666835947542) (lf 6107586627) (lf 69826438324271)) (node (node (lf 14832345237) (lf 138553766936676) (lf 14832345237) (lf 14832345237)) (lf 1548349) (lf 51133398278171) (lf 8523833451)) (node (lf 100067236446375) (lf 106115691323553) (lf 140202699579551) (lf 3522841)) (node (lf 11879702699) (lf 128107132035269) (lf 136904835899561) (lf 3482023))) (node (node (node (lf 98966516703378) (lf 116561118134336) (lf 98966516703378) (lf 98966516703378)) (lf 4362543159) (lf 12544200348022960848916) (lf 132507192107185)) (node (node (lf 8191210140627843104918) (lf 139654889193596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 999919527894007962) (lf 14093884496544365527102)) (node (lf 8560118009301034123428) (lf 14161633475) (lf 122060287901856) (lf 3391797)) (node (lf 132503030849709) (lf 129207314784459) (lf 131407546245323) (lf 3375485))) (node (node (node (lf 10330573028833030750228) (lf 131954818023496) (lf 10330573028833030750228) (lf 10330573028833030750228)) (lf 101717107974313) (lf 12617996332616565440534) (lf 811059)) (node (lf 8338730055520019054755) (lf 34638576148511) (lf 139103053766861) (lf 8389599345)) (node (lf 129205167038635) (lf 117111747289283) (lf 59930162520101) (lf 3547567)) (node (lf 3691405347) (lf 14832738501) (lf 59930565189709) (lf 119858042454056))))) (node (node (node (node (node (lf 1597587) (lf 136350717116456) (lf 1597587) (lf 1597587)) (lf 12148170915) (lf 6375989319) (lf 68726792429645)) (node (node (lf 50029859676187) (lf 119860995244116) (lf 50029859676187) (lf 50029859676187)) (lf 106115288703145) (lf 8191327264458147414166) (lf 2023603)) (node (lf 55528357437477) (lf 106115691405487) (lf 16980353229) (lf 3187075)) (node (lf 837765199746654370) (lf 125908377215173) (lf 13134568226422339960868) (lf 3375445))) (node (node (node (lf 1695919) (lf 139650057355316) (lf 1695919) (lf 1695919)) (lf 103916265447589) (lf 16174948559) (lf 139104127590605)) (node (node (lf 2214830101) (lf 125358956118106) (lf 2214830101) (lf 2214830101)) (lf 103916399648923) (lf 14564384981) (lf 136905775325369)) (node (lf 1026919682631073957) (lf 9371810785588751548590) (lf 14967038159) (lf 3293453)) (node (lf 15906218149) (lf 117661570228418) (lf 66527500738633) (lf 3375461))) (node (node (node (lf 1220629) (lf 116560715481146) (lf 1220629) (lf 1220629)) (lf 7010591510958326464662) (lf 14295916691) (lf 140203907735727)) (node (node (lf 6375858207) (lf 2064508) (lf 6375858207) (lf 6375858207)) (lf 68723570860077) (lf 122610379350219) (lf 8255135803)) (node (lf 57727112224777) (lf 869299194305118384) (lf 14967054545) (lf 3211559)) (node (lf 12819226795) (lf 8560226109437932765320) (lf 136904835670185) (lf 3506547))) (node (node (node (lf 3691175955) (lf 128655746220096) (lf 3691175955) (lf 3691175955)) (lf 35737953542185) (lf 121510330671253) (lf 132507057856689)) (node (lf 12953329823) (lf 139101174472861) (lf 68725718605853) (lf 140204243271902)) (node (lf 1400875) (lf 55530236715075) (lf 6778806307) (lf 3359031)) (node (lf 132503030833321) (lf 981897982156300482) (lf 131407411765419) (lf 3359103)))) (node (node (node (node (lf 145140367032329) (lf 102266661453876) (lf 145140367032329) (lf 145140367032329)) (lf 12282388627) (lf 16040730831) (lf 132507057873101)) (node (node (lf 120407194837147) (lf 131955623329876) (lf 120407194837147) (lf 120407194837147)) (lf 864792845495992488) (lf 9076798001593970114710) (lf 135255098540210)) (node (lf 99517145063587) (lf 106115691372703) (lf 9298154428528259072156) (lf 3293443)) (node (lf 1417261) (lf 1026937276696404162) (lf 130307766132933) (lf 3490133))) (node (node (node (lf 1812111379) (lf 116560447045686) (lf 1812111379) (lf 1812111379)) (lf 846777897163571348) (lf 1080978823360118984) (lf 8855504637150434525356)) (node (node (lf 10537361557) (lf 136354072559706) (lf 10537361557) (lf 10537361557)) (lf 105015911211163) (lf 136903762043081) (lf 136905708208312)) (node (lf 1324087980348203042) (lf 9371806279240076607646) (lf 17114587295) (lf 3244303)) (node (lf 3288719399) (lf 99135754527523827993837576) (lf 66528037642281) (lf 3506533))) (node (node (node (lf 3557007381) (lf 1523770) (lf 3557007381) (lf 3557007381)) (lf 9076653869361651826838) (lf 14698569923) (lf 1144046262788374702)) (node (node (lf 14966595743) (lf 138554169589866) (lf 14966595743) (lf 14966595743)) (lf 106115557187757) (lf 122610245066907) (lf 139104127525053)) (node (lf 128104447402149) (lf 869298094524989600) (lf 14832836769) (lf 3457321)) (node (lf 16040583343) (lf 1663051) (lf 1117020815994978472) (lf 3408249))) (node (node (node (lf 47832446984211) (lf 139650862661696) (lf 47832446984211) (lf 47832446984211)) (lf 66524279119913) (lf 972894631594852500) (lf 1085498367919587504)) (node (lf 2886000675) (lf 9298010295745849426076) (lf 14832853205) (lf 1148553160883421374)) (node (lf 10994520702001000833058) (lf 55531042054213) (lf 15772459235) (lf 3506487)) (node (lf 1080961229026328744) (lf 14027432139) (lf 1071986469458493610) (lf 98967321215016)))) (node (node (node (node (lf 147339658756124) (lf 117659824472116) (lf 147339658756124) (lf 147339658756124)) (lf 1482805) (lf 14966972615) (lf 130307900350637)) (node (node (lf 120407194820755) (lf 119861129461846) (lf 120407194820755) (lf 120407194820755)) (lf 1531963) (lf 5973401685) (lf 17114783959)) (node (lf 99517413531813) (lf 105015911309487) (lf 52232909938719) (lf 3514795)) (node (lf 11879686315) (lf 47833655337027) (lf 1062977070778040484) (lf 3490135))) (node (node (node (lf 12013707411) (lf 1490998) (lf 12013707411) (lf 12013707411)) (lf 1499191) (lf 6107619411) (lf 1957999)) (node (node (lf 12684894365) (lf 128658162139236) (lf 12684894365) (lf 12684894365)) (lf 855787295844155546) (lf 16711885001) (lf 8389615723)) (node (lf 100617059360931) (lf 106115691421857) (lf 140202699612367) (lf 3375385)) (node (lf 4228243495) (lf 128107668906183) (lf 132506789388489) (lf 3441003))) (node (node (node (lf 117108525670547) (lf 138550948364346) (lf 117108525670547) (lf 117108525670547)) (lf 31339772813353) (lf 12544200349672429731908) (lf 1974385)) (node (node (lf 12819095703) (lf 139654083887216) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 999920078253867162) (lf 139104060407996)) (node (lf 128104984289445) (lf 15235326147) (lf 999920078052524192) (lf 3244337)) (node (lf 62126769446953) (lf 120410416455883) (lf 109412288176133265261609034) (lf 3539321))) (node (node (node (lf 100066162565266) (lf 125357748158536) (lf 100066162565266) (lf 100066162565266)) (lf 8120705081) (lf 12617996333166656897094) (lf 1007715)) (node (lf 15235063971) (lf 69823350956091) (lf 121510733455565) (lf 8523817073)) (node (lf 129204361732267) (lf 112713432342723) (lf 15772442787) (lf 3440955)) (node (lf 3557187619) (lf 14027432133) (lf 62129722712165) (lf 109962437656616)))) (node (node (node (node (lf 13691617436) (lf 128654940913716) (lf 13691617436) (lf 13691617436)) (lf 11363464594523139899412) (lf 1712209) (lf 132507057823949)) (node (node (lf 981871590655615122) (lf 131955757547606) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178115550791936065562) (lf 66526426865737) (lf 2039929)) (node (lf 810742502202319010) (lf 140200551866527) (lf 14967070935) (lf 3178765)) (node (lf 11879686309) (lf 118211393151171) (lf 1908841) (lf 3342685))) (node (node (node (lf 14161207443) (lf 138550679928886) (lf 14161207443) (lf 14161207443)) (lf 11437233557518980268054) (lf 6107586579) (lf 140203907735787)) (node (node (lf 14832607389) (lf 139653278580836) (lf 14832607389) (lf 14832607389)) (lf 35738222026805) (lf 52232909905995) (lf 8523833435)) (node (lf 100067236438178) (lf 106115557171377) (lf 9371950412022486253726) (lf 3178785)) (node (lf 11879702695) (lf 128107668906181) (lf 128108474212521) (lf 3359091))) (node (node (node (lf 116558702747794) (lf 117660629778496) (lf 116558702747794) (lf 116558702747794)) (lf 66524816023607) (lf 119311307530437) (lf 132507192074449)) (node (lf 1318945) (lf 106115557138605) (lf 1810525) (lf 140204310388959)) (node (lf 8560081976655523119240) (lf 15235375299) (lf 120960776274080) (lf 3424565)) (node (lf 106114751783081) (lf 120410416439491) (lf 131407546245291) (lf 3391869))) (node (node (node (lf 10330573028832359645192) (lf 136352864600136) (lf 10330573028832359645192) (lf 10330573028832359645192)) (lf 136901614297269) (lf 122610110882003) (lf 679987)) (node (lf 1351717) (lf 69823216705591) (lf 139103053766813) (lf 8389599297)) (node (lf 102816082649251) (lf 125907840311491) (lf 13134568226422340206660) (lf 3227973)) (node (lf 3959840803) (lf 15906480325) (lf 59930565189677) (lf 125355600674856))))) (node (node (node (node (node (lf 1597603) (lf 138549740404776) (lf 1597603) (lf 1597603)) (lf 12148170899) (lf 14027448523) (lf 68726792429613)) (node (node (lf 50031738724379) (lf 125358553464916) (lf 50031738724379) (lf 50031738724379)) (lf 136902151184565) (lf 9076798002144061571222) (lf 1859795)) (node (lf 55528894308389) (lf 106115691405471) (lf 16980353181) (lf 3195139)) (node (lf 1053937981860438178) (lf 125908377247941) (lf 128108474425541) (lf 3391829))) (node (node (node (lf 13825851550) (lf 102266795671606) (lf 13825851550) (lf 13825851550)) (lf 103916265447573) (lf 14027432137) (lf 139104127590573)) (node (node (lf 4093878293) (lf 1785946) (lf 4093878293) (lf 4093878293)) (lf 103916399583387) (lf 136903762043093) (lf 136904835801273)) (node (lf 1368103) (lf 9371810785588751548574) (lf 17114587351) (lf 3326221)) (node (lf 15906349229) (lf 1646665) (lf 66527500738601) (lf 3391845))) (node (node (node (lf 3556941843) (lf 117660227125306) (lf 3556941843) (lf 3556941843)) (lf 9076653869361651925158) (lf 14698602707) (lf 140203773485263)) (node (node (lf 10805829787) (lf 2080894) (lf 10805829787) (lf 10805829787)) (lf 68723839311925) (lf 122610379350171) (lf 2072701)) (node (lf 89464347826474012186542088) (lf 869299194305118368) (lf 14967054497) (lf 3227943)) (node (lf 16040452267) (lf 8560262138234951729288) (lf 1117024664621449416) (lf 3539315))) (node (node (node (lf 5838659603) (lf 131954281152576) (lf 5838659603) (lf 5838659603)) (lf 4362543157) (lf 990910679573217476) (lf 132507057660081)) (node (lf 12953329821) (lf 139100905971885) (lf 68725718556749) (lf 140204243271870)) (node (lf 58827831877675) (lf 55531042021443) (lf 7181459523) (lf 3408183)) (node (lf 132504104607917) (lf 1053955576194228418) (lf 129207851638955) (lf 3383707)))) (node (node (node (node (lf 1376393) (lf 105565196386356) (lf 1376393) (lf 1376393)) (lf 12550824099) (lf 13893198023) (lf 132507057873069)) (node (node (lf 102814874558611) (lf 136353669906516) (lf 102814874558611) (lf 102814874558611)) (lf 1116994424628740264) (lf 1777753) (lf 17114800375)) (node (lf 125905424130211) (lf 140200686117047) (lf 1826911) (lf 3326211)) (node (lf 3020251173) (lf 1026937276964839618) (lf 130307766132901) (lf 3359063))) (node (node (node (lf 82814444134824463330082835) (lf 117659958689846) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 828761849185206420) (lf 1728595) (lf 9298240007368015970476)) (node (node (lf 12684861595) (lf 138553095848026) (lf 12684861595) (lf 12684861595)) (lf 102816351084699) (lf 14564368585) (lf 1121531562716496056)) (node (lf 96218610196643) (lf 1581121) (lf 122610245099727) (lf 3260687)) (node (lf 3154468903) (lf 99135754527527676485861384) (lf 62129453998121) (lf 3539301))) (node (node (node (lf 5704491029) (lf 128655343566906) (lf 5704491029) (lf 5704491029)) (lf 9076653868811560468630) (lf 14698569875) (lf 1080995317913600174)) (node (node (lf 10671579287) (lf 139653681234026) (lf 10671579287) (lf 10671579287)) (lf 106115557187741) (lf 122610245001371) (lf 16980476124)) (node (lf 128104984289447) (lf 1597507) (lf 14832771233) (lf 3162411)) (node (lf 8781505959783715651750) (lf 58829979623499) (lf 1117024664621220008) (lf 3449251))) (node (node (node (lf 47832447049751) (lf 116561655005256) (lf 47832447049751) (lf 47832447049751)) (lf 8120639541) (lf 990909030104334484) (lf 1085498367919390896)) (node (lf 6644129827) (lf 9298023808193998979228) (lf 14832853197) (lf 8523849849)) (node (lf 10994736874783114616866) (lf 55531042086981) (lf 15369789635) (lf 3522871)) (node (lf 1466419) (lf 13758980293) (lf 1062978719843958954) (lf 100066832859176)))) (node (node (node (node (lf 1417373) (lf 119858847760436) (lf 1417373) (lf 1417373)) (lf 11363464596172608782372) (lf 16040714439) (lf 139104127639757)) (node (node (lf 120409073901723) (lf 125358687682646) (lf 120409073901723) (lf 120409073901723)) (lf 34638576115755) (lf 66526426882121) (lf 17114783927)) (node (lf 125905692598437) (lf 105015911309471) (lf 69825364451359) (lf 3547567)) (node (lf 11611234469) (lf 47834058006599) (lf 1044961022799544484) (lf 3539287))) (node (node (node (lf 14161191059) (lf 128655075131446) (lf 14161191059) (lf 14161191059)) (lf 34638307680279) (lf 5839151171) (lf 69826572574827)) (node (node (lf 14832378013) (lf 131956697071716) (lf 14832378013) (lf 14832378013)) (lf 846779546229620890) (lf 1117012018962530504) (lf 8389615707)) (node (lf 95668787273890) (lf 106115691389105) (lf 140202699612319) (lf 3408153)) (node (lf 7449468967) (lf 119310502125705) (lf 132506789388457) (lf 3457387))) (node (node (node (lf 117110136283283) (lf 139650460008506) (lf 117110136283283) (lf 117110136283283)) (lf 3825655861) (lf 12544200349672429731860) (lf 132507192107241)) (node (node (lf 14966579351) (lf 138555109113976) (lf 14966579351) (lf 14966579351)) (lf 139100906021045) (lf 999920078253801626) (lf 139104060407996)) (node (lf 128105521160357) (lf 13624729795) (lf 122060556402848) (lf 3309873)) (node (lf 11216124835161333678124) (lf 120410282221763) (lf 109412288176133265261609002) (lf 3187075))) (node (node (node (lf 117658348609682) (lf 1638472) (lf 117658348609682) (lf 117658348609682)) (lf 8120639529) (lf 12617996333166656897046) (lf 1007667)) (node (lf 11476983971) (lf 69823350956087) (lf 139103053766869) (lf 8523817025)) (node (lf 102815948431523) (lf 117111478853827) (lf 1053967672365564066) (lf 3277117)) (node (lf 3557187603) (lf 14832771277) (lf 68727060930667) (lf 116559507521576)))) (node (node (node (node (lf 148439304618014) (lf 131953475846196) (lf 148439304618014) (lf 148439304618014)) (lf 101716973740197) (lf 1513271052884099148) (lf 132507057823917)) (node (node (lf 1286173) (lf 136353804124246) (lf 1286173) (lf 1286173)) (lf 94905178124557991190806554) (lf 5973385289) (lf 1693419987324829752)) (node (lf 1026915284316102818) (lf 140200551833775) (lf 14967070927) (lf 3195149)) (node (lf 12685025453) (lf 113263121064130) (lf 66528037642341) (lf 3318163))) (node (node (node (lf 12013756563) (lf 139650191573046) (lf 12013756563) (lf 12013756563)) (lf 105015777091735) (lf 14430150867) (lf 132507192090831)) (node (node (lf 8117414157133615939732) (lf 1917034) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311931) (lf 52232909905947) (lf 8523833403)) (node (lf 1384489) (lf 106115557171361) (lf 14967087321) (lf 3211553)) (node (lf 12819243183) (lf 119310502109321) (lf 136905372803273) (lf 3391859))) (node (node (node (lf 116560313360530) (lf 119859653066816) (lf 116560313360530) (lf 116560313360530)) (lf 3825655849) (lf 121510330785941) (lf 132507192074417)) (node (lf 4362346525) (lf 106115557138589) (lf 68725718605909) (lf 140204310388927)) (node (lf 8560118005452542083208) (lf 8338874188302428700867) (lf 1859683) (lf 3473717)) (node (lf 132503030849705) (lf 129206509461699) (lf 130307900334251) (lf 3416479))) (node (node (node (lf 10330573028833030750216) (lf 138551887888456) (lf 10330573028833030750216) (lf 10330573028833030750216)) (lf 106115288719529) (lf 122609976631447) (lf 1666398938913718322)) (node (lf 29139809902627) (lf 69823216705583) (lf 14832804045) (lf 8389533761)) (node (lf 129204361715875) (lf 125908377182403) (lf 13134568226422340206628) (lf 3342661)) (node (lf 3959840787) (lf 15906611405) (lf 68726792478797) (lf 1376296))))))
set_option maxRecDepth 524288 in
private def p2449881 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19c2541c691095a2682540c5b30b3529fe189802694fb0c843744a7b888e135253cc19f05d529de293891494eb07cc0f8882694e710fc253846a926f0db449b857d12161f0a538c027123614ec3744a6f89aa135c1ad83e694db158445f4a6b815e1362394c7d70e5129a61a983e694cf02e44d64a6583e6085a531c4550f561602530c6930412093a3c4c7cf0f11297e104868c8f531f3c3d4476f8ef61dba52ec5e70571296e01f809a8427084c3464a598ada1a3252bc69509052956103868c94a70f942f74963887e120a3c6c78d12c6086248ac6950dc91e1e48a878694a317d45254a4f80d6096c51782f7146e08ea526c5b50ce5292e2b0857e8e5b1cb400f4a498d2a121a523c3190dcd291625886ac93131a444c44a4384060aca520c2f10dcd28fe2f182b8947b19442f44a3b80a2086a3b4c7cf0ed128e6083821712be24ea38cc96908a9114e33f87bd0e321d643d2821b08a61602506c4a100a2283434f4a378f2a1e843b64a35800600142bb4a3384ee28c24c3c693130d28c62d8869e945f01ac23b47158f2a1c5434f478f8f0a01ac38c878f08ed28a65148218945b13742ac4a2b88621152514c9cf0eb1289e227809a944b0a243554a238862115a510c7cd0d3d239633f88e50d3d287e27886d292af1a544ab4a1d8aee1a323ecc06b05e608ea3b2c5610bf60dbc2be47358eca1f9c39a43a988f20ea403e47078fb21c1a50dc39308f128660f8823a809b013410c499980a2266238ec71d0029285e2878558942b041c49d4a138862014422b4a118b4a283e1b6857c8e0b259c2be47038e0a1c0a506c7d312d2115a505c051043114be223852e9413059c0b584c30982021c04483d3079e23da503c95f0afd28161a983ef071d09060788241045d280e22084d4931b28044b686211319280636986d10a1626b24bbc21b043a09444bb49b3885226ca01dc03b00e925b6172896c93ff0fe41fa859293fb09fc12349fb93f6141431286ce93f7263c4fcc6cf0da2141c4b649f7923e0f924fac6e50dd20c4c49749f387fe0074283863093e30fec1c449ef8956225a4f6c4b5095621c24f0c3fb071d16be4f085af0fea168c43a45af8b5e16843fe49eb8ffe21dc2d788c093c3278445b49e793c6189431389e693d3278c311862113cf1ec400e89e585ca1b4a4f1c6cf0da20b8c3d849e190f616a440149df90ee16a43ff4903819203541a447b189fa240a25ec6cb0fb61c643d887bd0baa12f433f49dd861e1ba24edc2e10459245648a869e93b314942a949a3816e0ffc4d149d783d20d124eac3790b2d1e063dd87808e2b1c543e949d3834600724e8c63d11e1273e3f3878e83ab07540a449cd8c46272e17386d0939310bc24649c788ca08c24bdc28512f525e61428978938b080c165822a93871a4c35649c185860a6a4dfc6890bd5269e22389a6937b0d441cf49bb85a21b4a4dcc61d003926de17086d28e971f3c3a549b592ce24ea4d9c61d0ce526c630d86d0935f0c0c15949ad8c42268a4c1c697061e260a4cfc303133d26ae0e4802693530a1c356475b8fbe1d6a4d3c51d090d269621585c303d219c23d3c7df0f4d268e311801c8e731e8439c49358d2224d24d0c5bf0d511abe2e286ae933f0824124499d8c861094337499b870e00724ccc43108b11d36349820104fa0922389c7130e99265e33f87590fce1ef2297c52f132b0f8426d49938d2a149c374499186f6119a4c7c627003925fe34a897e931b142436747dd8fbe1f724c5c4ab0d51262625386ac930f09f43564985861223a24c1c20104f209224c0c4a90856156a4bfc43f094a25f6293848692f707a41a5494f929e051a4bcc1e906991d8e220876292ef0aec1a6497587c6136a4b9c50700391d8e27684d48e2f1c5c3b1497185161aaa4b7c645004d25b6171801c92d711644b4c7150f19259e22c87ab8f561eec3c549658f1a258e3d0876092c31f7c3c346af85121aba4afc90b0ebd2576255895b8d221aa24acc2850232056a3f2c7e70fc9255e298848c92ab1a4c4a8495389621aa23a3c7c90e8d254614086aa8ee31c643b8494f8e9a1c4c3e8869e929b1844368494b89661aa23c9c6db0f261f3c3f54949850e1aaa4a3c4a90a4e156a4a2c9150eb5250e100869304fa092a4a0c2e10da124fe0f982c3042d24f61fd801c92770db42c0493980ae11aa49bc6c1086619fa48fc3f1123d24d621f84a7090d24ce2cb859507fa187c00e49318b2e16541fe8388925f105c493492d830617c2495c5610bea175a494c7e70f61249e0e68026924b05f415c492389a2248634186e8923f0fcc367491d82e60ad248dc31d0636009a48cc6430dc9245e3d389158fbe1f32489c4130dc92446022821a921f0acc06c84d4921b026426a490b8e261eaa484c06b0475241e34286e68e231c443ad8218920b1c443c3845691eb000408488f4920713ec00e490185b623b247fc5eb0be2069c1f9801c91fb23b436848fb839203ea38fc68f0dd11c2600a87090e3d1c0e381800091f315cc1f185ee91ef000447ac0150e061f5c38e48f38fce1d92478c68f0dc923be34786e691db186430b801c91d70f8429a84d091d3080c16582b28e57000400f87070fb21caa473c72b003d23963de87e70f95238e1aa83530bd12386134882891bf096412e880e91bb230c459859f1181) (q (ReplayFast.packedGroup 6 0x276621289d8978f122420a89bc978b128c24c889e978712c44e14bc18cc615725dfc513112d2ef6214855c9777079c1a444c38866130a5dcc1e70cdd2ede075818f02dd2ed62cf87fc976701fc5d8c73b0f2d2ebe4b487329417099c5054bad8a0211c4235855d0aae1a0c20583f50d520eec2164bab834e0baa5d4ca7308da13fc5d3c3b106a20e2a5d2c44109da11aa5d1c5a314a12e8615d8a6494a3041c5284b9f92ca11624fdc9fb0a0e27925cacb230a0e2e525cec90b0e4d263e312898e973714045ccc43f08d52e5e2b0872e972b2c8c47e8b9385c625ca5afc149028e06b40eb42c183e60b045af4b9180a211625b8c20b16e12e3e1a98b8d87de0e2a5c3c395170d1df6022846e86e31df41b84b8b8b2a16642dc8388971309ac5054b87886e11d25c2c69310692e0e106820b00112e0657c84d896ff12cc5b24b7396e613425bec6090b252dee2cc8b798ef217ba5bbc8cb0ac222e25bac5750d192dce06984d896e304d41234b6f815a00cc02d4b6d815a11ba595c6110da90c061ab840f073d01360f982c100990bfe18082ff11cd2bd60fc8b2a8873174457a402b805610e423b4b6b8b6625524e1c28113852da61c2859a96cf1d8439c807c96cb0e142334b6381fe23da5b0c37f08cd2d7e029821c96bb158440e4081809e02025adc6d30da2189c3d84b598aca158c3834b57968a23b44f14b558862228a5a9c86d05e620fa5a8c78d14452d3e39787a50afd2d36485857e96970db422c4b4988aa157c1b085988b0b0db42c24b478ac2226a5a2c4fd13c92d0e2ba81790bd52d062188476967f07cc160805304312cf606683489677002c1d74a9b820e161254cc6d30d9e2a6426a4a6b89ee1b4c36781a708822a6c53586110c4a007405780b909b211bc59cc41114d129ae27b86d30d9e069c2208a9b14d602e400e891f09b200cc57c4a6b834e110427b846b08de12cc1fe838b003a0d4c5354b3786da204221ec43d0e15256e253895a966b159c21d87989667165c2c981a5023927de30889f716632a4c3674b2f90b20a0441549f78c4e15b436881a3033216642f585ef06fe104c4fb4b2d8b661652595c2fd04752ca6221837f06bd2c9e04488f693f32c8c285850911da27e2592c1f30f312c8e36786d305ca23b2590c7990fd12c7e48f835f07fa0fec3674b1d963a0984136880a963b1fb412c87ee8f470af43d14b1b8d7e1af44244b1983f208e258bc1750bd92c56205841507912c4e0c189b89623016416f822c961f098c13b87ee961b1a0c232835309b12c2e13b800b02912c26315801d160f0e1c2cc4b05838e072c07d4b03959a17a2580c025082217c43cf818495ff1ae435a884e95fb1adc35a88a895f70bd417e882895ef2bdc46785f911792be6069809a95ef233c57988bc95eb29b42fc857c95e715842be47e78fce23242fc88b695e300843284aef8aea08143464aed8d721acc42b4aeb888615cc3464ae981ae01da573c5a30b5a22e2572c22d0466081408f47e78bee180c45a47df90661efc40547d788da02ec23347cf840e111434647c980e209223e3c6b70d7221223e2c1950bd51f061a9837b0f811f0e00c809a8f8317a43cf86328ef303cc3bc47bf820e24fa3dec22f045a068c08f47b988820f8c1ed84c50716119a3d1c1f304ca041c10b47a187c60d7a3cfc5e9033617c23bcc197023900563bc801480031de4000471b8ef21c6a00fc79f003d1c363cf870c8e471ee4391470f8f721c3a385c7c90e151d0e3e487428e9f1f5c3a747318f9e1cc23ccc7df0f7d1dee3ef87988ee71f7c3b9472f8fce1cba39dc77b0e7500be3d0802e8f2b1e843ca467f8f8e19fa399c7c50cfd1cc63e0867e8e5f1ef433f47278f8619fa2b5c7a30ad500be399802e803f1cc400f47238e5e007a00ac72700291c8639080148e1f1c8c00a40018e1e0002386c70d00011c2e3858000925b15d449644bd8d6a12f2504c6c3141124de2b08936947316a451c4a0d84de2832120c20b048125c62dd897095c70a1c4e24ab1850a2ac24eec69713b929a61f78a6895c3126c5174adf80360bba56ec3e109a12b6e1688a1e95b312dc2a94aaf85162aba56bc66d081a19ca3ddc25712111ede3dd87b68ebb1f3c3ae47b38fbe1eca56ac0ab068d2b4e0b981ce95a310d44414acf885215624d1c6d113461b4a566c60d0c1e0072565c17b05611ca6394801e8373066c0c341b7837206dc11c4725802a1e7c3924ac98aa219ca563c66d07f219c2562c68f0d552b0e1a2834703420ffc560c0b700392afe07383488e0f1c1c00049bf937e0ac23bec7c90ef92af64b986d295770b443684ab98b8a1aaa07cc0f901ee0ac255bc6890ada15c40c382b0956b065c1584ab383060ac2242c68309092ac608c89c4955f17043554aad8b761aaa555c6f111212aa629c86e8954f0f7c1af4aa5886a2212551c42b0ce12a861c1859293730ae415880af11fd18ae30f89b88c5318a400d862a953f07e417e829a953b006400b862c9537110427b86d314062a6626881a7064f02bc192c91f00390936193802106490916126868504892a5e035849908f12a560e381869527142c284801c92e714144b94a918032006c1754a8f8d1e1aa2546c22f045602e402e4a8b8b822892544c7df08661efe3df867e94e329c4543c64506361b9a542c1df0c8a) (ReplayFast.packedGroup 6 0x14e461b4d058c921b9a681c1cd0c9d01ee0f8843100d6014424a825712121d9c3b689610e721e5422b84dd00f51c4638889089a0303544974aa98d1e2aa267fc1cb004d33f60398486998310fc6604cbd84b632f2514c1f11451292e2fe8a4a8f9308343e4464d815a0072325c64b004a19325e8c1f317a128a612b8a288f830d543e04ca18ac23282620c49518812cd63608b34960310645804b0b8b622c2a507c561141d1f2634c87c8953f1afc54f4c9d8aea3272608c27f18212e6e2528b9a97bb08245ee4cfb8d1e231a594c56f165132be2c58cae98ab03cc62a4bcf80722f3a622c039188933e607e83610b3533de349827d0d5533d6107868c99e71a5421f868c8293002c138814899e31de4158435b86b60f92677c69704120c641234ced81e230ba675c00300b533a61008a8d1972000c6174ce78b662522672c05104ae086254dc255020e2a6c4af8a6499c703cc08f4ce185ae1b5266fc045046533760c185ea92af111c4ab4cdb8262091a381c3090dcd019638e80650e05336618789fc99af11c4235844307151eee0f887ba99ab26a402d4cd387163346002805a8e8b270c03a412d8e8a04b2667cbf717d20f225eac20117a933362238cc89997182c3674cc98d32297a3e0c37f0f81331e273836908a9331607982308a3701a428d8476921b113c4864cc3822608c20eac00b04e20752660c68b089632fe02e8230997b0bdc4844cbb87c6134265cc22f00622a321acc359073d32de2fc857e996b0d541c74a0f8b42283a659c09909b132c61aa838a995f0d5462f4cad8f321d9c4844cab87922fa41e54ca984f208b2653c1e90cd9281e2d48107140e1e8a652c6930b820a0c3554ca385ae080c1584ca18bea17525c6c8e3171930be617824a993f001402e4c9d830617ba64ac22f045602e464a4c9b840608ac64cc2d305aa007264bc2050ae208bc11585950b2e02e41fe8c95834e007247dc5750bb6069447d89b89927083c648c2110011323e34085ea991b1a1415982b9017a066400e4c8b8512003a507c5f5141d322621f84a708cd321e2278c85889a002221ec3ff017a007221dc43b0879320e0fe8798990331f42838973135a31fe16c86d098fb1b4c36782db135931ee47682e90da531e621584af0aa5302e3488c0a98ef07a43394c7598e621ac37b88da98e71bbc37e886c8ed712743b54c7180ae016404e4bfd88822ff45014c6f807a2ba2636c68b0d06091c12580d500ed31ae01b805e98d302e402d4c6792122262632c3bd13e1318e1b6870498c302f405882b498bf0ff41c54c5d87de0f9262dc0af013531661c3846e98af14043674c55832e0612629c64f0dd52af60598348942f02c404e48f58c322af21b7c22d04620a2408f436786de0d9c47a440588f2101423b407b88ee285c03d4c518c361b3a122c27f0489313e035807a989b12d44e14c4b8b7e3012617cc2f04912e7e0288b9e989312d46114c478b821ac2622c0cf00ed310e32c8558973f16a41b68967173d31060348515168130fe2158bf6987b06f41a54c39886a30e261dc30d00ed2e7e0838b9f0cf624ea61cc51308ed30de32386e4986b134420c85e898670c3c4c94c3181d2156a617c1c9026d2cee0e58136883f03942aa44038806107a508c36311ed1dae1b68a110cf2116220ec00b0ece1dac3b689610f021ce43ca8a2b167601fc20e8b40942f037450b4c2d892a28ba3a1c43309be115a085c7210e86042a615c1cd065530a60c0831b05712d8e0818b628a3314641cb8474875310c424a80510f1a08643ac8761139e1ce41d44c278b820a325a8c051092a2d42509c6ad0d5216ec146478f8866125450985130f1d1cd603e87350479309634086a8984716fc3584b9f820e16a45cf47778a021b4a387c44108dd0b26164870f0eed30861b6878c97a310cc5e84c1f8d061b9260ec53709a1294629686e88b47168c5284bd180a22f4260dc3130dd1306616582b0982f10cc22b4a238926288a60ac6850612304e29086e8982304cc1858244981f036406982b4981b14ac48c4c0b895626a2604c5270dc9301e25589c2973f0db449d821b0cf22e7a5e9c6850d16149c5e94bb1976201f220ec41d0a1e137406e8558980b12d43544b6796ce086a514c431092a01445148a2e949f12545274c0386121ba2600c50f0dd12ffe1b7836711ed2ff620884d897f703a42a380cb0dd12e662528b98949704245254bf98c2a184c00e4bf78b7e0f2a5fac2e705d2007249ec6d10d9e0b9c174893c93a71b443678595017a274a5f8c2d905b62fc25f9c76f0cfd2fc6549801d07fa1b3a5f7ca6b09ee1b4c36782d905b62fb61fe801c972310c424a8b908f1b10c424a80510f1a11625f5c42b07912fa61a883a497cf10ac2ae4be5892a284a388c7110ecd0bbe34282b3057206641774be38566066415c4be194860adc0e281b8973b04642ca4a518ac22e7452847b988822e942768b6f09aa1ee426c4bad8a021b3c36981a7175a00741fc85530aba0cfc5efc0cd01d12eb605a80b917592f7618c82b097b70db42198bd9973a15f247ac10111e92f5e2b281f50f312f5613e824697a727d42414bd18586137c10c896508ad2f3e0678074818b101406288e6836b08ec0da823c872b10dc1ca8478979b011c0fb8218979711ac23680bd13352f262c785910801))) (q (ReplayFast.packedGroup 6 0x147c4898e1f1992001c2da838907de16dc2c88571041e00946cc84d7055a03ec09d830318e731cc63a4cc98b6a14d43218cc91c21387e28f8007071e0fd4705838c9c1314d43218e089c37232c21c88b89227083c01289131c3e2ff422082ad1c3615c42c885bb1c561a32716c289045538ae3498e29827603ea713ca6d1165090e07d813b04861a32712c8d50de6219a700c6b30d6a233a489c913041e008c70d85710b22387c5fe8385070e0ab4151809301f600746cf8e010352078c2e74e1f8a3e386c7068e1e9c473274325841a9c3f33244898007071238441f78c9d0c9533262c88571041e009400384471992134426a83d5055a0e2407d85bd0275386e0038e1b17fa387c1ea84cf1c43101c705838a9c3f386c2208e1d8a3e134270dc51f122628140038c9d0c963822702c893111a1bd44474913841e009400383190a6a366470c868f122615c42dc85910b761a3409d844101f60e2415683ef09ad244e29a8d991c321a3c702844112261342702c0070a6a0e3c502838d07ea38241de8e049b33386c1ea8d989c37135c15186d49c330c2470bce1511a621ac38088d69c2b359c4614e139046359c4104e11800e0e241f783f51c1f0e8420d4e0d8776382e1de85529c131344220838f071a0fd41d8841a9c0f148c06585549c0b037c2a943b987720fd41c44e0381aa033c15c4e0183920caa6ffc8c509be229a6fec01900360bb20a3c10704ca051a65dc44d19750bee17c82fb11cd37ee08c8285046537e62948525004d37de1fa83fb0ab937d6185834a9be711045fe8a6909b137c627b844116b61b3c308898f015e02e45fe84d914d211ba6f7c68116062b345c64c7398e621a437988d89bdb28ac22a8433112937ae01080230c9d37a6344822e964f043c4984087810e2c9a6f3c6450dcd379619080269bc711b43eb805a9bc314ac3724ddf86d228426eec55d0a4a10b26edc42d0ab9376637d88d49baf06fc33740df88320364493408181be02026eac1e30311374e186830b004d342e338866b034207aa201c0b501d10ebe37e88c4875b0eb420183ae84f7080413d8d0a9ba300741c384669b9f2a3402e8017023d06760ce81ec9b9b0c7c1234bc9845e08b43de8bc91b8d372e08d8c950b31350e1cd84848257148c6a140ed836603b40954207840e08140044dc987fe37241a480b7003a066c15a82b1018e0844278809c9b930ffc0d0801d0162318415981bb041e07b4305818695830a2c1a2834703c62b02245c643004d1216242848a9b8f0b7c16e801c97db29cc64480b917d9370e6e184d49b8b11045018dc389a2024c1ed801c9b83113c0044dbf8506003a4b1c691094e258a565c2d9159536f613a826310512f7e2ae8bdf0aa5212636186c1109104c66368131001136be5008daf0da21b3c6ddc50917e9257e5d1895f0f7d0a7e0cc818880cb07e43b888f3053e08ec0b380649b730b84342822b0da226dc0d283ff0c5936de08785969b6b05942f54db3821a08aa6d8c6d30d9e36be3108bf49b5b1a0c6d186450c8636ae0138a51862629426d4c8a10dfa21726d3c00f078505fe0bf80269b4b182c62b4da38d06307c3738d3381b214ac6994d9f8262173a583cd9f05ce0ba45834d9f8d1608c46cf845f131e1b526d0c52d004d367e34580590461367632786ec9b370b3c166801c9b331b546cbc2db1b2b0b6400e4d938da61b3c16d898e960f1a1c00e898f160d2bc60118af09b2331f450082d91525363e18182469b1b10640134d8b8c7e19040134d899166361e2d387fe942f0adc15880d1142d361627c84f5003932de2b08cb69b07068c0914d81815e02726bfcbf50da235f60d282309af71b9c67f824e9af31a1c1fe83ff08dd2e7608c8b9d0b2e0ff464a4d498d021a0c6a44d778aae156c1fb842c8767149c4c98915039a0c8c68880cb09160ecc2ad4d758a4e264c48a831d125e35ce52b848b089601d26b8c1a7034a08ca6b7c8ed0bd535b62098d6b888e136c4ab84d11ad302c46864d678df61bf44334d659ac6121c21f844b00b9358e018807492fb12ac4be4d6189fe140c00e4d5f8df221aa458cd5f11b61adc4584d5f8d661af44574d5d8bde17a40e381849aa7353c6a98d5b85ce25ca6abc5e91aae17b26acc6810dbe17a26abc5751aab07140c24d539a9e354628388fc9a9f31ec3674c7598ea235a6a6c8410dee214a6a5c5c50d6135261c28b650b26165c3eb83ff034a00726a3c28b0d59351634786ac988f0a2c6234d4387b60074279808d09a9350600280769a1b033c6864d3f816603a269ec0ab0ab134ee131880a8e9f0c8418f80268e3b1d3c38e4d398b8619ca69bc56111c934d61898d338622009a698c1e7069934be0fc88e49a5b25b436b4d2b8fc21e245154d2981aa010a693c42d0aa53496378881e9a4715240738acd0cdd27f609989fc9a4312ac2414d1f8f321fa436d48fb87c60f6c0498099003a23ec0044d1d8502091a68dc4b50de61bc4407881f0b7e333e2158c230516003c6674d19896a1bcc378880f103e16fc6118aa3051607840078b15004d2fde2df842b096a308c2a9828b001e2fdc1e4835113c1345e40681f9101534561f883e69a27212c08387f08fbf1f7c3f74d1181aa0c8a687c4db09a202c404d4d0d8072026a680c6e91a021b92685c133048d342618f8d049a0f) (q (ReplayFast.packedGroup 6 0x1bcc4314cc988822f1629084d095ef0d4c00440658d9e23847208441199201946ec84b11cc125de100822e8653110473384d680cb0ca466488e11c820d842ce8e65065a07340df80650cde39741dd83f50a920e2c57b85c119ae01142698b0d13521ab412888c5116638843d78717103629d44bb82190586344a57bc8e11c823324732832d039a01940df851d065219bc1dd854906c216745e2834d1c022bdc4618e1b8dde231257bc8d91cd22bda5e2c25115ee23143778e1b10fa2f1472f4e69907e09644124af79146220446c8af7092e397a733c4d308d5399619488e11c820c2c72988e1088231e45c784d0865333241948d5e9cc70a0c356432991c23904664832900ca06fc0e684411cba398623584d31be539762a2866e80cb23842208025004229a426b84d308d60ef403284b10b8d0d3e1de85c680cb2384220802109a611ac1de848f010606fc0e68cc915fe0bc41b0859d1cba0c2c258866f07ea15441c58005069e026c04f80af1c4e17341a6897904a2397c57b8e1b10aa22ec466883d1046235c2be858102021a7c2fd80650f95386e3778e1a9cbf242c3e8869f1185397647084410042134c2358cc9096231ca664c5211991396e40f8e578dfe203a664c8e11be60344269844109a20fbc1a98cc89c4b04840d44a5f8d26297a470c14f1c4a23845028bfd1ca628144868c8509a123867128a05029e0734182831b037e321c26c82a30dae395a129c8e11076094c43448e191be238272bce050cde357a712c14f1c4a395a72cc20113b5395e5028bfd004e321c70e4e55990e1362729c51f004d394619a855c9c4b1b3c7124e4d9c9a1afc35d884e9c9b215c36188ce9c4b0084502814f190e136426987c3077a13440e68e0506c216747128aff0a4239341858dd90b8a231c2ae851d066a039c04d8005007e0e3c00d836f1a32215445d88cd1122234c41e88071142208c0fc8e4f8862168a68cc6f115363462269c03309a539365028c8709a214846af4e4b8dfe216a723c6ff10b92bfe57f88550d862332722c6ad06721572712c1cd037e38143374af795ee236a3e1c38d072200143e14e0587760fd41c84e01837e07346e3824d87ea19ba121c3b106a20e320a7c14f049a390401382431c0a391c7004e058ae216447124e018486053c1268e41004e0c6c6f982a30daa0c140df81cd000e38047228d5e90db38144364e458b7e19bc1fa838a9c03090c1268df305461b540a78e41004e0c6c1828c728487053c1268e41004e07140e684411c8a15c42c885eb1c0229a46f984d1048602bc36a84b1004e07340df85210a8a39263378dd9918639243778dd89c93236c37a88d29c8303640688a02847f08fc3564e018882000c7208df28fcf1f9c70088ba9c8b3914723c5751c853916010824d0882001c0018df30136134c00c8cc99c7a0e2a126c14f000e093466485710b22246c7128027012e036426b8a6907b6060c1c485eb0b6a1942712c20f0392387e0be80fa9c0f0c740134cc9849a053c003838f071a00641fa83bd1992154a6afc8c71c0a357c4694e058de23892700c8cd0bea234a664c0d9004e0c145ef4b819c02387a126c007000609343438587071e281400c8b8109a109360a78cc907760ef412685911c0a29a47218e07004d390e0e681c50bd538161218e0501b2009c4d581c501f61a2c26c80ab0ab9381626b808d004e26ac0e280fb0d161342126c14f19920eec1de800706c20e3c5028bfd0032090c00d8003004e026c0e685e91c86136434184471c0a171409289a9130e0932436c86d0dfe2352702c6cf1c4e06fc0e680fd0b3a3914639866f06163812722caed1c3f387c46d4e058b9238140868e45117622f437788b89c8b16043d28e45103629d43978e3708621bd444f4e4591b6376446c4e438006026c29084d69993001c1c683890ae2164400c83ef0487090c5fec0d901a2135a121c003004e26ac04d81c509b21a2c07d414f848633240a783bd004611040018bfd1c83134c2354dd590ae1bc442844d3815a026a0a7c243029e332426985910a3e375271fc017031137562208add0882008c012832d0ae20ca471f8bc30022375271fc02500460ca4212855909a20cec209866e9bab082c2e78d9f04fe03ec6ea815889a7008c1218cc90882001c001838b00320fbc04d84d2829f33242208243004a008c001853511d613445fe83d50826026c00b80ad015e02ac0c4814f1c7b0ef423549c183e6270254dc8c910a222dc4698803107217e40a8c2c31535053e2208007071615c42c88e3f11e2173c71e868d01f61a5c0a8814f069a0c8a71fc5710b6e38ec71ec6850dc938ee34680fb0d2e04ea664c00719920f5420384111c17382c1c44e39888e1a642414e37911a10c444e4e35888e295a664c2430a3e3322719cdc71c6309e41154e2f908e10c44224cc98046001c0018c7589ae026c00c80ab07120ef41dd8554922714d426b44d38a3e134a121c025041e244c63a8bfd08820ab466485710b2216dc1214cc998ea11044898007199216fc1c583ef1c3938ae3d488b31c43389c21cc5810872207408388009993147c6644e1f8d661aec4664e11866e19ba664c91318ea2ff41518cc90126110426883d50826101c00e86d51b332ee46394cc9800e14d470483d51c4131d6489800718ea16fc2d9838c98eb) (ReplayFast.packedGroup 6 0x167418c83091d42136c15182ab0d1a1a5465f8e1304a638544488e9311ad375e6ab859100ca0a442268e1918ea0d441a9803f07f613cc00e8e99089a136c15682a3035219a46eb4e1986aa0d4c22685ef1c86238c1568d8d89b603646c64d57807e019472480651aae38646ec4ea1863614d40134e9f89b60aac3464d57807e13b46ab4e6f82f617ba6abcd5700ca00fc724cc7f0f61355e01f83fb07220194148835306a2381473783bd06aa11346ab8e4909b53a765878e950dde224474588a09d2b224c4518e8b89422e326ebc1a91bae197c20d80269c930aac3468c730606392434d4d5780ca0a441a983511c0a39bc06c851f1aae009a737c31b063a009c29a864308350a4601f84ed052131d606c8c74968f2d1c44b4e49979e12126acc20f02412c761018e6e852300fc4f089f10b6a0a4474544c981aa009a148c03f13c227c42da85bd0b2201942ce84c907f613741b084f106320c241488e151122228446b8493163a2e32148c30906320a4464d4c658f622b7616c8b5a899314c471a4065807e0fec03285870b222b747218c6514b61322632c0071c92132a264c03f09da00fc264806513e216d4745499588c23192264cadd00ca161c01f89950991296e2768b8a932b131437185e889932b740328587007e0fec26584f309da00744f88c650776265422784c90bde05e40044995970639847218323132a1a346ac83e11a69265652d8995004d132e22684ca97071a5c5c1868c84e709cc5c644cb800a0f8c2654e3593e231941d88e3495bb019401f8e9515ba16cc74dc4f11ce52b7674a8add007e13c46ec80d91d33147c2a08dd7004d3a5e279801c9d2b148456ec03f15ba0014226835309953a4e43f88a109222e32748c6ef11462094404889304da2e32747c3350ab53a3605d80bd0461399e0118e6695bb00fc27680650b22161c01f83fb0b3a27c46328b8b07620eec2da8add1d1713c46ec4e898672156a719c2011c652b762788adc971b1e1c5154add87f62e2c2798b8d15ba3a24227805c9d1331d426984db14d2104c01283230ab61b9419c83350d0a08ac0304b8d9c6a137456e82f10ab6385c19c833504662e346428891114220f46b3c07b1045321637d888d1c6e283440f4b8d911e227c41d807b10412b761878e1691a7359c435870111a5019656e803f171a131403280d909da0fec4f08cb5000e32125c6c03f09da2e32743c2c3057e203a27cc0430011053e1fd8391171e0e2c22084f909b600140a74add807e13b456e4e859b8e08b26ebc1cd1bad3a0e14185ca9cc7398c2e54e67804a0cb2729c2890b9528d651a84ca98eb008c0688a6909b52b7601f84f115b9298e2188a6295bb00fc1fd839113c23814502836115ba31d406c8e530b3a355c2df88c7118a389c3f38aff10da1bc4185851d10a222dc71b883903f22f62730c0cb0ab531d601f8b8d93c2113450280050997132c26d4b2b8ab60ce43564add800a132c226852109b5132e058814f81a2026a01fc14f007e2b7473085871c862cac265837f1c82394c73f4b2b96560b6416d82a1003a0fbc2f744cb8996036401f8e610b0e390c72944cb899600fc73085870b222b7465d8b8d07b61b7c5c58c74899739842c38add007e3a0c37186e11cce17ac26582a914b13a0e56e803f029e32ec73fc90d001139be64c82309cc339fc7208add1d063984737803f029e3a141bb80089d0b2e3c06f8e669cc339fc2208add007e053c0e683051cc2399c5c783bd077611ac02a8bde9d0739fc22084d11c1a2e3a740c3bb0aa539fe56e803f029e28145fe8cb3171a39847294e678bd217b434382ad09b139860e688e300112e3626884d70d0e0ab42f74add807e2e342c38e43029e2b74724c0d9190b2c040134add807e2e342c38e43029e32ec6428009089e2b740134c8581a2002422784d4971b053c01f8c851c8238f45c6814f007e32147208e529c7b110426884d5171e134c71e4b8d829e00fc6428e41088207340e281bf00ca238c5c683db00120ef41dd846b09a6015c02a8a03003a148472485c5024206a47288bde9c931b3c6abc1bf039a3922642ca0517fa01940138c8709a22c0420c8cb50036355a032c1cd162e355a01fc14f00ca164401f8e671cc2394c4868c851cf539f67298e7b921a2bdc2684e67804a07140df8c8714d232cc26c80090546024c1be8e669cdf009c2088cb3889e32ca01fc6cf007e01947378e798b6639ca73bc8c71ceb1bc44604e73918e2304738c6f1118939be01f8e6d91862314705c6ef118d31d62da8dd891c3125c249886e8dbf0fbc1a98388807f23840328591029e0c440c58c7508820e141c38df3007e1b7c34786e109a229a42038af7012200745dc85cf03c606a419a8558807f01942c3814f007d31d6730858718ea00fc37084d114d20fbc1a984071c1539ae6e3823098eb11342278af70a4231d201fc521007d238636788e09ccf06a400e48e191c2019473385b31abd39a644084911145399e4708c729ccb080465c824a91c314844704e61804629a45fe4e5f885a1562470c14f11c2321c26a84d101a229a4664c025064523860328587029e1a5c643803f8d1a1354268803f15ed01960a788e1088239040328df301322bdc2688cc9060a394a664c8e100ca053c6f9809915ee0a8c36a8cc91c03231c689c8c519af)))) (q (q (ReplayFast.packedGroup 6 0x642c88d6719c2248c6394ecf8a3e3aa2491c52112452bde34184d09537009c0978af694b7025401f897715360e34702824314b616fc6598ce10406095470f8009193a192c749802702fa0ac41658d5e9d53009c57b8b05037a19ba09ac027026a2bda52dca9b071e006c04a8ce11c0a0e3401f8ea90b86296c7678203023e03cc15882cb18e53b3e04a803f12ee33846598a9b071e3aa41c68e0514b6346c00c82031d9e2f9c1658e0d0562017428f8233068619bc0e386529d9f296c6394ea9812a2a6c6708e0514b6376270fc0970a46135a54dc095007e164454d85b315c6338412a8d5e95ef387c0134a9b812a00fc4bb8ce115ee16442da838900322a6c6598d6718e53a8e43b849711312a6e2da8a9a9acf080c1658cbe95ef0254670803f12ee32cc51e85cf15622bdc6394d1b993a002268cc5e91d82194257bc095007e25dc6598a3d15370e241fa8a5b8a42154a51ec5910706326458e8a43012601724bbc20307de281464c85910562290c58e80990c9a05dc57b40959cf2296c04a43b19536207a04ac095076212c45d28e791bae110476885bf083f2e3c7574151917a215c46d88d5101220940a8883e87633b4c04a8e79071a17142df83bd071e006c00c8a051c0a27844bb83610b3a3aa41d8841f1c1a147c4e188c71a3228f434086ad04a2346c448883d1d46359c4504d1b9a2e346c378884d111a2274161878c9a33192c68c88c49d53025473c838d0b7e3b3a51eca3d0bd235742f7844f1d513b4e04a8e79071a16fc1c78019140a38144f089771abe2f262e283bd050e26a470686830d0a3abc26c8bc900062be273cce791be239e404a85b913e21b3a768c9771ce53b3e4bb8d5e9d9b11047578df314d2008c2694329885a008c2058328947b3b0461a8a3c9cf3025473c8977807e095404a41518c0605423d1c8b30ffe218c3d1881a81eb080413e89770d1a03d43de48d390c60bcc41a42558d1e304a04ac09509e2025412a88d31bb213b42da89f09c6b0e7c24248d3812a265412a8591007e1674276852113e238d41dd85bd0b6a230c1fd84f3003a13b429084dd06c2156c37486eb0d061a1434b88d301ca06c4587869f0f9a25847658dc7046208ac269834309b606a42f28eba9d9732144cc40958d9e0252764c025026d3b1628f85529d7f210c17a8858812b02547364eb7882a0e7a1d8c44707760ec41de851d0aaa12140738d0d09a9397e01c800896a72d4c42b4e3b8d062dca5aacb55112538762a483489b3b148c26b80c70ab130d61f08c349a7b07640d4492187c2387220fc523083d0a76517889882eb009c75f8008812b00fc0ba8537124202520d8c1b1113e125444741b18942126c441416f853a0a6c0d8816e983b1ae475b4095807e05d429b82551a7a367401080230b22161c60e84d507de031c04a8ead0012179476286851c7616f472f4ec582ea14dc01f86e89b3b14dc010802314d213443418d9c9a7b14dc011803f0dd21a0c60e84d507de29a431e8eac82eb09542c3803f1d8a11041c383850a42280c2688ec9069e23ac21680911a7a026a048c027012205d400e434f8a420d3c2684ec98a420d3c763c63d0dd52b560578ad49d8b00fc29089210a42134470686de9d7f1a2c3418135049d2af605c8abc869f29a475d85350dd5095652d834f04aa1a1c220844f13c20e3c1c68e05140a006400d83bd0bd217bc6ae8ea99d7e148c7544ec3850a08ba75fc09b02fe106426b425584aa3afc6ec4ec18bd2071c2f74ebf9bae148470c84d109aa0ef41dd8a050aaa031c71e4999914222444cc882282eb19240ba85ea9d7b0254004434f84aa0d3c220844f13c20e3c1c68e05140a00641de8ea91d7314846ec434f84aa0d3c6ec4ea5822a08aa5e2c43117b10d3e6eb8bc5069e3ae25e2c9e1140a2f12148c2911be63a942354ebb882629a275cc2911be611ac29b84d285ef210417b88269d6f0b0c14e4eb580620022759c57502fe17aa0bcc57502f217ba756c08d012a3ab400e4eb1803a015602a80089d5f134475284d89d5b2d0c0044d1794ea345a755c68b0d0631bc1274ea989ae026c06385549d4f0bf4416425584aa296e52d86ce9d4b034c269425584aa39b246fc6ef1185094e46f825310153a8e42a82fd10793a8626b8555018e0ca274cc84b05ea218270ccb8f07160fec2684e15909e0bd44324255807e0954709c6831825296e27b89e084ab09541de83bb14b5382632281e10cdd296e2908dd70aa50a462688e3d004629a212acb8f071617341fa83fb1c123074013864503be19ba032c2f310c100fe1b0859d05e200fc1fd80650522296c226835306aa386463a8e990b220de41bf85b30b76297c7098e971c2a009c1958abb15c6147c26d82ab0d1a1a4446388c10de2224443f8807107a2284411825509221eec035841c8c6f230431b88be9c2b0c1470a82d91abd3a6601f84ed1d313a7e143822c9d33019452d8e19089a31d41aa835106a60a4401f83fb072238142df8e131d2e192c63f8d5f060a009c749c51f0835384e2268ea10d1e3a7a52dc03f07f60a4470985870b22296a709c03f1baf0fec276838e9ab3080c6ac4d578b6616fc1c5429180ca00fc6ab8c650522355c1bf83790b2201942268e1918ea0d541a9803f06c2375c7098dd89c2b07140df81a89c2713cc226800509ba) (q (ReplayFast.packedGroup 6 0x73a1c6c1c307190df602d84f10d4508de16c891c82ef13b402d41519d2a236202dc05b089a0d4c367815109a105ce258855682a31b5401f825502e605dc02d835306aa025436a803f046e25dc1a9844d06c2167428e837d1c0a0ec41de85c51abe15740738bc9138605421d8c0210871054657f81510762345c54d437d92ee00941a9844d000a0de41be842d1abe2be426c4b73850e08aa57ccaf9052202ac353855c846f25dc012837706f610b401084b1046e1572574c69317a925de28f8523004d0776101868c82e7016c1a9844d09b2024c5b981770a1e1b54002803f04aa147c28e80271abe05cc58681210516077446383450576206c5748c111ce2304a090cd5f12ee001c5868121049a0dd42e54c13911a22745148838961b080c165828714c12a6e37888cd1122201c45088bb1c9e208a530c2b103760d1252fc8791002226c40e888b086212545cf49778b220df4126cd9b049a00720b9c00509620dec2358a9b02e600723e1c1e106910a4656a8af882ef1b3c02d835306aa148c28f80271d821b542df85b3089a05dc14884398f861362148c5b3089a12c41484237889a001423580b309a62c3466a80e882ef016c1a983550a46147c0138ec10a3a00fc36a82550b8216fc2d9844d000e00141b0859d09b2024c4bb854702ee0e4400d811f1c0215245c0850f03c22b8c3378ae90c6a33fc4638a611c4e231471587eb0db6297c459843911121e944e78237092a127c4384237846e22625a0c875093e221a52fce27116610e43d2872f111210c444c417782ee00141bd846b153603a24bbc353089a136404985230a3e009c12a85b306aa297c702855d0d421a3446382a5118a25dc66b4237968208dc41a4a9b9b36335434282b094bf17041aa800709620dec52f855d003a04e4334865d15a51b5602d8353089a134402d8353089a001436a8a9b09b22dcc62d86d695373ae436a805b06a61134002803f09b22dcc57c8c5b0a4202ac4bb8c7280cb019442549778a3e0d240f080268dab016c1a9844d09b2024c351897718fa171c1ba86d4951b204c08387f692ef0df436acd950da91a8e2908e6c871b06f40d4434f99320ac2177cd59056109360b98d3c8487097413087f282ef06ec0b981c7049a007204ac44d16e630d4760802680b700fc04a8243069e1b3c02d890d09a21a8c38f82ef1c1a39ec5348b8f041e05dc012859112ed0bbe04a83ef1aae00fc6af8009059a296a02dc34f007e09543678e73012a090c1a781df0d9e0bbc59c8cb309b2024c2d985bf00b60e32177c03f012a2a341778a9b0b9d2ad625887b892ef161c2dd89769567161c3464a5d8d1e2a1a51ec8371452226a4bbca5f1c51016e02d84cf896211aa177c03f012a2a342e78977007e0254546824303be0fbc2678a5d140a2e3c6cd83bd08d6324405c82ef0d1925de01f8095151a0d3c12181df0b0e16e451e86df19220fbc26782b914b2366c0bd86a105de02e45e544cd855e17ba1a7c243012a00fc1a7897715662ad46e184cd059a385a55ac6cf1d712ace36b8dd91566304c37584d10d0a17941584977869e090c04a803f156a326c26a8dc3099a0a9c166897718e5326e01f8095069e2ad45468c9b0b9e0fbc5028bf11b3614846394c9b807e0254121834f156a161c3678521147a31cc1f78d9a956b296c73f8ab394b6173c52d8a9b899e32441594a8d993a133c1134a5d8d12133c52e4a5b841e2aca51ec4d9054e17ba113c20f044d25de31e8c8f0dd90d3e367834f1cd9249620584190cdd1a8e26884d507de024c00e434f848600fc1a745cf99660022266c243012a370c16c86d484870254220844f0b9e281468d8242874307c441c8ba30fdd090e351844f0b9e11041d0838d0b7e00243258243140a38143458095007e387c749802702fa0ae42668e0c8d470e8401f82548b9f11041d0844f012a16e436f8d1b0d9e0e842d9803f1b8239cc2d985910d161a0c34386e911de14d4582864e87431b3c04a83a10b9e11041c7801b03be0e342e18125077a28147028dc11c3e1a2c3438ec51d51173e01f8e131bb10e862278009012a164435183bd08820ee436f84471c3e1a2c343897708821b7c04a844707421a0c01f85cf1246147c3748e228d47164422786a30012025422086df1c3e0e241fa84470d161a1c49289779d9e2b62492c4410dbe025470f838907ea173c76289238d161a1c54d46a3889e00243458095007e3a0428f8523099a2494013422783060ae20efc095007e080c4bb81df07f611946c28c99156a2c720efc97703be12c45d2805700b200fc2208095044e1a8c5c7838b1c322dcc1fa851f0012080c013817d05620b2c5ef46a384062a32113c2030b0e16441c3868d0d46326a0efc03f12ee02540ef83bd08c6089c1018b8f196633842e68923001204347618c72844f16441c38b1c83bf25dc04a803f088211ac52d80571ace28f45c785cd002238645b9851f0012080c086802702fa04bc0ef82b1044e056251ec44108d6016410183811479359e52d805700b2080c2e38a8d8702326400e82b102ee002252dc0590882080c1c38a3d993200741588a4302e605dc04b8e7c92ef025401f897707f627844f88c991486026451e497794b60ef41c68591012a00fc4bb8cb30406359c3538a8c9acf00fc04a89771966296c1de838d0712) (ReplayFast.packedGroup 6 0x15cc1f1809484e7005c31e868104e635ba3e2c63d0a4210ac372866f0d021f12711c685045929ee29889148f430c4c29b86ea8dc311343d046638d061b8434b8e1b09a9161e3318acd0c1e13cc53d85870156135270dcead055a0c8a671cce3118d012e025836699c7338c46186f511811dfe27b84410da61b3c16b8bf507fa0fcc757870e8e371c6c3bf4e1396de37ca702c1c301ee04f26e2c09900112c9635f8b248f3b1e7c5ea44eb802a1e742754131889a113c0984a1984b228626e0c0b3016a08b26ccc4ef084e154a555caab1119365644e86f1114135ae5008d6794ce1b3a671cce3118d34f610782b699c7338c4614c538cc6314c4d64b3d81b22cf20e2c1c5056534a60f9872e959f0b346cd854f159d348e0f98b509a3707843208d22944f134451384d69a1b13dc5008ccb0d9e26b453380af1be61c3a671ce1b13d2337a670c5471b4d337e37b8862962f2b343208b1699b7366c182834899ab0a1408a8158996b110423347c9996a1f240044cb7908e07cc40a4cb58416336a5e4cd9b1791326e0f482851b8e0d12306c4290c1930d63078c3499230b4c08a8203045529ee2a785530ab202ac53d84b6990b03f466f4c658ae60f8c3cf4c53816a15622c8c2110b2234a40134c3585a607940bd8115035114ce5fa86d28a5f026410885910a5e0ae42998181004d2c4e2ba820f1625304e108859097ab36146e24bc985660ac40498bd48c1b183401f8bc88f4315cc3d04bd582f600725e4c60d07b62eee2778400839f110425781ce971b065c6714b1d89e236c257dc2d10dad2be60638add815603a2569cb6f0e1d2a6e2768c7894c7041c65b4a558942128c4374a438046148c5374a058b1e184c64a43b5891a0ed424349af8162136a4cccc8714aa002248ec2c303e60a62486c58d007d2366251869e8f870b340cd82b08dab08244d746b58a6a246218bc6430cdd0c5618b8315004d0f5e22684d509a2024c1eb801c8b2302644868be30a9d161e2a783c18ab20f042ab454f89de3a5a21cc30109190f761f0863f0bd10ef618287c2839f13b4233417787ba009a09cca43056e07140c341218dde208a04dc2870f79016e2268027012e136a01fc05b09e200fc2a78255024205dc02d83fb02720e441c7844d000a0ef47028a05039e136c279809a824305dc02d83fb02720e442a785c508720e3c2268e05196a28145d381cf007e136c2798097003a39bc325841b0242009a2a7c1770272016c1fd838f089a00141c883bd1c0a28140e784db09e6026c01f805b07f605dc09c838f089a073c2a7899309e6007450284db196a13741b0859d012e39bc71385870b921f9c70b8d9b1112078c4ee83450362094414285911172235c465883b113e208435a81f1178916463c38eca8b0f131401386450dd5153e02d83fb02ee04e41c7844d039e13cc50284db000a0e441de8e050a9e026e04d80c70ab5153e6ec854f00b60fec0bb8139196a2814279801d1cde0e4426e803f06c216742e18c731b36079c0d8834504a2161c13c8e9d1185161e7138587111e201445c889f1042041c53145879d2223622a7c05b07f605dc09c8cb5140a0e3c0e78391077a2e9c6668485089a062e5e784da8273016c278818b007e095409c438d804603246bb428f871a04da09cc05b07f6073c0bb81391cf211341a98379031610e4002803f09b602c404d801d0046031c6af8d770d4e0d1c0cf834a84e70664368418b80b613c40c5424395f62d4a0efc4f30a9a2eec00e418b827239e41a9844d000a073c02d83fb007e136c058809b003a008c01080c70316077c62988f9033206541a48e1683bf04e473c8353039e0d440c58d6b089a136c002805b0162026c063817709ba00fc1b0859d0b6e1ba437586970cba197c2ad848f03be0d2c12888c311322e3444441df9186077c37e8891100e09cc45041df90b6217441482431719062e6ec81391cf20d4c22681cf09b6001402d80b10136031c0bb83fb003a0d440038591007e16740c588e311f2197c0cc834918e5062e26d80b10136031c010802307f600741b0818b0ca6077c63981e7069606a41288dc7118e230c0d8869f0f9a2584377899883bf0fec058801d1a1a12142a58d988273073c01f854f0e3e04e4632805a8273153c09c81cf00b60fec01f858706f216f40ef8e171b3613cc00e8c1513ba0ac414781950689161e2a781390b2205dc0e7805b07f6137401f859d0dbe0e24002844d09b602c44c98587118a3214461454f82723a6c02d41db8d2234820a8c54f069104e60bb81cf00b60fec01f85b30b6e16d40a883890dd2001c34b8c8d098a04e40588097004e007432281db15a505460bb81cf00b60fec2da86df0712001422684db0162007436a8add02a11b562c8858780ba2c720a8c17700b60fec2da86df039e0e2422684db0162161c00e85b709ba00fc1b0859d18e6079c6cd86d5068a333412881b102a2230c37788d991222e3445046d583ce366c1478344869f2c741018197069d1a8e34b86e8898b190c375437d83ce366c0d441cf86fa00fc12a805b07f60df40bb8439007e131465a8391071e17140e744c586fa016c1fd8177087200fc2c385910b762e2c0e7c007098a13c429f84f30a3e150c4bb8d5f003a346432581ce887316cc2df83908763366c15a41cf83b2270c1a481390332))) (q (q (ReplayFast.packedGroup 6 0x16e41da82550dca07343708d030722103437f8863050e39b46e3801d0b1226d46e58035806a0172370c56d0c8e009c1d184f30dc216640898998826302a45a188c5013623043878255183e18a401f8130983f1a3c37281cd0c8e009c1898bc58dfe218a5a1c8c5013639da56cc4ed039e0eec2ac8763018e38f21dac44701521a3c1da4a359c962232511c3ff0c65280e44e8b51111926d608d8de91ae216624d7c68f0e3e1b946648d02934f1104276893b8962119a3e2cdc71b820d1a387c44701521a4404d83b58e3e35b448a83b51a0e249a331cd0114ad17361b68880826302a434782550dca37ac681892f0722103420985cd05121ab40988cc91b8e39b400e8a2703c615341a64131840204c43468a3509a117362e584b51b4d14c625a898688d3006400d83db09de04ac513409b815211a446280a90b7e026c298884d10360b0c0f980a90b6622cc2df887711120db42e087ff113203d6135878c813702a42d988b30b7e21dc444836d0136274446385c10ffe21342ce853101ea20d417e841d909a07e444c849104be01ac20e8c6684e71e5439940f58d2609f407a844f089a09cc67445c786da161c0f7872f0f4a1e1449d8c8508b1161e1b6822d0456011407e89b484e731b4078800881eb09f4577820101ea1a3461785731d69026e04d82731c0109260f982bd147109061b68e20829f001403a409b815217042d985bf0b3a14c40a784691132389c57f884d116622fc4448877118a06441b685f908621244349828117b21c140f781f3008a0924123881b0482026a234c44109da1d8c25881731d2a11aa21ccea71089053e05485bf0a6216cc2ce814f087211a2298c6910956111c4d38483060235a2234cdd30321053e2d985bf09da1d8c50180d1029d10e613980a91cce10e444c86930956111c4d38e39081e35a221cc391015216cc1398e6717860a047138aff0b7e167442688b3117e222443b88c50bf210c4248836d17b21c140f781f3008a3a1440d43d599da250a1c8c023003213bc1ea8a2684e702a434786e50cae00fc38780a90a6210e42d985bf0b3a06467138aff109a22fc5e288c48153338c054819104e613c476c85c70c221b3a0c8c8c303223b9a129c6810dc906460548ce30c7a1b94375869704a611a40c8890d1d95094e67180a90c7a307c37582530b0e0e4401f89af0b990e4631e8c1f0dca1a041ee86eb0b0e10ac3e28e430a9e3a6a129c8c319c614c4054863d183e1b9434083dd0b860e8c2db86970d0a1bac2ce860d0b0e0e442f58e430dc2315469a83231a22386c331812b09ba06645a180090086011456c82531b521e1e24987871445094e128822b04a52b6644886fd10b505de22084f7153102a60548ce302ee316a53dc62509f61b3a0bbcce314f602a60bb846902ee338c775843901521734486870f8e1e13aa0bbcce311863bac21c80a90a622bfc2ce81770b6a389c42687ff1112226441a82610862124c6974177918a338c4618eeb087202a42e6890d0a622bfc37e884d0ffe222444c8877106a218c7518261086207e475481771462197c32e86430cae1f3456c80270f32153c18980e50abe0d240d1859882ef3aa460f87a102ed02a60548eeb0b6e170c6718191888213b42688b8f032239ec27586450cba3a6a275cecb0dd5064627684411d523a4432e86431d3502a645f884d11863bac2db8e270b86338c2988aff0b3a12e477688bb114210e44488e7f107a3abc43f836d086207e43d287850b02115422c8bd90eca064405484ea9ddb3bac2db8e270b86338c2988aff0b3a10e45e2c8b31112226443b88350bf20db40fc8bc49dd73b9c4614ee99bd61e82773c8c11dcb1bec462470f8cba1c3a6b6cd6d122935a62688d6909b5012e029804a9dc7189c08885989dc3046c2cc4edf88260f9a76dc9091135084e003856f0425316e2788ed51bd63b74341844f143e1ba462d8edb1a053b762788a989db7104c26b4cc98046332276cc4f107823b5432386491d2e135c76bc5db0d9d3b562788c1f15313b4e43382bd103d35b66b68d0313253b461ac848c9d9713b450144f397f2176c2798eca9d9f153c26a412b8a9e04ac2684ecb811a135a6b6c4171ad93ace26d83f109a916263448589045502467598091001138361f0879e88d313b43b18e0d0782031c2344ec5839a3792761c285021a08ca71ece3d1c513abe42a8891114220f421881f90e5d11a622084ed0ec612bc26984689d5b00641ff8a269d53191418886ea9d3b0c7460980089d3713542ac8e97818e009a387c4ed0ec61c3c2ac8e95818e134a0bbce9515b21344214842502ed3a562a7861f03ce34a64ce8026923b1ae448e4a0394061c3c06884d2935f15b472185eb18aa16621eec3e107ba26bc475479d87c21e72139c63d0c1609cc372414f829e38f21eecacd07b91b0e3618d289d2707e43cc4e918f4238a2740c26d0f7d39fe448849311411a8e18c86a294f713c453d4e7d92321a5c73dc023004a190c19186ea94f729ec3418a9894f71b9432b86ce82ef05dc1f34531888e14c434a8a7b0d6a1ba432283b5004d10e634b86b5087139e618f86e688731a5c37286e90c8a37921dac53101aa034426d8695076a10e2736c52109e6393e07385589c570c6c58980089a131a5c6844e2988821354269846e84e709cc3d886ce812b) (ReplayFast.packedGroup 6 0x1e943ac8cd9197a231427889e716ae278c4f48a1f116622fc46081a712da283c4d783fd07f20a4443b4cbd91122264218884d118e1afc0f9872f0eb21ccc4b482c31cee32f443b805114522e445c48219170a0db43ff8251155a22ca66cc1f31112218c15e8a0a98db210437988548523147c25a855d1ca20cfc35886ad0b8a1a0c63684d9074a00141484cd599f61aa2667c6a90d621a4c1464be7896a2f9a65ec5bf196932ee45186f1113932d625a8cce992f003c6554161851605846234c25941621824aac9e716ae389a364c3111a0913a61888de689cf0af40f98a0a877316cc1dc8c2512a9087609888c2831f01445c88cf90439042e16186b903e601445f28b89043a1b2427384e90bae063c0b5810a990b014c22b43b38d2a0eca4ccc6bf1331087e0f8821e8d9b1b3455d4a9984262a6263ac6951a0d27de6f889f6939b27344b98db0876712a41d9459181321642637c6971af52eb62588bac98db15246704c5d89ee2b4a530c30514c104e6101813883bf13bc0ef4a4f8862293a366c6cd1b9123ee2f088fa98ab006c6bf4c1d8d2a35d25f0c20317c10f7629a83dc961b0c14586437d80360df21a7c01b069d2fb62328ecc826b082c09a4551893e1542518c49d14612c5e00b8b16975f19247154b5b83c6335256ec62317712b660f98c1c8997132c65d49c18d72270254cc1a717d929ee34b8cd892fb1a444be4243852a090a537c5711dc528d62908ed48f6313dc65a458984f2396223fc47f18dd10f61a98c5c8427069c21e41318136084c3d8858916ae13c40988a1f0d9e2a6454888ed0d0602bc05a86a909ae156425a83e108590f9e2b686110b260f9c2ca4a2d9c4e1e6214ec29d1069289e441885b0fb220b24d7c3f30c59162610983c189e204c450f86cf034e162454883c105d51ec610987b109e2332a3d8c21313d22c742788a1f0d9e2a444d680b5015e15642128a6e87732d6c30d89550d9e15bc3d881a3033e2a041dc867292ab29ec30d89d2872322d443c8a391001084e04d895d144e026c1098391050e252435886810d061a1425a89551b8e13bc26886df07e6164a4aac22b045a046c02e8ece8e23044c64b470f87f6164a1c8c2130136255410988c507222262279c6f111190e4638784f31baa1c3c2798889118e349468b82c30de20e4441c470f89e6026c34782550dca1aac19c82510e1e191c69a470f909a345c681881b081a28b41618b51111113ce44c884d15b2231c68b8889103620d4161839185fa087e02882570e21084e4628a270426280c04d868f04aa1b9467b81cd0722087c19142138426357c4318a2701361a3c355821307220a0c12a82510e1e13cc5d7470f8dfe2142279c3210dca13cc323874e89e73a1c681840d082628d427984dd0e1e348c72b44f38ab22b7426b439181361a3c35484b504aa1b940e689af064615b427985930b2a1b7c1c842138426289a593c56d0c12164c2ca86df16f1084e501809b0d1e09544e888f1151e1aac35a8645096a1d3c191828d01a2084c343844f089a2c9c0044c538ada18242c985950dbe046c0898d5c9263044c49843e78dbe3b041c8cc550bdd087e38f868f01361aac47886430c8a2744545813b043e1a1c345844f089a002408989331c7e03ea10fc0d118ea135426d83f107ce15bc346821f0b2d084e26a84db07e20f9c1c88212944f289c4624c3f8956121c6808d20944f289c34884ab185f026c3544a279166026c6178955144e30bc61f8877118216840c88e770d1e09543728c1b0622191c0134c3f813639dc25a86b10d1e095460d83111d12108c0134c2f944e307e5e288c08fb307e412d87d8975f391c44e4b458d1e357a513c09b144e09444448b4505022fdc143828b12ba345c5a1884b1066225c40c887500d60b0c1d44b439132125444c881b0ffe2d0c43b4b4581362574513888901362d14349827d05062ebc42588471c5e20343f884950aa230144214baf944e2d146df828304fa222474388b31132206c3ff8431092a07cc2a880f510ee0d8425a8c3e968b2134513888904a222cc431883511320bcc0fc843112121ae43b3879914da27444da4a27909a026c5138ad912aa10725a1c4310aa309ac5cf441d8d6212ac25a8011039210720b0c1e902c2058c0788d8302460d340d28ac8883b1ffc44488b3106a21dc46385a905fa0db420e41c983d205840b180f1027a072c0e486710aa20d2a56cc68f04aa1ad469a4a278136218c3798ac5118d280e43189b58de6231a4ccc1f90f321d9c65e405d806602b402e490d85be02ec711470f9006214440f88671da609940f98a028dc320642fa881c872300142278edf09b5026e04d839109e2287c53d86cf0c22263c1e0c0af016a29bc26b84070ab10e4604d839109e2287c3678c53034e162454882eb0c5a02bc05a84d70ab20f841e0842c8b13287c2788b4512da247c1fc8d9d144d0ed65d784548723026c098c4f1143e1b3c5fa83f307f2367475640a993c60a1c5a282e1136e1ec401ac1a51ae200d4115409b815204c404d8329921a269a04dc0a90262026c27684b1134e2b645c7803f07fa0ca47504131918a026c46080a911122d0c347813110360ed444c825505e21b940e683911a06103437f886313ba01ec41a43918c8e009c60d8bc482632d0c054868f118a026c4608131121a)) (q (ReplayFast.packedGroup 6 0x2b6c29086e495b7191c48d4acf8d1e12c42908c2e938f084c0d289c695932e3c2f68b8f195e17c24efc9df0a6a1a3c22086e5082613b426849e78f4621324efc44109da269c2908a6909a11ec65f787b092ef110427b877f0da62fbc634846e929716e44a548e99b9e1ef2423c847108a38bc616882683b3076442d435586aa206235dc91f19651ad60ca818686e70dcc15c452f8a8a1aa2243c8970f7620ca1c8c8a3104a1eec41f437d903e223471b88b71006154443d435986da2f944384355910e0644612430182f6183c2f5421d80322b7a0c8c81903e220ca0c5c893110220944048551117904c633a8390815302a429081310d6a02a429081310a5e1a3c601816190c6231437f88c08153010c348851d095604c405489c30316121c5e740a980861474098852f1abe1a4428e84ab1506062c28e844703b62a0c18084db095633341ac8af9084a156a021c69d0086058410e8131163a206c28f82870152338430681911825058602184b513ce0d5461185bf08560a1c65a851f17ee3a240b0435593ce2b6c739432d896a278c64b4161896a16e435486850d02278c6cc8d9b07120584158809306f21de400e87c317150bbe0f88b20848320a437c8838841f109c5ef41d990ba20a40e4c431185905862cb8b330ef2083a021c69d03b2010c10e8b1d10360cb40c8884c808707644f3804304062b8c1658287045a058418182410022017415b8b8d0b820722120c2cb15c6339c089811b0d0601742a7813909b21b7c5be416180ba23a2021c9e703b2010c183830502c216cc01384250a3e016c20986bb15ae187c315854f01ce310a02dc4250a3e19c40f3833b0a9e1562021c1d913ce016c0b081e10b66010c4d981c71b36336c15880e70d0a18ac56486a880b7076464089e706aa18d4593811d118a25dc02d8027084a104c31f8b8113be195c32f803f1776366c1a4834501ce094400e8a5f05de05944448e2704821ed456785d685df0bbc1be4acf8bf222ca4efc1d919020d544f38b27023a25dc02d80270c7e2e047138413084a231431a86bb15ae17cc567834504a2297c4ef87b50bae0594158868b0d0a13440ef86a893bf2224120c8b313be090443b4a5f94be22d2567cacf067e084c57b86aa964f2dac2d9801103922c9c32984250a3e104c35d89b315ae366c560cabf0c551aee0f3854f0ab213441a18ac086ab07644f3804302c3047435d8888823b1704008816080872dac2d9801103922c9c02184291b3631ac336835503ce1de408e820f841e0ac2635c4291b36187c31586670a9e039c0498abd017d0d562d98a8106aa1652021c6710cd6079c30e862b0a9e366c0738093017e1564521805f1ac631ac28f804283930a2c0e48c469a3b277c4594d158d0a1a040c089b8991b311415c42418f52090445949e783b23204700405b8046016c32943d78a9e0f5a1c4c683191a13521aac3550711076634e81d9043a2c7440d89e7032202a4609c85710a21bc442a49e78d3a087458e89e71ce50766609851f0a4627a468a854309de153c01381d919b534564f489bb1ce53396059834c9687336443146bb968622ca33bc87b0df221621c8c6770d76222c1c8881c982714bc7394ac783e23392317c307060a009a301c54f1b8516462cb81a50b25016e02d80971826089c004405b8042008c02d452f89e2287c56389bb05b6365c1fc891f0ab2387c074421191aa180c45e4099904a349441140618032005c3194043842202640138043038a02e403044ad87fe18ba243c4ad0d22111c241848707360e645ba844700123ad429783050b2133e612b8a3a99eb15c467a41c5838a0ada0f5c6730cd607040f54b75841e2dd20afc12302bd2f3e2238483090e33e41cd8bce8317111c24184870602062a683c28315592f3e5e78d0589b6345426a46e18dc2207a680c833106e17d441c4cf9888e120c243835703152b0634186aa8d9b2b043664cef87c23952676c28119dd314e3478a8a954318745504c3d8032005c3174b9d802e046c499471b8b760a245ce437397c6061a006c00d0e360dca5bec5b316f930a629b8baf863a1ba235ac68f14ba1ad448d80270a6e1c7a563ce490d9d2aae18e8aaa8f8b1f14108809918512aae04b8227004214dc74e805b87c6016a3e2c64903022ebc2b983e30be1183625a85b90d610cb609885230a3e2b1c14385210b6633843588c530a8e151419681e106960734338432d8ca60cb43e24191826202a429081911ce510765558892832302a409885230a3e2b1c290828719c2009c30681910b3a1072563c2870d26270c1008dd3048e151c61e80268c1b07843208d1b069a371c3068ac699c316fc65ec4b508561ac46458caa963b206c098852110c6231c65e88c5163a336637c88c0997b04c429089b491b71ae435f88da82bf058c0af81bd02792df62b68b7c8f8b16cc14389490cd61a1430e87c50c552d5e0f78d1d1a2d09ee18f827a95730a2455c495590660ee65178a370fb108361068076852307e41398a2e843b0874148884d0a42147c29183b912aa23141618e77004e2264444850f03c228a441a828116d60c2c7138d1b0695278e1458d4a877314844f184f1077227a646088c70df2218a1dcc3b91996389a4f1c5211c0126be37988c485230874290851f0a1e222444c884d118e10c40f986bf0e5e) (ReplayFast.packedGroup 6 0x23d21f3c5bb0c2228b41f34bcd83e610d40448067008e2f34017876097e31ce43ca807f08ee03742878d76934312cc4d04beb896a16fc5f54bef8eee14040d386ce97ab14042354bcf96de2f2614386b0886f10dc2b38798927311b41fd8a7281af035c03b847f12712f1e05e850c97770fd41fd8558976b013c22b4bab801e0f2a5bec7eb0db52d6e24a83b896ab32ac0118b1516a7154c2ad860d816e03a21e4c691096a16e42158cbd0c1a00941438c8b1a16105c1e446d78a022e6c63486d6966712d44f14b27842602f42b9859907f60d4c00e81990bdd2c861428c90963b119c36786d307fa25b257fc4b117492be60b4829891d303c43de803111d12bde5aa800d05ed2a962b0883685ef2a94218888284872d4c12182f695cf1d0c22c887f06da22ea552c431154921ae43584df10b52b6e293855294f72a6c4de80231ac504ce0998a7a8a3f147c2118552959f14044ef496392c6358a536c4a714d229b454d4aab9d4a007254dc4a7087e1a445e3893494db129c21f8a6d12c7008c06b89bd12c529b66b1807508d60014284838a94d310fc348846d1bc600c400289351d6e122251ac11b003928c62928d42945b1b4436782d912e525662b4879886bf1a24345835e92af1bc4455491396b6007244ac00d19c510c62198431112923ae6ca88a28f8b0c441a5405b917a2d54449805b1cd21c123d0c6cf07f21572388c40d0832156a301c1130b9b110c22280088a6f16e42598d488a431b446ad86ce8753114405442c784ce0b1c26f8b50871315b45fc85990236044c6ae818587e2007204dc7770d9e02e44c7408d90ba124c42d405b9126173445e400d811a02a4461800d0a42026c012864700b60614372409b8a4200341c4809b0916230431e87a1004d026e006809b075d0e26006809b1dc905de0d081a70691026e29087c512ae1ba401384f1146a3b5c5fe405b87c2191c290892d190e180c26d8c651b89003646183890a42003404d8a9b14d2190c02d86ea801b23ac290800d132605dc013400d801a22fa0efc6fd10c90036006889882172b1c406400d91d6244c29b80270d8e256453e80e5062620d457388eb0a6e20d457b849307121484489809b15561a0c01386c712b229f407283130d022bfc516810b1c4e29b42b3800d0ffe28c443b842b1d3639b42ad854f1266068c0ef400d909a20d40fc813f15b61c443b0881b07ba1ce4028878d16a201ac03e83eb07520032085c4930d3e21340fc84310f4218d407283130a421cbc39887850eb21ed456787ff1b0e28c443b842b1d36156c085854f03be0b7440d4acf83d20d241a582bb050a2b1c40d4a2d871221344758537106a07e457b8431011a1484489809b15561a0c01386c712b229f4072868115fe1f343ad8a2d159e2e742a78e9b0aae10ac25b4acf8d8e2b3a57bc08d11112b9e1288261069607a43ff4adb906a1c44567c81b07ba2b1a555c6c71b560eba29bc537004d2a6e4898a7d8d8e0eba1c4c8eb12260e2429086c714d2190c3758309075d29a64898a438d8e3b9a1c4c389004d174e2e98298943f222c249889a9227244c46249599dd2385a1c4c521063a025c61483890d063aca489c9590f8a23ac290891318b63034013491389e228d44898c7d0c9d244e29087c50dd213c451a841312260a8c50f49598a421f1437484f101a22ff448f8a4291d723ac46149578a4228d43e281cd0dd123ae29088eb0d8e1bec4608ea9075d23ae47588c51182191451a48eb91d6148432a8c5b1dcd23ae290831b0dd21bac3e286451dcd22e64c981cd12291f1634185211db914de34b853714f91e7632285aa89973a3465f4177888e0354068817712ad06161f086810d0638342f884cb00060612388c1e9050a2564388813c832f065c0c346ed8dda21923bfcae7176a20123b1c76311a222dc2d2887a8ec71d8c3ce887c8ec7167c45c46ed90b2283c43042ed868a0d2c6cd8dc7034e02d417645ab8d2e39e229ac87709a71694459440f83de07c4127883484ab1b4c56786ce812321dc2d588c0811b02340488521153505de20784da8123023412a8441012213b429084af0ec605dc26883db1c2e155c072853509a62e9229ac309182a2f22032c065103113ae1098d7c8997008c1f08d0e890f16f46db41cf84de34ea048c08d04aa11040488eb909da12bc2688553084629a40e740919be20242207c40f06ae3412234cdeb01a21bb21eecadb1099024627b877f0d9e1b4c04881a70c5901964198065090d0f1600783c4812311041c083f318ba1362046c441011a148404883dd0a42023412a844108d213b40bb88eb085a385c74d848b8622192437543dd811a1f142458aab004d024631e86eb0dca1a041ee853508d213ac26584ed0ec638647208609012114d61808bd48917191c1f0892d0a690236290825515ee023457c88c2811b110427684d10ec63aa4245809b0119122e75487630612025c24586ea95f314840bb8ee695ef14840bb825515a7230c1d7c3af10c5023657b86431d763a5c74d8e29085219840468313003a0d2416e8ad295ef110427684d109d61bac02d8a6895bf00440ae4ad388822b4c26a41118ae204442ca4adb90360b0c4624acf953a2eaa4efcbf10da522e62d588748f3b168445c4535888214d432383e10f3a136c2b98dc484ab1a3c4ef8acf04aa))))) (q (q (q (ReplayFast.packedGroup 6 0x186c4ff82410d021aac36786d1017a067c19e801d07f60fdc540815303d5090630d85b304812c66412880f102e203440a880b0a260ee24ffc61b0b6619cc4ff86810d52152c36749ff8c3616cc33989ff13a506f60e581bd0cd91c0e3478702954320445078812930735dc00c80b71a4d151e2da8aa08a870ffc0d28acd0c5618c209bcb7b026e202437786f5100e2734401413784ea1fcc5878b7b04a20c3c06b88030df6201c1708b190689035e100830f0d2e091c06b892f0dd6190c67f813701ca03c41a58e3319d2198427f855881af1a5c1878983040207847548b2316e20d1429385490a8e02d42a18e0901ae18ac5558cb897e71e7451b47c583c21f123e1c3ff04261f0a5a5cb4b12e52dee13787ec96970b8c6984b2383c237d251bc69713ba294451b4b198d2e0c3c4ee8a510dce14ac0e0802695cb0ba465e487385c22c8c4a088fd0c3221ca55cc0310b9528de2958026825304a43834a2580d6097c5178a3715e90f0628785130782205a3c4c7890f25285e2558a8e9263001c2b88930939716ec512499985c226b4311866519ca2b9249ec94305ce0ba44c7838992e61b3a09cc1390c22353c4a6893d017a0e224a1c6d10da6189c4b9492f8a563682298c69304fa33dc290853119d2163c2e5491f925e121246fc6810d0a1c6a46ac56d0c122cb20f6c0b3068e0d340df81ec90e702ec143890d15722b923c9c56d0c22253436780bd003a068c5938b8a8f13185c367891f07f62dea350c65d0aba03342a944a9895e12a457b46778046285a1dbc60b076e23121dfc203056d0ede31e88c70c161824320863f004e19dc350415d851a057400883b7077e0d7a359c1f917e62c62350c0cb01b2196c4598cd7060e0d3442686a10d660a1c46f46b38d6617cc1ee86cb09ba310a350c2510fc21d7437788c3050e0a2c40d87bf0ffd19de06580d90426310a2c4c6870bd6104c2f743f38d0e1124223822f8bd617c41f983e482ab112c224800880b709fc4cf40318b8216ec14480311aa612c4459805b12e6141c17380351395016e7138473096202a417b86a10b3a132c247805b02aa1b3c4db86d30be62a745fa8bfb07f21564287888906da15f43d289cf185a20d20aac889106a3934713847305ee171c1708e2708e60bdc46388631332213202dc47305ee21cc663882a806312c435085bb0512123c1008ccd006232e40a68154806311cc2dd84b1199a080411a80a905ee1a842e0859d09960a24247874d04960bc40a68e2d045e2fd402285051a9e389c726805b0c6e304c36d87eb0f1222cc4448b4b0061016e46a88bd119e17d402d415588e602a417b85c109960a247328ae912860454178806312e6353c72681551826231a0aac8c708ee18dc3c940318b8211cc41588810cee080414482e10b1208ac0aa814d068a00c44a14ccd8d421704144867504f714ac296827b004d19d629086a113ba1b943748ec50c8e103454e8bfb0ab2084c33a4cc78996210c36281f905221e64289876711021f6442c8521136e30dc17086758a0a19d265fc6931a0d32f654e86d0996b14ec01346cd9b361b323e1c2b30f8602c400e4cb3896232442358b6100a932be0f88cf8942310cc24f874308aa331c0278049142125d62268974890f060c69e4445888a110c0048687070a121a64bcea3113e126443e4c919ac237424cdc5950b26046c4cd4c3b80b22e5e281846a8c5b25cc2a98d4f0d9e0fe431643c393c215041e14aab834a047a52aca55111e127c43e4847860e0ac239ec263107d00c60188c3a8ceb2a7401a862c8c731cf4070456b850a2c446e38aaa87d7366c1838348836f223c26f88ac81df06dc31c872c814725b41a340018cea0fac14d8299014603bc000870b0e42059c2b5483d907a29d45cb8b1b05ee29d433f87990e2e1e4442382bd18452e5e52781e5168d20f658d82f714ea20cc4168829104e1bcc1338051057a20f410c81e50eb22e5c51e4c6b909a218c3ec883498d31fe443888830aa2225a0cac19503d930c656d897f0a4e140c0398c3098bb12bc5b24c5b8a4e1baa62ac0270a4a2d4a306c60d0aa530de3478a510d9230be013852b186d30a6516898f0a0e0b6c369494b8a6e252a612c56d0c220906367859307f6274a0f2cb95048207944314241972a305415d88f514ea308c3b0896908a202a412088769847282c56388288483127c1b6805108b210cc45341e5982a0aec47a8a7514161d644798215172a12d41208ccb0c1616fc2158973199e07943394241896a099c47a8b950482171466c8cd4848329d410a828d0d5a1a3c348824311320e444848240982b35443694bfd842a0af410b8bfd09ce2a32609c513114d300e33f871713cd2ff6612888686bb17b447f866f06ba10941f24be18d9e17ac2f685050ae60f924aac89710c225544254b5b99921b9c20c86e894c70ff42334a17804a0caa326c46708d60ff432644cb85ae1b4c50b84cb09ef13dc0544a1785ae1b4436983ff0272080c00188b911fa00745f0803318a922e600b80bb06dd132e16b86d10da60ffc09c8203142e066c549801d099602ec079836e8273080c16b86d10da625344c7862701623a3408981388593210c438886f16b620aa10dc5271171064e2d38a62814f086c10b80a703260b225bdc6110ada2dea5a4c96116921e6247aca2d1202) (q (ReplayFast.packedGroup 6 0x54c713824887ef208c403855111750fce07485570ab610a4286435d9aee260c07440b78956052405b85530aae109420186d31abd02de25586910d52052421f8447016e03a42ad842507ee172c077850c816f141c05b855b084a357a11fc39f0812008c5a94149889204b40a484ab0a4e086c48a835d0e9e105c11f435d8a4e30746888cc91c6908fe348823f09090926444824910ed09963548c270d5908d629c86431229074e36088ae82932aa438f8149025a055434586870d2211f429d80270dce1aa43568b0502ae0a320a9c15502fe0fca0a4c44b08921c7c29d853908fe05d209fc6470c92009a09cc81f15422062096c44b0d2229444c984ab0a4e368c3a2891e81df03bc313898f0c4a00044b986d3016a37742ab40ef8d0e10fc22486cf0da214144b981a3171503b609c878880e300042588bad0d590006077826501de04b428d80ef025a03b400085bf1112129c038412d990221340768889027e04b445341478a1e2742096c6c50b0614bc077823506ba00042e0859d02a6226445987ff10c61e8c40d800b020e09ac3af8717057a07cc389867f179a051c0a4856516b2074c09646c383e61cca297c4cf01dd06f63fd8513101103be07680ef1b5e2222077c0ed01de364444440ef81da0d7409f80010b7e054c40d8835111229b40de89ff118e263407740ed86ba00042df85c102a618ec00080ed0b82054c297463b916618ec43b454d8a9a2d2a132c28100020994352c6d117261b3a132c6210cca25b44d1834c81db03b46408265139a03ba132c0ed0d1e1e7413286e912323792132c0ed0f3a24ba124c81b1166218c3ff884d04ca0922077c35d027e00042e0815301de345c28789d11c4e09046014583800216fc43b40ed800216fc43b89cd08a20d7409f80010b7e17040a9818b0d4a20643fe8861114a2d0413286bd1902014407681f30b061d643b0872f12d2389c22b84dd19951a961ae80010b8218ee40d85510ffd160e0f9826717f914be14382e113321b4228dc4ab130d0d7609f835d0a33229c1e0c43311110d761e08bc306b9139e5d3841a87830d7400085bf0782129c4c3807194d22a6c03880730a022e6c36b8d3f1781133e2588986878304fc1c8c2f511310d7600085bf02a604fc17a88991b5e29b217ac435114d06f6077898d000207c40de80ef027e16fc2e0859d02a632045ca8e2704821c9c48588770ffe285444442e59b1619ba14dce2704821e620dec1531165067e0cc819f06b903be00085c101de1a44255815f851a1ab2077c0ef027f343405440ef8002170414685bf02a6057c356868301de28042808d6717a903be17b8c8101de04fc24a888882bf00042df85c102a6123c25882f7190204fe4aa813101de28bc3c8875b13cd04c640587ef105a154441540ef98d22052076c80d108a212c3f88b9f1085019641b884f144a2002000c0ed189603bc07686a90d5601940de89ad16e21b4c1728db10002054c14684ab15ee062c085cc0d177e1e746f2400181da1aa4255815f01da1aac1288b710da60aec6d88065037a182c0a980ef02621aa424789ad05ca31f42f98a5f02160bdc09f8819114a221c425889710ea21840f98bcd17fa1e345a8875906c61dc400086c2827f0bdc146823504a2158409f881110de210c59784e703e6265a09fc2f705ea0a6c2b085a9027e0e4451c8a0710890e4640b893710250bd62b08cb706aa16a45408813101a0f041b681fd03fe15f43d287e5139e1b6c28d8519170e18ec395415f81de03b435582510d5201940de89ad16e21b4c17282bb1b6231f430581531d7e385474c85610956042c17b815f06aa04fc17a8a5310190d563f881f30fd9057e0af829b8fee1fe461087ec82bf04fc17a880d1472211209fc80f0aa2216a085c0a901df254c076c065037a26b45b886d314ce0b946d88c7d0c16054c34184cf0d26345c713868f1c9a1a4402182f7180501960de860b16e231f4032868f1c9a36c46528d1702a6188c3698a6701da389c348804305ee19fc3b78717135a0b9412180b505760d540858391144e03bc24784950aae205442e850f107903be17b8d1718462c62076c68308d612cc23786a50022317c003815e80cb019435484ab0962030e05482f680cb06f44d68b710da60b9463e8ca50a5e090c3058e4d0d521aac1288db11a2e02d415d81530956312c25880c30eb223cc3978849154a0192061ce4d0486345c2f983550216304c33f87270ede242c1c88a270b0603f40618c231015030e398877505320a6c33f876f027e1acc11d8edb024e030c56f86670ab2143c68f80ef0e8e03b2424cd1711e61cbc424806498272d741aa856110ca282c44545838b06299459b452f96e206f44d686d3016a14bc62188f08a5f24bc2978a84977f379c413c92f0dd1042e413810b10892dc60de86230c16054c4f94b5d96ba206206cc6e701b21b92591c31306912a060f98a538aa22112424c5611db50906424884f0d8a22a20f5c81b03e22e120dec6cf0a0a07ac34886930d1e090436786d1017a054c00e8bf512da365c0cc81a3033e090c339866d15ae18d4278842b19f62c6c0de8adf067a1fac36d89ff982622622a5cbbf11490cf63ae89e6837b06f409e8653000e294a0f5c6cf0da202f40f542418d9e1b4405e868103d71aa4282801d033e152c33941538b66) (ReplayFast.packedGroup 6 0x11da48bc6990a5233f2482c3fb1961240e00c842907f62f7a47ec92f0d45237e34884a71351236e29c8cb4917707a445d48cd9ac231e245dc42b1a71125e21a849711c9225613c80d691232a1c49786e4872f0394330842907d501be1cb806f05f5194e3368ad70ca521fe45985f9117d21ce27f8a7283f707ec4ac486b9b8e0d1c1a280e703ce007242bc92f0dd521560fc82610a49033e42a80cf0005215672f80cf00092126341893a9087039459141138b2a266c08d81130c2520f606a8076904f2bbc00447c98d2619a436647c78b661aa23d1c4b10d611e762b780088f27112c6dd8d4e8e8f10944de460b8a0212c43418b1c83cb182c0f282418f920902305c855089e00343e341e58c161e7442b86171aa620343a388530d9e14142808793108a079442547478f3a215c5ca819f0e8d1e765ca879d1081182e5ca88410c16185c3ce88568c2f1a5c3d1460b908218644b9860b10a2185c47686f90e02215c429868f0d9a30544138b5b0dc602d42ab8559096a10b2413c00d0f8e21540cf88511aa6203442088270c22212c41e87a30e02214c03881e5108920f642888410d1e1c044294827982a003436783890a0e06645f08d6f0d0237820cfc00d0c1618f4665850712e614140cf8c14902f02e447647f183d210ac2e189a50ce6182c30d8623135a27cc3f2ce4f01ce106459e892706911f8648b8af28c07180c58347cf89ba1b3a085c69702151f260068e4c8f4719a468488268f3b0cbc6368d4d0df20004428478981120bee0fc870b0e0e1cb417d8af88eeb1734346447f800211fa01cc00d00710206027808083ab27ac0ea447388e60a723b8c5cd196511a606984688c271734309434386862252095c52302550d6e102835a8887140463c409b8a02026a021c00d008502762218b6080af0034453400980ae0022047c08f001101060208008806f00dc00440338066002201ec03d001100a60148008800b001404e40038006027203ac00300e901de001807683ab1ffc43b88c103aa218a3b0c86b10bd1d2e38088628e8f210438088508e8b09c4372472b8e02223236bc88d0e02216a364cd09146d1aee6498a588c2b02d405584868c13185430886091ce51ace26f878e8d4f1a3c36486e50dd2191c53f46699a120c846174615986e184430481608c27140c659423398d622620cec19d046614ee34786cd063a0c6c6174233833a2fe43098609046616e42c78a050d4e3a3428d80b5016608c21adc11301f508ce3598669050e08cc2b6819d0d1e1a3438d853b0c2a2fe430986110c1217cc50b8a8f16b612c4216893106b61b341a686ba8d9b1a3c38f86e70c9224ba35dc68f050e2d6c6aa8863118a17c432486e30d76009c07e80e31d1a156235dc7c7109a27ac15f86cb0fc21d2c3b48877113223043ec81d50fdd1ace0ce84b5151d19a6562819c8c1b1f3c5758008846709f45028cf683db12641dc419d8c2218246af86131b8e0a1c0ce861517f218244a485bb0b1e07b4119434d9bfe22220cec68517f2184c30886090c1a32543428dc111be357c6e3834d033a0d1a306c6110c120a1c6af45838d321f2229dc611001a182402f8dd8889f236c576885480bf18542a7805f0006113c65980a880bf2fe402f80a900b22bfa02fc05f088202a202fc0a915fe2fe405986150a9e2484309860900be2dfc2588dda8a5f089c06f892c8a4b169c69b41bf936e0ffc368419d837e067228dc5570aba14ac21644f7971e1f0462f85e888ff21cc6dc447d88960b644808b3088971b4c28588fc889307c40838b4e87ef0c241a3438d92ca2f921a1c5cb01520b6c314800d1abe12c44d3828b007e1ac2182c9a709da384a16dc0a9047e29aa124c0b9034608a4175415382a600345c08e4d047f13dc05486d31b2e1aec4bb41d395fa074c466418b8d1e01c20bac9bb15760c241ff86cc82a7229c0a4c6c1117d04be18d892e824f364c549862718fd00e610483190d461b9c20c8deb0c9e31bc0e38bdd05720b6c01c809c824b1bfc46240ef8c762222064c149087e111c225844902aa1a2c2178691095603bc4ae89c30d5a0944145823f000216cc458818b02ea09241cf80c90a52009c0978d17024e03f4092801b07ca2c5c713867f0e2e213449f881a824f345c01381550d1610bc3438b0502a6389c398867f109a1dd438b87df05fa1acc093881b01f6059448e40c980022574255843f088e112c24287450192155c2ad84290cd22f1c4814249887e111c22580230a4a109403a84850ab6154c20b834301ce14341ff866e847f03bc25586910d5a0a2c4ae823f13f6172a11fc1491ce505d644883f710fd04be0be83050572360415840ef8d22262c11f85250a52009c25581550d161a1c34880ef0b761704097847d0d5a055c07d892302fe05c44b9825481df08fc2928529004e11fc255843f0896112434880ef0b6609940ba8315039a0922077c4ab0b9603bc23e423f89561a44039815f12ba01cc255844b0892170411f8485071a01d223ec1491abd0fce1ae82718e221034306413586ba032c6bb4081810213844828736816f02dc13582670fe502de40782710fd901ce25584490d221ab4141823f090a01cc05b835d000210fc25586910d5a0a0c3548449047e121403980b706ba16cc013844702aa1a2c34383f3002e049458281350493))) (q (q (ReplayFast.packedGroup 6 0x1d9c1dc81470535036602480c5130e20d4347812f009203144d48987151e312c06c8c1f109a00340fc88a7113231ac46284350ece354c14d41ed8a820eec238846704421a1c0afc0fb0b9903be21a8cac81b31a3c09783b2818b1a3c0628c0911310316062886301b221dc1488835001a229c0248a8f0d1e04bc426843501de170417d850f03d903be148868f018a01240af40c5801a229c06280d9052220d440d8049151e167434786ad11660a2c2e587ff000203bc46286cd18b621fc713889905ea112217dc6eb199204d206cc68f00921ab4491829111de03646f0802706220a3210fc1531246012454785bf0d1e1ab4128859d109a22cc006881b043e1f9c71384350e5e1e942bf81070ffd0afe15f8e5b1045087e10f87fa857f230445f88c512be1ffa097c6e7025e1b92148c68f04d7378406c85ab004d087e45788ab12be22a20c7c0e5004d03be1888313004e24bc02484251d123512076c68f06321a8c37389930a5a24bc29581c704d503160a986c50a76079205bc4cb00921a3c4d4898716b61484000892f0dca18b430c864e809312ac024889880f725ac361404980f6213406286d9095612c457b84b5091e1a3c024830f0f920c7c49780ed000202dc65f82830d5619d412a888909ba03bc40d8e27117e230445985f50e0903be42c881103e60af41338b50816f003425884b500f6213402480c501da00042988889061e02dc36c84ab15ee229c43180ef103607cc15e8b5106c61f3a076c0c500920c7c1908027125e0c3c347891902c1012603d80c505e212ac347829100921d9c41a80ed12e231aa076c7ff109a07e412f8c66809320d43b98291095601ec42680c505e21b642588af7096a123c347800d03f221dc45388890d8a1e6407688bf086e15a402487ff139625c440d8863057a087a024c06b001a229c36281f90016097c484876d0e721e5403f807d18821014052805100920bec40d8707127a1cfc46282bf01c103b625884ab00f621340fc86d915ee003445386c50f32157c14880c50c1230dc7218863125e2744460818f01da04920c7c609096222243ad896100f612d434789cb0b760f9c1ee818f10350a4645984ab00f612c425a848f0a7e000442686d915ee003443b88a7111220d41a686c506da07e41da82911c4e1e444e8850f08e514fe255807b109a031417886d909622bdc25a848f0d1e00344608877114e222441a85a10d8a0db403581f905221d9c3c88c6b0f7608ec239881b04be143c4a487ff0d4e00c471387e717b10a464448961053637b45c884dd069a353c40d407b818a1a3c18d831d125e009c3728643118214ec29f8e270522031418e831b004e1a3c49786e5081a0c6417886d9095612c457b84b5091e24ec45988c5099628b42f9881b11121c1403d882a8e0b0db42d080510e0914fe1488c2911890a46062831d0636009c347892f0dca190c46080c506122f12062c4ab096212d4247868f0d9a24ec06286e712621c7c6f5892f0a5614fc0e581c704d605342658b0d02c1053636c8af70e3e143c239879112c222240a6881b118a364c3698b9111660aec1b68a291055053636c8af7029909ae1048c8d18dd0536363800d1182206c444834d17ca1e144e784730dfe33b443140c592761b340a984ab096212d4247800d109a0a4436380c5029a0e5440d887711120d341ee826b12b232fc3ff414d909a00340a683948e9b0b1c4534395914e206c163cbd11111053668b86d915ee1a3c006825102521ffc556829b0f223004239412984d6097c40540c585220b1c42686cd02a61b6425584b115ee12d400680c50f2225843ee88bf0bee21dc09485691905031636688bf091e12c436c84ab15ee24ec0a68835058e0a442fb80c50fba258436c84ab09622bdc42686cd02a612d400681f90f3215a443b81298d8e229c444834d06d20b1436540c58d9a22fc3b3875f0e6e123c25886d909562bdc49d814d05221a3c00686c7109a22241a6883508e631ac0fc806b152e25241ca859d0ba622cc4e587ff0016097c03e8909047a06d40248129018905365748cf704fa08043a68063197211dc0a680f10a1e2cec375475f896a21da1b4c4df14210a461638655109a24ec36686d9095612c457b84b5091e00344628877114e2224477871f0a1e24bc29f81cb0da61b3c15d85f3052220d4574881b00a21eac1b188b30b42318a1b1c81b03e612c444484b510ee27ec4c78cbf10c602dc04f87ff14161e345e6875f06c60da23d5c81b03e612c444484b510ee22fc713856713f6263c65f8863016e027c3ff8a0b0f1a2f343af836986d21c4c5b181d48523054c1488a291c4e24f440d42c7858e23022e9c36d0bf237b43d58af2858f1b3445f884d127612d4258848f0d1e003445382c71036314c2e981ef03f220d467b827d15d21d344748ce88ba71a3c24784ab096212d449d884d001a229c163881b00020d344448877118a1b340a986d915ee255443182bf12b216cc67b8c6b11a61d9c3ee87730f32174c3654959916621fc1b68d2b0d9525562588889001a229c25a8877000223140a9868f1292339c2ce8e27116621fc5ed42c791120004462821503e62f44163826b10c61ffc4b8811c858f2314163888891d316cc474493b89562262498ca5d125e1c7a491c4b50b8a2a3a48fce070e3d01a621a851500d2) (ReplayFast.packedGroup 6 0x1a2410380e986fe1662064ca930236142c4c784650b3229bc3ce40c58d2a2454373831b11b502de4978baf004d01ce21f84ab0d2201cc0ed84890a5202dc0368d6310e502de34884ab1cc6256a039c69109561ab44ad80811d0601ca040c43f09562ea2039ca7b095629a4255869112b6394c356406d887e12ac34881db091214a46b1814f071611b2033c0b90569012600f8d5e808314046af401f80821a3c02486ad001a2944039892f00ce0c6c38181c7003e039c19f82b100960ad200fc04100e624bc033870303820c6c024834919b60aec16682cf1bee012434780411352007c3e389c3151e16ec29385b9118227ec61b88c50a56054c3568251001a01b426e834d0ee233ac2384073986e1a3c024801f0d5a1f1c372871f1a060ce438840678092007c02089c30d1e26a461b815313f61ab41288a8f0b7616e43e3800d0a1e149c497852b118a230418886e70382019c03980dd113221dc3ff883505ea002c24c806b176628ba039c00d0692157415d84dd00db226443b88bf0ffe20d417a85f7001612640358bf10fc61b2a033c42d0a9237f41a44041803e012454785b90d1e1f1c020853b0d9a1f24304856d1992390c49781348083007c0248a8f0b721a3c3e380410a4e019c03682fb1bd60fca036c527003e012454785b90d1e1ab43e3827d00e6245c0ed835d08122d4a033c04901da3072020c68f0092007c3e388991182218c0208a13127a0492020c01f00922a3c2dd87ff10c61a3c3e388c10b7221dc00688a70d5a094413e80ed10362134020874903aa040c07f806703160492033c2bd03e61264005843511122f3407a80811bbd0106076884d0092007c34786ad04fa206c15e81f3151e16ec3ff87c711821d6c37f8b89118a062c444402f803a35842a983f508cd007e017868f00921ab41448a8f130e26a400f80c9018a172c32286430cba24bc013855b019624c40a38834805f03140248a8f005e1c7c0e680410c861974730802680831a3c02486ad151e007c06285cb051604d40118270805f1a3c02486ad151e007c06480c50a1e14b449786e30c9219140e581c70b960a0c145807900ce01b440d868f00921ab4547801f0b960a2c1418e2702a6167406488b301d22224020884d020200bc05b410186da21c424a814c81d31a3c02486ad151e007c2e581571c4e054c2ce88b303161f9c05b836108ce1a1c345815e816f103c5ec406d801a10bc17b846b08ce34fc6fb851a80cf007c062892f0c8a14b434780490d5a2a3c2e5828305161b8c2878161018a19240a981c70c8a007c06488b3001a1b1c0c5850712e60884020884d05b208dc158804b800a324a020c8891c4e0a5468b88c10e4e242c376881b057a0b245078a3c803f007c40d804b0d1e01243568041018a02dc49786491c4e054c322852b0a5a03244c38c8b183e0884462818b0a422b9407480670da625cc0368c9f09d607bc044c799010b1d9c119406797ea084c3d0404b8d1e01243568041018a02dc49781c70dc614ac29680c9001a019c0258c8b04060ac415c8c9905aa100c00284270aba01b61d283c280cf007c02080c5016e24bc0e381cb0dc6206c34780490d5a2a3c10182b105a6089416a8d6103da2f7a00fc0c9001a0e4400f40538a02095200fc01f042a1a3c02486ad04a2248c02080c5016e24bc32481530c8a22cc029884d03e60afc12a8501020e389c39788890eb228ea029c21500971a3c02486ad12460104076828c805f17cc51687e6803f012c3da879b116608540248a8f0b3a248c02080c5016e24bc3248e2702a619140d5850f019218d400687f30ff21fec4008803086a1bfc650892b0bea201c1e883d3079e019c14a80ed03161fbc0f887270e662d340f88435042a0404084816d151a1d4c392870d003e014c042806d005d019e426825509ba2822025c8b3042a1a3c02486ad04a22a3c2ce8923018a02dc49786491c4e054c32280c9001a019c08387f90ff610d4025873101da0d52033c75d0f5215fc2f987e7145a1b445d0884c80971ea439883a103e220da020c04913c61a3c4d480c5016e24bc3248e2702a6072c37180c91166003454786ad0b3a094402086c702ea062c110884d16ae1cbc44487591132206c59f804b0be61a92025c72712161ccc5ec857f0096041c1b387fb0112019c01740418192031405b892f00921a3c35689e3135219240a981c70382072c32286e30a5a003436c87e70c5201045ab821f1131010671380410d1607bc6498d59025e00640738cda825f0014668824d056a109c1ba82bb067e157423684dd15ee1cbc3ed86cb1189010615882b9059e00140018041143902de06280490d1e02dc35386ad18961ba474484231a0502de062871f039a012434786ad1896248c09780b705221f24146429180921a3c6818deb0e8904be3478c4b02c104b60e684c88193012429380c9025e008c1cd842314ae04b45a9412f8192149c50b812f12fa1c7c096891b0e9e0eca097ca170092031406c812f0436009a097cdeb01aa1b32064c049018a285c06c868f0d5a149c2e58289019230fa06cc5270c8a190c32e80270ab6032c4c940c58d1e302406c8049018a261c41a40d981b2031434780490d5a0a2454789a9025e051a110c00d05ee062c4508435115d051e42681f9001a172c45388771132218c21a87d90932)) (q (ReplayFast.packedGroup 6 0x24bc188823903c219c42ce82530aba0d240bb87c5091e37f400e8251157a1a7c3e589cf08de163414d8d090539094e68d80e70c56389a11cc92f06220fe433385450a9205dc00e8abd1b5a11aa0efc027084a156463c832304de393c19d82190c5619c4022846f171e0ff427341b3805a230a071c527094a10fc63c8adb14ae1d1c233408189ba003431e86430c8a196449780270ab2038c315829a805700b4461802b0c86191401386fd01020c4c43140818102264c0d940818056190c322802701021744006875b05861b1c0f98215052a0a6c1d780e502de03f4532825104da0d2c0f48b7a82df1914497816e836700341c841af821210d442e4109915a1bf442f40ff8dfa227a015c08114ee226401688c3001a0bd4015406f9ac21562015c6b903e629dc09784370ba200343b9875b05861e642af85691c4e20d412c893f043203f42ca859d0b6a3a8c43b869f0f96273c015850f0dd60bc44e088a70a2a14443c4402b88ea00ac037847681d71b9c69986e48103003401682c303e60204075863d14ee03fc456889f10d210d4084812f8d2e09aa084c02d0ee61ae40f9883b0f320bcc2af8db5123903fe31e8a770d721dcc07f83cd001a1dec36386fd10be217421a87990abe17ac0b2829905e21b9c37588570d06143c29581bb098210f472e84dd08ce1d82075c1df11950206006802d0ee61d6c3ee86b9058607cc14a8081025e21fc45488b5035e1b2c49f84e309ca042439080eb053504be006802d0ee61ae416181f3042a18f407f81b30dce264c7638857025e1a0c2958e0904a210f421585410a8a119c64b839483670bc4188891d125e059464786e4825f18f476388571a361f12040c02d0eb60b0c10a808101fa299409781af84de232a040c08106260c44013892f133a109432181e7067619ac2ac855b1ac216d40d782530b3106be4ca86df06a2106a040c6c701023aa4375816f8c86009c0b781af026a16520d7c0e51776003432f865d108615642ad8461178d05be2cc81358d021ba2040c6d90eb61ae416181f30a4e14ac49786451c1207842a085450a920d2c1288219008a04d42cc84710abe020209ac00d0ee61ae416181f3087a03fc45f412f8ada18f42f58779025316dc65340eb897610ec0758ad881ff17b42f481650d02290414c4087896202a2040caf70f3100b609a8e750de6218c04384b10ee61d6c35c82c303e608545e18c47020224fc10c80fd008a2e943ff87bf0142229404087df153e0bf4016891c814312c42d987c70d021a0c5cb893281032cd445988d5117d00b63ad8bc30962311c0808219005a028407f804501fa1f745b1870b07d2138c3a886cb0be617fc5db81af036608e43b487eb0db612fc3cc855f165a12c45d28bc30a962574541808100d9040610a812904ae1fba043c0a90eb60b0c0f9808702022214452812f171220c465f87fa8203021c44486f30db21d6c4b084df08661bc4592855f02de04040978be51072301c65d416f858610cc26f81f302de21843ad8215158e20cc1408c49023a2e243fe416f8fba0b0c35c86cb0be61d6c4b085b30b2616541b080fd08aa299424782510d61021e3ee86b905861b1c44488a7069a146436585f90c0a181c3b9875b0d720b0c0f98b2517ae158c2bd808702de0b0438e42e78036005c28642d3840232a2164ccd108d90afe5758008857b15940fe872e8523001c2ba819c843f008c6af41d990ba087c0ec428d8a9620cc0e4889683db23ac28986f1115d008e01188c7050e12d460589c3135202a423f82f703da1074475884d051a144c4ab88ae851b231c4758e71092a0952141c88d115620e4359889c8047008c739427190ce20e43ec889c84ab200c41c8a251139008e2dc89fb00450936649868c84870dfc35d4237894e237c53442218e1603d20f6c4b513521a145718b0d05962e3474f83bf108e0174638802709da147a0e5c0d100050716101860d030623fc243419d8bd617bc20983e4808307145a14023838a12d400f8023084e010435486810d261a440f68a2d0a42072c4e986cf0da2213412188c119f625cc28386bf033a066419e88ff11321fac31a86f90db6087e289885e83971ec4054419d803e1a440a381ca8083008c21384b5038a007c0208ccf0a66357a020c213001e008c21184b5038a1aa466786810d0a1a440ce83c7074a01042c88609128612b2020c0070426007c45c8aab0462010464f419d8d0a084c213801f0442087c325819d182a0e3c4e38a228443084c003837906ee22e45558c9f0461087e10f818b127a278210fc423084e087c4a58609015230f4286421f8d0218a45118dd707ca1e7a011c4b5001e076c5a9802303a9072e0a989ff039507b60e2804883b712d458a81d5896a1aa43488caa8397090c19e8b7c838b10ac2df84b5001e2fac1e58351120607141c7895b16a907162df84b50f8e0f2466741c1815222c20d5c5010c1621244ef82548317140442487770a420ff45fa415f893e057a0bac009045905b621f84a714e62414236415f80a2318a0abcbb31871053e21a825703e232b20a6c4b11351051e31b8135803e231a097c2c3158d049609281c509aa13642088026824b025c487410384ee128c005894e82031b1c02440f58a22145439640c995260b9c06440ed8ae21e72064c50b1526263c08d80c90462) (ReplayFast.packedGroup 6 0x55e51a8e328257129461840ed80b203b4770801c822709242cc41118b6a2da2084c6cf0da214244b641018aea17ba050c10d0365027624d889880bf0c3c375403f86120b02011c03f170a1a3c46386910d26017c17b809d014200045ca89fb02a6040459980230222042444441118142000402f809d02022ccc347802303d5042671387330cfe206c3ca8717051a32bc08387f9037a0722080c09d014227ec5ca8e2702a61a4401f805f05ee2e1434788c70d261a1408084dd12e60b8c36881a50472206c0f8873312d21e54444828d06b2014422d4101813a02844fd8b951c4e00040a381530d2200fc02f82f7170a1a3c4638693137626dc4268d1705fa27fc68f40a181421a3c01f805f170a231c3488899114e22241a6878f1035028604e8691007e017c17b8b850d1e231c3498685020202840848111092a11cc3c88961114e23143ff8743144a011442682cb1d3d0446348889882131a3c01f869113fe231a050c1010d1e017c04e80a10d2200fc17b88c70d261a14340871b113227fc43b834d116612441b68a2b0f0a273c239410180be2222050c2871666312410f409d8d2200fc02f82f7170a1a3c463889913fe22244318495149e0ee40f5884d099626ba02fc10100be02742d987a304a214dc347803f000212c45c288c70d221a144628899114e27fc43b843503d6335c62387ff00d612640058c3902ae28943cb80dd109a1cec3b7833d1b3601f4484804505e233c40504101813a017c25886830d0230ec1d7409d80be000434788c7118a335c02f809d02021ffc5c2825f0d222264035803f114e12c434788c70d0a2f2408485bf1d3e21dc022849900162ec461c410989621a0c61d805f007e1a3c3488dc705ba0cf401780ff01ca0d04492853c8203170414487a2813b027428184ff1ac2017c000868f007e22c42588b85118e1a4434188c5113222cc45389ff03d6206c379843500d6095c4318c4703ce003c3ff8101020e21dc24c800b187228940ab8b670f22213406e80450f320fac2368e271b1637ba080c5bf08562fac551841703a9027634888990d1e231c02f809d10c61a0c258846b16de1a3c463803f00be119c022809d02220424623881b001e10d45c2868f118e1a4c080806b02261e5c61c847b09320e4c5f5887682272e140f8868f118e1a1438b876f043208ec57a82bb05e20acc4264111807e229a084c50f0a2631e42ab855310be039c2148cd2813b00044d7405f8d1e017c04e8d5e81ff1a0c6b08a630039027604e84b10d062f540c585010d9e1b4c40b81aa813b12c4341809d01362f5204ecb4500bf182c04e404391d6144c0f688aa807f1a44021803f00be03fc04ec68f1ce500fe34883a505b61a3c4638d130d22010c341809d08ce11ac6f98109007e2f3a084c69100861a0c04e846708d62fb46f9864d034a2b8c5b7409d8d2212c4021405f8d22010c25889a7074a1a04095805f065202741c388d50212044c3bc811082571a4402184b1025617043d1832d05121ee2095c6910086269c1d2868312422fa42588681001e2fac3dc8b8f187638ec6c58b0282231a443418681033a17ac1d28d8b036e044409543af8b6618ac4cd43a589da010a1d0c2cb108d0e6e64e83f1052104de13b8136848f092c41e824687231a5c31e8d090cd2215a1c7cd6117310e2e2f88411045d0d9e11a83668377033c2444195837606521c1c2cb07ed0dd634e869f0efe200c0f188b68077358c01d823086cf3aa401342f585ae1dda0b1c5390989046608c828503d216dc0b1836705ea00421b3c2850b6e04640f481631b8e18742cd838300210cb605484ed15fe12c42158be70a3e02cc1968bde86c70c443418de686bb2384438849d11050a0e3788282867b13fc5de431f8b8610ac542892f134a22ec0f48643004e039442182130ab102de4488a870c8602da18dc44516c90bee076846e85eb16f408c822b0d12275410342ed91761fc4161c62112d9094e36e87c304a50b0634282d1145a1f0c369429b85c2268c4bc42998b6e26ca14ac2091b1d09ae10082e11c6109661bb846684730b845b941e38b4e1a7a0efcad5019d06de75e852309a906ce14289c4835f078c00e41098b2616541c3810f022e184c00e40ff88fa29aa040c7d50d3d00ae01588c70dde06ca023c5270916011a015c02b0365011e34a8c751b5500ae0158a42805b011c385402b801a00b43ee86b9058600ac2f986cb09ba02040db81df021210d407180ff035d077e0db80810fba0b0c35c802b0be61b2c26e800d0db200b436381f3042a0a540ef8527125e191418881e1047219c4135825104b222b421a889e84d70d146fe82ec84b3167433c842f0be61d6c3d38219008a11ac23784a906c216342be8875112e125c45241df836e020421787dd05861ae401585f30d961374006802d0ee61d6c0f982951d52094c37582f106260c3c4e084bb03be22b2129cea904b106de04087dd05861ae401585f30d96137400686d9005a1b1c57b81b70a4e1bf43b08ea904a60966321818f1885094e36c808114ee2bda040c7dd05861ae401585f30d96137400686c70102038c1a640818d7200ac3ee82c30be61b2c00686c7069a1ae40f9802b03661e6437e82950fba0b0c2f986cb010213743ad88631b5a094c75486eb06260c3c0ef42539b5a003436382150a1e)))) (q (q (ReplayFast.packedGroup 6 0x13fc0f383ea80bf00344538435003e230c13781db118a00ac39b87670f221f3434f805f0c86009c18980e5047e21dc0b5831f1b1108fe137869f14661ffc0f4834b04fe20d43dd806b152e0be411cc3ab0149017e42b805f05e21eec41a41db803e230c00688a7088636942808c81021621dc628824114ea038c2698e2703b3125c44c41c1820e183c0d3819b117e064c12387af109a1c5c49f41ab885612bc704892f119a156c0f380e51a5105ae0d5816b03822da408b8ee6838306ac2da8ee6835714040b58385095e0cb462e41178b6a0e14257842b02be0f2c08b800e82d705ac1c284af1dce026c0d5416b8c3e057e2da8385095e10ac6b0831b1755051e13c8429084a374c435413995ba25ca098c5b703d22b04653411d803e26d2061c01f118e1bcc4318139003e231c3788147018605ac08e88c08187030c098848f02be076409c81470752229c26f81c1027208e20e0c811103220743f685a90ba5030e09c814702be085431d8451018504c60ec813910fe007c0a386c708a2070401189a90752229c7138d1d1036270c098415f88a202a4605881b028e076409c887f003e231c378815e826310cc228813116820644028872f0f0a2b9a098c43308a204c40f8844917b61fd20afc8a7181612ac71381db05160474358887b116e16740af41db914e10cc605863a8273007c011813909561f1c73b4139803e231c3798863003e231c22880230152229c09c87c719ce2dac24788990862144c239879112c21d0c028881a83b3007c01181db03b2087c6738e7683b3076c00f81d903bf16cc73b41d983b6182422881470152229c26f856d003e231c37980230d52164c2ca848f09560d8436f8ded0f0a273c5bc801f118e008c4b88cbf03b1076e0ed81df047322cc10f814710ee114405488a709be302c21880231352123c143836d1bda1e144e788a7003e231c011889913fe30e4239806304fa08041ea421f803e280a0efc451028e076c05488a7086618ea0edc16b003e231c379814702720474431416b803e008c5458e7682d3008c13241678b7e10ac5998bf7001e076a0a3c4b5003e231c22886c70152051c1d9816702d205ac626828282d7007c04c4169803e0ecc436416780461abc10f4147950604e600f8e7680f7008c543823511b6247a032c74f18dd01060288810806300c412f88c500022302018c8c5008200040118031099623d4516823f185201c42f988a700ca04e442c8867101e219443085a100f6216a09cc23f05a2077a032c23f114e28b42f988f51852008c03884cb0002051c032867d03e206444078811103a204c09c836d1376127c3d684dd0e31051e41c8837101620cc415882d0b4201ee2b0815e80cb08fc453802300e20f0411f88a7145a17cc47a802300e230a426580011112019440f8811103a20642d0893680cb30a4011807111ea054c444801f118e08fc4538a2d0be60004032807b10f621e442c85a313761fd426e828b0f1e27b4356407b8002008c0a3859d0b5e1684355828b10cd019600f823f114e30a4463802310c201ec44b89ef1a8e01920a3c1531c4e2f6a03dc861137613743c74065800230a40118296806323140208863006227ec459403185b6229c5ca884d0002008c2bc807b029a26a44a48c0b050e0b84247859d05ee019401881ef03f208e44ed882d1056340407e804507250196011814d05b6302c17b89490b3a26a424782e1050e15e45ca800104022ae42bc8871168e161c44140318b3a123c2bc801f118e213435f803110e22d1c2e388828063007c2478001028e231c42686bf0a2600c403282550ac217d43cc87271a3e1fa43db8167087101ee0118071109a222443b801f05b6229c219857900022e540a388c70d7e008c1b6849f02d60a2c3558e270b3a05a4028807a82d7007c16d88a70af200045ca8147118e008c0b582978b96262a0b5c5790b5e10cc35f837d02d207cc2a888010bea24da0b4c49f086615e440e8b5d0dc204e449b8c630f4a07fc02783b882cf1afc2ea85d707a20f4c1e7816902d6059c14b872f0f0a0bfc38484e117690bfe35f82ff11ce145c68f42978d7e07fc14b87070db6145c47343b992521cbc2ea85d703fa0f4c1e7816711ed057e219815e8083231425a82891386008c35485c5003e01044634289804612d435682510d5217142dc801f05b60a2400083b913522e5441a88b30ffe230440d88bf03e2041c5d185a30f5e10bc28c871712222f521dcc01f118e00045a143b38046312a11bc4a7004608dc0ea86a8802b00543c1432980460ca44a943a58b72008c6024205840a330a1cec61d0e1d0e4e1b689670b090d6605780ce84bb219c12e883886830e7455340cd8a0202e40d3801d0f420fe42a980cd07fa119c2e68403136e33aa19ec8590dee2202196c1ab08be1b3a171c68708d50b062e6846a851b345442b427d84fa008c2678ce88503006c0f3817b052238920efc0230502267c18181df0da90a264638153116223d458d425f803e1be446341ed83da3222124c35f1925091e18489070561012e1018c18807f003401f83b1056211a4025420b81760ba411640a580fa01fc39480a50c7107b65398963153507ae105824683ab0fec5d3806c8393008c10181830ee906f60118070836f002423541ab88e211b45498a6f0b99062e01184b10f8d) (q (ReplayFast.packedGroup 6 0x246c10e80010ca107161438055090e05a40c18575038a0b3c6cd833511fe0fe40ed40618c1201820e2c055050e060c2ba800704fa007c33b822f05320edc57841698306084c1cd405588fa01541414079896205a202ac02300f201541988a4480f318bc0118aeb0ae60f7c15485f101be10342588b2a80ab09f441a8309050e27e4183862f0b9a00dc0118c93049a0adc2af817b0bbe179c2f1805509f20e3c03c40d5894e24e202ac8b1114e0bc402a8eb5003a03542058d61004610042318e4481ab24d406a814f8132053c47540d5804626842108e0e806f008c1018aeb01aa0b2c74f8487006e209a06ac2870996008c13e80d50d0e17340e4848719320b540e280df0532032c0ee839b193a0fb411bc4b10aa90776566804881ab008c1018aeb04fa2dd40ee8237104e13e406a829705320b040bd82a106dd0b061df85ed1af2326214cc13f18550a5e2f383bf19320fc41f7846e850f008c2208b75050e11043178cef07c213d46c284db1b3605ec06f82b70d123832143c47d0507087c462427d806209845e1821e84c3036c46280c31111097e549816a84b315d466e42558d0e03241c382fa81d315bc074424783ee1c2a11fc7cb11e61f340f88a190f32018c4e4403f931a0b444fc830913761b4454985090a16066c01f42378406296208fc2cb040608c41168285023d08d634a823509d2236a11ac69518360d9a114c0c70691034e52d822701a608960578002823b315c3bb811d05ae09020b5c5cd04b205aa110c3590571085e32c865b0c4226b44b685070fc9076e06f8558835f07a414c40a392da028c1a280e7035d07662128429004e371c754831103c238720e8c1e9050a0d120e0c05d0da906965ca8941136e06944f941b78b9a264409d4189821a08a416041778d2e185c01c416f8d2e1ba473e874e82d71734233846b07023ac209dc5cd036d04e6360879903fe0ee209ac561092d04762808c7a81c708dc0f640db8d8e00c206bc0c30061030634a823514e102fe21284291936371c4bc80cb01ce26ac48940839076214c44788ad1042095c5e84081823a00c202fc64911b500a6023806f06920b0c006804700de0d2410980810c8a316c75483630696094400f88c30052231444c850f069609441a4821302ee17cc3158abd059e0b7c426881b00561f3402f859d0ce22a8c2a28ea308d60e5202fc05f0d3e123c5e54081925e310c42b406f83c2196c42b405f9112124c510877b0fba229c46286b711120d343c384c30d96011404182bb017d00a602f801f1186011c014800d114e2fcc4c988351132027421a871515c1017e459801f118636242d2831f10ed011e00f88c3001a229c184831106260c3c023884d125e009c41a80e706761b14321842503f20c5c33882630c562b342ce8e2700be154c037848f0a322392037c01f118600344538c7901c6076443b405f808e039c1888313004e109419d8317135a231400f862b1166190c338859d159a0c3c41a88c304c6030419c8335061221342a189f30456206c01581c10f9a1ffc34f89a5094621da023c309109a0c3c41a81f906220c4c01384250c86003445386c5125e0bc400f88c30ab2156c02f80471ac2140c2528bb90c562b3444c8e2704c603ba02fc3110626009c1998213062d011e1888313004e190c212892f0ab204e4462855b091e0c24426801f1186003402387ff12f2206c1378394808f00341888313004e109449785590c8604e417388c50ab6030418788350612213400f88c304c2017c03783ff103614340408e8d0176011c1168631066e163c33840c18d0a03aa040c261091e21340fc82f1118a143403780bb103608b419b8c670ce21dbc2ce808080bf007c461830f106a098444483110626009c212892f0ab6123c2ac86430612213400688a70cde19ac70883330b3a153434f88c50f9a01bc4b0881b0e86011471180ea8053143c754801f001a215c76381350c8622fc01380e5005202dc351816b072e264c34285190ab2156c3e182e7091e017c060898505960e8402e8cc5152903063ff80b70d0a1f0c41a800d114e231435b801f1186206c13781f10a4a22cc0b780fd0ef2211c15d8d9b042e0e743ad859d1441017e45d84b68053143c75488570c86009c072832f118a007c461800d109a017c444802916460d2c12880c1085210ac6e38877093a0e52060c00d0a32213475488570c86009c0728ec7117e229c46286b7003e230c2ac855b04262f1c2478dfd050a089413c87ff02de20d442a88b28053003428c884d10ae190c01380e50a1e3b1c45f8135114e231435b801f118607440f481e70cbe196c33087ff031215642ad848f00520d1c5e3839d1bfa22cc06b8855106900a642b8643004e0394287855b091e15643ff800d069a14644448ec7117e04d445388c50d6e007c461825100de206c44a8835027621540fc88b302de164c1ce835b01fa0d8400e83b508aa02c42b485670f0a1e2c06d88f30e26018c58581b510ee251c1bc889900520882037c48f0e99017e42b8643004e0394287805f0692079c330806e80bf215c321802701ca030400688a70a1e076c2ab8559091e129421488991b8e144402f881a83b70aec2878ec7117e18d4462800d114e13746b0821305ba068c40d816f03e621fc71384bc82d70c2442b8643004e03941cb85591ac2) (ReplayFast.packedGroup 6 0x14bc2a785ce80c305ec5f182b7039a069c2f786871b19015663284190ae605ec73781a7056a303c4934049812e362c6ec404398b6058c4b740318942115422b804f17fd008e3438681025a3b42000c023008600040a68260803f03243694001803e02a4018818b003e02a402484ed00010126043801e8003007c054844100920e9c000846b083e119a018c031003e02a402483a706522ad2018c01f015201241d3802306520d0c4a9401f80aa035c4448031003e231c255804300920e9c000884d1312256c5e181ed04a229a441a8d1709fe07541bf8a9b05fa355c031823b0de21d9c015881e80ab206c00f88c70062035c453804900860004426802b0f22226421a851311122f0c24c84728093012402a80d710dd015600f83a500920184021802312a216fc06d805480c301240308167008501861448055918a030c20e404990ee007c01189a11cee00c200cc223057d00060118031043e030c000888905162912000c049042a006413084b100020c145d24001804600c4024826112a6167413e80010032054c41a88a711321ffc21a80551c4e21fc22488b280ab007c011803104c2077c4a940498086206c01880c30046053444440438102218a01bc0f3032d00060218001118a030c44480430002231403d88c70de6218c0218a83006e09f4071404381b6007c7394037806e008c00f80310956231c06187c709e500de2538037087e0dfc23687d70ade008c66884cb075e05340244037887e008c67a843f006e3ad4253846d1926008c559895a806f129c21f8023126a122420a894b073d006601880c3111200dc00c85cd044e110452d80af0006031c0b480d302e50066021803700460154649824d0bc60ac400c80711ac20b34141401980462dd402a8019006601841264055803200dc0118aeb0ae60abc02a85ef06a6019c6308b6c80cf00640118aeb055e15cc02a85ef06a6080c25882c880ab00640118aeb054a0abc01b805518c20ffc4768acd003a0684033804915fe08a40024067806e00640118aeb055e0154630806680ab008c57582030032015423780ad19a101561bd837f00aa12c4235802300d901560218019002e022c6c5847d0c6500660118b75008600dc13e813b15d6080c00c85dd0bb60ad40d38213120201541bd837f003a0ec431981230172190432d865708d604f40ae86aa80ab11bc05c8cd08033008c01b804302762bac00c807300aa0dec03c801c80e7008c01b804302760064036caeb00cf080c6684019804600dc021813b0ae6019c05c80bb01660ad40c085e50032118c00f806d004e346401186a112a501b620c840d0aa900660118037008604ec575801904921f5c20b80d080cf12c45cb4019808600dc13e8023087e2dd40338019011e04ea00cc43f094e1f5c00c837706fe0d44036406780ce008c21f8b75008600dc039801d01aa026406f813b992628fc12640df80e600741bd8d61191102660198aeb0ae60f6426640798d12324c1a98e6e80e7008c01b843f094e019c03982cd05b20a0a039c17b05620ad43448c931cde23e41ab81ba80cf008c21f8b75094e010c01b85d90bba176c54c8775049a0ad40338acd17f201e4124839900e501e61bb807280cf005c630864c808700dc0118b130b9a010c0bd818100ce1a246498079094e0264058801d0fae0d446fc848281630ffc53140998bd2238c1ec87d7003901e6021806719261a2401b8b1302f6173403c85e911c60f6400e84b10fad01e60338c9300f20d4404c803716261734058846701a312cc1d1409981a202640338c93008605ec01b8b130b9a01e41a8846f15260a0a03cc0430bc202640338c9304061a2413e8b2906be0ddc01886c700f213da068c47d0086178404c80671926080c13e80490d122c0c05d80b301a2008c1af846304c9034620a8409046d026602180671926080c01b8b1302f617344fc8023096235844a9846708d633443e088e30cca2af2033c023006e2c4c021817b0b9a2bac3ba8a5900ce0acc05884b10276119c0b58cb1037a087404c8df68163010c0bd8d608133008c19f86ac80cf010c0bd8d61004600dc589877515d600cc030c4b105c5010e01b8b130046010c0308aeb00660ae2030c043006e080c6498cd116de019a021c06100860ffc1f885ec808700dc0308c611626173402189f91b360ac44df84b119262b343e0846c80c300dc58985cd004611ac23784b304862b22021c03716261734011801d008609346b783010f820156258846c808700dc00e868915960a0a01bc47d008609f401b82ad00460aac57580550b9a3714019808f01a20a640248acd0bda01841f2843d07e211ba030c677082223c2021c023006e0aac02a87750abe2bac6e288a70b9a29640478e5f00660ab415182f104fa20d44fc862f06123a7c458804300c2053c4d08aaf159a2b2414085ed030a11ba030c4a7146205b2021c9f91162231c45382f10c6a037c31f8935008623ac04c86db086a0bba02ac023006e0aac57582ad16ea15d422081cb0032067402a89f901620edc03040b180462dd402a8441006e072c155862f016218542ba8aeb055a24b41c58407046d015601b82ad00462dd422082ab15d615d40e58019033a034413e8299045e0e2c33b89d108fa018201bc023050e00dc02a8b750aea060c24381c50522096472185890c5e))) (q (q (ReplayFast.packedGroup 6 0x3a4a059c52100ae0b5c10186d312e6066c2758ca3077e0c7404fc0030065026e2b085fd020a15fa048c6110d9e253405e856d0bd617a40cc8324811717cc4d6857d013e2ffa042c1070d8210cc2b0869f0a4a1f340fa81f70f4e2584525858117fe10cc2708c84802b013c00a401f803e01c2029c5ef02ba068c593403d824a048c096814e803f337c46340018002007c23e844b152200f402b850117de0bac05c80b500a612bc2ab825f05c614ac296800702fe057409f85f080a7007c23e8001007a018430b808b13ee01c405680b300f21a7c3e588f3046500f600f8da513d1007e00f80010a021ddc5f784af007211c41c28acf00a60bac21580b50ab9007e04281270002007c280877717de022c6288a9105d602d428d848f007a01e40388091019a1a7a01ec01f0eee0214093800117de0bac05a850118a2022c04d86cf025e00f407740cd8f9623cc431870102e502160388001003e022c71380810216320468b8241010a1e64217801f0116020406780ad19020904000810b1a2e140436785f3103602bc02b846f06c221dc71384d3092e1a7c44b87e11135020643187011181007e4f4850118a201c462b80fb000227a4066808109a6389c00f89ac81f71bdc463401f8002203c640884103e609042808777019e007c5cd849710b903be3138a9301dd025e0fa8246807b1734003868b0d0e2a4434b851b08ba00f42cb8b05012e03ea077c46f06fe162c5c140cf8a0235aa057c2690199022e21f8695094a149c0b640778d8a0792032c1f1092d007e08180b9015e05342374001803e00040b580650eed007e0a987768003007c2808793019e05ac02b8daf05ea148408e853315ca21341fc8bdf094a20d40fc8077011600040b7407783f202cc03b886110ba216409a886480ef1c0417980ee803f1404089801e80cb1a5c1008bf50a120ba4290812f07fa0fe40958bdf17f61564295852d0e9e019467f8eab1a8201dc75a846e81df090445b8851119220e444e81f90ac203ba0a9cbf50a120ba4257820e829b054c59c814c82e709c4428411397ea0b5c3018625070e0954089846e82e306dc00e416f811e0bcc3608bdf094a03bc03d416d8cc62922067c77717ea14241748029040209444e689e90d2e315c09783f917be2fec2ac852b0a5a24bc67f80ce82d727344f4415b8216233a0a7c6cf0da6069c0a78327029905660ac815b0b8600420b4c2071b660022090c6890aea15cc0ba40878242209203cc087039e095c03c4087839e021a0b3c1e9194e2b5c4b74163842a09b404940d3801230ec0698171192104f626e8c17024904ee0f081c70cdd00ce0028032821f10ac52640f18b6e07a407289b307d5025609e813a807b03c40878095007903e618182b1052a29841a280f90d6904ee09d801c82bf1b44367813b12d9045e3a7899281f70a7c07d403d83d600f41254111822e057c30f811082731f3409c87ca819b09bc4074039819a315a01ac6970071005e00b8034800712e40014005897200120aec4b907c9054e26c88a6829f1344453414d89aa229a09ec4fd114d04ee27d88a6825b1474453412589e2229a091c447114d040e22088a6819b03343bb41018a0a1e8201ac1a7006903de04e829c81e716c408140eb861627f2071cc8102ed037e2b9834081b7128c51940d785c206fa06ac2131585030e4ee80c2810709740414081867a020204ec09d00e1034e2b8835a811b023404740d19dce01c2049cb7b0125033e34b8dcc8193018402d40c38d4605ba000c00116ed02ce0008762815b000464b40a98002295204cc0010361025e0008d9e812b0004149409380022012047c00110d1022e00088ca810f000441d408380022342040c00110f901ee000889e80f30004410407380021a6a038c001118501b600085c880cf000446e4061801a067c02ac00115a500a60008dbd1076096c434400d808e18f407586811d8e215c68d800d005217a2006c63d10ae3b1c68d87c50a5601545ca80eb0d0629dc1c8800d087a00a4000825103c214b4287800d0db238243368e5d085607642a0859d08ce2bdc64b80610d3e018e3e589cf05390186000808311ad016e34b80b70002018c5ee820906321a5c030824f01f2070c0c380370372016c147406384120c6434b8061049e018c07b81c3054e0dca031c00100ce1a5c030806300b7016c70b406380ce082418c82b90d2e0184127800d00e2018c764806c80e31a5c234406d84120c6463740678d2e02da030c3190412003403082210561018603383190412003403681c700c101b61b98187002e033a033c31904120034033817d11f9019e70180638562089415c40498092074c0068b8080bf017c37440498092229c35b88c480c31a5c5234055851a02da024c00d089e015404b8061192637140c18575009217c44dc825911f60f84317831506550126000800d089e012402a4061801a113c02a809700c200042b9800d1bb20f5c6c5830080c30004006844f00aa024c2638095159a376202ac00d089e0184031897507c60152031c061089a0f8c2a784d880c300342278c9300c20adc243817b190e153c092406180020034227806118e6366c1ed892d09de173a030c001001a113c649806107c2179415c862f18e50186006844f00c2136c26b8c8703060404109848680c300342278c9300c2) (ReplayFast.packedGroup 6 0x41978107010a00fc2c0886f009a0dac009403f8b4e078c3e687a701361f44389875b0ac2000419786c7010a041c2c0886f0afe03cc585836b06ca06b40eb80a7012e1d5201ecd891c4e239201dc433020e169c2b084530109004e392800b0eae2d7a006c00113f6005c009800100760bb401f89cd00f2010403d88a3105e2054640800d131a07c41208af70079010601f801700020bb401d801300f2010421a806d190226341208d1700e200f61ae803c80db000400688c6808300ec02b88c6807f005c01d810b118d00f6713853511c900ee00b8c81002e27340098899007a144c21a80810482005c00082ed002600ec0568d171c4e09cc239403d806a005a01dc0710002005c009827f007600fc04082411c4e0bb429a835d006a014c44488b3109a21dc01e800105c2171a01ec889103607cc01e4035806a000201fc00104fe0b4418189d6807700044c680168027005c011803f002600042db8c250c3600ec094403f85360002009c001002e263400b80230026231a011c2350001004e0118089007e0494009403f80461a6400b80811112000403882ed007a000413f81ef007e21340f9881a807f000416880f8807b10cc35e85351c4e02a43cc87cd0d3e09bc40d4023802e0004176808100e214d471380a9007a01e435e869f0f9a1e9c4b08889086600fc3cc85f30322008c048403f92c2000421987990322345c57d84dd027a11541b68040807700040f482170ca631dc0e6842912da0544696403981ca0c341a5403582be188c4d6809513c9009e3178348802f001c03840138246053a003c00100261b6402b800f136e137400389fb034a354c059850112e601dc713826b109a063400b8af701322c3c1ba87cd12c21e640fc81ff03fa20cc018882c802f000400782e1002625044db89730342210c4fd81a504d6141c34a852713ea330401d848c800f000400780d712820a140038027002e0072013c0010026003c4db8941050a03541888313004e0c24170890d041602ec3448dfb1d862a74580813f0dc9003e00089fb0026000440d86d9007e058c01c80b91c4e00d41208c33109a07cc0078af701321e643e68374801f004c40d80b9000200e401a884d03e600fc0078c330482389c03689dd0d2e0c3c373841902c604243bb8501057625b41fe83f901461f341ba848f195602b205cc00100261b2401c403f8002004c01c8697146e30cc5288133041a304201cc001002600e401f848f0132264c34a8527062627d46b9403f80260204713806700f2206c02b86d90d3e1f3401f8af7019900fe3e680810002206c02b89930d2a149c178830913ea03bc68b8241151100e603c80130002206c08489f9007e019c7138d1704821ddc28082bb12da0ff405187cd0d3e123c01c847081471d6c3cc8219085e1df2049c5ad0ffd02464168833101620ac028876a811b226421a80f681131a64000827f1bf20c2c0758c110b06028c344868b09022c7a041c277012502065ca800080a710cc56840238cf607c42be8b371025004e46086f5118d001e28089b7000301c4003801f00a626c462880bd0c3602042478013000232044b980fb14f2068c087835d0a4e264c53b802301b224ca029c07100a60204000808c80a701c404480070026007c02b89431522014c044801f010200040418695132602e453b40899852001a040c07101020224085801e8113022400f80570866001c04089b118a202f426e861b00c2004c40d80af000222fc41a86c103e230a44b98a7903462d243e6869f0b3a24cc339859b0ade10ac4f8408980022222029c6110ada024436783890c8e0664029400780e2007c009881b000202bc003810b00ce022434f808d819e020a044c01f0026206c003861701c621340f98e270216090402b80010f9a1e6421986d6800f007c02b80010112123c046806101061a54293899314ee31d40b6829902aa032c0808c15000e155c0ae8973042605e2046c089091e007c04681030d2a149c4c98a7704362d6c0b68d03064634440aa80cb090a001c2ad842b073d040e0448001013103ee00f852b1cf90236247801f0002320460e8083811a020c36b4089803e022403080808113004c00f881b015e015c0008e2701121a54293899314ee086c07d8d1704822d6c1918d030196222421987990f9a1a7c4c0853481f7007c044899305e229dc29386951c4e004c40d80af00ae0004060891b00ce105c34f87cd01de10cc066c0cd02921e62077c88b105a1b0411f40899c4e004c00f881b00ae1b640008af701de320468b8241011103be71380af00ce1a7c3e580cd0e5e1b04464870110c903360f888348167273457280b2816b1a5c13d401380e2004c06680b5019f123c00f80011326045c10d83210152108c62a40cd9aa624f405a801f0d2a27344c98a7715ca02cc05ccb5b1a0502d60098001011a2734395808389261c0444e4013927a1d2c00f89cd1aa602d404180671c4e04bc31a80010dae2b94059884d048214842f9805710ce232400982750d3d004e21987cd0f9604e44b08799057a004c27081ff006102d64308701116d020e00f8057000227346a986d708662b94059884d0482020c380859f10ca20a42b081f90f321f34014869e8107007c02b8001139a354c36b843315ca02cc4268241010602d43e680670d3d02d646488390ac2)) (q (ReplayFast.packedGroup 6 0x1a402a803b005601d400f800f00ae014418480050096008401b400f803e389c00380690056011402a80fd0022003c00c86ef007a01bc01788bd11460c0c06e857f093620fc39e87ad0e72313a00fc007003600440058069005601d401d800f15d6007c039805700a200140638058803f001c005805500220c0c36a8c45048a052c1a2400f800e007c00780c1007d003e34a801b19e6015c008800b00d208d401d8051001e15dc2348004803f001c00d801f0016015401d8026803321fc37d801900c2230200cc0470dde007c00c8210808f1bbc43f8047003e013c108404780b6001a015c04d00d9009e2528026803321fc003804703d201a402a806d003200ac039404f887e001c023801b0022002c034804f00da01d41bd80df0c5e01ba03bc0931181003e090800e80eb05a400740198032003a037c1d1001d01b608f800e80d7076400740698142003a025c04b001d0196169800e80bf081400740598706003a02ac1b3001d01464c2800e80130024007404f8ad6003a026cb21001d011e61a800e80870d3c007403b9622003a01ccab1001d00be4bc800e805b016400740298462003a011c22d001d006e101800e80230b2c007400b850a003a003c00b007e005c003800b0052008c09b400b8022002c0034011802e2fcc020400b84c620d2003c041002a01240078011002e015c1978119000e1674426803117e6044411a805301321ffc0238835111222640fc84df00d6002c39b87670f2206d411e8c41080a1c8c0a1874100fa01fc02780e08017003c02b8111046a014c4b0803b08aa157c1b08547173a164c6e3801d00de2afa003c00f00220464197801700c2015c42688bf0ffe2fcc41a81f9005e21dc25180db00161f343e587d311e6273c39c80071112006c44c8c67011a01ac03482f90a220292003c7dd12c2137c219800706d21804016402f801e2fcc41a811900ae16d4088842b111208d402984df0942226434f806b1d161f2c1b089cf14360f12008c0110091008e00780b50185004600b80230022005c0308e2700ae2134444843317e620d40fc803b0f9a1a7c11a809c8023005c008802380723622008c01700c222fc459884d1c4e015c00887ff17e620d40fc80231132027421a804c804712940174011802e213402b8bf3002220d434f81f90f9a00ec21a8899008e008a017c00f1b5a30ec5f986950a4e25fc5e9802f05ba079c42181d90086359403a8e890f7900e618f85348023003c142848f1b5a0c7c61d80ad0022009c011852717a602fc747822a806321dc2d887fe8037003c21f84a51876324400d815705ba046c31581e701d206a41038e051cd6034c0768df908ca27640c78556805b0b14018402b801e051c13c80390be60b9443f4027801e04540868d6102e1008e00781e9050a129421f8c9b03a225ec21484ff0162062407289d90cde33fc0ac400f801e0102009c3091325003e009881b001e02bc011400f801e004c5f98078801f01c4007826f00270124038801500da019402f881b00ae00ac02980270132226444488350ffe137c0f8805100d628340098141028a1cd2013c02b00da017c40d8057004e0c7c03b835d058e2132015c06d00ca017c40d806100ae009c088802b117e02b444c883510ee1ffc0f8806b01b616c400580550f961f4c2b4856711e6273c39c81b5011a01f401680f48057009c088806d00ca0cbc02f881b00ae02b403b8d17109a226441a8877005610d403587370ece1e443e68479036a101403482390d3d01de0d785b7061202dc0788d9b0d0a059c129813080db08d402f406597e6017e00b8070804f009c038405b8d2a31d4062891b00bd0006000805a800f001c0fd4055800e125a026c0070a490126000805480830004068403f8002058201ec0011ce500ee0038798806b001c2eb4031800e1b2a013c8b3002e206c00080d10002015401387cd00620c7c43b853511b100c6000800700c222fc462887f1c4e015c6c487ff03261ebc38b8e81109a08d40648899106a10d422440278002001c03088bf1c4e231402b87a70056064c42687ff046a032418f8899106a21dc29a8064801b039c006402384ce023a00bc8c70dde005600088c4801f0004043400d859e009a003c049000300044fd8071001a2734003400d80e20034000898d001d004e1c68a3a801b005c0008b9500e200d400680131036058c01d8031101220043fb802319021b0421987f906aa005201dc00d0026206c0b188b5110e22f436084330046320408588971a2e0052018c00d0026206c0b1803103e200ec44588cf0866008c6408a1f00ee00f201dc1f1001a058c360803b111100c6006881b02c600fc018815b106d00fe000889317e620b2018c5a7103612840424015892600f2009c00d0ffe00340418c81002622d4445881d109e169c250810703e61a7c4a28a3a8027320400680830d7a004c40c8887109610cc25081f30079004e00680830caa004c00a84a1111100561d385610b4e1af40f187cd0f961e9c4b0809b002a204c40684330a4a0af40ff808b0f9e00c200ac5a703c61f343d3809b0eb6158408380850b0215fc42285fb03e6013459a83710e41004e2d3800d010602a40f187cd0fa21e9c4b087810136004c409881108661d941b6800b075a005422c40138b4e078c3e687a701361f44389875b0ac2) (ReplayFast.packedGroup 4 0x1c40028049002e000403b80610062001c001859d0036004402883090096044402e802900be010c01b8a9503c22a8a002c003000e00e402440038092000429a8d8900ce0c7c00b4001802a29f4003801700ae000400880510612012c00180190016017402f8043000a2a54009805301321bac34f850f00c500160078016800700040038039002e0c24025800d032a0144008805710860d240558003000a173400480431ac2316400e400d800e005c184804b00a20044000801b00c2007c02e805f0052010c54a80370dd600940f083bd0a9200343158e08803f005c03080070612012c02880570002007c05580c70c56000c002806b0276061c0048042803f004400d8349077a079c55b8037005200b45844019800e00e4587800b800e00440e0806480030054000800b1c160124003801b00220144184805d00962e3401440018dfa218c0058e0b001e389c43f800700ae006c00880510612012c5c68029005a00040ca8843013d000601680070612012c0b28051001e0004587805700321a7c00f86350dd6215c296817d0065007e3e687b3006a22fa00cc00701820c24025848f015a06ac05b819b01fd003e03080408017003c7058049000e006c008800b00a20174011400f8092001c00d80110016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2449881 : (runProg 6 (evenMask 217) (s2449881,get4 s2449881 0) p2449881).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  intro h51 h58 h59 h64 h76 h112 h115 h122 h125
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3927 u51 51) u115 115)
  have u66 := (R (R Z3928 u51 51) u115 115)
  have u3 := (R (R Z3967 u51 51) u115 115)
  have u67 := (R (R Z3968 u51 51) u115 115)
  have u8 := (R (R Z4003 u51 51) u115 115)
  have u72 := (R (R Z4004 u51 51) u115 115)
  have u12 := (R (R (R Z4026 u51 51) u76 76) u115 115)
  have good : Claims4 f s2449881 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4043,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u121 Z1246 121),Z1952,Z2762⟩,⟨⟨(R u12 Z553 12),Z4112,(R u12 Z553 12),(R u12 Z553 12)⟩,Z1408,Z2214,(R u121 Z2936 121)⟩,⟨Z854,Z1550,(R u112 Z2367 112),(R u64 Z3282 64)⟩,⟨Z1045,Z1730,(R Z2565 u58 58),Z3656⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4060,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1298,Z2040,Z2793⟩,⟨⟨(R u6 Z638 6),Z4130,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1456,(R u12 Z2239 12),Z3086⟩,⟨(R Z895 u66 66),Z1579,(R u112 Z2411 112),Z3375⟩,⟨(R u70 Z1099 70),(R (R Z1796 u67 67) u115 115),Z2659,Z3763⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4077,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1356,(R u121 Z2096 121),Z2836⟩,⟨⟨Z686,(R (R Z4154 u51 51) u115 115),Z686,Z686⟩,Z1487,Z2297,(R u57 Z3122 57)⟩,⟨Z955,Z1627,(R u112 Z2463 112),Z3472⟩,⟨(R u71 Z1146 71),Z1842,Z2691,Z3837⟩⟩,⟨⟨⟨(R (R Z473 u66 66) u76 76),Z4095,(R (R Z473 u66 66) u76 76),(R (R Z473 u66 66) u76 76)⟩,Z1384,Z2154,Z2895⟩,⟨(R (R Z763 u8 8) u48 48),Z1520,Z2336,Z3256⟩,⟨Z1002,Z1693,(R u57 Z2493 57),Z3569⟩,⟨Z1198,Z1892,Z2736,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4047,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u121 Z1255 121),(R u71 Z1991 71),Z2780⟩,⟨⟨Z599,(R (R Z4117 u51 51) u115 115),Z599,Z599⟩,Z1416,Z2220,(R u121 Z2943 121)⟩,⟨Z863,Z1564,Z2372,Z3320⟩,⟨(R Z1054 u69 69),(R Z1741 u66 66),Z2571,Z3710⟩⟩,⟨⟨⟨Z368,Z4064,Z368,Z368⟩,Z1312,(R u112 Z2051 112),Z2800⟩,⟨⟨(R u6 Z651 6),Z4135,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1465,(R u112 Z2254 112),(R (R Z3099 u122 122) u128 128)⟩,⟨Z900,Z1584,(R u112 Z2415 112),Z3382⟩,⟨Z1105,Z1803,Z2663,Z3778⟩⟩,⟨⟨⟨(R u12 Z425 12),Z4081,(R u12 Z425 12),(R u12 Z425 12)⟩,Z1371,(R u121 Z2104 121),Z2847⟩,⟨⟨(R u71 Z717 71),Z4158,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1505,Z2307,(R u64 Z3172 64)⟩,⟨Z977,(R Z1637 u128 128),(R u112 Z2470 112),Z3509⟩,⟨(R u71 Z1153 71),Z1850,(R Z2695 u115 115),Z3854⟩⟩,⟨⟨⟨(R u12 Z481 12),Z4099,(R u12 Z481 12),(R u12 Z481 12)⟩,Z1388,Z2165,Z2904⟩,⟨(R (R Z786 u72 72) u76 76),Z1526,Z2348,(R (R Z3260 u125 125) u128 128)⟩,⟨Z1019,Z1704,(R u57 Z2506 57),Z3575⟩,⟨Z1207,Z1905,(R Z2747 u125 125),Z3882⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),Z4051,(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z189 u66 66) u67 67) u72 72) u76 76)⟩,(R u121 Z1261 121),(R u71 Z1999 71),Z2784⟩,⟨⟨Z613,Z4121,Z613,Z613⟩,(R Z1426 u76 76),Z2225,(R u121 Z3028 121)⟩,⟨Z878,Z1569,Z2393,Z3331⟩,⟨(R u6 Z1076 6),(R Z1745 u66 66),Z2583,Z3718⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4068,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1320 u122 122),(R u57 Z2067 57),Z2804⟩,⟨⟨(R u70 Z668 70),Z4139,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1476 u125 125),(R u112 Z2261 112),(R (R Z3104 u122 122) u128 128)⟩,⟨Z926,Z1614,Z2420,Z3388⟩,⟨(R u7 Z1124 7),Z1828,Z2667,Z3801⟩⟩,⟨⟨⟨(R u12 Z437 12),Z4086,(R u12 Z437 12),(R u12 Z437 12)⟩,Z1375,Z2117,(R Z2857 u115 115)⟩,⟨⟨(R u71 Z726 71),Z4162,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1511,(R Z2323 u125 125),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨Z986,(R u65 Z1670 65),(R u112 Z2479 112),Z3521⟩,⟨Z1163,Z1866,Z2700,Z3862⟩⟩,⟨⟨⟨Z516,Z4103,Z516,Z516⟩,(R u12 Z1392 12),(R Z2169 u122 122),(R Z2910 u128 128)⟩,⟨(R u65 Z821 65),Z1534,(R u112 Z2358 112),(R u64 Z3266 64)⟩,⟨Z1031,(R Z1715 u2 2),(R u121 Z2523 121),Z3589⟩,⟨(R u57 Z1220 57),(R u70 Z1940 70),(R Z2752 u125 125),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4056,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1292 u58 58),(R u71 Z2004 71),Z2788⟩,⟨⟨Z625,(R (R Z4126 u51 51) u115 115),Z625,Z625⟩,Z1450,(R u12 Z2232 12),(R u121 Z3041 121)⟩,⟨Z886,Z1573,Z2399,Z3341⟩,⟨(R u70 Z1091 70),Z1774,(R Z2592 u122 122),Z3735⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4073,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1344 u59 59),(R u57 Z2080 57),Z2820⟩,⟨⟨(R u70 Z676 70),Z4150,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1480 u125 125),Z2276,(R u57 Z3112 57)⟩,⟨(R (R Z948 u67 67) u115 115),Z1619,Z2425,Z3437⟩,⟨(R u7 Z1130 7),Z1836,Z2687,Z3823⟩⟩,⟨⟨⟨Z466,Z4090,Z466,Z466⟩,Z1379,(R Z2141 u58 58),Z2888⟩,⟨⟨(R u71 Z732 71),Z4166,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,(R Z2327 u125 125),Z3211⟩,⟨Z998,(R u65 Z1682 65),(R (R u112 Z2485 112) u128 128),Z3563⟩,⟨Z1191,Z1884,Z2727,Z3868⟩⟩,⟨⟨⟨(R (R Z525 u67 67) u76 76),Z4108,(R (R Z525 u67 67) u76 76),(R (R Z525 u67 67) u76 76)⟩,Z1402,(R Z2194 u59 59),(R u57 Z2926 57)⟩,⟨(R u65 Z832 65),Z1545,Z2362,(R u64 Z3273 64)⟩,⟨Z1037,Z1722,Z2541,Z3613⟩,⟨(R u57 Z1229 57),(R u70 Z1947 70),Z2758,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4044,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1249 121),(R u7 Z1965 7),Z2764⟩,⟨⟨Z580,Z4113,Z580,Z580⟩,Z1410,Z2217,(R u121 Z2937 121)⟩,⟨Z856,Z1561,(R u112 Z2368 112),Z3317⟩,⟨Z1048,Z1731,(R Z2566 u58 58),Z3696⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4061,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1303,(R u112 Z2042 112),Z2794⟩,⟨⟨(R u6 Z642 6),Z4131,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1457,(R u12 Z2243 12),Z3087⟩,⟨(R Z896 u66 66),Z1581,(R u112 Z2412 112),Z3376⟩,⟨(R u70 Z1100 70),(R (R Z1797 u67 67) u115 115),Z2660,Z3774⟩⟩,⟨⟨⟨Z417,Z4078,Z417,Z417⟩,Z1366,(R u121 Z2098 121),Z2840⟩,⟨⟨(R u7 Z697 7),(R (R Z4155 u51 51) u115 115),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1488,Z2299,(R u57 Z3123 57)⟩,⟨Z961,Z1630,(R u112 Z2465 112),Z3491⟩,⟨(R u71 Z1148 71),Z1847,Z2692,Z3839⟩⟩,⟨⟨⟨Z474,(R (R Z4096 u51 51) u115 115),Z474,Z474⟩,(R u12 Z1385 12),Z2158,Z2897⟩,⟨(R u112 Z769 112),Z1522,Z2337,Z3257⟩,⟨Z1003,Z1695,(R u57 Z2496 57),Z3570⟩,⟨Z1200,Z1895,Z2739,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u12 Z161 12),Z4048,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u121 Z1257 121),(R u71 Z1993 71),Z2781⟩,⟨⟨Z609,Z4118,Z609,Z609⟩,Z1419,Z2221,(R u121 Z2944 121)⟩,⟨(R Z868 u2 2),Z1565,Z2374,Z3321⟩,⟨(R Z1056 u69 69),(R Z1742 u66 66),Z2573,Z3712⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4065,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1317 u122 122),(R u112 Z2054 112),Z2801⟩,⟨⟨(R u70 Z661 70),Z4136,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1466,(R u112 Z2255 112),(R (R Z3100 u122 122) u128 128)⟩,⟨(R (R Z921 u3 3) u51 51),Z1585,(R u112 Z2416 112),Z3384⟩,⟨Z1110,Z1809,Z2664,Z3780⟩⟩,⟨⟨⟨Z431,Z4083,Z431,Z431⟩,Z1372,(R u121 Z2106 121),(R Z2853 u115 115)⟩,⟨⟨(R u71 Z720 71),Z4159,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1508,Z2313,(R Z3183 u58 58)⟩,⟨Z978,(R Z1638 u128 128),(R u112 Z2472 112),Z3510⟩,⟨(R u71 Z1155 71),Z1851,(R Z2696 u115 115),Z3858⟩⟩,⟨⟨⟨(R u12 Z484 12),Z4100,(R u12 Z484 12),(R u12 Z484 12)⟩,(R u12 Z1389 12),(R Z2166 u122 122),(R Z2906 u128 128)⟩,⟨(R u1 Z798 1),Z1528,(R Z2353 u48 48),(R (R Z3261 u125 125) u128 128)⟩,⟨Z1022,Z1705,(R Z2511 u51 51),Z3577⟩,⟨(R Z1210 u72 72),(R u6 Z1923 6),(R Z2748 u125 125),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4052,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1263,(R u71 Z2000 71),Z2785⟩,⟨⟨Z616,Z4122,Z616,Z616⟩,(R Z1427 u76 76),Z2226,(R u121 Z3029 121)⟩,⟨Z880,Z1570,Z2394,Z3335⟩,⟨(R u6 Z1077 6),Z1746,(R Z2588 u122 122),Z3719⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4070,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1321 u122 122),(R u57 Z2070 57),Z2805⟩,⟨⟨(R u70 Z670 70),(R (R Z4147 u51 51) u115 115),(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1477 u125 125),Z2263,(R u57 Z3106 57)⟩,⟨Z929,Z1615,Z2421,Z3408⟩,⟨(R u7 Z1126 7),Z1831,Z2684,Z3803⟩⟩,⟨⟨⟨Z440,Z4087,Z440,Z440⟩,Z1376,Z2132,(R Z2858 u115 115)⟩,⟨⟨(R u71 Z727 71),Z4163,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,Z2324,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨Z988,(R u65 Z1673 65),(R (R u112 Z2482 112) u128 128),Z3524⟩,⟨Z1168,Z1869,Z2707,Z3863⟩⟩,⟨⟨⟨Z519,Z4104,Z519,Z519⟩,Z1393,Z2170,(R Z2911 u128 128)⟩,⟨(R u65 Z824 65),Z1535,(R u112 Z2359 112),(R u64 Z3268 64)⟩,⟨Z1032,(R Z1716 u2 2),(R u121 Z2531 121),Z3591⟩,⟨(R u57 Z1223 57),(R u70 Z1941 70),Z2753,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),(R (R Z4057 u51 51) u115 115),(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1293 u58 58),Z2005,Z2790⟩,⟨⟨(R Z627 u69 69),Z4127,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1451,(R u12 Z2233 12),(R Z3050 u115 115)⟩,⟨Z889,Z1575,Z2401,Z3359⟩,⟨(R u70 Z1093 70),Z1777,(R Z2593 u122 122),Z3737⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4074,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1345 u59 59),(R u57 Z2081 57),Z2821⟩,⟨⟨(R u70 Z677 70),Z4151,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1481,Z2283,(R u57 Z3116 57)⟩,⟨(R (R Z949 u67 67) u115 115),Z1621,Z2427,Z3439⟩,⟨(R u71 Z1139 71),Z1837,Z2688,Z3830⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u76 76),Z4091,(R (R Z468 u66 66) u76 76),(R (R Z468 u66 66) u76 76)⟩,(R u12 Z1381 12),(R Z2142 u58 58),Z2889⟩,⟨⟨Z735,Z4167,Z735,Z735⟩,Z1517,(R Z2328 u125 125),(R Z3237 u59 59)⟩,⟨Z999,(R u65 Z1684 65),(R (R u112 Z2486 112) u128 128),Z3564⟩,⟨Z1193,Z1886,Z2729,Z3873⟩⟩,⟨⟨⟨(R u12 Z550 12),Z4109,(R u12 Z550 12),(R u12 Z550 12)⟩,Z1403,(R Z2196 u59 59),(R u57 Z2927 57)⟩,⟨Z840,Z1546,Z2363,(R u64 Z3275 64)⟩,⟨Z1039,Z1724,Z2548,Z3620⟩,⟨(R u57 Z1231 57),(R u70 Z1949 70),Z2759,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4045,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1251 121),(R u7 Z1976 7),Z2770⟩,⟨⟨Z584,Z4114,Z584,Z584⟩,Z1412,Z2218,(R u121 Z2938 121)⟩,⟨Z858,Z1562,(R u112 Z2369 112),Z3318⟩,⟨(R Z1051 u69 69),Z1733,(R Z2567 u58 58),Z3707⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4062,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1306,(R u112 Z2045 112),Z2796⟩,⟨⟨(R u6 Z644 6),Z4133,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1460,(R u112 Z2250 112),Z3088⟩,⟨(R Z897 u66 66),Z1582,(R u112 Z2413 112),Z3378⟩,⟨(R u70 Z1102 70),(R (R Z1798 u67 67) u115 115),Z2661,Z3775⟩⟩,⟨⟨⟨Z421,Z4079,Z421,Z421⟩,Z1369,(R u121 Z2100 121),Z2841⟩,⟨⟨(R u7 Z706 7),(R (R Z4156 u51 51) u115 115),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1490,Z2304,(R u57 Z3124 57)⟩,⟨Z967,(R Z1635 u128 128),(R u112 Z2466 112),Z3500⟩,⟨(R u71 Z1150 71),Z1848,Z2693,Z3840⟩⟩,⟨⟨⟨(R u12 Z477 12),Z4097,(R u12 Z477 12),(R u12 Z477 12)⟩,Z1386,Z2161,Z2898⟩,⟨(R u112 Z775 112),Z1523,Z2339,(R (R Z3258 u125 125) u128 128)⟩,⟨Z1004,Z1696,(R u57 Z2497 57),Z3572⟩,⟨Z1202,(R Z1900 u69 69),Z2742,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4049,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u121 Z1258 121),(R u71 Z1994 71),Z2782⟩,⟨⟨Z610,Z4119,Z610,Z610⟩,(R Z1422 u76 76),Z2222,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z873,Z1566,Z2380,Z3325⟩,⟨Z1057,(R Z1743 u66 66),Z2579,Z3713⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4066,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1318 u122 122),(R Z2060 u72 72),Z2802⟩,⟨⟨(R u70 Z664 70),Z4137,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1468,Z2257,(R (R Z3101 u122 122) u128 128)⟩,⟨(R (R Z924 u3 3) u51 51),Z1586,(R u112 Z2418 112),Z3385⟩,⟨(R u7 Z1116 7),Z1823,Z2665,Z3782⟩⟩,⟨⟨⟨(R u12 Z433 12),(R (R Z4084 u51 51) u115 115),(R u12 Z433 12),(R u12 Z433 12)⟩,Z1373,(R u121 Z2107 121),(R Z2854 u115 115)⟩,⟨⟨(R u71 Z721 71),Z4160,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1509,Z2315,Z3204⟩,⟨Z981,(R Z1639 u128 128),(R u112 Z2474 112),Z3512⟩,⟨(R u71 Z1156 71),Z1852,(R Z2697 u115 115),Z3859⟩⟩,⟨⟨⟨Z490,Z4101,Z490,Z490⟩,Z1390,(R Z2167 u122 122),(R Z2907 u128 128)⟩,⟨(R u1 Z804 1),Z1532,(R u112 Z2356 112),(R Z3263 u125 125)⟩,⟨(R Z1025 u5 5),Z1707,(R u121 Z2519 121),Z3578⟩,⟨(R Z1212 u72 72),(R u70 Z1935 70),(R Z2750 u125 125),Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4053,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1269,(R u71 Z2002 71),Z2786⟩,⟨⟨Z619,Z4123,Z619,Z619⟩,Z1428,(R u12 Z2227 12),(R u121 Z3037 121)⟩,⟨Z882,Z1571,Z2395,Z3337⟩,⟨(R u70 Z1086 70),Z1748,(R Z2589 u122 122),Z3722⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z4071 u51 51) u115 115),(R u65 Z402 65),(R u65 Z402 65)⟩,Z1322,(R u57 Z2076 57),Z2806⟩,⟨⟨(R u70 Z673 70),Z4148,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1478 u125 125),(R u112 Z2266 112),(R u57 Z3110 57)⟩,⟨Z935,Z1616,Z2422,Z3432⟩,⟨(R u7 Z1127 7),Z1833,Z2685,Z3805⟩⟩,⟨⟨⟨Z454,Z4088,Z454,Z454⟩,Z1377,(R Z2138 u58 58),Z2859⟩,⟨⟨(R u71 Z729 71),Z4164,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,(R Z2325 u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨Z990,(R u65 Z1676 65),(R u112 Z2483 112),Z3547⟩,⟨Z1181,Z1880,Z2721,Z3864⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u76 76),Z4106,(R (R Z521 u67 67) u76 76),(R (R Z521 u67 67) u76 76)⟩,(R u12 Z1394 12),(R Z2191 u59 59),(R u57 Z2923 57)⟩,⟨(R u65 Z828 65),Z1538,Z2360,(R u64 Z3269 64)⟩,⟨Z1034,Z1720,(R u121 Z2532 121),Z3593⟩,⟨(R u57 Z1225 57),(R u70 Z1944 70),Z2754,Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4058,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1294 u58 58),Z2011,Z2791⟩,⟨⟨(R Z628 u69 69),Z4128,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1453,Z2237,Z3052⟩,⟨(R Z892 u66 66),Z1576,(R u112 Z2409 112),Z3372⟩,⟨(R u70 Z1095 70),Z1783,Z2647,Z3749⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4075,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1346 u59 59),(R u57 Z2083 57),Z2834⟩,⟨⟨(R u70 Z679 70),Z4152,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1482,Z2287,(R u57 Z3117 57)⟩,⟨(R (R Z950 u67 67) u115 115),Z1624,Z2434,Z3469⟩,⟨(R u71 Z1142 71),Z1839,Z2689,Z3833⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u76 76),Z4092,(R (R Z469 u66 66) u76 76),(R (R Z469 u66 66) u76 76)⟩,Z1382,Z2145,Z2891⟩,⟨Z739,Z1518,Z2329,Z3254⟩,⟨Z1000,(R u65 Z1685 65),(R (R u112 Z2487 112) u128 128),Z3566⟩,⟨Z1194,Z1889,Z2730,Z3874⟩⟩,⟨⟨⟨(R u12 Z551 12),Z4110,(R u12 Z551 12),(R u12 Z551 12)⟩,Z1405,Z2197,(R u57 Z2928 57)⟩,⟨Z845,Z1547,Z2365,(R u64 Z3277 64)⟩,⟨Z1041,Z1725,(R Z2562 u58 58),Z3635⟩,⟨(R u57 Z1234 57),(R u70 Z1950 70),Z2760,Z4041⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4046,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1252 121),(R u71 Z1988 71),Z2771⟩,⟨⟨Z590,Z4116,Z590,Z590⟩,Z1414,Z2219,(R u121 Z2942 121)⟩,⟨Z860,Z1563,(R u112 Z2371 112),Z3319⟩,⟨(R Z1053 u69 69),Z1736,Z2570,Z3708⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4063,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1307,(R u112 Z2048 112),Z2797⟩,⟨⟨(R u6 Z650 6),(R (R Z4134 u51 51) u115 115),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1462,Z2252,Z3098⟩,⟨Z898,Z1583,(R u112 Z2414 112),Z3380⟩,⟨(R u70 Z1103 70),Z1799,Z2662,Z3776⟩⟩,⟨⟨⟨(R u12 Z424 12),Z4080,(R u12 Z424 12),(R u12 Z424 12)⟩,Z1370,(R u121 Z2102 121),Z2846⟩,⟨⟨(R u71 Z714 71),(R (R Z4157 u51 51) u115 115),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1494,Z2306,Z3158⟩,⟨Z975,(R Z1636 u128 128),(R u112 Z2468 112),Z3501⟩,⟨(R u71 Z1152 71),Z1849,(R Z2694 u115 115),Z3841⟩⟩,⟨⟨⟨(R u12 Z478 12),Z4098,(R u12 Z478 12),(R u12 Z478 12)⟩,(R u12 Z1387 12),(R Z2164 u122 122),Z2901⟩,⟨(R u112 Z781 112),Z1525,Z2346,(R (R Z3259 u125 125) u128 128)⟩,⟨Z1013,Z1701,(R u57 Z2505 57),Z3574⟩,⟨Z1204,(R Z1901 u69 69),Z2745,Z3881⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),Z4050,(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76),(R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76)⟩,(R u121 Z1260 121),(R u71 Z1997 71),Z2783⟩,⟨⟨Z612,Z4120,Z612,Z612⟩,(R Z1425 u76 76),Z2223,(R u121 Z3026 121)⟩,⟨Z875,Z1567,Z2382,Z3327⟩,⟨(R u6 Z1063 6),(R Z1744 u66 66),Z2580,Z3716⟩⟩,⟨⟨⟨Z391,Z4067,Z391,Z391⟩,(R Z1319 u122 122),Z2064,Z2803⟩,⟨⟨(R u70 Z667 70),Z4138,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1471,(R u112 Z2260 112),(R Z3102 u122 122)⟩,⟨Z925,Z1587,Z2419,Z3386⟩,⟨(R u7 Z1122 7),Z1825,Z2666,Z3783⟩⟩,⟨⟨⟨(R u12 Z434 12),Z4085,(R u12 Z434 12),(R u12 Z434 12)⟩,Z1374,(R u121 Z2109 121),(R Z2855 u115 115)⟩,⟨⟨(R u71 Z723 71),Z4161,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1510,Z2317,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨Z984,Z1640,(R u112 Z2476 112),Z3517⟩,⟨Z1158,Z1860,(R Z2698 u115 115),Z3861⟩⟩,⟨⟨⟨Z493,Z4102,Z493,Z493⟩,(R u12 Z1391 12),(R Z2168 u122 122),(R Z2909 u128 128)⟩,⟨(R u1 Z811 1),Z1533,(R u112 Z2357 112),(R u64 Z3265 64)⟩,⟨(R Z1027 u5 5),Z1710,(R u121 Z2522 121),Z3579⟩,⟨Z1216,(R u70 Z1938 70),(R Z2751 u125 125),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4054,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1291 u58 58),(R u71 Z2003 71),Z2787⟩,⟨⟨Z622,Z4125,Z622,Z622⟩,Z1439,Z2231,(R u121 Z3038 121)⟩,⟨Z884,Z1572,Z2398,Z3339⟩,⟨(R u70 Z1089 70),Z1751,(R Z2591 u122 122),Z3724⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4072,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1334,(R u57 Z2078 57),Z2808⟩,⟨⟨(R u70 Z674 70),Z4149,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1479 u125 125),(R Z2273 u76 76),(R u57 Z3111 57)⟩,⟨(R (R Z947 u67 67) u115 115),Z1618,Z2424,Z3433⟩,⟨(R u7 Z1129 7),Z1834,Z2686,Z3806⟩⟩,⟨⟨⟨Z457,Z4089,Z457,Z457⟩,(R u12 Z1378 12),(R Z2140 u58 58),Z2886⟩,⟨⟨(R u71 Z730 71),Z4165,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1514,(R Z2326 u125 125),(R (R Z3210 u122 122) u128 128)⟩,⟨Z992,(R u65 Z1679 65),(R (R u112 Z2484 112) u128 128),Z3550⟩,⟨(R Z1187 u8 8),Z1883,Z2722,Z3866⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u76 76),(R (R Z4107 u51 51) u115 115),(R (R Z522 u67 67) u76 76),(R (R Z522 u67 67) u76 76)⟩,(R u12 Z1395 12),(R Z2193 u59 59),(R u57 Z2925 57)⟩,⟨(R u65 Z830 65),Z1541,Z2361,(R u64 Z3271 64)⟩,⟨Z1035,Z1721,(R Z2537 u115 115),Z3602⟩,⟨(R u57 Z1226 57),(R u70 Z1946 70),Z2755,Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4059,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1297,(R (R Z2035 u8 8) u48 48),Z2792⟩,⟨⟨Z633,Z4129,Z633,Z633⟩,Z1454,(R u12 Z2238 12),(R (R Z3076 u58 58) u59 59)⟩,⟨(R Z894 u66 66),Z1578,(R u112 Z2410 112),Z3373⟩,⟨(R u70 Z1097 70),(R (R Z1795 u67 67) u115 115),Z2658,Z3756⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4076,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1354,(R u121 Z2093 121),Z2835⟩,⟨⟨Z682,(R (R Z4153 u51 51) u115 115),Z682,Z682⟩,Z1485,Z2289,(R u57 Z3118 57)⟩,⟨Z951,Z1625,(R u112 Z2462 112),Z3470⟩,⟨(R u71 Z1144 71),Z1840,Z2690,Z3835⟩⟩,⟨⟨⟨(R (R Z471 u66 66) u76 76),Z4093,(R (R Z471 u66 66) u76 76),(R (R Z471 u66 66) u76 76)⟩,(R u12 Z1383 12),Z2150,Z2892⟩,⟨(R u12 Z751 12),Z1519,Z2335,Z3255⟩,⟨Z1001,Z1687,Z2488,Z3568⟩,⟨Z1196,Z1890,Z2733,Z3875⟩⟩,⟨⟨⟨(R u12 Z552 12),Z4111,(R u12 Z552 12),(R u12 Z552 12)⟩,Z1406,Z2209,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z847,Z1549,(R u112 Z2366 112),(R u64 Z3279 64)⟩,⟨Z1043,Z1727,(R Z2563 u58 58),Z3641⟩,⟨(R u57 Z1235 57),(R u70 Z1951 70),Z2761,(R (R Z4042 u51 51) u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2449881 ok2449881)
