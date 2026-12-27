import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2444944 : Store4 := (node (node (node (node (node (node (lf 141841429446674) (lf 131955757547606) (lf 141841429446674) (lf 141841429446674)) (lf 35737416622121) (lf 981897982156300482) (lf 132507057873069)) (node (lf 118208171532435) (lf 35737953542185) (lf 4353854988144777674774) (lf 531488534281470002)) (node (lf 12819095707) (lf 7084401006900703232156) (lf 121510733455517) (lf 3219847)) (node (lf 1384489) (lf 117111747289283) (lf 66527500755045) (lf 125356405981236))) (node (node (node (lf 385055) (lf 1867876) (lf 385055) (lf 385055)) (lf 1080969475564880044) (lf 14027448519) (lf 9298240007368015970476)) (node (lf 101715094462613) (lf 136902151184567) (lf 8120901719) (lf 7986667575)) (node (lf 88521290514584) (lf 106115691372703) (lf 122610177982670) (lf 3277083)) (node (lf 97318121808009) (lf 113812943986883) (lf 66528037642281) (lf 131953610063926))) (node (node (lf 29139004497941) (lf 103916265447573) (lf 132505178595529) (lf 1076488969238724782)) (node (lf 7969822190145161560200) (lf 9150418326558640242840) (lf 136903762043093) (lf 1153058409375531192)) (node (lf 55528894341157) (lf 106115691389105) (lf 7181459523) (lf 109961363914776)) (node (lf 1053944579064422562) (lf 3837319128084159971396) (lf 136904835899593) (lf 117660629778496))) (node (node (lf 954862087250813074) (lf 104465954168998) (lf 4280040988602572242964) (lf 9445818464107210014928)) (node (lf 12684861595) (lf 68723570810925) (lf 14832853195) (lf 17249050813)) (node (lf 56628540153895) (lf 4765294659) (lf 1062977070777794724) (lf 117659019165736)) (node (lf 4228243499) (lf 128106595131529) (lf 131407546245323) (lf 136352864600136)))) (node (node (node (node (lf 13020446866) (lf 125358956118106) (lf 13020446866) (lf 13020446866)) (lf 11215908654132681343016) (lf 14027432139) (lf 139104127639757)) (node (lf 963857191877664914) (lf 66524279119913) (lf 122609976533143) (lf 8121131061)) (node (lf 14966841503) (lf 9298010295745849426076) (lf 139103053717661) (lf 3195149)) (node (lf 3837174995301750325284) (lf 125907840344261) (lf 62129454243913) (lf 136351522422836))) (node (node (node (lf 1695919) (lf 138553901154406) (lf 1695919) (lf 1695919)) (lf 3557187603) (lf 14966972619) (lf 62129856929895)) (node (lf 119307280507017) (lf 106115288703145) (lf 66526426882073) (lf 545000433883217976)) (node (lf 2617548835) (lf 864796144299327646) (lf 6376104025) (lf 3277119)) (node (lf 8560118009301034123428) (lf 127007486189767) (lf 136904835916005) (lf 109963645616186))) (node (node (lf 86321931657363) (lf 103366442524820) (lf 131955422773448) (lf 508967238012370992)) (node (lf 102815008792731) (lf 279256166205636650) (lf 136903762043033) (lf 2072763)) (node (lf 99517413499043) (lf 106115557171377) (lf 4280131071041755430948) (lf 125354526933016)) (node (lf 11611234469) (lf 3837319128084159954952) (lf 136905372803241) (lf 128655746220096))) (node (node (lf 47830433718291) (lf 104465886920854) (lf 119311307415701) (lf 9445818464106941382832)) (node (lf 14832378013) (lf 106115557187741) (lf 999920078253801626) (lf 1153060608667254972)) (node (lf 127004935774371) (lf 111063963566275) (lf 4353900032388126785574) (lf 128654135607336)) (node (lf 11879702699) (lf 8560262138234951729288) (lf 62129722712165) (lf 119860995244116)))) (node (node (node (node (lf 11275534473) (lf 136354072559706) (lf 11275534473) (lf 11275534473)) (lf 132503030849705) (lf 14832771277) (lf 132507057823917)) (node (lf 1253401) (lf 66524816023577) (lf 999917878962077846) (lf 7852564565)) (node (lf 4362346527) (lf 35738356211759) (lf 1135028616763637916) (lf 3162383)) (node (lf 101716168335525) (lf 1026932878649893058) (lf 57731273269289) (lf 105565330604086))) (node (node (node (lf 5570224147) (lf 138554169589866) (lf 5570224147) (lf 5570224147)) (lf 33538661720085) (lf 16040845519) (lf 132507192090831)) (node (lf 119307817394325) (lf 136901614280873) (lf 66526426865737) (lf 141303956185305)) (node (lf 11476983971) (lf 292768064666533936) (lf 51683221176352) (lf 3252619)) (node (lf 8560118009301034107016) (lf 127008023044291) (lf 132506789404873) (lf 126456320278586))) (node (node (lf 117108525670547) (lf 1499191) (lf 5704933443) (lf 132507192107185)) (node (lf 102815008776339) (lf 1548349) (lf 136903761928345) (lf 138554170359994)) (node (lf 125905692598437) (lf 141300197728417) (lf 130307766132933) (lf 138548666662936)) (node (lf 15906250925) (lf 119311039013063) (lf 9150666052579048063144) (lf 1572928))) (node (node (lf 10256777044239291965458) (lf 31339772813337) (lf 118761551593620) (lf 958547)) (node (lf 6375612447) (lf 139100906021045) (lf 68725718605909) (lf 141303956250817)) (node (lf 100617059360931) (lf 46734412161093) (lf 131407143297191) (lf 1376296)) (node (lf 11745452199) (lf 120410416455883) (lf 62129722662989) (lf 131955623329876)))) (node (node (node (node (lf 1417373) (lf 128658162139236) (lf 1417373) (lf 1417373)) (lf 132504104607917) (lf 15906611405) (lf 139104127590573)) (node (lf 3246879176145877778440) (lf 101717107974297) (lf 48934106603593) (lf 8121147479)) (node (lf 88521357631641) (lf 106115691405495) (lf 6376054863) (lf 3293455)) (node (lf 128104984289447) (lf 1630279) (lf 66527500738633) (lf 119858981978166))) (node (node (node (lf 84672462880915) (lf 1966192) (lf 84672462880915) (lf 84672462880915)) (lf 4279896855820162596884) (lf 5436448841) (lf 131407411994799)) (node (lf 7969714099905612644488) (lf 136902151184537) (lf 5973286937) (lf 140754200363224)) (node (lf 55528894275619) (lf 106115691421881) (lf 7181475939) (lf 98966247473176)) (node (lf 96218878664867) (lf 1035945575865442498) (lf 128108608430249) (lf 138550948364346))) (node (node (lf 117110136316053) (lf 105015777091751) (lf 1744981) (lf 141303419347153)) (node (lf 981886983952629915) (lf 33539064504349) (lf 1117012018962432152) (lf 68727262117948)) (node (lf 1026915284316102818) (lf 9445602264933595545760) (lf 129757943210180) (lf 102265856147496)) (node (lf 8707709976289488486564) (lf 119311039013061) (lf 9150666052578913616040) (lf 125357748158536))) (node (node (lf 100615985504407) (lf 66524816023607) (lf 47834326425623) (lf 974899)) (node (lf 10805829783) (lf 139101174472877) (lf 8389369933) (lf 141303889133760)) (node (lf 819750800968704162) (lf 11953940565911115702338) (lf 1071984270166769830) (lf 109963242962996)) (node (lf 16040452263) (lf 120410416439491) (lf 68726792429613) (lf 119861129461846))))) (node (node (node (node (node (lf 1335443) (lf 136353804124246) (lf 1335443) (lf 1335443)) (lf 35737416605737) (lf 1053955576194228418) (lf 139104127639781)) (node (lf 118209782145171) (lf 35737953542169) (lf 122610110881991) (lf 8389599349)) (node (lf 14966579355) (lf 9298023808194401697964) (lf 139103053766861) (lf 3227907)) (node (lf 31339370061863) (lf 125907840311491) (lf 57731273498697) (lf 126455917625396))) (node (node (node (lf 148439304618014) (lf 128658296356966) (lf 148439304618014) (lf 148439304618014)) (lf 1080969475564880040) (lf 14966989007) (lf 9298226494919463764140)) (node (lf 119307280507029) (lf 101717107875993) (lf 5973401625) (lf 2039929)) (node (lf 105563922088092) (lf 105015911309487) (lf 122610177982622) (lf 3309867)) (node (lf 128104984289445) (lf 118210990497987) (lf 62129453998121) (lf 136351656640566))) (node (node (lf 46731190542357) (lf 101716973625493) (lf 132505178579145) (lf 1974385)) (node (lf 1269787) (lf 9150449853405433495704) (lf 119311441764505) (lf 1153058409375531192)) (node (lf 95119098552483) (lf 106115691389089) (lf 7181459491) (lf 116558433779736)) (node (lf 3288703013) (lf 3246987285079943315464) (lf 136904835899561) (lf 119859653066816))) (node (node (lf 954862087519248530) (lf 104465954168982) (lf 4280059004650550493204) (lf 9445818464107210014896)) (node (lf 14832345243) (lf 68723570810909) (lf 14832853147) (lf 16980484285)) (node (lf 56628540203047) (lf 13356277955) (lf 1892455) (lf 119858042454056)) (node (lf 4228243495) (lf 8560262142083443769540) (lf 15906726059) (lf 138551887888456)))) (node (node (node (node (lf 40134926082057) (lf 126458467762266) (lf 40134926082057) (lf 40134926082057)) (lf 11216124826914795126824) (lf 13758980293) (lf 139104127639725)) (node (lf 963870386017198226) (lf 66524279119897) (lf 122060287959238) (lf 8389566565)) (node (lf 8191210140627843104918) (lf 1564735) (lf 1135028616763703500) (lf 3244301)) (node (lf 3837174991453258285064) (lf 125908377215173) (lf 62129454243881) (lf 138550545711156))) (node (node (node (lf 13825851550) (lf 1884262) (lf 13825851550) (lf 13825851550)) (lf 3959873587) (lf 16040714443) (lf 62129856897071)) (node (lf 119309428007063) (lf 106115288703129) (lf 5973385289) (lf 4464643554372395663416)) (node (lf 3422871587) (lf 864796144299262110) (lf 6376103969) (lf 3227973)) (node (lf 8560081976655523119240) (lf 127008023060679) (lf 128108608659657) (lf 116560715481146))) (node (node (lf 99516071190675) (lf 101167217803412) (lf 131955422757064) (lf 508966138500743216)) (node (lf 120407194837147) (lf 279256166205636634) (lf 136903762026697) (lf 1925339)) (node (lf 125905692565667) (lf 141300197728441) (lf 3984965149814424109092) (lf 126454038577176)) (node (lf 12684992683) (lf 119310502125765) (lf 132506789159081) (lf 131954281152576))) (node (node (lf 47830836387863) (lf 1515577) (lf 121510330671253) (lf 9445818463007429755056)) (node (lf 12684861589) (lf 139101174472891) (lf 1810525) (lf 141304224751857)) (node (lf 100617059377319) (lf 1613893) (lf 131407277777095) (lf 131952670539816)) (node (lf 11879702695) (lf 8560262142083443769480) (lf 68727060930667) (lf 125358553464916)))) (node (node (node (node (lf 13423018121) (lf 138553095848026) (lf 13423018121) (lf 13423018121)) (lf 132504104607919) (lf 15906513101) (lf 139104396091597)) (node (lf 18143619751945) (lf 66524279021593) (lf 122060220711062) (lf 7852564533)) (node (lf 35736342732825) (lf 35738356211743) (lf 1135028616360984732) (lf 3211535)) (node (lf 92919941079177) (lf 1026937276696404162) (lf 66528037642341) (lf 109963377180726))) (node (node (node (lf 10134659219) (lf 1917034) (lf 10134659219) (lf 10134659219)) (lf 2213861519564692815892) (lf 8781650092566125297862) (lf 132507192058063)) (node (lf 101715094446217) (lf 136901614280857) (lf 48933972287513) (lf 141303956185273)) (node (lf 93469629776035) (lf 292768064666533920) (lf 51682952740896) (lf 3187075)) (node (lf 1400875) (lf 127008023109831) (lf 132506789404841) (lf 128655343566906))) (node (node (lf 117110136283283) (lf 4353710855362368127014) (lf 5704933395) (lf 141303419363537)) (node (lf 120407194820755) (lf 35738222026805) (lf 1117012018962530504) (lf 2072701)) (node (lf 125906229469349) (lf 141300197630113) (lf 130307766132901) (lf 1245208)) (node (lf 12684992677) (lf 128107668906183) (lf 8855486620552901755048) (lf 116561655005256))) (node (node (lf 87421443301523) (lf 66524279136309) (lf 120960574849172) (lf 958515)) (node (lf 4228112411) (lf 106115557138605) (lf 6241820749) (lf 141304157634800)) (node (lf 127005338427555) (lf 55530505183301) (lf 130857454854342) (lf 100067638165556)) (node (lf 12819226795) (lf 129206509478091) (lf 62129722662957) (lf 136353669906516)))) (node (node (node (node (lf 1679517) (lf 131956697071716) (lf 1679517) (lf 1679517)) (lf 132504104607913) (lf 8707854109071898132676) (lf 9298240007368016167116)) (node (lf 3246879176145877762056) (lf 136901614297269) (lf 66526426882133) (lf 8121147447)) (node (lf 106113677910173) (lf 106115691405487) (lf 6376054815) (lf 3162391)) (node (lf 128105521160359) (lf 47833655337027) (lf 66527500738601) (lf 125356540198966))) (node (node (node (lf 1220629) (lf 138555109113976) (lf 1220629) (lf 1220629)) (lf 4279914870218672078868) (lf 7583965257) (lf 1080995317913796814)) (node (lf 7969822190145161576596) (lf 136901614182553) (lf 8120901657) (lf 140754200363192)) (node (lf 29140078370853) (lf 106115691421873) (lf 6778806339) (lf 100065759117336)) (node (lf 837765199746654370) (lf 1646665) (lf 136905372803301) (lf 1523770))) (node (node (lf 117110136348821) (lf 105015777091735) (lf 4280059004650550607940) (lf 141303419347121)) (node (lf 4093878293) (lf 68723570860085) (lf 1117012018828214424) (lf 563013732344234044)) (node (lf 1026919682631049378) (lf 9445602264933595480224) (lf 129757943210148) (lf 105564391079976)) (node (lf 3288719399) (lf 128107132035269) (lf 1925227) (lf 126457259802696))) (node (node (lf 118208171548823) (lf 31339772715033) (lf 4353854988144777773126) (lf 811091)) (node (lf 12819112095) (lf 139101174472861) (lf 8389369885) (lf 3162371)) (node (lf 1035923583082487970) (lf 112713432342723) (lf 130857387475110) (lf 116560312827956)) (node (lf 16040583343) (lf 129206509461699) (lf 132507057873125) (lf 125358687682646))))) (node (node (node (node (node (lf 1597587) (lf 138552827412566) (lf 1597587) (lf 1597587)) (lf 62125695672361) (lf 1053962173398221003) (lf 130307900350669)) (node (lf 118209782210711) (lf 66524816023605) (lf 122610110881943) (lf 8121131109)) (node (lf 12819095703) (lf 9298023808194401697948) (lf 139103053766813) (lf 3227913)) (node (lf 57727649128485) (lf 125908377182403) (lf 57731273498665) (lf 128654940913716))) (node (node (node (lf 1433759) (lf 131956831289446) (lf 1433759) (lf 1433759)) (lf 3691421747) (lf 16040730831) (lf 9298240007367613317292)) (node (lf 119307817394327) (lf 136901614297257) (lf 66526426882121) (lf 545000433883349080)) (node (lf 105563922088088) (lf 105015911309471) (lf 122610177917086) (lf 3211569)) (node (lf 128105521225897) (lf 127007083520195) (lf 66527500509225) (lf 138550679928886))) (node (node (lf 46732801155093) (lf 103915996881045) (lf 114912791199944) (lf 508967238281003088)) (node (lf 10404368998033204142098) (lf 9150449853405299277976) (lf 136903762043081) (lf 2072811)) (node (lf 99517145063587) (lf 141300197744825) (lf 1876069) (lf 117657945423896)) (node (lf 4094009381) (lf 3837319124235667931144) (lf 128108474212521) (lf 125357211287616))) (node (node (lf 954862087519273109) (lf 101167352037526) (lf 121510599237829) (lf 8892402629997261095088)) (node (lf 10805813397) (lf 106115557187765) (lf 14967070875) (lf 16980353213)) (node (lf 96218610196643) (lf 13624713411) (lf 4353927054535982596166) (lf 125355600674856)) (node (lf 7449468967) (lf 7969930299079227113608) (lf 1071986469458493610) (lf 1638472)))) (node (node (node (node (lf 145140366901257) (lf 128657491050586) (lf 145140366901257) (lf 145140366901257)) (lf 11216124835161333678124) (lf 15906480331) (lf 139104396091621)) (node (lf 963870386419859607) (lf 35737953443865) (lf 122060287959190) (lf 8389566549)) (node (lf 1318945) (lf 35738356244535) (lf 995415378645057692) (lf 3260685)) (node (lf 3837174995301750308872) (lf 125908377247941) (lf 66527500755017) (lf 1474612))) (node (node (node (lf 1543675923) (lf 131957099724906) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 14966972615) (lf 61030076833871)) (node (lf 88520954912905) (lf 136902151184565) (lf 8120901717) (lf 545000433077911608)) (node (lf 11208532131) (lf 860289795624386718) (lf 51683221241936) (lf 3318163)) (node (lf 8560118005452542083208) (lf 118211393151171) (lf 128108608659625) (lf 117660227125306))) (node (node (lf 117108257235091) (lf 103366241058964) (lf 5839167571) (lf 141303419363565)) (node (lf 102814874558611) (lf 270248416591036442) (lf 119311307448473) (lf 1925307)) (node (lf 125906229436579) (lf 106115557105825) (lf 4280113054993776934948) (lf 131951596797976)) (node (lf 11879686309) (lf 128106595147973) (lf 136904835670185) (lf 136352327729216))) (node (node (lf 47832447000599) (lf 35737953558581) (lf 120960776315076) (lf 974965)) (node (lf 14832345237) (lf 103916399665325) (lf 6241869909) (lf 141304224751809)) (node (lf 127005338443943) (lf 55530236715075) (lf 131407277777063) (lf 136350717116456)) (node (lf 12819243183) (lf 8560262142083443753096) (lf 68726792478821) (lf 126458065109076)))) (node (node (node (node (lf 13423149193) (lf 1785946) (lf 13423149193) (lf 13423149193)) (lf 106114751766697) (lf 14832738501) (lf 139104396091565)) (node (lf 3246879176145877778452) (lf 106115288719541) (lf 1777753) (lf 7852433461)) (node (lf 2214830105) (lf 34638576148511) (lf 1826911) (lf 3244303)) (node (lf 128104447402149) (lf 1026937276964839618) (lf 62129454227529) (lf 116560447045686))) (node (node (node (lf 10403094675) (lf 136355548954736) (lf 10403094675) (lf 10403094675)) (lf 4279914871868140961828) (lf 1712209) (lf 132507192058031)) (node (lf 119307280490633) (lf 106115288604825) (lf 66526426865689) (lf 141303956054201)) (node (lf 1351717) (lf 292768064398032928) (lf 50583441113120) (lf 3219847)) (node (lf 58827831894059) (lf 963883583378350274) (lf 136904835915977) (lf 131953878499386))) (node (node (lf 99516339658901) (lf 4353710855362368126998) (lf 6107619411) (lf 141303419347177)) (node (lf 837756402579759250) (lf 68723839311931) (lf 977398781112287384) (lf 68727262249052)) (node (lf 125906229502117) (lf 7121298999747529801888) (lf 128108474179749) (lf 98967321215016)) (node (lf 15906218149) (lf 119310502125705) (lf 9150634525732254580904) (lf 117661166649416))) (node (node (lf 100615582834835) (lf 35737953558569) (lf 990910679573102740) (lf 974947)) (node (lf 6375596055) (lf 106115557138589) (lf 8389369941) (lf 141304157634752)) (node (lf 127005875298467) (lf 55531042054213) (lf 130857454854310) (lf 102266661453876)) (node (lf 16040452267) (lf 120410282221763) (lf 68727060930605) (lf 138552693194836)))) (node (node (node (node (lf 1679533) (lf 136354743648356) (lf 1679533) (lf 1679533)) (lf 864788446912544936) (lf 6375989319) (lf 9298240007368016167084)) (node (lf 88520954929301) (lf 106115288719529) (lf 48934106603545) (lf 7986798679)) (node (lf 106113677910169) (lf 106115691405471) (lf 122610245099727) (lf 3211543)) (node (lf 128104447402121) (lf 47834058006599) (lf 57731139051561) (lf 126456051843126))) (node (node (node (lf 29138736029715) (lf 2031736) (lf 29138736029715) (lf 29138736029715)) (lf 4279914871868140847124) (lf 114912858317001) (lf 1080995317913796782)) (node (lf 7969822186296669536392) (lf 7084382990303170461848) (lf 66526426767385) (lf 140754200232120)) (node (lf 55528357437477) (lf 106115691421857) (lf 6778806307) (lf 102264782405656)) (node (lf 1053937981860438178) (lf 44535120453701) (lf 132506789388489) (lf 109964048269376))) (node (node (lf 810733705035423890) (lf 101717107859607) (lf 3394597273064513765396) (lf 132507057660081)) (node (lf 10805813403) (lf 68723839311925) (lf 1794139) (lf 17249050861)) (node (lf 1368103) (lf 9445602264933327044768) (lf 127558718357668) (lf 109962437656616)) (node (lf 4228259887) (lf 114912455598217) (lf 59930565173291) (lf 128656283091016))) (node (node (lf 118209782161559) (lf 66524279136297) (lf 4353854988144777773078) (lf 811059)) (node (lf 14966595743) (lf 139100905971885) (lf 121510733455565) (lf 3187075)) (node (lf 1035927981531660455) (lf 117111478853827) (lf 1908841) (lf 117659824472116)) (node (lf 8781505959783715651750) (lf 129207314800843) (lf 139104396091627) (lf 126458199326806))))) (node (node (node (node (node (lf 1597603) (lf 1753174) (lf 1597603) (lf 1597603)) (lf 62126769446953) (lf 6241755205) (lf 130307900350637)) (node (lf 819742003801809042) (lf 31339638497305) (lf 119311441649815) (lf 8121131093)) (node (lf 14966579351) (lf 9298023808194401632412) (lf 139103053717709) (lf 3178765)) (node (lf 31338833158153) (lf 117111747322053) (lf 66528037642343) (lf 131953475846196))) (node (node (node (lf 1695903) (lf 136354877866086) (lf 1695903) (lf 1695903)) (lf 3959857203) (lf 13893198023) (lf 1957999)) (node (lf 101715094462601) (lf 136901614297241) (lf 48934106505241) (lf 545000433883349048)) (node (lf 105563922071704) (lf 864796144299327662) (lf 122609909481630) (lf 3309873)) (node (lf 6789194545579406164104) (lf 118211393167559) (lf 132506789404901) (lf 1490998))) (node (node (lf 46732801187861) (lf 103366442524836) (lf 131955422773452) (lf 508967238281003056)) (node (lf 87421711769747) (lf 1531963) (lf 119311441666201) (lf 2072795)) (node (lf 125905424130211) (lf 141300197744801) (lf 4280131071041755430980) (lf 119856968712216)) (node (lf 11879686315) (lf 3837319128084159971336) (lf 136905372803273) (lf 126456722931776))) (node (node (lf 1237015) (lf 855785096552431766) (lf 121510599237781) (lf 9445818464107209818288)) (node (lf 12684894365) (lf 106115557187757) (lf 14698504347) (lf 141304224653533)) (node (lf 100616656707747) (lf 13624729795) (lf 4353927054535982596134) (lf 126455112319016)) (node (lf 4058562945784431853606) (lf 8560226109437932765320) (lf 1941613) (lf 117661971955796)))) (node (node (node (node (lf 110512261243017) (lf 131956025983066) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783081) (lf 14027432133) (lf 132507057823949)) (node (lf 963870386419851410) (lf 66524816023593) (lf 118761685827734) (lf 8389566517)) (node (lf 2214846489) (lf 35738356244527) (lf 1135028616763703452) (lf 3293453)) (node (lf 97318121824421) (lf 954875284611965122) (lf 66527500754985) (lf 102266795671606))) (node (node (node (lf 1812111379) (lf 136355146301546) (lf 1812111379) (lf 1812111379)) (lf 33538930286629) (lf 16040714439) (lf 132507192090855)) (node (lf 101715631349909) (lf 101716973658265) (lf 5973385241) (lf 544999333566283832)) (node (lf 11476967587) (lf 1581121) (lf 51683221241888) (lf 3285391)) (node (lf 8560118009301034123400) (lf 127007486173379) (lf 136905372803303) (lf 125356808634426))) (node (node (lf 99516339626131) (lf 846777897163456660) (lf 6107603027) (lf 132507192107217)) (node (lf 120407060603027) (lf 855787295844155546) (lf 136903762026649) (lf 1794235)) (node (lf 99517413531813) (lf 141300197728433) (lf 4280131071041755185188) (lf 136349643374616)) (node (lf 12685025453) (lf 110514274869385) (lf 9150666052579048063176) (lf 138551351017536))) (node (node (lf 10256632915856673923090) (lf 31339772813353) (lf 120960776315028) (lf 958563)) (node (lf 14832607389) (lf 103916399665309) (lf 8389369947) (lf 141304224686273)) (node (lf 127005875314855) (lf 46734412128323) (lf 128108608413863) (lf 138549740404776)) (node (lf 16040468655) (lf 113813212455107) (lf 68727060930661) (lf 128657088397396)))) (node (node (node (node (lf 147339658756124) (lf 126459138850916) (lf 147339658756124) (lf 147339658756124)) (lf 132503030833321) (lf 15906480325) (lf 139104127590605)) (node (lf 3246879172297385738248) (lf 101717107974313) (lf 5973401685) (lf 8121147495)) (node (lf 4362346521) (lf 11732412989545260630046) (lf 6376087639) (lf 3260687)) (node (lf 101716705222823) (lf 1026937276964864197) (lf 62129454227497) (lf 117659958689846))) (node (node (node (lf 10403111059) (lf 138554572243056) (lf 10403111059) (lf 10403111059)) (lf 4279914871868140961812) (lf 5436465225) (lf 131407411994831)) (node (lf 6789122479188201341064) (lf 136902151184553) (lf 8120901705) (lf 136904835801273)) (node (lf 29139809902627) (lf 292766964886405152) (lf 6913040483) (lf 92369177608216)) (node (lf 10994736874783114616866) (lf 1035941177416278210) (lf 136904835915945) (lf 136351925076026))) (node (node (lf 117108525703317) (lf 4353683833214512447510) (lf 5839151171) (lf 132507057856689)) (node (lf 981871590655615122) (lf 33539064504365) (lf 1117012018962530456) (lf 68727262249020)) (node (lf 810742502202319010) (lf 9445602264933595545776) (lf 130307497435301) (lf 100066832859176)) (node (lf 15906349229) (lf 128106595147913) (lf 9150666052579047833768) (lf 119860189937736))) (node (node (lf 118207768879251) (lf 35737953558553) (lf 1761367) (lf 974931)) (node (lf 10805829787) (lf 139101174472885) (lf 6241820701) (lf 141304157569216)) (node (lf 127005875364007) (lf 55531042086981) (lf 127558852591782) (lf 105565196386356)) (node (lf 12819226791) (lf 129206375243971) (lf 68726792429645) (lf 1736788)))) (node (node (node (node (lf 13691617436) (lf 138553766936676) (lf 13691617436) (lf 13691617436)) (lf 1080961229026328744) (lf 14027448523) (lf 8855504637150434525356)) (node (lf 84122774184073) (lf 106115288719513) (lf 5973401673) (lf 7986798647)) (node (lf 106113677893785) (lf 106115691372719) (lf 122610245099679) (lf 3277079)) (node (lf 101716705222821) (lf 56630687899719) (lf 66528037642313) (lf 128655075131446))) (node (node (node (lf 46732801122323) (lf 2064508) (lf 46732801122323) (lf 46732801122323)) (lf 103916265447589) (lf 132505178595533) (lf 1080995317913600174)) (node (lf 7969822190145161576584) (lf 9150449853405433594024) (lf 119311441764553) (lf 136904768684216)) (node (lf 55528894308389) (lf 141300197744829) (lf 7181492323) (lf 105563317338136)) (node (lf 1053944579064430763) (lf 40136939708425) (lf 132506789388457) (lf 116561118134336))) (node (node (lf 954848893111279762) (lf 105015642742935) (lf 4280059004650550607892) (lf 141303419314353)) (node (lf 10537361557) (lf 68723839311917) (lf 14967087323) (lf 17249050845)) (node (lf 56628003282983) (lf 9445602263833815416992) (lf 129757741613220) (lf 116559507521576)) (node (lf 7449485359) (lf 128107668906181) (lf 16040960235) (lf 131954818023496))) (node (node (lf 100615985488019) (lf 66524279136281) (lf 4353827965996922093590) (lf 679987)) (node (lf 10671579287) (lf 139100905971869) (lf 139103053766869) (lf 3195139)) (node (lf 1035927981531652258) (lf 125907571876035) (lf 62129454243941) (lf 119858847760436)) (node (lf 1450033) (lf 129207314768067) (lf 132507057873101) (lf 128657222615126))))))
set_option maxRecDepth 524288 in
private def p2444944 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28f601b848c9477127c1cf843b078128e62cf8a378962222251ac1530b5a1572519c69113b11c5638a80229463169c2ac4a2f88aa145c23e4a2d8d06260a515c4ad0d5128a61c285590ad60da2513c4eb11a9289622a887c88c709e42314a238d0612a446e4a21827e062a50fc00b031528762f786d4943701640604a198bce1b5250bc2dd142b1a3c36c4a13854e02fa508c6290a7e1592507c225046928360b08188941712e429a4a0980a60932503c07d129d0afe15f8059058528161b5847094071a4c09f8896940304fc2a649ff8992249a4fec4ad111127ee2f3854693f30eac2da84c507d527de26286be93eb1a1c256887293e7011411c49f1895627be21d852c896712cc1ba845c93db04fc11a454b86ea152a4f5c13f0a9527a603e829f017d279e03e80be8dfb1a1c25a86fc93cb1a744c349e3822e14ba4f0c69d089a261a43ec6a110f9277e24e89dd8d2a262a4edc2070c8d27661ba845a93af17b42a449d5889a116a4e9c5390bd215224e8c4f50da9273e15886ba939b113422f49cb8b261ab24e4c44d0d01271e0ba857a938b05d42bb49c3889e117a488c11712212706276845e934b1a2c4d249bf889a13d422f49bd822e002c4ddc28d013526e608b8094936f0b444dac29b048d26ce10389b18876192a4d7c685135b1a5c2c086a493570a541af49a985261ab24d3c3730a8d09561868254934b17b436b49a382c215a24d0c45108a621da4cfc5af0dd61aea4cec06d01311cd634285390bd2164c2a346ff8226010404a41c58e6a1bfa0e1c1c503860cda4cdc06d04ad266621d8644932f010411b499585a60cca4c9c6970d5521d6142822705a621d24c8c44f131f13b422d47078e0e005a489c2731225263616886d8931711344c4c04508bd1bf614886a88df71bf437d4987873e11ea4c2c045046d260e2f586d493030dd42a3487b80fa21ea4bfc6790cda011409f8287047125f62f68546860b0d94205839486070c1400c830292f70a744bcc16f035d22fe17d88be92ef104c207855892eb18d40b9857492e70a74130493d876624f2065c0cb09d125c620a838e92df0ec44b58573092618d4319896d810a00aa4b5c007076225a62b989678aee18d40bc495d92ba25943ae85970fb125962d185950ec9258e31a866892c31f942ce882092bb257440d495f900e13043fb495d8fbe16743b5495b92b61f6c2ce876692b7160c2c2875c92b303e4082835a8a071414281495785ee09224aac3a90ae5254e2d28951851e1ab24a7c4c3091d253614786a6910f18d4443494b84360d5a4a4c4a10d51251e0a2894582ca06b24a1c16704c9250634b858d0d4924fe1d38490927b18cc2b9493b8afa1a9a49cc17504c924de34d86a6926b1a6435349338b4a1ab2498c59b0d4d24be2d086a6925b0acc35d492b89921afa494c39f0ad1249e15986bc8e531c5c3978728924b054c2df855a92471a6429f858712430e7c2b2491f8516238a461c2a9118524762c386ac92370b9412349198552086c1aa49178b3e1ab248ac27f12271a6c3544911887614ca44dc68f1135243e1b183b6921b0a6c35f490b822e026a484c60f003d241e2c786a6920b04240fb832a92070b74199490182c2062a47fc38b0ab123a6309866a8a9f184c474454b8a9619bc2a748fd8632098a47dc16f0ae923e6103818c91ef0eac2b948f582de22f2479c1f7005523c6277852e91df16bc35c48ed85361af2475c2ad0d7923a630a801e91cf171c35c48e58b9a22e2231c69b11c1117622e867108c5238e34486a891c31a0c35448df85ee0a541ac48dd8d321aa246dc2450abd23661c6801e91af0a6c13148d585aa1b62469c619003d234615b86ba919f04bc0de48cd89821afa465c16f04c9232615686ba918f0a5413148c58a3e124a461c21b06bd230615b821b035d22fe17c801e917b0a5c13248bb8dda1af245cc2b10d7d22de0a98246916b13bc36c48b38dda19ce15086ba847b1a5411c4233846619cc11e48b18dda22be15086bc915b0eac45048ab8b521ae2454c4cb0d71229e1cc847a914b0ab437886ba91470eac2bb48a1897e123a44fc29b04c9227634486aa9137089c16d823491331a441ba854c912f14dc2a4489585e6007a449c44f0d012246260848c911f15742ad84170c22007a446c55d0ab6105c1c7488b885e2212444c6870d49221e319802a910b07ec015486f8d1e21ba441c03b04712206036825490ff0584129487d80da11f2281c503003d21ee263848e8e13005c380c7010e1121e631485668df71bec00048778002005c37d87330e0d182e24a86a48c13182c304801e90eb1a2411a48738b0e1a92438c5ef10df0b7436b486d8756122a435c69d0ac921a61fc83688e271c4c01140c3818600ec01c486784561a02357c2a3017d1ab6357866d0d5921961cc856890c701f424748618b0e1a5c353485f82de15da42ec6850b261a9a42dc6870d51216602c847090af054c2ae484b8f06161c3c3484990962122427c2850f21212e425884f02a621563c88853851e1d5a428c7ed0b0e1fc2427c84b04fa09e40a9875a909b128425b87d4909709ac1238849908e1e441428772908f09cc13c8776908b211440e88270afe20d2422c845102e161c40d48458b02164c4124843908612b425087e690871fcc24b880290831a9434286870fd5) (ReplayFast.packedGroup 6 0x20e43f2843b040213ac296420189821af413586b914fe11b401d8551046e0b44374406996e201a41008843107a1dc45b1878c84032d8440387f7102a1e3424b844d130e201c3fb844d09da125c35d820113161d4a100c26b05721f44169845b14d60dac09a855c83cf001c096888c836b113423d406996e2252441f8b610ee2201c40a878d00d2125424f8b8d0fc901a6113845500d220ac3628a9f106501a622a8227130e2e443e882810d72133c26587530fca045c00586c510661a0404c847b0a82150c035806907320e740e28b870aee1c4c313815d061e08040da81e6972319cc3d3845516f621f43a949878b52170441589870fc92e3e2dd855a971b170435c4b8b85721b0a5c4c42f0769229e4538b878b5215ca4a4c78d107a1dc4403828912912e163068558970710842224b719042201c5b88814970316bc35d4b7f899e2df615386bc96e32dc43c64b7b899e2d9a5b8c22708aa1a045b8883e96f310ec1e34b7793da1f425bac4cb16e716d435c4b718a722dbe362883296db14e43404b6b892e201a5b4c2a70d752d9e15c86bc86ef13cc1bb845a96cb2d9414782850ea92d963ad82890eed1d5e3ab827d05121dca3abc75504e61d5a5b1c2890d5127b616989ec96c3201c28b881496bf108c21683ea96bb0c3416a833096b70f641ef866496b3016c17a824896af2d5c3ab82930e752d5e13f827d0e6d2d563cf85ed0f352d4e25b875c96a31a9434d87a6969f13bc40a4b4d9042166c3b84b4b81fa04825a4c1f503f204ca5a3c1730af52d162d88572957b2af43524b43885a10a41b44b4189de203259ecb3d167f20cc2f68820967b20cc598882092fb29f44be4b318a72151a416cb31105a17b440d4b3b8876002c1e349a390421dc441587a70a6e1a7c4d14523804a149a290c523004e148259cc10701112cde59b84b709761d0259bc74f09721f82593c37d07c92c8e5938b22966b165c2d0881c96672ccc3ab82770e6d2cce14682750e752cc62f585ef10312cbe25d8748965b1d1c0368798965711c4076846c9653020c1314b27894212ec3a24b1f80062c7a592ca570daa17bc3c04b239006128c3a7447988f2095a397c12f0e5d24d62d08934964304fc44d4b1f80a62c76125824903a6056258dc4cb163316d435f49ed844e0a044f64a9b861a09d419843ff87fe0da2449c4cb10ff170435f47338d3e1cb2398c117051a0cda397c1c902ad1cb6115830d04ea21fa38dc69111251c663488a9a8e2f12644f040238e5a008a385c72f0e151c0e397870280031cc400047058e621c12386c7330e35008e38c80228e171c5c01140178e16005a381c70d002d00063818000962f0e2c2ae48938a72224a54dc583153521c6345887095eb1a3c57a4af78d1e2bda55ac6a115691bfe14186fe924718a449146c185761b0255bc5ab156d2b8e15d8ae2954b0a7c5524a038b0a280a4fbc5c113ed2c56156891a958b0aa45624a75881629d2589caa310290cce08b828306652c4600780be961f164c3524ad3856e2b4a586c11f06bd2c2e33184250cd52c263448860960f064c1f34b05801e0302572c15d15c92c0e15b8ad0960312ec48f4aff82a2156a57ec37f06d12bee1c4856095f311543f346018bfe180400f47118e22008a1bcc10d0a690d861e383c906c20de257bc4fb05c61b6257ac04105c608da387c0170e5a1c3a579c5eb0dad2bc627787e895df198c209866895db0dac1e04ae5844a1a840368ae48e53170c35f47258e52008a0e2c1c500011c0627789828413082400b87010e491cae398872a8d83173426886c095d7003c05b4ae9873215ca573c22515cb09c412b4ae3801e134405f4ae189de1b5256fc003006e0b3c36681bc95bb173435f4adb86fe156256cc27310b92b5e07b80dd02412b5642186a495a7172435d4ad18b861aea567c5ef0dad2b361ae835701ce0482565c5cd13ed2b261fd8368958f11543f44ac582a6246a484c3890ab1187630889088c37186c00e861c958705bc1304ac18b2e276a55fc7a70d42201a55ec6990d361e5a55dc17504d12ae600d80190c3d2ade1d485768ce319c43368ab4865304140848890864f0ca40128326956b01b4253847e95670ed4210842f0cc92ac6192888a955f1424283801e955b04241954aab887618a42c485eb0c892aa624b89d4954f092c12380eb00bd2a96190807904c52a8e36787ba95431a7c54fc53f0d011f263d982d50f912a762098444953714dc4c04a998a7e159a129c22b061a094a54bc5c9139d2a5609a818a9527051c2ad4a918d22116a547c22b151b1a7c43f4a8b80160f12544c69f0d012a1e25589d9889e2762542c4c511cd2a0e2dd85609503089c112878e94ff13042374a7d8a6e14e44114a7b8d42219a53cc13f0a911c46399871094ef089c3404a7586ca100a539c81109961f5a534c39f0a2e29a2538c49b111129be34286a494db1a644fe4a6b844e08d2534c69d08f5299e112888094cb081c3254a638afe151a530c68d1439297e348898094bb1a3436a4a5b822e0cca52cc5ed0da9295e16d8a1494ab1bc44774a538de223aa500c5370b0a2802528c4bf10d9293e0298248949b054c2af4a4b82a6069a4fac69713e929262f78980948f0ad41aa4a45896e1ab2521c4b70d4927be24f89ee948305a42ba4a3f897a1ab24a8c4b712a1)) (q (ReplayFast.packedGroup 6 0x1e9c135887f0fca044424f880717d20d1c2a1411184d60a1c3a984cf10fe1f9452b84590b4610ec2a282db044e13e427d8137007604ec11d8017030e1cac1b040c58ee203145908820818b031438887f6818b031429480c50ee203c441e845902221f440e284cf12be1d4c28d851905ae13e452b42d785b21c4c1878bc8838b0b6c1138bf0822303c441e82db044e08dc01d86f110721774267875314ae089c44d813505b608dc01d81110fca168c2758bfd08e5031616d8227046e00ec0e2877101e220f444d813505b6089c11b81110fca11645f784cf12be1d4c57a803d14ae13e41cd80c4838b12542ee413789d611ba088c5c1162d03c61448bd5090100c63b88021107e115c37687d1178e1dc437687d10dd620e4103828105a6089c11b803b02221dc437687d105020b4c5358137044e08dc01d8bbb00621bac41c82d70fee2ecc5fa803f0ea61dc4103833706622bc4078852b061e1324403851903890b5e3b882070e1a13fc5b084c115e100c63b886ed0fa22f1c3b886ed0fa21bac41c820705020b4c1138237007600c4088c49515e100c637687d105ae1fdc37588390ee20a041698227046e2fd43a9803b040e00c44f88af109a21f92018c77105020b4c5358137044e08dc01f803b17ea1d4c5d98bbb09e61c1c54d833715e2044426884c90fca00c44034af18ee21cc419b8b990ea60434060887f00290b5e37687d105a6089c3b88281046e00ec3758839040e1cc419b8b990ea6043443f84cf05ad1c36103846f099e1cc43a94457907e1dc441e845715e11bee227845a88af1dc441e8289107e008460286ef0fa20b4c5d688210c1a1aa435384b70afa23fc3f2439b8736115a018c70d0df60e6c0184c058ee220f4144892f1071300e1c58bfe980300ec2394bff897e11b25fec36b07162f943f24bfb898611ba43fc4d110fd2fe61b583c497ef156c2af85c1071d2fd6143898497e70e2c238445788ae11ea5f8c23717df00ec2ee4403912229fc019840297db13045f5c5a90d7d2fa603e84c9017d2c662688b18942701f42648a1290db131443642d9850e0b645dd870897cf10842234be588760f225f1c4b917c3002c21d85a3078d0b5e00a80c08277089c16b813a97af132c3814403898229fc23684a100ba0d8c274801b0d96109c2014bab8d9620c25d3c5fb0ab114a62948a5695e30a245b184ad174e210a52dc5a70c1a156a4cbc10300711c8e0bb857a82e305c413044a181be00d402e44378b5623da1e1c399078d0b6611382d9132d0086010878c873b10dc1ce83c6859b0b5452d40698d961e12010c06900422d3c52b41b78942201a079c4f515e100be07480c080432f5c3b887f7004209bc14482870f4e20f45bf875280432f5c3b884dd00d203cc3fb8481107a0b6c113823700762bdc52b86d709d613e453f846f100e133c3a9803d018a115c5dd870f0e4629ac09b822705960b240178021036d03ce5eb80690fee1dc4240883d09ba0b6c52b8af70dae13e407941e1886e0e741e140f389d6089c5358bbb046e04dc387803b0e4629fc2378807099e1d4c01e80c508ae078416680f3005d07860f081b7836e1a02240ca5709d60b6c3fb8227175501be03380988063120423d803100dd2f7e2f7889697bb16ec339413b827608ea5edc4370a65177623784eb14ad06de2ee81b68e430e2c2b04703871611b2062ca6b177604dc43b402f844e2eec11b8703005e1c840624bd9899224ea5ebc0690e2313d452b41c58e2207143894bd5895a2382021c04301350dbe2d888f6838b1c1c1b781c497a72e1c1d8888c97a312bc48f4bcf826206ea5e6c06708f92f2e3e88bc985a60cca5c6c4d117192f1e4f68820978b11344034bc38fa20c343d34bc183ca124c5dfc51d0055114626383ab091d07961d9802a83bf077c0f2818886df11441b7845a977b13145b94bbb85ae04ec5354bb989a22dca5dbc4c507d92ed6226847c9767089c16c8047046d2ec607e835a8793002c1e44baf8b4e156a5d6c13f14d52eae11b86a900761254237406980d22ea6363883e80d301a43c64b77875621ea100c62f0ae501a610080690ee21fdc40a8b77175220f25bbc7f709da113c3b88b7710422eac4c487529757132435c86bd0b520a9c15c854110552dde4c4875309921af415c8b7697530a245154ba78d4e1aa42be859b0b1e16942d084bb0fd61fb43e987f10e860eac47b860d0c6a15dc2ad812d10f605e24d0c137027626825d2c4ed089e2622229c45108a61bea5b3c4c916cd2e8e21d84b90a592626257898897431d5c3534b9f89821ae25c9c5a50fb108061008b9300d12e7625c8b9b80162e5e08b809897271e3441f877110422e4c41e8b9716dd2e663988a9b0ea60a9c3d34b9789821ae42be86bd04d604fc11385390a9a0dac5cac88308e12e4e3b88b4d17230a243534a11898624ee03e848c84030804034883d0ee21e34144893b120e20aa49dc771051224ec50887e50b4a1a9a5b8c4c308d92a7e09a887492770a2449d4a1194a222b447b8431020e14924c5c55d0ab207540ab498792ee11124a4c29f0a8701f4131420180d220fc26086b90b5216ec2be82010a2a122c1cc883910561b14508883284031e3410084c10d7217042d486bd0ee220ac3f284b90ea60a9c15c85418f4e1ccc3e84201844e130435c85c10b76) (ReplayFast.packedGroup 6 0x10242234d0f80f61232686c16b04c1342e022828313710496091812501ca003c05e4d0990fa1d42683c3b91a0b0fa41f5840f0729340e082888a9a0313b44c44cff801e06c267ec00f035d33ee0fc802a97bf03cc36a4bd38bde280a11ec2870479299e2d48bd292fb176c4be463d84e2299a31dc57f17bd143e31d80290c79142e285801b0a1d33e60c0802099ef16544cc4cf58bde191a524c595149133ce25d89e290f3089c43c4c1b8512306a5e9c43717a5299e3508a66930b0a0c4c24519893e146249bc689126d2f7e3458bde868f183c1a349898d2a26221cec49f0739078624f81e094b31a2c52c49818a722602633c63518cd30c63468c3091bb1a1c46e4c1f853a307a5e7c1f1179d329e2138ca6837704bc0dd470d806e1c32678c3e908420fb24aac955005533be153887e99db12b43564ceb871611ca674c003029a2a9a507c26d141d339e0b0853f1731339649684d499c701642394b638d122d8a670c07d0532099266fc00300b927ce34a89f299bb2a9c64d8003190d336e2dd88a499a3170c6684cd980b2335e157824a98831a3c6204cd582a6334e154824699a3133c667c2bb0d7d333634186d488f311e443e4b8b8de22e2a665c12f02b1332601d824e998f01641264cc582de01f41324cc382ce0982660c2af099a01645824cbf897626b265dc003197532f625d89ae997704b45534cb9800e0e5265bc06d044a095a524c68b149132d61488a3e996717a432349cb8976272a4e9c5930d0a274a658c2ab17b932be267813a8acf14dc2b34c4985063122656c12d02b132ae147893099531a4c01049318d0a24c2653c367076d329634186a493ab1a344ea4ca38b521aea650c29d1585327e0a6824c91f3168c005828d11f10cc616a86d685bf0b7c198485f8b5a217a64ec59f147d326e1258033154d066e134819b04c52c3e3418b0e94bb17ac52e4c9989e21b5264bc68d13a125f6345897c93031a442ca8980992b13d44c14c93818202fc019808e992301642374b6587d62d941f648cf86320a5400c8c8f01be039416783550d9a07a44678246991f0a541244c8d8436198a645c5c919130a9435d44798d4219fc23c4c8784ca30f41314c8581da25c4641c00500bd31ee125824701d631ea640c24718ff0bb4177801e98fb092c123855b0aba03ac20b8c7b83ae007a63cc5b7117131de15882b3002131d60fd832d004e18fa639c4a713c926062f4898098e313042364c6f883203bc00f40dd89d21b3c07b80dd01a931b63748c6b88e631a62ab824c98cf16cc0b68574934f1a2c2fb89a698cb29444568107010d318e377821b0cd531862ba8573074a317e0ba800898bb0f7c4b84c5b882e0e42534c45514d12fbe2c48bee98a7038406a41bb839206ea1a1c2f70686314a62cc0e506b5315e364832c98ab03a40904c5381ca092249bc273126d292e1548a4a83bf092412682b102b1057e0af81df0acd314614e8319158502560368094989f02141314c4d8b921b0a392c5b311f50c5e2cd86ac83131c9418b413d840604f40c449ed8d2627b2119c08504d1010617180410465197e1ac83550cbe1bca29dc32101110db61b6853b0a99312e2be86ac955313d45544c4989ea261433f8988988f16643564c458dda1aea621c25f092508860f6822098830b6c36b4c3f853e01f447e48dd8936237261ec1f702f530ee103858b0c8d30e62f3886e986f07e40bd412b852e092a094c12b025208d261ac68d09e21b62619c6eb11dd30c622784f108bd1926103843b0c9130be261847084ab08941368254985b13c450b499584da0c344ca4c2b81f2023a5edc5b70d7d261616e868f1309146628c8bda847b011411e4c2989ea2982613c6f10b8e1b0a612c5ef13a1252e377894a974b1a545d2433984960ce412642c98b2e0b2243cc04510f1308e34f827d125d308628b89ee983f05ac18f8266983b18bc1b74c1b8d1224c260cc21b0361305e27586d8826f081c09b4c1580f6048a609c1ad036207ac110423d827e08f2608c1610d3e159a607c2bb0d7921de29d853d10ed2fbe1cf853f17dd127624e887c981b030405e80f902452f9e1f48be707d9302e08b853490d7160c29b839f10d52cee1cf8b3a981313d446a4c0789ea1b62602c497089a21f25fec27711031a844404bf5816e2fc607e812297df18a44354be98c0e181400f4bdd80b209225e3c01b0032188a5ddc69d08fd2e6634e8b9897670e7c55a4bad85fa0bfc00f4b99873e15a62c8856896cb0d8c1dc4b1780da1d4a57ac1530ab50d861b0854685931a4c1644af182a62b3e3038605048e092c54dc0eb003d234e14d826090f31a5416d82368e570aac48d470d81fe021a322c6f117b91776237847101de2362295cb59112914a629f88788a37154c2aa841a89f70e1c5ff44f98c5e15d2240c48f085a243a22bc4bd094e200a1cdc42f121d0d861b5846c868f0e34518433588621902187c5930ec90b66141898485af0f341b18390859304fc4e941b383660b220e2c5e90c89061e30b88d2804300843c6413b8b5e1afa09bc28d022e0cd2088c4c7127503c61b2840b072103165b286a6806316ac47f402180421dc401882db01e220f406282810fa21bc441c8111159e2082088c77101e220f406282870ea609ac43f80150e221fdc14087d10de220e4143875304de))) (q (q (ReplayFast.packedGroup 6 0x263c03e80850ea636ac3b8816f053a3284451831f1a061f9401585ad076620846d7857a9b5716846d5498f8d2e20ac34c88071ba21dc42d08dab0ea60a7c132898f0a8536ae2ec878d051236ea06cc5d90f1a1a5c4158699100e020c6e887710512168406c8dbb0ea503660418dd11a6e00e45bb829f1b1e2a9400a80b717820362030c7f7107217643c6869710561a6440384ad00c2020c6e88771051236aa030c7f70d2e20ac34c88070bb201845bb87e50b3e374a49cc3b1127200226e9c699100e12b42ec878d0d2e20ac6e987711bab0a243564dd3853e331269bc177063e34da6e8c29d1195373e1328261010a0c7c0f28dd29b6b05bc14e85b31b69371e04180089b6b340c6504daf810a18e44c088329abb294425f8423164d317e1c28a211041263e4c78c5e97eb07b433345d98d2e1a645fa8753100e20ac2ec8d5d091223d43b882931ba1357634b882b1aba36c43b88bf51b5e36d24d4c5a5135136fe2f48ac09b5f17646d781070d2e20ac5fa87531aba36c43b88293097636f401581770aee16ac6e74dbd8d2e20ac34c880708620dbc21b8839139620826d7c69710561a644038d5d1b621dc42ec851517ea1d4c134848f118e05dc3e88dbd0ae610c4015851f102a36d44568daf0fed36d63a982931b6936f66de87529abb2fd42ec8d5d0d2e20ac0b788850ae61d4c25d8dc70ee135762ec88850d2e15ec4154cb5947e1f92442c431021222122ecc69710561a644038bf51b7e17641d983ab0fca37546ae87710b4a1a5c4158699100e17641d587e517ea1d4c6df83b31bae32d43e84d5d82ea0a5c47a8145020a00ac0f68d5c9bab2fd43a98dbf0d32201c34b882b0bb20ecc6eb87d105220eac3f284bd0762002404188f5022724cc3b840438226010a2eccdbf0d2e20ac34c880717ea1d4c2ec87d10522124c245825f092a310e62585768bb31a644038dbf0d2e20ac5fa8753052a0c846ea88391bb2168462185d90b56377e3f289a9897a26a2621cc431a05176634c88070d2e20ac6df83211baa20e46ec85a117ea1d4c14981810d4617645288dbb0fed377604184929bb31a644038697105636fc14a83211baa20e418c8dd7063e2fd43b8816f11ea020c681857b0b5a18e421588331bb200240a28d5d0266376e10a81be9bb320841b4836b0e69375e190831f005537562498dd384be221c2bd4dcf9b6237165a686ac9b7f2fd43a98697105636c43b882930d32201c6df8dc51b9e37461d58db59b6a1f926e7c7531b621dc4149848b110e12546e6cdab107118e631c86370055372e31a802a9b8b2fd43a98699100e1a5c4158db10ee237142bd8575075637263f284bd1b8f15f44d44dc58ea636fc6d8877102ee07942b9848b1b7b15f46de4dc393521d4a6dfcdb10ee202142468493075636fc3f24dc18cd219840e8821c9b7f16946dec495135136ee25a86ac9b7318743324db785a222d26dac5a5147d36ce1498daa9b630a5c5614daf89da33ca6d6c17703ca124a6d5c5a10d5936a62d087669b4f1a8c59b86ac9b4b03cc36c4da3954e017c00c81589b4315d40bb89549b3f073410f4d9d852e354a6cdc4210769366626c846e9b2f08745594d9582aa31ec2af4bf597ea0a6434b8699100e20ac2a18ce100fa05dc0b78175131e00240258b770072005408080b717820cac06cc11f01b1263e34b882b02ee1a64403807d0cee19b41d8894f091e124c3fb8495021223cc5e08b43131e20525fac2990d2e1a6433b866d100e20ac2a18ce100fa05dc0ba832511e62f040f28815129e1fdc5fa8009091e124c24a8b43131f0dac4c74bf599c20a642a1832502ee079418c816f00fa012c5bb8493007200540668bf49b2720ac3b8878d146a20826c8c1eb043d363e14f88fc9b1b0154124489585ea22526c5c057003d36263788a849b0f13042454d858b9a132c15286be9b070a5c63d473b9b061cfc13c873a9b070a4413f87909a3313b468c4d8182ee09826bfc5b5188935f60a3855c9af705141234b898aea2e242bb4d7980522d242bd85750b560ed2174c17502ce175a173c2e905ce007a6bbc5ab12a90afe12382bf049935d618c82609ae709ac3534d718d161a3c3c04d6f9ade1d942c788169adf16042cd87669adb207c2cd876e9ad713b440849078d2e241a6b4c5b10c660ea42bc49e78546279a6b3c50109fa007a6b2c0e717b9358e344828510c1354602c8d509ac31b1c40a49d78a72275a6afc1d302b535760d388a30025356e15185429ab31a3c01e82369aaf10b421889c69aab2abc3104d5382a62bd42ae841718f535465ee824b0a56353e0e98d4d81de0c1a6a5c1d703aa093a6a4c2ab0491351e2458493098e021a681c2650aee340c2ba48738d2e21ca6a2c033010d350e0fc81789a8300140018395003a056a69fc003113e0a6c0198b1c9a7b127c4f24d3b87161c0c2ac855d165610640ea801e8ad305842b44c4d856e1bc46264d39884e0d9c20048a38b72228a69bc08304d134d600280889a2f03fc68b4d338b4e15d2698c5ab0ae934be1d3848a9a5b172c67e4d2b81020022694c4eb0da9349e15d8b049a4b00843ba497382d625ca691c169035934860bb85749a3f13d452c4d1d93061e1268dc77504561dca68cc4970a2e14b268bc03701a9345613b830d0599298e29b8a629a2710442894d11883e) (ReplayFast.packedGroup 6 0x740df4de98d9e0e4c2aa80070b7a16fc2d3838f081e009c001801b01aa007400a802906561b1c19686cb09d206fc28e84310266134c1a0825f0612091c41f8de5107a2a8c341802086130c2419e80bf19d11a76030869d104d0e4e3678027000e000c1b5857d072a0c141c9801b01aa38042e385b50d961b1c27488190a3a37ac6f44e0389ea1faa700c6cf004e0c140018007072a006c06a857d0d8e13a428e8dfc92fb20cc41f897d104137966f288069bff1a941a2c6830d0a207a1a0c3450682199a4ebc68b13ad306e41e87711042306c3c64dfd907a20fc6ef8dfb80c232926fcc82711121fb26fbc82114df01845374df19be237b26fac2b11af537b63f18ded106d37ce15882469be320843458b3c9bdf1dc4410882b17a61e326f6c80510622fbc4144a7d8fca1fdc4f0882a903329f440c853f102d37ae6e98aa89bd320dc418881f0fea17a46974b6b96d61fda554caa9100d379e6f388348fff20fc42187ff107237946528de695532aa43fb4de7905e29743f94de58d3a20aa6f1c81f0f161dbc6f0c0611835377e0db883c9bb320c44e9881e9bab091c12682af00bd374e345868d0fd5373e6e7849709461d0a6e7c7e7095e1d123ffc7e710021ffc52ec4f514b937366e686a10d3e1ff26e6c7970d3a1e72516c4f5145937162b781329b7b01843d186a1100533d63148cf48613006c00e83089b7728bc40a4dab81821ca400a4d5d8b7a23fa515c0611455043e0a982a9049d03d6087852f01ea02625eac06117a934de10d85b3035d34be348854693271a144c94d2386f60f9c20483689a17007c44a8d8c9a0305146914cb5882a225262fc5bf1aa5310e04084929793130c6484b438986245c02c846f082a2abc5d6869b829e093a030c69b00c21e9a593c5ef15c12a7e2d68574922f016461748cb83ee05e2451c30507cd22162778a168d3316ac69d4697897e34ea33cc28919d919b625f8d2e80bb11c4595805c8bb3083c0d344b582de228a133c07904cd0b2e2f58c4081b30ec400440c3896a12c43a040618bb21e3434b882b0d32201c03087d1050a0364061807d010a020c3a982cb02ba05dc0b7817503ca00ac3b88009091610c428e85731686145440a857d19e636f427687e50fee002c62f42cb81861a5c4158699100e01f406c80610bb21a8c16587e50756228c245857b058a221413042cb81861a5c4158699100e01f43a980850bb21e3403087d1050a1a8c25e82cb0cda0ecc0158261058a319c48b88388cdb1a5c41585d90f1a01843e8828518850b2e142825b1896340a061c699100e036424686971056123c1d888cb04d204241d985d90f1a01843e882850596030c00442cb80560c8c0f987bb153e04ca061c30b0cf219b401583230f760b4c11b80c30595232e34b882b0d32201c06c848f07561f942ec878d00c21f44142816f0ee2169452240d98bb21e3403087d1050a1a5c4158699100e125406c83ab0fca044c34b882b0d32201c06c84870bb21e3403087d102de232c13482a306161d4c5938bc90f752c9e1d98323064a00aa06cc4950bb21e3403087d1050a1a5c4158699100e0364033807d090a1d4c593877102de310a593c495050a2c9c24a869710561a644038a511a161fda06cc5d90f1a1a5c4158699100e124c06c88211a021f9426388ad0ea61fdc65a897f0ee132d62dc8cb49a03036441084950bb21e3403087d1188f0a146234cb582de15e4442826881b31a6440384950bb21e3403087d1050a1a5c415885f0ee203645bb8b2792661f9206cc6971056217c3b88699100e124c24a85d90f1a01843e882850d4603646e646778b5a15da06cc5a70aee27142b9816f110a0b14594800913160dfc1c284da80c3176434b882b0d32201c351806101b22c9c0bb816f02ea32d449e802b154a02143a9848f09261254081851f1a02262c33b84db070a11a464ec039001119de40a878d0cee22b464e4d018bb21e343b882891b8932d634b882b164e05bc3b8806101b21a64403857d0b621f9465a8495097a123c03e8752996b17646ea878c993b34043fb4b2780c2036434b882b0d32201c49c8b27005618d42bd4b278d2e20ac06c8699100e373c14f875304d618cc6b48dab0af124e6042832104d103662ec878d0d2e20ac34c880707561f944c78ca10ee20a242d280d91b9e0a7c49c498f86420c7c0f240d98d2e20ac34c880707561f942d285d90f1a0a240bb8b2680c317643c6869710561a64403883900c203640418d37115a37443f287710b3e0a244c78b2783ca2a9449c498f8bb21e343b8828910721a6440386971056020c45687e50b3e253c49cca3f0ea503662ec878d0d32201c34b882b00c203643a9828b1072263c4568938931f263c2ec878d0d32201c34b882b00c203643a9828b107202146dd8009164e05dc0b7802b0ee200446ae85a11bbd2c9e06c87530aee32d40088c9d097e0df45938dc99a220da265ac5770afa32d26ddc69710561a644038085131e17643c6806101b21d4c1458175138a15f46dd8cb5914632d26ddc697105615ec31c88330ee21e3441c8697105632742d58daf8592208264ecdc90ee1263e2ec878d0d32201c34b882b00c203643a9828b10720eac49ccc9d0fc9036603e894f053e24e2030c8390fee018406c898e9b571f942be8a3e931f1a5c4158699100e)) (q (ReplayFast.packedGroup 6 0x213672b855519da07cc728857d0b7a16fc4264e759a2e13a2426ce45109a125449d8b369c9f16ac7274e519c1e0a54205824b07e213a2727cced03ca124c245807d09b527564ea86a5107927560308e51105e17ac41a48bd912a0932242c49709ea27520f9c6c7117a33b4195802905d207b40f98e570aaa393c1c2838d00120c0c23784e5090a00e2181c05300a20c0c0ec801e9c9f395c73a8e4e9cff1f9424c88069cfb38d441d4e7b955620d273cc0610d4d393e2be8e45107a393c729c6870d061fd2727cd8b0d492f460278038917b33b4195802914ea0ba40f681f303ee07ec1938e570aaa0c2c27486c707e22f442378385071a394c0048037019e099400f826b03b20c0c45e8299092a15f472786ad0f9a1db441a81370e9d39de41985eb107133b60138a7508052f461938e5705d20cac01481fb03ee29d427483f117a2001401b826519da39742bd8e770b82227c6f64e778aaa15f473b824d1c460e3c2de87fe99db09ac2aa857d092612341e686b7071e0edc71185a70b5a09347168e7900421eac67687b69cf301846f34bd1865600a453a84e907e207dc0fd8555001203541b1837f01c215ec1268bd11bda39de3fb87d1100e1e3441e828511b92f46193849300fa2f4473ac5bb1ce139ce34a80209ce320fc3fb883314ba20e25e8ce4517a139be72286a497a31fdc3c6875317a220f2736c1611731395e3638e569c570dac2be8e2a9cd335c47344e6b9c5a008272dce5b09d109ce3d382730f1939661b5857d1cb139a640f86930f15399e18f8bbe91c301844704e658de222ba305c60b08dd398e7228dff10793986246848b0056397e04183ad001139761e68e549cb70fc42374e59907a0d147124e5786d615f471cc83f10421a2c71c4e5586c60ed2729ca7f099e1adc13280370111394603087b718821e22727c3db0cce1ac437a4e4d8d162cc2725c2af04910f6e1ed840f088914a60b08528909f213c3d1826d0f99213e423884e9c931fdc4fe883c949320843fb88330fca20fc41c85391491391e348868710391cd6410883310721cd441e4e4580c220f2721c8370ede0b243c54ad995b21e321f8c03507e1379e6f3883a9c831fdc3f2882b0e2e201a71fc2d1105938f61b5857d1c7120b641686d69c77123c2934485890a149a71cc6c71c4938de41087f70fca20fc4158b3f0e3138d603089fd0fe938ce2be836b0d8e32a47124e3183da07ec44a833f081e199a711c01b003a0c1a1f0c7a70d3e20aa174c2e91c4600ac0f988f307c215540994e2d9c5a1a0c34787889c5f120c1da4e2d90761a243c54e238212040471184e887c31b2c1f04e2b904220fc3458e2495b30184410883915b21e9a2a6c6930a990f861748a750afa0f8409a86c71c5538a64168e29103d38ae410883313ae20fa714c8310bd220da713c73b0d4d389659e883e99571dc465587d09c471b2c53a4ba180422e843db4dd38ee220f43c682891ba5376e341868d0fe5374e3b8882b120e20f267ac771107e208441588330fa220e41038cf49b1712b43fb4ca99ba6207c34887f487c30f84201c109020213a21f0c02b11e60c260f9813285d31b3c18482e907be0f841e6838b070e1b2c0138029065a0cac014802700061b1c23783f10806355c6c5851d1951362e2378d570d8e122c654cde51b1637f43dc881f19521e2a6c5c00302ce0a741328ddb0286362c0444d579c1e016c0a4801e8807271c6ab842b09d10fc606f80d485d3009c3678029065a0cac18483f10aaa0e3470786c71be2100c28e86cb05d137b66f285bb1bd9387e2df8e2088071b2c0138029065a37c4195840305d3379471182e91bdb170c6f683930d1e10a21c9c3930f0d0ba62eb82e91c3e0a741328013013e02a42374e238afa16fc2dd8e219bca3866250884d9c3220ec3dc8e1b0f15128642687e1093e200a201c02700520cb46f8832b1422004c2508e1f0806361a70fc5d705d20a746edc1331bb6069a250c027005215f42df85bb094213a42138e1d9c3a122a70cce171c321a0c3c444a1865a2844250846f1c3b12543c68e1910761ee40308e1b8d12008270cc68f1c2f20f470ac0610d4937c6014802700061b2c0ba81331aae06fc00c80d509d2109c21589c687e3009c3678029065a0cac184800700060dac2be83910036102c20780d509d21b2c363851d0862355c1f88df10682172437886670d7a0cec23482491c2124a66f28807105624a43f24e11907e37946fecd71085300843dd43f18afa37f21c9c7830efa1e145f787788613001c2be83930aaa0c241f8842707fa10a45fb838f07be382e2d585bd09163842704c2070c52191e2f586469c0302f405f80e500c51a76030869d100537a641d88370fea1dbc3d288290d0e308a53ec68315790c261c985550d9e00a40138007065a0cac7008de90b762fdc150801d1c12145428e86cb037e04cc12f86c7003617042e1801500060c24123806314fa382c05e4a7d9b9e29f2709cc730e790c261848e0b892a29f653e88069bd31b3c1c9802700520cb4700857d1bd2382c28e86cb1c231b1c3ff4e0f912a383614a82469bd7001c1c782e91bd5382e7008e09804e001c00186cb09d2143c06a801b071e0f341ed84329c0f001c00184e901aa006c1c78e0587be0f342454e018aaa00a400386cb0b5605d41c78deb8266) (ReplayFast.packedGroup 6 0x8467c87590cf21dd2749c4a1108e1ab2471c06111c5394e341890697ef1a9c5fb4c5981d631626edcddb1ca620ea748c4f50fcd3a3e3db876d104e1f3439987a29d173a2c3ca4b4780562d1c0044e8d8d0a1faa745c30d0f7d3a261618b1c9d0f050c0994e858f6a295c3c34e8381a60022740c14f048d39f60cd829704c206540b38009006604aa739c42b14e939be0a4813303960932733c9c70011394628f8e049bdb1b2c6f64e3d90421a1441e4e31903a1a4c3c44d1b80660022540ca811a3537b63638dec9c431d1425287409c3b147428f8171965200ac0b88008909f1d3c25787f2908f211c42787729857030458f8c2b0179386602980089c1335cc1314ded9bde38f26e9ce510db229643e440a98d9e02a268ec2ad0491345e2dd85c70721317625b879297ef2fdc41d479f8f3e17ac3d04bf7905e1db441388351c121f325d0c62913b5248e3528de681531b2c054450f88ca3172055c27d120d02a605584df015112663dd87f71ce61e32214c7f70f1a0ce64c4875284b7210c3568de681533874055825b000a001c1b1837f070a1b1c19c80a9034f16a451640a98d8e155420a84eb0afa144c5d085d70852122c2498923020a0c9c5558087065a23cc05482b503da069a214ce450a1e20f424c842914ae34743c34ba18afa16b45fb8493020a2e8463a8aab11e615ea5fbc50f1c8a345c67c4ba19ba6248e74084928a270b2c289433984b602ac3638e1d070a155420a85bf0b760ce2271c04508b912663d587a91cce12643d644298fea1f8c402849911110ce62898429059703b4077824c84b738742aa80ab082a13ac5fb838b08d6119427f84e304b616a4165832715560ce41db848b1bd90b2e2aa82cb107e0c263dd8a570f190b2e5be8e2084b713fc232846b0716155420a857d04b6175c18483271c160b2c55583b70916248a555c0271c310c2609582cb061224ec4914309859638b459b8e6e84b713fc23585550afa16b412d83271c8a0ce47168ba084b716b427f846508d60e2c2aa857d0612096c6e94309891612341d9856f020a020c00483090055138e0558bf709fe11ac70e85550afa16fc2d385bb0852138c19c832689c713fc214841516fa138a214ce450851138e27f838b08ca11ac718848b09422aac12dcd670496093412c825b039604cc2718c9c9c630edc01384211c6139ee35282ca9c1722540874bf79c3a155405584150afa25c462e8bf7079a382a733c8890f5539861158aa09cbf0a641254e1d8d9638726fec0211bfa1ee272bc1050202327216ac2db05aa1dda728c7af1c6723543e24e3186561bd45fac1fb17e938ae44a82489c430c9c37b88ec9c3b02ac71984ff1c553866014832c9bdf0d1440e868b107533b63768b66977f2cfc36a40ab8d9602aa504cc7f049927566f7883886831a24342878085d31e6c13f874881571b3c05541f38d3e14a2055c6c703e633b472b855505d202ac1c2838b071a0d042d489d5065a00a400483b714122efc2938a7f098200cc2474bbf8b52361c6f649d58b520c7c5be8ded09822efc73043419cae02ac1c6838503e61554174857d068227540048a091c5a3292165c7b7105e0b2c41d4ca59c8a20f413986a693ab0e341c58ced0aaa2df44ea8ca51cce3772652c57d0b5a399c6e949d58aaa0e345be838b0afa32944ea8ddd907a248e41987e5107220ac491880693ab38b45088b3713aa39ea652c555071a2df418f838b070a33b42be85ad001232946e9ce451c31345e3f287710f1a201c14484a511c532960f28ddc8683395c055838d070a07cc2aa82e90b7e169c00483411413225450444299c5a10a25bec2950a56091a555ce2d1c2d02ae72b80ab147b16ec2d485c1145b20cc41f884d8fca20e4555882a8a1f143c3fa86950f15143e347868d0ef50f6e3dd883f0f1a39dc62040ab9cae02ac1ed884d107d0f6e2df85a7068338b46e940ab85d2395c0f9850f015633b41968029145a0d0451e83db0a4d28f60f681f70aaa175c1548a4b048e004c44a83830012012c19c43db8aaa0f7c1e6837f0012123c0198338868333b4287832d005207ec0f98e570aaa38c412383db068128b62be85a71cfa213641987f7107a28b441c40ab99da0cb40148a7503da07dc0fd855509d20fc419c884d147a3a142aa8b7d0b8a243c249848b0e1a02ac05481a696fb15f42eb83cd1c3928f62be85bd0b7e243c70e8e20909b15f42d38e830af637e406c84951479143e0f9831f19da395c2aa82e9109a16a42e185c102f60d942878e671bda0a8444f824719ba092c19f80a316f9143e2d485c30b76143c15085c10aaa13a41f8824b1bda13a40158e5f190e345c243801b089610ca426c1f319da395c2aa857d109a399c7228ca51c5a2b5441e4cf98f6e33e43b64ca59c8a375c14a82470862108c19d833f1086199c6f38ca511121fd270fc4951bf521360f98ced1cae1554728884d1d06387c742c57d0ffd387e741857d0b7a387a741c57d0b4e16ac7278df89cff129424d87d29c9f39fc3fb4df99c5a275441f484d9cae155467681f305d2394418f8e4f109a38142be8df886cb102c1b2838e9bf339146fc4e7b905220ec41b878b0ea20a2c48e4e5f891a397c24542cb906a0b2c3c44df99c5a3a0424684951cfa1a946fc882f1cf61f82740c07d0106002426d83630915)))) (q (q (q (ReplayFast.packedGroup 6 0xa545e08a371ace11b4239849500b2370a51bc57d1c8a20f42de87e5146e1fda4a6c94d0ee112f61d180088187030c3a184bd0fa52f0e6eb8262978300746ca4a99851e0a4439b493580a611ca323cd630f19060e40386291532191c0c18934959f133442c479f80ea00222a9c553159d1da63cf827d0ed617ac3b44ad580b62b525b1c28905261ce2273c82b0ee23a4c273883c8aa315440544b5189ea1f4a5a3c43f0ccd2b566b38472957b0aac6854aa18d4a1ab4341876f05261d42538c46d08e6016426c491d895a2472521c28f120d14a61f0882b0ee220cc29487a6947b17a4501472d8e5a1e9a4e3c753093e24424cdc7a90eba1f6c3c9872d0f7925f62be8302918b2d4c13e8c5c8a27391c74687f289cb1eec0d3c8d50fa102a61b5857d0152231436586c709ca069c272851287e303541f88c530032077a4a8c4cf1921069e0d38a490b6a25f20d3c37f034d144e1b583850afa144a49cc51d0a3e00aa491c4f50f29139636585af0b760dac27248c58d8e02a436588c51cb1247625b87d2918b15f41c288bd9c8a392242ac13f13ad211e42a827904fa1d6a3ffc4a50f811fbe137899a8f9710b4218857a8f931e9c1128aa081531b3c05447b985ca32c22b7c4f50fdd15ae03084ad161d150603089fc8a4720fc34687f681531b1c05445139c52208441f8e4d106503fe07f80888a1f00a429144e58afa25f2054c0a906d615f43658e3881531b1c05444df87c2115e41f83b78f760084347878c84671eec41585410ee102a605486cb147907f673a848c839f295c3c141bf818a1fb20d2ce911009032e27a8836818b13d441440a98d8e20f46f681a5019616ac4b8846b0b5a143c20a85550152018406288bd1c5a115a062c0610b5a15f40df8e2d018906fe6b385ab0afa06fc12681cf0396137c246848b0ade15ac1d981fd1cde0024040802a834b032c28784151bda15542be81a50b7a16fc4b8846b107a08cc7168683117a1dbc3f189510f9d08ce11985011c8a0edc45e8457804213921dbce450f7239146b9824a834b20f472280cb0a1e10542758ded0aaa02a42be845712e2175c280846b1ace1bcc0df8513042a382c71681a505a21b6452187e2834b06941ab82b502422d2c0138959076e1242289c5131c5a1a0c0958829106e1f3c3f187a5096e09e448e45139c8a144c3dcc6a50d4e2cdc135884700fa24ec5f880ba8a2739140958cd71c4d06fe72284a1037d115e2aa857d071617146ed85131c8a115a289c4150a25197e353828f0cbd1ed603c802a8cf31b6436a87c90bd61ed446a87ca8cbf1d84538875e81971b1c06544578042115a305c7bb1c361e32273c0ab0f4d13963d487590eea12dc5b140cb9bda032c2de857d1c8a20f43f28e931485115e3ac8b910ee90c0e4fe87f68447388422b84a90fa9032e6f680cb04460c0a225c42d076d0c0e2be883d0fca3a4c25b8b50844716ac2e2838b1bb6066e41c883d10561dc461187a68197032c3658ded0152088c181844b0bae39142be819b00fa39f47168b371cf5112e2aa80a90896020c0048df114ea00ac5a48b470912121c72d8e06889719e45e043038aaa15f41c585ab0b8a0e247028e1d1bb6391413583031c1e1ffa181ce451bb62fda111c6cb1bda197c11185ad1bb9088e3658e451bda02a42aa80cb0cbe1ee41c6822316fa38b467c85d70afa0c0c2258df11a36182a225c5d71c8a15f401581771ae60982181c57d1c11088e6f680a90aaa1b2c065865f0f720e342eb844b04460c0c6f880091a3601d46cc430394ea149c01584e902ee35e401b800884472aec33c8223005607040048269060615bc2b6803909ce139421947ff8d4e33e23dccddb1c8a15f425089228cf305dc134465f8d9637b42be838b0b561ffa065c6cb1bda15f40138a7501fe032c2de85a7076e2314119425b97861eea119c4a11c8a20f40dfce930d4905f63dc84f50f55032e365802714ea03fc6f680a902fa0e2c06585ad076e23146ee40ff820e06fa065c6cb004e29d40548ded02fa0e2c1c685550bae08cc12d865f0a3e13a406580d301fe007c00484930ade1bcc56a81cb0265197e1c5857d1d26128455e883c84b7175c5be825b1272147c042856f0925096e71685d7004e009431f857d1c8a397467c8e6700fe3822119cded01521b2c0be838b0bae009c53a838d004a18fc2aa857d044608cc12d851f09d2032c06980ff003e0024249848d0ade12542348e6f1bf10f363dd883f0fa239dc198425b8cbe0afc1688e93107220cc579883e8467009c12d83b50ade08ca12dc025138e399c0e080d300fe0c0c01c417d804e29d42be825b02fa16b42e283b7079a147c24981bf81fe13a20bec25b004e29d42aa817d0bae06fc1c743df978a1fda0dfc025003a06fc2be83cd0a3e13a406980ff0012371424943cd9bb6210c5a88de682fb096c722802714ea00942aa857d0b560e240be8de9079a1bcc33c8ad50a3e0f7a56ac4e90196034c07b801f00120d6c0e3813287bf210c53e8de6879b39142be8e8f1ca22b5212dc02714ea00942aa857d079a37ac00480d300fe13a4131851f04d6096a1e6c57d07be0f342d587ff0a3e122a749c83d0d0620fa32fce451c5a3a4c67c41a58cbe06941ad4ad59bb62b5274bc78d050a1f4274ac297048d19e62be838b0b8a0e246ed88950fee) (ReplayFast.packedGroup 6 0x381e06a81a7114a381a704c4150ab1381e41f87bb0fee1c443c64d2789a2349a702ce7713a137f60a982b118f9069e0d3883e9bf3012c1244cd782a6335a6f8c14d1119377615d86ba834f1eec3fb868d09ea069a6e9c2b310fd35ce74587950f7e1d0c13b87bf059a1d0a5fec29b0d750c36186822b17f933d63a98bd989ea26225bec7d116fa1e325e0c0350492092c7118d7281bf074c00f4035806a037c02f4985844e26125bec9850ea51ece50b87d08a771b2c3d943cd8f620f3441443938832104433540d58d8e0352041c083190d08f63c68771047a1d4a183c7e507be28ca06ac0d5105506fe41481bf0f6100fe01f8876837f06fc52b40d5830603542e0853b1a3d03560c183070726130406a8e690a761b2c30d8e29015211b42758af38daa20fa1c9c18301aa0e4c2e68e1087270e4c41f497f98821e321c9c53b0f7603543658e2918820e4a490c28111350c1e29d81831ba60c1a2b2c8210bde2f12295ca611041146e3c684e18fee201c4ef8752860f0354734830707c237f2183c0d51cd2060c6fe8de50fee20843b8878d17b225fc3a940d583062bcc27085510b9e170c2e0853b0a5624d423686b70d622f0400f892109d2159406a8307004e091c224851a924310342af814d07ea00222b2c0dd09d203540128101043e0d72295cb7d030613842e18af30aa2359c5e082ad046513860c184e1056217345be8af30a7615f41f086cb0c3602a42b284c118e21af427e8d670a561bda2b2c8191241138657981830a76174c2658b7d0afa1b2c30d80a908da11c40298cf5055a13f467a88951ace20641f084e1048e05240048369073220e42b28d578c5220ca5becaf303060a6c5be85510b86173c5e08d67003e31c449a846d0d62133c6ab8307048e0534643800907ea03fa6abc29b1782359c23684cf126a31c42e7801f1aae05342af840d1bb9355e14d8c871bda02225bec18315e614ec14d86cb0c3602a45be84cb1b0a2b3c236847111da2c7c27e86f71aae321c6f6808902e2361a6f6c025064237ae0bd88d296fb1b2c30d80a90afa174c6f584c118e223b427e8d670dee053c5be4deb90323794490c83310721f94403862912412bce0c186cb15e6170429d8a2c9bd3346c58e4dd38b9a347e3658a2c98570dd43f24c2586621f42579c83f0a7632a44108839184a1fda29dc6cb0a7529ae02c82b3099e30aa4a6c28714d524a61ba8899129a11823eecaf3048d1cb609680088bab1ebc7018e328a7720fc29d86550152060c37886b10b76347c23684eb10422964419453b905620fc3ee81830b7620642e485c70afa20842ea88071bca1eec3f28771076e1cb45bf829b0ea62c7c29d87d112520a346e982cc8e5b0e7c4d1453b96fe24a40ae889f0a76234a2eac7bb0ee213042ea88ed07c21cb22eacb3f0baa1dc2396ca5311da1cb43e84ddd96fe2df427e84e901fe035408088d69ba7057418588d29a3f060c2dd8b3d995225f23eec7dd107d27864f088048fbb060c2dd88210306171c3fb8b3d1a3e1f7259ec7f706ea060c2dd8ca90afa2cf26e2c7f71b8a1f743ec8b5114b137164108ca906ea2aa26e1c005010d36660e681d306b5365624d87f08a5714ac7404d7984de1e22095c153025535ce0e980e1003d358e2be8e78908301844204d4b829e3a52665c57d1c2902fe07d8105017d33261548e2a998708541aa4cbf89ea1fb256ac8670f4527f62398b1d049605246b3456f8ade20c24becdd302fa380c2b785ed0662347c3df4647856a0d7216ac2d50dad173e00c8ad4860701dc00441838d8e060a16fc30308d9060e0c182df0b9e39142be883d0c8e25f43c689fd16021d4a4fec57d1c8a060c6f782df107a17442e7864712fa27f43fb84cd1bfe32946ef893b00fa147428f8bf7983e00aa4bec839104220fc415883d1bde39144fe87f712fa17646ef8b0e8c8f0b7c41c882b107a1f443238183104220ac41e8def12fa060c16f883d0b9e1744722857d055e2fdc6ef8dfe97ef15f44fe87f7122e308c02c8bf6996b352c6b34bf797ee359a62ec4bb0ea1306e25d874a8bb3245c6118cb5196105960b285d89763039407382488bab280c3c642df8d8e0b7a273c6ef0dd20d7c08f854e85bf060c41e8e450afa139c2e582df0fc9139e3538bb10f76139c0c18821105638f441e8e450baa008460d897d184713346484c1b830638f47228021107a15f46b38dff107a12ec6ef8753122e01641558bf79a9602a25e2ca030ee12ec60c18e450afa2ec460d85cb0fca0b7c41e4bb189ce060c410882b1c7a20f435387b912fb32fc3a946a79c8a25f441e44e78d8e060c410882b0a6e38f441e8e450afa32ac6ff86a70b963a5c3f284e709621fda5c8c10917610be630a82f90dd12bce09a8898946f000c02f46a5853a330c594800889cf15f418184e70d4927ee25587e085db0bb4740494d826a3322273c49510b22cda1edc7b1079b23543e342df896e37fa0b8c295074e0e8c6eb81708407080c16f43038afa0dac4fd80a88337072466541838d961b3c363883f1d2620cc273883907b6060c0a98af3079a0b4466941838d9620cc41584e7107218a472286c71d2620f436783db107e39dc2a8857d0ee2066c2eb89db0fa20a545e083031ace2ffc0c144e78b7e1dc43638e93107a1544722857d09ce2e443c6894d0fa2)) (q (ReplayFast.packedGroup 6 0x5405b414b8296156a78fc5810b1a1f6278ec217036207543324f1b855e354a78cc73b0d513c5e2cf87d89e2b165440e4f13906e164c40f4f11842a0d540c881d89bb3376441b4a47823a291a787c5990b361d72786c3a507c53c2e0b685789e130a0439b4f078a6e15a2782c5371cd932d6026847090b3133c6488059056632d426782b310b202a435f4f0389962392780c4cf181d3bfe3a4879b0f5e0c343fd4efd8f8e1f043de875b1cda1e4273dc4cb1cf53bee2e088a89df317ac4cc4ef79cda0e7c33d8ab49677128c2c58b3a9deb0ed47634ef3911a262c0ab801d071d3bc60b782a51ddf340c5614eed884e0d9c7634da39b462c7275ecebd0f7d3bae1598b1887ab0ac41ea4ee99762048a773c3af0ae53b9637886729d333a6435d4ee392ea00aa770c83913de1f924d2c9a5107d3b7e21684310ae53b7641c8edb904216543f24ed983de07ac2ba41f5904226043f241f183e207d42ba4ed78ae2199276ac7f5092e2012769c2b916313b4676388f3111615d2767c7f70fca1dc4410837512c23892434c3af10d1390e721881e9d9b297441f4ecb8aee15cc0fc863e87ab1afc1ea81ae9d930a945614ec78aee33ec2b944278856109c2b94ec58aea10bc2bb4cfd8b9a0aec67e487190721f444108871107d2f165e288209d870fd420d4ebd8f823af43c843078fee0c1c4104ec183aa056a31ec8070f4e18f43c64ebf800e262a75ecc050e7d3aee124801f1d7303941af463d8c7a1d4a75bc01303613a1671c8559081a007a3e4c8330f921e3271cc55d03aa1562592c15504992b3615d872889bf2c94742406980d2069c3658acd1b12137c71bc6c70fee38a46548eb689bf069c0348acd0d9e1b1c26f4acd8d961b1c71b81a7159a2b4c367864519b638e268fc6c714912b363638d1e89bf27dc15082ad056e137a11dc0450475084e109831f15993ade4e8883e9d6b05fc0d74e9b80fa0a9c74d854284230844759c16b035d38ce71987ba834f1b1c36781a69d6319ac33081ef043915be65486d90dae15bc2f68e029d5f08440d74ead8dd6322a5becb7d0f193aae75587d3095e1d02755c4ab09721d0a754c61d0ab13a9e1f583e9081e111a752c2b312552f2e3dd825b17953a8e15d892a9d43170c15881be9d3f227c47988d695bb0a9456e423d8f761fdc3c682270479388671088250ece168c3ed406581da01925bec22516f93436164878c8133002c04c432386463432314c82b104220e43f2862910653a762828503030e2bfa5d0cba10fa11c6638c87e4928701f44a14397882e0e5a74dc8f304c901a635186cf00d11f7629b85830fb92b4e3788ad29d330ae426a487f857221fa6f9c1531be53816702882a9d230c9403f88d69d1f012c03980389d1b183c4844e8b803600643104e07803205544474e05907220cc3d381f30ee137161598c48999f170c6fe4c4998fe3204124815500aa007a5d5c55f0152156a5d0c695107e31243a94aad8fca33bc3d349e194321562433c5bb174d14ee268850f8b9a333a23ec4d10b8e1afa034c06910790f362e28d52837f054c70881a5836206b40f5817e80d320ac0d283cd0d8e14fc5d58e05037e06941e680690a6e336c4104069879a1e0c29f8068879b20ac36383cd1c0a20fa1e6c7bb0de21b1c70385150fee0f343228673115e171c24a86cb1b8a27843f143cd900e1b1c41f87f70d1a11346f288670f4d06960d2847d0fda19bc36380c5079911f60d2853f0a76069436387f70fa220fc3378c08834b1eec0df87f7034a201c703850f155a1e3446b8067089a379428a849708f906963fb86c71bca06924e4c57f0bd22e820d2c83f0d1a06944e4822b0f22248c46a4e7d9042180c4194e7b8b9a1ae216cc7d105b21d4a0dfce7d0d8e06fc29f86c71cf614ea54ec669153a198a73ec8070f761fdc22686951bca29da613c2b909a2309a73dc7f70e2220fa73ac7531cdf21f43d346298c5233da733c2bb15a132262e68c889cbb0b4c16c4ddd907e1bac2e48ddc8827104c22341a58da6069446a87c09c5708540a88cfe9c4f0e2400f48e9888623a2023c695008e13dc22f48978be6050444b491189722442041c003010507ce2c581f296870abc5a148cf85de233a6ffc2951c55197e030865e954301845504dab80c2389a655c0611955182e030860a9ae321fc6d5485b80c2216a592cd71164928e60308a3885b31a5416c43778d220dda34fc0611bfd15a634f85689ab31a3464c422984523562587c061161d24be030892e9cb71a1c51549938b02264a6aac4191aa929a624f8a68926301844984b0180c22c0272cc17703c91bf603086fc923f018448f489d80c22272355c0610d551aa603086a891130184444485d80c2217217cc6ef05f125ce18f89729c5f0a544ab42238d46088a642c42d1c5d31be2358c8483af075c6374cff856a33fa703c6c71c0d2fbe415883310722fbc3f24e51905614a42c587709c9b201c3dd87530fa20c343d34e49881a187a5e5c75317961e3211ec23d104133de2f48cf69c8f19ac58584449c730f8424c4e338fa20b363a9825b059938ae0a98e951c470d3c0d84e219c4216442c4876a9c431f7c2c5875c9c3b38440a981b1035a083c0bf49858fee1f443c6883f0f7626143a94e07907e381c702c7f70d1a1b2c7024e1b82a63a52708c14d18f9) (ReplayFast.packedGroup 6 0x36961d48305887a0f9a01bc0a3128e382c2dc82b5001e340405284cd09a20dec20b841500122b0c03a803712ae092418285b9092a0b441728da5035e05b4196835d0de6221c5ad4da58436083c6d2802b1dbe13a2705ce0b071228d26d2cda5103e20dc41d85930d3d36962898da49f4715f42e58c298d3e20d43f9883b185220724a3c00f056a028c7cf84c7099a13444a38a6c9f3f04ac2e28e1c928f029415a800f0436172c6968cff025a3e6c44a814502a6131c26680a309a23e7c004837b128e29b27d0c2b512ad251e00785cb0886251c1f34f9f82a6131c26680a309a20ad4007807514da172c2218947028a054c1f3841714da086c33281af03f205fa536c845100e1fdc536883c9f3b03cc27688129f373e3c0d7835504be05fa7c7c029004a083c0d788f306a93e0615a800f160a0fac1f4811f081e349e44a869b003d251e15a800f1a4e01dc1d383a300f600244a3802a9a4f0ad40078d27035e33fc0968c7b154a01d40b5802b07423b8263dc17f0052009463d4d279f1e0d4c6938f809f333d2c41e4f8f939e3e0610d8f1b108a20f44038a6d0fee32c41a68cc09dc30024047814502ce06b2668c83b11121fd263dc3b9000a023a561c073023a2baa512c3a51a452726561816f1a0523c643787d08cbf16ac2ac41a78fa220e402c87711066197c4788821144a069c4e44a259dd633bc72841a780b2069a4e4c7f7102a13b45b08ee1100d23c602c87f70a8a14e42f485971a5e30ac77589c91055197e3e888390fee1dc441e86870b42197a037c06f099603be1c58b2a80df016c3f28cd10ea635943e888f1144a1e9c13b80ef049a37cc0a68771001611bc07184b9022e2cac1c2800900de00e2545ced90cc903be66887531aca1f444788a250f4e09dc02d801b18fe03bc3dd825b14fe08ac4408806944b016c14d890d049609242aa80ef08e923c66b287d119a21d4c02d801b092a130408b8a250f4e0a6c1248a8b175a20545b088f1107d28965128cd10ea611644af806d1aca1f4413b8117092a1f9454582b101321dc2545c6c70b9e154422c895f1aca33443a9805b04961aec2ab86f718f62a2a512c45912be130424a8cd10ea6289440a4d9788aa3e026b2c2ad16b12a2e47f882b00322a2a63dc4770fca12e42dd805b19b61f4408b8c7b0ab22bd42ad83850ee20534004828d001635944ce87a69acb16ec57a8cdb00320a6c12480e1007201fc77a88870052365c5c34c7b99b61f4408b84770c1a20fc63d85570b9e20545b088f098f7016c00d8a090f7631ec14d8d150f4d3346668801518752a2e3f2839f093e156457a836b071a1dc400a801f0b2230ec54587529877016c15984cf1aca0302506c67b1cd907be3358559005207bc50686608cd71564585866b141b0f644c349db90560dac506855d0abe15f42dd85e70c0620e46ab89da941b0dac4158a0d0ab2179c30686031072355c61d4a0d826a1b1c415857d0b8216ec3f288390876081c7cc87f71f1e3e5c38b852d0a6a145408b8753099224ec3d3827514191c5e4038b610e2d3e662e087e502aa1b1c40a882b155e31c453488069f2f1fdc7cac4ed1ac13e4e0c087f70fca3e4c3b885a308763e3c32483c10c4e0e645c3882b0d8a355a7c9ca3910793e4622788149f1f1f947c6c4ab0fed3e2e72e8bdb00d1397615282b71f161b3c3e882b10f1a1e9c11287f705761d4c72e87ba9f170ac415d8f89902a3e1e3c68753174a1fda6fec5cd1bf93e1668c881485b30b643fb4f838fee201c4af8c710aa21afa186c30d0f753e0623b8f7a9eff11dc3678b13144b2d845124f7d88ee1b3c1ef8f7b96c221f27bcc4ad10a13dde1548d529eeb21cc4154f738a821fda7b8cbc90ea53dbe72d87f698571fdc61588208e9f09dc3a74f6d82aa156a7b5c5ad15e93da60a8888e9ecf1d6c149873e9ecb0a3c4974f638b1e1aaa323c11d0c8d1a363d5868d1b9e116a7acc5b7139d3d5e36a87f49e571fd43f88b0f0fd532562d38572839f073c4144913897612b43a1462b923a38520b1c62b02c51da667f8707825a05fa065cddb10863d642268f2b192a3d2c06589130d521b5422d85e70e0e1da264ac8431bb63cac7ab8ddb1929244e3d089130f0d1c1e1b581530ac113ce27987068acf054c157824682c7058c2b34f3d82de2a7a78bc59f0b421d7259ac513108638543f9430f861e20d479e881a861f2cd4187876c9e2b206c2cc87de8fc33c5c78a87e09ec31fcc53787ea9a8f00146a34f178b263c5a6a3c3a31a8d3d7e4478151003d3d667ac87ec90a709e442948a39a22228a7aec2791cb53d6e2d48ec69eb321cc3f84f5793ea208a7aac5a11c293d4e4d787fa9ea31fb44d787ea9e9f3c7c3ed8d738b32205a3d5c7ab1ae61fd27a6c53914f52b566de8ad49e1716e47854f259e4a1f6c2cf88249e9721144204f4986b602bc1ab4f4798aa0d6a7a2c9af123e1d227a1c5b103053d066b78e789e7f18746ae42118546003c1084f3d8b361daa79dc1ff066d35f62e28d7c9e731aa43428eff9dfe1f1279bc5ab1c712c4615a8b109e6b05342af4095822e09dc04a4f33874a0da2798c01107cd324e34285931c290d2e1a5835119253cbe24a88e09e5b166470a4f2b905221cc41b4407880e0f02794c9870cc93c9e2cf8e149e4b161c2c687de9e47085c0a781b09e43))) (q (q (ReplayFast.packedGroup 6 0x7c7d0804b072a00241bd885714d905fe06582b512ae22f467f814f003e051415a800f035e032c17b8073009602c43968f8f02fe0c121d0c2f707b20f44688824906d20d46025800886970bdc45e8073099a0ad410d85cb0d8e153c2738c6308221432065c07309a2133424a82b5001e032c01d8f9f1f460d4410d834b1a590d4600782b5019600ec7cf807309a2211424a84cd18510c161bd802b07420c121a5c249019600ec34e818f006e0ad457588bd1a4e003c7cf807309a2125419e8351118e05940fc8aef06951a7601b82b515d6093c1a68cfe87a71fcc4018d6b13990d2e4228e62819701cc26384cd09a2125415a800f01963e7c1a588031ea61ff21a5cddb01ba1fcc4df883a81bb20844d7882a819701cc06e83cb07a6131c26684d1092a0ad4007804b01620d2c42b869d028a091400483a1005605fc0d7821b0d4e1bcc41e880706b20c84065417f831e1da40bf469d89a2133434e8cfe81bb037425ec5c51e350376039893f0162012c45e884301ba00a426384cd09a2125415a800f097a1a740d7816519fe04b412281a50de626aa49fc8bd108603740148073098e13342688495006e0ad40078f9f15d612f434e8165118e0cf412448bd806e0ad402a811f15d5210e15a83cd006e003c15a811d016e009403984c7099a134424a84bd0d3a33fc0b282450ed30c84523469d8436211445e4165856a003c3b481ae81bb01cc26384cd09a2125401b82b5001e0374025802b1f3e349c1078c1f02ca12f62e581830d4d05960d78cfb02ca110c332841707cd0596353883d100e032e36580ca81bb01cc26880dd02ca060c015834b806e003c15a80b7041e3e3c1228cfe82cb01cc26384cd09a212540b285c50b961a9a0b2c00f056a059403984c7099a134424a8037034a1a9c5fb8e1c834b0ad40078f23034a007a06ec00f056a059403984c7099a134424a80b11f3e349c06e86a70b96069206ec4c70a4e1334268800f03060694451800906f6037420883e6834b003c22183e706f60022039c037056a003c05e869d162200ec02c804b023a0694039834b02ca12f44218a4b127e01a40c1894694970d2c01b8b11023a003c15a85b91f5600aa49fc93f128f2d941f48ea7081e3c8c00f493f8b8a172c2e68a4a908700dc00782b5017a012c0398b11023a0d2c0b284bd034a016401d869d00120e941b38843127e17344a3493f806e2c4400782b5017a012c34e8059034a01cc1a5811d02ca12f400483a506ce210c0868b65086a2d8440387f7092e14ca421c069030603746898b64897b12f4248434b80e600dc49f8add001e0ad401b80bd0096016434e834b00d2060c4218ad5160a085400f843d07da0e247cc4b3591121fda582cadd006e003c15a80bd00b201a40c1804b0d3a06bc67f812d0012053c1d08d23003d2b7634e800f0b720ea41f5843d003e0d4e0a7821519fd0d2e01480371622047415a800f160a173456e86c106960d4c6fa8eb4960b069401b800f056a02f402580590076251c56a8f1b14952b5615a800f043611040d78cff07d604b41d080089497210c353c8450d4d251e421857d0b8a1a9e34f88431bb631ec3f94073806e003c15a80bd00b21a9c0398b5e8d4f00dc588811d001e0ad405e804b0a4e059425e80371622047471d4165828a059401541a5801e0ad401b80bd0096016434e839500120bdc588811d0d4e0e84015820f0d8e069469681f71295069601b800f056a02f402580590d3a0e540048b11023a0e84015820f07460e940d288f3149633f453641a5806e2c4400782b5017a012c02c869d072a002408e83a10056307c10783a3074a0bdc3648f490dda210c0d28153108a144c3628819166a3d2c4a28ad50f6d069600782b5006e02f402580590d3a0692353c00f056a00dc05e804b00b21a741ca800905ee1a9c00f814f1ba91a9e1bd83e907ca172c6e4469d856a0154052c11f160900de01b85d9014a01ce2e686a6806f00dc039805908e2308c20a8cc880e701cc05285cd0d3a060c2be80671086251c3f38a2f0fd1251e4218889128d31ee4a28f9d08bd251e4088a2f10052516227844d0ff10e560a281a585ee3752052c073006e0ad400780a5004e01ec03c811d1c3a33040d280071a0d06960528037056a0474582800f00e601ec03c81a5020a091448c8cc11c3a239453640a580e600dc15a800f014a2c147c08f9f023e23941ca802b074e0e842108ee107da000c03a81a502fe053c0d7801f04360e1c5364395806e3e0403982b5001e083c67f81af028a05ac63d8077097902960398037056a003c02c804b00aa02741ca8d1b014a0fa41d083a30056023c1078eb2872b001c0a28e11128a00ac77083a71a09029668d837b112a007c10a8f9a80e700dc15a800f0b723eac039802b07523e041f5804b084a23ec47b808e80e716e415a800f1a0200dc0398105023a002458283a500aa0fac1f4840f112a330c00f4037856a003c4a385b91a0200dc0138fa71f52225201bc00f056a251c2dc8fab0146029426384cd09a200ac1d48037112a0e547d2824e872b22542dc8fab00560ea4705897b011e00144ab839506be0f9c22086f2806f251c2dc800f006e36927d5c16d041e06ba7d4c073144a00227d3c0a3128e16e415a800f1a0202941278f8f005601cc082800906aa0e947d2c18f0aed) (ReplayFast.packedGroup 6 0x38408080390c3a007c2ac83891caa2acc093c029043904062ba8ec51b95038664a86331eb500e62d78009009e006c3758081199e15c4070829b056605e4046802903e200e406680cf08021b442fd85e481c315c4027801b0dd6333c2d78e07114a2fac1248c7f01c2353401c81011ba6255404681f71b0104061da8c850052109c274821d0da217ec55940818b5e002449e810101023b1c0158ed119f60eac76c81f11e52183430e85fb009e2a7409386b5090e09240708038824f16bc0278e591d4a229409d826b024e1c3417783278da20b3641f87d1059a2a8a177c2ef059d049e01c848d019e1492040c5af127a333c70388a5004a020410e854b048610dc4c38db8820316bc00488a50aea15dc31a81e50102227c121861d0202049a121c0c717a1049e2d78559075624f47528ccf1c0e22944c38eb10dd6049c121813a824f020426086b509060e3c00d8127021603445e0410181020c9c194810902021b242468039092a00ec163883f162630c43fb454b810215c40bc85831885151e31785af0ab239cc31a863315ea381c1b1837f070600ac2bb8015003e05e4486829b1762152c2a3896f010a160e08488d68a9701e42a5411980f204642a5c055016d151e514837f09a9034e03f80d311ae00e4201804f082a007a27bca970c9a2bd2121cbaf127a0534121800909ee3b1c01583ab0c6a3b6479444f78102265c24644f38b9222e2259c2e3121e009c6a2412381ce03dc091437798fe0e1c48b41c5838a3a8c1bb84c10d7e0a9445c86ed0d922f2a117c48f0916041c117448180a20022170c6dd0ab509563e8878d0f4e09543dd420989820b820e2c2090b8617342db857d0d8a20e441087e5105610ec4198d570389114e2758c7088973a0400f42e389820b8a1bbc4c11cf62e7c35e8f010b8616dc15882a505c3017417082e389022242170c4c1045e009c083890f1b0d08be6a2808708de00142838390841317243758b9e80bb11c402e8033000a2244225848e828301b435084a3145d036e3a98271044a0944349822d0a8a1dc415e82c1027e27cc11a82390fee00ec01e80db028220e42cb82090dda20fc2f78a0513d508261648597027e1a4c3298b6f105620fc5b982e10bde1f944f5854906e621da0a0c3d90de21f944b088ef00162404415404784a208b4410883f0d16011c41e859904e639e2023c225104220fc3458141008e09b416e8235027e1dc42e486be808f09440a0803f099e20841dd87d1008e20e46578c4d0de220ac4ad89a316ce0e7c4034047907e050401f84cf10421a4c2ca85ef008e11b41b589eb14c61dc45ed882a82c72b8440a4047907e20842f78595044a09440a0803f099e1a4c117804710560f8429b8a03112e298c0b189a706d610ec238803b046e0b8c104864a8477133c65a422f89d620fc41085ef028200fc267869304de1dc45ed882b0c7608bc36d414190421a4c15d82b9054e1dc43e887a7027e27b450787bb05ba04e6364883e808f00fc2678821077632bc5ed88391dba1dc41648833111604fc34985ef13d615241b5867d172900fe41087f7007e20f425886931e5900fe1dd8c2b0fee20843498f8d007e011c09f813902821dc41bb87f707be113c22988151f1613243a98045096613dc279404790421a4c3fb83bb18563e3401f8047113225842c1877110560ddc33f83df089e20543678f8b0f7613243a989f3047609ac16d899f107d0dde230845b008a13d46ee8752808f19ec29c845b106613d4445403f9f1a0eec615882110723b743fb898110661a4c1bb854b113217c42f9867b008e00fc23043778d26050445185470cf6011c2308377007d228e2f7888b8d8a20fa42fca691029210e30e814b003d20b6037880382aa007a3b4c5590d621ba2353c60d1ab9182e305883c8d3b11642678b1712bd194e09f82c90c762dbc41f43d98de2239a1ebc4bb1ee2377a079c0f3102613b43fa43a187ae00521cac5b70d750dee1688c3486a716dc778434d8d2224a21a5cc250f750c167158e26842b1b1c5b041c9835e06b410a815a834b23ec42f8321111505fe41e82730d51032e1d2837f07cd01ce00f81871211018e00782b51f5600dc10d8d3719fe00ac08e8073003207540e481d302a23c441af80bf020a133405b80631a82032c2b883d11e39032e1f38653168901ce007803704360ad469b8cff02d201cc08e801f02b6032c39683a506fe0f9c0bf864706be041407580b682ff196432f40cb856a0124561407380360074221815b0712187476b83e6806f0ad40078037117a032c2dc8fab1a0205fc00f8073043634dc67f83050056047405b804b034a0e9439643058886369431984170cc901ce03984cd09a20c146ed88bd02fe007c01b80cb001e0ad42dc8fab0696012c561802b1c162bac34e83a91b4a228c09a8417069a06bc1a982d105ca2f3c1ca85e506f50e561a982d1001e032c2dc82b51f560d2c0258ac300561a7409a8e0b00e6134418284cd1bb618dc1bdcde7105a37621a9c2b51bf20d2a1a6c34d04910d2e06582b5001e16e46808009117a05fc00f800f019616e45124305917a05fc00f80cb056a003c2dc8d0100e60d2c1d08fa1009600241d2837b07cd05fe06585b906a5032e03984cd09a2032c2e284950afa144c70b40cb81960d2c45e8073098e1334268817f042a)) (q (ReplayFast.packedGroup 6 0x1dc4403811714a222443f28067097202621f8c0f118ee02042d788a507e2100c3e88807022e14bc29884b9086a27e43f243f187e2100e07882b30ea50fc62d788a50fa2128c04089e281e3020401c85af114a267c0788ca907e2139441f43f181e2267c04080390d9a32a41218af287a305d40e5cd0304c103c60788caf0b5e04ec260899f114a072c5b0883f09ba1f443d383b58ea60d9e1a583d0839704ec65785af092a020445281190fa103c62f885af114a1f44040813b195e13040788b61092a04664f1875281ff12543d388070ea6365c40a40f1827632bc2d7899f0072229407881cb0c6618d43178119000e03fc015430d84b61f443d388070ea62ccc44040ff963e130458e84670d9e03fc72641199636130458f849500122e240ba86cf023217b20e5cb1f09822c6c0e585750ae61cb464283b5048e009c12586cf18a6119c27441cb8982001c2b9857506c60ebc0e58527163e27f423386cf07e213a20e5cb1f098200940bc80ff08ce27f2078c039027632bc2d788a501e1066e3d3830d100d03c658d80f113fa00ec0e54081807216bc45284eb0102243414d854b195e2c6c26085f3163e1854013819b0d9603fc0e58a751801072e24a87d10ee21d4c4de87e481ff03fc20188d68337020414d80390a9617cc58f86150b5e32bc4cf88a50c96340c192817500122c7402d86d1040218bc30083670bca066c5e781cb048d192e48684950536234c46b817500ce2c7401d865309de1d443b7864b0f9d194e3a387c30ec6192e14689b88c772d3c41f461581020a6c01c854b0be62c7c2d7890d098232bc0448e9f04ca18cc0ba8ee7001117ce04085f18b5e3bc2120cb1d0066368a040c0810562267c41f85af010222e412084cf00720ac44cf80f30d9e32a445286cb12f90ca649187a484830204158899f007216bc45282410f221e6c3d2868b09de1e64367878f06621b2c194424181020ac44cf8241107e13bc1a5c6cf1029090604085af0562267c45287d1107e0f443a941fd8016045c4ce408189d6152c120883f09de2054275854b0be2020409d82b30b5e229412080390d961b3c08cceff0d160d2a040c4eb0a9617c4277813b056616bc4528241007225ac53f8c7100a6016c1b5800918ca25d462d80f1072224f400e840f1dc60874332862f03fa20243b187d702322d04345808083fb1b3c28f81fc8be316bc452854b0996133c24a87d10f4e1dc43a987e50d3a2ccc5cd45ed8ea21dbc3e787a5100a1f8c08b8277001626721a5c24306950c3618687528b071e643a387c304ee160a2cec00706c625a2120c0390b5e22944cf8c330dd6132c2ca82fd04821b8c5d68eb1081e11ca2cac6eb0dd218542a7861300b611cc0ef80070721160e24a8a730ff21d1c3e18763165a2e6a2a5cf970905151e3fb84ed10291216115871a871f0e3c2418c33098a125401c86c70fee205424284f78d222082242c44f1856116a241c5af00722294654848301e620fc3e888d50daa1eec3668242890716bc45280390d9e1b2c200cb3d107d0e3e403838f0d92100401c883f0fee1d4c7758c2b090910061c786cf0d9203cc2d788a516c2024475e80911b9e278a1c7c3df071e3bac20084618d8e1d4c6e78b611cde201a200c5af114a00e41ef838f1dd632a43d584010e7a1cfc6048750880320fc3e887a707a334543dd438f80720e3c159899f07970f4441f438f807216bc26a8c3307960e64100838e87970f2c1e8cca918562aa21e5c7e30ea21e9455a8804864f0c9c4a287e6871f32a4767432996aa1e92121cb3f107d046640488130bda2032080cc3108c21f8c1ba881e81c3017c07686e881a70dd42ce8d2e81031674598403981a632542d780391c220a6c003814d175e1934070860d111e0acc2ae88a500de0202070cb9f150a2232069c0d30b5e00e40a6855d199e25d400388a50d720f2c4468b9f1b360ed43198dc081a700e40a68baf0c1a16bc70882b30536223c16588a50d6a19340698a6700b629fa069c2cb01a6016c23740d38aba02066e7836b107e1e9c3fb880707be1d4c7be84f50d1900e62d78039000a090c040890d05363bc40698b871a6631841d88363075e05dc26a80150ab200ac08c861c81a7040401c864d0a8d020601c80e1076200e407083630b5e0e64166824301a604ec159808081c316bc64a84f701c1034e08085af00720b3412184d5000a229451a85590c3a193402a8d3302f2009404780d2864f251456342cd86fe0e9451a80e08487040401c85af1c0e0d1c1c2801f0ab22cac02d86b5047f11cc0eb8248820300e42d78bfd139e03841b1855d0ab2183c41680390b5e273c5fe80e1074a1ae44b58ce481031f943d3880707be2ad43a940398b5e333c040803917fa1ae4070810109960f2c5c2823e8203366c1da810102f23b1211fc5af0012333c01c8bfd01c21aec13586b9125a020470388a509aa3a3400f83cb07520f44433855d047e04040158243020a2b7c19341019db2258a070c9671929034e1598eeb1dd23c8201cc6eb010216bc0048ccf1c0e229401c8027004a034c06382431d1e041403f81790aea15dc317864d076a06f42ac82ef07961b4409d826b0599034e01c8025004e1bac04085af0012333c703861d003e15641c4840b076a08042bb81791d22034c3684039810216bc6678e07114a) (ReplayFast.packedGroup 6 0x35f20a1c14311023a1a1e9c37d07c50e5e3a684a91001083e247870d0915077e0d184950d322cda0eac55b0ab2055446c41a39226213a0cec5ab032906660ea8158832b3b7c76340bf8b5a354a025c935101100ce02586cb055216dc35f84950066014c05f8605195200740798df50bce077c01d8f57195203cc4e18814817f012c01982a9048e2bc40ea862480bf20fc29186d48097012c01980530bce0bd45f486cb195216dc464833f1b620b4415486bf092a03cc02f8477098a20843f2895f13b2205202fc32716c21b5c3a887f5100a12743d2404b806600dc02585b71d4626e2025c04b05a2014c01b803300be2fa405f8195123a1fca0cac91d13f502fe05f87e1107502fe2f38ca90dad012e1548199009602fc6bd80088187202433f880e817f02fc01b8033076226e205fc2a9017e18dc0ca8246817f06640258053006e00cc02f8be9072e0aa42ef85730af615f42db816d02d2067400480c3005602fc1ff84951ec2334442081a2832b15cc0ca857a834720d440e84f114c106661548248821f0c74015405f8036006417a8055021e1892019c03303321b1402f419985ee0aa410d86ef0a9e230c07484e680bf1b7402f40c382da0664523802a80bf0aa401982f700be05bc47a8db11c5e3a5404e8d0303460d7a02fc0530bc6017c2d685130afa0aa4019803705ee255c123803b009607540a280090c3e392420b86c706d20364727884107a5017e02f82f719a5017e17b82a90d92083a019c2f700a60aa436e805f12ae091c02780330c12153c6e886c90186083e242882f06ae083c0c7899f8aea3b1431f482f81f62aac768448586be0d640c78c750ae9017e17b82a904921b7417b805300be03943628485118616b455c448585ee0aa436282491aa6017c55c8bb11185030e36385e31c8a054c2be85b901861212408c75304fe1e9a242c81d0f4620bc40887f3090a1eda061c0c310810ba659782e8933b124c24683ab09b524d62c9880e85d30ba435447e18fc221022f1c5b70bfd014e154844b082e103420c893500a60bdc123814500123ccc1b4846d01b2178c53885ff8dda23222f1c2a905ee2f744de40538896105c20c8935146a0aa40298169028a04cc0d485e30c3506a62d9821b0351014e029844b082e28d420c840d0552002479985ff08da016412284950026267c4ce85b31831267e15485b71c4623224cec99f1079014e1548249048e014c0a2899d001126f62db84d8933b0aa412381450492014c5ee844b082e28d420c840d1e660da423680d9133a186c4dcc6cb16c220e43f2863b13de201a4cfc69f0fc31f8478a499d855203c426c444b85522d6444a844a8447088c70a45ff8552092466481d7082e11ca2fec5ff0bfa17ec6f78821132e1e9c317883d137224a44cf899d0fc926e62ff85fd0bf637bc41089970f4e18bc41e87d104f2267e41e86a9125226e46ef45ff8bfe265c3d385b30c5e20f464686630fa207fc13c86c5107e1b344cf87d08bff1b142ff499d84fe09cc01b87528bff20fc37a899d0bf62084749883d0bfe24a43f245ff8b6618bc4cb87a7107a249c2ff499d8b66086c20489970f4e18bc41e86650ae6108422285ff80c60dbc3a9880704fe288a204c62f003a17fc3328409133926e61b787e4934f201c46e87f6933b1b344ce85e4933f1e9c5ae87ba933b2f3c27c499782de16cc27c47078b92133c64580130e0e06ba4bec6f116ce20ac23b86f10ea625f43fb895f173e1fe462688eb0b7608243b8878d00ba2084734836b140125f63788459095e01a440a844f09da2e943c68a8519b61f94519882089e31fcc2788810924f0ea45a248c19e1600aa370c7eb0b261fc210fc1c7043d069e3628d61100e20f415989270dd61b7c3708839192209243fb88c1034d25be14c854292d71a0c73c49698b3239e203bc93d0916123403b807b1dc603624b3c4b70d51258e306892492b704b40bc49559ace308a4a3cc91122e10546a849458b321aaa49fc00f127601f44f380fd024924a62cc87aa9247179c6ac490985560bdc1ac49018b8a23fa477c2ad1175239e20b846c91ab0a6c12448c18a761f9445ec43b1a3122e626083ab0b6a2944451cb5f1d4d22663458b26912f045c50543a19d4a13243468ce100fa06741d084909103071c0d548778b922302416c5af04011fe626583d88f5712dc70a4791856203c23c7c2bb181e1afc2e486f68e8f11c420a8a7e8e0f1c1c0d8472d9d4e10941f544f58fee13d441f471b80f601dc77180088e1b12240838ec68dc73b7c7638107091d0206078808105360e3a36dcd9f06a90c3626082b31876016418680bd01821bb460a468d8566284c2a180fb1dd119fe3f4881301e62982329cb870c97350c2bb463588a20dbc03d88868c2b1e9c40387f7093a1d4a2f9c9f718ee2eda2f8c03b00b2117c3fb45ed8fca12e441c843b0afa0f243b843f189720fc22a5c2a50e5114c615482ec89cb1bc426782b916ce309c65786c3189a201c3f2882b0b761dc41cf8f071041120e53f8471071a1442201c85314890fc621d8c0a861b133c61d8859122e324420a851083232e1c1d884370b52299c09681911de5026607882b305620a6c2d788a50ea61e9c04c84a308ee08ac1638f7e84571e9c3dd822b0619026620183f10a2a1b4c07882b104d616bc45284830fa2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18342dd86eb0cd61ae20f7c66b03de156a291c4c50b6a0eac4368431041d084e0128212877316f4746439584c6237c07c83fa838f19941a7866080eb0d541ca8019038e0b3c3678aa51b1e01d406b43959b22098212ac64b0ae5017e02f87f70d0e20f210ec0111145017e3fb869110421fdc34a805f0f19074615881531ed606c40e8897e80bf148c12a894d00be16a42e183b9002a27fc376868d0d8a14a2017c055005d017e4a68255043a190c75280130bfe258c14d805f02a63a5417e897e80bf0e544b1829b04aa17fc4a68ea518fa020c02f836b043a1dc47c987d0872b09542ff839492c709542ff8963072b1b1c1ca497f82a6304a4b1c2551d4a253400986c51d4214a24a6c255043a190c4fb8c7705360ac449a86c51ca20872451c8a3091524d626285c113f20eac21b84251d4d0e5610e87f70d2a205427683948a5308743218e210a5119be0038df08bdb13b41f843b98772170c2d4857d043a19bc362882b0ee21e9c6ab8c10877309542e1821d0c8617b447683ef0b8617042d483b881c3091407045ed8b52170c2e0821d0c861bb41dcc7530ee21f444ed85ec84ab201c10e87f70d2a24d42d483b90536311412a8f95092d0956128825515590ee610e87f70772374c12a87e4926b087432187f7126a25343628e051cce0ee24a6c0690d921bb441587170fca049411949358fee146c12880690fee2054415871709da2ab4230c4610ea524865b08e4092270ab46bf421d9072087427b87f68caf0bdc2a786571d72092210ec21d0a4524160a08750843b24143fb86950f1907be0f781cd043924163fb8687107a23664b1860d19b61bac2dd86b91c0e19ac0f7821c917b015414c8248809f013c00446198c323db245dc9771d6121f64c586bb057a2ee43298ef3075e3952394c15d0741192643e87948a17168c32444a78dda2c0a23fc2b10e510c2e4018246839317ec5c741bb8b6e3a8a0d9c50b08361124014842503761792099c5b3132e05bc253878d0d6209ac15282a30ea604cc1348067107a01842bb85750732221c0428807095206cc23f8455162506ce403883d00c2208434988330a72089c0d9868108aa35820d9c83d11c220fa099c1c9094e1ac414e87d1054a20f413588210f1a1a4c0b785b3061615dc2ba8ec51da22ac43dd822705a621d411b81350076395c0d981328d6305bc2d98eee894f05bc2d982d4839305bc2d981c905ab0a5c6818db0839316cc0b785770762201c1d287e50aea221c00388210f1a07243e882d5107a129435842d58b6605bc2ba8887104215dc1d280070392129c19287bb0f1a1a4c4cb8ead107e090c16a44a78fa21e342d9816f0aee0ec440383a50fca15d444382670ea6129c76486b1988e20f2133c2a304cd07260b785b304360a740e483210352004c6af8a468c6f322c37887d1022e3ab441f82dd0b920a940488d850026176c31b883f05ba285441f8b4f026a226c55146379e7606c22edc28b04e20a0c41e87a70fa21bc4645414782c620fa028c7bb0a8a176c45e888b0ab604d402887710f7611640a387530d6224843e841478f760b6c347855b026a01444a6877080a31eec22c854b0f4e23642ac855b071a0e1409a8151028e007c004805108de13ac284883f113618dc45d48d98f7615142ed88bd8bce39f4620883e917709c43a94881899634ea427c6bf0d7a171c37b43a19d8a15dc5c48e551d7d069e034881510560e844038a690d461f9426881a687430a9c2a18ce1120a0e8228dc6c7102a11dc22c86ed0a361f944278a691055213e2d48e991155146e363881509da11dc22c86ed0b8221fc464851a9083000c4e28c61085e18fa417c5b9054a1bdc35d480992fe1eea396c5811cf11b0e26782b300b202f235bc3b31dbe361a358c7f70cff133c33f46378fee133c31b867f85721afa31bc06f0f661e32312c4eb1f062d3a30ac2b91175178e32487d0892f1d4c1ca86c708c31f44226c117095e0f565b0852e87730f7c23043958f1a190c1ca87e5024a16d477584c5075600443968572872b1e341ca8ea50b5220844c08b6e872b1f44195c3f10ea509566b088bd100d08560348716824b173409287f709961afc10a81250fee36143d385cd09961ae437681c5157e201c15d875300da1b2412a422182822052092c4591cba1b1c22c8acb07be08543c6881516c213b409287d10dda1b0427042158b9a0ac45658807042a0e543608c890d861d4c3d3849509960f7c0348f7a842b085478187f6842b0ac4565821505622b2c4038497089a116437687d1044201a440a84ed0a760462092c459065e0cac0348acb1bca201c1ea86250d821bac5e684d1001e17347008ae3000a049401383b91d4d0f5640a84ed08b2178a195c459163208847ca842884432c6456586c90c2a03c477585cd11ea36c40b78c9b020a053c195822103f60f542bc462596d63974565461f9596004a289c513102918265d288148bc7205422784288a272e943a944f18fa20fc441c44e78a0201a202fc5590bce0a6c7088153093a321c4868bfd0112130436e806901e6017a24ec29b190e00940828dea87df132435b84c119d216a403486b1010633746f68c87001205542aa848706d20fec1f788d31b220d721fdcbb102410fbe18c8dd7063e0fec1f78d9f0da22eb475d44858d9634e42f243ff8716) (ReplayFast.packedGroup 6 0xacc2678a1b01f208ec48b808e90b3016472f480b80fa0b8a3fec4cf0d7d1fbe0b0826f0b0a28821bbc37717b91f06268884e8f2f00c41c586e7030e015c23a477d85fe09223b9c5a916d2079e4558e670b522e34267892d10fa079c1d047558762083a329c0070762194a06cc2a7099224ec4318755165203623aac4c910c60ecc49d81091d351cce4c783210aee065412f8dac8dd70a345cb40d981b2122455d46bd82123b42289c5b50a251a56365854a88d30714234469180b23032325c64b10d51a1e03488590ea61e9c3e882770d8e20fc33dc6cf1c6519c6265884e8c97158c03486270a96187c3e886c70b2a090c41f83311545187e2e482b7189a1bc410d84cb0e0e00a454e4573898213ca2a5c34f08021b1c30d854b0b9a02a42b9859590421a2c41f45738d8e38a45d48bef100e34a4638454b8d8e0d3c2b982b7080211a437b88a90a9515ce3638401069e11a435f84cb0a972fbc403446989822e7c35f8449856e1bda1a7c4010d8e16dc291854b0996004c2b98791139e0ac4680861b0dee3eac1a781b108920b4441989a510411126527814f001209246b3805b08d2007c43484491d850d3e1a7899f031e091a2b9c5b70802152c2658523002615cc15b8ad30d8e16540d881351066208441f8edd13ad1656200854b0ae62b4c0ff86c71c52132c41c87e51dba26c20adcec102b6007472345738d8e14ac41f454b8d8e2f6c15b883f18f214ae3e8878d0a53090c4374523899e0aec5ed45138a4623da200ce3715a61b1c367840086eb017c41f834989ea1b52180c35f06ae03ec62a42d38fa21dc44d987e483eb1fdc41981f510710a0e1d88572847b03ac0e982450601082641c852b107d067e0cf873f1e121ce20cfc19f050e0a0c3ad419f8eee0a343aa40e181c208240cf81c500d2170c7518f8884130a94565854b038a028c0708069094e170c751847712be20543a987e509da13c20cfc5c31d463a84158861e81c3129c2e18ea3038a028c0708b870a46004c0e8851281c30eac0e285c3076222340a98ea30a25028e375819f047a16bc1ba820905a622bc05186c90cf61b1426088191bca038440b87b10a521e0a070c6c704121bac16988af0cf613045b0823d0d921b140cf8b7b01460dd42e387e50b5e20641a4859501c21d2463987fa8b2b384c3d643498e7231cc3be40e18b5e379429440a384120b4c15086eb115e1b1c11e85c9033e38bc2ca82f7136a0be4656889f1a7e028c07042d38412192c37582d308ee0d244af88ec86931b2411e85c9033e0d22169c6c905a5160e5b08c728a531a4c53b42d3833e08f42e482d306921bac10483750d8e08f42d788ed092a2d8441589e5100d0b4e11e85c70fc9082616985290412192c11e85c70b92067c67685830fd61f4c3af87951e0a1f9a2c1c6eb16f508261048529847a16bc41542098f4e082433d8595047a16bc1f086c90b8e17244cd82090cf61b242ca823d0b5e067c362881906ea171c2e485830d0e3bf4294839f0ce21cdc399873c8b2b1bac11e85c7033e1652343c8190d0e39b440346878ec229ec3ac4583847a16bc33d86c90b92160c119467b8c961fda104c6c9047a16bc4158a810cf6192c1ba85370412017c5448794841319ec29b8a8106ea08f42e385af033e08246e686870d221dca343c23d0b5e171c0cf82091b9a19ec29b8a8106ea172434387550d231a4c3404687847a16bc2e3819f0412373454081610d0e1f543bc87ef0e811a1e11e85c70b5e067c104867b0a6e1a1c736877c8d0f08f433d857d027e09bc3a98161143d19ee325823d0b8e16bc2e4819f0eca1f6440b87eb0f361d241048ef70ff519ae13182611672000c0bd464b847a171c3f286c7102a192c0cf88208c97116402f84ed150d0dd6363837503dd19263b1844f0ebd0be600e80190a1a0be2070ce2f0cae0384553437586ea192437586c7115e130418346498dd608f42e383750c9213044768b7f0b5e017435e82e300ce09ac2e487e50fa21dc45ce87528c931b1c1834375847a16bc2e486c906ea08ca117c48b091e08bc0838d4508e114a63e087970ec21ff439987ac86eb1b1c11e85c70b5e17240cf86eb06ea14a42c1877d0b2b0ab447582f70492119c2ca45838dd62dec11e85c70b5e067c2608a53041114a633d84550fae1d8c3cc8e6d10150dd63758b7b0d8e08f42e385af033e08b41048307900e115440a42d9889e0dd42558a9085a708f42e485af0d9208ca11ec19f0dd61ae411e84c105a6322c54b82d885a71b1c37586b9047a13045b084cf092a1aec35182d305360ab42c1880708aa39d2169c19f0dd61ae411e84c10d760b4c15082d98d8a1b246b0878d1042201c41987bb0f4e1a4c22a8f4c85a7067c3648348847b1bac35c8495033e08f426484d10fee35842768306847b1bac35d826b0d9208f414d8a97055a020412d87bb0f4e1dc4547882a847b1bac364823d11a2322c540878d0f761f4416982d88a273e1c6b04465804e009432043498f1a20843dd87d113da1dc211ec19f04790b6616c878c864f144c3fb42278f76089c3c6407f80fe00220f7cf910fed067e2dd86eb0d72125429485bb0c1a156c0e6855906d61bac36388d90d76067c0ab81ef000e0a8415c83490dd213ac232805f12e213145b083270c96116c32487e68c97017c22d87428a53)) (q (ReplayFast.packedGroup 6 0xb244108b870aea0ecc0c88173004a256c17041738a4a00ac448817306051bee26482b301521e3443886f7115502a605488388beb21e43dd42058b4608142fa89b0872b2ba41e3409785921dda048c6fb106620e405485a9104214e42f485b50fca16dc3b88015012e1b1c40a857d01a61fdc1ca87530122257c45882d28123145c0484395899e22c43298d0c812320e43b8809112221f4437682a11a1a07b61ca81ed06420fea37dc833107202a42d488210a7217a42da87e50b6e1dc404b86c70afa034c3fb83c316c2201c183849f13021e340478e7487871dc468684c10fca10ec3b8801504761d4c117800b09720f0a329c2b3144102a66ab882a812f20cc41c8d57105616a4410883f012e2d3c52c4097812e15f441988210a961dc43638595107e38a471f85390a92215409a89b50f19025e32988391aae20ac2da87e50a961dc4363861b01521e9c68f847308da00ec24a869d099e1d4c005827b012d194e41084eb10661b1c52c883e8a6b0d1473c437b8b52194a1b8c5a90ab1030e1b8880f09821fa4421805f1306030c406437189921d4c41c849509821314264884306e204541b58c2b174614543b885a3001613043fb843b099212545d28c31078e1e3401d8399053633a446a824b026a124c47c8dc70fa20da41f782f51d090dc63e98741174a30c43bc803b06f6235208ac05f0df61fda061c4c9098a1d4c24a8763101e1f5c2d1843b0792210c26484c50ea6125440787d7087614d408a83f10f861b4c26080c30ec60dac1b8886f0efe1b344c482871342227e44d87ba90df210c260805f07de2782421c6d3098213d2200cccf0d961002231c32f107e1a142a28e15135e118c655859310561e9c09988388ed3281c508842d1bae150a0f6c2f703da091a2eec24b02aa1774124475b8d061a1434487cf0f8a09143bb46b58716170426589e28d670f0c5c3445182ba2a542ad4245848a0bfe55782fd08a10916122818700b60bfc63542458d6a016439f86b308da157c2ac8153048a1d6c3b486e90f9a26a43de85bd0df11ace35a80590e7e016c1c6838b175a007c3de86e902aa1864123857d04d61acc51f87cc8d6b11bc2398495071a0e2c5d687bd04921ba4126826b0d6a054c3e689330eb511465578155049a2abc0aa8509030e11ac2af4195915a29441d581070329067622884c700f6067424548238b520d1c46c88430099050e0b481428f0b285c3c643919a8a370c1c884708d1716dc47d466b95a620843b887a71dca16bc40c857d167e1a2c33588230a92280c36b8135136e1e12335c7a71dca15f433588550f1919ae3d38ee50b5e21bc3fc8ad30de20a841098e65092a130441587e5100e0e7c40c86d301aa0c641908a1b143e092c5cc815d113e27bc0448e1881ab201c41582a111a6235c335817b025a019c58a8bbb01aa0c1a229c36b08a529c62e384cb0d7d21be3d3847d899e0a9c73286bf08fa172400a8a210f1a1f4459f886e8d230abc34840bd86a21e7c05e43d387460f4a536c29917b929ae26086bf121a0a9c02e4a5394a601724f4c04d01790846263800f042227a408e893b16be00aa533c0fd005521e61388878949f3c7c6b946418cc62c2c3204a4b853603c2523c3b1076602147718dc6835305140d44a4585463312519c48f091601ec0ca4a2f8822111238dc3b107661c6a19dc89506762d1a514c38708e1288e6eb896e944301642678c3b1819287e0ac8cad113e022426080690da1286e37882f304320fec4d54a158432007a507c27d062d282e5ea87f68c2318446ae4a05882a0e423d6c5ad0305129625287ac94030a9c58c49fb826a258a451c4c50756228c00882b717b527e62f38ae08f2f2dd4267879693e73bac04749ef8536098444f81051a6927b6082808893cb04b40ab40838992020a1bcc3791ae1278e1f683e90842104c47f49db899e2e2a30ac4d10c29276626288e5002216d41d588a293af166c70a49cd807632724e2c28510b9270e2d681a5834a32824dfc59b0a8124fe15184c7127d26f62c9854093732fa40ea499780ae061c2ac838d070a265c00f49b386fe3cca4d2c05315e9267e0a68e18933705541c48abc932f052c02647558eaa34aa063c0c71939263e14e89c881070364041417d8da605f24c0c69314f125fe7bf87ba92c71a3c11a494d894614ca166c00705991f8635187e087af0f5c41e438f8f220e3a494c05f1551035e02f8bde80671e44019409589460252066c685125102063c880808013033400440c7818e0022068c0d1001101260248008809b01340044005800a035a001c00301ad021e00180868113000c044408b8006022a496c3a7098e1242357c00f0d5d23b640a87f7185a1f42402c8130a2e2012028c6cd00a122062e1888091a31b2c2f381469013234430185e70d9a202246fc6cd08ad236602b84cf01712346079806f17d103ce02f86030d96179c0798af283db0d7c0f6835882fb05f419889d10f7d2026404883e88932f6c22488aa90fb21f4454cbb91da61bda43ece4519f121b6580874a819f033c004486b9c22013c124486980be332a028c0510f191b0e2d087708d1b11ac5928d66861b0dfc78641ed83da367a06fc0531ed5020e03e82a7002a020c3468e00811f016415980151876023c11d8a6b071a2f7406f824a84770c344ff408f8d86) (ReplayFast.packedGroup 6 0x3640708c7701ad02a63e888390152049423485230fca201c5b089c6815320e43b880a901b306443f284cb0d322434686882081af20e445c80d881531dc43e888390152035c07086c91d4a096c09b875281c3233426087710f1a0af41648513104200541bd86b701c20c0c050846f0dce052c55740e18982224429280fd132e02e206bc771100e2d8406b878d059220840708b1b0f2e0af2070c77101b306443f240d793e61262054cb9f0d72201c5b08495099e39d204bc6c70dda19cc33f8b9f01fe1ae2041c833012e035c04180d8814f1e9c0b98832810711640f7805f014e20ac041812501c220840d38833012202a2070c083024a029c22c854703de0384403851b1c0a33bc23040e1824a11642628e05121a33bc21440839066029c415853f08b207bc02f883901221f9431487170b1203843b881a7010630443d341a78dda232445987c8814f11642a388390122029c3f281bb034e1d4c1f887d10dda23247c441bb88b207d20d3c7e5037633b43b881918a161f4206dc36b06e1029e0488839106611642a381911042049406d8f8909a233bc58c81a7086e24d41d580a71d9610c424841a788b211ea0c8ccf70fca04943b88d0d01b708b42ff8eeb092d0366766883881af20cc41c8a5d1751025e22c809701ae1b1c03485b51491035e4198097104214e441c85e908b2017c04881ef01ae20fc06d877101b2034c3d387e50b6a20ac0b9ce610d921eea06dc8331072025c41085e90b6e173438c882a81b3208429c88390bd21dc406987e50b6a20ac5e2878d053602a4376861503d902a63b888390bd22b043e8409788b2017c2d485c30b8220ac516806903de151c49080970f1a1f2404186ed16ce0ce2041c5470fca20e43e880830655025e2d485c100d224842a381ef0fca28b4415805f106620e436487bb1cc21e9c04b87d1034e0caa04bc5c307de23ba048c0d9100e05cc05480910c4e0644369809701b61e9c0e886f716ea1b044e78b7d0fed0746054817303221b4c04b8e77056e2c6c1ba40db905e05bc65085790752375a04bc1911cee20e405481730322143c3b880db10661b4c1ba8b1b03a20a8414d80970f89036e0c8850f0da605cc05480910f4e1f441ba8b1b0996074433f82ad1042036c3c6450f8a1e064419786d302e6036405480911cee1bdc5ba86b900be1344570834b0455143e19781910da605cc05480910a1e1bdc5ba86b917fa1b3c26889848a1f064419786d302e603640548091060e2d3c37b8b750d722ff4268842883232ea40c88173015220e4048883f116628043a9850f0fee151c4ef84968a1f02a40b981250ee2280441c801110662c6c14d81fd8f1a1ad46d7419181b20c1c0c881fd02e60364054883910662d8409288210ee214e42f4859713021e3477584998ea6128c73a41fd82e60364054883903a21fdc2a381250a3607f4116847b957e1b2424c41fd892e374c3c641918c4e02a406c81730f4a20143508191170e0e640e88ed508f507462658698832320c406c8805102602a40b981911636132c0e884a30ea2143c1598e4283a31e940e8822d1c8614ec684419190261e943fa819103a31e2c775890483231e941168c051c8614ec3a8417382e6036441c80910fa21f94403843b093e06440e8877103fa0b843a98117001617b45fe86f70d8e2d8429945ed90721f943b885a301b2201c24f843b106602a4313878d05921acc41042e1854e1ff20fec8390fca07443b8801503220364403849f02e61f4441980a90122189c3d38abf03fa1d4c26786530d721e3437b82c90d8e20841838b61114d07f613a80d9100e127c0fe41d183221f9406c8839087605cc3e880a90122148c0098753022e0f0c363854b05c207443c643c3900e2d844a641918fca05cc06c80a910720f0c363819114910f0e3f281f5900e20542a38c2083231f4427a86f707e21dcc3a9417381b220e40c8805f10661fdc40381f50a3605ca0fac1f5032302a4048867f03220adc3a98c45107e39dc170878d00a62bd42a58595028d0b8641f8e7701b2201c05486270d1e051c2a58f3d153e2b943d34191812202a433f80d90c4e15d40ae819104d60a8415682e0872b1574096898a85c31d4c40387a7157e32dc3c64191812202a4313867f03222e1c1cc883917d612543f2875317c21dc20c8c7530fca1dc44ae80a910720244313800b087612e41ca40d99072024406c819105c209ac15682b707862e7c3768833104220fc2ca878d0ee22c843808b12878702a406c82e105720244451819103e90b8605480910c4e23dc04888cd01b23114524819181b202440c882b9125506463138091015203645c38399086e20e40c888cd056e1f943a98be30ee106463138091015203640c88e7082e705cc41f41918aea1bb462285ff173e064206cc0a91072024431380d9119a0f0c21b892b05c21b1c40a87d10fee1f942f687528787036404886bf098a024406c88cd03e9036606c82e19066024441c883f0dee2e7c02f817389ea260a06cc0d9106602a441c80910c4e23dc170829b05621d4c3f2817312ca20841e181f485c3189c04880a901b223dc41988390f1a1d4c0b988210bd214e43f28edd05921dc42348a5f0fed05ce0708437170e1dc43f2839917c5036641980a90122189c141883901b20aec15984c90df61b1c35c878d0ee2))) (q (q (ReplayFast.packedGroup 6 0x2054618803b06f103d63b8896108b2030c27a805f1856389422c805f0fca12ac615845b0d9607ba016c02d0187028c02ec6c50105014616c8820805b01443fb8753107e030c3d3802d0bea1b3c193402d818600b43c6805d055a1bc45c0897c80bb01443c6805d102a00b415680c309ea1fdc3f287530972020c08a820906d633a407a837b06e218145f48895009e347207ac0830ee220e42d187a704f6002c415880902c22a542af40c380a213d441f802d0fca1d4c15080f506d630ac3228839010604dc3c6805d19d2030c5d186bf17d61b3428a855319ba1274643848b07f6371c65383ad036600ac6eb889511a607ac1aa4137907e1b3407fca570f7503d602884f50fee1f943a984b909c61e3402884f50fee017c3f2875309720174038c1ef08b5017603486cb0102020a016c0510fee1f943a984770ee21f4402e80a3107e13d4038825101ea20844b08c2b005903d63b8828d022e1fdc3f2800b097216ec375809b00ce01143c68a4b053619bc643407180a21dc402e80a309ea20fc3a987d1051a1fdc02f87e50f4e2df4040882b00d207bc71986cd106614fc0388897077a15a2038c4b908b501763a987d10fca20e404186c5008713d41f8402d851a045c00584b900861bac04d80f5078a0f24297802d00e2107421c871d0e3e1c24385813d03c6080a028c7710fca1d4c00584b90982014402e848f00ce03fc37587d081ff361c28a84c1091e021422c87e5097222bc1508e650dda233441c8083107e10ec07f86390e4624e431d852c81ff1f9441c843b0a2a12e423b85d30c4a14b202ec7710fca1d4c00584b9073201741b580ff105616441e240ff80a201741b5839909821dc43a983b301fe028c52a8a4b0b5e1f443c68a47091a20fc35e826902ee24e4090c63b142d03fe09d87e480bb13046388b2b00ba03fc41c80830d962054362883f0a22226420c8371104103fe2608471007601443b887e50ea6002c25c813714961f440cf890a80bb1304238803b00a21dc43f28753001612e4535805d0ba604dc3e88117137501763f28771105616445358399001612e42dd80fe80a313043a987e500ba04841cc805102822cac0a585bb1d51052e3b8882b0b22002c25c80fe828301440908141096629fa028c05d0a8a13044558beb0296020c3628051055a1bda0a5cbeb0072295415e414180ba0e341c2812107321dc43a987a704f6130463781410146345c41f86b90d7e1bc415e806f0cf6120a0a0c36b0fca1d4c09dc00b097220e42d183c48243017426087e50ea612e43b88d87091e041c6a2847106d6048441c85a317c90486260848f1b0e041c6a28471071a29fc6e187710ea61e9c13d80a31a2e20fc35c86bf0de20af4719806f18fe1a34241405d898201740908d87091e041c6a28746824301743b8896110421d4c3d3827b09821f9400584b9024231c4238850709fa00ec41f8815113220e409b890b0fa104de2608a5514a504861cc87e50ea612e45fc405d80ba13046c3848f020e0e4202ec77112c21d4c3f2800b09720e6402e80ff96f220e202ec3990ee2258426080ff00ba0af452a89a280bb130409d88cd05ae017207fc0a3107e02644d140e18a9a1fbc1df89a280a320842d4805081af1e9c4038a0d100e2ecc3d340b38ee220e44108bd3107d029e50b84eb17ad025e02f84d10d4601a43678eeb089221f2048cefb01ae21fc37b408381061fdc04b80a70166035c07080ff0fca20e43b885a3012220cc77c883e81ff170c23482b1100e1aec5f789a50ded03860418097106620e441f85eb0f1a1a3c62080d995c22c4a06bcefb11261bdc15b80110d6902ce41988390106025c41f85eb0fee024441085951132296440a84eb0a961dc42cb80b30fca132c236836b166102ce2cb8ef8814f20cc41c8083012e20fc2f58091014e1dc405987e50b462662059c083012e1fdc0598efb0b8219fc37b40b3814e020c3fb8833012e20fc4108a5909d625442958ed313a9029e0418097107e1fdc41c82bb014e224c410854b0153226440a40a79066148c42640978fee1b1c04b882b014e02a43b88125038a1f94403830716c234f2054c83310561b1c04880a9100e0c1c5b080b31a7a1f92059c833012218541dd88390b1614fc3e88dbf1042304455640a9905614fc41c8ced0fa202a406b80b31b7e2082059c5c1071623340598c2e81af20e432981fc815320ac2c58181099e005460887a7101628445098b2b17e1029e419809710561b1c3fb883901221d4c06b8771014e036407087e501520642070c7f7012e20ac41c86c710661d4c06b8771014e03644af801103fa20ac41c87710b1620cc04880e11ca1036641c86c70ea6035c0088771102a2cec28b84550fca132c06c878d012220e42c588330932038648685c11966208206cc8390ee220cc35a8a3d1041035e09281c50fca201c1838582814f07fc3a9809710561b1c40a87f7106620e40c0820700221f4406c878d01522cec22a87e509961ad445888210d26029a054c82b12be22c40f987a6812f1b1c40a87f71066025c2db85a91042035c05440d98dda0ab417b835706be03ec1a1812081af1fdc3768b7b0ea61dc441c82c90f1a0ab447781ed12be05043d340a99072025c2da87e50b6e1dc42be80910bc5025e36388331072024404b80a9060e11a45cf88cd0ee2) (ReplayFast.packedGroup 6 0x1fe441f87f707be2f6201ec75301061b1441c877100161e341438821107e2c843dd86cf0151002e4108001001616d4022803d12260ab4452883f0b2a2c6c41c806b8bde0d22022ceeb13b2028c04c883e807b000400585b5007a292c02e8bfc807b002c0008eeb00d5002e005803d04660004410882b0016011401e87a70ee205843e882750112026c00885850d921b342ca84c5104214dc0418e250b8e0dac43283e8813713143e882b30186213a044c00b0fa21dc401e87a704ea20ac0b080450002022404d80c38d92094c3dd409b85661f02047c7f7100e2ed42978067021a17c405d4089801600f4035c0470d9e08aa023c80716c20c1c24c403d80161f44000829b007a030c338884f16d601a42a384d116c2046201ec29b001600f40004045801600041f08de5053600f626280c3109d002e000800b098a23bc41f8d891072208401e80a8808302a441f400b904200040058c271072020c362883f0b2a17bc4158a6315c20dac40a8acf00d1002e00088210ee220ac3a9800b0f4e09ec0b0804109961fe44778839010620fc36580a88083201c03684a310560f7c0348bbb16c211e2005c8070ea6128c6f280010016235c0338dbb007b000403487f9005b1b2c041400b855a0c840168d35001500b61568265190e32ec09684cb136a0cfc475400b811237a2000c0010f1a1dc43f2802d008e00f402089610ea6010c41580d7055a01146b28251100e0e7c005849f16760f1c1e28839086a0dac05186f1011e3b9441f821301aa19ac6eb83210c0218c419d8a1b11aa007c23383f30835011609d87e480870ab40788083107220843628115107d010615687530fca010c01c85a917d6020c02084d48087201c41580d70c8a2cec41c403d80021e3402387530fca00b440387d1018600f4021882b14d22054034806f0d96020c2dd861d03a9010e01c85a91072020c021804180de26e201ec0c3107e00043c687711042258401e8099107217bc169403d805a00043c680c307961dc44b080470ea61f4414681170fca002c403849f10560e7c53480d7102a0a6c04d83c500760dac4fe40018fca011c3a9802d100e127c000805f0fee0f7c022845f002f151c36384f480031dc400080831066028c41f80171042258442a40178002020c05185bb007a179c0208645002d0106478883e807b000404185bb014620fc3478771008e1d4c143822d0fca002c0168807093e005c32287d1022e0b74481873103ba00f44158de50b2200841ce806a807b0a1c08b890305ba1cc40ee822d0016127c1b8804106d606140f0889b00d5005e3b880470ea60a1c116802d100e1f943d38abf1dee01b4112882b0e52095a000c22d0002005c41f86030079005e000822d002e179c01e40418b5211441d0403d808e1d4c3f2802d100e127c3b880411072168c21d8b3b007a0f22020c7710fca011c3a9800b005a201c24f80d90b760724433872f06d60e341e28591105618bc2428200807b036c41540178d1e1b4c07a40018ee2011c3a982870fca002c41089610d2604fc362883f007a190c1b6818d031601040ae8001140620ac2d784f88003076c34985f70bf2005c3878727041a0b741148129000103661cc839f105a20aa01ec83f107217bc09f8693050e0db42a489eb040a2bdc33e853d06e6005c11c803d0001023e52a8e6501ae20aa035c2dd0dd60ccc035806d0311011e3f280d90f4e04f4267808f0f1a051c05181730a8a011a0b9c0d90f4e04f4047878d0ee209bc0a380a3107e089441085bb13b61f4416e8c39107e27ec2ad41478106036409e808f005a2afc36288de8283020c36287e502761fdc27a86f703ce082209ec02d0fca058c051813b0b5e020409e883e81b300b406c8141028e058e3fb88070fca20e4041843b02c613d44f886cb16c1058e3638f8482971b1c41088150a8e0b620a3c0a30c8a0f2a0a0c0d90fee00b43f28141042a20aa0a0c0d90282020c153877111161f9441c843b0b461f4436986f7194620842f78a64828300b43f280a3107e04ec2d78a4b027b1e3401687e5007e24a41b58395074104ee403882b00d2217a06cc2a7005a005417080d90ca604ec05185bb195e20fc23e8de511bd04ee5bf80d900bb017437b40d996fe0b8426786f1116220e4041883f01b216a4090c821022b165407ec5ef01eb1b2c0a340d996fe1bc4170802d1bca174c5bf86f10106133c458883f054e1b341db80a180b21772016c015005a132407a87f70142281c509893b01fa10b474d40a1814202be061883e8143005401680f50fee08ec3c687710f4e09bc264868f014202bc3e882b909ca2fac41c88210bde2c8406c40e18d9e058a057c0a1002a00b407a87f704761e343b880e1076e19d4057882112c204fc50b84530a9902be19786d309922fb42d488ab06f61bdc35b820f0e3603fc2758a7f015e208a070c6d3002a00b407a87f704761e3436781208143005401680f50fee08ec3c687710f4e1f9441583e10b220284410813f0a6e0382050c6d3002a00b407a87f70476115c3c68477022a1f4450b84eb0c4a31c453f80a105c504563fb84e50d9a020a07ac02d08b2030c41f84f501ea04543e88a170f1a27fc75285bb0ded04de3c6813505ba08944b1411581ea00b415c845916ce1bc43f288390876030c27a883f095611642648beb00d2)) (q (ReplayFast.packedGroup 6 0x3542d485a70b5a20f47498839018724bc3b840718f4e036441580d500e220fc27f85030a0a030c02f806902a220f4055877081ab060c06a800080e301c406c882b005a20e436980b3107a3a4c430407181b202cc07a883d00e203c43c640f5800203cc034407181b202cc07a87f700d201c207ac0d910561e9c6b3861101e61f940008771107a164449b40f39ace14047b440d981b21b1c0798ccf000103ce41e80b3107e029c2d380f19c0e359c50540db95a6000206cc78d09d61b1c06bc83f0d9e03fa06ac5c30305030e06181870ac102ce059878d018e09ac06a86cb01ae20f4041861d09ce328c569864d0fa21a2c13687a681af0354059878d018e1a8c3d685e71d3a20fc3448d2881ab02cc3c680c709d62eac0a88503107e1b3c18440c780021dc4144883c816709ac06c80d702aa054c2818001014e02cc06380d503ae382206bc0d7049d036613580d9107a00042e186bb08fe119c03480f11ed63a7404180330ded036607686a301b20554281801f0832105405380b30ab10366135824701af075c5d540d5818e31fc0eb88951a9e2eaa063c26b0491030e2a8850309fe1fdc02f8e9d0c3200043b8878d107a0a2451540b38b4e060a043ca51115a041c04340a780de20e4044883d0b261514749869f10ba03342a084950976377c3f287f70ea617643c68ca50512284403e8a070ee20e9c00789e7183e299a044ce9300de20f441c8821014e179c061808900622404415877110e6218425d8ddf05121d4c2ec878c8113208441f88391d2601bc41e87f709ea022405940c390723a4c04c883c816715045ea89f50afa16844158771146a069413940a7814e20fc74986d4814f20840598e93107a20e4275863b09ea03543f280c3014e1b2c06b80c6814f11b424a80a681af103441080b309ea13ac06a87e50c7611b424a8e93107a20e47ba882101861574367846d099a11cc41e85631e66035c0c0899f0c15035e3a9846d092a247c6c940d5904213d405984eb08da1254749883d1e4e20e2063c5591c721882059ce93107a20e406380b309e9031e41f8e9300de20f441c808986d60224059c38b0133023c3f240898fee24a42568a3908ba15045ea89f50fca00ec2d0882b0ee2382c25a827280df20e43e8808901321f9403780b3018e208406a838b06e9035641f8e93107a23844398285051e364a063c839011202643f280b30fa2118c41e40b3907a125425d84ad1bbe1d4c3fb80b3104203541c380c71846217413583771aa1035648b80c79d2e2172059c38b0d32245c415878d1d2e2c22037c0990fca022441f883d1072179c2f7882100de12ec2568ddf0ea61fdc1c588ff122e15f474b896a80df20fc2f788210bce1f94749883d01661fdc0378e14818716ac0c1406f8afa16843b88af500dd02ce41f85ef1042179c749883d014f00c47ba409981123a4c41e8839011f167c3d540898df220f441c8089011e1f9406687d110421b1404c80a71aae28e43fb82ff08e6016c0c88187149a1dc2053c4b7045a254c6c9409b85fe338a04cca390fee0bfc1c68bad012f1ba4636805b030d023e044822d0fa21be441e88390d8e023c410809700be1fdc2568099175a026c28680ed13ea20ac0538c6911123dac36140a79eca364a04dcbad1042025c3fb805f045a1ba470a85870b42364c3b885571b06212442d40999042185c1c4865f13ea20aa04bc38b05fe11cc02d818711b61ba2047c089011e1b143fb8545107a1cd41b580910976377c48b8752812320f46498838811f20f44de8838811320f441c878d1d2e01c43fb86890d5239e442e8495096e15f44108d3b0fc901c672d883c80df3a5c72d406b8c761b6441f40459b021ed4131403d83a62a6a01cc38907d9002e69580c6800300e404186c5001600042e08039010601142ad81350ee220fc037878d007a1d4c143806a807b020c01e883f012e21fc476406f8002002c01c80830b8201142ac83890ab60554365806f19de3bac6e28abd046501be000800b0072020c01e87f70ea612bc2e080450ab213d41b5805f00e10116000800b0072020c079803d8b82024430188fe8073000400585c1007a1e3401c84cb0716224c0378c770c3a0fb45418443100500e6000800b007a1e3402287d10072028c2e084f500d20224677829b121a1d4c4fb8495022e0f52044c00b007a1e3401c806903de028c27a805f000217041f0808909a20acc7528b6b16c2023a044c001001600f43c6803900d207bc05184f50fee017c2e08753008e12bc542845b06d617cc32c8558808b1704452403d8146000401e87d107b2309c6c4849509961d4c40387f709ea277201ec0a3107e002c00080450146029c41f400b8ee22084005878d027e02243e88281007a028c41f806b0a5220fa01ec00b0f1a00f441580830d8a02ca044c0010112132c1ec808311160004005878d0112132c1ec8839007a159441540899042002c3c6803d000202bc0348815113220e43fb80690a8e285c3e881ef184e33d2022c4f5142d00f6005803d008a028c41f852b008a00f4051883f00161e343b887d10502208409f806b8d9a227a022c0830d8a00f400588710f1900f600085b5007a2ef41d584c50de21bb4454821c807b00042da882100161e34349803d184e185433f883900d620fa01ec00b0f1a00043a9803d0146) (ReplayFast.packedGroup 6 0xbdc3b782d10ebe017c6034117806e0aac26680591962255c16888950ede0e1c3418c1708e9045637783470b4e22fc72386e904322aba086caa501ff221c6d040fd8772381c55e40f58b720eac2638a3281df0a8c4a140db855222dc2df815305ea223a06cc60f15f5035e3908151155d03562d583ab11ee0f8c212820e815f05bc16a40a99cfe1f5425887e6814715f42ac8844812b172c64640938aba0d8c446408387560672040c4bf01dd01c617f8473071a2eb4126406d84360ad4696406b80fa356c4508a11085a375a034c2970799017617b8e0c80a3017c73c4047870a026a021c37d08d901066cc8156807f17ec5d3862f0d9617942058d39040100ce5808752805b000405340238552246a000c001004600b441c8033007e148c2db8bdb0d721d4c23482b70fa21bdc08b81250fca10ec36383c2807f00cc016808310720004415803f100e010441085c3101222042ac87e506d6162451d4041805a020c362802d107220fc054802d107220fc2f785450b2a20ac2bf85370066008c0388360807f20ac019802d0046000423481c50b8616544108537007e01c416f403f805a20e4000803308d2170c41081c5008100ce01180010fee3e2c40a854700662b34410803f024a0b643f2403f805a20e4011800100662b344108f8b008100ce3a980330fee008c0008f8b0c1100ce3fb84af00be008c000878d18f2239423f8069185607bc2a3845a805b008c00080a3189a00b43fb803f174213cc3c6402d8002008c62680a30f1e000401184f30002008c62687d10ea6045c3c68033005a2a8a01fc0a30002008c626878e8067028c31d8001004631343e8883f0f0a00042e480230ae62434023402d800218dc4ca87a6804700040198459099e257c3a980230b6e00b401f878d0086028c31b883f0f4e03fc110834f15ca13e2021c033099e1d4c01687d1022e132c3f284c11072020c21d86cb078500fe016800100461e4402e8f58805b000401185b7006600b43c689a5008500b601681ff0046000415b85b7188a20fc01980db1072132c3f2868f007e208476e85ef136100fe01680230066036c0418001056e16dc62284cb098223441b8855b070a063c5c4402d804600cc00082b70b6e132c26780130ea611644af84c112f206c40d787a7157e0574036802d15ce1e32016c0230002054c02140238066132c26780130002008c15b802d0de2086c43b861f03f21c1a016c02301061b1441f883900020adc016878d0242170c6a9402d8066020c41584cb0fca20e42c4843b08b2257c1cf8495000200b441085c310122bb42ac402d81061b1441f868f01fa20e2011c82b0066132c3f284cf0ea611644af8001005a1e34011863701061b2c42f402d806620ac26587e508b2257c5348815005a00cc22c895f09961f944158a69102a00042e4803f01b21b2c01984cb0fca208400084590c96257a01fc033099611644af87e5105629a43438814806700043fb8033098a1344092875309ea00fc3e88ba10f1a0144034844c80a3020437b8f58807f00cc01f882101b6000409284f5107e017c50e8838807f00040198125107e035c6fe878c806700fc01984c9021900ce01f87e50fee000401984a7029500ce0098001007e0adc3fb883f09ea01442e180d715a22b4c3c680831bfe06fc0198af480a320fc000882100a2298441c4051856e1bc410d85c910ee2a5c0d8812d02b500fe02887e5000200fc06b80ae80a31f94028809300d61d4a049c00109920d4c09d40518f1a1f9402884c9100e024c40a8547184220e4040813a812701a4040814080a31e343f280010ea6004c20080010f1a0ac43fb88150a8e13c42e48081037e0142035c7f700be00041a9882b00d2151c27880a301260b44035409380021e3415887dd1be62082011c82b0ea61e9c24a84590982132c34e895f0fca008c07a87d1022e26544bf4023873e1e9c3a98271045a00040c0813501261f4408b80950dfe070c28c82310c7a0cdc188831300461c4c3938709041610e42c4840707e1024e1cf875304e2089400080d50106024c362883f0d1e08dc16d86cd0f7503d63d3811508b2132c4af87e501ea1a3c057411580d20c9a07ac47710561d4c1388001056e089424a83bb073e135411c823505a2024c378821b0c3e03d41ab4093807620e421d858907820f1c1b58093078601c423940ff81ae133c3a987a708b2257c24a87d11a2a25fa06bc0ff0da613d406b87b3021b036c0b140d78da613d42e18ea301ae0c9a07fc6d30996131426884f509c103d60fd870681e716fc64640f19dbe1af206acc4d0b920adc10d84cf09963ada059cce1187a150a038c07100021a5405984eb01aa01a41c7878d0146035a06ac0d5099600040598a71057631343e880a3107e1d4c3d384dd06cd035605980011ace028c41f87a709ba2b4c3e880d505760ed206ac00115a61f4410b80a3107e17243fe8753002609dc7918137036102ce0008071054a02cc2e4813300d2359c1708d850ea6004c31b8f230f1902ce0388695000101c627580710d8e035405986cf000220fc18480d9854a354a059c0d90d8e20f406a80b3014e03cc505883e81b31b1c749883d107e02cc3b880d901e100c62c785a5006103c64708e7917aa12dc2c787f700631f94018882a81b31b1c749883f09d6286206ac6c70166)))) (q (q (q (ReplayFast.packedGroup 6 0x157447f803d0c1a187406a8dbd011a0534097812d01160b046b480e90d9e05fc771852101920b3c073810a81d339ac105408d81aa00f42d586971a76132c266838b131623fc30e805b08e6075c12482c301c6173c2fd860d1e6e03941668c9d0da2023418e82ee81ab16ac47f803d0bf61874306838b1e6e072c06a898b00b6173c23986d101c603941778259064a221c69940e583e206f206ac5ab11fe00f430e8d3b099a132c1c5855d029a05d44ba82c51a6635a40158dd7023619343288c5902ee0d6a01ec5ab1a76133400884cb07163cdc2ae88ff019603a430b8603030e2abc239805b090200f407280d50396210416286dd1db20c7c1ad40d58b5634ec26588ff01d2061c1c58f37155e11cc02d80d50aba04d43c686c9150220f40b0888281d316ac69d84cd0022032c265838b1e6e157447f81b3029a08344dc85df0de6016c23981d701d2038c1248c9d0aea09744658d9106b60b0a065c38b0b5623fc0658f33083e104a106c5ab071615740a68f3711fe355474584731d0a3ccc70c41b38b5634ec266838b1e6e157447f89e5131608346aa8e8b036508362d588ff0bbe15d2105c7b70eea2c0439e4209836e1aa20bfcab70b5634c40fd8577074a224c1c588ff1a76177c24a863f0c1a0824716817e8413384470c823e839716ac0e5838b1e6e16ac2ae88ff02de05d44f28d3b099a004411f805b1c32289400f420784be340a102c62f0cc9080e10d8409089507fe10d83571186323407d888683fb1e74439813701b61e820fac83b0f4a24543a841f3871a026a0f7ca991ecd07b615a8b0c83d70d5432d835882a3054439041e984822f0a0e1c539069900360e1800c83cf22dc51a83891129078e2168265021223ca0f0c537182105ee096817a83bb183c70441db803e2254076824883a70eb456441d1868238c2052c05701490726284854e838b172c22183ec814b0ad405241af85461e7c132402f801e0abc0178690835b0ea422083ea82d7003c15181af005605ac0d6801f070e0fb4208846c80f301e435741af801e0a8c0e2801f19e20df40d681670f3e27a20d6c1ad039a06ba0e2c387087a0fb20e1c7050e2906fe076877c822b1a9c08a403f8b4e00fa0ddcbcf0bca15b461b41b399be11ca0d8c36f14a222b42d886330e1904563068114834f16f434b41a59b8e321a06bc5c50a12061c06b419f855e1a6a0cece1908dd064601480251de9063602c8e4a8317153c3748aaf04320c020c4c05919ad049e7588e47024e11120c2c0011079060e0f28887151505061c68140830316fc6ce417d9006383a0bbc1d708e505ce239823d0abd058e49e88871a4200aa0b0c6890f19057626684748297105c2ab8e0e81b3054c14b80d919010506307856080470514011413d8e9212a43fd4137935e0ba208ccd6f1541045e39d88e081ab1d5c3b68d790f4502d60a6872a815b05f436a40a79e1e2e4c3b2409f84ca27b4130409181222082028cc831a35012e08b85d9016a014404f8895006e02d408b85d9015a029c02583b9015a045c2638037016a1764053809f112a012c1c480d502321684051c58f1049012e168805f014639e402f804b116a35b2051c6350295027e1558247013e007408b85d900be02d401b82ab0d4604dc0ac8083071204a41d18369077210340514137822e176405380b5006e053409681370296131c1d5848f0f9601ec2924137829a045c2ec805f098e02d401b848b07563d0204fc137022e131c247813d022e029c0a084c700f614945af809f1a9104f609b813d022d04de08b80a7028202b42ec805f098e02d401b82ab0d460eac1d183a702ba04dc08f801f091a02741818149049d04de155813682bb0aac2928489023a042405d835906aa015450a86f282b732e40ac41418afa045c2ec805f016a39e2053c6a302823d0c05341418556050444a81170bb202d401b80a70c6a056c703814a82b7363400f414b80be3d0209bc137029505060a080a682970d440a3c3030175050608b8635022e176402f80b5006e0ee47a0413d898e122a053c0ad0d46029a09bce111e8102b636382f7022e131c2ec82ab026e1bbc17c8249157a184c22186e9082a02b44848bf518ae04ee0848d0e815b131c08e80ad013a0f9424683a70a4904de09d82f7022e131c01b82ab0d46255c12380ad013a04f401483a7125a256c5af842308620f942aa8136827b04ec1558957013a0bdc123811d006e045c2ec805f098e02d4292849107560e8c09e8350827700dc08b85d905ee017c26380b505561b241248247027605040128d0f1b3e04241aa4141898e14946a3848b06a20eac09ec14d1e8104ee0148aab0db5028e0518e78826f15ec2e84117816a045c4d3412986a20922092c1e9043d04866ca8800822f01642668cb11452225207ec05f01fa1d84497880081fb017c46e8e790ebe16843f840b5822e32c405a827d0f2a12b402f80fc822f02d413e82d105ee0bcc3d28683022e255445a8798822f02d413e82f70f4a1a0c16883290db103f62a089d70afa16843cd80fd0f4102d601b81170ebe12b409082ab049200ec01b80b5022e1d7c09286cb0d8e1dbc1218c96824b1d7c02f87630c92270205ac0370242045c1558247049205340aa8351157a0ee43b5875f00be2224439857d0ece25dc06580b50619048608b8119806e) (ReplayFast.packedGroup 6 0x86610c8184833f0bf40cf4219841609440468341041a082c128808d068209e410c879a841b096410687c484a3094442382588683082c122818904a102460db8090813f05d404f433f85ee32c2001c2e5059e000c1a5433d8b560eac12a432d8dc6122a193cd7b1c310bee5d8861c809b16fc02642e3843616cc100c20108122e0c10241478dde0cf4555832d0dd228bc5fa407b823a01ea026c09b152601340a3406380c6025203bcc6703fe01da0f6c21b0a9e1bbc0f6407b80f6131c58841ed85f607b20fccb0b130d059625b8b0e80e70bec039406380da172c10d81f902ca18cc03142b3823a221a01ec00f06fe00f41714289897e2ffc48b83ab14a200441f284110846111a116c2890ee106ce0c2822d0716171442b8009064e06cc13088e3056508b60048327036617141c58857030a1e34130868904590ace15986ac845b08b414588730e9906ce2e281b2864f171434b42639b0225b413140d1864e0344199433b853231220b1c5a702c50cde1dc8e071a150b2e48b83850986245c6488415066e0b2c071814d00910976124824d02a6097219cc2991c2202ca0f9c5a70b3a15620bbc2551d8e021416c403d823e00f204dc3850ab101c62d68afe808f00240c4805903e6011c04d82ff00e22fec096814d0aaa05dc5c44039888600e2153c49503461c0c134426580ba05540a9814d1c5e0a5417b86df05fe06fc0ed817f1906105468d8559025e09942d38d9083ff0c44186802a81db1bbc17b805d1c5e35840ff86e901da0cac00e8159195a338451b4275897e11ba12dcf170ed616943ef4235846a12b425b82a684a3214c128827504b5078e03e886303c624ea0fbcce103ee25ba0ffc5b303fd01d618c80748203113c080433789ba1442199c4dd0da10cbe26e852486571374286400389ba000a002c4dd00090ca626e8404864f3a0c40a40cf819e205218fc3f910290c762808814863713fc40a431387ea2052188c51f10290c3e1fe8814861b147440a4007800e0ec412a41e18b0a0782185c6550cad07fe15481fe815b017c0564075853e01d2080c4f702010c26369856e858f0b1c26f410d8b620432183c4c3128d0c16261807685d30ba411543019e5608da17ccde30479085610a8b6a85e716fc7af40d98b7a0362177c683116902ce14c80b2806300c40c242118b960842116c86d0459031e2ed80c685c7171418240638b72018a170ce3504790b7e655818481cf375c07341ad8b6206b216ec5b9131d0b6e25f83d285b30a545e142d78c66249a16ac2a91a4d0b4e62e823c827b04f411542cd8a0e13ea164c3bb149d0b16370823685873c4c11e427384e60612160ce9703090afe6b6823c857b2d340c242bb965e08aa15ccb5304b50ade42882368567212c11a42b1910e1c92156c4e910290a9e3bd8d5d0ef10a96045877883fb35741c584cd165618720e8c91d0fc101261818048826f3c6409b86a903fa09fc3a5400180020742151c001061d0a860008e8880df0004037429b80022672048c00101210a3600085fc83bf00040ef41a38002068a143c00107ad0a160008e4485030004735427b800238f213bc001057d09c60008e2c84df00046ef426d80021282134c001166d09860008b2284bf0004269425d80020b0a12dc0010ed9096600087cc84af000437c42538002135a128c0010f45093e000883484870004379423f80021bd211ec001107508ee00084d88473000426d423780021fca11ac0010f1108c600085d6845b0004413422b80022072114c0010ba108860008844843f307c18f88c7004108763658814833b38640ce8a0508e108660668792842b00040d1893f1239084e2c08c1a83af075c5e4420f836e37ea106c0cd0f79082e000873b0f461d3c3e6420780be18aa0fac40f16b611120f8c00103462382024c0491939079e148875283b3000471681810689075e48b8415031a33645a18c7f1a9d072e00087cd0eb6017a0d9c4cd1a7506460c28e79195616040b0882a830f0bdc04bc2ff012d05fe18086e882f305e40bf874482f3127c0bc417f89721f520bcc4a30e8102c605883fa82ef06440bc416b8832239a0b0c6850d5203340db84bb0fca03d43a94151842e0762097c2651976321a096c299175a22f4185411b899a2fca087c3a70055023e344808e82170b94126824905520562075c29504c103a62e281508087010c0ce40e7853e0112072c31b021d035610d82a906ad032e15481e681930a546eb835507f603e45e140a59b62081c47a408d806e00be266802f184501e626680a502d6047403c408b896e2502044c1b711c100f615a8049016d002604680890b5623fc01e800917d2180c1c58a351a76133426584950bce022a046c5ab11fe00242fd838b1e661784046408b87fe12040458cea8113002401e85ab11fe177c79e40098b5634ec265838b007a3cdc47f80091aaa33ac1ff80c9090201cc2a28088819316ac1c5803d001215741d280cb032619da046c03d0b560e2c2ae83a50196064c2bc408b9c5a13ac36a81f4801316ac47f803d0c3a022c1c5860d068e0ffc79b80e518ce0324004808d074a120467585010da1023601e85ab0716157447f8c950cee193c58340098d9e023479984810012327408282ce8193221c6bb408d884e1012045c0eb03ae33aa01ec5ab1a76133426586970716)) (q (ReplayFast.packedGroup 6 0x3ec2a78147004a086c37785cb11d2018c45f817e818f009417b834c818736d401240b19e9e385204ec025053a0bac18c894a8133009410d86ef05ee32c4225861302fd01c6012808f0dde086c04e80990c1a16fc3628c6300e6066c038809480e70094377860d03f101c6047809d013216fc306802518c61bbc10d8b0b01e604544438071130e01cc061409d804a1bbc17b82a901aa230c364834301f6153c12483fb016200dc09e81468133023c04c8109013a06143c688210ea620ac25d80c702710276012821b0dde07b426182b5033602740f180250986027409d8d610d921bbc555832f028e122c1af890f0dca2dc204ec0250dde0d5c1ae88bf0dca2dc45fd840f013a199c1cd894e8213009404786ef021207b40cd8099026a06120cdc07b00c504d67a78206821302640d181850f1a20843a9810910550256012821b0b961bbc47488bf012a1904374846503f63d1a084c28b13250266012808f04361bbc2d980990362319c49e802b026a0c140848646826b16cc012898f04e600041348185104225143f24099811e16cc012821b0dde026407a83ab11d222fc06188870cd23c2c220802a818725645c8829a8133023c2d98025043602441398185123a0264471877a813306140478025043616cc04882731cb5024614e8a45002625e2047c033030901ae256889c806720e4047805f1b1600cc7aa877080ab0aac08f8055018100ce0358025033600ca047c06b006620e417f822f050e1d4c0cf8db30ee101ae0198839104201ac012805d026a274c5b7406b907220842c98f73104220e4035822f006501ae3a98811139500ce01988390f1a08b434480c2806720e4012803300d6270c415808f0fca06cc4fa87f6811f20e4047878c80d71e34139868910723dbc061878d00661a2441c81b3013100ce41c88210b263dcc0198ad910421e340128de10ee2072c0358090806700cc3c6422f867e0092114c25b1669085e02f891d0d5107de12d8e7882f7375c131410f83ee05ec67040459bae011203dc07d10f601ec60f810e841b1d0c145877a839309a470a41c189761d320dcc5b9032906be14f81e3129106ae5b18770833f00940cdc2f719a906662278af883270f440cc4187830e00920c6c3170ee104ce05386aa81670a5c05f406f8c5e34ca012c18500de0094099818d034624745b58215010602cc74b84ad00be1d7c48387ec831b04cc037802500be2cd4354857d1d2e36741284133804a1f4409987f682bb163c3af415183de1aa2099cf5d0f4d01be0c2806f004a1f443fb8821095a0b7c7ae89af0f4e04cc415414f83462ddc48e41458b021d220a1c72d0fd904f64b7829903c504e62c0889c826309e43d3412d84f21e4c2cc879a816704b4059861707123cd205bc82b012f218441c4025830a1f443648097004a01ba043c7e5011620aa012c689010e18340128e971cf21eec2be8875026a156a04bc0250f19021e012800105820644410404784d21aa2021cf191b5604f42c98396804b00945d68507008605740c28bc904da0514410827b1e5a1f92021c025175a141c0a28185016e010c0128bad0a0e05140c280b71b4e1f942cc882080870b3402140258d8a011c0c286d3004a016453684cd031a331c04b8131155e0524238837d010e0c0c45681390465021e0db8086826300946118046804b011c012809702620c6c557814f097e11c41be824d028605246e388a1091a32741d38103065d053e098831b09d6066c0c24131804a011c13a8192810f208415e8a6e808709840b940298b022082012c047030a02dc02d8193059a007c04b804308d600946a58011026212fc0cf822917cd0096021831b008e025c02d8193059a007c0c280b700de07240d886c90dbe021c0d8814f0b96085c0a886410cc62d2425f8e1903820e8c01480251a8a0cbc248419f897e0eac14485b90659010e023809700b6064c166801f030a02dc0218d4b00de04c60d880879ade1ab47a086850575010e02d804703262ffc166801f097e010c0a4808704ee01bc2a785cb042e054409881b903560f741e78665066a122a0c9c047012e064a0cdc7d10ea6048c6794097812e1a9c12b419384c2061405b817384f61aa2089c1230a59011e02382ff155e061405b811300b229b40cf80a7041a39e420186850fb1044e0238aaf05fe061405b82690226352c0c94113808e0bfc5578113028709340a4819a822702dc0c2804705fe09a40b98113155e119c0d78013045e0ec470c814904ee16cc0a1419b849a053c1504113816e061402382ff0d92044a091c517100d044e1348f38808f1b140c280b7008e29b413487e5022629b413486ad0afa029c78f8297015e048c3ed41139c36044a0b9cedd0d59011e1228173030a02dc13680470d92066c0c68193814e1ab2023c2450326011c0c487a70fca20cc415880719ce1dc2122c1851792064c10cc821039703343f241af8d521ab43428f1f102d064e1348185016e025c12b860d04ba016c62581d482e7061405b81cb048a1f144b487bc82bb01640ae4145975a0bc430b838d02e5048e2be89c9059102de0c280b703ce1f4205bc2470a0e0864135885900b229b412c814508e60e043cf8c9d024602dc0c981ae84b30614128c7d1051e1dc20aec38702b9091e0c2821904d62eb45368249048e016c00f814f03dd) (ReplayFast.packedGroup 6 0x11c09e8081028e021a040c5bf071612fc60180810c3a03a4390801f038a06841c94047828e082402380f50082051c0c3804d811603b2023c1470412062c0a3804101a20e3402382b509860bcc02b811f17f6013427585e7199903460208147031616fc02384c301a1062e0a380410412061e2df869682ff022c3d440d196563aa2020c0410309000600080d082e70004165417180020cca0b7c00105a5059600081d88233000408c402d800200b20b0c001060d0406000810082bf00040e7415b80023a2a0abc001154105260008280818b00040624147800209c20a1c001178d04fe0008242827b000411f413b80021e9209cc0010f9d04560008750821300043fa40fb800220da07ac001105103ce000883e81db00043f140e38002188a06bc001103d0356000861a81a700043b7404180822082061c82b0002030a020c0010b2a1cb4020882a8187160429a4065800224c43b74041800201940128595008215f476d8195041102663ff87bc80ef029c4b540658002030c032859500ee082473c80990d5101de00080250b2a16cc04781b10d52125403b826881870094061881b0082029c0d8808e818f087459f40c380021654019808f02e601042cd80a70c6a12ec39b409d814e39e2032c00100ca027440d85b3004a1654047819512ce1f6204ec16100c9026676e80f5038102562f38201167d023e000859504110196000859500ca2b8400082f880cb00042ca8e790002165415f82a3014e2cfc60e82088083000429a402580020104115823d004a093c2f782370b2a2742020c001004a01043bd87eb0fea1fc44e287bf1bc205943af830110ba1f4c0d18b6b00f609ca020c025008208842a0404180020094020877b058a0194139820d045a29145b5869e80cb01043f5802510ba1fc2020c001004a010440f8e030f02285c3e28e5b04e608b462882c70f7501060128065011e3a5c02081d0811f2f54000802505860b82032c0010f1615ac3c3404184e60b741164033854639e2012c185008200943f580cd0fa5009600080410b2a00cc74b827300ca1e043ec822d004a022c40b406580663a5c139804100ca08b40128f4f123a2222012c025002605bc158832104cd0196066877880670004020891d0065010641080411d2e09cc3c6822d00ca01ae0d1821116d5019600080411d2e09cc3c6822d05ba16544d6882a80bb3d143a540418002165402e87eb02e601040a140638c6a068a02ec4ad02e501060d1863516d500ce2ca86a8806316643e94025843616cc4bd401983ba076a000c285000100360f9897114610006000800d004a00640c386ef011d00660c2800d004a000417b801900c632c441087a70ee21d4c25d8a0e801b06140318771004a00cc377800105ee003430686e90032006c6b0805f00c61e9c3fb827d1ec620ac52d85a703e628c40a6897104aa0cf41cc8123036a201a006c0250032000400d80630ee2003413e83171041006e0d1804b123900363cd89bf0f2900060c2803300020034353878d0d12006c25b87e48037018c00c80330002183400682730ee200c4355400d806600043068063001a068c5b5891d046a020c020400d80be1b240318d2500be00cc000860d1ac2018c0208a3106d626443fb40018032018c000801b0d9201740db84b71a4a12ec41080330d922a0413980630f4e1dc415e8b6f0f761f9409f8539036220ac0f08a8d02be1fbc31683150019017600c882104e6018c0c6401b803209cc03182bd0f1a01ac3fb4019830a023c00c8025052a019402e82f70dde006c0db80950c1a055437481db10d2077204ac08f004a00646b0829500ca006c0cc81b70d8a0bdc0318071012a029c41088330fee070c3f24095804a0a5403185b1021a0b5c1e881e880e306dc6b78b348037023c00c8025052a019402e82f70dde018c00d860d0dd209940878aa502c5019601282f70dde32c45ac818a8037009404780190d8a1bbc14a805d1c5e0bdc03180651032043c008812f010a09041fd8a37029226ac00d81bf02b61ba42f3830b0cba20843b887f701a61f940b883e680cb009414a805d00c603b41858192803306143c6808f00ca00640db802500c61a241168071022a1dc47b1882a80e3018c116808f003206dc0128d61033201c43b887f7113a13b44c485a50ea604343f2407180c6010200cc78d011e009403280630d1208b400c81150ee220ac0388f6280e7130c0d7401980c60064020c22d0d121dc44158d8b1ec5006601286ef00c6058c52d8321010a2aec0ab8041154a00645a5829a80cb1b2400080631a4a01940c28063004a08b44108771062e01c624a84bb035e1d4a032c6c9030a06dc000806300421ebc3ba8759045a0c5a031c2850132009404780710c1a16fc6318a930dde1b1410d8b0b01e6358403980fb11d2018c45f83290dd2025406b832b00ca221c4d980e312b2327204cc025011e01c430685bf18c61bbc10d8b0b053a375c1ab8977117d01c60478071013203ec04e880680c7009437781ed00c5027604c80011ac21b1422a88210f4e20cc3c6822516d90266038880700e2023c012821b053a061441080c3105616046b0827b04de1bbc22a86c51032027417b89ab013203541a187f71bae153c0638b0b0b961f9204ec08f013a1154113868081f7009437782f70552230c06a83430d92))) (q (q (ReplayFast.packedGroup 6 0x3dda003c083001e00cc003800b00c2037c00b400780660204030803300160d1c2d380eb003e01bc00a806311c1000600780190b4e15641b2866f00de24f40bb8007001a261c0c1800106220ab200cc00f0b4e03ac14a8019001e169c2ac83650cde011403c808f191e00d41568edf0a4e041c16c408f801e169c2ac889512ee0e0c0e3863300fe221a03cc00f052a24f43998262808b003c14a806f002a169c03c8045127a097a037c00f0b4e3dda031c00f092a01540ef404f801e0d1c44a85a701d6007c02d8c9f01be0c74239824908de0e1415580cf0476327449e848702ed00fe2d380eb007e2f3c037400b80c6002c59f80330d0625ac0278331011b1ef42cc87c480c7018c0414081923a238203bce030b322d42031c00f00162cfc34186d705a232c401980bc809f1ea42cc87ae801700cc341804f006601dc04080770016003c01986830d52125404c817900c6289c648407780ee020e019821680ef018400580330d060274007862f0b6624f427c8a41050604f454e8e19032e063c125400b80661a0c005804f9dba39e2005c0330d060184005804f01520a34099404f8066018403b8043801e16cc101400b80c200cc0218077001e180431785b318ce24f452082830056013c005404380c200cc03b85b3043624f41028409088900ce03080e50066002402180610066020c065404381fa003c0308033097a032a019c0e50066010c34188e11cf20484162885d09361fea021c03300c21a0c1d588e11cf212540d1857d146500ce00780e50d060354021808d0065010e04780af01ca1a0c02140d580c21a0c1d584bf1ac60cb2057c0e50d060184019800f0b7202ba065c1df11c1023e007808f01ca018407781110226003c06a80cb0b56056c0a5817d12ee03f41d58b771e61044600780ef011e04443038605157a07c2088c00f01de0444089c04b03e1044607280610d060b7401940ef801e023c072868300c200240298032811f03bc0f880e50d060184004803300c200240dc808e81df0184077800f0b56197c4cd855a81df003c072803701dd043e186811081df0a8c4b540eb9c0e003a074cb3f1999039603080e5011218d40f840e7801e043407382530b620a541e880e9002206b40f440e9815e003a03fc07f05b1039e00785b1052a0f441d584b5001e24f40bb40e580c206c404440c9801e04342d8829507a200240578e0d05ae05640e680c8818739e4354857d0d2e06da02cc00f00b2046a04dc00f1c221a0c57082ef0bce0b4404d81288147028c01c40bd84d2238205bcd9d001d02ae62f800e812f003c050804a80c303cc3418061016d020605488e080c30184505406980d2003a030c00f0d06025c030882b0f761f4404087a71a2a02ac3a981890ee1020600787d10d060604040409781e61a0c4158097001e018406d87711ca620aa05dc00f03aa157c0a982308147003c14a8b591e7d01e600782951c22015430e817d0ab20e0c05e40398b7a028412980110072003c05080110b7a0a5444a817d10d60dfc1f68cf100f21562050c00f052a16f419b408b81461daa020c0410fb616943b34087801e0a5406d85bd0672384400881a506fe0e8c04583b90ab20f9c18f889500f31974064406d801e036c14a8b5902fa187400e838d1e6a069404d817107ee074c0dd8dd701d5019e00782ab09860282030c0c31041017613d85d4809332fc1ed403d861e10ca014c02910550096007810f10b100863e387c5197a1cfa00bc25b12d5003e016802105820614010800f04e636d411681ab00c209ac0a4877501ce35d46c7863302ea1e7c1d7810d192a1de40668780801f06143c6802105161d4c02481b7028e003c41589410fc9003e0a3802104e6012474b8025045a01b40b385bf001e01740db82850fee005c40380790696048c5da81b50226019c1cc8435007a0f9a03cc0bb01e501760fe8086804b0084116828b009206dc74b8273028e0094072807900b903960db80b080f3172c03c404980920612068c04d097e122c4b981fe80931e34010804901c902ee38887ba809b0e8c1d38dd70d4901260108e9704e60a140a38c3f00921e0c692821105490126010828504e63a5c61f807d01760344135822d042201240a380e9009a03d2074c14709de03a40af87b081d313bc52b817e809303bc10d85bf00fa07fc24985431bae10bc1d684210cca1874067804881a3009406880e90f021e0c65e873881d30094068802101cb0a2c3a940d180423a5c139826b0ed102ee74b8273028e307c10f822d0ee902e605c8bd50fd902e65ea815d12d5022e1d18afc80c712943d44057864a313a023c16d1d5d01062c7858d0eb9008614281850042015c079878d110a1f42010c147008200845894041828e011c0318047028e0824020834705e60c742d38c6703fe0c14153808a80af011c02b814700c71aa45b580631239015e0a380bb0042010402386a9001200541a385a7092a06dc13487bb127a0b9c19680e50e360d2c246832f0206047416780b90e5e015c44740bb8082011c0a380bb0d522dac48e8083034502ee02080470b4e051c1a3800905e61aa424a81b704d20cb415a811f00ae1c6c05d4047830a011c7b7408b828e1aa2023c047030902065218770808f051c1048047028e01040d38e790d5212dc15c858f0fb5011e0a382090082) (ReplayFast.packedGroup 6 0xc6124800e805f0b94007402982aa003a013c14d001d00960a9800e800f0a5c007400381e6001c0008027004a00a42be80eb0d06000c04085e701c100a600d8025000e083c0078173123a37ea013c00f055e02aa012c00f000e12f40018001004a211c02c8a0a804b003c1dc833a800f000c003801701ae01740324017803613bc00086cd01d1001e0798017004a006c13d8003004e00a40038a2b006100a6012801b040e009e00782af04f636dc5ee4017804a005c09a802700060134107402584f6000c012800f000600bc10a80171ea200a4444403180621faa00bc00f055e005a013c00f055e15f44e48f4e804b20840308190803f09ec5df8e030b02031200dc34b0001000e007801f00020b9401285670f7204fc001804b003608a200fc00f004a0aac0008c4905ca092405a83510706159c3dc860f012e28c4020801f166900960078025004e00043dc813f0006012c0e84003801e0aac1728319119e01d41ab811d024a0b3c001834b049200141a840278072003a012c00f000200943dc8027014e081a013c00f000200943dc804b187e04340384025801e00dc01a800f00021ee401b87f700be081c03b8f4f004a2efc49182e2804b003c00080370f72081c03b805f018e1b5200fc00f00021ee448e40198fda16043f54015842a2cd2008c5871b51002e1c6816b01750006000802c800f04b40464001800e002c030800f004a002c0038b570096005400c801104d600040db802704be015453e857d014e03ac708861d003e28c44bb838306a204a406082b3038d009e0db800704d6009c2d3809b009d009e3418026804b001c00580451021004e225800e8003003c005800700262d5c0258011004a169c0758067007e2af430781710001009600780070016004c5ab804b014e009400d8b34804b003c003826b02c22d5a00cc0d304fa04ea009c00700160114035801100de09ac00c827b043616cc0248013012a34dc0238025047200cc029802b0eaa010a029c3b3091632640ff4043847209a414d848f03fe0ec40f2810102062732012c073001e010c029821b00de16cc225806300da00ac2b88d2b070205c40124073801e010c029821b00de16cc225806d0ae2124c0b881fe80db003c03182830cca38640ce841103ea11ca031c633087e1992024c00b008a00440d8800f000e00cc60e83ab00d601bc02482d700c6041407c891905a20c22024c049053501ae09d827f0229012660e83ab167e01240318d590621018e44388c08093307459f8d5906190116007801100de00e601b8218806b035c06680ec8033003c0b481a880170044003800b04d61ac412840178b660292005c011002e36d4003826b0016012401c803f02e2003c02285a701d6006430e860f05f60bd40ed886b191e07ac01a832101e23bb415640498016017c00880171b6a012407380a704450126005805f0022005c6da81b70091002e0078011000e09ac5ac800b068e05f2005c011002e36d40db806302ae002c053406384f636d4024c10d004f029c70a40178022001c1358017009205ec0138163029e0af459a40498b6612d410d8090802f06c400b8db500f201cc2be815680230044024800700c304c43e8405d82720a3c0694049800e0044128804901e500860108291028a1d2a024c1650022001c1358061042a385405580490b020172030c00f02ca0044003818100c606dc030800f005e02c2031c007009a01860f38020809b075c0074011802203ca01ec77105261d4a019c79504fe1d0a008c011006601340078007036e2d5c025804114f900ce00881b70d06013401e80a3006501360078011036e036c06e403d836e0132012c31306d100460078683000e0044012803d16ae012c019403d801e009400880db007a003c3418136807b003c06d802500221a0c02580b0804b003c0088683000e09ac012803d009a01b40308ce9034a05c42fd80330b7a2b6a030c683014200ca026c6831ade385201ec02500221a0c01e8119010e00ca01ec00f004a00443418a23021e00ce0208e14804b003c0088683000e036c058800f12e6013406d821b0b9600942778683177e00cc01e404d801e25b416c403d888218c433240338d0627e2012c00f00f601342e580db12e61a0c13580d103fe124c042802b0882009459f803308562efc36b84eb05a20ab401a82488067003c012821b0cca10cc0a1840d063e0b5451b8d1a804b18c401e4011801e001c008802516ae012c4624025801e006c24a8007004a09a46488917082a112a012c00f0d0609ac2e5844b08860e1c16d8bff08e213ac4c683268023005c00884bb0ea600946c54017801e09a448e807d14462844216894e8023003c24a85cb009a01ac2258443070e0f8a003c00701e5002e00785b1052a04340d880c9013e004444a80ff05ae289403f4007801600cc341806100c6005c0318083000e02b2041c00f001600cc03085a701d6001c2f38f6b010304f445d812680c7018c00580330d0601840fb800f0312032a031c0610016018c01f817080c7018c040800700161a0c030867909d6238400784951922077a031c00f0016020c0318be88107003c030800b010200cc3418f6b03ed020600780610016169c0758347003e018e02d831d1e5e11ba00bc00f1cf21aa42be825b092a3aac0548a3302a6024a006c00f0b5a)) (q (ReplayFast.packedGroup 4 0x15f4000800700ae012c191802b027a110433684310cc205ac0714013800a3d3c6b7822104f615f40018001009e008c009802d00c2110c02a82db036e01940008023009e00bc0018319006e25cc56b81bd059d0016079806b000625ac1358005002a017c5ab800d03dd0056002896b00d6002c00181ef002a082a005c26b0006011c000802f007200c45ab80431906346c031400592d609ac03580030002007400d800b00be2d5c0f7802d0009002e00e896b04d601ac0018001004e07bc105802500d2013401f80331c3e002a013c96b00d6000c0008039007900764b5868300d6000c000804916ae07bc021861d1aba0722006c001005e000c01a804300ba011c02888fc800b003401780350632010c02e8059003a23f46c080271b3e346c0de8355059e03dc002401d803a00a401f4049804a16fc03381410c3a00cc024406b802e000c0b78df6805b1b3400040118022022a001c0030059003e059800e80cf24940074065826e003a031c12f001d0186085800e80bf02fc00740238046003a02ecc8f001d016e06c800e80b3383400740559c32003a029c1d5001d013e298800e809b04ac007404b85da003a024ca09001d011e674800e808b31fc0074043919e003a01fcc81001d00e6562800e806f24640074035852a003a019c05b001d) (q (ReplayFast.packedGroup 3 0xe402481390dfa0422005c007000a004c005801900220adc00e801b0d06000c6188f190076013200ecf79000900660058013000600640f780b88033002c0098683000600647558f19000a15f405b80068033001c000805b0006004c0d181170017001c009800b1415004e003800500263c940d980108027004c3418007000a000c000804903de030c02040158066187402940138d06001c002857d0006000401c801100821a5c0518b570185001e01680050026001c00f80188027001406b858101e9001e0038013011200140018020800f00b400980051e9e35bc110800704f600140018f1904260ba2003c4bf000a) (ReplayFast.packedGroup 2 0x30a03cc001800b00022d5c00380cb002d000600b80070002000c0ef800b0d0600340a84001800600040038017000a002c004825b068e01142be8015006209ac065400b8d06000400b8039000e000c00781df1e31001e003800500060004005811501ea161c2c780fb01a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444944 : (runProg 6 (evenMask 217) (s2444944,get4 s2444944 0) p2444944).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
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
  intro h48 h63 h64 h112 h122 h123 h125 h127 h173
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u173 := posOk (f:=f) (i:=173) ((endpointIff z 44 (by decide)).mpr h173)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u205 := (R u173 Z3733 173)
  have u207 := (R u173 Z3735 173)
  have u213 := (R u173 Z3739 173)
  have u214 := (R u213 Z3763 213)
  have u178 := (R Z3782 u214 214)
  have u179 := (R Z3791 u214 214)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u188 := (R Z3863 u214 214)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3937 u63 63) u127 127)
  have u66 := (R (R Z3938 u63 63) u127 127)
  have u3 := (R (R Z3977 u63 63) u127 127)
  have u67 := (R (R Z3978 u63 63) u127 127)
  have u8 := (R (R Z4013 u63 63) u127 127)
  have u72 := (R (R Z4014 u63 63) u127 127)
  have u140 := (R Z3432 u206 206)
  have u148 := (R Z3508 u206 206)
  have u151 := (R Z3538 u208 208)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3595 u214 214)
  have u160 := (R Z3614 u206 206)
  have u164 := (R Z3652 u206 206)
  have u170 := (R Z3707 u206 206)
  have u171 := (R Z3718 u208 208)
  have u176 := (R Z3758 u206 206)
  have good : Claims4 f s2444944 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4128,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1168,(R Z1900 u69 69),Z2783⟩,⟨Z513,Z1386,(R Z2195 u171 171),(R (R (R u57 Z2929 57) u61 61) u185 185)⟩,⟨(R u71 Z726 71),Z1528,Z2362,Z3320⟩,⟨Z951,Z1724,Z2649,Z4056⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4152 u63 63) u127 127),(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1213 u72 72),(R u71 Z1991 71),Z2803⟩,⟨Z556,Z1408,(R u48 Z2229 48),(R u57 Z3015 57)⟩,⟨(R (R Z787 u72 72) u112 112),Z1566,(R (R Z2429 u112 112) u127 127),Z3446⟩,⟨Z989,Z1773,Z2665,Z4073⟩⟩,⟨⟨Z433,Z1307,Z2043,(R Z2858 u127 127)⟩,⟨Z579,Z1425,Z2252,(R Z3103 u123 123)⟩,⟨Z863,Z1618,(R u57 Z2505 57),Z4020⟩,⟨(R Z1056 u69 69),(R Z1820 u164 164),Z2687,Z4092⟩⟩,⟨⟨(R Z471 u66 66),(R (R Z1370 u89 89) u123 123),(R Z2141 u170 170),Z2906⟩,⟨(R u70 Z667 70),Z1499,(R u125 Z2310 125),(R u125 Z3188 125)⟩,⟨Z907,(R u1 Z1644 1),(R Z2593 u122 122),Z4038⟩,⟨(R u7 Z1124 7),Z1841,Z2729,Z4110⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4133,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1184 u8 8),(R u70 Z1935 70),Z2787⟩,⟨(R Z522 u67 67),Z1390,Z2214,(R u57 Z2950 57)⟩,⟨(R u71 Z732 71),Z1532,Z2374,Z3373⟩,⟨(R Z973 u148 148),Z1731,Z2653,Z4060⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4156,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1226 57),(R u71 Z1999 71),Z2807⟩,⟨Z562,Z1412,Z2233,(R (R Z3075 u64 64) u188 188)⟩,⟨(R u1 Z795 1),(R Z1583 u127 127),(R u48 Z2436 48),Z3610⟩,⟨Z999,Z1778,Z2675,Z4078⟩⟩,⟨⟨Z448,(R (R Z1318 u89 89) u122 122),(R (R Z2062 u72 72) u112 112),(R (R Z2884 u64 64) u184 184)⟩,⟨Z609,(R (R Z1450 u61 61) u157 157),Z2259,(R u125 (R u121 Z3138 121) 125)⟩,⟨Z876,Z1624,(R Z2563 u178 178),Z4025⟩,⟨(R u70 Z1089 70),(R Z1825 u164 164),Z2691,Z4097⟩⟩,⟨⟨Z478,(R (R Z1374 u89 89) u123 123),Z2158,Z2910⟩,⟨(R u70 Z674 70),Z1510,(R Z2324 u105 105),(R Z3210 u122 122)⟩,⟨Z928,(R (R Z1687 u105 105) u113 113),(R Z2618 u179 179),Z4043⟩,⟨(R u71 Z1139 71),Z1849,Z2754,Z4114⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4137,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1196,(R u70 Z1946 70),Z2792⟩,⟨Z527,Z1394,(R Z2221 u123 123),(R u57 Z2954 57)⟩,⟨(R u48 Z749 48),Z1539,(R Z2379 u112 112),Z3382⟩,⟨Z979,(R Z1742 u66 66),Z2657,Z4064⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4160,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1286,(R u71 Z2004 71),Z2835⟩,⟨Z566,Z1416,Z2237,Z3095⟩,⟨(R u65 Z830 65),(R (R Z1609 u64 64) u160 160),(R (R (R u48 Z2459 48) u64 64) u176 176),Z3854⟩,⟨Z1003,Z1786,Z2679,Z4084⟩⟩,⟨⟨Z454,Z1322,(R u57 Z2072 57),Z2889⟩,⟨Z618,Z1481,Z2269,(R (R u125 Z3155 125) u127 127)⟩,⟨Z884,Z1629,Z2579,Z4030⟩,⟨(R u70 Z1099 70),Z1830,Z2695,(R (R Z4101 u63 63) u127 127)⟩⟩,⟨⟨(R Z500 u3 3),Z1378,(R (R Z2167 u105 105) u122 122),(R u57 Z2917 57)⟩,⟨(R u7 Z695 7),Z1514,Z2335,Z3308⟩,⟨Z935,Z1704,Z2639,(R (R Z4047 u63 63) u127 127)⟩,⟨(R u71 Z1148 71),Z1880,Z2765,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4148,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1204,(R u70 Z1951 70),Z2797⟩,⟨(R Z552 u140 140),Z1404,Z2225,(R u57 Z3002 57)⟩,⟨Z766,Z1561,(R u48 Z2387 48),Z3388⟩,⟨Z984,Z1746,Z2661,Z4068⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),(R (R Z4164 u63 63) u127 127),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R Z1293 u154 154),(R u48 Z2022 48),Z2845⟩,⟨Z575,Z1420,(R u48 Z2241 48),(R (R Z3099 u122 122) u123 123)⟩,⟨Z854,Z1614,(R u57 Z2493 57),Z4016⟩,⟨Z1031,(R Z1798 u67 67),Z2683,Z4088⟩⟩,⟨⟨Z463,Z1353,Z2117,Z2899⟩,⟨(R Z630 u69 69),Z1487,(R Z2274 u112 112),(R (R (R Z3181 u61 61) u64 64) u190 190)⟩,⟨(R Z894 u66 66),Z1636,(R (R Z2588 u113 113) u122 122),Z4034⟩,⟨Z1105,Z1836,Z2699,Z4106⟩⟩,⟨⟨Z506,Z1382,Z2185,(R u57 Z2922 57)⟩,⟨(R u71 Z717 71),Z1522,(R u48 Z2343 48),(R (R Z3315 u112 112) u127 127)⟩,⟨(R Z945 u67 67),(R Z1718 u2 2),(R Z2645 u123 123),Z4051⟩,⟨(R u71 Z1155 71),Z1889,Z2771,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4129,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1174,(R Z1901 u69 69),Z2784⟩,⟨Z516,Z1387,Z2201,(R u57 Z2947 57)⟩,⟨(R u71 Z727 71),Z1529,Z2363,Z3321⟩,⟨Z956,Z1725,Z2650,Z4057⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4153,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1214 u72 72),(R u71 Z1993 71),Z2804⟩,⟨Z557,Z1409,(R u48 Z2230 48),Z3052⟩,⟨(R (R Z789 u72 72) u112 112),Z1571,(R (R Z2431 u112 112) u127 127),Z3524⟩,⟨Z990,Z1774,Z2666,Z4074⟩⟩,⟨⟨Z434,Z1309,Z2049,Z2859⟩,⟨Z580,Z1426,Z2253,(R Z3104 u122 122)⟩,⟨Z872,Z1619,(R u57 Z2506 57),Z4021⟩,⟨(R u6 Z1069 6),(R Z1821 u164 164),Z2688,Z4093⟩⟩,⟨⟨(R Z472 u66 66),(R (R Z1371 u89 89) u123 123),(R Z2143 u170 170),Z2907⟩,⟨(R u70 Z668 70),Z1500,(R u125 Z2312 125),(R u125 Z3193 125)⟩,⟨Z916,(R u65 Z1670 65),Z2594,Z4039⟩,⟨(R u7 Z1127 7),Z1846,(R u125 Z2735 125),Z4111⟩⟩⟩,⟨⟨⟨⟨Z161,Z4134,Z161,Z161⟩,(R Z1186 u8 8),(R u70 Z1938 70),Z2788⟩,⟨(R Z524 u67 67),Z1391,(R (R Z2217 u105 105) u123 123),(R u57 Z2951 57)⟩,⟨Z735,Z1534,(R Z2376 u112 112),Z3375⟩,⟨(R Z975 u148 148),Z1733,Z2654,Z4061⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4157 u63 63) u127 127),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1229 57),(R u71 Z2000 71),Z2813⟩,⟨Z563,Z1413,(R u48 Z2234 48),(R Z3076 u188 188)⟩,⟨(R u1 Z806 1),(R Z1584 u127 127),(R u48 Z2439 48),Z3635⟩,⟨Z1000,Z1780,Z2676,Z4079⟩⟩,⟨⟨Z450,(R (R Z1319 u89 89) u122 122),(R (R Z2063 u72 72) u112 112),(R (R Z2885 u64 64) u184 184)⟩,⟨Z610,(R (R Z1451 u61 61) u157 157),Z2263,(R u125 (R u121 Z3148 121) 125)⟩,⟨Z878,Z1626,(R Z2564 u178 178),Z4026⟩,⟨(R u70 Z1091 70),Z1827,Z2692,Z4098⟩⟩,⟨⟨Z481,Z1375,Z2161,Z2911⟩,⟨(R u70 Z676 70),Z1511,Z2329,Z3301⟩,⟨Z929,Z1693,Z2626,Z4044⟩,⟨(R u71 Z1142 71),Z1850,Z2755,Z4116⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4138,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1198,(R u70 Z1947 70),Z2793⟩,⟨Z538,Z1395,(R (R Z2222 u105 105) u123 123),(R u57 Z2955 57)⟩,⟨Z751,Z1540,(R Z2381 u112 112),Z3384⟩,⟨Z980,(R Z1743 u66 66),Z2658,Z4065⟩⟩,⟨⟨⟨(R u65 Z396 65),(R (R Z4161 u63 63) u127 127),(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1290 u154 154),Z2005,Z2838⟩,⟨Z567,Z1417,Z2238,Z3096⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1610 u64 64) u160 160),(R (R (R u48 Z2460 48) u64 64) u176 176),Z3866⟩,⟨Z1004,Z1789,Z2680,Z4085⟩⟩,⟨⟨Z457,(R Z1344 u155 155),(R u57 Z2074 57),Z2893⟩,⟨Z619,Z1482,(R Z2270 u112 112),Z3158⟩,⟨Z886,Z1633,Z2580,(R (R Z4031 u63 63) u127 127)⟩,⟨(R u70 Z1100 70),Z1833,Z2696,Z4102⟩⟩,⟨⟨Z501,Z1379,(R (R Z2168 u105 105) u122 122),(R u57 Z2918 57)⟩,⟨(R u7 Z700 7),Z1518,(R u48 Z2340 48),(R (R Z3311 u112 112) u127 127)⟩,⟨Z937,Z1705,(R (R Z2641 u113 113) u123 123),Z4048⟩,⟨(R u71 Z1150 71),Z1881,Z2766,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4149,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1207,Z1952,Z2800⟩,⟨(R Z553 u140 140),Z1405,Z2226,(R u57 Z3003 57)⟩,⟨Z768,Z1562,(R u48 Z2389 48),Z3422⟩,⟨Z986,Z1748,Z2662,Z4070⟩⟩,⟨⟨⟨Z421,Z4165,Z421,Z421⟩,(R Z1294 u154 154),(R u48 Z2028 48),(R Z2853 u127 127)⟩,⟨Z576,Z1421,(R u48 Z2242 48),(R (R Z3100 u122 122) u123 123)⟩,⟨Z856,Z1615,(R u57 Z2496 57),Z4017⟩,⟨(R Z1051 u69 69),Z1799,Z2684,(R (R Z4089 u63 63) u127 127)⟩⟩,⟨⟨Z466,Z1354,(R Z2138 u170 170),Z2900⟩,⟨(R u6 Z650 6),Z1488,(R Z2275 u112 112),(R (R Z3184 u64 64) u190 190)⟩,⟨(R Z896 u66 66),Z1637,(R (R Z2589 u113 113) u122 122),Z4035⟩,⟨(R u7 Z1116 7),Z1837,Z2700,Z4107⟩⟩,⟨⟨Z507,Z1383,(R Z2191 u171 171),(R u57 Z2926 57)⟩,⟨(R u71 Z720 71),Z1523,(R u48 Z2345 48),Z3317⟩,⟨(R Z947 u67 67),Z1720,(R (R Z2646 u113 113) u123 123),Z4052⟩,⟨(R u71 Z1156 71),Z1890,Z2780,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4130,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1176,(R Z1902 u69 69),Z2785⟩,⟨Z519,Z1388,Z2203,(R u57 Z2948 57)⟩,⟨(R u71 Z729 71),Z1530,Z2365,Z3353⟩,⟨Z964,Z1727,Z2651,Z4058⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4154,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1220 57),(R u71 Z1994 71),Z2805⟩,⟨Z560,Z1410,Z2231,(R (R Z3073 u64 64) u188 188)⟩,⟨(R (R Z790 u72 72) u112 112),Z1572,(R (R Z2432 u112 112) u127 127),Z3546⟩,⟨Z995,Z1775,Z2667,Z4075⟩⟩,⟨⟨Z437,Z1312,(R (R Z2059 u72 72) u112 112),(R (R Z2880 u64 64) u184 184)⟩,⟨(R Z602 u5 5),Z1427,Z2257,(R u125 (R u121 Z3136 121) 125)⟩,⟨Z873,Z1620,Z2541,Z4022⟩,⟨(R u6 Z1074 6),(R Z1823 u164 164),Z2689,Z4095⟩⟩,⟨⟨(R Z473 u66 66),(R (R Z1372 u89 89) u123 123),Z2154,Z2908⟩,⟨(R u70 Z670 70),Z1508,(R u125 Z2318 125),(R u125 Z3194 125)⟩,⟨Z925,(R u65 Z1673 65),(R Z2615 u179 179),Z4041⟩,⟨(R u7 Z1129 7),Z1847,(R Z2749 u113 113),(R (R Z4112 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4135,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R Z1187 u8 8),(R u70 Z1941 70),Z2790⟩,⟨(R Z525 u67 67),Z1392,(R (R Z2219 u105 105) u123 123),(R u57 Z2952 57)⟩,⟨Z739,Z1535,(R Z2377 u112 112),Z3376⟩,⟨(R Z977 u148 148),Z1736,Z2655,(R (R Z4062 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4158,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1269,(R u71 Z2002 71),Z2818⟩,⟨Z564,Z1414,(R u48 Z2235 48),(R (R Z3077 u64 64) u188 188)⟩,⟨(R u65 Z821 65),(R Z1586 u127 127),(R (R (R u48 Z2456 48) u64 64) u176 176),Z3756⟩,⟨Z1001,Z1783,Z2677,Z4080⟩⟩,⟨⟨Z451,(R (R Z1320 u89 89) u122 122),(R u57 Z2067 57),Z2887⟩,⟨Z612,(R (R Z1453 u61 61) u157 157),Z2264,(R u125 (R u121 Z3149 121) 125)⟩,⟨Z880,Z1627,(R Z2565 u178 178),Z4028⟩,⟨(R u70 Z1095 70),Z1828,Z2693,Z4099⟩⟩,⟨⟨Z484,Z1376,(R (R Z2164 u105 105) u122 122),(R u57 Z2914 57)⟩,⟨(R u70 Z677 70),Z1512,(R u48 Z2330 48),Z3303⟩,⟨Z931,Z1696,Z2627,Z4045⟩,⟨(R u71 Z1144 71),Z1851,Z2758,Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R (R Z4139 u63 63) u127 127),(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1200,(R u70 Z1949 70),Z2794⟩,⟨(R Z550 u140 140),Z1402,Z2223,(R u57 Z2956 57)⟩,⟨(R u48 Z752 48),Z1546,Z2382,Z3385⟩,⟨Z981,(R Z1744 u66 66),Z2659,Z4066⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4162,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1291 u154 154),Z2011,Z2839⟩,⟨Z568,Z1418,Z2239,Z3097⟩,⟨Z845,(R (R Z1612 u64 64) u160 160),(R (R (R u48 Z2461 48) u64 64) u176 176),Z3868⟩,⟨Z1019,(R Z1794 u67 67),Z2681,Z4086⟩⟩,⟨⟨Z459,(R Z1345 u155 155),(R u57 Z2076 57),Z2896⟩,⟨(R Z627 u69 69),Z1485,(R Z2271 u112 112),(R (R (R Z3179 u61 61) u64 64) u190 190)⟩,⟨Z889,Z1634,Z2583,Z4032⟩,⟨(R u70 Z1102 70),Z1834,Z2697,Z4103⟩⟩,⟨⟨Z503,Z1380,(R Z2169 u122 122),(R u57 Z2920 57)⟩,⟨(R u7 Z704 7),Z1519,(R u48 Z2341 48),(R (R Z3313 u112 112) u127 127)⟩,⟨Z939,Z1707,(R (R Z2642 u113 113) u123 123),Z4049⟩,⟨(R u71 Z1152 71),Z1883,Z2768,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4150,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1210 u72 72),(R u7 Z1976 7),Z2801⟩,⟨Z554,Z1406,Z2227,(R u57 Z3013 57)⟩,⟨Z771,Z1563,Z2419,Z3424⟩,⟨Z987,Z1751,Z2663,Z4071⟩⟩,⟨⟨⟨Z424,(R (R Z4166 u63 63) u127 127),Z424,Z424⟩,(R Z1295 u154 154),Z2038,(R Z2854 u127 127)⟩,⟨Z577,Z1422,Z2243,(R (R Z3101 u122 122) u123 123)⟩,⟨Z858,Z1616,(R u57 Z2497 57),Z4018⟩,⟨(R Z1053 u69 69),Z1800,Z2685,Z4090⟩⟩,⟨⟨(R Z468 u66 66),Z1356,(R Z2139 u170 170),Z2901⟩,⟨(R u70 Z661 70),Z1494,Z2276,(R u125 Z3186 125)⟩,⟨Z898,Z1638,(R (R Z2591 u113 113) u122 122),Z4036⟩,⟨(R u7 Z1118 7),Z1838,Z2707,Z4108⟩⟩,⟨⟨Z510,Z1384,(R Z2193 u171 171),(R u57 Z2927 57)⟩,⟨(R u71 Z721 71),Z1525,Z2360,Z3318⟩,⟨(R Z949 u67 67),Z1721,Z2647,Z4053⟩,⟨Z1158,Z1892,Z2781,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4131 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1181,(R u6 Z1923 6),Z2786⟩,⟨(R Z521 u67 67),Z1389,Z2205,(R u57 Z2949 57)⟩,⟨(R u71 Z730 71),Z1531,Z2372,Z3372⟩,⟨Z965,Z1730,Z2652,Z4059⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4155,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1223 57),(R u71 Z1997 71),Z2806⟩,⟨Z561,Z1411,Z2232,(R (R Z3074 u64 64) u188 188)⟩,⟨(R (R Z791 u72 72) u112 112),(R Z1582 u127 127),(R (R Z2433 u112 112) u127 127),Z3550⟩,⟨Z998,Z1777,Z2674,(R (R Z4076 u63 63) u127 127)⟩⟩,⟨⟨Z440,(R (R Z1317 u89 89) u122 122),(R (R Z2061 u72 72) u112 112),(R (R Z2881 u64 64) u184 184)⟩,⟨Z607,Z1428,Z2258,(R u125 (R u121 Z3137 121) 125)⟩,⟨Z875,Z1623,(R Z2562 u178 178),Z4023⟩,⟨(R u70 Z1086 70),(R Z1824 u164 164),Z2690,Z4096⟩⟩,⟨⟨Z474,(R Z1373 u123 123),Z2156,Z2909⟩,⟨(R u70 Z673 70),Z1509,(R u125 Z2322 125),Z3198⟩,⟨Z926,(R u65 Z1679 65),(R Z2616 u179 179),Z4042⟩,⟨(R Z1132 u151 151),Z1848,Z2753,Z4113⟩⟩⟩,⟨⟨⟨⟨Z187,Z4136,Z187,Z187⟩,Z1194,(R u70 Z1944 70),Z2791⟩,⟨(R Z526 u67 67),Z1393,(R (R Z2220 u105 105) u123 123),(R u57 Z2953 57)⟩,⟨(R u48 Z746 48),Z1536,(R Z2378 u112 112),Z3378⟩,⟨Z978,(R Z1741 u66 66),Z2656,Z4063⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4159,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1280,(R u71 Z2003 71),Z2833⟩,⟨Z565,Z1415,(R u48 Z2236 48),(R (R Z3078 u64 64) u188 188)⟩,⟨(R u65 Z824 65),Z1587,(R (R (R u48 Z2458 48) u64 64) u176 176),Z3823⟩,⟨Z1002,Z1784,Z2678,Z4083⟩⟩,⟨⟨Z453,(R Z1321 u122 122),(R u57 Z2070 57),Z2888⟩,⟨Z613,(R Z1475 u89 89),Z2265,(R u125 (R u121 Z3150 121) 125)⟩,⟨Z882,Z1628,(R Z2567 u178 178),Z4029⟩,⟨(R u70 Z1097 70),Z1829,Z2694,Z4100⟩⟩,⟨⟨(R Z495 u3 3),Z1377,(R (R Z2166 u105 105) u122 122),(R u57 Z2916 57)⟩,⟨(R u70 Z679 70),Z1513,(R u48 Z2332 48),Z3305⟩,⟨Z933,Z1698,Z2630,Z4046⟩,⟨(R u71 Z1146 71),Z1879,Z2764,Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4147,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1202,(R u70 Z1950 70),Z2796⟩,⟨(R Z551 u140 140),Z1403,(R u48 Z2224 48),(R u57 Z3001 57)⟩,⟨(R u48 Z758 48),(R Z1560 u63 63),(R u48 Z2383 48),Z3386⟩,⟨Z982,(R Z1745 u66 66),Z2660,Z4067⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4163,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1292 u154 154),(R u48 Z2016 48),Z2844⟩,⟨Z574,Z1419,(R u48 Z2240 48),Z3098⟩,⟨Z847,(R (R Z1613 u64 64) u160 160),(R u57 Z2490 57),Z4015⟩,⟨(R Z1027 u5 5),(R Z1795 u67 67),Z2682,Z4087⟩⟩,⟨⟨Z460,(R Z1346 u155 155),(R u57 Z2078 57),Z2898⟩,⟨(R Z628 u69 69),Z1486,(R Z2272 u112 112),(R (R (R Z3180 u61 61) u64 64) u190 190)⟩,⟨(R Z892 u66 66),Z1635,Z2586,Z4033⟩,⟨(R u70 Z1103 70),Z1835,Z2698,Z4104⟩⟩,⟨⟨Z504,Z1381,Z2170,(R u57 Z2921 57)⟩,⟨(R u71 Z714 71),Z1520,(R u48 Z2342 48),(R (R Z3314 u112 112) u127 127)⟩,⟨Z942,Z1710,(R (R Z2644 u113 113) u123 123),Z4050⟩,⟨(R u71 Z1153 71),Z1884,Z2770,(R (R Z4122 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4151,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R Z1212 u72 72),(R u71 Z1988 71),Z2802⟩,⟨Z555,Z1407,(R u48 Z2228 48),(R u57 Z3014 57)⟩,⟨Z777,Z1565,Z2421,Z3427⟩,⟨Z988,Z1754,Z2664,Z4072⟩⟩,⟨⟨⟨Z431,(R (R Z4167 u63 63) u127 127),Z431,Z431⟩,Z1306,Z2040,(R Z2856 u127 127)⟩,⟨Z578,Z1423,Z2251,(R (R Z3102 u122 122) u123 123)⟩,⟨Z860,Z1617,(R u57 Z2499 57),Z4019⟩,⟨(R Z1054 u69 69),Z1803,Z2686,Z4091⟩⟩,⟨⟨(R Z469 u66 66),Z1365,(R Z2140 u170 170),Z2903⟩,⟨(R u70 Z664 70),Z1496,(R u125 Z2305 125),(R u125 Z3187 125)⟩,⟨Z905,Z1639,(R (R Z2592 u113 113) u122 122),Z4037⟩,⟨(R u7 Z1120 7),Z1839,(R u125 Z2728 125),Z4109⟩⟩,⟨⟨Z512,Z1385,(R Z2194 u171 171),(R u57 Z2928 57)⟩,⟨(R u71 Z723 71),Z1526,Z2361,Z3319⟩,⟨(R Z950 u67 67),Z1722,Z2648,Z4054⟩,⟨Z1163,Z1895,Z2782,Z4127⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2444944 ok2444944)
