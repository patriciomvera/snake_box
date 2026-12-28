import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1825498 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 7084401006900703232156) (lf 128108608659625) (lf 123157382692916)) (node (lf 837756402579759250) (lf 56630687948871) (lf 140203773485287) (lf 131956428636256)) (node (lf 96218610196643) (lf 14832836821) (lf 17249067201) (lf 96218610196643)) (node (lf 101716973625493) (lf 53332690001999) (lf 3490139) (lf 101716973625493))) (node (node (lf 13825851550) (lf 106115691405471) (lf 129758144315562) (lf 139650460008506)) (node (lf 86441664369572614550798358) (lf 129207314800843) (lf 13577312604388730732592) (lf 139654889193596)) (node (lf 58827831877675) (lf 48934106603545) (lf 3326211) (lf 58827831877675)) (node (lf 35737953542185) (lf 140202699579599) (lf 3457393) (lf 35737953542185))) (node (node (lf 117110136316053) (lf 106115691421881) (lf 130307900350637) (lf 1867876)) (node (lf 53330676293661) (lf 1695823) (lf 17248755897) (lf 53330676293661)) (node (lf 12684992683) (lf 14832853147) (lf 3211559) (lf 12684992683)) (node (lf 105016045559963) (lf 8302034753247350751392) (lf 98966247473176) (lf 105016045559963))) (node (node (lf 119307280490633) (lf 13356277955) (lf 62129856929895) (lf 123159664394326)) (node (lf 99517413499043) (lf 62128917192781) (lf 210015244632158) (lf 99517413499043)) (node (lf 12819226795) (lf 139103053766861) (lf 3408193) (lf 12819226795)) (node (lf 95509714830349899516968988) (lf 1612349146718330950) (lf 1376296) (lf 95509714830349899516968988)))) (node (node (node (lf 13020446866) (lf 4362592315) (lf 15638241449) (lf 131953475846196)) (node (lf 10537361557) (lf 127008023109831) (lf 140203773485231) (lf 128658162139236)) (node (lf 126455112851618) (lf 14295802005) (lf 17249050817) (lf 126455112851618)) (node (lf 103366241058964) (lf 69825364451415) (lf 3490145) (lf 103366241058964))) (node (node (lf 10134659219) (lf 140200551866543) (lf 68727060930667) (lf 119859653066816)) (node (lf 14966595743) (lf 7315497035) (lf 9445818464107210014896) (lf 14966595743)) (node (lf 129204227498147) (lf 14564384921) (lf 3260685) (lf 129204227498147)) (node (lf 101716973658265) (lf 9371954918371161194654) (lf 3219847) (lf 101716973658265))) (node (node (lf 1677910035) (lf 106115691323553) (lf 132507057823949) (lf 2064508)) (node (lf 864779649745649816) (lf 14027448523) (lf 15571026104) (lf 864779649745649816)) (node (lf 12684992677) (lf 999920078253801626) (lf 3408183) (lf 12684992677)) (node (lf 855787295844155546) (lf 9445746396616225063072) (lf 116558433779736) (lf 855787295844155546))) (node (node (lf 7969822190145161576584) (lf 1630403) (lf 69826572574799) (lf 131955757547606)) (node (lf 125906229502117) (lf 131955422773452) (lf 1720444884026638398) (lf 125906229502117)) (node (lf 16040583343) (lf 123709890928797) (lf 3342663) (lf 16040583343)) (node (lf 139101174472891) (lf 130857454854342) (lf 125355600674856) (lf 139101174472891)))) (node (node (node (lf 1417373) (lf 4362592287) (lf 61030076604459) (lf 1523770)) (node (lf 12684894365) (lf 58829979623499) (lf 9372026984762366017710) (lf 128658296356966)) (node (lf 89464347826477860678582308) (lf 1761367) (lf 17248952545) (lf 89464347826477860678582308)) (node (lf 170428060712982) (lf 123710025195679) (lf 3457383) (lf 170428060712982))) (node (node (lf 1269907) (lf 1144019871287689374) (lf 62129722662989) (lf 128655746220096)) (node (lf 12819095703) (lf 15906480331) (lf 1024101) (lf 12819095703)) (node (lf 129205167055019) (lf 1008925627905638552) (lf 3293455) (lf 129205167055019)) (node (lf 12953526425) (lf 53332555800609) (lf 3359103) (lf 12953526425))) (node (node (lf 5838675991) (lf 141300197728417) (lf 139104127590605) (lf 123159530176596)) (node (lf 1335331) (lf 13893198023) (lf 141304224653533) (lf 1335331)) (node (lf 3288719399) (lf 68725987057755) (lf 3522871) (lf 3288719399)) (node (lf 35738222026805) (lf 128108474179749) (lf 125354526933016) (lf 35738222026805))) (node (node (lf 50031738740763) (lf 116561924366530) (lf 140203907735787) (lf 125358956118106)) (node (lf 1368103) (lf 1745091) (lf 140754603065534) (lf 1368103)) (node (lf 62126769446953) (lf 139103053717661) (lf 3408215) (lf 62126769446953)) (node (lf 139100906021037) (lf 130857387475110) (lf 138549740404776) (lf 139100906021037)))) (node (node (node (lf 148439304618014) (lf 69823216705583) (lf 131407546245323) (lf 126456320278586)) (node (lf 14832607389) (lf 12175328513094859710530) (lf 1974385) (lf 131957099724906)) (node (lf 8560118005452542083208) (lf 12617996333166656798742) (lf 3162371) (lf 8560118005452542083208)) (node (lf 3825639449) (lf 140202699612375) (lf 3457387) (lf 3825639449))) (node (node (lf 99516339626131) (lf 11806208975238779568176) (lf 132507057873101) (lf 1736788)) (node (lf 53328528793625) (lf 14832738501) (lf 827445) (lf 53328528793625)) (node (lf 3288703019) (lf 1558296054712582170) (lf 3490073) (lf 3288703019)) (node (lf 1414164371881812010) (lf 12986944727638820388896) (lf 3473791) (lf 1414164371881812010))) (node (node (lf 117658348609682) (lf 9445602264933595480224) (lf 8855504637150434525356) (lf 131955623329876)) (node (lf 11476983971) (lf 16040714439) (lf 140754468831420) (lf 11476983971)) (node (lf 11879702695) (lf 123709890977997) (lf 3522875) (lf 11879702695)) (node (lf 35738221977645) (lf 127558718357668) (lf 138548666662936) (lf 35738221977645))) (node (node (lf 102814874558611) (lf 125358554316997) (lf 132507192058063) (lf 139652607492186)) (node (lf 56628003266595) (lf 1761427) (lf 141304359002337) (lf 56628003266595)) (node (lf 1080961229026328744) (lf 9298167940976408625308) (lf 3539287) (lf 1080961229026328744)) (node (lf 139101174472877) (lf 62129454243881) (lf 1474612) (lf 139101174472877))))) (node (node (node (node (lf 1335443) (lf 9298023808194401632412) (lf 16175145191) (lf 125356405981236)) (node (lf 981871590655615122) (lf 1468229558850871362) (lf 131407411994831) (lf 138553498501216)) (node (lf 127004935774371) (lf 14564368581) (lf 141304358904001) (lf 127004935774371)) (node (lf 103366442524836) (lf 69825498701911) (lf 3318163) (lf 103366442524836))) (node (node (lf 1543675923) (lf 140200686117051) (lf 130857655943338) (lf 1572928)) (node (lf 10805829787) (lf 981897982156300482) (lf 141303419363565) (lf 10805829787)) (node (lf 58827831894059) (lf 53332287348761) (lf 3547567) (lf 58827831894059)) (node (lf 35737953542169) (lf 140202699579551) (lf 3482023) (lf 35737953542169))) (node (node (lf 117110136348821) (lf 106115691421873) (lf 139104127639757) (lf 1884262)) (node (lf 53330676293657) (lf 5436465227) (lf 17181769944) (lf 53330676293657)) (node (lf 15906218155) (lf 14967070923) (lf 3309863) (lf 15906218155)) (node (lf 105015911211163) (lf 9445746397716005191840) (lf 102264782405656) (lf 105015911211163))) (node (node (lf 6789122479188201341064) (lf 13624713411) (lf 69826572574827) (lf 125358687682646)) (node (lf 125906229436579) (lf 123709085573325) (lf 210015244632126) (lf 125906229436579)) (node (lf 16040452267) (lf 139103053766813) (lf 3440961) (lf 16040452267)) (node (lf 106115557187765) (lf 1612349146718330918) (lf 116559507521576) (lf 106115557187765)))) (node (node (node (lf 1245321) (lf 35738356244511) (lf 16175145129) (lf 138550545711156)) (node (lf 12684861595) (lf 117661570228418) (lf 140203773452495) (lf 131956697071716)) (node (lf 126455515512999) (lf 121510599237829) (lf 141304224686305) (lf 126455515512999)) (node (lf 846777897163456660) (lf 52232909938719) (lf 3514795) (lf 846777897163456660))) (node (node (lf 10403094675) (lf 140200551866527) (lf 62129722712141) (lf 123158187999296)) (node (lf 10671579287) (lf 14027432139) (lf 8892402629997261095088) (lf 10671579287)) (node (lf 129205167038635) (lf 15101272277) (lf 3293453) (lf 129205167038635)) (node (lf 12416622761) (lf 9371954918370892693662) (lf 3391869) (lf 12416622761))) (node (node (lf 47830433718291) (lf 141300197744801) (lf 132507057823917) (lf 2080894)) (node (lf 1008894837821505688) (lf 14027448519) (lf 140753059381432) (lf 1008894837821505688)) (node (lf 15906218149) (lf 1810525) (lf 3424567) (lf 15906218149)) (node (lf 103366643761306) (lf 1876069) (lf 117657945423896) (lf 103366643761306))) (node (node (lf 7969822190145161560200) (lf 1663171) (lf 69826572574767) (lf 138552827412566)) (node (lf 810742502202319010) (lf 131956429430988) (lf 141304358756543) (lf 810742502202319010)) (node (lf 1450033) (lf 139103322218701) (lf 3162443) (lf 1450033)) (node (lf 103916399665325) (lf 130857454854310) (lf 126455112319016) (lf 103916399665325)))) (node (node (node (lf 1679517) (lf 8523358271) (lf 1630363545496281162) (lf 116560715481146)) (node (lf 14832378013) (lf 50033081278531) (lf 8855513644349823500462) (lf 131956831289446)) (node (lf 101716705222823) (lf 1540282755513507910) (lf 17248952513) (lf 101716705222823)) (node (lf 1515577) (lf 140202833862863) (lf 3539303) (lf 1515577))) (node (node (lf 1220629) (lf 1144019871287591070) (lf 62129722662957) (lf 131954281152576)) (node (lf 14966579351) (lf 14027432133) (lf 1024085) (lf 14966579351)) (node (lf 129205167022243) (lf 51133398212635) (lf 3490067) (lf 129205167022243)) (node (lf 12416524441) (lf 12986944728738600517712) (lf 3383707) (lf 12416524441))) (node (node (lf 47830836371475) (lf 106115288670369) (lf 139104127590573) (lf 125358553464916)) (node (lf 2886000675) (lf 14966972619) (lf 141304224653501) (lf 2886000675)) (node (lf 3154468903) (lf 53332555816989) (lf 3391803) (lf 3154468903)) (node (lf 35738222026797) (lf 130307497435301) (lf 126454038577176) (lf 35738222026797))) (node (node (lf 50031738707987) (lf 125358017388738) (lf 132507192090831) (lf 126458467762266)) (node (lf 2751782947) (lf 1745043) (lf 140754602934462) (lf 2751782947)) (node (lf 132504104607919) (lf 9298167940976811344076) (lf 3424599) (lf 132504104607919)) (node (lf 139100906021021) (lf 1908841) (lf 139649252048936) (lf 139100906021021)))) (node (node (node (lf 1433759) (lf 69823216705567) (lf 131407546245291) (lf 128655343566906)) (node (lf 8117414157133615939732) (lf 120410416455883) (lf 13577312605488510992464) (lf 139653681234026)) (node (lf 8560118009301034123400) (lf 14967038151) (lf 3187075) (lf 8560118009301034123400)) (node (lf 4362543145) (lf 122610245099679) (lf 3285391) (lf 4362543145))) (node (node (lf 117110136283283) (lf 11806208975238779568160) (lf 132507057873069) (lf 1753174)) (node (lf 53330676293663) (lf 15906480325) (lf 696373) (lf 53330676293663)) (node (lf 7315234853) (lf 1558297154224209946) (lf 3195163) (lf 7315234853)) (node (lf 1414164371881811994) (lf 123710025113761) (lf 3506559) (lf 1414164371881811994))) (node (node (lf 84628054252200188107210772) (lf 9445602264933327044768) (lf 9298240007368015970476) (lf 138552693194836)) (node (lf 93469629776035) (lf 16040845519) (lf 140754468700348) (lf 93469629776035)) (node (lf 12819243183) (lf 139103322218715) (lf 3309885) (lf 12819243183)) (node (lf 35738221977629) (lf 129757741613220) (lf 139648178307096) (lf 35738221977629))) (node (node (lf 120409073885339) (lf 1630279) (lf 132507192058031) (lf 125359358771296)) (node (lf 6912532515) (lf 1794243) (lf 141304359002305) (lf 6912532515)) (node (lf 1080969475564880044) (lf 1826911) (lf 3359067) (lf 1080969475564880044)) (node (lf 139101174472861) (lf 62129454227497) (lf 116560312827956) (lf 139101174472861))))) (node (node (node (node (lf 1597587) (lf 9298023808193998979228) (lf 15638257833) (lf 126455917625396)) (node (lf 4093911069) (lf 127007486173379) (lf 131407411994799) (lf 139653010145376)) (node (lf 127005338427555) (lf 14564368533) (lf 17249050865) (lf 127005338427555)) (node (lf 103366442524820) (lf 53332690001951) (lf 3375457) (lf 103366442524820))) (node (node (lf 1812127763) (lf 140200686117039) (lf 1941613) (lf 116561118134336)) (node (lf 10805829783) (lf 1053955576194228418) (lf 132507192107185) (lf 10805829783)) (node (lf 58827831861283) (lf 53332287332377) (lf 3178765) (lf 58827831861283)) (node (lf 35737953443865) (lf 9371954918371161194702) (lf 3449251) (lf 35737953443865))) (node (node (lf 954848893111279762) (lf 106115691389105) (lf 139104127639725) (lf 1917034)) (node (lf 10625612834976808796184) (lf 5302214727) (lf 17181769912) (lf 10625612834976808796184)) (node (lf 12685025453) (lf 14967070875) (lf 3375401) (lf 12685025453)) (node (lf 104466222637226) (lf 9445746397716005126304) (lf 105563317338136) (lf 104466222637226))) (node (node (lf 7969714099905612644488) (lf 1614019) (lf 69826572574823) (lf 126458199326806)) (node (lf 99517413531813) (lf 132506252353743) (lf 210015244501054) (lf 99517413531813)) (node (lf 12819226791) (lf 123709890928845) (lf 3522881) (lf 12819226791)) (node (lf 106115557187757) (lf 131407277777063) (lf 117659019165736) (lf 106115557187757)))) (node (node (node (lf 1376393) (lf 69823350956091) (lf 1080992019110461608) (lf 139650057355316)) (node (lf 14832345243) (lf 126458200121538) (lf 140203773452463) (lf 138553766936676)) (node (lf 126455515504802) (lf 119311307415701) (lf 141304224686273) (lf 126455515504802)) (node (lf 170428463513638) (lf 69825364451407) (lf 3359079) (lf 170428463513638))) (node (node (lf 1220755) (lf 864796144299262110) (lf 62129722712109) (lf 125357211287616)) (node (lf 12819095707) (lf 13758980293) (lf 9445818464106941382832) (lf 12819095707)) (node (lf 102816082649251) (lf 14564368537) (lf 3162383) (lf 102816082649251)) (node (lf 12416622745) (lf 1843297) (lf 3416479) (lf 12416622745))) (node (node (lf 2080579607) (lf 106115557171377) (lf 139104396091597) (lf 117661971955796)) (node (lf 1008911880453079196) (lf 14966989007) (lf 2072701) (lf 1008911880453079196)) (node (lf 15906349229) (lf 53332555817045) (lf 3473719) (lf 15906349229)) (node (lf 104466155389082) (lf 130307766132933) (lf 119856968712216) (lf 104466155389082))) (node (node (lf 1269787) (lf 125908377182403) (lf 69826438324327) (lf 139652339056726)) (node (lf 1026915284316102818) (lf 1761493) (lf 140203773386943) (lf 1026915284316102818)) (node (lf 62126769446959) (lf 139103322218653) (lf 3440975) (lf 62126769446959)) (node (lf 103916399665309) (lf 127558852591782) (lf 128654135607336) (lf 103916399665309)))) (node (node (node (lf 1679533) (lf 69823350956063) (lf 1630363545496281130) (lf 117660227125306)) (node (lf 12684861589) (lf 58829979639883) (lf 9372026984762365821102) (lf 138553901154406)) (node (lf 101716705222821) (lf 1540282755513507862) (lf 17248821441) (lf 101716705222821)) (node (lf 4362543157) (lf 140202833862815) (lf 3359083) (lf 4362543157))) (node (node (lf 46731190542357) (lf 1144019321196232862) (lf 132507057873125) (lf 138551351017536)) (node (lf 14966841503) (lf 14832771277) (lf 1024053) (lf 14966841503)) (node (lf 837765199746654370) (lf 1558297154291458122) (lf 3375385) (lf 837765199746654370)) (node (lf 864792845361676440) (lf 12986944728738600517664) (lf 3408255) (lf 864792845361676440))) (node (node (lf 5838659603) (lf 9445602264933595545776) (lf 9298240007368016167116) (lf 126458065109076)) (node (lf 11208532131) (lf 16040714443) (lf 139104127525053) (lf 11208532131)) (node (lf 4228243495) (lf 68725718605909) (lf 3440955) (lf 4228243495)) (node (lf 68723839311931) (lf 129757943210180) (lf 128653061865496) (lf 68723839311931))) (node (node (lf 10404224882845128286226) (lf 125358554259650) (lf 132507192090799) (lf 131956025983066)) (node (lf 3154452519) (lf 1794263) (lf 140203706269886) (lf 3154452519)) (node (lf 132504104607917) (lf 8265136760400524181660) (lf 3473751) (lf 132504104607917)) (node (lf 106115557138589) (lf 62129454243941) (lf 102266661453876) (lf 106115557138589)))) (node (node (node (lf 1695903) (lf 8523341855) (lf 130857723322570) (lf 131953878499386)) (node (lf 1302559) (lf 129206375243971) (lf 13577312605488510992432) (lf 138554572243056)) (node (lf 8560118009301034107016) (lf 1777753) (lf 3195139) (lf 8560118009301034107016)) (node (lf 4362543129) (lf 140202699612367) (lf 3375473) (lf 4362543129))) (node (node (lf 99516339658901) (lf 11806208975238511067168) (lf 139104127639781) (lf 1785946)) (node (lf 35736342732825) (lf 15906611405) (lf 17248887001) (lf 35736342732825)) (node (lf 11879686315) (lf 122610379350171) (lf 3522847) (lf 11879686315)) (node (lf 1414164371814563866) (lf 123709890961617) (lf 3539327) (lf 1414164371814563866))) (node (node (lf 101715631349909) (lf 9445602263833815416992) (lf 9298240007367613317292) (lf 139652204838996)) (node (lf 99517145063587) (lf 8781650092566125297862) (lf 139104060407996) (lf 99517145063587)) (node (lf 16040468655) (lf 123709890977949) (lf 3350935) (lf 16040468655)) (node (lf 68723839311925) (lf 1062977070777794724) (lf 98967321215016) (lf 68723839311925))) (node (node (lf 120409073901723) (lf 47834057990211) (lf 140203907735759) (lf 126458870415456)) (node (lf 6912598055) (lf 1794195) (lf 17249067249) (lf 6912598055)) (node (lf 1482805) (lf 53332690034775) (lf 3391835) (lf 1482805)) (node (lf 139100905971885) (lf 132506789404901) (lf 117659824472116) (lf 139100905971885))))) (node (node (node (node (lf 1597603) (lf 1564735) (lf 16175145189) (lf 128654940913716)) (node (lf 10805813403) (lf 127008023044291) (lf 140203773485263) (lf 126459138850916)) (node (lf 95668787273890) (lf 14832803989) (lf 17249050849) (lf 95668787273890)) (node (lf 101167217803412) (lf 69825498701855) (lf 3408225) (lf 101167217803412))) (node (node (lf 1234000593027235859) (lf 140200686117023) (lf 62129722712165) (lf 117660629778496)) (node (lf 12819112095) (lf 1679437) (lf 9445818464107210014928) (lf 12819112095)) (node (lf 102815948431523) (lf 14564384981) (lf 3195149) (lf 102815948431523)) (node (lf 12953526453) (lf 8265145767599913156766) (lf 3187075) (lf 12953526453))) (node (node (lf 954862087519248530) (lf 141300197744825) (lf 139104396091621) (lf 1966192)) (node (lf 123708011454617) (lf 100949364644900102929465414) (lf 17181638840) (lf 123708011454617)) (node (lf 15906250925) (lf 14698504347) (lf 3359031) (lf 15906250925)) (node (lf 104466222637210) (lf 9445746397715736690848) (lf 1245208) (lf 104466222637210))) (node (node (lf 7969822186296669536392) (lf 13624729795) (lf 62129856897071) (lf 128657222615126)) (node (lf 125906229469349) (lf 123159329751244) (lf 1720444884026638398) (lf 125906229469349)) (node (lf 16040452263) (lf 139103322218709) (lf 3547567) (lf 16040452263)) (node (lf 106115557187741) (lf 128108608413863) (lf 123156577386536) (lf 106115557187741)))) (node (node (node (lf 147339658756124) (lf 4362592303) (lf 1925227) (lf 105565599039546)) (node (lf 10805813397) (lf 1663051) (lf 9372026984762366017742) (lf 139653278580836)) (node (lf 1384489) (lf 990910679573102740) (lf 141304224555201) (lf 1384489)) (node (lf 170428463513622) (lf 123710025195727) (lf 3424615) (lf 170428463513622))) (node (node (lf 1237139) (lf 1144019871287689390) (lf 68726792478821) (lf 126456722931776)) (node (lf 14966579355) (lf 14832738507) (lf 9445818463007429755056) (lf 14966579355)) (node (lf 129204361715875) (lf 15101272217) (lf 3211535) (lf 129204361715875)) (node (lf 12953526441) (lf 53332555800657) (lf 3441021) (lf 12953526441))) (node (node (lf 47830836387863) (lf 106115557171361) (lf 139104396091565) (lf 119860995244116)) (node (lf 1008911880453079192) (lf 16040730831) (lf 1711436585126035516) (lf 1008911880453079192)) (node (lf 8707709976289488486564) (lf 53332555817037) (lf 3506487) (lf 8707709976289488486564)) (node (lf 1548349) (lf 130307766132901) (lf 123155503644696) (lf 1548349))) (node (node (lf 50031738724379) (lf 125908377247941) (lf 69826438291535) (lf 123159932829786)) (node (lf 1026919682631073957) (lf 1794261) (lf 140754603065566) (lf 1026919682631073957)) (node (lf 62126769446957) (lf 139103053717709) (lf 3359063) (lf 62126769446957)) (node (lf 139100906021045) (lf 1071984270166769830) (lf 131952670539816) (lf 139100906021045)))) (node (node (node (lf 13691617436) (lf 8523341883) (lf 1630363545428901930) (lf 123157785346106)) (node (lf 14832345237) (lf 58829979607107) (lf 9372026984762097385646) (lf 139653412798566)) (node (lf 8560118009301034123428) (lf 1540279456911376406) (lf 9482770506746634698944) (lf 8560118009301034123428)) (node (lf 3825639465) (lf 122610245099727) (lf 3391851) (lf 3825639465))) (node (node (lf 99516071190675) (lf 1581121) (lf 139104396091627) (lf 139650862661696)) (node (lf 1318945) (lf 15906513101) (lf 827477) (lf 1318945)) (node (lf 1053937981860438178) (lf 1558297154291458074) (lf 3424537) (lf 1053937981860438178)) (node (lf 1531963) (lf 12986944728738600452128) (lf 3441023) (lf 1531963))) (node (node (lf 5838725143) (lf 9445602264933595545760) (lf 9298240007368016167084) (lf 128657088397396)) (node (lf 11476967587) (lf 14966972615) (lf 140754468831452) (lf 11476967587)) (node (lf 11879702699) (lf 68725987057749) (lf 3506491) (lf 11879702699)) (node (lf 68723570860085) (lf 129757943210148) (lf 131951596797976) (lf 68723570860085))) (node (node (lf 120407194837147) (lf 1026937276964839618) (lf 140203907735783) (lf 138553095848026)) (node (lf 6912548903) (lf 1761475) (lf 17249067261) (lf 6912548903)) (node (lf 864788446912544936) (lf 9298167940976811344028) (lf 3490135) (lf 864788446912544936)) (node (lf 139101174472885) (lf 57731273498665) (lf 105565196386356) (lf 139101174472885)))) (node (node (node (lf 1695919) (lf 106115691405487) (lf 130857723322538) (lf 138550948364346)) (node (lf 2214846487) (lf 129207314784459) (lf 13577312605488242360368) (lf 139654083887216)) (node (lf 1400875) (lf 53332287348821) (lf 3219847) (lf 1400875)) (node (lf 3825541145) (lf 140202699612319) (lf 3441009) (lf 3825541145))) (node (node (lf 117108525703317) (lf 11806208974138999439392) (lf 130307900350669) (lf 1835104)) (node (lf 53328528777241) (lf 8707854109071898132676) (lf 17248886969) (lf 53328528777241)) (node (lf 11611234469) (lf 14832853195) (lf 3277089) (lf 11611234469)) (node (lf 105016045559979) (lf 9445746397716005191888) (lf 92369177608216) (lf 105016045559979))) (node (node (lf 119307817394325) (lf 5033746499) (lf 1957999) (lf 119861129461846)) (node (lf 125905424130211) (lf 62128917192783) (lf 2089087) (lf 125905424130211)) (node (lf 11745452199) (lf 139103053766869) (lf 3375425) (lf 11745452199)) (node (lf 68723839311901) (lf 1892455) (lf 105564391079976) (lf 68723839311901))) (node (node (lf 120409073868947) (lf 56630687883331) (lf 140203907735727) (lf 128657893703776)) (node (lf 10847144907794660253730) (lf 6241820693) (lf 17249067233) (lf 10847144907794660253730)) (node (lf 103916265447589) (lf 69825498701915) (lf 3440987) (lf 103916265447589)) (node (lf 139100905971869) (lf 15638257893) (lf 119858847760436) (lf 139100905971869))))))
set_option maxRecDepth 524288 in
private def p1825498 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xa642b5851a8feb085c0c647f3887a135c26c83d5057202641ba47f1800e035436b47ef8c7e0c7c31c46e38dc613823f6c5230b791fae20383d68fd305c40d082388fcf0ffc32147e5842e063a3f1c5b509c11f8616c828a8fbf0ffc1f447dd8436086429347db88061312358c0730d610a0e19682828fb314fc1b8836f0b2b1abc37b84d88ad319ec331837d0ce1159e0b885668a6714cc2ca8757082914fe26b84db03f61aba141c1b1098d003e007853e80030b1414180010ad11f5e2ff837d0bf914ee29d86a68fa71f4c3ea866f071219823eac37f0706197a3e9c6850cda0df433c47d18412075411c47cf8bbe0fec31944578266115a16fc2e105be149a3e6c04303ea06123e5c0a901951f2622580170f8f09bc1ed47c5820a0fc23a6c73f0e52183a39fc21709c916ce16d84970753006c1d543a5875200741d245ad8ed606422cdc0b300b1162e0cd819d0b7d160e33d83510ce1160602885cc8afb000c2be456d81ae15b22bec03b030e06140a480ec8af708240cd82388aef10740a184228adb04fc07545678412066c07b818d0abb151c11c45598a1e1d3209ec157027900062ae80008033160c00c400f8b36003a2a9c5ad0af914f62d685528a6716cc2bd40a18ace0282298c5670ab1009e2c580268a53162c2c045218b1615da163c56d058d028629e80a0804f14cc01340198a620062007c529001d000629080008a1b143439f47c388121c0a3d8c5090f611c8e0d387228f831024264413d827a05ea0d1c0c3034608ea1bcc09906f21efe00a82048f7b16c427145a389520b3c25745998b4616622cbc5ad0b2d1eee21f841d055a0f523dcc0af038d10ee21c843b002d14b629680188f6f050c09b4387870e1392295c00f0b0614aa3dac3510c9d1ece25482b709590c66028819903221dac18c451d8a3a00023d8c1e909b11ebe0158089008d1eb606c81c48f5716c424e47a980a217223d3c6e30ed11e9609f81c48f4711b4270471f826607122cec409098916362ce858c88af07340e2808b0d71112e225871e88ab115400a84568e1b0fec3b342318026004422c422f8462006c117456f833a030c3b4823b0e1a15ba3d0c37106de005a3cfc36b06da005a3cec013002a08023cdc4fd09851e660c38183012a01123cbc2b705cd1e2e0fb878a8f2b066c3c9c209031911fe2058760874711fc11484f087430e8c1d080208f23101c1ee478f897612e432945a7869209ac152452d8b4e14b23c6c4b90c8100a6034806b005201622d2c4f709dd12860b884a08a6f169429b45518ace15423c5c1ef04591e263b684e08f0f0ffc1f545a18b4616823c2c0e708020f623c1c20d09c51e06028819d0ed2084c3b5818e8eff063c2c8818c8b13162c2c4472781861da41da87270b0916c62d8859d8b6616723bec04100d51dee19487308ef30c943bbc0c307691dd607b83e28ee7084c3948771831a1dbe2db854b8b4a152a3b6c5b70b1f16942c7476b8aee162c2a7476980a20c523b3c17109391d9623184e08ec70bf404047618356131237cc35b09b5159610686f88a47148c2b2475f870613823aec46d07c51d6e104818e8b53100c28284c48a3b16a428e45278a4e00623acc0bb042208f2292c1d10475146e292800e8a33146c28c47578242049419b833500de01cc3aac29705221ac22b5c5a70ad51d4e26d84d906e21c3a37bc1fb0ded1d4623d810507d51d363a6874f86d6114426b474d8e0e135c26c836d0ded1d2e36682a28e9313bc27982270da91cde14487368e8f0ae4138474587da11ec0834277857209da3a1c6470bc20fec320474188f612b239ec1f908a2114c39e473f83f2113c226873d8d7e005c39dc1fb09b507e626b84d903f21afe1b186be8e73052c00b473788f20fa239ac2170e351cce0a480168e6306b4263472f835a1312396c4710a891cae1c18729842613922b9c5a50ae51c9e2d9856e85c70b8c15f472583fe07f422680168e47078c0c1472180fe073238fc449002d1c760fb84da8e1f1134387471b8706139238cc48b09dd1c5e27086ef0b091c560b280208e27100c2614711834e131a387c44f002d14e62c585388a8f151c386c5b30abd14ee2d4853a8e1707bc0e3470984de005a383c453002d1c162028703835e13122d5c5ad0b551c0628a84c28dff0c9c26446fd834e131237dc2230d591be61bf84e48def07e400b46f58a12131a379c1ab09911bc607381168ddf16cc2d846ed89f6135a375c1a704b91ba61ff84c28dcf10f426c46e589d21b8e2b985a50b6d1b860d3851309891b7e28884c28dbb0ae400b46db89fe0cbc26346cd855e1b3236cc3d907ae0aec22580168daf0f641eb82bb04e11b5616c86ce8da704cc21146d1820610141f645958b661652367c1690041151627e84ee822304442c685b30a891b3615884d68d9708ac11480208b23015c02a86c88a9b15342d185908d9303ec07e86a98d520002363c051031d1b1607b818c8d870bf4360c2fb00111afe1b080168d7b07cc35746bb83e607c400b46b9883e108c0a682b1002d1ade03d86ae8d6b1224297c4870041149e297851f801e147c29346b388c20f8a28cc51900011ac6000800f0a32169c29246af888a110c00b46ad83c6071a355c21709c51aa600c851d0b5214ba353c52f00311a9617b82f985f20022351c0dd030d) (q (ReplayFast.packedGroup 6 0xc8649783210b920c8c3284321863e0c842e7492f8cc2193419285ca925b12cc32643e787a2001c13882ad05660d2416e81c3051a0f9c06d492b883e10e421d88f383d623ca3fcc06b0f8200322acc50f0ff21562227c1fd089e1362358c48109e902ee05d823c80df01bc35841fb83f61c1a367c2db016a1b3a494c4ad094e051c0bb492785960a2a38bc0e3030d0ede38b83b6924b0af4284892504b2024c00b81430389249615e8147002e02340e34815807a06122bbc4230aee205245ec40d0e5d1d4e1b388bc812b1c1c1e68095061d1c963a987251117136444584d68f1311b43c4875c8fb314243ec4923887e0ffc3ef83eb11f20364211492182e220f206ec0dd0305247e26d872509ad1f861f587e107d92476176863a825f04bc010487f86ce21fa48dc48d09e11f1e48d81fd03fe1f1a48dc189122e0c1c38384dc9233072c0568082922f010c0c4491583ce079400b491389b6135c0f9870692230a4429347c7802e1c1c3e3490f8da6107c35e814d05621172486c1f10f41242e25884b50c05220e0e581c5015a220a484c09110a5241e42884d9120b052c0c4490386f613ca480c69f042618ca1e3c3c3078e0ad417441c183e607c40e080170d7e0a7c1a447b9816a1ee247fc213042e18d4391861e86d3059c083436586ca0da400b48fd896e196a09ac421083a058c09a48fb86c20d8c4288804914f229c26b453f8a1214fa47cc2d104ce0a8a47bc48d09e923d61fe83ea91e701ec0e548f185d20efa05dc0bb05bd22662fb85f503aa2262477c19d0412209a44ec3f50c8d19be304889d0c090d5e1ab865106aa19ba476c48709dd23ae0b484929183059c0104491833a2302247c1990d8d0dde247801f09210dce1b9801306ed15be191856e8003097c00048e988da138a40ac15f1029222606b888883d307a426d48e78006038c3cc48e58a12135a471c72f0661238613582a291bf0e0c3b248dd880e1b8246dc213113d2366280828291af035c07648d583de1372469c133083d234611184f0919f13ec38e446988d2127a139c30f05e209ca466c32d107d22ee1a683b490370c7c40d44338866146a1fbc21307ee03dc45d83e28f7b118c3de870c91970dfc39448c9886e135a463c5730b6e1caa44ac16d112923161ff84c4918708cc06c81cc9183084c363423f82e208fa45fc6ef09c922f627c84da91771db427148b98f5a041a415c1ef038915ee104857b105606e245bc133084122d60c181eb83d607b400b48b3830e060c1eb83d9012a0aec0a680169163101437948af8a5216ea456c2bd0132005a455c1f109b122a626d84d703e61c3a453c6af03fe136a215c42b0522104a452c5010e09228e01d80430105228617982f10011227e0ca818c913b1184303489b912e06340c780f700a2174a44cc5dd0c0a18242fb85670be9225e3628664912b05bc2934893857609ca448c38909c1223e15682a282f705140bd488d81160202445c1fd0f41222609f8134910f07dc04984da910b024c0654883811a020a440c185031206ac076487f89f2135a02dc05100b521f61c4876490f70e2418a48798712139243bc37d0629055628484c482a305540a8823890eb07bc0c4487386421da2438c5110e2521be0b4823290db06541088057031d14960ca82090a4921ae23184e290d31014264421d820e0fc2026c21d009a063a433c1e30389202e0ae81788417082c405474989f61d22042c23d010a08e2432c4f909dd218e109818c90c31454388485f823204740ac817a90bb06cc263485b82e215ea3c0c3210f0121660358067014a033242bc28b07e102a605480cc90ab110421f801690a701040c246a984fe0a04354485183fa07fc00b46dd89b2135c0fe81ff0db91cce26c84d707ae0264399484f83e207cc3d080170576135a426c1c702820732421c1c7039605843db41df81ce0f5a05ec1df017a08fa127c36709ae136c0a68843002e0adc1df83c9049e02a4064484381220254421484b888210fc0c18187012a005a424c2af002d211e1c48662908b145414148438a0e0d9c18783c907860b3415982e88ff30db426d41a183421fe2383c4510e0d210639e865e8ff308343fc87ed09c91fe60e887f8907f100c264483d834a030c11e47b5841a1ed241dc27107b520e617682ef0fa520de1ff84c8906b20bc311481787fe205a417c20d0fd307443f443b3841a1392170c5090c4503161ed856d0841027e1a9882e801f0ed41d9809f018a0b840074833841a20c60e881a2905f01bc19b482d8aa60cea415c53d0ac120a621e84dc843710f41ed421984360864353482783aa1ed6061823a86af0d5c3da482586a218f2411c09300d5008e011831490431c3c26c481f8c12119430245a38b460b9a40ec4db09b2114c35f481b87060c5240cc68108c619fa40bc7df050e1b5a40ac0d90269204e104863685130a24010481188ca18ba400c62d1002101c2328632901f0834311480d86c61cea405c1d1017608ea404c44107b5201e1fe83d68b2b10c4170849a8a7f14fc1b083630b29201635784d89007118c35545318a6216f2400c62d07fe18ba3ffc4d909b60dc435747fd864e130a3fdc3d907aa052c07547f982e208e22b5c43d0ad61e8426b47f781ee1d723a5c0710d5115ae22984d9029205041ed841f084209b416a874a8533) (ReplayFast.packedGroup 6 0xaf43b149b18c5a19ec33189b10ba126ce31a86830cd617644d8c0c300b525b635e84da92af255c4b648fb91f6229a4d7c13301b5023e0478091030926ae258866a887310e44d5416182c2071a3b1c7630691096648a821f04b126b631d83830c7d26ae14f88b691e723cc00b41a5834a1ed2237c46f05020f824d4c85109b9235e09f88d6934f028c04380c8934b269407486bf105126960a4843d01c6214414f813493471aac30e45998b3216e2425c3cf1095268601e818a879b0f3402f490189ca138448084651299267e0f886be87a3235407486be83cb07943d6823486bb0d641ae4279838e072c0b0813680bf0bbc02f82b907a209e24cec2ef12a1266e10b80b2933317943ba8664932f0d0442643d187a20bbc02f82b905f620ea4cac1eb0be905060a084208d371a5c2f9869b0c6e1884359854d03b91e262f7869301ee1e223c7c69d09621a2a2fdc78f0bf612dc30141f98a1207e24c9c4bb0c7126462db898f8a96263630885e10c860774311405f85f6017a4c5c2db092926261c8802082af07140ab8254930f12c4324498389c211b44c1498589ca260c3b2890093071ca431849818c1212ec32c497f8f1a17e2474c4fd074510be21786448ff31a4427047ab842618c2364c07d039909de3b284630f55096e16b82db07e108d609380da80bf0bbc02f827481571b2434b405f85de0bf402f895304b60bbc1e8883b00260bd44be89530812101c17e805f04ee0fcc4bf87b109ae13dc25e84bf0a0e19142fc8047001a1fe403e80ab069208d41bd864b0c8e1b243b280a9815216da3fcc0cd0ff2192c36480a90b6e23a410984bb0c491b26349894d0d9125fe13b82ef0c1525f61ff8274929b084c317480b826607323d2c1eb0f4a256213bc2ef0e8e202a080c021020209da4a0c3450399239603e83910691202e02f88d512a10ea64a686a084ef2504010425b916e0022128c41d12ea125a101c01f0751020634a868d0d3a17c431a846507ed017e177827505de017c20483ff080e09dc1f9874711ca020426e81cf00d2184434886ab0b6e16f429180a90d2617ac42d862e8153202c32340698c421a5c34f85f30ace18da02fc2ef07a202a441d801500261d1c1e882030c16254c204800d080e0f440d38795030e0bd417e804500d212f402f825b02f2055c0ac80db0d8501a60d3873104a200a405580688407004c101860b0f2b0bf42fa42778f2a13dc17784d709b20ae413b86bf029220ea405c58f0fdf191435985e08f2b0bbc13a80a9080e0f4441d840905fa1e5430547998fde18ea3cac015002617d41018501034e1c4427881870f32017c405825a8beb06240c181ad0089077607b879483af075c0ee85f492db19f430b896d0c55203e4078610885310a424e48138e7e25f430d40b390261882055c0b301560d224bdc39112f60d224bec7650c3925ee05183c492af0e0c30a4811902218ca040c95304e2255c20e842112ea004c0018081003a125a307c6670ed2175211fc5e50cd208fc31341dd83ba183a4a3c9470bd125e601087c500111aa607e80550d5125de10486248103020409782db069125d620e8163084125ce4b984650e7e18724b9c73f0c310396072818292e3084c30745318a6206e24b7c129084125b623687828d2325b423284630d2125b6349846d0d3125ae0d3818492d304ac2104967816a008239ec5090e79259631c84bb0bf1258e25d860c86bb0d7400b40a985f602a24b0c6570cba23a432a495f812e02640c440a985de02a24aec16909dd02a63a380a892b713ec39e41d783ae07542fb495983d606224abc95304e2005409a4955896619224a9c2ad04c609c244bc8970bc92546324894f896618e2305c9310cb612ec305494d896619724a5c01f04592526130828a843b101410e46b381ee1aca054c0a90d85080e0098015040502a617780a89133192425a8898928f05c4316494582ca250609680da8fef1db43fb40a9815225021cbc4e509c606fc2328396925f05a40b0841e91fb24bc47e868c9283001c13a827107a20ab44a08943816a02b41a4494180421c540b080da927f1924498c4b50bf102a6177800712620f44054829b107508d60338069011e011a054c0a9003e007411a893107a202a400e8007000624f40408013107524f61ce834881530bbc054493b8c9224e62588640926b242c32449338d1211b434340a98152001c203827481530bbc05440dd835603723f3c1ab03051d7625c860a87cf1a8433583830d050f9649a8662872f19f41c18664837f1a7c33483830d0102a649980070006081c1f9893107a20ffc204827107ca003400982ad06f60e5c1c788b707ce1ec446a84dd09ae02a402381bf097a12fc03580db01e2191c364864b08ca139c2db858f0eb91b2634b862f0cfa19942f586910ba6237c3f6892087cf0dec204800d000624e41f3831d0c920b0410383f3125a192c27285b70ae6163c18a831300ae01543f3827f0d921d763ae86448f131a7c34987890d3124e63248321040e24b432584e50b6e15cc49bc3150b3701442e343e7803e0074119859b0e4606c4023806687cb0bd41e88933000e09c41f382ad116e0d241bb81c307ca036a49ac3830cf524ce00f8007073a24cc1e883ff0812042c17780db04e2070c156834892670bbc498c00704e924be25884b30ca5))) (q (q (ReplayFast.packedGroup 6 0x39c459810d823a04640ac810c806b264c01a85f903f2254201ac6430c22045c4c980350c721acc3cb85f912aa0dec0bd89c3070a0a0417f899112010f962ac85de85031a7c0ee876f120105ee08b89930c721e5c25b83e4822f264c31c86b30f2e17e44aa8281035600d410189c301ce22cc086811702f6060a140c9930c721acc3cb870f0502192a3cbc95509ee17e44bd8763896e19023a7c7690ed626e2359c95513921acc2fd43f587ea1c342c687748b3b06cc2ce46b3880e2232254c4a90f2e12b21cbc4df072d093e283824e89ab13543d8456b888a25a22acc3f90d65142e177856a889f142c227879f123d143e28785590e9e1bda353c4df130915760ca855c849f0cac1274157843e055a34dc133121d135626a89248d0f00544834621802a1e9204ac4d50129186e2b587f28497092c44341b7836e266a286c23713c1119e131888e889b053445640f98a3e146c35380f90a3108b621e83d681f3119c07c83e2806b11344a880350a1a0bd4116453f8b7a148c29cc63f0c4617e441985c68a1b14fc283835b136a1be426b879d101a1aba116c643089a254401a822d079a143432386110503190444e82808a1b10f41ea895307ad0e1621e89a507ad08b6116864a806b0bd401a83cd12ca06b41c286550d0e116645986c2870b0e141e68951045a113422c85090a0e259432589df01ce255a1c2c951089a08b422c85070ec50bfe34b869b07f217ca01ac2f512a21164283844d045a00d430d8620806b08b4286895108b2141c284844d133600d41cb85b70b7a15cc29182ff070a189c33085cb13461ed449081cf0bca0ee607387e6870b08b4226895108b2141c284899b006a0e5c2db854b101e15cc2a585070a12171c4dc8051103618aa17fc3210cd2175c0df8768806b0c84336865d0bb618dc342869f018626e40ce854f0a9614e429085890ac6016c3b4823b047a0bfc01a838503a605b41dc450d85ea254422c8507045a1424226850d0d22186c35585b70a96203c25b862d0ba226e4331461b8642185c30a861d0b86186c1c187a711bd1ed631386610b9606743da480f8c9a18944dc85c88d0f12dc34347638ec626b41fa86408ec71964387c4b70d15143634784b70cb911664a8845906b626d437c84d7029a1d8c3ce89d1040111664a8850d08b225ec4b2445992a20f3426184c509ae136c0a682f5089a11644f2879d035a0cc2286c951079a0d841b1850d0e0e1cca286c951089a08b41e685fb0ec207e43a1850d0d361a444c88699901e138a286c69f0d261a4434c43e58c5a0f942f4444d92a20f34282844d11920d6c4e2444d92a214344e48505089a0d6c37c84d70f3a1c3c048808b078a0b942d3488d8a0a27c2226c9510a0a0f3447d89c50a1a141426b84db0e1e113417d808b098a0d242d381b3111a007c1648928938b0d841b186bf0e1e13640a285a291f70bd447d45a38b4612ba47dc951079a14143c0c331098513e61c18780845b25441e684f7098a27cc11688fb138908b64a883cd09ee1694279816909f214fc11680ad13aa0d841b186af0e6617ea4d1c9d70bf913e64a883cd09ee130c4f982f5098a13e44f289a293e725444e483cd09ee17ec4f8c9bf088e1cca3d4c7a90c9927be32383f90bc127b615883d49167038c45949eb92b6192a4f4c5010986279e26289e583620cc244bc6650cd217941fc889693c7039c0d588b293c326740ce85c093bf0bec36b49dd81c61b5a4a9c95313b725d4444842087730b7c1dc49d9929613d24e7c1970bbd25de05380ce904f08242e2465192ee18942e4819d0ca2193431285c9104e272e2a389b9833a26e24cec195033217124adc501098924f634184b10cf5022601580890089202615e82b5095d1ebe3d78062879b0bbc4ce89cb139e101c1e684f7137e207427985a509ae0bec21e8707111a23ac045893c879b273c20389cb133a13dc40e895b079a1afc0a488091345275e25d864c939f273c2fd49d589ee169426b84190691274e33184b90bf9273e4ce89cb09ee272447d81f91345272e4ce89cb139e141c1ad86f9137e135c21e870713a3022c04885a706920b241e249cf933a272c17a89c392ca1cf42038409079a0fcc4e186470d36255e3488645131e16dc4c286ab12ad270e21e89c292f720744df8850901b022c0488349078a0a8417447638df20d6c40686f70d9a0adc4bd87629397272c2fd49cd897217e24e5c99d07e626d44e582f5135a190a4dac50706b61be426b885105620adc4bd89b4935b192c308828188ca1e6435585b70ae6163c1f083e3135a18ec1408314939726744e4864683f307e428481a703ee1c7435f814b03051ef621387bc87cb1a3c1f280f703361dca4e4c505089e1afc48f48979332153444b455d8aba227a4e3c68b08ca1a3a4e2c1a7134713cc277894b11d51fde01d80088d331a642f787f71345270e1ed80e30d8514be28084f309de0894113852e93830354004446d8c8a11b4325493392661a3a34ac68709621a524dfc45106c2135a19fc6bf067e11144b749bd8c4a12ec2fb488d85aa0a920eec63303ba17ba432c6670d8e175233fc67f0186175227cc4f906b621944db82fd0df213cc44688eb05aa0d224ddc66508c219a24a5c01d129526e610486c6936f007400d84928b23038c0044281850209fc2c849b58026) (ReplayFast.packedGroup 6 0x1b0a063c07b008e1c3c06384d503d2087c19e802113160a7c16b821d029d031e38781c1008e1c3c0a780210162031c4a0407b808e1c3c03d8403029e1b0c003875100420e6c03e80b51255057618f88c682b3031c390414f85ae0b6c1f4407b808e1c3c03d82fd0d86001c17a8345025a006c05a880b092a0a2c47d412d804204b40e6816905161f12098c3ab05122302093c7f3039903860ae815907d5031e0af816307d501ee023870f04b6007c00e86c3068a230a023c0470e1e04c403d84030a2211e417282d1095a129c0a3835d078a0efc1a4832f02ea269a03dc70f008e04c4121801d06b61b0c00382f504921454382807b07fe25f422a800d024e081c063814f0536079439180d701c223ca0f2c6490c8e192c11084e30b6e152c25881678c06198c24785d0829f0d641ae8341122a059a093c14f05362454093414f932e0d7203dc515000e1c3c16c84c501aa03644ef827508aa07941208245029e072c1ae807a83cb0b6406a82d103ca0d7415f429b85360b8a124c70f008e0d6c0e08248824f07140e3812700f701ec1a382e3002d0926361800700061c3c02381310486007c00e835b05b2035411987ad11fa164412983d684870a84361422188c61912098c70f008e04c41ff835b11f904c6023835b0d8623f438782f507e101fe14583e8808f1c3c023840300fe1b0c00180070ea204c400e84790e6e0b641f4810301aa0364493800d046601643918513095a092412282430996072c3d7833082631c3c02384030d86001c3d3807f016201f417a81310516100c1f680d501b2072c0f686d911f904c6361807f008e1e9c38784030162088417a807d0262001c1bc87b503950c7e18f865a86f30de42d3859980261efa098c6c3008e1e9c098860a863f1a0c18f866a808f011c38786c30bc616640e0870f05b20354391860a85430a8424186d28bc71b0c2cc81e906820a7a2ccc07f008e157600f801d04650d8646f8644853f0d8435f86bb02cf049c0e54047808e1c3c0e0807f0d86001c023870f05ea059c38780b100fa0884103813303960a7c4a1844d08410a7e0e785170e1e13140c982f5000e0a7c0f583f10d36117c14583ed0da203c4329855c87e3001c00188ac83830ffc47e40b191821c5436a83ea808f01fc103870f05fa1b0c00382f5038217cc2cc840507fe0034145897907e2088403e80b1014e03c406c81cb0bc607cc0f786bb008e0d841a486cd097a019432289bd1302162c49289628be705a424a45998e1e01fc36182f5000e07040b3455d8d3e18dc306855d0be5104e209859909c507060e0833f0266137435b81ca918f0f9c341866b0c6a231c189492b839a1ed606c82cf85160fb20b3c28b02cd0b2e2848704857f0b643d68915057e0b3c16583e88bf70bec17e83ff115907a628481e88abb05c42ae407f85f601fc3da88fc80ff0bf43da80090bf607bc06e807e924b118c3d1862282cf0fb41f481670929206640c8684921f17dc483c4b90c591b261f5810501b21b2401048fb87e225e406c86c891cb191432588df88c6191a464c44509b9109e213864491830fb446083e88f6b0bd438783ff11920bf446f459187fe16443da48df8e1e0ffc17d88ad851622b436b48c991920b62168c2d505a20fa2464c2fd05f627044ef42d987d60b641f648ad93820fb2454c3490b4e0ab44f646db835a1b6a44ec0f70ca5223e31388730b89094e3ca820482eb14440ba835d078a094c262407f838e071403d807f11ae17d2443c0510b891e5e00387fa8e1f00d44c9870e818f06c406387968f63088444346f983661f021adc50706b61be43d881e903e61aec15b86cd078a0efc472832f0191223611184f288bb004c008845c8f131c0c32587f90b6e163c3c44887843e008226ac50909a905860b081ca88db12bc253815d02ed0fde320864308da0fda436c4b50c0121364c1894d09c90c9631c83250b8d20ce07886529043170425a85d88fdf063c3f2897089cf25cc39f897109cd1eae20481ab022d14e629c8610806b0bd401a47898b1a1e223d1c2130ca51dc60ca819b0bb91d7e0ca818e887310e44a684390f461eaa381c9ef0c8516363f786428ab316342ac4657829203ba102c14d0409194e3b884e283f3144c2058702806b194c01a81f90cad1a3e34789c70ebd203e111850109ab13540f446578bf6194e31c80350e7a25521fbc3f70bc1178e31286530cb2197432b87bd0bc51a4634884e2806b00d40bd480d896e18e221cc69109cd04c60998131125611cc010807d039610e40f5413188ea04c4495479580261e523dac3d707b20aec4ca87958022116a385c0e3135d017e00880e90db100d601a896500be25421b1c1ad06c50f4620489e286c707ac45a818501d200f400b405f92f607bc3da805f0e1613441b183d10f291c2e0f788d50e0e1144229807b11e61c2c421812d046602d400e85a680bf10f41e883db00be0f5a3f9c84d026d09fe13f83e08fcf0e7c11584f28f6b13dc40e89bf0d7502fe05f83b48eff084c0ca877e8f63135c4cf84d88f4f1414454836106c61aec41046a9832a152c2b9886d113e063c35483128f4b1394270820708be115a0fcc1f911f91e764d586628f2f0cbc014470f8bf205ec4a8850712f51ace204898c85ff10240ef428188121bca0bdc7630c710466258862c822f)) (q (ReplayFast.packedGroup 6 0x9c41a8828704e220fc0d684030dc20bbc33c865f04c218a2143c2ed00c509c6201849484cf100c370805b0696018c10186490c7e192c1a8826705de18a2133c327065a18ec130c72b0b6e152c24885c6848b001c3f040638696018c101c505123d077e2c286ef119505762b985b70915033e33184b70c9902ce0e581c5015a21ba047c207038a017a031c02f11f9017e05981b712e1016e201851109860cac017844f11f9011e27184e1008e0e2431d4047842618a2017c403005e001c071880700be0d1425184c3008e0cac36b404780be0d1423b8403005e22cc00380e3100e128c03184c3063a111c21a845f08920a9436c81ad0326257c1ec83d10dc218fc1818047011e00cc04480cf00b60dec1a487d480b713842db85370ae60564259805b0c99033e47f83e7136622fc29a408f831225640e782e30d3216f429184b3011d018e3fe86d680bf018c288805e80c7100c01780e307a21d4400386e10dae1ff4493828b08f224a202fc02f01c6201c2248447084a100c45981ad03261b6400386e109fa128c47a80f100be0bb440b405f87a21b5c021864b031225641778839039e1d342db85b50b7a152c2d5852304ce023c26783510cbe16043f7404786421a84342866d0bb60a84122402f805e017c143802f00be09843c2827108060f5425188f5020e006c22583d90a0a13f413d82b30a221b84031883f035a05fc0c08203019e057402382450c9105763cc83730c96026c036815d125a19aa02fc403068a077c02f406384e21444201802f05660cc4260879909fa141400286e10f0a0f54006844b0892128c01e836311ea041c00d805900c602dc17d83570fa618fc1da85850dde1d341d442b385e200ba138c02f08061d84134805e834b172c33087770c4d057631e8389062615c42b985530b6e0cdc394863506aa1892070c611036e0632017c40307a20be4017805f124e0a2c070810705b10386070874080bf1d141a2402f85f2100c1e8805f005e112c00b83d50566123423c847b059d00be201800905e6004c0178345094609c41ea408f8bb217c431a81a50c3d00be28885050806002417982fd06e60be427e8031005e00b41e886e104f611fc04780cf0642026c0f682e302ba0a6e350863706b61a12047c1ad011e0a6a1adc66d06b6176a0aec4b302b911fe17c801d05150b3e08382ce83bf11fc25181de892b130c288863e891b0fac25580e1020d102e20586f285130d9c144448b8b5e15fc2fb874d09c20d4419b806d096612c4312862d1002122c0e781eb099e09bc21283d489171d342728207038d031e3948213018e16da22ac6010c56084c3af44338fda20c2218c051064621da200c43108650ff626d84450f3d0fc6195817286a703543f040bf86a602fa1abc3570cee1a0c1a6865a8793141c0f8c4d909ae07c43cf43c5889a222a1dfc40509890a9616882a487570ae41ba43a7874e07041d543bb857a0dd21cfc4d7056e0f221cec1a70f990e6e110800d00d7010c0d6832d121201aa1ccc5050db904460cd80f702221dd21c0c1f70a1213621b5c50709b2135c1b5885086f3061445a80430e710d6e1d683110cf21f4c1a88726854318dc1d6831100fa197433c87d301ff0d34393401981fe15042a1851d00320e0413e8312826b21541ed80e901c6212409a42598802077a122c4b305c5070617a825903820bbc38785fb05410706177807d0e1e0704280824486b310143b0425b8c3e082412d42a185420bbc47e42e592be17d2150c2ef0e1e096427b85a509e61c6424082e5015a0a841ff881d137e22a4226873285cb0bbc387825909ee1c641728020862f148418b434587fa0fa21a0c0d9020d02ee04280ba867b05bc216849c863f030c2e3405b80b61722172c2f505de1c3c12c82fb003e123447b816510ad0b8e30986510cb50afe3e7862c84b30964150c76305de18e212cc2ef0e1e0e641ff82fb04b1099e13386168163006c00f80b10d61016e061819d00b50a7e4d4885112090a6e00680628513213c26d42758c46216c2f042678f2618aa12dc6830cd617c430f85d902e226e42a3883c84b30e741cf81748183030411d424984ce0fa2122c48b13b1090e27e87da843b1a7410e8632848311dc2a24221865a1be210fc00b0f5508762eb86810cd218740f2c9cb11dd0736196885c83830e7438c417585162302075c6d70ff603ac00a827082e7141c26141638c2a184c43985c282b3223c3124131890a108a03ec70f00f604c400e839f045601f43f386b109ee056400381cd05ea036414581c107d9056603e81278456006c093413180f604c4387815907fe0e740108229123613dc47e415980f604c41ce870f0d860084365848d0d9104c603d870f02c60bf409883ff02b20082047c08f0199058e11488f682631c3c098802105b203544ef80210e1e01ec0acc48b0b4a23f2098c07b0e1e002409880b111ee0082098c48b050a0fa2096c7190d95031e2a5875e80f71c3c03d80c7025a011c1c8839b0a26100c4f38712825b1c3c02380c70806053c0968751004104b603d870f018e100c2898047029e230409683ab050e02c40988159001104b60a7898908f605cc3a087b307760962063c047018e02d403e807b09aa1ab430540c7808e1c3c06382fb05fa0bd4096800905420eaa096c34505ea0bec387838f025a) (ReplayFast.packedGroup 6 0xe141ea819d93b60b44233416b833a030c231886b0ca616f40788523124208f42f2816b03561bc201dc2e300750ac607382590e0e134c4d0403b80760ffc374829d11c50a7e2e782490a9e014418b403b853a00140bd849905c609e4325825702fe00ec00a88eb0b4a02d41d3429d8a0e0dac13981ff0e0d05fe204876082f7191c0bd817f12a1086602885ad086105fe4b284470a0a101c1cc817e83c3147c10c852b0ab607840dd807105390486216812108290a7628d852b0fba14b42ad812303c206e2142c4d909b61c1c1e7895e84f30acc21e88a70dce1b7404c813484e7136426d84530f3d08be1c9822e81d71fec13080eb050a2522138c0f103e1099635282f713b9095e27b81c789e613c44db818585b60e9a03cc5090f8500e612b803900f206140e3809b034e25da12bc1ad102905e621a87ea82b7102400581168293095c12e815b02f1050621e86e709ae026400b8149028220ea119c44309ae1b3415c80c4845f0e5401041f583760cec294855683e7119c16a841e83e30b641f687e112921e5a0f7c50709ad050e21a843b086e11d420d8473094612942388021015a029c0a181ef0d1a1d740e586eb045d07be21a8938830715343ba41618b2615443624143828624d20a5c3510c7d050e0f681f5045d04fe20f82d5084104f620f842305620a8a09bc4ef09e20e8c4b34067865a06b402080668237072c0e280ad046503fe11884d881db04cc0e540e587ae0f54074870881bb142437e40d78ba20fec2df40cf8cf60fec2f3400f90fa16ec2c483890b6a154c04f85970a7a118c10b81bd001e0ccc20b400f801e10b420a40ab81aa041a054c637038218a204bc36709b50226204895a808b00841c988ec8077089437e403383e21c1c1b681f309b500c627f84c2805712e43384015929613c416d84f28023069c37a400580660bcc0028033005a0222002c03b0066000c015850703de011400a8011105210f4002802d030a12fc3a383d4802b00c4019401183de072c13c8011002a050c1ba88d4811300ec01980030056141c0f78881002a00441ba829e80f722fc2c2404585e600ca01dc02b09ee0bbc03d403786461c9a019c02b0a0a13dc283803703de025c46a803b01520b840198183030a011404482310396106c099800900fa033c25e82f704d20fa405540cf85f20bdc055c0cf01561f4c190863f01ae197433c80ff0bb5035e06b864f0cb21ea4232827081af13e425b85d08157174c06e8696806700ac054803b00fa025c46a850509ee1424283803703de064c0d584bf015606242fa8033011208c40e58161083604cc08383eb00120bdc06b864a81bb199432a84f90cf9035e3e98901064216dc29b880d136102ae0f7814b11ae03b441581cb0166037400380ad002608c41198423003e0a8a054c0a9012e2354229843d03de00ec0158037011209e400388e701c612fc36b40a9806e07bc1dc809711aa10f401d807d0056141427b85090a0e061443a84bf01c6002417b82690fa6098438180ab0c9602a421c403b812e235401581ef00761c1c228804306f221d426083d3061d00ee09f809711aa0a7406b811b00560b8446a84f7026e0bb4177803b05e2039425f87e104c904de3578443008609ca08dc1ef02be03643db888100861aba06bc02b0a0a142409e803703de130425e818306f2002c06b88d7088604dc0af811a853b00ac04b88d503de20ac0e580ad053a061417788a2853b072c05684c105e20bbc4518893061d04fe04b88d50022050c17780dc812f00ac27b803703de134417d8883012e1e8409f8307031109961fb864a812f0b9406b813f00120a7404b82e7030a12fc13283d4853b011400b818511020ae425f83d4805707bc26d802b053a070417dc35f00f500ae0f784d909b60af4159800305ce201400b884300561a1a173c011012e220214ec1ef09b2136c15e82b31106050c3d0801705ca025c06b8880806f07bc0d688530306061403e803d006e037409f8017053a136415e84da853b07bc0d68185007a214c03e803701ba060c06b813f0a1213dc173801b026e1abc004801711aa0ae400e8505053a107424b82f9097a0f540bd42f990d220dc46b42e78106058411981c681bb07bc06e42e389ee192a167c34d0c7103960f78183030a15f446b804301bb2464415403b83de06ac06e80e5030a0de401d80430886210c041801b015a04dc41542b383de136426d86e70e0e114c046895f01c609e2152c7e104d20fb2112c4f7034e0e040fb88cf054a0894287840c854b07dc1c081a709ee22f4113c707079e2682112c22504ae13cc04987ca844b089c112888504ba051c0bc41fd83fa1362150c4270c81031621e80c485371abc26e428787921af41fe427190f60e24371417f87ba13140bf84d880b706ac02d4263919e0e0411883ba84c31f7c0efc36907d90506226809907b60ae41318141002d05de49484a905ce00540bb415d8862174202dc02f0b52016c47e40638cfe18c202dc40302fa1b8402d8063107e090c2d488cd064e0bbc18e829b0c7e1f4c18e863d02ba189c0ef81a482bb1f4c13086350b8a05743b442498c56173c4dc861680ff0924168807e84cf198433583510cbd080e133872a80c70d2c02d820300c6192431f81c11049018e1a5820300c61922133c5b70a961242031c06304ce)))) (q (q (q (ReplayFast.packedGroup 6 0xc420485e104f2078401883f305fe1914323822f08c205c417ec559085109e64bf86db127208be32482fd001d017635d830f00ba0e7a064c22f019101a613c806886ab065c0cf85c0869316c4448404f8716013c18a4215842a0e1a1a3c32d0e250d160da87da825b13f409682cd026d0d0e3b78734867f10bc32043318a0611dc4684173865e05ca194c32b10e10c862838232863f0cac38041818366019a074c32b030203a41e98365061d0c5e13583d6860f093c0f842ff880e1b7a17ec4ff04650bee3ff83c5114d0bde19684c8853b1f1c135c0e3114109a61fd81710eb2021405d852d0802128212bc85501c908a627b84f08437137c10d422589be2402094c09904ad020e04c8224805b04a419f86c2801300b400440038006020a02cc00300b1087642a813e82f718fc1be863c82c3024404380ec82b719941fc85e482831924098c63f0c7a171c311812f86a201fe1918140806b00d403f4065807e0cb4032410b834e14040a440398b1617140cf85de806b042c098843f03d604bc0ef804502b600d421e80390e3e13d435288a106f60c841ab863f0c76171c39386228073058421f84350262042c02282eb03d604bc1e8803510aa10f414e822b045213ac385802111420dcc01c800904d209ac16e41618262042c21f81eb025e0f44278829d0e160b62097c489090e106c010822b0389011627f82f5045608a4022410b87a204c40b0884b097e069c21f8035002a238408582d909e213bc21180b5025d05860ad83d110aa10f421a817b034e0bdc16c80e302c2245c17681cf043a263c17cc56304eb09d4308410b8912106c08582d901b7038c06d42f78262078401842f589fe13cc2788489045d05ee0ad8131099222cc26286a509fe2284198415b90aa0e6c0074131826210fc0f5815b02f60b66450800e82f704cc071871f128a046a0adc855073a003a098c855001e0e740078035087a10d4325805f02b6145c0bf82ed0261058e34986190ce617ac2e9862f0cfa05c40b1415b8c96056c17686230c86017c4c785b709c611940bd415b8356056c19787c0826326441cb403580ee04c41778034826301fc1ff8131034e1162098c2ef07fe0bd40e0843d086a01dc28b80eb0f0101fe21e893e80ef0bf4360807f00fa215403b82ef0e1e0ffc1a38131090615dc16c407f88820d7417782f50e1e0ffc17b8349083201fa17bc391071e0d0c098c021025e04c20dfc80b0d9e1b4a052c311075a0df405281be85e70dc4383412985e20dbc3d0844512de04a409f82a2814b070433a4067801a019c0d6832d0efa029417982ed00b1042606a810885cf00fc14d40eb8dd216741ff832d0e5e03ac3f881f085cb21b434142e380822162170c32708150b6e2fb82130c1906ce19681b310d10b4612e8255014e221215cc2ef001d0ad60d586a285672734301407d85de01f2158c1b3077d04b609684f2853f244c3d0845311550a760b2810a850b101c3cd426588ca1e8a0c5c3df0bee1774306881f04262272064c0c9014e0f1a064c3c703160322130c8310fd216fa12cc50d133a17da127c2ed001d093614a891084670264195824f098d026604c800f0a0a1c92113c32f0e61026604c897e8437017c30a86610b9617f431384330e5107fe10b86c683c30cac007414589e202d42774115908e19c204cc505080e111c0f084c509ae136404c8145049a005c15c82b50f22045423641e1888e141420384af0986135c1de88090b45077e28088d083170f1c009809311e105ee34f861d0cea19a41c483b282d7077c1f44163841a15943f6883c82830df4393413589b60eec26c40ff83fe03fa007c639096e003c320411d8bfa1f5c1c181c10c19045e028819f0ed21dac3f2406984660502007c00f12c901863b68774807b06ac0738259023a051c0b1400f92a205ec002800f02d60ffc20481170e1e00340d6877b0652142428384f700c201a4414803d075604d201ec03d104501a621e805f0932073c428806903160ab410d80e30d49062e20e842108be047c34c85b50a7a06e4308416b84ca003a0b1c0e710bd058600389dc822f045c07188e7097e0a140ff87070dba0f6a0acc5df02c20f9208bc6a5001d01860bd849900be192c4c8869080770ed418f8622801f003c0d6803b03ee142406e822709b100ee01d84df000a017c14e817b093205641cb85b70a961acc14e803b09be05ec24c800500be0e5c2db854b001e06b44c680e70b3a1be408b80610316134c17f4159801e06b401d84df053a00141ff872f11661e64158826104f6056436187d282b31d342db8573062618ea007c03b02d605ec002829d0642003c0f0838309be017c38d85b70ae6058c0ac874f0b8d078626f805f093218ac1248617053e152c13d85b7072e1e0c22f87de801f05ac14e83210076137c002817b0932142439e82790fa6003c40c85cf0c2e085c3728768801f137c3e98237064205ec24c8639102616dc2da85730aa6206c0b18581069a1da43078757001d05ae01d84df053a00140bd8639096612ec330861502d608dc284873d04f221043e98667069a1d9423185b50a7a154c2cb809f066a0484215829503c105ae00286150076085c0bd829d0cc2172c19084df093218e4313816b0e1e0e5c3e9865f0b760d342c481a482d7001430a821707fe05ac333843d045a) (ReplayFast.packedGroup 6 0x3c21e88b71141087e03c800f05da026407f822484070bd42fe41b38b9e198402884548353003c00b83f307e200fc052807902d6192c11082ed01320bbc28587d30d4e16f4291829f0a72192a0b5c017007e029403c800f05da0fcc1f8809909ee142c14f801501e6006c0a280ff092503ce1d3802112ba13ca06bc5630ac2157c2a5853d10ca06ec31e83330a6502de03c8622814b003c00b83f3013200fc05285090ffa130c38181f1063209bc18586f709b50296007801707e6026401f80a50e0606d437f84c903e20c0c18c40a5801e005c1f983f1013200fc19682f702fe064c325807506221c0c31f838303e203c43b9862280eb093c31d403f814a25fa000c213099a0d6c147800f07061cac06387730b6e16d42de805500ae03cc07a85730aa6148c000882f018208f411c83130c2202dc0e781d907620ae43388075066e1a24036856b0f4200fc14d40a5802e003c17683f301ba003c1f88099014a0cb43a1876109ee192c067c5c70c7e188c101863a814b1904002861107e6037400783f1013205fc26486f30c9606b415f80cf014a035c32340cf8bca0fec33440a5819e1a0405283230365033e10180ce802f192400b8938826301fc28b81c10b0501fe33d862d06be01fc32581c10ce1040e02081a901ce061a07fc1031141005e0078017044224fc1b0821e806f080c01b860d06a207042ff40178c9212d41f980170bf2003c0d388b31141036e37085f8802f036c324801701fe192a097c1310c7503fe0e0800f0c460cb4193832b0c7603a631f85c7025e18f200bc0db0c920a3c00b800f096a0c741958327065a17e4017863b0c7e0e0c49b85730b6e1384426845f006a107200bc3f3001e0c9c38184b50bf2005c00783d507ae09b407187e102d603fc055401787e612d42fc8293001e0cb41f984b50bf200e4137826d07a6005a06dc0db0062192c17f800f07e60c7c26481930c9212d412285f904de09b40d6831701d2005e00785c70bc2191c311817104260d944ac80430fee095c00b80b5106608d21b2c623001e18443e8856305da152c4dc863a81b70fcc26484c30c9212d400780db0bf206b40d3851702130704098891c81b7003c32484b5048a17e413783f30986144c3cd8109001e0394021802f0c96228441c80e301b605e44ac8189023e2134308805f039e14c2084c02f001e192c08480e500862564308883913221cfa1b1c8cb0ede218a122c3f3052617e2081c10304890d8607388b103561e1418681868527003c45080e307b106f600784fb0dda136404dc36f0ded014e14881210eae0ccc029403f807e026a029c51b0fba06f409181250a5a014c28c41398a92152c29e85530ac606ec0dc809f047204e444a829300dd0a7614e800e86bf18b4101867a86bb00142fc42d38c96076e169863a8183076c06040698c361024034435b8d16026434643558bc20d260cd86c4863703dc2f0430781ee13842db858f07c50bd610185c0815318ac054862685a7171c101862281cb101c22580e4855f22dc157827a84c702bc0c2425d88460b4c09e41fd8382098a0a4c1f7029207f412e81470291055e0f1888d02ae0e8216cc11d0c01046e00d811a85ab101424083eb02060b62144c5130fb50676144843d07aa08b4002838503390a2621e822d0ada107c24280ab060d05f61eb80df114103e619582fe817f05f41aa81990b7d012e05f804b01f10a1e143890d0ffd0a1e4b684d684f7001c0a7425580be194a125c5d70c6626e433442298bbe18bc408889c83e708b421e856d07aa07cc21041b38bde175c08b86688317141c285806882cb02b4001415b914204cc35c80ec829f107c21082d5054505061a4849e81670714059811b02ca0faa085c15b1331032e28481a703ee095412e80a70496032a07fc01f129102d60c5824f0c76117c07f8287049e239405a864902160a1c00784b50366019c2fc410b8216117c07f8287049e239405a81c1028102d62d28229016a053c1d3410b86c203fc127810b13d2192a085c28706c2042c452864a821703fc143824f06c2042c144864b0c7e117c1f587df034e0c644a482d70e920bd413d882086330f6406a87fa84f71404374831d0382069c22f83eb01e21f7c13d863b0c7a17e41be8318851303fc14442f583620bda085c36101fe192c085897e83170d840c5428986c227aa0bfc4f70985042e0d3895a80bb0cac28384c706ce0a2404b805d046503fe1b080fe810713dc01882b9010606ac0bf8263119e0e040e6810a81ff0a1c17a845f0c96169407f83a106361f143524357917618e207fc3ff080a0bd422f864b045213dc0a285a500620e9c4bf84f700620ae400280ff00ce098c00a42d18cf612e4300410b8f42113416840ff803e13dc018800501fe1e2c00a87cb09b6136408581a705a3051c16843398656218217ac28705c70ffc49d406b835a0cb403582e2850f191c32184610c8909e62838286845f0ffc1ea4075849a0ce419a8075071a14ea054c37d070602a20f0c7fb07b20f5406a84a30f0d011626f8044831700c432540458bee18143b8818a806309e427f804503c2089c018800f127e21fc04a87528193199c4dd8896808b078413c804510c2143c49f404584f2078427f86e905fe08bc02282f5006a252c49780c8845f13fc0f082790dd2190c311827903c2)) (q (ReplayFast.packedGroup 6 0x1844190840f0fa601cc2e685d10096027c2ca81d3053101ce0078321004600ac17d84f70002192c321846509c616dc12787d30ae618ec029c323126d012e00b85b70b6a163c29e83e307c206e40dd82c504be054c06980730e9500ae014897e804700ac0008023049e0374014804b025225fc002894a80570004011824f01ba0b04014804b0252081c15c8099016a133400781bd11b2203c01384250c22029404d802b13a60b4414b829106fa02742b885790aa6165c2a8809f024210540b3851b0246049425c852d00de170402b80b90141013e34985ef03060772011c00f0052012c17680228097026400783670656141c02e809703de08cc0a682310e62211410040238052003c011850900f225fc013c5090506032a011c2b90c96026405a80290002190431184b90c8e17e40028611084e005c3e987f90b6e190431f85b90b4216542da85970aa614f42b985bb0c7a191424e849b052e0a5404f833d082a146c44a87570c76049428c8071075e014c01180268053035402580d70132093c000828f0572003c07080290a120a7432580010fa61fe42db858f0a9602d400b85f90c4618ec321846f04fe1dfa014c0d70a120ae400780e10fa6192c14e8099087a20a4128841d084204041b887a1003a117c0958409097a12fc06684e10c2200342db85bd042e152c29180450c8e00a405f81b304c208a2025c24f01aa0a3c15c800f01c21f4c14e80990002025406280ff009610f4080404b801e0cb418e87d30c96000400b80b50c8e1fe42db85b90b7615cc2c785a10b12188c31f863d0c8618ec3228297052a0a4443d833d0b8e013c02540ff8a1203fa062c00f0c96026420484bd053e18442fc8647018a03fe0fd8078818b139c2de8523106a178204ac1cf049e035414782b9001e03843e9864b053a025407f840902361f64062841d084209bc22f811f09c21aec2da86110a7a017c0dc411b81fe093c06a82b9001e03843e98001002e026405a84090c961fe42db858f0c860c6c1f140ff8986142406a864b0132093c15c800f01c21f4c00082250b6e163c2a5829d002e03fc0ed81b2820325d4210822d046a222207fc0990df2191c0f9858c812b003c04a84d3098503861b3832b0a0e0fc4139809503dd035627b800f0a160a7c06a800105da037e00a80dd806204a427b809901e623ac0a240d589f6035206bc00f09b20bcc26d40d5801e00460de870706e21cea000c01100020ffc4bf409b8c0e12e43444079801e136404d84d680230004007801101aa0ffc25e832b00f224ec44580cb81961c740a387a080f300041ff840501aa004420184bd001e0c9c49d800f05de0bec445842500f10356008832d001d034602087171141004600083ff127603442638001080a003c0068005002213dc283806b0c96093c01c805f05721f4c3a685b70a96063c2cd891c81a30004201840507fe003c25f81a7035a034417782fb111610941768079801e08cc05a85c70c8e18ec31e86410bc2188c31f843100f21c32068c2e30001007e00782ed0f3a192425881310ba10006000801f127502a600783270f3a0cb419586490962160c03f85d0803f02a400f80bb801e0c0c149401f801e02a4176803f005e000414784c90326069c45082a505260354078826f061225640c4814d08b615dc22f848104aa192a00dc01f003605d2054c001127d029630484b906b50276015802d086212e42e0408f8bd212e42ee402b805617fa000c00f05da0bbc04783f100020cb415280f1013a055406e819313a60b4405284b90bfe08642e040a58ba200b402885ac813b003c1768001054a03c407f832d05de023c1f88039013a06d42fc84c5097213dc2b4862d0ee6192a04ec00f05da000407f832d11420a9406a80f1060a0c0417883f1013200140c481870c22073c42884c1054e0bec26b80b5084a0294325801502ea027431f8099016a1844007832d0c8e00e400782ed017602a43c9854b05f102ee01c800f1142034417780bb0b8a209c2e681390f2502ee311800f05da0bbc104856f0186035c11f40a58072085c3294001801e0bb4177808f07e2026400b817f0986132432588390a12064c06f80a5000200140d6861100be1d3448e85b70b7a152c2918249049607fc0c685c50b9a16fc07880f510b605c41f581d308be02ec0a0402d82ba19c2000c0df0992064c2618509001e0fc40bf88390c960bb404c83df13a606d4323802d0c5a17a43018947000219ea016c0990c8e192c00788a1097217dc16d85dd09ca1ef40b885bd0c0e148c0168239061e073c17340df801e036617680fe816f080c2fb40a5801e13240c984c30a120fc40bf88390c960bb4450808f01320a3c05282a501e2036421080b50d4e16dc2a580b7000a038205bc65310c6241c16d40a5801e0bc4449408f8132003c14e82b9014a22841768303054a03fc06c817f0986132407880d503e6192c284819307ae02d4269808f0ca5029600783d905da2284178835280f316842ba403f862e003a00bc03f002e0a7406f8611001e005c1f983f1007e029403c816b0c9602dc11082ed05721f4c29f83b281bf005c04c828f07e600fc11a80b502d6003c1f880a505da0ae43e983a5035201e4325821f0b6a165c45082f101fe037c146837707b20f5c137842509a60bac32282dd082a040408f811a846b) (ReplayFast.packedGroup 6 0x18f417680090c92000c01a852f0042007c45b402190aa242a00fc64b013a117c14780210675000e02e82ed013a0bbc31e80071142202c38f808b0006028c03681cf015e04cc004845f10ce07ac00f84f30c9613842da85ab0aa603dc065833a803f001c450871f03d604cc433805d05de202c07f808b005a10ec42a82bb00fe0c3c020801e80ff0cb400f402d800e2284099886700ba0bb4324809d05de18f4405806d116e0a3c19d857f0aa615cc2c3802d063a0cb449b8267034900b600388a1101601b4177863d00ba0bb404e88b7051e0cec2bf85730e3e022c001801d08ce03fc06b830f008218fc258802c80bb001c450880b05de1c7c0458003014603fc057832b00ba0f041e18515006a07ac15b82ab116d00d6405871f01160332010c8af09c1004e4318191110e189a004c00708ae2282003c8a1000e0bc40e182ef02ca004c0a780090fb21ec40108143090600d422e402185da002411182ef0c96001c0b287b1011a058431e82f1038601b4369825d051e0b2407e87d30676154c2da87a48013001c0e182ef05e20594009814f015a03d409e825d0aba1cb404b807e800f081c1778009114204cc07682ed01fe02c413d88b711a624bc09f82ad0556117c36780210f621b2c05385990c9603f404c87d3092e13a411785b70a96001c07780f10bf2236c4e7818c800f0bb4003828b0da102c645080ed0266002435e80b10f62079c10e89348163228407686bd05da04cc003800905de18f41028101021a1b2c243825d0e5a01fe22e803500fe02c2086c649013a192c3d285b501c20b92080c8a101da1af4004820502c2166417780ff0266001c018855d054604f40df814305d203f207fc133089a0aba04bc4f7050d0026178809703c625ac0768008812f0bbc31e80050c92081c45082ed012e03b40e781eb03da056c22f86cf01ea029c115864b09c616d42d5855301ee0abc45b828f055603f404e814b066903f619583c081ef1924212843f057a0adc26784b10b0602a41e040f58d6a21ba066c205019903be4d78657119203ba070c55306a20352064c0c903890376212834b09b9004627d8010815f1c7c40580af0116000a06dc0af024d035e0f5826f04d60f6a06ac0010669034607e820f03190336099871f0b3209ea065c28f116d03260b281ca805b00b433140c589ee0b4a019c6490066141c119800e817f0ce4007403380660314283822709720aca019c507065e131c0d8819300620264127885d0c8e089c325803305721ba40c5861100be032431e8045017e0e240d085e0818b141c19784c7036200c404c824f02e60fcc42e8647044e192c2f489470c5a180c06286110342003c1778114818b00c43258279079201f43448425022a09da05fc6310c66056431740bd88d603d432940bb86861f9205cc15f068102c61ff848101621f7c3c387bb11f210744918106805f00bc49c4037899a00dc17240a58002104a050c38306fa192c0e0863c813b18fc04e864b070618ea04fc4f309de08ac23e80f2813b18ec0e0817a811313641188134804f00c41c08027011207f204dc1a70a0200c437d888d02ae098c0ef4093842a1fb43ac4089813214240d381f70292229c049813480ff102416a803502f900f60738409035600f408640698a1601a2039c35307ad018620380da80a706bc044404f8c9200fe2e3863b0c7e079431140238a120a0a00bc0530b8d0006000893101350006011893b002e01cc000800b0f56178201bc4b50bee17042fe811d006d005e011804f002e192425884b50c4617e446e8640802f008c324804f0c46003c17680010c8612d403f810f0046000400b828f001e027428a85010c96018401a841d084217e422f85b3012e00fc18383cd0fa50186258893d0f3a271c030868e813b003c2fc87110dfa069c20680350842025c4ed8187061a0f6a04dc0230c9101fe03f80730b8e02d407b80170eea164c2a8819f0322014403a407f8002190a027c0010c86005c011804f00fe02d4039819b0eea164c2a886c50422083c32387750b1e167c0cd81710ece044424f82a902760b0c29386490b1e167c2c98523085202f42ea407f804624ec00782ed00fd020627e854502ee0b34494407f804624fc203800f007e03942248043010201fc05d82848103003c135895880ff192c1098023000201cc324804f0336184444d81d50a92152c29e85b70372191420886aa809f043c000828f009e01fc01a840702f2108401f856c80ff008c49d404f80e6008c000828f009e1e3c04086950842066c07b82650c960704018842500fe1a341fa845f084501fe11b800f0962160c2e8807f012b0bb43ce40818046013c3c78171046e043c0398001001e047c04b8611012a0204176864b0062096a027c0230002005c1478035083a108422f8649023e08dc087800f012e184402781710129025e09988a0812b07542bd40798c0a181c33782fc80e7008c49d800f127e00a60d680d0804700a4011897f0097003c020806700570ad445040238132191c0148023005625fc00787d9000a0bec30884f7036d00ae00783210c7e003c011802b05f613dc32580010fb2190c23284e30b6e15cc12782b9009618a431384310b89012e0008029004600ac00782fb09ee192c321846509c616dc00b858f07c2093c12f82c50b7216842da8553000a))) (q (q (ReplayFast.packedGroup 6 0xd8c06381a103ea16dc2da85bd004a179403885730a7a154c29181b9066a14940a880d3076200663548018800b093c00580070036002400181c10c7a191c0028029004213dc32481d7013a03842b08274800b190c005800700060f7c44c83df000618440058007049e191c00784f7002600143ff81cf121e159c04740138382093c0048013000900a63c6801d800e17e2006c06f0675002e04c86491262001e007800700120032003c02d05da18e4014802b00160ae4004801d0c4600c41bd802d000e12cc32484f70b4a240c04489b702d21e2a018c2b9003618f4167801b005200ac05a800b057218e431e80030c2200c415086468063171c32287790a661612003c2ed000d00ae016802b05c2003a005c02b0356002c20488b3007900be004809c805b00a400e802f0c920014018402b805a003c0158648805b00a400e802d049e0012016c003007200a415c801d013202d4004864b00be194c18d8162805300b400740078e1e18f400d800900061844325802906fe0c941a680070b920834061807b06ad00a600d870f0c7a192c1bf83250006139c01485ba805b0bb401640318062192a016c02d05f613dc325804b0063076c00d402d849e00b2017c009000600fc308402d800618443248009009600fa015c00900061844176803e8053162401d400d80d60104015800c803b01d4007801d0382192c00481810622033a00ec00303020c440048611003a00a41b083ff033a013a014c01d0302006c188893b018a0bea00ec1810036007400fc3230b8d00762cd863d003621dc2b985b7003a0d64458805b06c202d4448864b09ee02a200ec63d003621dc2bc85510006184401c875b0c45006e004863e802713dc03440098012006c009801f003a0cac01984cd0502025200fc033099a0cac009801f050224ea00fc01f002600c432580330006088402f825905de18f443c85b70a9612d436385c0802700cc25a85f9123a188c00985e10c8e00a418880030c2200cc0ea80310c9608341e5803910b6158c2af854b0dde226c4dc880310f20ffc016863d00ee0c5a00fc90b006500764988032803703e4009c9390065001600184f701bd000e00180130c91000e002801d049e000c04c82b903d2203c26a80b50c7a0d2c32587d3040e006c2744013896a004a00ec013096a00ca009c013000a02fc2fc4013802600142fc80990c92237449c4005800a188a009c0050c460d7400f85f90e46004c073801d057218f2009c01f0006093c009809d0f11007e12780130006140411181c6800b007c4c38005139a007e00986430c8200d404c8649049e08dc017864b0062003c0098285065a002c00f87ab006d007e142832d09fa101c26288e9049e00c404f8003010206d40c284ed003e036c3dc862101c607b43e44035849e18ec017864b038200c400780350c921904021822101d1010e017864b038208dc018800f006a192412786470bc204bc0b883f9005e192c00780350c9219040098003005212d403c403589ee0a7c320402f801e093c0098003005e00cc109864901320e5c2de85230b6e163c2a582b90c8e137c3e9863d016a0d7444f875f032a00d433286630cce198408580d101f6030411085cb034601340618049039e07643aa82df082603741db4035805e19241ae8195006a004c3214035800600bc32480330426026405a8035014a191201ac0050bf2109415c863d049e004c1098099072e16f429185b50aa616dc2a584df0fa6227c06a80fb06961aa426e81cf04760ec431f402f801e190411b8213005e12d42db80350bf20cac2a5821300260a041aa8642806b08dc109802f096a16dc12780350052033a01ac54b042608dc12780130c0a18041a480b704421772017c4b309be004c12780030d22138c4b0884d126603e404e402d8d1200a42ea401f8086039200ec003016a192432580471279006e2da855301a9004e01783ff001e004c01688a105da0a94082831904de0c0c26184c90036245412388b8803700bc1ff800f002600b417682a506320c0c261826f01720bc445080730572006c01a8003003a13dc3ca82530191007605986bb0a2d006e00782ed001e00bc1ff802d0026018402e81e104da0264324801f001a00d40f8801b0172041c05580730db2128c3ef828b003a157402c803700ca021c04881c880c30264324802f096a018202ec3470689007e198801e806b00cc0098930805f25fc009c00f00060014324802f002600d2017c425067e0ffc18b4013805e00c4325802d001e019c19c80390652000c02e86a70b6e152c127806d07fe0bc400987e080db003c01783290c8e00bc018864b000600b40028649001e0ca419c80b500ba1a9c2dc85a10232084c3a18767014a17b202ec02f0062192c1c48074805f00143248003005e026c0d3864b051202d403e863d0c7e011e1bf80e10fc500be007863f005e00d6177863c805f001401a8649005e192c001837f0d4e03842da4035805a003c033800502121922009c0f1002500b6007840501b1008607581b51189007e2018477048213f44748137025a24a412184ad05ae044c1f74009929e00ca003c625069a18aa001c00f000e002422f82ed05de18f4450871f1016022c036805d00061f6404b86af0c9620e445b8047051e20b42da400380ba001c450880b05de1c7c045806d015e) (ReplayFast.packedGroup 4 0x14c4ad8641096219243ec8082800b01441d680030c22066400284310c7a001e0e080bb0c9500160cc83110002000c3088579096a1544324848f03fe1f6416582070252192a000c62300ea00042b9801b0142001c00b40018036002c12780030c220024002864b0382191c31e801d032a074410480010aaa158c2bf81b904160304292823902de05b425a864909ee005403a80f30142051422f801305aa0ac40318757049a049416f834f001a225413e82c68027001432580030036007430884b50c9208242b188310026001c25c85d0800f0014325801d096a192427b8001039a003a002c01d09721904002824f005d00160038003003200041278009000a086a00cc01b003a0654001861103a20824000810f01421cd405d85b70b6a16f402b80550ee614f429181510372034c002801f0ae60062002c221001d000612780070006002c00d8611000a192c02f800113a6023c487864701421cd40cd8171017a06842dc85bd0126180c2d0852307f6216c04281d305be11a4134400180061844002864b049e017c0058007003600042fb86270bbe1cd40cb85b70452152c1ff82710fe90006002864b049e001c00580090ee2000416c80450ee60ffc138400180160ae431e8647000618440e880070ee20014000864b049e017c00d837f0aca)) (q (ReplayFast.packedGroup 2 0x19c081893a8007001400186110142178400f85c700a2067c003863d10ee045c2b8864b00120384324400980020264008802712fd001e00180070c21001600186110142007c2e38051000a17e4004863d0382192c10b84e50b6e15cc18a40098006184443b85730b6e002439a864a801300040fc81af114a) (ReplayFast.packedGroup 0 0x7891d0002000c31f8033067224c2001c0010006008c32484b50bf2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1825498 : (runProg 6 (evenMask 217) (s1825498,get4 s1825498 0) p1825498).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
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
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h58 h60 h61 h64 h91 h100 h105 h122 h123 h125
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u27 := (R (R (R Z4065 u36 36) u91 91) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have good : Claims4 f s1825498 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1528,Z2677,Z4055⟩,⟨(R Z627 u69 69),Z1763,Z2843,Z4143⟩,⟨Z925,(R u105 Z2144 105),(R u124 Z3297 124),Z925⟩,⟨Z1309,Z2387,Z3739,Z1309⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1563,(R (R Z2751 u113 113) u125 125),Z4089⟩,⟨Z709,Z1892,(R Z2885 u64 64),Z4167⟩,⟨Z1013,Z2227,Z3327,Z1013⟩,⟨Z1386,Z2425,Z3829,Z1386⟩⟩,⟨⟨Z463,Z1614,Z2786,(R (R Z4106 u36 36) u100 100)⟩,⟨Z755,Z1958,(R u124 Z3097 124),Z755⟩,⟨(R u70 Z1091 70),(R u105 Z2309 105),Z3500,(R u70 Z1091 70)⟩,⟨Z1457,Z2483,Z4016,Z1457⟩⟩,⟨⟨Z568,(R u65 Z1670 65),Z2807,Z4124⟩,⟨Z876,Z2025,(R (R (R Z3232 u59 59) u61 61) u64 64),Z876⟩,⟨(R u71 Z1150 71),Z2363,Z3615,(R u71 Z1150 71)⟩,⟨Z1507,(R (R Z2615 u49 49) u59 59),(R (R Z4036 u36 36) u100 100),Z1507⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u27 Z1535 27),(R u124 Z2688 124),Z4059⟩,⟨(R u70 Z664 70),Z1789,Z2847,Z4148⟩,⟨(R (R Z948 u67 67) u91 91),(R u105 Z2152 105),(R u124 Z3303 124),(R (R Z948 u67 67) u91 91)⟩,⟨(R (R Z1320 u89 89) u122 122),Z2394,Z3762,(R (R Z1320 u89 89) u122 122)⟩⟩,⟨⟨(R u65 Z396 65),Z1575,Z2755,Z4093⟩,⟨(R u71 Z721 71),(R u6 Z1915 6),Z2907,(R u71 Z721 71)⟩,⟨Z1037,(R u124 Z2259 124),Z3376,Z1037⟩,⟨Z1415,Z2431,Z3868,Z1415⟩⟩,⟨⟨(R u27 Z477 27),Z1621,Z2791,(R (R Z4111 u36 36) u100 100)⟩,⟨(R Z786 u72 72),(R u71 Z1988 71),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z786 u72 72)⟩,⟨(R u70 Z1100 70),(R Z2326 u125 125),Z3574,(R u70 Z1100 70)⟩,⟨(R Z1478 u125 125),Z2487,Z4021,(R Z1478 u125 125)⟩⟩,⟨⟨Z578,(R u105 (R u65 Z1681 65) 105),Z2814,Z4128⟩,⟨Z889,(R (R Z2060 u72 72) u100 100),(R (R Z3237 u59 59) u61 61),Z889⟩,⟨(R u71 Z1156 71),Z2368,Z3651,(R u71 Z1156 71)⟩,⟨Z1511,(R (R Z2641 u113 113) u123 123),Z4041,Z1511⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u27 Z1540 27),Z2716,(R (R Z4078 u36 36) u100 100)⟩,⟨(R u70 Z673 70),Z1860,Z2854,Z4153⟩,⟨Z973,Z2170,(R u124 Z3307 124),Z973⟩,⟨(R (R u27 (R Z1346 u25 25) 27) u59 59),Z2412,Z3789,(R (R u27 (R Z1346 u25 25) 27) u59 59)⟩⟩,⟨⟨(R u105 (R u65 Z412 65) 105),(R Z1583 u91 91),Z2765,Z4097⟩,⟨(R u71 Z729 71),(R u70 Z1941 70),(R u58 (R u57 Z2951 57) 58),(R u71 Z729 71)⟩,⟨Z1045,(R Z2271 u100 100),Z3388,Z1045⟩,⟨(R u124 Z1420 124),Z2448,Z3880,(R u124 Z1420 124)⟩⟩,⟨⟨(R u27 Z484 27),Z1629,Z2796,Z4115⟩,⟨Z792,(R u71 Z1997 71),Z3198,Z792⟩,⟨(R u7 Z1116 7),Z2332,Z3579,(R u7 Z1116 7)⟩,⟨Z1482,Z2583,Z4025,Z1482⟩⟩,⟨⟨Z596,(R (R Z1741 u66 66) u100 100),Z2834,Z4133⟩,⟨Z898,(R u121 (R u105 Z2098 105) 121),(R (R Z3259 u123 123) u125 125),Z898⟩,⟨Z1181,Z2374,Z3718,Z1181⟩,⟨Z1516,(R (R Z2646 u113 113) u123 123),Z4046,Z1516⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1549,Z2729,Z4084⟩,⟨(R u70 Z679 70),(R Z1875 u5 5),Z2859,Z4158⟩,⟨Z1001,(R Z2195 u59 59),Z3317,Z1001⟩,⟨(R u27 Z1378 27),Z2420,Z3806,(R u27 Z1378 27)⟩⟩,⟨⟨Z453,(R Z1609 u64 64),Z2782,(R (R Z4102 u36 36) u100 100)⟩,⟨Z746,(R u70 Z1949 70),(R u58 (R u57 Z2955 57) 58),Z746⟩,⟨(R u6 Z1060 6),(R (R Z2301 u41 41) u61 61),Z3437,(R u6 Z1060 6)⟩,⟨(R (R Z1450 u25 25) u61 61),(R Z2461 u64 64),Z3884,(R (R Z1450 u25 25) u61 61)⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z1637,Z2802,Z4119⟩,⟨(R u65 Z830 65),(R u71 Z2003 71),(R (R Z3206 u122 122) u125 125),(R u65 Z830 65)⟩,⟨(R u71 Z1142 71),Z2357,Z3596,(R u71 Z1142 71)⟩,⟨Z1492,(R (R Z2591 u113 113) u122 122),Z4030,Z1492⟩⟩,⟨⟨Z612,(R (R Z1745 u66 66) u100 100),Z2838,Z4139⟩,⟨Z911,(R u121 (R u105 Z2106 105) 121),Z3293,Z911⟩,⟨(R Z1212 u72 72),Z2381,Z3724,(R Z1212 u72 72)⟩,⟨Z1522,Z2654,(R (R Z4051 u36 36) u100 100),Z1522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1531,(R u124 Z2678 124),Z4056⟩,⟨(R Z628 u69 69),(R (R Z1769 u3 3) u36 36),Z2844,Z4145⟩,⟨Z928,(R u105 Z2145 105),Z3299,Z928⟩,⟨(R (R Z1317 u89 89) u122 122),Z2388,Z3756,(R (R Z1317 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z370 1),Z1564,(R (R Z2752 u113 113) u125 125),(R (R Z4090 u36 36) u100 100)⟩,⟨(R u71 Z714 71),(R Z1900 u69 69),Z2887,(R u71 Z714 71)⟩,⟨Z1019,Z2230,Z3339,Z1019⟩,⟨Z1387,Z2427,Z3830,Z1387⟩⟩,⟨⟨Z466,Z1615,Z2787,(R (R Z4107 u36 36) u100 100)⟩,⟨Z758,(R u7 Z1962 7),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z758⟩,⟨(R u70 Z1093 70),(R u105 Z2313 105),Z3505,(R u70 Z1093 70)⟩,⟨Z1468,Z2484,Z4018,Z1468⟩⟩,⟨⟨Z574,(R u65 Z1673 65),Z2808,Z4125⟩,⟨Z880,Z2039,(R (R (R Z3233 u59 59) u61 61) u64 64),Z880⟩,⟨(R u71 Z1152 71),Z2365,Z3616,(R u71 Z1152 71)⟩,⟨Z1508,(R (R Z2616 u49 49) u59 59),Z4037,Z1508⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z1537,(R u124 Z2691 124),Z4061⟩,⟨(R u70 Z667 70),(R (R Z1794 u67 67) u100 100),Z2849,Z4149⟩,⟨(R (R Z949 u67 67) u91 91),Z2154,Z3304,(R (R Z949 u67 67) u91 91)⟩,⟨(R Z1321 u122 122),Z2395,Z3763,(R Z1321 u122 122)⟩⟩,⟨⟨(R u65 Z399 65),Z1576,Z2756,Z4094⟩,⟨(R u71 Z723 71),(R u70 Z1935 70),Z2908,(R u71 Z723 71)⟩,⟨Z1039,(R u124 Z2261 124),Z3378,Z1039⟩,⟨(R u124 Z1416 124),Z2433,Z3874,(R u124 Z1416 124)⟩⟩,⟨⟨Z478,Z1623,Z2792,(R (R Z4112 u36 36) u100 100)⟩,⟨(R Z787 u72 72),(R u71 Z1991 71),(R u124 (R Z3103 u123 123) 124),(R Z787 u72 72)⟩,⟨(R u70 Z1102 70),Z2329,Z3575,(R u70 Z1102 70)⟩,⟨(R (R Z1479 u89 89) u125 125),Z2541,Z4022,(R (R Z1479 u89 89) u125 125)⟩⟩,⟨⟨Z579,(R u105 (R u65 Z1684 65) 105),Z2815,Z4130⟩,⟨(R Z892 u66 66),(R (R Z2063 u72 72) u100 100),Z3247,(R Z892 u66 66)⟩,⟨Z1163,Z2369,Z3661,Z1163⟩,⟨Z1512,(R (R Z2642 u113 113) u123 123),Z4042,Z1512⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u27 Z1541 27),(R (R Z2721 u49 49) u61 61),Z4079⟩,⟨(R u70 Z674 70),Z1863,Z2855,Z4154⟩,⟨Z982,(R (R Z2191 u41 41) u59 59),(R u124 Z3308 124),Z982⟩,⟨Z1375,Z2416,Z3792,Z1375⟩⟩,⟨⟨Z421,(R Z1585 u91 91),Z2766,Z4098⟩,⟨(R u71 Z730 71),(R u70 Z1944 70),(R u58 (R u57 Z2952 57) 58),(R u71 Z730 71)⟩,⟨Z1048,Z2285,Z3408,Z1048⟩,⟨(R u124 Z1421 124),(R Z2456 u64 64),Z3881,(R u124 Z1421 124)⟩⟩,⟨⟨Z487,Z1630,Z2797,Z4116⟩,⟨(R u1 Z804 1),(R u71 Z1999 71),Z3199,(R u1 Z804 1)⟩,⟨(R u7 Z1122 7),Z2333,Z3591,(R u7 Z1122 7)⟩,⟨Z1483,Z2586,Z4026,Z1483⟩⟩,⟨⟨Z599,(R (R Z1742 u66 66) u100 100),Z2835,Z4134⟩,⟨(R u27 Z900 27),(R u121 (R u105 Z2100 105) 121),(R (R Z3260 u123 123) u125 125),(R u27 Z900 27)⟩,⟨Z1198,Z2376,Z3719,Z1198⟩,⟨Z1517,Z2647,Z4047,Z1517⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1550,Z2730,Z4085⟩,⟨Z682,Z1880,(R Z2880 u64 64),Z4161⟩,⟨Z1002,(R u105 Z2207 105),Z3318,Z1002⟩,⟨(R u27 Z1380 27),Z2421,Z3823,(R u27 Z1380 27)⟩⟩,⟨⟨Z457,(R Z1610 u64 64),Z2783,(R (R Z4103 u36 36) u100 100)⟩,⟨Z749,(R u70 Z1950 70),(R u58 (R u57 Z2956 57) 58),Z749⟩,⟨(R u6 Z1076 6),(R (R Z2302 u41 41) u61 61),Z3443,(R u6 Z1076 6)⟩,⟨(R (R Z1451 u25 25) u61 61),Z2470,Z3885,(R (R Z1451 u25 25) u61 61)⟩⟩,⟨⟨Z550,Z1638,Z2803,Z4121⟩,⟨(R (R Z840 u89 89) u113 113),(R u71 Z2004 71),(R (R Z3207 u122 122) u125 125),(R (R Z840 u89 89) u113 113)⟩,⟨(R u71 Z1144 71),Z2358,Z3603,(R u71 Z1144 71)⟩,⟨Z1493,(R (R Z2592 u113 113) u122 122),Z4031,Z1493⟩⟩,⟨⟨Z616,Z1746,Z2839,Z4140⟩,⟨(R u27 Z913 27),(R u121 (R u105 Z2107 105) 121),Z3294,(R u27 Z913 27)⟩,⟨(R Z1213 u72 72),Z2382,Z3733,(R Z1213 u72 72)⟩,⟨Z1523,Z2660,Z4052,Z1523⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1533,(R u124 Z2682 124),Z4057⟩,⟨(R u6 Z647 6),Z1784,Z2845,Z4146⟩,⟨Z937,(R u105 Z2147 105),(R u124 Z3301 124),Z937⟩,⟨(R (R Z1318 u89 89) u122 122),Z2389,Z3758,(R (R Z1318 u89 89) u122 122)⟩⟩,⟨⟨(R u1 Z379 1),Z1569,Z2753,Z4091⟩,⟨(R u71 Z717 71),(R Z1901 u69 69),Z2889,(R u71 Z717 71)⟩,⟨Z1022,Z2236,Z3372,Z1022⟩,⟨Z1392,Z2429,Z3861,Z1392⟩⟩,⟨⟨(R Z469 u66 66),Z1618,Z2788,(R (R Z4108 u36 36) u100 100)⟩,⟨(R Z760 u8 8),(R u7 Z1971 7),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R Z760 u8 8)⟩,⟨(R u70 Z1097 70),(R u105 Z2315 105),Z3508,(R u70 Z1097 70)⟩,⟨(R (R Z1476 u89 89) u125 125),Z2485,Z4019,(R (R Z1476 u89 89) u125 125)⟩⟩,⟨⟨Z575,(R u105 (R u65 Z1675 65) 105),Z2811,Z4126⟩,⟨Z882,Z2045,(R (R (R Z3234 u59 59) u61 61) u64 64),Z882⟩,⟨(R u71 Z1153 71),Z2366,Z3619,(R u71 Z1153 71)⟩,⟨Z1509,Z2627,Z4038,Z1509⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z1538,(R Z2696 u100 100),Z4062⟩,⟨(R u70 Z668 70),(R (R Z1796 u67 67) u100 100),Z2850,Z4151⟩,⟨(R (R Z950 u67 67) u91 91),Z2158,Z3305,(R (R Z950 u67 67) u91 91)⟩,⟨(R (R u27 (R Z1344 u25 25) 27) u59 59),Z2396,Z3784,(R (R u27 (R Z1344 u25 25) 27) u59 59)⟩⟩,⟨⟨(R u105 (R u65 Z403 65) 105),(R Z1581 u91 91),Z2757,Z4095⟩,⟨(R u71 Z726 71),(R u70 Z1938 70),Z2910,(R u71 Z726 71)⟩,⟨Z1041,(R u124 Z2265 124),Z3382,Z1041⟩,⟨(R u124 Z1417 124),Z2435,Z3875,(R u124 Z1417 124)⟩⟩,⟨⟨(R u27 Z480 27),Z1624,Z2793,Z4113⟩,⟨(R Z789 u72 72),(R u71 Z1993 71),Z3158,(R Z789 u72 72)⟩,⟨(R u70 Z1103 70),Z2330,Z3577,(R u70 Z1103 70)⟩,⟨(R (R Z1480 u89 89) u125 125),Z2579,Z4023,(R (R Z1480 u89 89) u125 125)⟩⟩,⟨⟨Z580,Z1727,Z2817,Z4131⟩,⟨(R Z894 u66 66),(R u121 (R u105 Z2093 105) 121),Z3257,(R Z894 u66 66)⟩,⟨Z1172,Z2371,Z3683,Z1172⟩,⟨Z1513,(R (R Z2644 u113 113) u123 123),Z4043,Z1513⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1544,(R (R Z2722 u49 49) u61 61),Z4080⟩,⟨(R u70 Z676 70),Z1866,Z2856,Z4156⟩,⟨Z988,(R (R Z2193 u41 41) u59 59),(R u124 Z3309 124),Z988⟩,⟨(R u27 Z1376 27),Z2418,Z3801,(R u27 Z1376 27)⟩⟩,⟨⟨Z434,(R Z1586 u91 91),Z2780,Z4100⟩,⟨(R u71 Z732 71),(R u70 Z1946 70),(R u58 (R u57 Z2953 57) 58),(R u71 Z732 71)⟩,⟨(R Z1051 u69 69),(R (R Z2297 u41 41) u61 61),Z3432,(R Z1051 u69 69)⟩,⟨(R Z1422 u91 91),(R Z2458 u64 64),Z3882,(R Z1422 u91 91)⟩⟩,⟨⟨(R u27 Z490 27),Z1635,Z2800,Z4117⟩,⟨(R u65 Z821 65),(R u71 Z2000 71),Z3204,(R u65 Z821 65)⟩,⟨(R u7 Z1127 7),Z2335,Z3593,(R u7 Z1127 7)⟩,⟨Z1485,(R (R Z2588 u113 113) u122 122),Z4027,Z1485⟩⟩,⟨⟨(R Z601 u5 5),(R (R Z1743 u66 66) u100 100),Z2836,Z4136⟩,⟨(R u27 Z903 27),(R u121 (R u105 Z2102 105) 121),(R (R Z3263 u123 123) u125 125),(R u27 Z903 27)⟩,⟨Z1204,Z2377,Z3721,Z1204⟩,⟨Z1519,Z2648,Z4049,Z1519⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u27 Z1553 27),(R (R Z2747 u113 113) u125 125),Z4086⟩,⟨Z686,Z1884,(R Z2881 u64 64),Z4163⟩,⟨Z1003,Z2223,Z3319,Z1003⟩,⟨(R u27 Z1381 27),Z2422,Z3826,(R u27 Z1381 27)⟩⟩,⟨⟨Z459,(R Z1612 u64 64),Z2784,(R (R Z4104 u36 36) u100 100)⟩,⟨Z751,(R u70 Z1951 70),(R u124 Z3095 124),Z751⟩,⟨(R u70 Z1086 70),Z2306,Z3467,(R u70 Z1086 70)⟩,⟨(R (R Z1454 u25 25) u61 61),Z2472,Z3886,(R (R Z1454 u25 25) u61 61)⟩⟩,⟨⟨Z565,Z1639,Z2805,Z4122⟩,⟨Z873,Z2005,(R (R Z3209 u122 122) u125 125),Z873⟩,⟨(R u71 Z1146 71),Z2359,Z3613,(R u71 Z1146 71)⟩,⟨Z1494,(R Z2593 u122 122),Z4032,Z1494⟩⟩,⟨⟨Z622,Z1757,Z2840,Z4141⟩,⟨(R u27 Z916 27),(R u121 (R u105 Z2109 105) 121),(R u124 Z3295 124),(R u27 Z916 27)⟩,⟨Z1269,Z2383,Z3735,Z1269⟩,⟨Z1525,Z2674,Z4053,Z1525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1534,(R u124 Z2684 124),Z4058⟩,⟨(R u70 Z661 70),Z1786,Z2846,Z4147⟩,⟨(R (R Z945 u67 67) u91 91),(R u105 Z2150 105),(R u124 Z3302 124),(R (R Z945 u67 67) u91 91)⟩,⟨(R (R Z1319 u89 89) u122 122),Z2392,Z3759,(R (R Z1319 u89 89) u122 122)⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z1570,Z2754,Z4092⟩,⟨(R u71 Z720 71),Z1905,Z2906,(R u71 Z720 71)⟩,⟨Z1035,(R u124 Z2252 124),Z3373,Z1035⟩,⟨(R u124 Z1414 124),Z2430,Z3866,(R u124 Z1414 124)⟩⟩,⟨⟨(R Z472 u66 66),Z1620,Z2790,(R (R Z4109 u36 36) u100 100)⟩,⟨Z784,Z1979,(R u124 (R (R Z3101 u122 122) u123 123) 124),Z784⟩,⟨(R u70 Z1099 70),(R u105 Z2320 105),Z3572,(R u70 Z1099 70)⟩,⟨(R (R Z1477 u89 89) u125 125),Z2486,(R (R Z4020 u36 36) u100 100),(R (R Z1477 u89 89) u125 125)⟩⟩,⟨⟨Z577,(R u65 Z1679 65),Z2813,Z4127⟩,⟨Z886,(R (R Z2059 u72 72) u100 100),(R (R Z3236 u59 59) u64 64),Z886⟩,⟨(R u71 Z1155 71),Z2367,Z3620,(R u71 Z1155 71)⟩,⟨Z1510,Z2630,Z4040,Z1510⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u27 Z1539 27),Z2700,Z4077⟩,⟨(R u70 Z670 70),Z1852,Z2853,Z4152⟩,⟨Z951,(R Z2169 u122 122),Z3306,Z951⟩,⟨(R (R u27 (R Z1345 u25 25) 27) u59 59),Z2410,Z3787,(R (R u27 (R Z1345 u25 25) 27) u59 59)⟩⟩,⟨⟨(R u105 (R u65 Z409 65) 105),(R Z1582 u91 91),Z2758,Z4096⟩,⟨(R u71 Z727 71),(R u70 Z1940 70),Z2911,(R u71 Z727 71)⟩,⟨Z1043,(R u124 Z2268 124),Z3384,Z1043⟩,⟨(R u124 Z1419 124),Z2446,Z3876,(R u124 Z1419 124)⟩⟩,⟨⟨Z481,Z1625,Z2794,Z4114⟩,⟨(R Z790 u72 72),(R u71 Z1994 71),(R (R Z3182 u61 61) u64 64),(R Z790 u72 72)⟩,⟨Z1105,Z2331,Z3578,Z1105⟩,⟨Z1481,Z2580,Z4024,Z1481⟩⟩,⟨⟨Z590,Z1736,Z2823,Z4132⟩,⟨(R Z897 u66 66),(R u121 (R u105 Z2096 105) 121),(R (R Z3258 u123 123) u125 125),(R Z897 u66 66)⟩,⟨Z1178,Z2372,Z3716,Z1178⟩,⟨Z1514,(R Z2645 u123 123),Z4044,Z1514⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R u27 Z1547 27),(R (R Z2726 u49 49) u61 61),Z4082⟩,⟨(R u70 Z677 70),Z1869,Z2857,Z4157⟩,⟨Z999,(R (R Z2194 u41 41) u59 59),Z3314,Z999⟩,⟨(R u27 Z1377 27),Z2419,Z3803,(R u27 Z1377 27)⟩⟩,⟨⟨Z450,Z1587,Z2781,Z4101⟩,⟨Z739,(R u70 Z1947 70),(R u58 (R u57 Z2954 57) 58),Z739⟩,⟨(R Z1053 u69 69),(R (R Z2299 u41 41) u61 61),Z3434,(R Z1053 u69 69)⟩,⟨Z1428,(R Z2459 u64 64),Z3883,Z1428⟩⟩,⟨⟨(R u27 Z493 27),Z1636,Z2801,Z4118⟩,⟨(R u65 Z824 65),(R u71 Z2002 71),(R (R Z3205 u122 122) u125 125),(R u65 Z824 65)⟩,⟨(R u71 Z1139 71),Z2341,Z3595,(R u71 Z1139 71)⟩,⟨Z1488,(R (R Z2589 u113 113) u122 122),Z4028,Z1488⟩⟩,⟨⟨Z610,(R Z1744 u66 66),Z2837,Z4138⟩,⟨(R u27 Z907 27),(R u121 (R u105 Z2104 105) 121),(R u124 Z3291 124),(R u27 Z907 27)⟩,⟨(R Z1210 u72 72),Z2378,Z3722,(R Z1210 u72 72)⟩,⟨Z1520,Z2651,Z4050,Z1520⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),Z1562,(R (R Z2748 u113 113) u125 125),Z4088⟩,⟨(R u7 Z691 7),Z1886,(R Z2884 u64 64),Z4164⟩,⟨Z1004,Z2224,Z3320,Z1004⟩,⟨(R u27 Z1383 27),Z2424,Z3828,(R u27 Z1383 27)⟩⟩,⟨⟨Z460,(R Z1613 u64 64),Z2785,(R (R Z4105 u36 36) u100 100)⟩,⟨Z752,Z1952,(R u124 Z3096 124),Z752⟩,⟨(R u70 Z1089 70),(R u105 Z2307 105),Z3472,(R u70 Z1089 70)⟩,⟨Z1456,Z2482,Z4015,Z1456⟩⟩,⟨⟨Z566,(R u1 Z1653 1),Z2806,Z4123⟩,⟨Z875,Z2019,Z3211,Z875⟩,⟨(R u71 Z1148 71),Z2361,Z3614,(R u71 Z1148 71)⟩,⟨Z1497,Z2594,Z4035,Z1497⟩⟩,⟨⟨Z625,Z1760,Z2841,Z4142⟩,⟨(R Z921 u3 3),(R u58 Z2136 58),(R u124 Z3296 124),(R Z921 u3 3)⟩,⟨Z1306,Z2385,Z3737,Z1306⟩,⟨Z1526,(R u124 Z2675 124),Z4054,Z1526⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1825498 ok1825498)
