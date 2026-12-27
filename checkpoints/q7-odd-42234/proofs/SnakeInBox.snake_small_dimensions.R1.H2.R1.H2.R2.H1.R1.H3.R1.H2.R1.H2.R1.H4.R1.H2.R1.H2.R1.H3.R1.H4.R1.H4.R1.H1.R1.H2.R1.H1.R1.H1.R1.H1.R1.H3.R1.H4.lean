import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 25233924152) (lf 286725) (lf 286725)) (node (lf 88255274378863047984037892) (lf 1187973) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 69823216705591) (lf 68725718556749)) (node (node (lf 647215) (lf 1157564759124410592) (lf 647215) (lf 647215)) (node (lf 128104447385737) (lf 10200743953) (lf 128104447385737) (lf 128104447385737)) (lf 56630151028807) (lf 9371950412022486253726)) (node (node (lf 47832447049751) (lf 3375401) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819226791) (lf 116560312827956) (lf 12819226791) (lf 12819226791)) (lf 1679437) (lf 57731273498697)) (node (node (lf 85837127663781805736280084) (lf 3473751) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101717107974313) (lf 136354072559706) (lf 101717107974313) (lf 101717107974313)) (lf 990910679573102740) (lf 16980484269))) (node (node (node (lf 73733) (lf 1024059) (lf 73733) (lf 73733)) (node (lf 1368103) (lf 14362386518) (lf 1368103) (lf 1368103)) (lf 4228358193) (lf 139103322218701)) (node (node (lf 663569) (lf 3178761) (lf 663569) (lf 663569)) (node (lf 129204361732267) (lf 14630469649) (lf 129204361732267) (lf 129204361732267)) (lf 8486466154191170060422) (lf 123710025113761)) (node (node (lf 18143619768341) (lf 3506485) (lf 18143619768341) (lf 18143619768341)) (node (lf 1387141674337476628) (lf 125356540198966) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 14832738501) (lf 136904835915945)) (node (node (lf 4228112407) (lf 3424613) (lf 4228112407) (lf 4228112407)) (node (lf 11584834534455803985946) (lf 138553901154406) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 999917878962077846) (lf 17114718439))) (node (node (node (lf 1630343) (lf 140754468831452) (lf 1630343) (lf 1630343)) (node (lf 127005338443943) (lf 1187847) (lf 127005338443943) (lf 127005338443943)) (lf 111063963566275) (lf 69825498701911)) (node (node (lf 46731190509587) (lf 3293455) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094042157) (lf 92369177608216) (lf 4094042157) (lf 4094042157)) (lf 110514274869385) (lf 59930162274341)) (node (node (lf 119309428007061) (lf 3506497) (lf 119309428007061) (lf 119309428007061)) (node (lf 1396146674501730326) (lf 139650460008506) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 14966989007) (lf 7449960491)) (node (node (lf 6509830175) (lf 3162479) (lf 6509830175) (lf 6509830175)) (lf 33539064504349) (lf 136904298930377) (lf 16040927409))) (node (node (node (lf 9887797121271134814212) (lf 141304358756543) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89462576903014139050622984) (lf 14362402902) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 117111747289283) (lf 140202833862871)) (node (node (lf 117108525703317) (lf 3195163) (lf 117108525703317) (lf 117108525703317)) (node (lf 1433647) (lf 100066832859176) (lf 1433647) (lf 1433647)) (lf 8560262142083443753096) (lf 61029942616103)) (node (node (lf 120407060603027) (lf 3490121) (lf 120407060603027) (lf 120407060603027)) (node (lf 3825655849) (lf 128657088397396) (lf 3825655849) (lf 3825655849)) (lf 15101206735) (lf 68726792429613)) (node (node (lf 1306066984232058915) (lf 3219847) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 139100905971869) (lf 999920078253801626) (lf 1153052362061512880)))) (node (node (node (node (lf 9518817198302440767492) (lf 17249018041) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 11275378728) (lf 99517413499043) (lf 99517413499043)) (lf 105015911309471) (lf 123709890978005)) (node (node (lf 1695889) (lf 3219847) (lf 1695889) (lf 1695889)) (node (lf 6789194545579406164104) (lf 12080021521) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 56630687883331) (lf 53332555735073)) (node (node (lf 87421443301523) (lf 3522857) (lf 87421443301523) (lf 87421443301523)) (node (lf 1450033) (lf 125356405981236) (lf 1450033) (lf 1450033)) (lf 6241787981) (lf 57731273269289)) (node (node (lf 14832345243) (lf 3277149) (lf 14832345243) (lf 14832345243)) (node (lf 136901614297257) (lf 126458870415456) (lf 136901614297257) (lf 136901614297257)) (lf 990910679573102740) (lf 1957999))) (node (node (node (lf 1122437) (lf 876635) (lf 1122437) (lf 1122437)) (node (lf 56628003282983) (lf 15301640197) (lf 56628003282983) (lf 56628003282983)) (lf 1441185969646010416) (lf 9298167940976811344076)) (node (node (lf 1712273) (lf 3293449) (lf 1712273) (lf 1712273)) (node (lf 102816082649251) (lf 15301640209) (lf 102816082649251) (lf 102816082649251)) (lf 40136939708425) (lf 123709890896033)) (node (node (lf 84626873552489231146975240) (lf 3424567) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103916265447573) (lf 138550679928886) (lf 103916265447573) (lf 103916265447573)) (lf 1695823) (lf 15638241449)) (node (node (lf 10805829783) (lf 3359079) (lf 10805829783) (lf 10805829783)) (node (lf 105015911211163) (lf 139653681234026) (lf 105015911211163) (lf 105015911211163)) (lf 119311441764505) (lf 17114718383))) (node (node (node (lf 79791760533807327459983364) (lf 139104060407996) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005875298467) (lf 11274616839) (lf 127005875298467) (lf 127005875298467)) (lf 46734412128323) (lf 52232909938767)) (node (node (lf 46732801155093) (lf 3195157) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315365933) (lf 109961363914776) (lf 7315365933) (lf 7315365933)) (lf 128107132035269) (lf 1603340847750348836)) (node (node (lf 7969714099905612644488) (lf 3457347) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12819308727) (lf 123158724870216) (lf 12819308727) (lf 12819308727)) (lf 16040714443) (lf 130307900137643)) (node (node (lf 6509830169) (lf 3342703) (lf 6509830169) (lf 6509830169)) (lf 8389107765) (lf 9150593986187843240136) (lf 15906709681))) (node (node (node (lf 1286277) (lf 140203773386943) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678565896) (lf 15301640199) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 125907840344261) (lf 122610245099727)) (node (node (lf 7822122132367603810436) (lf 3211553) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449485359) (lf 117659019165736) (lf 7449485359) (lf 7449485359)) (lf 120410416455883) (lf 1612349146718330918)) (node (node (lf 120409073901723) (lf 3178833) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279136297) (lf 119861129461846) (lf 66524279136297) (lf 66524279136297)) (lf 8265082710607389065360) (lf 16980484331)) (node (node (lf 93469629776035) (lf 3441021) (lf 93469629776035) (lf 93469629776035)) (lf 1135011022429847708) (lf 53332555817045) (lf 2040023)))) (node (node (node (node (lf 1204359) (lf 141303956185305) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 12214902838) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833775) (lf 121510733455565)) (node (node (lf 1433759) (lf 3326211) (lf 1433759) (lf 1433759)) (node (lf 8560118009301034123400) (lf 12482723857) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 98531217821735768159698950) (lf 1585320401457250336)) (node (node (lf 118208171548823) (lf 3211569) (lf 118208171548823) (lf 118208171548823)) (node (lf 97318524526761) (lf 138550545711156) (lf 97318524526761) (lf 97318524526761)) (lf 7315628109) (lf 66527500509225)) (node (node (lf 12684861589) (lf 3342687) (lf 12684861589) (lf 12684861589)) (node (lf 136901614280857) (lf 139653010145376) (lf 136901614280857) (lf 136901614280857)) (lf 188022797295638) (lf 69826438291535))) (node (node (node (lf 1105927) (lf 2072701) (lf 1105927) (lf 1105927)) (node (lf 56628540137507) (lf 15704342533) (lf 56628540137507) (lf 56628540137507)) (lf 1597507) (lf 9298154428528259072156)) (node (node (lf 1234000593027235859) (lf 3244301) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 837765199746654370) (lf 15704342545) (lf 837765199746654370) (lf 837765199746654370)) (lf 12101532530700077023300) (lf 8302034753247350751392)) (node (node (lf 10330428900450345582600) (lf 3391803) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 103366442524820) (lf 117660227125306) (lf 103366442524820) (lf 103366442524820)) (lf 5302214727) (lf 16712016073)) (node (node (lf 12819095707) (lf 3506535) (lf 12819095707) (lf 12819095707)) (lf 103366643761306) (lf 119311441666201) (lf 140203773485263))) (node (node (node (lf 7379382255801213173892) (lf 8523735103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707362447494) (lf 12214255623) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 55530505183301) (lf 69825364418591)) (node (node (lf 83418980840616371454885892) (lf 3211543) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 15906218155) (lf 123155503644696) (lf 15906218155) (lf 15906218155)) (lf 128106595131529) (lf 128108474179749)) (node (node (lf 7969822190145161560200) (lf 3342661) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12819292311) (lf 136352864600136) (lf 12819292311) (lf 12819292311)) (lf 8781650092566125297862) (lf 1071986469458493610)) (node (node (lf 123705863938201) (lf 3408249) (lf 123705863938201) (lf 123705863938201)) (lf 68723570810909) (lf 1794139) (lf 17248886993))) (node (node (node (lf 1679517) (lf 141304359002337) (lf 1679517) (lf 1679517)) (node (lf 128104447402149) (lf 15704342535) (lf 128104447402149) (lf 128104447402149)) (lf 8412634141899923931268) (lf 140202699612319)) (node (node (lf 30238247673875) (lf 3391779) (lf 30238247673875) (lf 30238247673875)) (node (lf 7449600047) (lf 126455112319016) (lf 7449600047) (lf 7449600047)) (lf 129207314784459) (lf 1612349146650951718)) (node (node (lf 981886983952629915) (lf 3391829) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8120639541) (lf 128657222615126) (lf 8120639541) (lf 8120639541)) (lf 186923151433748) (lf 130307900350669)) (node (node (lf 29140078338083) (lf 3441023) (lf 29140078338083) (lf 29140078338083)) (lf 4228341807) (lf 51133398294605) (lf 2089143)))) (node (node (node (node (lf 1597587) (lf 1153058409375531192) (lf 1597587) (lf 1597587)) (node (lf 8412490009117514285188) (lf 13422862408) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1144019321196298398) (lf 139103053766813)) (node (node (lf 1187857) (lf 3482023) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 14227767313) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486189767) (lf 141302345490653)) (node (node (lf 7896026202252887867526) (lf 3375413) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 797232803100295312) (lf 116560447045686) (lf 797232803100295312) (lf 797232803100295312)) (lf 15906480331) (lf 128108608659625)) (node (node (lf 1302559) (lf 3490145) (lf 1302559) (lf 1302559)) (node (lf 1116994424628740248) (lf 138553766936676) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 122610110881991) (lf 16040943847))) (node (node (node (lf 581639) (lf 1711436585126035516) (lf 581639) (lf 581639)) (node (lf 96218610196643) (lf 16912449541) (lf 96218610196643) (lf 96218610196643)) (lf 1450199766641705027) (lf 53332690034767)) (node (node (lf 84672462880915) (lf 3162383) (lf 84672462880915) (lf 84672462880915)) (node (lf 1417261) (lf 16912449553) (lf 1417261) (lf 1417261)) (lf 12101532530700077006856) (lf 9445746396616225063072)) (node (node (lf 88520954912905) (lf 3350935) (lf 88520954912905) (lf 88520954912905)) (node (lf 1499191) (lf 126456320278586) (lf 1499191) (lf 1499191)) (lf 7449731143) (lf 9150634525732254580904)) (node (node (lf 14966841503) (lf 3178861) (lf 14966841503) (lf 14966841503)) (lf 4094124077) (lf 123709622493337) (lf 17248936173))) (node (node (node (lf 630801) (lf 17249067247) (lf 630801) (lf 630801)) (node (lf 22542605918217) (lf 13422362631) (lf 22542605918217) (lf 22542605918217)) (lf 97926681079912863791333380) (lf 123710025195727)) (node (node (lf 99516339626131) (lf 3408153) (lf 99516339626131) (lf 99516339626131)) (node (lf 12684992677) (lf 136349643374616) (lf 12684992677) (lf 12684992677)) (lf 7969930299079227113608) (lf 127558718357668)) (node (node (lf 87421711769747) (lf 3260743) (lf 87421711769747) (lf 87421711769747)) (node (lf 3825655861) (lf 119860995244116) (lf 3825655861) (lf 3825655861)) (lf 12396576851988690042896) (lf 68726792478821)) (node (node (lf 1008894837687255184) (lf 3506553) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 139100906021045) (lf 121510733373595) (lf 1153052362330144976))) (node (node (node (lf 385041) (lf 17249050873) (lf 385041) (lf 385041)) (node (lf 128104447402121) (lf 16912449543) (lf 128104447402121) (lf 128104447402121)) (lf 1630279) (lf 8265145767599913156766)) (node (node (lf 47832447000599) (lf 3162407) (lf 47832447000599) (lf 47832447000599)) (node (lf 16040468655) (lf 139649252048936) (lf 16040468655) (lf 16040468655)) (lf 129207314768067) (lf 16040911015)) (node (node (lf 6241394717) (lf 3539285) (lf 6241394717) (lf 6241394717)) (node (lf 3825541145) (lf 123159932829786) (lf 3825541145) (lf 3825541145)) (lf 121510599237781) (lf 16980484325)) (node (node (lf 55528357437477) (lf 1089543) (lf 55528357437477) (lf 55528357437477)) (lf 4228309023) (lf 68725987057749) (lf 1144050660230742198))))) (node (node (node (node (node (lf 286739) (lf 206716307046456) (lf 286739) (lf 286739)) (node (lf 95119098552483) (lf 10200743941) (lf 95119098552483) (lf 95119098552483)) (lf 69823216672815) (lf 68725718556701)) (node (node (lf 9961593105864873607174) (lf 3162371) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222793) (lf 10201735192) (lf 101716705222793) (lf 101716705222793)) (lf 56630687899719) (lf 1843297)) (node (node (lf 84022336846697872777953286) (lf 3408169) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16040452263) (lf 117659824472116) (lf 16040452263) (lf 16040452263)) (lf 5167996997) (lf 57731273498665)) (node (node (lf 10805813403) (lf 3490135) (lf 10805813403) (lf 10805813403)) (node (lf 101717107974297) (lf 138553095848026) (lf 101717107974297) (lf 101717107974297)) (lf 120960776315028) (lf 139104127590605))) (node (node (node (lf 172037) (lf 1040491) (lf 172037) (lf 172037)) (node (lf 30239321546787) (lf 14630469637) (lf 30239321546787) (lf 30239321546787)) (lf 4228358177) (lf 139103322218653)) (node (node (lf 1187977) (lf 3211529) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 14630920282) (lf 102815948431523) (lf 102815948431523)) (lf 8486466157489772093574) (lf 123709890961617)) (node (node (lf 13745439023113) (lf 3522869) (lf 13745439023113) (lf 13745439023113)) (node (lf 1387139475112755220) (lf 126456051843126) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 15906480325) (lf 128108608430249)) (node (node (lf 6375596055) (lf 3457381) (lf 6375596055) (lf 6375596055)) (node (lf 105016045559979) (lf 139653412798566) (lf 105016045559979) (lf 105016045559979)) (lf 123709622509781) (lf 16040911055))) (node (node (node (lf 1122313) (lf 140754468831420) (lf 1122313) (lf 1122313)) (node (lf 127005875314855) (lf 1105937) (lf 127005875314855) (lf 127005875314855)) (lf 1613893) (lf 53332690001951)) (node (node (lf 46732801122323) (lf 3326223) (lf 46732801122323) (lf 46732801122323)) (node (lf 7315267629) (lf 98966247473176) (lf 7315267629) (lf 7315267629)) (lf 114912455614601) (lf 1603340847951945796)) (node (node (lf 101715631349897) (lf 3522881) (lf 101715631349897) (lf 101715631349897)) (node (lf 11437260579666835849238) (lf 116561655005256) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040730831) (lf 13355938164705535279146)) (node (node (lf 2214830105) (lf 3211631) (lf 2214830105) (lf 2214830105)) (lf 68723570860085) (lf 123709622395033) (lf 17248936113))) (node (node (node (lf 1286289) (lf 17114718431) (lf 1286289) (lf 1286289)) (node (lf 89464347826477860678582308) (lf 14630469639) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 125907840311491) (lf 123710025162911)) (node (node (lf 117110136316053) (lf 3277083) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288719403) (lf 102265856147496) (lf 3288719403) (lf 3288719403)) (lf 1663051) (lf 57731273252903)) (node (node (lf 120409073885339) (lf 3162443) (lf 120409073885339) (lf 120409073885339)) (node (lf 3825655833) (lf 136353669906516) (lf 3825655833) (lf 3825655833)) (lf 14027432137) (lf 13429720636300764741676)) (node (node (lf 11208532131) (lf 3309947) (lf 11208532131) (lf 11208532131)) (lf 851282596235411612) (lf 120960977551514) (lf 1153051262549885104)))) (node (node (node (node (lf 1204357) (lf 16712016089) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 12080021509) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866551) (lf 123709890977997)) (node (node (lf 1302663) (lf 3227907) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034123428) (lf 12080783412) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56630687948871) (lf 1585320401457348688)) (node (node (lf 100615582834835) (lf 3162411) (lf 100615582834835) (lf 100615582834835)) (node (lf 3288719401) (lf 126455917625396) (lf 3288719401) (lf 3288719401)) (lf 7315529805) (lf 66527500738633)) (node (node (lf 10805813397) (lf 3342685) (lf 10805813397) (lf 10805813397)) (node (lf 136901614297241) (lf 128657893703776) (lf 136901614297241) (lf 136901614297241)) (lf 1761367) (lf 69826438324327))) (node (node (node (lf 1220741) (lf 876603) (lf 1220741) (lf 1220741)) (node (lf 56628540153895) (lf 15301910628) (lf 56628540153895) (lf 56628540153895)) (lf 1441185969646010400) (lf 8265136760400524181660)) (node (node (lf 1204243) (lf 3326217) (lf 1204243) (lf 1204243)) (node (lf 129204361715875) (lf 15302008932) (lf 129204361715875) (lf 129204361715875)) (lf 44535120453641) (lf 141302345441489)) (node (node (lf 10330428900450345598996) (lf 3473719) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103915996881045) (lf 139650191573046) (lf 103915996881045) (lf 103915996881045)) (lf 5436465223) (lf 136904835899593)) (node (node (lf 12819112095) (lf 3408231) (lf 12819112095) (lf 12819112095)) (node (lf 104466222637226) (lf 138555109113976) (lf 104466222637226) (lf 104466222637226)) (lf 123709622509769) (lf 140203773485287))) (node (node (node (lf 79791760605864921497911300) (lf 1153060608667254972) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6715398561535624495238) (lf 11275395112) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55530505150531) (lf 69825364451415)) (node (node (lf 46732801187861) (lf 3227925) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686315) (lf 116558433779736) (lf 11879686315) (lf 11879686315)) (lf 114912455598217) (lf 13134568226422339960868)) (node (node (lf 7969822190145161576596) (lf 3490115) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416639143) (lf 125357748158536) (lf 12416639143) (lf 12416639143)) (lf 14966972615) (lf 131407411765419)) (node (node (lf 87046200935750735069642768) (lf 3482023) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8389107757) (lf 8265118743802991411352) (lf 17248919761))) (node (node (node (lf 1417349) (lf 1153061708313116862) (lf 1417349) (lf 1417349)) (node (lf 97318121824421) (lf 15301927012) (lf 97318121824421) (lf 97318121824421)) (lf 125908377215173) (lf 140202699612375)) (node (node (lf 7822230220957683957892) (lf 3244321) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3154468903) (lf 119858042454056) (lf 3154468903) (lf 3154468903)) (lf 129206509478091) (lf 13208364209916567142438)) (node (node (lf 120409073868947) (lf 3211601) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279136281) (lf 123159664394326) (lf 66524279136281) (lf 66524279136281)) (lf 1744981) (lf 15906726093)) (node (node (lf 1351717) (lf 3506557) (lf 1351717) (lf 1351717)) (lf 1135011022027194524) (lf 53332555817037) (lf 2039991)))) (node (node (node (node (lf 1335431) (lf 141303956185273) (lf 1335431) (lf 1335431)) (node (lf 125906229469349) (lf 12482723845) (lf 125906229469349) (lf 125906229469349)) (lf 140200551833759) (lf 139103053766869)) (node (node (lf 1695903) (lf 3350935) (lf 1695903) (lf 1695903)) (node (lf 8560118009301034107016) (lf 12483436602) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 113812943986883) (lf 1585320401323032608)) (node (node (lf 118209782161559) (lf 3244337) (lf 118209782161559) (lf 118209782161559)) (node (lf 11879702701) (lf 139650057355316) (lf 11879702701) (lf 11879702701)) (lf 14027432139) (lf 13282196222757233557544)) (node (node (lf 14832345237) (lf 3375457) (lf 14832345237) (lf 14832345237)) (node (lf 136901614182553) (lf 126459138850916) (lf 136901614182553) (lf 136901614182553)) (lf 188022327394326) (lf 69826438291503))) (node (node (node (lf 73735) (lf 8389501021) (lf 73735) (lf 73735)) (node (lf 56628540203047) (lf 15704563818) (lf 56628540203047) (lf 56628540203047)) (lf 4765294659) (lf 9298167940976408625308)) (node (node (lf 10134659219) (lf 3260685) (lf 10134659219) (lf 10134659219)) (node (lf 1053937981860438178) (lf 15704662122) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12101424440460528091144) (lf 9445746397716005191840)) (node (node (lf 119307280507029) (lf 3277117) (lf 119307280507029) (lf 119307280507029)) (node (lf 101167217803412) (lf 119859250413626) (lf 101167217803412) (lf 101167217803412)) (lf 6375989323) (lf 16712016041)) (node (node (lf 14966579355) (lf 3539303) (lf 14966579355) (lf 14966579355)) (lf 104466155389082) (lf 136903762043033) (lf 140203773485231))) (node (node (node (lf 7379454313395251101828) (lf 8523604031) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486322024707295297670) (lf 12214919222) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55531042054213) (lf 105785658228184424664121374)) (node (node (lf 86321931657363) (lf 3227927) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686309) (lf 125354526933016) (lf 11879686309) (lf 11879686309)) (lf 128107668971721) (lf 130307497435301)) (node (node (lf 1269787) (lf 3162439) (lf 1269787) (lf 1269787)) (node (lf 12282290327) (lf 138551887888456) (lf 12282290327) (lf 12282290327)) (lf 1712209) (lf 129758144315562)) (node (node (lf 725166411895472272) (lf 3424633) (lf 725166411895472272) (lf 725166411895472272)) (lf 95509714816837451367415836) (lf 6376104027) (lf 17248886961))) (node (node (node (lf 1679533) (lf 17249067257) (lf 1679533) (lf 1679533)) (node (lf 101716705222823) (lf 15704580202) (lf 101716705222823) (lf 101716705222823)) (lf 8412670170696942895236) (lf 140202699579599)) (node (node (lf 47830433718291) (lf 3178789) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702699) (lf 128654135607336) (lf 11879702699) (lf 11879702699)) (lf 120410416439491) (lf 16040927463)) (node (node (lf 981886983818403986) (lf 3424597) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 31339638497305) (lf 136353804124246) (lf 31339638497305) (lf 31339638497305)) (lf 186922681532436) (lf 130307900350637)) (node (node (lf 55528357404707) (lf 3506559) (lf 55528357404707) (lf 55528357404707)) (lf 4228341791) (lf 68725718605909) (lf 1892567)))) (node (node (node (node (lf 1597603) (lf 1040509) (lf 1597603) (lf 1597603)) (node (lf 8412526037914533249156) (lf 14227767301) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1144019321196232862) (lf 123709890928845)) (node (node (lf 139273) (lf 3514795) (lf 139273) (lf 139273)) (node (lf 10994736881380318609451) (lf 14228267092) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 118211393151171) (lf 123710025179345)) (node (node (lf 7896026205551489900678) (lf 3391797) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1482805) (lf 117659958689846) (lf 1482805) (lf 1482805)) (lf 14027432133) (lf 16712016103)) (node (node (lf 2214846487) (lf 3514795) (lf 2214846487) (lf 2214846487)) (node (lf 1116994424628641944) (lf 139653278580836) (lf 1116994424628641944) (lf 1116994424628641944)) (lf 14967054551) (lf 17114718443))) (node (node (node (lf 1122439) (lf 141304224653533) (lf 1122439) (lf 1122439)) (node (lf 100616656707747) (lf 16912523388) (lf 100616656707747) (lf 100616656707747)) (lf 13356277955) (lf 69825498701915)) (node (node (lf 1220629) (lf 3211535) (lf 1220629) (lf 1220629)) (node (lf 3288703019) (lf 16912621692) (lf 3288703019) (lf 3288703019)) (lf 114912455614661) (lf 1876069)) (node (node (lf 119307817394325) (lf 3375425) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638307581975) (lf 128655343566906) (lf 34638307581975) (lf 34638307581975)) (lf 7449862223) (lf 1925227)) (node (node (lf 8191210140627843104918) (lf 3195245) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124061) (lf 136903762026697) (lf 16040960177))) (node (node (node (lf 368669) (lf 17249067231) (lf 368669) (lf 368669)) (node (lf 26940786663433) (lf 13422878792) (lf 26940786663433) (lf 26940786663433)) (lf 112713432342723) (lf 140202833862875)) (node (node (lf 117108525670547) (lf 3490073) (lf 117108525670547) (lf 117108525670547)) (node (lf 15906218149) (lf 138548666662936) (lf 15906218149) (lf 15906218149)) (lf 8560226109437932765320) (lf 129757741613220)) (node (node (lf 102815008792731) (lf 3342663) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339772813353) (lf 123159530176596) (lf 31339772813353) (lf 31339772813353)) (lf 12396644407632502292496) (lf 59930565189709)) (node (node (lf 1335331) (lf 3539321) (lf 1335331) (lf 1335331)) (lf 139100906021037) (lf 122610245001371) (lf 1153052362330144944))) (node (node (node (lf 647185) (lf 141304224751841) (lf 647185) (lf 647185)) (node (lf 101716705222821) (lf 16912539772) (lf 101716705222821) (lf 101716705222821)) (lf 47833655337027) (lf 9371954918371161194654)) (node (node (lf 30238650327059) (lf 3211559) (lf 30238650327059) (lf 30238650327059)) (node (lf 11745452199) (lf 100067638165556) (lf 11745452199) (lf 11745452199)) (lf 981897982156300482) (lf 1071984270166769830)) (node (node (lf 4093878293) (lf 3359063) (lf 4093878293) (lf 4093878293)) (node (lf 8120639529) (lf 125358956118106) (lf 8120639529) (lf 8120639529)) (lf 119311307415701) (lf 15906676941)) (node (node (lf 55528894308389) (lf 1106053) (lf 55528894308389) (lf 55528894308389)) (lf 8523341879) (lf 53332555767837) (lf 2039929))))) (node (node (node (node (node (lf 548883) (lf 206716307046456) (lf 548883) (lf 548883)) (node (lf 99517145063587) (lf 10201636888) (lf 99517145063587) (lf 99517145063587)) (lf 96114251522628260181950494) (lf 105181121531399715726917660)) (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (node (lf 128105521225897) (lf 11274616849) (lf 128105521225897) (lf 128105521225897)) (lf 47834057990211) (lf 53332690051153)) (node (node (lf 84023517438318590189256710) (lf 3424553) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040583343) (lf 119858847760436) (lf 16040583343) (lf 16040583343)) (lf 7315497035) (lf 66527500755017)) (node (node (lf 10537361557) (lf 3539287) (lf 10537361557) (lf 10537361557)) (node (lf 136901614297269) (lf 139652607492186) (lf 136901614297269) (lf 136901614297269)) (lf 118761551593620) (lf 139104127590573))) (node (node (node (lf 303109) (lf 1040475) (lf 303109) (lf 303109)) (node (lf 56627600613411) (lf 14630821978) (lf 56627600613411) (lf 56627600613411)) (lf 4228259873) (lf 139103053717709)) (node (node (lf 1319057) (lf 3227913) (lf 1319057) (lf 1319057)) (node (lf 129204227498147) (lf 15033171985) (lf 129204227498147) (lf 129204227498147)) (lf 8486466157489704943750) (lf 123709890961569)) (node (node (lf 18143619768329) (lf 3359031) (lf 18143619768329) (lf 18143619768329)) (node (lf 11363464596172608667668) (lf 128655075131446) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15906611405) (lf 16712016101)) (node (node (lf 6375858207) (lf 3506533) (lf 6375858207) (lf 6375858207)) (node (lf 105016045559963) (lf 136355146301546) (lf 105016045559963) (lf 105016045559963)) (lf 119311441764553) (lf 16040911023))) (node (node (node (lf 40134926082057) (lf 140754468700348) (lf 40134926082057) (lf 40134926082057)) (node (lf 100617059360931) (lf 1187975) (lf 100617059360931) (lf 100617059360931)) (lf 46734143692867) (lf 69825498701903)) (node (node (lf 29139004497941) (lf 3522835) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094009381) (lf 100065759117336) (lf 4094009381) (lf 4094009381)) (lf 119310502125705) (lf 1603340847951945764)) (node (node (lf 119309428072601) (lf 3547567) (lf 119309428072601) (lf 119309428072601)) (node (lf 105015777091751) (lf 117661166649416) (lf 105015777091751) (lf 105015777091751)) (lf 13893198023) (lf 131407546245323)) (node (node (lf 53328528777241) (lf 3285391) (lf 53328528777241) (lf 53328528777241)) (lf 4094074925) (lf 136904298930329) (lf 17248919785))) (node (node (node (lf 1417361) (lf 17114718399) (lf 1417361) (lf 1417361)) (node (lf 89464347826474012186542088) (lf 14630838362) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 125908377182403) (lf 140202833862863)) (node (node (lf 117110136348821) (lf 3490077) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 109962437656616) (lf 3288719399) (lf 3288719399)) (lf 12175256455500821782594) (lf 61029808136231)) (node (node (lf 102815008776339) (lf 3195211) (lf 102815008776339) (lf 102815008776339)) (node (lf 8120639543) (lf 138552693194836) (lf 8120639543) (lf 8120639543)) (lf 15101206733) (lf 13429788191944845393964)) (node (node (lf 11476967587) (lf 3391869) (lf 11476967587) (lf 11476967587)) (lf 1135011022429913260) (lf 122060489179290) (lf 2089209)))) (node (node (node (node (lf 1335429) (lf 16712016057) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 12080685108) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866543) (lf 139103322218715)) (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (node (lf 8560081976655523119240) (lf 12214255633) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 98530627489893313900199942) (lf 1585320401457348640)) (node (node (lf 118207768879251) (lf 3195179) (lf 118207768879251) (lf 118207768879251)) (node (lf 3288703017) (lf 128654940913716) (lf 3288703017) (lf 3288703017)) (lf 6241755205) (lf 66527500738601)) (node (node (lf 12684894365) (lf 3277151) (lf 12684894365) (lf 12684894365)) (node (lf 101716973658265) (lf 136354475212896) (lf 101716973658265) (lf 101716973658265)) (lf 52232641372183) (lf 61030076833871))) (node (node (node (lf 1351813) (lf 745531) (lf 1351813) (lf 1351813)) (node (lf 30239724199971) (lf 15435874309) (lf 30239724199971) (lf 30239724199971)) (lf 1441185969377509408) (lf 9298167940976811344028)) (node (node (lf 1543675923) (lf 3178765) (lf 1543675923) (lf 1543675923)) (node (lf 129205167055019) (lf 15435874321) (lf 129205167055019) (lf 129205167055019)) (lf 57729796874309) (lf 141302345441441)) (node (node (lf 10330428896601853558792) (lf 3506487) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 846777897163456660) (lf 109963645616186) (lf 846777897163456660) (lf 846777897163456660)) (lf 6376005711) (lf 136904835899561)) (node (node (lf 14966595743) (lf 3424615) (lf 14966595743) (lf 14966595743)) (node (lf 104466222637210) (lf 139654620758136) (lf 104466222637210) (lf 104466222637210)) (lf 123709622509721) (lf 131407411994831))) (node (node (node (lf 110512261243017) (lf 2089087) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486285992611741450374) (lf 12080021511) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55531042021443) (lf 52232909938719)) (node (node (lf 83417800140907063963435012) (lf 3277077) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11611234469) (lf 117657945423896) (lf 11611234469) (lf 11611234469)) (lf 128107668906181) (lf 130307766132933)) (node (node (lf 7969822186296669536392) (lf 3178821) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 105015642742935) (lf 126457259802696) (lf 105015642742935) (lf 105015642742935)) (lf 16040714439) (lf 130857723322570)) (node (node (lf 123705863954589) (lf 3252619) (lf 123705863954589) (lf 123705863954589)) (lf 8389107741) (lf 9150593986187843240088) (lf 17248919729))) (node (node (node (lf 1679493) (lf 141304359002361) (lf 1679493) (lf 1679493)) (node (lf 101716168335525) (lf 15435874311) (lf 101716168335525) (lf 101716168335525)) (lf 125908377247941) (lf 122610245099679)) (node (node (lf 7822230220957885309060) (lf 3277089) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228243495) (lf 123156577386536) (lf 4228243495) (lf 4228243495)) (lf 120410282221763) (lf 1612345848116068390)) (node (node (lf 837756402579759250) (lf 3342673) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639465) (lf 125358687682646) (lf 3825639465) (lf 3825639465)) (lf 51132995510293) (lf 15906726061)) (node (node (lf 29139809902627) (lf 3359103) (lf 29139809902627) (lf 29139809902627)) (lf 1564735) (lf 68725987057755) (lf 2089191)))) (node (node (node (node (lf 1597575) (lf 141303956054201) (lf 1597575) (lf 1597575)) (node (lf 125906229502117) (lf 12483338298) (lf 125906229502117) (lf 125906229502117)) (lf 860289795624386718) (lf 121510733455517)) (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (node (lf 25841543503907) (lf 13422362641) (lf 25841543503907) (lf 25841543503907)) (lf 118210990497987) (lf 123710025212121)) (node (node (lf 100615985488019) (lf 3260721) (lf 100615985488019) (lf 100615985488019)) (node (lf 11879702697) (lf 102266795671606) (lf 11879702697) (lf 11879702697)) (lf 13758980293) (lf 15638257893)) (node (node (lf 14832607389) (lf 3408225) (lf 14832607389) (lf 14832607389)) (node (lf 833265998702641304) (lf 128658162139236) (lf 833265998702641304) (lf 833265998702641304)) (lf 1540282755446259734) (lf 13503516619794991923246))) (node (node (node (lf 188423) (lf 8389500989) (lf 188423) (lf 188423)) (node (lf 88858040197222780681601030) (lf 16643981317) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 5033730115) (lf 1826911)) (node (node (lf 10403094675) (lf 3293453) (lf 10403094675) (lf 10403094675)) (node (lf 1053944579064430763) (lf 16643981329) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12101532526851584983048) (lf 9445746397716005126304)) (node (node (lf 119307817394327) (lf 3277119) (lf 119307817394327) (lf 119307817394327)) (node (lf 103366241058964) (lf 123157785346106) (lf 103366241058964) (lf 103366241058964)) (lf 7449731147) (lf 15638012073)) (node (node (lf 12819095703) (lf 3309929) (lf 12819095703) (lf 12819095703)) (lf 1548349) (lf 123709622493385) (lf 9372022478413690945710))) (node (node (node (lf 237585) (lf 69826438225983) (lf 237585) (lf 237585)) (node (lf 1384489) (lf 12482723847) (lf 1384489) (lf 1384489)) (lf 55531042086981) (lf 105785658223678075989245982)) (node (node (lf 99516071190675) (lf 3277079) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685025453) (lf 126454038577176) (lf 12685025453) (lf 12685025453)) (lf 119311039013001) (lf 129757943210180)) (node (node (lf 10404368998033204142098) (lf 3211591) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 855785096552431766) (lf 139651399532616) (lf 855785096552431766) (lf 855785096552431766)) (lf 53331750412361) (lf 130857655943338)) (node (node (lf 1008894837821505680) (lf 3449251) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 103916399665325) (lf 122610379350219) (lf 15638077617))) (node (node (node (lf 918828892453732484) (lf 141304358969569) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 97318121824393) (lf 16643981319) (lf 97318121824393) (lf 97318121824393)) (lf 8412670172895966150788) (lf 140202699579551)) (node (node (lf 30238650343447) (lf 3195173) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702695) (lf 136350717116456) (lf 11879702695) (lf 11879702695)) (lf 129206509461699) (lf 15638257831)) (node (node (lf 1286173) (lf 3473749) (lf 1286173) (lf 1286173)) (node (lf 66524279119913) (lf 138552827412566) (lf 66524279119913) (lf 66524279119913)) (lf 1531274456545656852) (lf 139104127639757)) (node (node (lf 55528894275619) (lf 3539327) (lf 55528894275619) (lf 55528894275619)) (lf 8523341883) (lf 51133398294557) (lf 1892535)))) (node (node (node (node (lf 873787397950718084) (lf 1024107) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8412526040113556504708) (lf 14228168788) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1144019320927797406) (lf 139103322218709)) (node (node (lf 270353) (lf 3547567) (lf 270353) (lf 270353)) (node (lf 96218878664867) (lf 14362001425) (lf 96218878664867) (lf 96218878664867)) (lf 7896134315035445444742) (lf 141302345490649)) (node (node (lf 7896026205551422750854) (lf 3424565) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 33538661720085) (lf 119858981978166) (lf 33538661720085) (lf 33538661720085)) (lf 14832771277) (lf 15638257865)) (node (node (lf 4228128799) (lf 3375461) (lf 4228128799) (lf 4228128799)) (node (lf 1116994424494424216) (lf 128658296356966) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 122610110881943) (lf 16040943823))) (node (node (node (lf 1237127) (lf 141304224522429) (lf 1237127) (lf 1237127)) (node (lf 127004935774371) (lf 17046683653) (lf 127004935774371) (lf 127004935774371)) (lf 13624713411) (lf 53332690034719)) (node (node (lf 29138736029715) (lf 3244303) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009387) (lf 17046683665) (lf 4094009387) (lf 4094009387)) (lf 119310502125765) (lf 59930430971941)) (node (node (lf 101715094446217) (lf 3408193) (lf 101715094446217) (lf 101715094446217)) (node (lf 1396149973103861798) (lf 136351925076026) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 14027448523) (lf 7449976939)) (node (node (lf 1318945) (lf 3309933) (lf 1318945) (lf 1318945)) (lf 8389107771) (lf 119311307448473) (lf 17248936169))) (node (node (node (lf 630813) (lf 17249067199) (lf 630813) (lf 630813)) (node (lf 57727649128487) (lf 14228185172) (lf 57727649128487) (lf 57727649128487)) (lf 117111478853827) (lf 123710025195679)) (node (node (lf 117110136283283) (lf 3522841) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906349229) (lf 139648178307096) (lf 15906349229) (lf 15906349229)) (lf 8560262138234951729288) (lf 1062977070777794724)) (node (node (lf 120407194837147) (lf 3408201) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772813337) (lf 125358553464916) (lf 31339772813337) (lf 31339772813337)) (lf 14027448525) (lf 59930565189677)) (node (node (lf 2617548835) (lf 3162491) (lf 2617548835) (lf 2617548835)) (lf 139100906021021) (lf 122060556427466) (lf 1071986469257216176))) (node (node (node (lf 385055) (lf 17249050849) (lf 385055) (lf 385055)) (node (lf 128104984289445) (lf 17046683655) (lf 128104984289445) (lf 128104984289445)) (lf 56629748359235) (lf 9371954918371161129118)) (node (node (lf 47830836371475) (lf 3227943) (lf 47830836371475) (lf 47830836371475)) (node (lf 12819226795) (lf 102266661453876) (lf 12819226795) (lf 12819226795)) (lf 1053955576194228418) (lf 1908841)) (node (node (lf 6241361941) (lf 3408215) (lf 6241361941) (lf 6241361941)) (node (lf 8120639513) (lf 126458467762266) (lf 8120639513) (lf 8120639513)) (lf 121510330671253) (lf 15906676909)) (node (node (lf 55528894341157) (lf 1187845) (lf 55528894341157) (lf 55528894341157)) (lf 8523341871) (lf 68725987057741) (lf 25233924200))))) (node (node (node (node (node (lf 548899) (lf 17249018089) (lf 548899) (lf 548899)) (node (lf 125905424130211) (lf 11274616837) (lf 125905424130211) (lf 125905424130211)) (lf 105015911309487) (lf 105181121517887267174711324)) (node (node (lf 1433745) (lf 3195139) (lf 1433745) (lf 1433745)) (node (lf 128105521160329) (lf 11275477032) (lf 128105521160329) (lf 128105521160329)) (lf 56630151012419) (lf 53332690051105)) (node (node (lf 84023517546408279781031942) (lf 3457321) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8781505959783715651750) (lf 123157382692916) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436448837) (lf 66527500754985)) (node (node (lf 12684861595) (lf 3195229) (lf 12684861595) (lf 12684861595)) (node (lf 101717107875993) (lf 125359358771296) (lf 101717107875993) (lf 101717107875993)) (lf 120960574849172) (lf 9298226494919463764140))) (node (node (node (lf 565253) (lf 1040443) (lf 565253) (lf 565253)) (node (lf 30239724216359) (lf 15033475168) (lf 30239724216359) (lf 30239724216359)) (lf 4094042145) (lf 139103053717661)) (node (node (lf 1450129) (lf 3260681) (lf 1450129) (lf 1450129)) (node (lf 129205167038635) (lf 15033573472) (lf 129205167038635) (lf 129205167038635)) (lf 1646665) (lf 141302345474257)) (node (node (lf 18143619751945) (lf 3408183) (lf 18143619751945) (lf 18143619751945)) (node (lf 103916265447589) (lf 136351656640566) (lf 103916265447589) (lf 103916265447589)) (lf 8707854109071898132676) (lf 15638241481)) (node (node (lf 10805829787) (lf 3539301) (lf 10805829787) (lf 10805829787)) (node (lf 103916399583387) (lf 138554169589866) (lf 103916399583387) (lf 103916399583387)) (lf 136903762043093) (lf 17114718415))) (node (node (node (lf 79790579942186610048679940) (lf 1153060608667254972) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005338427555) (lf 10201653272) (lf 127005338427555) (lf 127005338427555)) (lf 55530236715075) (lf 69825498701855)) (node (node (lf 46731190542357) (lf 3178773) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315234853) (lf 102264782405656) (lf 7315234853) (lf 7315234853)) (lf 119311039013061) (lf 1603338648727093284)) (node (node (lf 6789122479188201341064) (lf 3391811) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 105015777091735) (lf 119860189937736) (lf 105015777091735) (lf 105015777091735)) (lf 14966972619) (lf 131407546245291)) (node (node (lf 6509830173) (lf 3309935) (lf 6509830173) (lf 6509830173)) (lf 4094074909) (lf 136903761928345) (lf 15906709713))) (node (node (node (lf 1679505) (lf 17114587327) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582280) (lf 15033491552) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 117111747322053) (lf 140202833862815)) (node (node (lf 6641530511650192507012) (lf 3178785) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228259887) (lf 116559507521576) (lf 4228259887) (lf 4228259887)) (lf 12175328519692063703115) (lf 1612349146718330950)) (node (node (lf 120407194820755) (lf 3342667) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339772715033) (lf 139652204838996) (lf 31339772715033) (lf 31339772715033)) (lf 15101206729) (lf 15906726117)) (node (node (lf 11476983971) (lf 3416479) (lf 11476983971) (lf 11476983971)) (lf 1135011022429913244) (lf 1810525) (lf 2040039)))) (node (node (node (node (lf 1597573) (lf 16711884985) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 12214255621) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866527) (lf 123709890977949)) (node (node (lf 1695879) (lf 3285391) (lf 1695879) (lf 1695879)) (node (lf 8560118005452542083208) (lf 12215001142) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 98531217785703672605851654) (lf 12986944728738600452128)) (node (node (lf 100615985504407) (lf 3178801) (lf 100615985504407) (lf 100615985504407)) (node (lf 11215841098488869093392) (lf 136351522422836) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 7315497029) (lf 57731139051561)) (node (node (lf 14832378013) (lf 3318163) (lf 14832378013) (lf 14832378013)) (node (lf 136901614280873) (lf 138553498501216) (lf 136901614280873) (lf 136901614280873)) (lf 188022797295686) (lf 61030076833839))) (node (node (node (lf 1613957) (lf 13946306041454304903226) (lf 1613957) (lf 1613957)) (node (lf 56628003266595) (lf 15436128358) (lf 56628003266595) (lf 56628003266595)) (lf 1441184869865881632) (lf 9298167940976811278492)) (node (node (lf 1812127763) (lf 3195149) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 15436226662) (lf 129205167022243) (lf 129205167022243)) (lf 44535120437257) (lf 9445746397716005191888)) (node (node (lf 10330428900450345598984) (lf 3522871) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103366442524836) (lf 116560715481146) (lf 103366442524836) (lf 103366442524836)) (lf 7449747535) (lf 128108474212521)) (node (node (lf 10671579287) (lf 3457383) (lf 10671579287) (lf 10671579287)) (node (lf 855787295844155546) (lf 139654889193596) (lf 855787295844155546) (lf 855787295844155546)) (lf 136903762043081) (lf 131407411994799))) (node (node (node (lf 6198790635083801870468) (lf 8523735135) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322021408760414342) (lf 12080701492) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 46734412161093) (lf 69825364418639)) (node (node (lf 83418980732527781374738436) (lf 3162391) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992683) (lf 119856968712216) (lf 12684992683) (lf 12684992683)) (lf 119310502109321) (lf 130307766132901)) (node (node (lf 7969822190145161576584) (lf 3195205) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819292327) (lf 128656283091016) (lf 12819292327) (lf 12819292327)) (lf 16040845519) (lf 130857723322538)) (node (node (lf 123705863954585) (lf 3375481) (lf 123705863954585) (lf 123705863954585)) (lf 68723570810925) (lf 9150593986187843141784) (lf 15906513073))) (node (node (node (lf 1417373) (lf 17249067261) (lf 1417373) (lf 1417373)) (node (lf 92919941079177) (lf 15436144742) (lf 92919941079177) (lf 92919941079177)) (lf 7822338331541218279556) (lf 140202699612367)) (node (node (lf 1237015) (lf 3359011) (lf 1237015) (lf 1237015)) (node (lf 7449468967) (lf 125355600674856) (lf 7449468967) (lf 7449468967)) (lf 129206375243971) (lf 13208364209916567142438)) (node (node (lf 981871590655615122) (lf 3375445) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3825639449) (lf 126458199326806) (lf 3825639449) (lf 3825639449)) (lf 186923151433796) (lf 139104127639781)) (node (node (lf 55528088969251) (lf 3383707) (lf 55528088969251) (lf 55528088969251)) (lf 4228341815) (lf 53332555816989) (lf 2089175)))) (node (node (node (node (lf 1335443) (lf 136904835801273) (lf 1335443) (lf 1335443)) (node (lf 6641602578041397330052) (lf 13422362629) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1144019321196298414) (lf 139103053766861)) (node (node (lf 927837191354318982) (lf 3449251) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58826892337187) (lf 13422960712) (lf 58826892337187) (lf 58826892337187)) (lf 127007083520195) (lf 123710025212113)) (node (node (lf 7895918115861830975622) (lf 3309873) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11879686313) (lf 109963377180726) (lf 11879686313) (lf 11879686313)) (lf 14832738507) (lf 128108608659657)) (node (node (lf 8117414157133615939732) (lf 3440993) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1116994424628740264) (lf 136354743648356) (lf 1116994424628740264) (lf 1116994424628740264)) (lf 1540282755446259734) (lf 13503584176538449985582))) (node (node (node (lf 319495) (lf 68726792364093) (lf 319495) (lf 319495)) (node (lf 88859811084653856798556166) (lf 16644087928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5033746499) (lf 53332690034775)) (node (node (lf 10403111059) (lf 3326221) (lf 10403111059) (lf 10403111059)) (node (lf 1053944578930204834) (lf 16644186232) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12101532530700077023240) (lf 9445746397715736690848)) (node (node (lf 101715094462601) (lf 3309887) (lf 101715094462601) (lf 101715094462601)) (node (lf 846777897163456660) (lf 125356808634426) (lf 846777897163456660) (lf 846777897163456660)) (lf 6375989319) (lf 136904835670185)) (node (node (lf 14966579351) (lf 3391851) (lf 14966579351) (lf 14966579351)) (lf 4094124085) (lf 136904298930389) (lf 16040960233))) (node (node (node (lf 368657) (lf 1720444884026638398) (lf 368657) (lf 368657)) (node (lf 26940786663461) (lf 12483354682) (lf 26940786663461) (lf 26940786663461)) (lf 97926090784102505085681668) (lf 123710025195735)) (node (node (lf 117108257235091) (lf 3375385) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906250925) (lf 128653061865496) (lf 15906250925) (lf 15906250925)) (lf 8560262142083443769540) (lf 129757943210148)) (node (node (lf 10404369013426501156891) (lf 3227975) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1515577) (lf 117661971955796) (lf 1515577) (lf 1515577)) (lf 53331750395977) (lf 1941613)) (node (node (lf 1008894837821472912) (lf 3473785) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 103916399665309) (lf 122610379350171) (lf 17248690353))) (node (node (node (lf 253969) (lf 17249067233) (lf 253969) (lf 253969)) (node (lf 128105521160359) (lf 16644104312) (lf 128105521160359) (lf 128105521160359)) (lf 8412670172896167501956) (lf 9371954918371161194702)) (node (node (lf 47830836387863) (lf 3227941) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819243183) (lf 138549740404776) (lf 12819243183) (lf 12819243183)) (lf 129207314800843) (lf 128108608413863)) (node (node (lf 2214830101) (lf 3490133) (lf 2214830101) (lf 2214830101)) (node (lf 66524279119897) (lf 139652339056726) (lf 66524279119897) (lf 66524279119897)) (lf 121510599237829) (lf 139104127639725)) (node (node (lf 29140078370853) (lf 1105925) (lf 29140078370853) (lf 29140078370853)) (lf 4228309039) (lf 53332555767885) (lf 1761463)))) (node (node (node (node (lf 1089541) (lf 1024091) (lf 1089541) (lf 1089541)) (node (lf 8412526040113757855876) (lf 14362001413) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9371806279240076607646) (lf 123709890928797)) (node (node (lf 401425) (lf 3383707) (lf 401425) (lf 401425)) (node (lf 102816082665643) (lf 14362484822) (lf 102816082665643) (lf 102816082665643)) (lf 8486430125394151096454) (lf 141302345490641)) (node (node (lf 1253401) (lf 3473717) (lf 1253401) (lf 1253401)) (node (lf 1387141674337476644) (lf 123157516910646) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 15906513101) (lf 15638257833)) (node (node (lf 2080595991) (lf 3391845) (lf 2080595991) (lf 2080595991)) (node (lf 1531963) (lf 136354877866086) (lf 1531963) (lf 1531963)) (lf 14967038103) (lf 16040943791))) (node (node (node (lf 1368199) (lf 139104127525053) (lf 1368199) (lf 1368199)) (node (lf 100617059377319) (lf 17046741118) (lf 100617059377319) (lf 100617059377319)) (lf 13624729795) (lf 53332690001999)) (node (node (lf 46730922074131) (lf 3260687) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703013) (lf 17046839422) (lf 3288703013) (lf 3288703013)) (lf 128106595147973) (lf 57731139018789)) (node (node (lf 119307280490633) (lf 3440961) (lf 119307280490633) (lf 119307280490633)) (node (lf 1396149973103861782) (lf 138550948364346) (lf 1396149973103861782) (lf 1396149973103861782)) (lf 14027448519) (lf 61030211084363)) (node (node (lf 2214846489) (lf 3342701) (lf 2214846489) (lf 2214846489)) (lf 33539064504365) (lf 136903762026649) (lf 16040927441))) (node (node (node (lf 630829) (lf 141304358887647) (lf 630829) (lf 630829)) (node (lf 26940786647049) (lf 14362001415) (lf 26940786647049) (lf 26940786647049)) (lf 125907571876035) (lf 123710025162959)) (node (node (lf 99516339658901) (lf 3162395) (lf 99516339658901) (lf 99516339658901)) (node (lf 8707709976289488486564) (lf 98967321215016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 8560262142083443769480) (lf 1892455)) (node (node (lf 102814874558611) (lf 3457353) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279136309) (lf 126458065109076) (lf 66524279136309) (lf 66524279136309)) (lf 14027448521) (lf 68726792429645)) (node (node (lf 2886000675) (lf 3187075) (lf 2886000675) (lf 2886000675)) (lf 139100905971885) (lf 122060556427418) (lf 1153052362329948336))) (node (node (node (lf 647199) (lf 17249018081) (lf 647199) (lf 647199)) (node (lf 128105521160357) (lf 17046757502) (lf 128105521160357) (lf 128105521160357)) (lf 47834058006599) (lf 9371954918370892693662)) (node (node (lf 47832446984211) (lf 3309863) (lf 47832446984211) (lf 47832446984211)) (node (lf 16040452267) (lf 109963242962996) (lf 16040452267) (lf 16040452267)) (lf 1053962173398221003) (lf 66527500755045)) (node (node (lf 6241624093) (lf 3424599) (lf 6241624093) (lf 6241624093)) (node (lf 66524279021593) (lf 128657491050586) (lf 66524279021593) (lf 66524279021593)) (lf 120960776315076) (lf 16980484301)) (node (node (lf 88253503491431971867082756) (lf 1089553) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341855) (lf 68725987057693) (lf 206716307046456))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15843ef49079132241a650c669193f13dc2f24c9d8f0a01d264dc9e713c9326601380230ae5325e5ea8918992b311c1324c5f98be241a632c6ff18c9324e1ec884299230cf462dcc5b1249323e642831e991b282c645c323190b321448d4c8989f21792643c6090bbd248e44e8922990b22544e888009907200c640c9d118ff279c48d832298fb226c4bb4c7b8ae631e64d189cb12e931de4bb8c7593362482639c95d18e3279c4b84c6f9822247a636c213051531ae4f789ec98d31b9c633cc3b139d319601380250d8e308c4014c6389021b9a630c95f18bf272c4eb4c5d93da316e44f8c59939e200247ec9cd11f9315e3bc884298ab00940118322988f311c4834c5388d61382628c9d9096a258644d8960989f1dbc4214c4d8916163c29d86e6989725fc4ea89f0989322f44abc9cd12ad1926324848b0b1d311e44c89d71005311644f89cf1005310e3d087e09883200c610cc21123530fe1e1831e987b0d6c11583230dda246461dc9ef135130e62908074986f114c3634c2f8a2e30ba171c2e3053130d636c86d70a461df403a4c258a9a3092619c2af0ea930c63cc8754985b25c44cf85730d8e02ec614c1eb06693096182809697a313e4157801c90b314641688074908f211c5c5881d10462e3c5c88c2517922f446128847171620a45bc85df108e2e2c40e8b8f17a221644118b91074a302e437886a97a3211c5c5882916f2302c0b18aa7184a20745c78a2717a20f6c03a8c290efe2102605c847171620745c788231722289c553882916f230945338c0b081a21bc1d6884107ba0f6c03a85190bc521664238b8b10462e4442c8a67154e20a45bc87a91815216661288471716208c5c8881d171e20a45bc8aa7144e30b45e883dd00ea21642ee8c2f8a322102616c847171620745c783db17a330944238b8b103a2f445c74c2b853e0eba614c847171620745c7882310de2e42612c847171620745c7882916f2185c5538a270c3201d41ed8823172230941d582d117e9309e2b7847908861102612c847171620745c7882916f2185c5538a270c3201d41ed8823172221743c088429847267c610c9e713a1307e08080ff17c5306e19e86e9182b24ac5f4c9cb135d2f8e1188233177f2efc004485f817615c2423c85f108e2e4242fcc15171e217c5f182ad055e0a9c5538a67144e20945f48b7909f213dc278801d012e01d40b586191831211e60a8b8f17c6217c3a482a7154e289c42383dd00ea145c5f54847982a2e3c5f1885f0e92306c4378846983b02ec1914c1b982a2e3c5f1885f0e920a9c5538a270a2e01d40c48c1a982b217c5f182ad055e0a9c5538a67144e206c40f8b9116f213e427b84f1003a025c03a8c1502d6103c0ca83ac9837210c42e83ac98330eb460bc1b90bbd305642f8be3055a0abc5538a67144e206c40f8b9116f213e4605801d182705ac2ef4c119132268a607c0f9067d3036229856e980708ac19e4bfd8b2215c45f3cc0312f5217e5f182ad054e2a9c5338a2710be2f9c5c8881b104a2e3c5bc816902c6025c5e380750e9a185c2a785dc97cf217c5f182ad054e2a9c5338a2717fa2e3c40f8b7902d2058c6058be700ea1774600c5250e992ff66008bfb10be2a9c5138189178e301242fc85f0bca2de440f8b8f0ed2300442f85e516f220945c8881f17ea2e3a42fcc0117c60ab41538bfd16f2209440f8b91171e217c604c7690e99217e3a3885f10852ff65538a67144e178c6058b9110362e3c5fe861900e930065f182ad154e299c1d38c01172230245c7881f16f21794605c6710cde025a604cc0117222a9c5138bf91809301e44a891b064130163cd874c9807227c4b74bdb801207f45ed4c0197c60e9c1538aa7144e206c4128b8f16f20f7403a8bfd8c2e178a5f9c61700e92f8e5f183b114ce2a9c5f98b9117fa2f9c3aa874f17c6289c5fc8b8f103e2de427b809717ff10341d94bfd97e62e445f1840f07652fe61ee8bc697e72f8c5538a2710362e3c5f983b117d3206c5c783dd17d12fce3a98bc707ba0ec25f1caa714ce289c5f9818717c605a45f68be71722206c5f48b8f178e1d4a5f6c74f0eaa0b7428c807497c72fcc0c38aa7144e2de45f6881f17c52fce5538a2717e605ac0af8b79104a207c5c88b8f178e2fd6437884297e72a9c5338a2717f205a40b183ab17e61d3c3aa8bc709ee2e3c04b881b17e92fe65fc816f03122de440f8b8f17f71da44244bf996f2207c5c788251722289c553815b178e2fc25fbc30103d12fd62068b9097e706c45538a67144e0c1404b87b10a922e443a9881b104a2e3c5bc8163178d2fb65bc881f171e1d4c5538a27030e0f6c03a851717d92fc63cd874e97df08840f581e897db2de440f8b8f104a2e445f5c86f10812fa65538a27103620945c78b7907b613c403a4be78f661ec404b48bb91762f960308889911222ba5f1cbc7171d2f86441800897bf13e43a94bdd80122f6e030888313be22b25ecc33d17af273c5eac9ef12492f365e688b897a71e0403a4bd190462f245c84bcf8efe01d25e6c9df12d12f2e44f848313521b9a5e4c86f10892f1e3bb877500e92f1627b8bc38cde17725e0c49309e611025dfc083110e278445d4bbd9176020a5ddc89713d12ee621e874c976f038c2c24bb586f62b825d9c36506e22bea5d8c02b016a06140b6808500e9) (q (ReplayFast.packedGroup 6 0x2a6c19783b51b3a36a26d5c75b08aa1b0a6d4c70d1b422a9c2d58a9708a615ca6d0c37f039220144e989d9112e226c49f88db1a5f10bc12f81308b5f1afc54381fb1516267c4b881eb0b5e34bc6d04da78bce15ba6d0cd9f153616ec54b870f1b4136960978da3924a27bc46b4da195661b0c3ab8759157636542bc83329b3f15cc6cec0bb066534be40a88171a961b0c3878a970b7634bc54d4d4b8152029c6a54d2f95661aec053857301760cd44158a9307b234ba2d7c6bf150e07ec54581ef03f225c40f58ab3148227f404c8063140216bc54b85bb0b82171c54d8aa7150611542268d970ae217e42fd8abb00c222b44428883001202ac0748d9b9b260cd26cbca4113fa026405f80c717b916be2d78a9f0d7e2a1c0fd8a8b03d61aec0538453153616dc2df8aa7150601146cb8357102a205c1c28d2f151e03e40e4812f11ae227c4928341067e08ac1fd8aaf18862afa6cbc6bb1566019c0328d970f0e36666c9832e9b2f2acc19985791ad6365643c88409b270f646b745af8b5e169c54b845315351afe35f8aaf15661aec38f8d859b0a360a6c8c3fb0685363e2c984a9025936360e180c50255362e00488fb110f27844434d89838e22ee45d80829b0f03e42c94d858152029c03380650f42310c3c387dc9aff0b1415f842e8d7f2acc6bf86be9b07208c55f4d7f904635fa6c0c1c107f210b26bfcabf10de35ae40e8aba8dd70e3c14946bf92e22acc35f86eb0eae1d643608abb1ad621026bec89f139e1ff26b5c9711ad6184c6bdc829154535e606283209ad7179c2b78a9a8d7f07ac05380a30dfa1bfc38086bf05262adc54b838f0b76171c5458a9b150635a606485728dd7267c0f586c3088635a454b845315361bac55b8d6b1af20dc45454d7986ae0ccc071837d150535de1b28a8e9ad72acc0f584431ad22a5c2298a9b0dd62adc05380a31006273c44f89a91ad60a2411086e90dda1e2c2418d75157d35c60e486909ad72acc0f584431ad22a5c2298a9b0dd62adc40189d91136236c4e7889f135225ec49284470d7602a4053806700ca35ac3c4878b0fbe2afc3c38d710dda120c6bac7ef153d35ce1db842a9ae31e2c55f878d03d61fc45478d710dca1e2c55f878d0f1229044fe809910d61fbc31a8a9f183e16526b8c087010a0fb420a8d7115160f644228579066935c65478a4113fa026418d8399067e16a460f8a9e9adf20ac5494d6b8dce1ba424184a909022a7c2d185a9154e2a0c6b58d6d8fee2a3a6b5cd6b039204ba6b5ca4113fa026407880f517c51bae05480a70146169c2df8733153e2a0c3f0828d0526120c3c4822106ae0e243758a8f135e03e444c892b068135a636f80a9014e028c0448087148a1cd43f0828d09b60a4c3c4822108f20d5c37589a9113e273c4018ab7071216bc129801b0949359e3c48d6584421ba26b1c371076e0c7a6b0c73509b5310e05480a710de310a6afc8ad00c135761ab88029ab719ac54f4d5986ee20026abc29104862a3a6aac0c90ae1354e391837f150d354638584530d85353e43b8abe97c322145f04d4d8906163a6a3cd4713b1352e3ab87e29a93029c6974d4798fa15c26a2c9e91a87225c4e988009a83114c3618c790add258e4ef896287cf10f428a847487cb0f9c03783e49a7f2114421862717a5333e2b28cce9a7b090c1484d3b8a3e146c36a4d39985e13ea69bc52500ea188c3c34d358a4211ba699c52108e934c63d08aae9a5f019403380a90f0e1f8a696c779155534ae37e802d005e28643878d298db228aa693cb770b4e2d9a692cd25169a1c3c5784d258e021c0c5724bf38c322fca691c5c30d6d34862b386b89a3f0dc44004d1d98461ff268dc56709bd34663f18d1785f21f6268ac3651001344e4e887fc9a2327c4687ccad0ff934364e5895e9a17340464c4d098c6e1a32683c22106793416174842c9a0731c44e84d0192ee33fe3ff889b13b133f616c807499f731c42ba4cf9913e33de4bd858e99eb27bc4ce4c4b9896163a4bfc9d512fd33ce5f3858e99e327bc4bd4ce985b20cca671cc3b133932366718a3506fa33a407c8a0f19c628d464687f1147932360128023104e206c4128823142628e45118a31191a009c01283d91002274444a8971133e326450d861310921d5c3b786c9145124d645f89c5126933be10987290dad33b63c083df10852f3e1f083df179d33ae24186e699d3338c51a837d143e338c51a8027004a008c3f987ef145a28f46328827103620944118a29142628e45118a3110021dbc4e88895123625c419185731416286c1ec8ce78c262122645c0250046322a672c2130e521d9c36b48c39322224e04188931185338e67180f90fd6283a671c7e9143d33860b585e499bf07240984cdd92e2279c4ca4cdb82d60eca66cc77b00e9242644e890899af1d9c3ee490593aa241266acc7b186d334e01380250d8d334623586d4999f1dec3f14bd38efe2f4a5ddcbbb1239333624186ec9997102c1d64cc98262236c44d89d91001331e1808096998b225c4cb4cc3927a33064f3891a997f1c144014cbd93ce267a480cbd5120132ee0988cb993b232de4cd88da996b32a43ff4cb38f161bc2658c4670afd32be49289ef127532b644b89d291bf277c46f4cab876a10aa654c9d313aa24fa653c1b9083923864f088e0994b0f641d64ca38f4e) (ReplayFast.packedGroup 6 0x33ce67985709bab1fac5474dd383f61b1a6a9c7e5156d2ff60778a9b153e18d42f380a50146354c5458dd3156e16445fe897b0176032444f8a83139e223c0a84dd39536179c31a8d53151603bc54f8dd3150603245fe4dd3814a028c0318a011ba6042c1c580eb02a1374e0778a9f014a028c0428a45151e0474059815106ae0e4c5438dd3125a226c4c185909ba70d0411587e7155d354e05280a3010a29146e98d53156e1fac08d839102a1354e0778a9f015202940518085148a16444bd889f12de273c2b784431aa6046c0a88357071a375a6a9c4431baa00640858a831bb2354c54b845315560ccc1098a8706fe37326a9c0a90146022452284e109b21bf42528d531005376605480a306ae0e046ebc803150e1bf438884e1152d375605280a3010a291408b811d070605426e9c0ef153e02ec5fe4dd18b22373e67889ce9b9b1c444014dcb81f2164267fccff1305372644f897b0b21268e4d183209b0702a4053879b0ed21f7a6a5c65b0d6934f63c486e69a5f029c05183891a79268e678891892eb208c55948998bce1a2a076c0d1156602ec0768a83103a2aec6978a9b1b06171c54b84530ae625d444c89a30d9230dc37e88791a9536163858d1d186d360e55b8ab301a203b45418d2f0176207455d86bb1b061bf437f8d85155d360e54d87fd13a222544b8899f0ae21b142f38d829a5f207455d85bf01c616f42bc8ab715162a5c3858d2f13a222544cf86c51b071d5c5f58d829b8f0ed44244d2f86e2200a076c0ed1a5d37166758aae9b8720745594d57814e028c1ab836b1aad370668e86c481db36f443780ec9b7f308c36240ed823e03b4559808700ca018c50088450af203a400b80b505660ec46b74dbd9b062aca6ddc60d108936e61be88009b5313f42f24d9b990a0c924a1c37d100503b608f80ed1a5d227644e894281db2acc044806700c62804415882915262a8c1ec80ed01ce15e400c80b509fa178a6b5c483115b1e2c37340d1956607ac0688ab71b3622b454381fb151635bc19783d91ad5366e068880f156d22b605380a30e660a4a068c0d1112a27440f588ad155e364e37f87fc915b22b4401835706ca0dec6c98a8e915b029c05186fd0e1a22b45434d93950e30b605380a304860a224afc78b0dd122b6149888f86ae200235fc5e70b0d034655986bf150e364c068475b867a095c21440d18d7e2a1c61681fb151607ac0688a830b5f038c19a40d18d7e2a1c0fd8a8b03d60cd42d78ab701a21afc543870d1b360d5c40189d91136236c4eb889912be30b40f781f9133e2acc52089fd013202ec6d480f3111e04c40e481c3154e16d454b8da10012220c44288ad00c21d6c6dac4510d853686223847b0969223e35f8a8703f6366c0688ab30b5e2adc616870d06ae200c4ec889b11b602ec6d480f9151e274c44b899703f201140928a970b6a2a9c6d08d6b156627f404c88311b6a1a34348817f0a120184459888f126620ac1e94db58c8236be3f88abe9b530d5c096812b008a2a5c2da81c9154d366e35f8a8703f62a2c0f58d9b065d367e07c8d9987de0cfa6aec87d108134be6b58ab2985b16bc55b80d10d7e2a1c38681fb1516267c4b881eb1566018c5008a9b1b5636645538c2d1b3e0ccc197845301760ed454b85710b862a0c074837f0156200c4e989d9112e226c49f88db1a5d30b655989710d7e2a1c0fc81ef03f62a2c2d7899f156e1c3454d8dab03d629044fe80990112019c0318a01103a2aec6ae8a831b52179c6cd8335185a03a42268019015602d400484fd1106221445680610bea178c5514da99b5615bc2b8844d1b2d366e55986bf150e364e0fd8a8b103a364c55d4d2f83de07e452089fd013211342b68009110622144568061038634ba6ccca9b0b1607ac34185cd1b3215c405d83331aba35aa6ccc5f9157636646aec1411b35034635f8a870b5e2adc0fd8a8b133e25c45598a9f01a216a46d78a9b0eae1d643608abb0ade179c6c9884881a32acc6b581eb133e1afc54381fb03f207bc2d78a9f1b52034454d8ab70e1a2a2c4b88ab300c628046ae80bb065203a40558db5154e16ac54b8d5108a61d5c2b785e710fa212a6dacdab148227f404c8db5089a00244418885115a01846dbc5fb0ae136d6361856f0eae36b62f388489abb16bc35f8a8703d607ec54f8da901a22a6c4b88dad1aba2a9a6d6c0a9014a16ac54b84530ade179c43e859b0d693576559899f0b5e2adc35f8a870e1a07ac0fd81f9153e36a40688a9b1b562a0c1ab8a8b148227f404c8d5d13a6276444b889b127e236c19a83b51b5a0f641cd80bf018e2a4c0e4833900c210ac21788ad07e6097c442812f119e041a068ca83153e2a1c55b870d0ad616942d18a97154e35744e989d9112e226c49f899711b603441cd488d8eae2122068c04506ae2a2c52089fd01320ce40e48131025e02ec0568335076a10ac21781a10616041c46788d3110a223446388bd01a2020c0be85550d2536ce11586ec9b532acc6d48d6a9b5f16c42d48a971aa22a6a6d4c6bf150e16bc55b870d03f62a2c4b881eb1b522a0c2d885a9152e2a6c2298daf1b6302ec2b94daf814a028c0a3833701de044c1ec8a8f15260da41f78bd790062f5c19f4da98d7e2a1c2d78ab70e1a07ec545897103d636a42d18aa7065e36746d6c3b51b4136a60fd8a8b03d6))) (q (q (ReplayFast.packedGroup 6 0x21e4492860d154e1f9c55785e7157e309c320873117fa2a5a730cabb1cbf206c72ec7e5157d396e11086ec912b02a405184790906225272cc7671b85391607c89ef12f6164a66bc0a9014e1e6466b4dff8b7639124b9c9d512e526864ea89a0924b2a7c4928dfe9cab38dc55b4dd38e06374a492ca9f124a1fbc70249998f163792492ca9f0fde2afc6d48087010a18343098aa715361fcc3fb8aaf151e0d9440089d113a6273c4f389d513de25c44f88925083a0fec4118ab30ed2266441e833f1b52179c72a87890e9a17641d68e57904e2a4a72aca410132280452289fd10ae209c32386450ae20cf454980ad075a0eac5f1816b055e10c400e4999957e0fec6d4860d154e184c54d83651002274c4ea89f113ae272c4d789d113ce25c45578a41013227f42f38c271c96266437e88570c8e191437386e90ae215bc21980ad17c5266661386fd0ffa273c4f78925133124be4a2892e9ca71bfc3828aab152e16947214e5183921a4a727c1fb064539362418e2b8b1e1b9c710cbe91301311605480a3148a022426f84e108ba12924d4cc45135136a67108aa31b5220947158abe9b5338846d48aa29c9702a405387890f161f7c3b48ab2984f02a40538087011237e461387e29c9305245414e438dfa1c147214e4790ee1ada722c72b18a5390e6298a969b5321bc6d44e4184262a2a629c0a90146314a71fc151150538f63fe8e3b9a0615ba71cc72719a138de3bc80a9014e21e463ac7250fc525de4bb8c75064138d638584531a0334042b74e3381f20d8c6e583fb1bba0cfa62bc3d918ad38c61da88429c5f0cfc60f833c9c5b0d9440148bd917a020a715cd8310522aca6e2c7890f423712714c0f91c4f120c2c94c6998d21ff2712c7150da9388e07781469c432a8c70fc81f1575387631b8dca9c371de45fa4de78152029c6f34da9904a2afa6abcc45124933160e4868d198a20125e8c37f1aae2a1a4f2c6fd0e0a310c557499986ca0cfa46dcc5b067d227e4cd89988c5f2174317489b803205ac6d4489589b22a5a317c8731136029c0518087148a019c0318a01156e21bc43b8abb0c5e370c3cd87f10fda0eac1d68a8f155e0abc2ec816b06ca0074129874d10021d5c3e28767139e2744555889f112a1bfc4d4899f0d8a1b0c0f58443051a110454384791b65226e41e806500c60fac43b88730fe22a3c0318067107a18cc3178aa715760ed455b836513ca02ec0718a83039220044ec889b11b604ac07c8d7493cb0d942f38a4113fa02a40538099148a28046bd87ef0fda2a7c5578801139e274444f8895124a25ec4d489e5107220743ab8ab30e9a1f743a785d90dfa2f4462680ab017203bc19f85930b220d040d2848917c538660e48dcb1c27384c3464e178eae1b5a33ec8630e9918c633e885b0c61385607780b89c1b1c143fe46318bce19f43188abb0152029c3f28ab71c2a1f8470889d1112a279470683b5077a207c5498aa30bae219c1d64e159af62aea709ccf11325384637e87fc9c1f08ac1a04e0d8152029c41c881d0eae382e559879b0fbd35ee3cd8dc28c6335ec3188089010a184c30e86789c13038c0a84e0790022ada702cabb1c07206c55f4d7b9af619f655f867d1bad265664d89949c03029405181130716053a33ec63101120214309861d0cf934f623c8d3c99eb02ec67a4dfd81ba0cd26fdc39b066535ee03180670cc219ac317886f1b0635ec5594ddb872e038c1cd4cf5888616124f6c1fb0d891a5667a89248c63019c03186950c621984335862a8c6318c434a863500ce018c55f8ddb0c5617542eb8dbd1bfa029c05487690fbe1e246fd8e01113e27b442b83fb1ad9380637e89cf0ffa37fe3f48ab69bfb37ec3b487bd0e9937ee3b480a9014e028c6fc87890f321f8c557883d10f22adc6fd89ed113e273c3fe88011b261c1c1ab837115562a1c5458213052537ee42b882707da0eb45494df98152029c3f0883b0fb937de05480a710f21c6c3f04df58eae1b0a624cc49010537ce0e4868c9be303241914de584561ba26edcabf0d2a195c4128aa29253275449449ad93e227544d64d4783f60c7c6378c36984f1da43da4897819222166a388028c631a5403380630c66195c3184695811202146ed8a9b153e18d42f38089010a29145008695154e19e46f285d50bae1f943f88ab70b9217345478df11a2a273c4e88c27113e22544bd89710b2215c407780bb110a02e40ed801c910b0c6c08f8a4113fa273c4e889d3113e225444b897b12e2265c2c8858f0ade15c405684330012220c44288c7019a05dc3464df1956e18d42f380a501462a2c68f89cf13a2227c44a897b12e216442b880ef017637c40a34c27939e274444f889512f625c4613858e9be302a405189cf13a2227c44a897b12e2163c2b784790886136c39a83969bdf1de436b4de988f233e26eec983133624b25fec48308a6163c5f3856e8d2b2a6c54f86350bce0294051869517fa377455b8de91002273c4e8889f112a25ec4b88571017605246f6ca831b9637ae3f88a8e9bd30294051835706fa053c5414de78dfa1f843f187a10ef22abc37f8aaa9bcb2a6c6ee8ab717fa18d42f38aa7014a028c6ef8a83029e05246f1c357017637866a388009bbf0df40e488010d1a331666289d29bbb022404287e51bb72afc33f86811bb318346ebc81b1575) (ReplayFast.packedGroup 6 0x26ea498c9e1130d24364f089649217278448648f593c223d2464c9e1119120be4ef882e91f3277c48548f193be23e2467c9df119d23064f388c083c3279c0f048ef93ce24c245bc9ef116d02c64a280b091bb251446e48bf933622fa0c0c99b030123964cd89828873272c21c482f93ba20ba462c9e3105d10e64a484389183251c21c48bf929610e20f0c8f103c122de47781e0830323940c040b1918a02c2041c8c1010522ce45f808280c322dc03048b191620182448c8b300c1002644880089117222c0044d478e1e351a6a0c7011a81307e01a8c1e97c700dc5f14e9b80823a6a44bc377112d274e3bc89d29b1b0dbc6c64ec187263b0275cc3931d7127b638189ec9d0f21bc6f34c8b86be322a082c03502090c3e04f830e839702740e540cf8046033a0ffc02503fd08060128200820f00d40834103806a040a11bc037046d08d601b8234891b00e4246449180721242247c039091d1166013845888af009c22b404980420122023c021008d156e050855a8ab302842ac404b8042012a066c023019938060548e869b0716cc7004cd78e2a335a69ac86f1b0534be0178d348e431c846974d33805e34ca252c04109491276020849c8943010425044a38082128a24fc041093d11ce017847280a700ec0294569815215a2073c02b01cd03a601580e881d700ac0754319814e0c620e9c0a503a5075e05281d6809f00ec02741d9814a0762028c03b00a10b8e15d82e2984b01046124117807a045a08dc03d0235046601e811884a300fc128424b807e092a08ec03d023911be017846e843f00b410f41d5814a0752127c03f049d094e01f8252849b00fc1264475805e11d2238c02f08e111de0178476843b00b410e4219805a086210dc02d0435085e01682169d7f00ac75f4df98a2a37e21f3c02f07cd3bfe0e4836f08553bf60ca86331df701cc1f54ef989ee177277bc4f70ea53bd63b488429de713dc3a64ef18fb6150c3f14eef89ee1eb43a64eed809a137a775c4f70aa13ba61ae8c0e9dcf01340a84ee593b620024eac7490bc524764ea891c936f279c4db4ee3853e0c1a770c7710e9a145436a4edf83660eb276ec76b0eda01d276dc2a7075522e645c80829db30b441594ed78a421b6a76ac6e506793b4e17882ef06790f4606283d106413b4675586dc916b01844c788b49d9f17b45ac451f8fb6147c3f04ecd81f20d741a08ddd0b2924d649a8082910f221c0044ecb8bce1772444c06111122442764c2e705ca0cf2763c2ad07553b161da8ec381760c824a7c9e1129d3b0639b85c710313afe05a818501d53af602681469d77079c1d54eb9809a171c0a74eb781f22b2a75ac2cd07553ace6e887fc9d6308c43744eaf8ab22f365e680829d5b0abc1d54eab83d60c7a754c4790aa613624d7c9cb0f1226bc3774ea788d21b52752c3b30756061c5f64cd98efa3362751c8490f8a2112750c0831172243a4a9c9df12a53a7e30988450833177c2ee82dd030e30bc03a44178832024420b4e9d8e0a120c3fe8dcf0b293a6e24e853f0a9a1f7274cc2ff05653a5e313862500e93a56310862300e93a4e31d8dde9d2318fc348852b0b1d3a3e038807307c53a3637f87ff1d17319c3764e8986660cbc0c880e89d0f147c2b44e8586c23a0e1f7833c9d0320b45bf4e7f840e1b5a73ec82b15f9306e1158c1a998f00fc6634e7b965e39e64168b589cef0c543d487e09ceb00ac01785849ce72cbc6068b2c9ce325dc2b74e6f85aa0f8a731c1fb1cc627b2736ca77012d39ae3f287ef16e539a64158b2e9ccf061c2f14e6590562ce245cc9df1171398e637831e99c7120c3808ce29bf310f427e4ce38dce338c3614bcf805606445e949d394562f3c58449c1805600bc2c3497b955e39844b8c2951bad22be4ef89c0852b2aac14a8aaf115e1bf43f68df9157e246e3cc8974915f309c55b8da90c1a2abc49286131536162c05480a30bce38f4457844308a6173454b871d09c122be55789251b52184c54d8c270c1a2a9c55b85e70ffa38f44e889d3139e110c22a8453089a279c4ea89ef12e2246c4cb897b0ae222bc3208e618fda2afa457c0bb152e047c5578a4101520294051809913fa163c2c8868b0d1a11e407780ad0a5605dc26d8147091e1c8c1ab8955150e278445788c900c203346bec1f719ef0f1418f4295924a36a43098a9b0b16309c3068aa7156e2aac520809913fa179c37f8cf70b9a047c14a8d931c7a27444eb89cf089a279c4e589ef12e226bc4bd85710dce313437685930b1e0bbc60f80ad0c86020c08188bf138a235214acc27156e2aac37f8295133f35f44bd4295924a11e46d48613184e162c30685e7156e2a9c67b85c90b9a2aac37f8a9b0152029c0518d931c7a27444eb844308aa279c4e584db133e25c44d78571052a2afc4378d830e6a034454386c50eae1f7c3c486e9110708ac6f54295956e2aac6c989d313aa265c4e889e711e21224245811f0c821644345868d015a07040e384a7148202644fe87350ab22a1c4b4896b13be278444188b9115e2324004808300c2033411281f5052a078263cc56f18f21b1a67bcaab153633dc55f86ff148202644fe8d931c7a275c4e78443089a272c4f78895135e25ec62686ed0b26307c6f54cf78dfe19046c98e3d139e110c4f7889519ed309e3f28da91cc2184c54d8e371556)) (q (ReplayFast.packedGroup 6 0x154c44c4fd7908a210c3c28bf29fab22e45de8f8d1bc215bc22a844d1abe03044434fd388a638f27e8c0c7017e3f3e6af8449110d3f3632085909f373e6c7e5c827175d3f0e7c68d549f8322e45de88bd1116357c7c684489f7f079c1584f9b9f363d3c413882b15f22ea47df8add06e603247e0892118fa35542f38f509f830c8419183b503f6313c5cd4fbf904e20ac5d48af91f7e2eb41b68a3f157e0edc08f8abd14fa28f41cf8fc1094e1f9c5d18fc3173607ec525870313ce247c49087571822241c63e88410d8e179c5f98455089a0ae42b88fc98196030c6af88b117c23f1e45282251f8b00cc1324fc3989e1dbc39588410dae0b645f94fc1947e2afc2b58b551a8e2e6c627876f1d1e21045f982cf05b22f7c23786da9f7f209c4158ba915f20dd440089d11982292c6b18b9b03d61dbc36b88410db61bf42f384431c793ef65258b9a9f7725dc2b84fb984b21bb27dbc09b013e09a27dac2e905de098a7d8c80113a231c47d84fb391722ef46af8f8d08aa15d27d8c8b9117a2ef46af8f8d0892222c7d7c0c31bc11126224856e8eb7273c4ed8bd5113a1d6a7a6c33f1da63d340824d83951e2a0c6c18a9e9f5b38dc5554fab88a61b2a7d4c77914553e9e0648eff1987330c1904fa5854a1d3a7d1c3b71f4307042154f7f8bf63dfa7cfc3c11f3b032c1904f9b9e9e0e7c413882b157e2be45d78b671752184c733884510822eb41da876f06da3e445cd4f99802a004401f4f978ece1b6a7cac7730db53e4e38a86d69f2307ec3868c4198820c7a20cc8450832210274fcbc71085399e309884510820b744e08e9f1cce1dbc3c18075030e06442f185871f1f151c6fc4e678c26211442082dd13823a7c733819100ea30bc2f180b51e19399e16e86131382160c2c385bb0a4611c403a843d1ccd3d262f88f489f1b17ec2fb8be49eef17dc7bb4f8b8eca01844df4f89955a29b445d4f8783f633d27c2c711169533d665e8cc10d8e33d41914f83845208945df4f818aa61a2a7bfc1c70d193df645c894c9ef716a42bf4f798bd63dde2ab868a9eeb07ac36e4f738db21b5416d82169ee31de43ec4d3b9a7615a21dfc3bf03ee0c7a7b7c321076a212a6f4cde910013db667c89ce9bd337a44e74f6b8ede1b5c420884305b23a5a7b4c55511753d9e39286d69ecb231c0674f6388ca11027b0c37510013d7e5258c211a3d3d7637e86c49eb7232c4584f598a22357a7abc9c70f293d561f78b2a9ea7028404e86909ea31da44204aa39546005400880131295002600489509e9f209c4168b849e9b234c45e495b8eae2102298c0390a62123c004895a9e9717dc7a4c4550add3d1e582863716053d161bd837115bd3d0e7a1836906ea2bea7a1cadf06be2b82525c3b714953d06413882516653cfe79f8f4116f2192c5b54f418c7619045b44f3f97222ddc31b8b849e7b0a843a84f3b8a82152c26f4f3987de0ef42144f37855e3a9279ac4c7099a1f72799c81d13893cc607c85949e5f3cbc570837f15893cbe1b5836915813cb6592875916413cae0d9816e9e532e6c3868af89e4f336403a8f2588da1b6a791c2ff060607a2790c2af1dba1d3a78fcedd0e993c7639386d49e3702542a3875514760ac278cc821103a2cea78bc70d19893c562a5854708813c4e0db811a9e23152c2524f0f903e20745bf4f0b9e162ea43ac8b9a9e1b06cc0b64f0b8d862e6a784c0ed15553c1e3ac86c29e0b2be45d18db316553c0e048867e8cf700b401583328cef19ec04986769e03023c045867e9cc71ef43e2874c987f208453fc81b168129ee23384d894ef06dc08e405181460142539ca7315c20d8c5604a7386f20d845624a5d9642297457d4a6f8b0a064c2bf4a5b8c62184452d4a6b903e20845994a6785961d3a52bc01714ad2996038816c94c31b6c4fdc1e513f529760fd8c3e94b7175430a8a3b00e9295e06e8a5386660cc416c8218949f13e427885d508e215fa525c36d148f07ec18f4a4588ca290e27c844094771d341688754944b07241bc842e93f70b3410b49f787de0d84115833d195e10a24f7c1f90d89279e3818e62803b288400e49e3943a279a4f0ca1113c5277e51d89e093bb289c4ef49cd946e27724e5ca3f1399271651989ca937728644e2499b941a26ea4c7ca051335261e517898e930728ac4c349659412260a4acca1512c9252e5128958812f280404b49499402252a49cc9ff129100ee014803a806327e40184053803e24e2028c02900a5013e014804e809700a40284033813600ca023c09b008d012604d804a806700cc02440478066011a025c0330095025e4fd8096802b005404b40138026025a008c011012d0076530801c93cf297400e49e394a600724f0ca7b0039277e533801c93bb29dc00e49cd94fe00724e5ca730039271652d801c9377293c00e499b948e00724c7ca6f0039261e535801c9307292c00e496594ae00724acca650039252e522801c9293290c00e408d811a0072045c08b00390106020801c807f00fc00e403b80760072018c031003924e64fb801c811f023c00e403d807a0072030c93900c1002649c8008915724e44554083931e020a454c98f115122ce4e288b2912327144484947938a256248ac9c51229229e4e288a69117273444548f7939a23da469c9cd11a5232e4e688ca914b2734452494593c2) (ReplayFast.packedGroup 6 0x244c024812917ca357c5de909f017a2f8421c85330b2d427e1ab812c825303140e1812892270f2445188a517ca244c0e1909d861e10ba825cba316562af453e8af9045607ec3818ff5133a269c61d8bd512123c14374834104ca120c2458ed3020203e482542998fd62cac18d87e717462034404835705322ebc851839315f208ac84f83c9063e247c48c890717d22f5419e83ed07de2d0484e8b9b13ce1c0c3ab82630dd20c243c487daa13b1b647b9820b13f60eac1d9909b830e0faa14cc7eb0fce2e8c3f48b77101a2024407835705322be484d8b41213a1d5c3bc8b9b21530edc4f3509d95f2427c5d18b2b0456210c36a83b517360c7c381891f120e2fa4132909d1e09426e406829915f2427c3f38ba30fd62cac115831b0fd22ddc4048357157e2af453e8a3f147a426c42188410daa0ed41ed83dd0bce0e545cd831f17e63a5474b8075023e1c0c48f89211e7e2d9c280890718fa15bc5fe82630ae211341868fc8a1370a6457c87e717460d5c55f8a3f0eae426c1da83dd13ce32745cd509b8532203c40687e710121fac1ab8abf147e211484d8d3f16cd0a663f38ba30fd62cac3f48b77101a2024407835707260a6284dc5e70eae2cac18d8ba3157e28fc57c822b213e42a45cd870313da26744d289a7187631f44848f05181a099423c909aa1531b6464e89fb214f06241d8509f83d607ec853429995ba03e414c90a9168242ac46c8927067e427c0958423064142ae56e829906362afc51f8c7119820c841da8843108a179c8558d5516cd42ae2c28e9720220b441d850a987de0edc19f8c07980e249a853c6d91735428e4078add05321fa45bb87eb165603e43f38ba3101a0d5c5d7909f214542961d683b3059e0faa851c35721430f24190509f923224846788cb70b2604b484ec4790906426e02184dd16a90bae1d682cf07650a6605d80c90b0a2d9a0efc2eb03be0a6276cc3ad07620bf476c509984261b5a1e6c3cd038610ba84bc33f21020fe445c4a4fa0b2182480885df149e178a84ac1ad03a5424e20583aaa123211c4168b34a11f084c3b98771065e0ccc0c88074a11b2084845c847166942265538013002227725edc1f517b5421e01c8be5210542162fc8de0a10714dc0d28bbca1030cfc1768340a0ff11ec2c9507d817a0c8283dc44717b941e636786d10a4d41de38687fea0eb119c81c50738026005401e507186ea3e42837c02b005e1622836c4430afd41ae2368e24a0d3028404d84b91529419e43e8844a0cb03246ac906398420c82830c59120bf373c4004e1783d6385a82ec0c31115416e46e8984897f12fc21d8470a0b318242c14663887e151424e465f8cc6197c7cc4db1888636c282bc1fb04c9415605280a9124a1ad264ec7831939414e7db81fb1551413e22784b08c6318c48275051805600bc50e861d0b1118c605280a90c621ae2827c0a501521ada826c039006a164a825c8b9114200ca824c60d0cae1aca823c06112d94116221856ea087179c6e3504186f207242164107820e3f6a81fc2250dd13fce2bf8fbd887a3e6e28a84709daf40442c341079fe6041a4cac9950d25041e4138f9b175e21e40834def890612c2083c82715f22eb47b089d119823ef44138baf020e37ba3adced70eb537be4138af9175a3d844e88cc11f361de46b181eb1bde20ac7a78ba90c2e1d6a6f7cd6303d61de41cf882b10922ea4747875b8db61b5c3de8727177211ba083c82715f22eb41ba8baf1f360edc7c88b9b100227446608d63020e37bc3fb8b2b07de1d6a6f7c635076e0dd466083210176358c0f58779157e28fc79f86130bba177c2c388490a2a061c03a82cf1bde40f64158ba89bdf2afc51f8bed0f7a37ba083c82717222be45d68baf020e3d3c56e8375076e40f42d4903101760c846108f60a07b0edc1ba8d43132e2b742b58a7d147a2e445bb8d1f13a2273c6608cf11ac60c840f680bb1fda40c42de8b55077e033c4638be1207711ec2c743bf838e05f4346410786ea0edc55e8a7d147a35646ef81c913a2273c4ec89db198233c465b889f113a358c19086910856289405e850907de0fc41f9825f077e04bc4688bbd1d22041a81cc5a50afd40de0568104a06b07ac60e50338b52160a818c6130b0540be28a85e297772eec190502d88d61612815c76117c940a60a6814f031607521dfc37307820efc5f25027876a0c8280ad0150bb940963b386d4a0470b3c3a750218db6407e4fd8752a03b1c546f7501b876e3bfa80cc3b51119405e02284b4a02b06cc2f148ed916623b2809c6910a121a32808c185016a039a807c707201b08ac5eccbd90ffd402e3b78848a0133e345de4d798ede1b6a1e0c3c11af13e6e1cf8c3f1f35401e2aa847f096d40163b089eea007036c0cb50018a1622ea7ffc5130ad13ff61de81c908553fee22784b89d9f2a2c00880150026266a0cfcdf315b905562fc8ece815f067c05781549ff303bc7074ff7834a18fc5de4ff58e061b1a7f9c39f187d3fc664283209fdf004c4b24c8b80262732507cc8b141d3d6e7ad80ce9fdb02b42c84c8d8aaa1a42010c023004232340964feb89e215a27f4c46b0db93f9e4908cb702593f96235857e9fc707b45ee4fe188ca15fa761cec30b053f7e06185709fbb14e42c74fcf91723f3c5de4f9b9f363f6e4138b129fb3115445d48999082)))) (q (q (q (ReplayFast.packedGroup 6 0x24fc8848929181e2882761c00b001e003476187e900393b0e2728a271422003c006800b10ea278c86d894b0c6e38cc6c7c7e5147d21d650880f903920d644ff801f019204ac46c88d718e233045ea8cf11aaa0c8419f90810b22164c2fb85fb0a670f1484344e594220d64007800d00161fa451080f910ea21ec27280c91b1e268c4bb83210a6618d42f38921137632dc2e0812b037a1aca6c7c7e9144221d427280c9142203e41ac911f1d8643d243aca110fd2288407c8359001e003400589df079221d42db85c1143a2864299c0c90a660c8448c892119e232dc6c748758016003400789df079228441ac802b10ea179c4bb89e320b2438a4bbc0c912ee355243ac3c914221fa451080f906b200bc0158589143a03244d183210c6a24644908bd5196e0cfc09583fb037a28fc43a86b2a23f003c006800b076a0f244ef887b10893b362418ecca23b2f544c9511b83f61c3c61b511983ee2f9288bc7150db14456017802d0dfa1b62889c4510a1212c2888c801221f373c2c9510d805e00b439486dca1b700bc01586130b0d24ce44889329a5700bc01486fd21b634aa885c47b177d4146005800f001a278c2dc9050a213169c73a44e5801e003400589e30b6e414221ac43509c9441e4978340a20b255c247510382021642880c3ab0e9e0ed43ab8838a1ff003c006800b0fda43dc4c350fd8ce2177287dc00f00da1d1427e50f9809204b287bc02f005a1bf437f8d289f470fcc7d150f58bce15c2879c5070a1215ba878d0ef085605e40bb8570a1df05fc876c17b0ae143ae0fe8cf6a1d30ab43a750e7801e003400585e70bf227044f150e593be438e40f894aa1c30fec19e50df8ada0c8a86ec8011399436e2b384e0a1b31c346dfc1fb1b7e1ffa86bc1b903660eba86ac667012d434e07781bd028d43460e4842b127e32b46dc50cf987e277a866c093093d291e1e48a46a1971ad440886b0a19320844ef49a38192268c6e550c78fce28ba862c151029a06a40ea50c3904a252a860c1c91aaa337434650bf905a252a85ec81b147d42ee63b856ea173032c85bc455089a2f7285acdcb17ce3552859c5470bc542c60a390af835a07521e5c761079620e2856c5a30b051dce0fe86c48ee31dcc3b88074a147038c198509f80e201bc3c3509b876a0cd2825c5931ed738843764cfd845603e42418709008a361c4c08985120e23744978267025e10941a14c398e6213824d0c48909162efa4b0c3df07c201d214cc84310820f7c1f08c3882531f9c5d187eb16561fa45bb880d1012203c1ab8abf147e0a64221812913422b741c98af904563dac8258b9b12c22d54234877913d7210c42086d7032a33f24b0cb670886120c38486ed135626c4638896111ca15bc258858f0bce154c34289ea9ed7110c55f8a3f08722e148258b9b1ed63f9e4148ba8934304a414c87eb16561fa45bb880906ae03e422189a116ce032429985731d8725bc4bc8bd511ba0cfc211812a93432afc51f84391e9e2d0469f893d87b60f7474b80750a46210221cce670c26211442083db07ba148c03a412985321fac3f38ba30fd22ddc4068baf02522e6c21c87570dae24f456e81eb08862cac1ab83c90a660c7c5b3891908d633c44d0493d82522e6c40684390eae1b5c0f58baf0fd62cac18d87e717460d5c1c98af913f608ac1e4831f12322f5419e83ed07de2d041d983ab05b2426a2cbc1630bc510e65d7829908861fac59587e717461fa45bb8809101e0d5c21c8b55090624f41c98af904561c2437689ab136231c42cb896111ca2d9c2b784b10b1e179c2fc855313d718d43578b90927b0f242418add01f214cc5b3859712fa164a2cbc3c91936330484f8ec288731fa45bb829902522e6c2358b6708d22ebc22187eb16560c6c3f38ba3101a20244078357157e28fc1e4853315ba0e4c57c822b087202ec065893d03d627ec18f891f1232165c4838bd505720c341a0833d00ea098407783ed07de010c5a0814903060eca49ec6d70ece244e40e8ba88b2f2af453e8a3d123224845ea8cf118fa0d0419e810107ee15bc2f386010bf22f945c88bbd0ace122c35786350b1d10e61ab84388a67032421cc9770ae504a65d7829908861fac59587e717461fa45bb880d101e0d5c55e8a7d20960e4c56e83c901f204a421c8321123e24646088bd519e20d0448986c30e021b8c5aa85330b2e010c45090970a523cc429a8d1b1721244e5d783570fd61f9c3f48b770532110c8258b2b07262b7407c83c9101e2e8c0948439064224645ea9081198224f467881fd04aa2af451e875f1226165c4d0ce2916a9165e1ab87eb0fce1fa45bb82990886412c12a84a7009214ca29ac43b094914ce3f58b2b06ae1f9c3f48b770532110c825839315ba03e41e48fe7064110e60fe81f501f20f2455e8a7d147a02ec06480c5017a2d9c2c1853313d624b44d8909f21020cfc3af86bd07f222c45f2888b177a122437385350a7610e44c085968a6703e455e8a7d147a14cc84f89e9134224a436183410dc6428a855c81f17093cc631f8f30a14723946c3509f8bce20e2299c8e50eb21d7c03088b112ce222c2448597117e14cc40f84e682532ddc07c8baf079209545d1844306ae2af453e8a3d063e247c48c8921198230445ea8cf1196e24f436486c70682420419f87610ebe1c04371823107f2) (ReplayFast.packedGroup 6 0xcfc4e280ef029206f421583b51de93ea647e82369b1f0c1420e46a18016003c0069109088b11143508d8e9e5701a4007800d00161994333865b1e56025c4a58829105a27144ac8bff855a2ffa694c65b1e551a86007800d00161a84475c81b13bd1a86007800d0016430c2228a1107f6003c006800b09ca28142c585c5215a0e4c4b283590d420cf4473c22b218d1a8643d860d1082447c4938cc1063e07ec7d4450985660ec2222d123143a284434184e5140a0d64007800d0016273435085c31432239c51f8d29100627444e789db19822f5444e8f9d0d4a11141fb8ec9085a072c47488eb114a1422352c35907f2040419f444594220d648918a1d001e003400589cd09ca281435085c31a52200c4e88cc11f3a273c67889d71a1a286418d89ff13f200ac0148ffb11462ef423f858f0b2614b407780ff096212dc2278445008e09541cb81470d5a1a947f1831f076a0f2442289de9fc727fc4fc801f03ef07dc7f14ffb94220d648918a1d001e003400589cd09ca281435085c311ce28fc694880313a233047ce89cf19e2275c6868a1913fe27e400f85091142229445c847f0b1e164c29680ff0962113c22288b1110e0f140f8831e9f3b0f1c7ce45099006274463889ff001e003400f800b0a120ed41e483c513be2f9443891389a532864017802d0dfa1c2c6944509900627444eb8cc11a1a0c8418f80c313fe27e400f8509110e07b40f880471ff514264ff801f088a11ec2b784b1096a142488c8046a25327e400f833b03ba44a212ec309044200a401686fd04ba0a345044ca9900223b6654842a91cf139450286a10b8628648918a1d001e003400589cd14221a0c1ac89ff13f20fec40089d1139e276c6388bd519e2227419f90f1020244d489b88e7085610a40e58ec911d9239e50883591002273c67891370016003400789d117aa31c41fd89db113a43c419f81011036277c4ff89f9003e0ed41e288e7177a2f9489cc44f0ade179c42251378c9e444e23f858e91cf0f141da800b001a003c5088359100227444e78c6b17aa31c41fd89db113a43c419f81011036277c07f833d13ae343427289ff13f2007c7648ed3045a10b442b8823039616344e288e711d2313c5f08be5145611243859112a26b002c006800f103644ce43e89de9ff72f948798ffaa26306f40a446a186361394502858b215a0e5c007800d00161a844e6512f900643ee6e78d4c8d4309548918a1d1422162c2728a0506b227fc4fc802b0052007c005880113a2273c4ed8c7119822f54678889d225e1a840a480ef023a44ac84083410b22164c0cc83b50a6e0c8418f88bd0186077447e89a1046d1a86508800f001a002c0de8d730d4225626b9c35907de35ca350c4e5140a073c0de8a1106b201ac034800d001644c41da842b07da0fec51f887121f605bc1d986a110d60bfc04b87b105651a860178029001e003400586350d42163c23c84d90fda28642418986a1f721c4306865b10821774357886b0a8643ea898c4e5140a073c0de9123143a28441ac8069001644c4215833f067a43c421683c501fe04047649133226e44d41d6513780d2002c20e82fd076244d60b78dbb90fa36ea899c9ff13f201a4007800d003e002c43888451b76179c0b783ad081a025c29487ed1f9e08c44c35131942201a400583ed07f60eb451f816f10e236ea897ca1106b220044ed889d139e33c45ea89d717d2274466084e5140a0c6c4ff89f900d601a40158029001e003400589df07d60f2418f912b029206f4215842f1afe0fec1fb83f9147e1fb487f8987189a44b645c890f061d44ae508858b06b2003c006800b01de04740d7833f036a0fbc892c3ad12b1448e2728a05001e0034005856b0b7241444ef906f0c12438a856c02b0052002c0a6815110eb06a408e44e5942221d451391230bce002c007800d06b213944e690ad13be44944f19127144203e41e489ff13f2007c6ac89d1139e33045ea8cf120fa0c7c19f90810682077483785931b9616d48418a19225341fc4435127805e00ac2d18580a15b002c007800d14220d6427289cd10ea289c89185e7215a0ed483350ad93fe27e4015800f001a007c005906513c641bc85685b51442356450c80f913a2273c6608bd519e241f418f833f21020d042c9907f1b9607744439082a247002c006800f14220d6427289cd224628740648de0a09321f4824512587924192891c875144e003c006800b005e00ac891894b0c12161a891c875144e4486007800d0016400440f89dea00318744e04875801e003400584e5139a284418d811f07320d64014802d039235644e789d913b62f5465b889d2002277c43a833d085a0884184828912ca096c1158131145e03244f190db1382252c2f38ddf0c761fb451f487580160034007900113be13944e68a1107f628fc43a8ddf2242278c86d894b0c6e4422890c00f001a002c27289cd10ea35644e88c711aa921d6005800d001e28441fd8a3f0bce270450e887522131fbc00e5001801e003400584e5139a28446ac89db113a276444f89d11982326c0e4868306b20f241e8831f1dfe35fc1fb83f91f4e07244ff89f9003e377c41c86930a5a4002272ca1109ca0fec6c750f5879203242fc8fba9f4f439c5134ec38c7e3232272c00b001a003c76189df0792139451381c914220d647d3842b13c6)) (q (ReplayFast.packedGroup 6 0x27e402d8ff722262ef202dc56b13fe27e446485951d863a8402d4595838e108c067832080b723242b589ff001e003400f800b00b6033c19083c9078a277c5f290db0aae252c31b869080b7016c1e3909c88ff2844005800f001a11ec1fb82011442111451389cd06b220044e78bd50d4a276444f8cf109ca281418d89ff13f200ac0148255072e3de47fb8bbd08fe3b0c86985949ef30c6c12a83970016003c006849112b211ec1f6856b142208045108445144e27341ac880113b2227c4e88cc109ca28140358069005600a44648ffb01de3de40a383c703aa069c19083ad077e0fac31b90db12953fee005800f001a28444e683591002273c5ea834104563f8e3f68a2e9ef328441008a21088a0d6440089d11982002c007800d092225642728a0500d200ac01480ef01fe051c06781d5034e0c841da83ac88f728442228a27001e003400589cd06b220044ed889d139e2f542728a05063601a40158029067e03bc350847b04aa0e5c0a38cab837a07540d588a7834e4022350c3c7038e32a223dc201144228441ac8445144e20044e78bd5067e03fc19e856b0d4a276444f8cf113fe27e4007800d003e002c35083c9078a277c86d894b0c6e3de42c78be5116211fc23d8bbd045a222a350c201144228441ac8445144e20044e78bd5067e03fc19e86a513b622744eb8d0d13a2330427289ff13f20c844538428892328441008a21088a289c2728a0506b227fc4fc800f001a002c1f783b70922278c35085bf0b7a273450c8801195227444eb89cf13b6071c0e08cc11a1a2f5444e831f06420cf419f8429015a095c453c25d1d92033c46388cd1172229c023900689231244350c5b3063601ac034839f07c60edc50883ef040228842728a0506b200ac01488011952273c0de8bd522560522248c4911a3e16ce3f28a3689231f945088359076e2744660831f040228841f789cf17aa0cf40ee82210d4a3e744ed889d19e21114513856b13fe27e4014800f001a007c005802d139a17242148309057e3b2412b8fb1141218fc146858f0e46122c4c3420189ca28145088359001e00340058cab0b66273440089db113a080450a83ef076e35cc0de8ffa84032844007800d001613945028445144e08042598a1d0d42069c0b4894b0bd23f8c007800d001613945028cab0b6627342228201022212cc50e8a1106b2289c7d7831b005600a40a3839704aa20044e88cc11f3a276c44e89d9113e273c5ea89d71a1a31c42d88a190332162c19f849106791a86508835909ca28142228201022212cc50e800f001a002c65585b3139a289c40089d119823e744ed889d13b2227c4e78bd513ae343463885b1143206642c5831b005600a488483ed0372103c0d5833f067a28fc0a38397104a09544a585df0bce3ebc248c6a1078a1242884ca11075a0ed48848fe387f63f8a884c4e5140a111410084b3143a28441ac800f001a002c65585b3139a289c40089d119820c84061831f13b622744e78bd50332162c4ff801f20120cfc21481bd020a0afc3508f8d11a140265088359001e0034005842b1ae60ed48924cab89ca28141008111005200ac0a481a7035606f45088359001e003400587ef0fd228fc4e683fb104e20044ac89db075a227465548f58b521612100c4e5140a003c006800b040212cc4f142018fd223d450887ef147e0fec2228a2700d207542c584e5140a0d6418d802b0052003c006800b139a3ebc6f08801019627444eb89cf13b2276c6388d0d17aa227c44e833f067a1a8407783c50292051c10085b1072e109c50c82550d1a191c24848f58016003c00687ef147e28441fd844500d207542728a0506b200ac0149009029203bc47a833ea013002c006800f2186277c50887ef147e0fec2228a2700d207542728a0506b20c6c4ff89f9005600a400f85b3139a20044e789db18d62f5444e833f01de051c1cb910910ae191c3438645085610b41e28ec92011442650883fb06b2273c5ea833d0442276c44e85e7088a289c2c58029005a446488481c1085610b41da8309108a21243e2828ca2331e443f98a2ea21328441ac89cf17aa3b4c4e88cc107f6111451384e513fe27e400f8f4d177a030c7c690f7878a0c82863c3c51f19430e3f790bc928f0ab41d944b38b5239d2100c7fb0b16111451384e5140a28441ac831b13fe00ac014801f100227444eb89cf13b2276c6388cc11a1a2f5444f889d067e0cf421680ef038205240a385b1072e286412a84910006030c7d78573064617dc22988b111ee0802248c9ff13f2007c08288d111aa3e345f288a7128e155c7bb844f0892011c44384b3046214dc2484ffb8b16111451384e5140a28441ac89ff005600a4007800d003e002c7fd833f01de05242d985a9139a287440089d113b6330444e831f064210ac21486a1057e02b40e08f8d11a204127fdc00f001a002c47ac92f13b61fa486e46a1888a289c508835908560704214858b09ca281418d802b0052003c006800b01de05240a385b30b6216a41cb89cd1432287412a88011f5e27444e7810519822f54468831f067a23d415f81dd04ba3f4c10044458016003c0068445003a1a847f1c7ef147d1a86005800d001e23ac43e8a110d4228fc1fd84e5140a002c007800d088a00742d68359005600a43f487f3139a261c87b87ff139e276c5ea889d1046) (ReplayFast.packedGroup 6 0x25944c7842b08520c2c18681bf0392070c513824b1a561f9c4c3847b14561244272c9ff13f2007c37686e90a722ef45f284550d8611fe288856e88f700bc01687250db10806007800d001611ec49f8cad21ba284419e805b0402283223dca11067e03bc02d8a0d005600a4007800d001600b419a83b5085606f40a4898f01f2072400e8a2708f6277c1ec8a15001e00340059049217d11ee005800f001a430c00e44458be615c2125c05b141a2844100c02b001e0034005802d06660e3c473896480b7284402d8a3f07f611ec125820113ea2274655420188f613945028029005628441008a2106b2016c51f83fb04960cfc0778149037a1a948568445144e19044ff89f9001e003400f800b10ae206c4128ed31956277c4a5893f1282436c48e897f195a227c50e8d1f146e3a443468393177a25946be8f8c849711ec125820114421114513805b147e190450883fb09ca2814034802b005224b449488e5127e1644077847f029111ee1008a21088a289c02d8a3f0c8228441fd84e5140a0d644ff89f9005600a400f847b0a66347c51b85bf0b8e287450c8595124e24b44948c711982239444f893f13e243c42c891371eee431c42b80ef02022f940a38bbd037a34122caca11088a1394502847b00b628fc12583fb06b201a40158029067e03bc0a381bd03aa069c2ca89f5113a40222cac44500d211ec01584e5140a00a4508820114420d6402d8a3f07f60cfc077814703aa069c0de80ff067a1a9451385331a3e28dc2e38a19049619044ff89f9001e003400f800b104e215c4ac8ed3075a40241da893f123a25fc18f91370b1e077488545338496284402d8a3f07f611142728a0506b201a40158029139e276c5ea889d067e03bc0a3847f837a229c0ea447b840228842228a2700b628fc3208a1107f60d6418d800f001a002c23f880f139a0e5c40089cf18d62f546788857067a1e242c7847b08f21b942998a2f050a1bea23fc05b147e28441fd835904420cf449789db1a3e203c51b424b9422016c51f83fb09ca28141ac802b0052003c006800b0b2a02440da81ab028e11fc110824b067a0e4c4978ee5139911fe2ca81ab09ca2814014802b036a051c048844504022884508805b147e0fec513864106b201ac007800d001611fc18c8393050a273440089cf18d62f546788857067a163c3c486e508f21bec517447f8b2a06ac2728a05005200ac0da8149028e0664049844504022884508805b147e0fec513864106b227fc4fc800f001a007c0058533143211ec2df8393102a28744b2847f0f12215c4f889f3123a24a44bf889f1afa3e7419e91371eee089c45d4595888a080402d84e5140a01a401580290016075408e841d1b1e05240a3809505ee0c04299847b102a11fe299847f143111ee50c8a1100b628fc1fd8201088a11ea299c20114421114513805b147e190450883fb09ca28141ac831b0052003c006800b005a171c4e6839710020a344e7872318d62f54678898710ae0cf4372858e88ff284402d8a3f07f6080422284e5140a01b4253856908fe28241c9847b88f6172223fc31b04aa0e5c40b87e080b71f9402d800b001e003423f84919cea278a23fc00b001e00342488445144e2734508820114420d6440089cf17aa276c44e805b1956362c67889d1198231c44ff89f9003e3e742ca83410b22164c7bc8ff708fe3a84061856f2252113c299831e8b2b0804510800b001e00342488959088a289c4e68a1106b220044e78bd513b6227402d8cab07da362c35289d9113e33c44e88cc109ca28144ff89f900d200ac014801f01de0cec0a48fa9037a07540d38e910d1a0eb45de83b50b2a3e32655ca11088a1394502835900d200ac014833f01de32ac0a44d8b942213945028359005600a41fb8ec9210210b4077913080b728441008a21088a289c007800d001627341ac880113b2227c4e78cf117aa1394502831b00b628746c58255072e3f8c7fd83f7044e0cf27fdca1106b208045108445144e20044e88cc11afa3e744e78bd50d4a276444f8c7113fe27e400f8bbd1f623e345f2822321e60d047d4868a9fc700ac014863f1d22434c2c84d8b9422003c006800b139a0d6440089cf17aa362c1fb833d04663f8a6c5ca0914220d641008a21088a289c007800d0016273440089d11982016c50e8f9d139e2f5435289db113a3fec19f833d01fe431c6c582311fc5442620683aa9b1720044e78cf113fe27e400f8fb10c7e163c4d084851b1608da863c3c5063e427615f84289ff70804222805b0b92129c50883591442003c006800b139a200450e89cf17aa1a9467889d717d2124442689ff13f2007c7bc80ff06763ea42c787ed130e26842458083138e43fc374802f005a1cd43cb86d90e8228ac0fa88b69f5320044eb8be90b1a3f8c87f86ec9ef328441ac820114421114513880113a233047ce89cf17aa1a944ed889d19e231c44ff89f9003e0d042c885930c6e3fdc31f88e1117a055c4ab80b11d4215bc2198be3091d3a864ff801f0d0e3e341e285959afe0c7a23fc9ff003e0c8486385708163030c058405b942208045108445144e003c006800b139a0d6440089cf17aa1a9467884e5140a27fc4fc85bd143211ec1fb847f00b6000c07f83410b22164c31f84831f5222f202dc80113b622744ec889f139e33c44e88cc113fe))) (q (q (ReplayFast.packedGroup 6 0x340058689139a1bf440289d71a1a241c4e88cc118e232f404b8a2b026a28744fc801f1a0a282439a871f1432261c22986c3186e0b1c0fa8d29018603240658d8b0a16144422484b917c222840234d8b93fe27e400f8be51abe228c695cbe1008e11f425a4d2998e215ca682c6fd012e28ac007800d001607ec51789bb0e3a261c7fa84551957113404b8a2b03f627fc4fc801f064635f40648fc8945f025c51581fb186d256e2f3895b0d85281601580290c8235547e6868d21a6281209ac689026923a630e88e8826b003c005800d026a28bc4ef4a338fe228fa09ad001001e002c00689cd026a263c017802b144e28045108a2f13be436c4a586370d7f1afc6ef4a2f80b628463f890bc94031fdc02d413580b604d44fac7f5145d27ce7c8896493a718dc2c84135801a002c007856b00d200ac014813502a2053483781a903aa4144474c60921c904d604b8a2b1b26273c6788595005600a42dc85bd0b52286451084831d1a088409a820091cf0f240e5413580b601a409a81d503560d52391c5f90add16562ca8a370d131fac02d45b38e1a1ff22cac357005600b41b884b38666283223dc5dd05cb153c3a6425d83a61ada04bc00f001a002c017802d0db61c8c04b424b903a277a100ce230b25049617681248397077418f412585ca10a204bc7790395016e500802b001e0034005802d00b6283404b8a2b066a0494504910d13a61d9c0e5c5b313bd0496007800b001a04944c38097145611ec5088595139a092c88a900c824b025c515802f005a445a04bc00f001a002c2ca89cd08f62844125805b141a00a40168801139e276c5ea889d11ce10a42158309024a26ec4f98a21012e1cd40e5829304420e341004097849611ec007800d001616544e680971002276c44e88e7085604944dd89f31442273c5ea88e90852097416189d9113e33c44e88c7113fe27e400f89650d120c2c50e84b313ea28142e18a27038228cc45e88b10c7e142c288868a9467003c006800b0b2a2734508824b1002274463889cf17aa33c423d89db113a239c215825d08520b0c09289bb11d227cc510896506161a2450e84b313ea1c344eb890700b627e400f88a5119600cc06685730d8211341328223111527d623d8a11049627fc4fc801f01f206fc6e583430b2614dc11188b91eb23f3a4f9c097001e003400585b10b56263c0e48a2691d311ec508800f001a002c04b824b067e03c407f8a050b620072259c00f001a002c2ca89cd049620044ed889d13a231c423d90f084bb003c005800d024a26ec125847b0b2a273440089db113a239c214830913a232f4259822104ba072c4b282570d891a262ca809700b62834015802d0b7a37ea0e5c029005a1cd414641258496003c006800b0b2a273440089d1197a1c2c09286891b6a072a344c00f001a002c2ca89cd11ce0494385824b08f620044ed889d0852274465e82bf0d89072e125847b001e00340058595139a20044ed889d11ce10a409284b305ca1c2c21589d71a1a274465e89ff003e23a40bc8be51222072c1878a1d04ae3eaa092c00f001a002c2ca89cd049611ec5088801139e2f5419e89ff024a144400f824b08f6003c006800b0b2a273440089db113a239c21482c3085605e45f2896b12221c2c4eb8d0d05ca072c1878a1d04b6114c25c84b50d12156e295855a824b092c23d8a11001e00340058595139a20044ed889d11ce10a4161870b0856273c5ea89d71a1a016c506802b005a12cc47484510a1612e412d8a0906660e344c78125067d23a6007800d001616544e688e709661c2c125847b1002276c44e842b0852275c68689f30396278a259ca11001e00340058595139a092c40089cf17aa11ec19e41cb93fe007c2598be5122200ac016805b141a0ccc2ca809705ca0c3c12a839b0b72072c0e08a268967025c0e381c3144e16e450241cb805600b402d8a0d066616544ff89f9003e357c5f288b911d22444187825504b60e6c08f84b30396401c51049f3801e00340058595139a092c71a494198e23032473c05b141a00ac016909a914f07246ef88158d2614b42ac447b80b62834015802d2136002c006800f00b6283450883ef12b214cc4ef83fb147e0fb403485b30f36205443b847b10d634a45ff4815801e002c0068a1107f628fc3f6898700b628341f789590a66277c2d9872314561cec3f78a210b2a273487f8d1513b2227c4e78cf113ae2fa44e88c9b07f20fdc4ff89f9003e289c7d3883907961d7c62688b9010625a46af89c7038e1e5c34986e70906156223dc87708f621aa391c02f005a3e5a2d9c81d1465165604b802b005a016c506880f066514ce015802d09230f6419a4201931e03e41a1409780b6283450880690056003c006806d001600b410083ed07de0fec4ac8a3f09220cd41ec89df1cea18cc7d38097142208041fd8a3f049627a465688010b65025e1da800f001a002c41c881d103e1d5c4e2894b0f3614cc338866f012e2ffc15685db0ea114ce88083a70bbd1246508820107f628fc43b800f001a002c1008a1107de25641fd8a3f07da016c506802b005a0cd41ec89df1e5621ac40e879b13890806125820088f7199486a424b80b628341ab867a8403016c506802b001e0034005802d0402249c4958929125e32f46388be9127e276c4008a3706660cd41c78391076a) (ReplayFast.packedGroup 6 0x2c474402b94022884007800d0016259404b8a2b005e00a40348a27005615ac05f8689139a364c4e889d7139e276465e8d0d19e2227c196898f0b9a072451789bb0246163c7548690824728045108069144e016c3208a3280571a24005800f001a278c0348a27140228844b2806b0b2a025c515805b139a364c4e789d913b633c444f889d0246252c86d89df00560e0c4cd81fb005b0f24647402b801e003400589cd12ca01ac2ca805b067227fc4fc802b005a263c1ce81c921ce1a4c19a8ddf104214b41da86410c862894215830b126a1012091c00f001a002c4e68a27005e00ac31b8d4d137639d42de86bf131d01a6007800d001609744a580692242278a034c0971456003c006800b12ca1c0c035859500b602fc03489a5134e304463e892313ae201451b83850716266c4c781fb0192355419285e7223d02fe04b8a2b0e0601ac2ca805b001e00340058903120e275c4028a37070a0e2c4cd898f019227ca034c09714562804510800f001a002c4b2870300d6165402d832d131e01a40fd81ef141a0e144e68d9313a2275c4e789d913b631c45f48cf1196e227462684e502463a3437480bf088a277c2998448817f025c515870313fe27e400f80bf13420c2c1788267024e10b2091c097145607bc0fc89ff13f2007c1148259177a22e44ae80c71fa217c45f24069801e002c006832d012e28ac50089650e061b7c0358c371376048c51b85c10ace01a2091c0971456003c006800b12ca3fd422684550e061b143ab832d131e2804510859513fe27e400f8d9313a2275c4e78c7117d233c462684e50a0a1ba418681231f6a15c45de85f517c914165008a21012e28ac6c989cf19e21394007800d0016259438189d717d231344e88c7113fe27e400f8f83017e03cc2b884451a52179c33d89de89cb03dc2724123818e09941318123147e13963268590865b025c515800f001a002c4b2870300d6165402d838b070627344cd8d9321b207ec4e88ff5186e3304504425d812e28ac007800d00162594381806b0b2a016c4e08a1d04ba0e2c1c189cd1336364c86c81fb13a2275c65e8cc1120e285212eca011442025c51585d10d06003c006800b12ca1c0c035859500b6263c12e8385139a364c4e889d7139e32f463889071a1a2fa46788c4d0a0a1cfc374878909ca03dc498832d03de1b1413282630eae048c1848a3f0ae2180c50291330fbd24c6655805a89cb025c5158595001e003400589650e0601ac02d825d070a27346c989d7120e1a0c2e8898f0e7e0c345008a2117d21ba428289cf19e231344ed889d13b232dc4e88c71197a16444988c7f03861394655c79314650c3618681f904c531fe5008a21012e28ac007800d00162594381859513fe27e400f812b025e031c05f8a3f085a098c17881ef134128fe04b8a2b13fe27e400f830d0616097c7ec86c69263016c3288a328e7f14145008a21012e28ac007800d001625943818d9313ae2fa44e78cf1189a276c44e89d9196e241c4e88c71197a16541148225065a164439f81bf034a04bc12d842c8e7f08a4112832d012e28ac38189ff13f2007c5de89a1126202fc2b8857312ba04ac22a82590386181481586c4865b27fc4fc801f065914165008a21012e28ac007800d001625943818d9313ae2fa44e78cf1189a274465e89d90b2a27fc4fc801f0b263a3437380f701e608a47c18bbd089a22fc48686c30a0a1cfc273495d812e28ac2b9844d0e0627fc4fc801f025a04c407b80f303863e0c132826703f20c2c272425d801e002c006898f140228844b2806b0b2a025c515899b073a03244f9895d145e26ec2e0825c945f1c0c2418453202d09762ca800f001a002c4b2899b131e03244f9895d00d60e745008a21012e28ac3818a2e80d301a40178029001e138426c8813094a3c44049825c945f00bc0148a051871270630489c0942b3fd45178a098a1e32aa4f9c097145607ec63f467b97d628fa224c82d14290cb607b80f3134104d62d28e7480db154c26d406b80d601a4036867b07c604d2036c06d026b0034005800f005a00ac196899b08921a244e68097145604d450e859500b600bc01487f10fee1fd44008a3f1442261c4e889d7139e1bfc6388d0d19e227cc5138a05141226ec26d84e108f2129478885c30b1e15144c7864b1aaa3b2c4a54a09812e28ac09a8a1d0b2a003c006800b0d12273440089d1197a016c3fa89870dfe1fdc5108449005200b4517848314123a346f7c221051d281604b8a2b0aa6159c50c84531bdd27ce09a8a1d0b2a003c006800b0d12273440089d9113e273c67889d118e2016c3fb8a210fea261c3f88a3f005a00ac196899b089200bc014881b0c8228144ef858f1a9a179c23c89bb108a21243e584da80db1124007800d00161a244e6859500b601ac034802f005200b41da87f10fee1fd433d8801147e28844c3899b07d627444e789d918e233c444f89f30f121e2c4e287690e9e1d341d182ad00da21f451386411f9a163c6a680ef08f226ec1aa84db049a1f5c149406d801a002c007867b1336112409a8a1d00da21043ec85e70a7a281427d860d144d27ce04b8a2b0b2a003c006800b0d12273440089d717d21bfc2248029005a1ba4110828f13e5362e30688409a53192c2c844b3839204aa224c02b005a11242594d05906638f2224c595001e)) (q (ReplayFast.packedGroup 6 0x33e47594bb1912a2abc38e8895176225ec67c8aaf0b1602a4051806709be138423c843b08ea314c71fcf6d100133e605480a50c6a19043588aa698a7029c05280a3010e0214044835717a22a0c0a7815101660474071894904923b3c1488375150d2ec644a8aaf01520294051871718a6137c2708a9b08f2110c5d8897d11ca31c44ec8573100202ec1ab8bd11c7d2ec644a8aaf01520294051858f0b2618d432080ef154e1ac42f3856f18e22744400897186ae053c5e88a82912b02a40518bb119f2273c678889512e22a5c2c784790e4e137a4b8ccf11a9922564b8889499f3162c3fe86df0152028c04486fd0e0a3a9454b4bb18c822a9c04280870112192c55180a50c6a02a46ec86b0912b3aa4553864115563aa45538d93139e33c44e88c71197a162c4268089010a19fc37f8bb11506225483686c71dba1b7c2c581fb150e33e42418a970e6a3112754cea90c612ec65558d93139e33c44e88c71109a162c0428089154e19fc44a858320da047c6c989d1197a1bfc043808501121b0c3ab88251546375c03280671092177c5d883d920212256043808501122a6c2c7889508860f9c2b785e91e3f17745514f01904a2a8a772c6411bbd3b765458ecb81c6160a754c87d1bad3a9626f853509c13a861ec83aa9d3f273c5ea834101fe03e419e81a113ae2fa448386e909063b4c4d088b903de22847e24e9790a6194a74acbb91f351d8e40e8c9b18e217e42b78fdf01961d8c41c4e89855e1d4a6fdc333065e06446fd4e75865e38d61ea83d700e9388e199832f0dae1b640c885231bf70b7403a4db5912627225fbc74505b62fdc5024d8d855a1ecc3a74d61875a0ecc0ca82cf00e9352e61d86e69a870e3c1c8804e9a7f19b40b385de9a6f14940ca80749a0b33743118a0913e6340e1ed884299bb211442083dd13e5336649883e1108932ae2b385b50d5d32763af8db498ff2a3c0098011002a278263dcb3f1d062ca24dfccc1193631c41b883c907123f7c40e8c8f1a0a3e743b1c2c7065a143c03089bf0ec530d685985de97f3032c7bf8cdd0ae12fce5418013002a00444c74bed86b20cf25edc19101cd0a666018b6e81db1334697400f83fa003a004c4431002276444f8cb7139e33c44eb8be9120e274465e858b0392047c2b586830ff6290405480a30132021c04289fd0112161c2bf80bb0b9e04ac09884a701ee03cc0048aa30c6e163c7488ddf17a611e428685ef08ae136c4a689510dfa254c455848f00d60122004c1c91002276465b84430b0e02ec09580f30b161fec08f86830afe173c25380ed139e33c42b58a41010a27f404482990cfe2afc2ef85dd0c8202d427c8ddf17a62524286845703b6002214cc443039220044ec8cb705312f4e219858e8533161c05d812b01f237aa005c00b053110e60058438927b002c49e49618016258232fc00b0cbd2f1e005907294b7002c64e477180161dc251fc00b1d3d28de005908e93d7002c4f5441980161062519c00b1fad28be0058f989457002c7934a2780163c82510c00b1e6d0236005808c943b002c7804a1980163c7a50ac00b14b5022e005808a807b002c01e408f8016023a01fc00b007d010600580409423002c74b4a0d80163362504c00b1d2928160058ea49403002c76e49ff80163a224fcc00b1a7d27d60058d3693e7002c5e949c180162fca42cc00b10b125760058c3480eb002c03a493580162fb2498c00b178d23f60058bf880d303240e4806902623f0c451804891d302a40528d4a91cf148c238473f8b7a039a35fc4430d851a262de81488cf7145427d464d86fa43422f8cd43127d16560c3816c8a6720b44ac4505859a0ac2272c18902dd11261af8c40888b0cc419a838f04310f3e32883ff10ad0e2e320868a87130f2441c432d88aa11345ed41c3801600fc02086fd0dfe070a12ec1d30d69070e4c381278f321bea035c09700d602fc09341358b2614dc2c8406b8d8a27bc03541279f062ef413182c317c902fe1148fb50dd1025e0fc806b83de2f7202dc1f5064500ae07c812a8053340c2b9400d8192003200fc7af21d1003e1e78c8e8017016c00589f4801b114c63d911a8017002c007800d003e280400e401f812e28ac2ca800d0016003c02d806b00560e044cd8389139a364c4e88cc1070e263c0148a1d019201a44ed889d13b232dc4e78cf113ae2fa463886ff04aa27fc4fc801f189a15cc22a8453089a0c8c0fa80bf078e43c46c681c320fa10bc07b888705ce2ef205fc9ff13f2007c6af8be517c2228c07990f880d30f140fe83248053025c515800f001a002c02d806b00560e244e68d93139e33c40348a27017e252c0148a1914022884091c483005f18dc2c74029801e00340058029026a0072014c00b001e003405f894b00d6016c0158387131e01a451381c9012e28ac1c489cd1b26276444f89cf19e200bc01486370b1e1a4423c85531ac102fe007800d0016016c86d8a1113bd01a604b8a2b001e0034005805b00d600ac1c489cd1b26273c67889d717d2274466086ff0702266c1c3898f04aa165419c89ff13f2007c034912720de28842da8a1909063a3437382ef017e252c86d89df079241f40e5823511f623fc443907f189a35340d18082817f0034005800f1336016c19c89ff13f219246a6864d117a400447e89df11ce08d2034c00f001a) (ReplayFast.packedGroup 6 0x2adc83b89cf18d623a260dc36107f61c0c60d491b9bae246c6fb4d7b90f2392a696cd2d155e375c3c48df7156e2a3c4618a8706c21c346eb86bb052a021c04280891af63b3c0fd90d9203211226bdc82710462a4c55983d917f534b65478dd711862a1c1b083fb0456392c43c8c91156d230e05480a711861e246968ab70e6637643f04d6585260a440f1821c9a5b230c3c48a8f02f22a9c42687fb06ca20044e78bd519e234b432088230b1e438455986e5184e1c7c5574d2d951e230c3c483651002273c5ea89d119822a7c3f98aaf0f162acc6eb8085010e0224547882515460fec426841d0ed21d343a784f918ba209c19f8a9301de0abc65289491d9e02e476283ac98bb02140318c5d002e0abc0b64c5d810e01944a4816b0561127e21f849e984f05e405480a70fc21f743b4888091872a3c4618ab706ca3174474ca8f06ca0fec043884d010a107435d80891036215c4118827104a2aec31a8ab315262a8c14a87690bba177c27c816b12920abc750874f07563b3c3cc83b5155e1bfc3ff844913ae07ac5f48d6503d1230e61388231566206c55d88791ea122be05d832101c62a2a444c889061d05e669681788c6322bc6af417982f22aec05480a50c621ad4461865b1c05230e042808701122a8c0bc8e1e8c6318c454d86091b5118c60bc8abb0c62380a330c0a50146018c0a8814f016603aa318c8771b92230c31885c5156e170c54b88e90dfa198455787151fa62aaa330cdc9118618c42e18a9702f22aec3308d7a9b9305e455d80a9014a179c78f86b49af7029c05487df0eae350472c8aaa92e30dec4014661918618c42e18a970cc2120c47486fd0b8a2adc05480a501461e2471586e70c6a26ac4d88be90d6a31c447289d70bce164c401857101de0d5c05d814691d305e455d80a9014e35ec3f048c39506230c4748db9156d23a66e48abf1a5a05e455d8087010a022461388e91e6d230e69680a9014a379c31a86b5184e372455f8da90fe22a3c4b88a83139e33c42e88bd50d062adc1b588c29bcf273c6788dc9157e37b44b84dc982f2375a4c8c36301920f2460386ca8ca7224c4c8865281ef03dc32885909b7b14ec7ee48c39482026407c8dcb2102303c09a81a511863a5a4b8cd2d12e1353e2f9856e9a5b05e455d881b1a9d25c60bc8971157525ee54387fd04261bf414949718cc2380a0bcc87d02f122560f586c48d970fec60745ad89f217720bccfd70152029405186310d6a18d47ec8757112a2adc0bc835706fa2a0c2d685c30b722a7c54b8a9b0ef21da455580d11e12114c38581470d9603bc6e4899c82f3225455b8fd90eae18c44bd8aab02f22a7c2d185ab15362a5c229870b1006274465e8d2c82f33f5c4b88845157e05e45458c5987b2395a0bcc895156e2aac7ec87570c6231640bc8a9b0b6a2a5c385880313a232f47d54179912a2adc4008895156e02a40528fd70d6a18d43188cf10b2221141da8fd90eae274465e817908a61c2c696c6cb0ed203420bcc9d9196e27446608c71148202644fe8a970b862a0c07980c91aaa15cc192805b089a0cb40fd888702f2228c024813092e31fb44b8497b8ef23f624b8cfd91a5a225455b8aaf1bce19847eb80a9014a1ad431a863112e216e42da8a83152e0df48974971955e19847eb8895156e3f643ab80a9014a1ad431a8631153625ec2e18a971a9a25c46a8497b912a2adc6f38fd90eae18c4541837d1006274465e86c51a6a034244acfd90eae02a40528fd70d6a18d431885c1152e36f444a8aaf1c6e2aac380897a9b7b3f643b48dbc9fb321047ebc60d1b513f465ea8c0e9f930ddc8324fc5815625227e1c75717d53ed65f58abe9f571da406886c49f5303540a34fa7858610a27cdc7fd1f33308c3634f97a07212926aec7691ab93e463098da89ef305ac1d84f6d88a62a5a6bbc0a501460d5c0a3810b1aed3d6687d87fc9e6f207c5514f2b82ee3c9e82385589e4325ac2ac4f1f810e021404485f90be62a9c32d8aa29dbb18d431b8f1e9c931d6466b4e0b876a0c926ecc8791bad37460b585e299f3094c1464cd78bf23502629c0a9014e1d5c3ac8e0a97a31e6c559497b8b6e17043308a9b152e120c229858f0d8625c665e897c912b1e846fb4661953e198482a4067912a2abc4b8871500cd090e05280a30706053a033c9710dfa090c5d88a97112a2aac4bd87fd13a232f4638806701de114c2b98cd701762a2c40d8827186e2aec54981eb092125c65d88a97112a2abc12180ef12e220044e88c71197a2f44555897b0e16314c033ca9b1556021c042808900ce209440d882710462a8c55d8a93156615fc22184710d8610f43ab85e30ea60e9c4244c5381de0294051845318a52f465e88dd6983b110c36a4bd18ef22254557824301de25c440089d1198231c4043808501121b5436b844303d62f447678cd7153630740438085011240c47804cd7814a028c2b980bb019239225e8c6d70daa110c07780a5014608345e88a9b18a715cc05d8149150603e43fa8a8e97a311944a480dd206236a24b8c0a5014625c2121cbb1152e2254557858b014e0294051808518a633e43fe88010e220d5c5e88a8715060a440a8814f0486335a67cc087010a02246e8864b0c8233e45518dd9154d3aa60a8814f19af02cc08e497599ae25d2629c895155e1c5437e889512f6))))) (q (q (q (ReplayFast.packedGroup 6 0x32f412c87bd0f8a002454180a70146021c14a8a8f1b920d9455786c5114e07ac543838d051220741298ab307a30abc3a7425984b203dc55f80a9014e1d5c3ac8bd10fb9096607b8abf1bd62adc12187fd13a2330464d8cbd00122a0c0bc8aa706ca096441c85e70bf21b0c54d8443115e161a12cc0f7157e2adc1b282430ffa27441e48a8b04b2250c5434259997a090c0048a83014e028c1c688950525090e55b80f7157e1bfc48740d1956e03dc55f80d10dfa3a1c66b40d1956e034455d824304b22a1c1bd83d11009250e453890f8fda2aba453c22b1d1a1af611589d717d21ba429c80f7157e290404c89fd1d3e35d21e8c0f7157e273c5ea89d717d20964543837b14820264043808513fa022440f8aa3052a2a3c3f68aaf04561ba4746833d0f1214e41f6886b1d3e356a12cc25906ca0a545474259900a27444e78cbd17aa0024541838d02f22a9c12c80a7014a028c36281eb0512088414a8a8f068203bc0a380bb01c6421454d429581ee36ba121c179154e2aec12c80091506290404c8087010a27f40448ecf06e20f246df8a870ffa27444e78cbd193633045ea8cf10d8a0e240f581fd0bce17e42fe85ff1abe018444886c306422a6c4a888cd088602ec0678581000a02b42d48457153e04d42c9909709062a3c5578387185903460688ab6822731c42b740d182262abc07b8abf18861c7454b80a701521e843ef87570e3e2a1c69a86bb052a25c44e88cbd0d8635443628443153603442bf41138dbe03dc55f8d350d760a540048a830152028c3fe89d113ae273c65e8be919e20f4454b88410eae1b0c362844301a2136427084791d2e1cd43768a8713da08ac5458a8f0226090a1e8c0f7157e34d43fe89d1197a1aec14a88410eae1b0c6a884431bae2a6a12cc0f718a62afa004c0091822275c6e48aaf1a922adc37f89428013372455780f7157e05e455388a715760f4435e8873156e1bfc3fe837d13b622740048a931ffa0fbc6f5400984b203dc55f88a707a2372455786bd10e62adc37f8179154e3e6c1be862f001235d235ecabb01ee2afc6298f5d19ad0f460f58dc9155e047c07b8abf02f22a9c520809903921fbc3f887e5153e2a3c55b836301f21bfc3fe89cf13b2276c6788cb7113a04ac6bf80bb07a22a2c199833507360ed412a8ca9085e396417383f9121e22e42458f3087a305e455388a7157603dc55f87ef0fca37245578ab70dfe1ff44e88c9b0fe22a3c1b18a9f04b20f441c486c30bce00221e8c0f7157e229c55d8c5310e62adc0bc8aa70d7a1ff44ed889d13a233041be875f0ec2072404c89fd03f60f241e88e529cb310ac21782e7061d394e215842f17ca0b9c488830e9b2f022404380851d9e02ec85048a784b2372455780f7157e1aec14a8d3510de21043ab88a7152e1c0436184431bad229e07b8abf10de1aec14a88410eae34d455788a701a216ec55b86ff0d89229e45380f7157e21bc35d829510821d5c55780a901461f942708c45156e110c72986c2914f1aec14a80f7157e34d472c886f10821d5c05480a301121bf436286c301a2110c7cb84d884b31aec453829502f22a9c54d80f7157e229c6e48aaf1a922adc1be86ff1006276465b89d717d234d45598dab0152028c72e8a971d661b1436180d10886113427084d90e6a11e454386ed13de07bc12c8d9719bd3ace07b8fc3157d397654d80f7157e229c6a48ab71f8635426a4c0f71cb9229e54d80f7157e2aec453887318a6335c37e87311eda1b0a66bc0f7157e1aec05480a70fc21e6c6a448a7953605e455385f91b922abc04c89fd156e364c4e889d918e2227c66b87610ebe3acc5f2896b181a229a759c37d018e378266bc179154e37245578d9313b2227c4e88c9b18e21bfc2fc809913fa335c36286c3107211541628571018e2f944b588a69d2f11e40bc8aa7010e02140448a9f094a163c21f8edc9cb311746ebc57f1e12161a6e4c0f71cc1309e6bf86c49203077436248c38682240413240f791861fac07b491b987214d426f40f782f22a9c55b891b155e1bfc3fe89d9113e273c67889d7120e21346e487890f162acc61387930f22290404c8dd7153e19040338e591d661a4474b811f0b9e129c2ac896901ee22e274bc179154e375c54f8641156e246c55786ff0ffa276444f8dc90f221e4c42687890f162acc61389d7120e273c67880671cb23acc348868d013227f4541858f1a9a1b9454b85590b7a1cd44b58a9b150e3a5c7c64eb38dfe05e45538a41013227f40e381c11172357c2c786e509062a5c39a8a871d2f0dec1864e598dfe1ff44ec889f139e33c40bc8aa720260724541858f09062a5c2de8a9b0bee395e22a8e3c9c970b0c164842e9c3f144428586929bef0b041874ded884a098a6ecc1fb1f3532363228c8c9b93230c6e48dd9156e1bfc3fa8aae9b93230c0bc8aa7109a1aec5208099010e02144fe80891b920fb41fa83ff07fa2a4c6ec8ab70ffa27444e78cc119e237b42c586411d66206c33f88251576208c55182950b1e2acc2ef85dd02d613e44a48c5d03b61fd41d58ea1155e0ed476789a106e202b41904ded9a5a230a6f3c36f21e937266e48ab71bb31fac4614dd78fee230a6e4c8c302f22a9c3fe89cf18d6215c3208d2d8fee2a7a48dc7f5118523a60f1821891872a3c4618a8706c234b460d8aaf1236) (q (ReplayFast.packedGroup 6 0x2a9c0338a9701520294051858b100227444e78c7119e21fc455f8bb10c823f342e6858f01de0e0c23c84db1b62051a457c009155605e455380630bf21d5c60e856e910700244998aaa90e70f24330c359063d019e3308ab70d7a25ec43980668cc3198454f87ef00cf019c702466180ce2aec70186bd00122aac05480a70cc21ff44eb8be91b8a1f7438a8aaf09061bb433087fd13ae2fa40048aab014e1af40548dc50fba1ca4543871511062aba330c6bd0152029c37e87051a621f72033c6bd0cc2110c0048aab1c6e2adc0338abf17d627942f38f911c7a2a6a033c009155638dc35e84a700ce22bc62c8848915f2adc0bc89251f22162c4fe406780122aac71b8ab712ea1ff44e78bd5010e02140448ecf06e2019c3948715150e2abc4578a9f0fee2a3c1fd822b17d9019e0048aab1c6e2adc4ba86bd0dae07ac5228009155638dc55b837112ea1ff44e88cc102f21af433084a70b16019c2e485771517371c18f4a45953e24943fb8849151e0ed4224497580122aac71b8ab70e0a25d455749fd8b92019a4d9c1c11b1125ee0048aab0152029c63a49338d7a1b5a016c3710059243e4fd83aa8cc3198444ac00915561af436a466180122aac3308725156d19860048aab0e2a1982100c00915561d5c3b782008cc3198454f8aaf09061bf40048aab0e522a1c44a8a8f06d220141158e8a912b002455587290cc22a7c55786fd112a36bc457c179154e1904897489586f62a1a330c00915561c943948ab7150e19841b48d6c8cc319846b64721802e039a375d0350b0d1af60048aab0eae1de4100466180122aac3928ab70dfa1c545578803139e2f543948a870456438444a42019576018e330806313d232b472f8e0680c719840bc8aa70402018c54d85f9103620e455f8d53076a05e455385f900122aac4008de113ae273c05d890717aa0cd40f58213150e1fb43f88aaf151e08ac383826308420cf2330c179154e08040318a9b0bf2002455583570cc220e41da832f04262a1c1bd83611baa2ada330c35700122aac05380a313d232b43308ab706f625ea330c0f7150e09661b08dd48403018c54d8179154e17e405280a3010e02140448ecf04b20d5c35e836d06b20e241b78a87151e27a45418d830e4225cc4bf86610b8e15c45578a970176120c10046bd8112021c0428ecf06e22ada12cc2590112021c0428ecf02f22a9c0318a9b0bf220041e9c9d119360e22031c06304b3397c55b40f780122aac39680a701460f4a031c087010a02244878ecf00c62a0c6ac837713a233046cb8085010e02240bc80631506243c767800915561bac3fd85870d7a160a031c0091556018c12c80f7040e252406b8d77126503de0448087010a243c76780f7155e09640048aab014e028c4fe89b300122aac1ab81411c861ffc1e489d1198222ba4fec9fd06ae24ce6a28089010e02144878ecf02f22a9c07b8aaf00122aac49983890b0e160c221846b0b522a5c4008a9f0e0a275c4e784831a1a33c4520c4b10d0a35324fec25900122aac05380a313671ca4149490f84b200245558213121e25c60718943871a0cca487c0091556096410980f7155e2a0c4878e430ffa273c67889710db21cbc4a1497180122aac48780f7155e390c54187fd139e33c42358943952e206c55f87f10fde2a3c7148a9e921f05e40048aab0ff6243c35ec46b0d7a173a487c0091556250c12c406384b20024555806300321194487858b124a15fc2c385a901ce250e10987290db1243e0048aab08ca1fec12c8179121e15fc2c389430426038c36c872f0b9d250e0048aab08ca243c2c3857f153e006407b8aaf04b2018c07385bd02822a5c38284830ffa275c5f4872901ee2abc12c80a70146396c148490f80122aac23280f704b2243c39786d9188a16f45418e410dd724cc37589e89267179c1c4490f9b5203dc0048aab0112128c5228dc28dd732b46ac43d384261baa12cca8704b20f4c07b8aae87a7002455587070e122adc6ff8a9684b32a1c72f8ab701ee2abc12c8a8f06d21ffc4eb8be907a636ca44ac7ef157d0f4e12c8a8f06d21ffc4e78bd504560f4c54f86bd8fde380a1e9c47900122aac05480a309062a5c23584d90b7a2a0c14ac0f9068109663f88e0281ef206c73040d1a20e26ca004c0f7157e1f9407b8abf01a221bc004424383ca086204cc3d91091019649983d28013090c55b800906f62a1c44a8d12801300245418ab700ca034455d82590f7a02643ac8ab30f8a1d3c7318243010e0214044880513a2275c6388be9112a2a1c40f8821052a2a8c549871d09f20abc5578c5d1292035405c810b151e1af46d948a78b7a160a44acc711576096439a82948c5f038c2c3429581ee2afc55d80990eb22acc35d80d104b21ef473187c51d2a2a5c0328009150620cc4108c0d15262a6c071862f0b0d01960688abb04b21ef407b8abf01321d6455987c50e9e398c1218ab7010e0214032806301123b3c1f58371079220144e889cf19822f5440f882106422a8c54984f9055e31744a48ccb151e0eb41f6833f0176385204cc0d1156e090c3fe89d1193620845498cc104b21ef43e2800902f22a9c04c8087010a27f404482951d9e0dc41e4800f0712207440f85f90bfa17fc559832115462244731874f119a13e41578fc5019d0a560688ab704861ff44e888211526) (ReplayFast.packedGroup 6 0xcbc6ed83349a0b21f46824e6785923e9a730c2c52139397e0b7807503620f6c15183aa9cbb1e743cf80109cb7035c4534e559ca62bbc3838b929ca71bfc3868af09a6f2e643868af68013002469b4d438012350a6b0c0091ac137ee0048dfa9c87002473a4d058012341266ec00919b9388e0048e22801700240054439801210e249ec0091279258600489608cbf002432f4a5b8012296a3b8c0090ee128fe0048a3e946f002451b49eb801227aa20cc009083128ce0048a329c8300247334a2b801228aa513c009144d28860048a209433002450c40138012004a008c009002100560048014942300245084a0d80122832504c009141128160048a04940300245004bcf80122f3a4fcc00913f127d600489f493e700244f949c18012270242cc00910b12576004895c809f0024027404b8012012a612c009184901d60048074926b002449a4931801224c247ec00911f913961d883ab0362139271bc31f06461b1c0bd850f116138d637f81fd0d8a0b2418f4e298012019c00880150026010437d4e158dfe1b0a703c7690ea1381600486150c2201d2701c18d214536c60718db09bff00244b088431bd70b6c19a4c8b801200546454dd7801219bc3388e6c9bab14145f24dc98012084c84c86d90a4637ea6e2cc3b19c5370e0048e349b63428c1998daf85b206541f44da98d160efc7934d97801224c43a74d89801201d44e084ed0bb9360e00480151fdd269e0dc8ede92130d6c115870303f61b1c4ce89a717aa2424491833d04c6108418f461b8012186c30f80749afb18442f14d7b87f6215a6bbc9df1036272a6bac6411c6535be6b690ab175d35b640d8825170520fe3b4883e980b1d4c3a682ff056120fe004883f10860f6466c8d311e822d044b085171809354e0048013002200544ac483f801233646988ef512c220fc28b8d529ab721943a64d538e9a1e6c7a74d4987de35161b28e2e9a6b0bf41584d318012185c30c8961147d33660048cd9108134b60c983309a2700243bc8ea713d533f6004846b1fca1b5436c8a6f0a4a0b6c03a4ce384561c243764cd78a8a10fc27d4cc7803613d41594cc5801213c403a860f02ba177a549c1af152531760dc8c5c98eb1c2c22984b098bb06c42ef4c5982c60ec24d0c7351341314e115823103fd311663386e898870c4c3ef4c2d836a02e248dc91b00120a0c0274c0787263b9a5fbc53d1ffd2f463ed8bc785960c625d8c23d051d2b8616c83aa957f002427c84f102c605ac03a8bf701192aee3c58c1a956f114c6714ab38a2e13f2557c6370d152aae1ac8d98954f2cdc0fd8ae294bb29745704a9f836a105254dc5e50bba06240b64a9780de18ca549c0b702d92a3e57d8ac315fa2a2e1b183ef1ff92a1e0048011178d2a0e5af8b0b1712379c56a415582aa2d6c2f98b78948b0f9c2f285dd0312148431944b381920dbc2594a2f83220faa4fecc07181d27960048013002a00444ef49a389ba137c28d847493430134148497b8606019e00480668ec70c743b1497586f63c5a365c3630d951dce3ae87728c5b00240c280748c5318a4038862c8ec7008c3b14097804a025a196c025065925261b08cfc926700e44d0475b8ece1d6a492c0371f0522561ba90d891070d744d146eb945a3e2235ec37d198914c61b690a88a0b0db46be449f8ef641aa21bc70313dd096621b853082f3153c78d41298e06401207bc039210502a63f28128814f0bec7df40a58a8a127a051c1e50a0902260048013002200544c3408781ae02e2042c009198d019e0098a2e80c717e4680400980ce2a5c0048aab0e4e0224043808501463b3c052806306e21fac55b406380c62aec0048aab1caa029c44180631576002455586bd0daa110c40089d118e233046d380f6814b018c55d8089010e02140518ecf00122aac5478359014a2adc40089d118e233040548a9b112a110c2b785e7126603de0448087010a028c7678009155607ac3698a8a81530224043808501463b3c5478359014a2adc40089d11982018c55d8067152e0024555846b1f221bac36c40a592f6018e0448087010a028c7678009155605e4553806307921d5c05286d70daa2a6c0f584430bf202a454790bb0cc102a6031875700122aac36b81eb0112021c04280a31d9e1fac0168ab6814f2a6c35e80a580ce2a5c0048cd11555028e0338a9700122aac051820d0e4e220a051c0a300ce2a5c0048aab1292117c4ba40a381ee2adc05480a7150e0dfc5418369151e0d5c05280a302163ea2053c0a906ae019c54b80091556029c05182130e5e0a4a07bc0f7150e096405448af81760cc2054c0a913e232b470380a913e232b44928973115e25ee4f28aba924b019c54b800915561bf43958805156d08061fd8c02815302a455b80091556019c54b820113fa2aea100c0a9156e0024555892512f62a6c40089d118e22254221856f0ae6179c05d8a450dae0cd410083d91ade2aca522c00915561b4c42483d91526209c7da49fd900227446388727115f018c3ab8067152e002455586d5115e11ac54d40a981522a3c3f48a9f02f22a9c3f28e5f0fce2afc55d8aaf0c820fec6bd885693cb00247d640a9815225ee0048aab00ce2a5c23589758d7a002455580671e3a2a5a054c0091556019c54b8727015124960048aab00ce1c9c54b40a99a5a1fac55b8a9b02f2))) (q (q (ReplayFast.packedGroup 6 0x451688c8baea2871cd410f5141a2562eb289fc01b08de01c428a913b227b06e40d885e0a277005c0b685e2a26f024c04a841a868b06140b642b581260d1404a82b508350d3e5bb8ba3199a2d5215ac34f068a025404980170cde2f142ee8c3509d205b40378185056a44dc89cc4cd0b0544de00d84710da21ca438a910f83d21fc4128434f80360d3c88784e921b900a601487fca26b05340a7818b01d544ce5c48b391616406c56a510f81260d1404a910f083544c66a68b70a21f0d3c1a280930036005c4ce816d00e24376393846e9b8b43745ae434f868a0d3a4cec66f0bc10d3e1f3809501262f0c20d4345812a30d41d483450da21ca438a81e9069e09421a2cc35074a212400d84430dfa0d1439887330e3611c428a8e891786177433487eb223226726b5c6c71ad526765aa8af917522ebc5cd8b7717462cac2418f071b8a26726b5cb9516da2e4c6b58b4a869b1b1c7838b0d03f62bca1a2c345186a0e94424910f0a8e3a2437e8443069a43fa892cf430ffd446640d9124a21f0d1461a83a5069a1bf42ee84f70886212487fd133175a2ebc3fe8f0b98463c2a868cb950f162e4a1a6cc3502c6024c00d866f178613a429e8471099a134439a87ef069a1bde43b86ae869b102c03a81d50b06376c75490110412390a1a2c01b068a1cc43928472868b0254049801b002e0fb437e91190e4e1b44394846f00e201cc28a851b1d1244c437b86690cb2153c86c809910922104075841d076a0e8c0f4834d068a1ab486891292256439e7a28804a1a32eb45c88add1e8a434286cc095222d38ee5d68baf16ce43d45c846f7a23244c400d872708de1454744851b00e21c5439486d1002e0fb422186fd21b2439c2f086f707520e943c487bd03d2443c71d86b5037a43fc899c913224b208c5d350ff975a2ebc5898f45079232a271dc2211c7644945f490ff224d38ee5d68baf1c762d9a898c7270cde1e9c87386f6a233006c23a83e708e601cc28d8735223144ae4118ba4a253276c44e8823108e2c3477f8ad6a23f447c589512790362e82892c9d712262eac68f8b10a233178c2ee83a50cb219bc2a79118a2473e6c5cc51219f362e6a88fcbad15f237645cd5119812a212488bc319222b22043ef511383d20d3c3fc510f812a024c197833501d20e0c20e510d871e0cba885cb9917422bdc59489091621441e5d78b750c822e3a871d0e316d944065c4864116dd43fe4af86ef169e120c5b850fb8f1638aa489c81b122543e65c8872316cd43d62fc8e3ca1cf1b4404a801b0fee17742ef87f309d20ea423781e90e5e0942872cb730c822e3237ac6f503d1438e3208b86a1bb17e45c350db865e0cd41c680e8a1b343542748edea1ab17841d288488def1b4400d846f0a2a146c2f085510752128437b81e8a1a7249c4e887fd164e2b647748b72a1870f7403a50bf8a3611ba859c071002a00440c490b3104235844ac50b3a1661fc485ec81b200942ce20a8015002231fc0c98195216620044ed889d139e33c45ea89d1198231c40c4818f0bce05d403880311272014c01d8a871ac20fb440d90050fda1fbc044801d21c6185430789e321120cfc19e8c0f201e03fc08082310466263c6c18933028e163c1c6863f1d9e431c7e750bb97c60cf2859c35706be0cc44cd50ad82c61fdc3f485df0cda167c2cd8011191642b420e83aca15b004401d83b51b8606340c88ecf0b0605244f18fc917e542a6802909d9036279284dc2a7212b01c4847c075210b13c450c50838e9e1dac5008c599b863162729c1b5035e0eca622c301083902de0d780b7023909960fd836d04c926a637f89a90dd10926110824904762e8c57c8e53188a16ca71dcb13172238ec595824904762e8c57c870706ea018a71dc5f906be32fe71d880086ef0ddc65f507f845241f63c786e8a00b004c8024e9f9e122112624c22b13ae2fa43748539139e2f5474f8341067a3b4c24681a1189141ce61a8df90bc53fc62c380bb1fe141be61a85e31bf2161a836c7df0fb20bcc1658729063141ae50c8a011d292ec61028bb09a47159c69149378b523b2a202c9370809419e07188f4a0cb21bc78e505583660ecc4d382cf056541460b48088a09f245c72c50498b0a29bc07341338b0e04cc2bf504789f21d3281ac3c9085540268009008a05733d44e8501985ee1f7a806c8411e12419a804c1b90a9e0c14802c011002a272a800c54f03720c140094ffb8fc21f6416b831891ef23dc4584fef89f230127f2c18d03a53f8e00a8011002600727eec87710d53f6645080488ab712d42ad84b89faf01d4236857e9f8b2d4c40e8b4e86ff0dfc0228805197204b27e1c37f008a32527dfc53f09393ed62dc861b0b053eb602885c902991ab6028814d028e1ab42e44cc58cba33127d5c79f062a1f727d4c6ff06be200a7d3d0f3209d3e5e88787fc9f23037c1984f8987b2026419880df13e53e0e3e987c505bd3db62f48de09ebb177c2ee816309e201d276dc3db1db53cc61be836515893c9e1be8ad69e4b1ae484a86ae9e3f20ac4148b329e3b27e47848f1b9086210431289609e2f21144208f098efe2582155c2ab00253bd63e886b29dcf0ec40d8816e9dbf212476ec3dd1d8b0f6c03a4eb3908a21041ee8a5a9d2f296c7924e8b90de39d44fc8e8787b628425f7cbef067939d64378cdc9cdb) (ReplayFast.packedGroup 6 0x444e71e8b2e9a6b0e0c199441f8a9e0052209cd35056a107c2ea918b0372444c30981b9083606e433784130829444e699801b02f2005220fc41f1a6a0ad48d684cd09a213248a5857d08ba44cc8894ef7854a3bdc00951139c0a184c30485e70e621c7439a9113082d3f46083914f16622c545638b3d139e0dac7e85113a27606ac8dc8347054a444c1048107166e2cc459a8ac7167a2b8c5a091bb8c8225d28dcc1b5036202e40455191a3222cfc5c78bab16222b6c1db864ca323208459a8ac7167a2bf41e4864ca2970f9c8d78d32a2670ad469a91ad09921344266841f0a4212fc221879b177211d4304857d0c2638147758fa50fca1c7439a83ed0dfa104c8a48415153e06ac0a4839b0116295c53991b70533464449f9133236646d43ff8f9b229627444e7918519822f5452e8c0f053146de5948ba11756403c57b51b590422cf28d9c821166d46464948cad0ffe2bd45cf8c03164d104e2099190a36320846a951ad8a4246c220fc7ef1a6a0ad48d681b90baa462c3fb841ea35b34d415a8521097e46b426687f70b4206d48a4841ea35b148423b8fbd0c2a15dc8d6513ba276106a80cc305203146c67de8471235f006453251ad8b422a4c2f251ab8e6211c28d4c9e51bae469e00a8013002227148b789829a6b34d415a91a58c2645a2532ca650bc9468604981b11bf2179269ac2b507ce4594699801914ca45a42f28d350372106c0dc860d012a19fc3fb8416a3132d7471e8b96934b26946088c7d13ae1ff486ec56f16c540be5b28e3d175534d60dc886110d219bc80c801494cb06240d8816c856b0ad48c48a651a6a1b448a490dd205e119462e91a1234a466c6bb51a59eba177c15383a50e9e1f0416f51a190ce3d7415388650e9d437680583db07ba0e8c03a85150ea540be69a8727205e06e48c4914921ba464c8d350dd90ce40be69a90dd0bb93a566e183349a6b299481791a51a6a31745328e952342466c8c482b5235211746bb51a998ba3ef48d3c74d0a9e427480451a59a6a31745328e952342466c8c482b508862184434866f0cb62ee43a6917b1f7a13348d3898307da4692864c81b17593a5662e8a6523120ad42d68c130bbe0e944248e9513960234047909c9d2b46245328f5d17e30a9c5f84d3594ca462415a83e7227a37442ee8d350e9a21a4804854f002a23ac3a983a3109134d61828bb9011929968c482b52292317469a8e9514ca46a423282b518ba46248a48d3502f23be600890c91aa534d68a485df1df205b40378d350e9e1e6c20d51a9a31229948a482b5235606e40bc801523513a5674a8840a1eb0044645801513c6196c87a9088a357462453282b50b5a46a6393919e9df33be4008519fa326467c2374e9590c2106a532d1a118ba106c15a918914ca31748d08bc5002a00444c183ed0886468c43488610cb645ec74a84cd234a469e39889cca34b005484480110dfa3e6c3fe89db113a1f7c39a830912ca07ec7678ecb2082263a74ace950e99468e2ee85df1f7a0d1489c51a1a2924622869cb97161e1b1c65e90d294cb0f9c89e918b14ca05e42ee4a6587ce29942f1519f80e630128c5c3050e9946268c4918aa05f21241d283db07ba40bc03a519d9e66277a8cdc0110a8e37428ccc4630692390a8cbcc13230e17728cac01518a33ccc4f24377975a2d5457c8b1317462ddc56e848306ee01146285017969e2bcc5ce8b71202e2b5a8c9c515087a11ba86ec515087a437214ccb1b05322ba28c5d18b2079405e241901694070084501518b90ce462a8c8c411231f354c41089e4a31b277c4f189dd21ea27321a3c149068e05428c5c7f10bbe17740d88df9012a10528c4c2b520e605ac8c383a51092454443385dca30f37e421e808ea30b2a9c57e51838d361a743ef5181974e1e2c5d0517fa2f61f7c4088880a2fb0e34198517b8992146c2b4517996e61e2c726517799e2208c8bacb4f226344c45ce517386321f7a8b7c7fd22af308c78350d18ffe27444eb89cf13b232f46608d0d18d6227c834916f22ae215c41190d116c21b0c0fe91719f3a3e2a8b7c03517362d9c5d48b911f361dcc7bf81f51abe2f840568028a2db0dc41ac8b2697af45b44118ba517ae2c928b6cbad17ae2caa532c0150022299423a516b8b2a212281ed03d104e208c59d503da07a2d021a2c0b5068945a678c8b3f10562e9a8b3cb3f1622292c57b51658992146c23b51639f36454a86ac07100e60fa215ac2b518ba004c8a490d4a2c30f2458450d5a1aa0ad462e8013081a41cc1d2884922a1435615a8c5d00264354368808500260bf40f445998b3212728afc5690fbd43568a4809121aa005c8af84cd0b060d14839515f8122006c00b847100e205b4839513b85ee0c1488a50d5856a006c89d90d50da245740098169037217846fc84f121b94576180915b855207a28a1c40d081e004a86ad13b056a006c23a83e708e601cc86a81b900261034154808522aa02648a181e8a2b33cc43ff515793a2273c65e8c6b0d8e434442b51559d124542785cbaf17363c2c89f50d59d1243542f08169002610348a8515390462e528a8c913228944fe2d98af8a27744fc393913aa29f041c8928b3ca29b30fc4138b3ea2972b048078ac4a2930c1417e874ea28f2be45d68b1306ea2be45d18bad201e2caa89dc01b08ea0f9c89e80712275)) (q (ReplayFast.packedGroup 6 0x38147d291d3157615f422186fd10d6398c3a785d905420b3416783352402022c05c80ef021229745398299167a0fbc59352018022360c6a98c8b1d9e0ef64c183bd20e129767a1912513a2273c65e8cc117aa297459b8ae3230a3fd459c4a5d9b3229725e3d2010e6a132426691a90f361d343a784f107ce160c903885b0fbe0bcc5e352078bbe468c31680b5240b3e940455203868a0cd2900c7ed0dfa46ec31a866b23f647fe59e91fd90422eaa8fdc7fd139e33c48fb882123f32cb45988d4d167147de5ba91f5974235345a951a9a35240f28f9c401163147c60d98344a3df1fd439c8381229e09c41aa4f0b9e162eb28f6c827167947ae1b2916d15f521d60a88a5710ea05328f4cba9103a2eba8f3c4cd09921aba796cb211e5a1b0a8f0cb37230a1b1a8dfc3f5166d46ee7de84710a4217728dbc3f5167d46ae0fd8b10a35345a45f591998c2634ca891c66f0ce246a26e2c01102d92aee3048d32951f2cfc5d58af716520da41f791b68f832e5c5ae8dc51c791a665b08063171515067838c1113ae20843fe8b3c88272e645a98ba117562dd42418f311d190ad65478b0681db03b439282b4868f18d42f242b5882603b41a382b50a821fac304841f1dee1f9420e88072375150607682b50a4214263988476868f03b415a852105031c948d540ed81da104c20f8ef705021b4415a850913820f6c34c80150c321834232845f087610f400c85e708861bf4394871517ea1504028841d03aa19a48cc85c9228203ac7a283472382479a34cc2fd05ee0b7a284c2810da2104c076841f1dee10ec21e82b50a42142430780750d3215062f283a9074a0b7c3ea87c08a130a0415a8521082603b421e843b083e3bdc2328541003618cc0378163032a2aec20385088a8310348ea80150a8215842f281890c65107e21e875322922ee41d485e50372107a1a4c40d0cde0052140c0ed087a104c15a83491c0a0d4414050d396420d7c5844281856a0d2470280ed08ba110c209843d0876182430a857d0aee184c77b828122a12aee44091bb08390a0600c83ed0dfa103420587ef23aa00540ea811d0faa15043f685e50e720ea41d282df03d60a04107814921a6448c7cd802d16110d26076843d08260ad48f089c106920d4615387528693478420982b513821864306852108ee1cd438e84d1099a4594076843b087a179c2218ef707b6475437e8abb083a006420481d5002a1bf442187bd06920d442a8814f0c6a03a4198916316c62e3458790c115b1458e71e91be95770bf417b840705be07ac8b18b97175a2e9457a8b9f15762c9a8b1d1632241478620980ed087a10ec8b291d523c217941d48bdf22a1479e6808b668f833e0c16f90190f8247962a88014a3c3104c076843d087645948ea81b922a245245dc879d00294756206840f002a19bc3d3855081db0ad429080ed23a71ca439a8470a3432dc43208b8aa1ff107477bc1b923413b965ce8af3201e2c92076c2b523a6184c29084130afa43fc3688e950e2a11ac30491d51c0a185407685e708861bf444091bb219a1fe4028840903aa0d1c1bb91c1054e3bdc3a9874f09ee39747f1908917e63b944e651c1a2821ff44eb8d0d1046405a866c7f723c2433420e51bb812a470287fc2b50a4211c438e84c909a212fc8ea91d31c0a184c2be86150c1203b420985e708861bf4440901923c21fe420481d5068e43fc1538ef70ea61d3c27b8e5d1fc640148448d8317e6260c8dd89cca3c71d4c27b90bca3c31fdc20e81b5037216828eec9831f3627328ead1d50e520ad48e984131c0a2fc4209840b056a03b48e9840f23aa11ac02886090c2a07542be85210da23a541cb81510fde184c8ee91df974a20745d551dd8e2a104c20583ed08861bf489289d7139e34345ea9017103a476e5ba8b1116523ba456d51d5856a474c30484130c2a103c0ea840b081a3814309857d01da14841f6844308e213443f791db05b20b3439a91d506620ec41cd80b70d11476e205840f081a0fb474a91d4a3b319bc3d88eeaa3ab1bf438e873522160e5c0a88a7323aa0a9c77b879b0ea213dc00880891b0631fc80789cca3ab29cc8ea91d7903a2e928eac7fd13a232f41a68b211726403c57751d3856a47468998d32a39f38f44f151cb875217928e4c1b5150d452e85989e4a27727041ed8a3288270ad48a591492276104a766cb35162a2b8c5a08afd165a2ce45988ac704561904766513b803629940bc81b90029104e15a913b0c12104a076c57701d9104e8e484130da20ad4899857d0c26105c8e58729239b041c53fca7f167d472e1a48332a393452c20982b523961c948e451cb8baa21a43a651c9a296104c15a8a652392182489951c9856a452c5328413227611ac2be85770c2647243f88729239546461f68415153e46440d58149050e052a8e5d14b22920fb40289191072e2a7c0a651c9856a452c532913b1c0a15f4209914b0da21e6c3a791c7859e0cd28e2c369201d299600c84f914c9470e0838b40a297452c81e46998cb21a6434b9019002946b63078074a297452c8d681b90cb621843378015238345ec80c50f5811a43d28dfcb61237b208c5b351af866a0cbc1c180e8a35b452c21e91af056939c65b18af515b22c3c06483731ce1462e0c981950669453e1c08332a2970ad48d2913b88260ad4899c7271a5d) (ReplayFast.packedGroup 6 0x49d48c69165178643f42ee928103d649fa940c7c10d8e3e6c4d28b63175617e45c6527f80261ea48ad82f524fb216c3ef47c18f822e6293ad0f5049202648b280ed035e374437b927522a145be4e2916f13bd49ee1fd8b26a4f305a432e85e0a1eb1c9487a515ba2b6004a93bd22d215143d612480ed035e026487a91511ba249d67448d76a1eb43f4393846f0a361b441248dd108861bf42ee88630cde216c87a87df20da004c17a81e88def196c37b52398f36423a0d7c51507ce370c36883ab075a3a540b5862d054e0a8c8c34117835e045a124c249247248bc39882811f7a148440592729e0702547815273a412160a938c80d066549be90490731bf248f60498344a4730924917873108e548be3928248a26748f45ba44b5a45e2e82155c335065e0e44074424984920aac25a8613226512d61248715096a3ee661f9220896b12d48ff4e8584563a1225ac2ab049244cc23587ef1c0a15f436884430dfa1ca425a8a418fe22a3a25ac7fd13ae2fa46868a41066a20845968ae316722bf45988483005a3ee425a4a41859e29043c4874f1e3129064108b2d167233ac59842aba4720aac81e459d96ce1ff44e78cf113ae34345bb8e3d09062902155c2490e2a092491c82ab0e5221044248727076a1b4407686fd0f7a21f4731874f0a2a464c16789611456029c0c381910bbe40c490b90e7139e276c678889d020e2cb459a8b3916822bf493785a90b3a0e745638355241e3bfa937c6351a9a2cc2936cb4110422eba934c369090649a2935c6570bb949a69298802a4cb16e47655183974e2e2c3918b608d331a645d350e580ce2a1c1aa42ab855645a27aacf551681435659f8b350bf22cba0d7c1b7035d2f2e8728bac835f06bc2f042ab97960924155847b24721b448c14bcba4ca0924155847b08da48e436890d522f61ca438a809104a2435480a87270dfa220493387890e9649a42ef866d179549a60b381e90115499612482ab08f648e436892652307460c8bd92691102499a8c1c47b24d245348c1520b8d3a1a6c933518388f60a643a790051396482c17982a10b06460c51581610bbd49a63cf925ca4cb0924155847b08da48e43fb90d522f6435438a87270dfa22049329267a0da1d3a932c7891797467c5d687fd1796273a8cfc82710362cfa86ac65d0bbe433c0d387bd0f7e1ad2155c2490e521c9c91c86d108861bf48c9846f233e1d343a98e630a361e7415592651c7643548e652658cba17840d386b4a4c703842c1447b89ee11ea172c4f705c9498659a86411661497e1b88b12a4bb354c4139004a4b70e041974bcba29a2e8c5bb8bcb16a9496627b86590bb948e65f59238a4af177c2f1866f1bf148ee0258399051148e691c90fd8ce2024c87e85df0a2a37e43cd90cea47303b491d865b2472177292ac01102c2491690e8074a473196c43b92390f3621aa91dd23b22d22f148bd82490da21e6c3a792450bbe216c83652458f361d3c14c9243248a28aa6eacdd51779494e4eb925197d2338a927c397028d49364ef882112b1492e2418ce2a4932c5c6a68b22a48f2d7c5ab8d4d168548ee1249169178a48ea922d21d1b89490e0378161011a0ac2920c0c9005148fe7a98aa4a47b2dac2fc8b568cfb19f42ee523b8e4e1e6c14c919ea1eb19bc87a89dea47337e4786866f10d523de47b81fea46f00a40be8e3ca46b08cc07f8932a0c7418c3ff5233816600f2918c39b14a548be2fc8b88a41748b427882990e9e0a84905522d8e9a0bfc3a9522b904e2cda914c8271671489e3d98f3ca44b2c84584835f0641488e10181e8a4433f2c59f521f83aa1a2290ec7b324370a843a7521982ce022a902c20f065d46a6198827f06693c362a48df8849346a41249199240a474c39a80710a2a46ec2f190151e1a39743a65205a3522f1c266824923323d4442487bd240a119c8188961032248561f182cf1b2d3f460838fd1241f0fec58a520587ce1d3286ad0d5066a02ec4138b3d00522cba14cc2ab0e9d092614c91a908861bf412485211a6615f47028abb08e2474c264871d240a024490792190bb21d2c90a921b011602e4529811502120e6a90dc20903d20ccc1a58250a433484404581670bca06dc05c5211854a1d4a907c88122fd4816440917f0f3a48428bfca670fbd092614c91a90492474c39a807100e6145423991bb0bc6482480a8f0d002e39743a882b10b06025418a918322fd479e80a84f10122433c2ef81b70cba02e49029116a19f05740b3920500e9297660d8c7e849346a45e3871d0532092461f8a8e84930a648d48bc70e3a133437e8a5d08ce160c90487f7241e433c3c4874b0f7a479c32e91cd01ba2874072824900e9479e23386fd0bbe479c31680b501164734124c20903d2092490bcb3d240f209c5d6424984421ff44eb8be904921ba459c4249904e09245cd50cf88861bf4903865d219e48560838b3d166e2b8c8c28b391e8a1ffc909cc231fe9483e8d48bc7099a0a6452e8583241213dc233920f24231e7c8a69004a41f1d3c86782ab24160a84906d20113c9482e03a82b101b60232867c0e501ba01d47d290cea41317748f885e2978f3ef439c87990e99297623a83e700e201cc2ee85e31e1a005c6024299a3522f1c29087ed0f3634cc8e987f1151e28548d48521097e11c426491d901da1fb43f7879b1a66)))) (q (q (q (ReplayFast.packedGroup 6 0x6ba6ecc44312be145476e8dd912be176c1d982a7055a1d2c03a81910696479c8cd4ebb849609240768ead1d76474c03880730a2a374480a8849011a277c047918c9d771bd449e82f50496092408b80ed0dfa212422191dd1bb30ddc1a5493d8e521b4417a824b0dea092407686fd127a402c3938dd9055e3aec0f44dd988f637648eed0ad0bb60eb2856cdd11aed37663cd86710cd60ddc3a68299003a27344c389651376176c24187fd1996275c92889e0927b0bd4125824901da1c9c49e895f0a2a176c8c981af12be176c1d98dd9054e06dc04580751e47064405c4dd992be176c23d83b3054e0ab43a58075233642b40c88a1d2416160a4afc5e3074e1d4a49ec47b0f36196c8bd885b24cd0dde338816b17fe466a17ac5dd0a2a474c17a8117049609247ae82a70bbe05a42ee84f70dea03b422186fd0756304c16c834b14423c8c009434b939a266c4c1898712ca439c0fd921285eb092c12485dd09ee177c0b48f5d054e1d3c4bd86d123ba304c8aa89df011a1d3c3cd91e284971bd417a834b0496092408b80ed0dfa0ddc31a8f8f0bc640544af8dd90e6a11cc424893d074e1ef43e9927f002619a48f7914125031ff48bb89cea3df2eb492f91eea4ff08e418351ef8ffe273c6788b55174618d487ecd4d16ed376617a824b022e1bf4221911f1bb244aa570cae115e137664118b95161a37645794ae18f162bca4afc2f522a10dde17a8249069603b493582a307560f6c8a842f58696092c12480ed24ae05a417a87351f7a2f0c00987a9055208e418a830685eb09241a5824b0dea045c07686fd0e72132417a8beb24ae058c22191230f520aa41d583eb06a70c4c93e42f5849203b493582a315c20bd21a5c249232e3e3c6e889c523de092412591971f1e374404684430dfa2fac891424b8dea092408b84430dfa1b4412580170e521c9c02882f52506341442483b507b60f74515926b215e464c07585e3202a0e9c0f4822112be025433482510b920d2c1a9913506ed257e940867f072e49fc0a890fd225644944eb912917d215ec4af8b0d16c23f2456b50fda1fa2eb2941c6f50da2092c39482f522a149de0b183eaa1fb2c4c5b38fc915b90bd612490fd24ee19bc32d885b22f60bd293bc5dd24d637e41518095221d49ae2ee85df0a2a058c03a524987f62c92125c249232e3e3c6e889c5049647be41189ca849739d412546f58dea1c545e3c71d0e3e2f1a8eec2491eba342e1ed88488deb092408b86fd0e2a1c7438f8fbd08e241cc6e88073043e342c8e08849074e1bd28e0c7ed22a146ae7cd86c30eb2250a8b7cba5172a2c345798b2503f61122685c4431a15455615181e8a22f2e6c57c8b1312122caa87acba315f22d545bb8b2b12922b72639d01718e6460a75ac8231619342e4e6899b130637644b2427184e20c1a4a1d1ab15ed1af66858a1a8af70fec5914377a3820dda1bfd249163506be15783b2822f092407681af022e14842be8e05048f370c75a8e94822f045c40581af0b0603741bf8249022e091c39891bb0fca1fa450e8117049206bc04c82470e623ef43f2915486ff06bc08b85b720b203949328249048e1cc4238851b10fe3c92123c6d108da20347214117849202640d78443048e13342bd837f1f7a11c48dd8dd100e6146c08b86bd21ea467480a809924fe1fb42e786f30cfe025488b8205128543d680a8eef0fda49fc33f46bd8c6a1bf439c86bd21ea07ac10291dca1eb1ce44a185cf131f19ac8a846bd9d1227344c189df13ba261c3fe8f9b13a207ac65e89431c2a263c41986bc822f06bc12384cd049215ec1bf91bb0132045c38f8bc721b3196c8a8411781da06bc1248247099a15ec1bf85a324ca3ef46e8811723de46ec04c927722aa18d44e689bb131e261c4f0801d01f23a721bfc6d108da3a52123c249013206bc07686fd0b06039406e824706fe1c5487a8fbd08e246ec80a80730a361c7c3f687f30de6436433f50f58886119c6e1807507560eb415182a7053e05a44e689df011e469a1bfc1af0b0603740728249013203b422186fd06fe43d40398515202a45bc4e6808d1306277c04789871b26274465e8f07138a463691c90bca2df09240d786fd088603b404c8ecb0b06039406e837f21ea1454233804b0e7240549428e891786454287acdc300ea0eac15182a7139a45bc4c1437f8da211b45158dc321e9091e0d7858301ba039405d8ecb0492026407686fd231a4a0c38e871f1f7a11c48dd901524d6146c3fa8247139a26ec4c78965003a278407c837e848f196412387d31e494a0e2c1918d01ba3b2c9418fbd0e72012c8dd901524d618d432c9285139a26ec046898f130e007474e80f913c20e048725285840a004c1548239062a0eac1948288a507160c07284c908ce1bdc6e18075075647461539150a31b0374072846d1b8601d487ac3ab054e0a8c8ce41afa3a2092407681af21ea1334239927f231a1c942e4527f8b3617728c6c0ed049206bc87a84cd08de01c4039918d24ee02648a852778cb617728c6c09924f237447449239011e49da87ad0f508e61cc48c652758bf22d82123c013048e0aa43798306a31b092404c80ed035e374422186fd24ea4634744927f22a11a665d28af306f61a6217ac01322b63c8c17a87dea503004c122915aa4ff43d40768249035e1bf422180991ba2) (ReplayFast.packedGroup 6 0x92c290811701d611d41408a45097e24f41f385e502d2092443b80151ce31ea4435493d8496148408b80eb08ea0a04522860f07ce179400c8477099a45942f38443127a05b40d386b71cc61bf4771493d822e092c29080eb08ee1cd41f38281148a183c03a83510bce110c37e916b1e151b461e48b0e81d703ac209c24b0a42045c28440eb927a48bc21e8019022e0a0412585e701da3d8430c860d0bca2a4c0b681a70da21fbc22f85c90032110c37e872910de2fd402887f110d6002c1da878901d60524738912513ae2fa480b8e3d08262d7a368c11704963d8449e922f0da2270481e875b17be0b3c42150dd87ea3d5286cc051249d405e5748b6f1bca2c6a666cccd205d3d8649e824b022e179c22186fd205e33348da4ee3a05e4504666c821222531ce6e182aa9857322c00991ce927b045c140824b0a4203b43948727127a464c237801b08761fc46b08249049e06240b4801500ea1ea41898ee2927b1b4408b828104961484393919308de10ec2f2818902d201d449e83db14661f443de8c431f0524f608b824b0a421c9c8c982810bca062463980748f832b9c1158b188827104c4d58be918e2275c87390dc89a326fc4e8441399d62d4471e8b4284f32e9471e8b60822f045c3f2824b0c26454408b87250e623ef412586131856381208bc7c10496184c08b8279052a45a21a5cb7516a633ac5d042958f362ee213cc0ed05021f041258521199a12fc08b843d0492381422e8739062e15dc3f787f10bca02dc309857d08861bf41a88169002a1ea414f893d060e0f54110827704f2477c0a687fd23d6104c4e889cf197a2f54796881d06822dc407c8ad684931e9c43587d10aa1045e3e080ed0fe2092c2bb8521199a1fbc30986091c0a15f430a84430dfa092408b847123a63584268816b0bb205a405b835103aa0524539834b05460eac1da82d923be45bc0f4822105293336125861308ca045c235860901da1f042bb87ef04921b44702857d0c2a148422186fd0e521fc46b08051016e05ac2ec816906a207540a48f61054607a41108ccd224a477a666c9d71a1a2fa480b881d16ea2d4c6668ba09ec325944f0801d137627344c3899b1ec23bd6241925298e70d448a84c43853e47923e0c24b0c2638143e09151087a30ae1a88fb88f83092c30980ed04921f048a88e050ea6176417547c18c26474470245098e4a1422172c2cf0ea50a0617287e504960b9439285210e6211dc309915104960b9439285210e6211dc30486131c0a15f4399828117be0a9c1669271239915061ed8c2a85cb310c125854113820b942eb80ed0f81310e12585410c1a270477a866f0ce221bc8bd80150f52310a4c7c909164d1f06175903c8a830b944c7824b0a4245e486c8633032a064c1728ef50bae179c07684430dfa31cc23b8735205e1f041d6854098e7454400c84430dfa1b4422f87290e2a31cc8b451dd82920e6a639d02f00a2172474a8ccb14ee0e5c0a6881d18e5436617290d8a2f30b94125861322d203b412590d18bae0bac70242e59dea006c12585d50a42110c37e8bdf05ca48b421c801521a245e4602806f059e18cc8c6ce63108545e633885e7054e270471d916b903640ba868cef50496175491682e5002a19c43098bdf1c0a0a9c7dc4ef58496175c29080ed1ac20922762c2a307653aee934801c9c9303a45294d958cd219b400a44398cb2197400a4311a4ea2e2a006cb4f15e62c345b0800d15ad092e1888d950622092c21e87e508710c46125843d062217725ebc59524051ac65a78af31f862b5a34ccef50d610d4e16f8f830faa1ad2188c24b087a006418883530bc640548b545418a821a62264c3ef166d0d4e1258311087a0bd48b44311862239d4125843d0bc6058c18884c901320bd422186fd06a61c7c42483b5223e1fd4411916e8b3b2c040fd8ae688b721242308ec486a7092c21e85e302c60c44264809910620bd480a843108861bf41a9850108b6118472483b50b3a341433f91410fee18d48f587ff13a2276465e889f17ae2af451e8a7d17522d9c5cd8b13172244847bf877303ea22c482e906297af47ac4118b0d14622c941fd90d117ad167631a86690cb216745d28bad173e45e45a8459da5022d545d1859d17213926424831086a7092c21e85e302c60d4c18844c988c60d4e76288488623092c21e85e302c60bd4264866b0cb64054337801522f61fb418842958ffa27444e78cbd17aa46ac5b68b21052a2b4a188cebb0c6a110c37e831106a6116c7248bab22af1ff4898c9cf19e247da724c7c122622e945cf8b5116c639245c651318ffa455c4cf43119d761ea422e84610e7201d4188927c9d77118c1a9c0750f520d4a6ecc23f060d267e5a7899f22612ed640e8b0c927b0a7c13882de8deb0d945da44c9849610f421cd15105eb405423d922d0029092e12584390496365417a8249022e092c2648f8f0bc6058c77d828089930bd412588490fca454217ac24b05ea10e62ee851505010bd60768249231a132412582490e4a1cc47de84730bc60e9c3a8879b0f7a10e417a44c981da0924756824b10921f9417ac24b0e4a09243988fbd2159092e076824904960bd48c68ebb0992474c28a8dd10bc60e9c3a8879b0f7a272c42088ea89933aec076824904960bd48c6893d0dea045c37e8739099237628c6ce890bb6)) (q (ReplayFast.packedGroup 6 0x13b43ea90788d5b005463f80891916360c4dd87ef1d7514fe35883ab02d6058c15983e700ea023427684410fde128a284c0ed0db6092c394811113f6142410b853f0d5a104c0b1885d07651ab610b801713f61ab4206840b074a0c9c18c899d0f4e14f43ef46ad876615760b184128a7f157429f45098e5227ec08882d904163de484983e707560c9e1f6840d081e0c9a1f3cc4317850c9e63f8089191647146c1424b8e4e1ca408880ed0dfa1b6c0f5824b07ce08541068e05184a0cac193893d10ba0ecc3f887ef016e1ab42848b9f15ea2d445938e6b12922b62284c7fd0a1220746518ba11ec72d4c2418b748a1314245ce4ca393ae2fa440e8ba115ee2d4c6718b28927b0e9c42d893c984b1ac40b585d90fde21741d582b3012a0234251844087cf21dc39489fb07ce381477e855d90ba0eaa1f3c72905b22174487424ba3be03b436d872902221bf41258215041a0f9c6e1851d0a2e26943fe89d717d21574206840b081e0c643ef8789184a1e9c8ea8c7f011200446f289648abb1ca437e83b302d6175c0b4886b0fe21e243d487a718fe360c6f2808887cf1ac40b185d700ea14741f3840d10ca45ca1f3c3ab10d61ea4159424b8e5204444fd824b07ce085c7028efd0a7f0ec41d58163081a450c03a83190f4e15743ef43e78e5227ec08882d305b2082c54b8f792126243c1f6840d081e0f9c00a87a709e61f7c29f8f6284971ca44fd8f6105a60b647bc90931e860eac1f6840d081e328c6c18089201e31fa088c0ed0222092c36d91d3133244d639487bd13f61d3a4ccd13b108124961ed89c08937102420380128497044439480ed0dfa1b6c0f591d313f6092c5898bad0936082c0f189c1108221243e887bd0fa60ed41ee844900ea2cac29384e9124a22b224dc6fd022234145d6872901da1b6c8e98b1321ce273c67889d717d21c9c5aa8b9124be2be45d189fb042e0b644248a331ef2179c30987d10f7a272c5b38faf13323c5424d4999a39a0fb48a389258812101c802449b886228f455e852909e6154423c849b0dda2ddc49286431a99092e125912a8b3f08ac4cc8c1521c1092e39480ed02221b6c8e989fb1a0a1c9c02886fd0496005c10581e31382210442487d10f7a1f4c1da83dd00ea149c27488ad07da0e942ef81b90cfe1fdc2cd859f072e15fc89a912922b145de4e78ee5a2ee208c8d048ad87660c1c0b4801284971ca408880ed0db6474c7a289fb042e0b644248f79115a473c86b85d71e2a0054125840707da3b928e9c099042a2702456c0ed02221b6c68287270e521bf410b82d9109228cc3e887bd115a473e41189c4915b439c4e789d717d2085c16c89fb115a47348e791d18bb20ec28e7c3ed1e8a045c2038ee590463b928e6c21705b2243a456c4f30aa211e424d9177220222b48d051ad90462e728c6cdc3075945ee7028586a2f31254220516b8bbe17740b184ed00e944960b58c1305d60eb42f28e051ec206547e1c5170c653c2e702873f8b0e1cfc2bf4bc19782023a269c6b509a61aca541ca831741044607686fd0e521c9c8a88ee3202e04448028ba3175a2d5478586350cda3d645bb4f0b9dc6405c80281691f861b6c10a820d0bbe179427884f900ea358478589ca9f873b8c80b900502d244940d78fc2a24b0fb420491469f871b6c125c9fb0496085a088c11122a2405c39480ed224a1b6c106824d1f8606e40db866d134e0c9c1aa87f8a24b405c7718a610ea6176c84e81b9076504468a890171dc61ca40768111069605a489286db042a08342ef85e5198a381427884f91ac218cc4e68f0b836a3c2a892cee3202e0d2c36d816913f61d4c89284f11eba27ec892807522cb06541d8512585b20ec21a5c011191504468a887270e5203b437e834b0db607ac10a820d02223f0c0b48f5d0bca1fe427884091ac13f0e80b8ee32139044680b8ee30fee3d7440d8ba115ee2d4c4f28b2902d208ac2f28fc309e213e456d807501160444785c19301710d2e8a887270e5203b437e8f0b0ffa1b6c4fd874f0f12275c5f4881b0695405e3cf90e89d8f45247634f618c1646b2785cf0b16162e8407686fd0fee1b6c59181eb07921122785c6fd0ffa273c5ea872901da3b8c3fb86db1e8607ac4fd881b0e9e2bdc5888b290f3e08ac22489e5067a0ed40b483ed075d3b8e27b879d0e993a66304857e9c8f15fc2c380e30b9d374e16c8e04916f07b411288b6988713cc0474bc789e6005254bc073152d29168c591ae934b3a64836493d8bca145c6e186b1875a0ec417e82b28a132bcc592822b0d6112fe5d08af717564714594441385b20faa1f3c9e1130e27348e2896484970b641d740ed81d61c6c07587ed01d9045e00a81690bc903b612583e70c2603ac29080ed022d0f9e07580ed178e4542124c81b1755045e38e847681db1c54075c413022e03ac12585210492179c076847708861bf44378735001624f2140c3db17e903b608b80eb07ce092c2908475049203b44e0903d17be0b3c8c640ed822e03ac1f3824b0a4211d414082490bca05a44e083db22ca12fc07685091085263e5cf8af5131e2e5a49ec9a5127a462471e859d0d8d24f65cf8af5172e374c58745098f7a310c1d54249822e092c2908509022e03ac125852108ea006423b84cd22ca0f9c1408a450bca183c49e824902da069c723424981da) (ReplayFast.packedGroup 6 0x275c5f4925313a232f4669873b229a206c05f89e516220ab46e1864f0756403c2038b288b57044437e87ff13b622747058739058649c42d55051875a0eac0b1927a8b5716ac763c81b16c916ae37e87ff13ae2fa492989d1197a334c2b392030e763b1c09485ab24153b1e37e87ff139e31ac41389d717d246dc92989d1197a334c4ed889d19e231c42b392030e76206c05f8b110c9e215c807879116521fdc5ba92830b2243c40328be50856066c5de45ab8c9e02fc58842c38222382c39c863521c616ac16192290ed2484c15383db1dc63b1c82883b0858718d4161927d250b209c571527d8ed2484c15383db1ef23b8c76383b102d2360a161c6fd06f61ffc6ae82c316b619045ab863524fa403c3fb8b18a4fb0fb41fa8b2f1c3f3b6c9094dc793b2227c4e88cbd0392387c34985071c290b0e4ed889d13b2227c6ae87690586028404e8957813e2a9434985e71b8e10ba161c6fd1aba1da4253895713a232f421b89d717d2494c66989db113a241c63888310e7602fc73382c324fa2c1a4abcd5d0dfa129c4ab908b904e422a93ec3ed07ea2cd404c92519db627022d5c5ab224d480e3b580ed24e916ae2d5903f90362bda2d5c6fd0ffa16ac87181110e720dec81f51718ab21a4a4abc9d717d246dc92989d1197a334c63886410c8a191c8b88957117940fe37e89d717d246dc92989d1197a334c4ed889d120e31c4253881b15722d945c786450586213c905903f22e116ae37e87fd02221ce42b390e30c6a382c37e89d113ae276c65e8be9113a37d4928927524fa206c8db864f06f616aa8dbc2290f261ba2327c3ed236e370c1d58ead075a0a9c10c862d066916ae4eb8be924a6274465e8cd313b6227463886352416193c2d587f724062ca2327cb750c9e2d945ba92830ca243c445d520b93b622744e88cbd24154a0e5b28455205e4a0628886c2a4fb0dec938c09f013a49c4216527b854e01d293ac76b09e2182c2935271813e02741f683f5085e2a441da83ab1d5a0eb4153816b1ec216b449c52518dfa275c5f4925313a232f466989070e76494440d8b11017e2d92929c039006e1bb2928ca8906ea414a871c6350222382c37e8b9315de1ff44e78bd522c63574871924f166e3a143fb8b20a49f1da490982a707b62f7c7bc89831d5a3b8c80b83b10362004a909c9c11eb935763068d5ca35f13c4293516390362e624abc95720b9382e08886fd1c16208c909916322a2184c78e87c5104e026459d4e998b6a3a626fac6fd088637d4075516395e62e745ca8a3114e22ac418d8b610ffa27444e789d913b632f4635889f113a45444188e3717160dec4138f7f167646bc42b87910f26458c9058fa0a2c711542fb91629f432f940328fa1177946be1ec83ed24923a84652816302d646bc917c2cd0485484e4118af3173a04445ca8a3114e22ac47058739094e1bf43fe89d713b2276c4838be922a2304463e889d1c6e2e2c32086450c8e0dec5b8922f16c20b0c42786e9207e08a4909522f8c263c7481c87c501d5484e7ea920b9cce10da161c37b0c8e191442a83fd207e45c445e843703f20b0c16488a504d228940195203939e2f544eb8be904561bb41a1847901de16828b8c6471fa941760038225091a1bb2806c4550ebe1b0a71bc60d10fa4032705c1110dfa45444188823156229c45188b95173a2c34579889503f60dd43ab87ff01da27446608e0b017e2d824dcc3750eca26f419288b4817f07ec1ba87ff13a232f436388950a1e275c5f48907017e276c44e8cc11c6e1e444dc83ff1cce45c24dcc375117226e471a87649c6f07ec1ba87ff13a232f4363844d13ae2fa46608895207e141471b905d0645382e3098587109202ec705432581960f1c19251ef834e479e0c181d2a3cb01845e9895108ad478e3048caa8273321c2b385b50c1232ac34c87c5034e060c07681d309b204e42c045a38b4615fa8eac4ed01192b061bd837d1581468659c878b167545ee06e8586a2e745cc10a89c1201545ce16c876f041a25842788c04a28f209c5974ebb904e2bf21e1c65d0bbd04461e190790ef2044475d91470db6085410689c1180a402c2788960a28f0f0c3bc811120793aee1e18779022241e481e87790db644d44208a3305b227025dbc5bd176d28de1098a370db5042e085803c988306242f24a8395fe0d7c58b43c3950641e437e87290e4e3aec3b3914717462eb457c8b5507861b6c0f58215041a301427884f900ea272c0b080d9017203bc62087f716ee120c7cb4c4181de2eb45d18b2b0ff208ac1b4810d1186011456e43c3975e1ca45d6876720f21bf457c8b1316820f0c36d837503d631028acc0e522f5451e541914ca277182493250798d9a03aa75dca8322d139ae4ea83b099471d241d84c8b8bae310e2cd857e984b0b441d54a83822226963b39150933b49ec5d6493d8bf22e423eace050bbd093e1278b528a7f103c205840d00220c9a284c7fd133e2a0c651881d1ec5093e5a185f91691092e12587270e52044407686fd0db61424106824f081a102c207853f0d5b466c609453f87ce1ab2127c0ed0db61424106821504961c9c088853f1b861f543e88527049e216c2ef424f9b8613a4106816b02d20e9c12747d582221f541d989a50a26178a3eac16b02d20e9c1f3824f8fe21c9c39486fd049e1ab43d4808d060e))) (q (q (ReplayFast.packedGroup 6 0x4a3c4e6427d84fa454268ec3d52409180e68e8fd08ab7083c86d40478eb21d7c41b8ab114622d3c5b084530c063f245f288a312d6011c2ad52959ec24a4e35a81830bbd4a467719291002509fe0c9918b04fe0cc27f7c01b1fdd4a463cf829884fb09f48a64d3d89f2110469e8a18a51f080c15282dea517011c25c527589f228ea911c821167146de4108b2ea2f32084596427d8c6a044405987350dfa09f43ab876d049a1ff44e88cbd103645965cc8fd196a635445b24d67831a1ad213ec11104fa458a475c4f11d1112d6278819300e909f6059873504fa12d48938635049a02fc1538fd10c6a093405f8317054e01cc82388eb02d644947bc85e505b213dc44085690fbe406472e8c2d0812035c129923a896b18d48238609190e496460981691cd623aa13ec6fd01661cd431a827d0ffa274463889d717d212d46b38f5ca273278c2fc89dc9acf18d48238d67055e0ab489c863309e217940b588eaa273064c0b185e509ee23ac616d125185a00426b3d1391ace18ca89cc16322c9411e27c8ee3202e045a81fc0751b86064c19b4d2d9a5a01d2705c1630bc9359e278875298b3316403a44b5952e16b46098d67169a2d7c25a8c0c9acf0a9c4758fa51ace488a13ed1270c6a02cc39a86fd04fa16d431a82a717be382c60988eb1fa3080c7d281e90f12088411d91eb135139ae80b80129c17179c40d8bcb96a63f4c5b2499d85be3de40f582031b0a26ea13ec0ed04fa0a162b2927484fb267413e82851c8502fe1ea8317017d26766e180bf0b6b3d847ae40bf854e083c16f40b3816602fc2da87692255263e6e18e6a817f02cc05f912a8d333dfc09cc68b17ca14ac4b5839c817f16d407680b302221ce494380bf0c2621242c38191104e01d41ed8b3c817f02cc8f681110e7202cc2da813901da4a1c25380bf161e1a646828b8d131e3f540dc84071dc60d2a34cc0b30b6a044439c80ed250e02fc5878139094e35745c6898f0d323f524c7caf506da2e5c0fd8b63173e2ad451a8b27133a263c1158c1b17da11543c88927125a330444f83230a0a15b46d440bf92c2109442189c10f7a0a9c7d28bdf017d04e631a8d5d179603b409c91ed24260f6c1538f79139a3ab47d28699076205a46c74c359442411c4e646998812101c1a584f70f3a472c3a8468f82d6449465083b30cda0ab4008464f8f22122c37345b5816609221cecbbd0ab2070434740bf9ef22732059c1111c1602cc05f876922c502fe05981110e72382c05f81ef073a184c6ae842515da281a1cec1110166458a126ce051eb904e627c91788167044439c8e0b017e07bc37e81390c261da47a880ed109210942bf90390b0e21f42de901103220e745ed85df186a01d400b80b30cfe3c0c1ed8c5d049a0d547e8413982221ce470580bf03de1bf409c86990eae1db43e287c7140238142da86b90c9e2bc458583751b7d193e08887390d721bf432790e7184637d2807cafd112a2b8a35cce0522b2039489c45b58b6a1ae40c590588d33449c70580bf0d3203b409c81110e7207bc37e864f8e76206c8458a3915722bdc2d989d717d246dc3278b1112864a32327caf70b66276c44e89d9113e0dec55c8a7914720c6c3278bb715b6377c0e49013085605fc8074cab9b86414234cc0ed02223a6439c41398272449a0f7c76b09e2158c23386110a4d04e608887391c1602fc31a81391036213c57b8c1b03dd16ae15c80748587027404f842c83df441c3fb8b28827316d43048c8719561a6492c85ad0f8a1ef40c181a701da04e40e982990b02035c02040bf9c161cec08887390dfa02fc5568a2d15e22e4c5af912710621da407692871aba2e243fe89d118e233044138f4b16724a2c58581fb06ea225464782c9137102fe16181111c161ce425386fd0b561da40769287017e28a45548b5d1aba2e1c4138b3703de2bb676e8bfa83df1ff44ec889f13ae2fa44e88c710bce38f43458507207e07ba503c107166d02fe3b480ed250e1bf46ae80bf15ce2bb43fe89d118e2209c7a58ae32516281c56f4a1b8022360a503c7fd13b2227c4e88cc1197a2a145248a070ed220c439d8f7f06e238d445a89bd0eca3854362832d01863ebc8218320817f35743b480ed250e20c439d84a70dfa209c05f8a9914362cbc9458b010b3a4a3644a837b0b66274465e8cc1063e14147fa83c70a1e3e2a945c76912c2109441f89c10f7a0a9c8e88e06817f422c3b487fd13b2227c91f80bea07f1e44795c52b0dcd07be2f389c10ae21a3434582b91e5502fe3fe89d717d246dc92989d118e23d2c65e8cd313b2227c483882710621cec1bd80bf1efe403c1f6885107fe40fc37385e703de4a26295868aa50f1da427885630c2e149a93ec4f12187158c293503f884a2bf47ead0511db6430a212c961109107be45c88a106f6179c4e0868d12ea0ae421280331faa07bc13445ab8222458c2d5903e9b6731246d952718fa21362763c0b5066916ae2d582c30222382c39c86fd0b6627444ec8cbd113e37d491f8ec70b66275c5f491b724a6274465e8cd313b2227c638837b0e76129c40d908b017e2c447bf8f4b201e0ffc428864f0dce1dac27885630a4e179c345852b1d5d403e4e78c6b104e276c44e885724161e447d045ab86f6382c08887390ace480c37e85ab0cba196480790e390362ae2807cec70ffe) (ReplayFast.packedGroup 6 0x2eb45b38ce11d121d5c16e88390b6a24f2744cbaf076a20745d485ad1826272c1578b67175a1bf49488e890e9e05a427887bd0f7e0ecc6e181ab08122c4c35a8b2b1722112471d85f90d820e22670cbaf076a20745d485e7032a2804823906f1b86145c7448ce1139541be37e8b1324be1ffc4e88c711982303418f8b5503f61cd457c4c2981662ebc61f8111016630a45d789131d5b304c2d689cb055e3ab41d881b102c63f0e500929098532ebc5cd8bad0dfa47a44108c291681343e0598d0f175930a62f38baf14fa28f455e8fc30eae1db4500824d03262d9c3fe89d1137e37046148b129f8741bc8238fc3252241ec4e584f719c13f0e0b48fc30faa421615383b09f8705a41d683b1036a0abc4e580b90bca064c7e1507ba52240144e582ad1ef141be3078f6114023f44153879d0f3e40140b483b09fa30a9c8238fa51ef2272a6b3c60d10821f1c6b389f29e7b183466e4e5d8d8e31bc3304d9585fa0eb2688c92f068533ee14f83aa9943184c4fc8aed9ea221044f98bcf030e41ba516c56709a61abc0d385c303a5092600a908881d728043cf8f3c81cf33ec4e840b3849244ac088824901d602cc0739153207a1cd437e8a2d0c2633743e280ed013221241da882312222c32516c7fd0c6a273c51689d9113e33c44e88cbd1062208c6698ab116c245d46c28d510cae0b1c57640e7849204448a9824901ce40f2576cb8b1eee1d944a089bd0bf622d2073c0eb0dfa04440598735049232846098aed0bbe177420c8d0502c63ef43e2857f0b0e026407387fd0b5245da576c7350dfa28b468287fd1046274465e8cd310622ac45c58b611b0a35441638aed0bf617dc7c54ca18bce184c3fe915315db27446388a2d104630345b04a2d90462d3a288c44d246d092607582490a2228b48f6468f8ed203b42128cd90fa246ba288c0b3049203ac8f68d112425092634780eb016604441248511245628b63b480ed133a2bb40388073235e1efc847499d938217541a845118e6a1bf44ce8511169a48a45168aad0ed203b439d88310dfa02646508b0b17121ff44e889d9197a31c444f8d9516be21242c383b506e202ec8314d959eee180a288c6fd0e6a26743b480ed0a2221244208587076a1f440c891af084a01d41ed8ebb12230dc47f845118e7620c439a82550dfa24444138a1315222cb459787fd08a636144e892371c7a32f42888d5092231bf44ce876901da32843fe89d113ae273c4ec89db197a31c46608be918d633c444f889d24a648fc48892470cda4a4483d8fd10f3e39746ca89e2a0f701c42788d3d1ba2278a7e8c74d09f2278c8cd82ad1dba3de2488cca121161bf4669873b10623d2c301891110ae0fb47e887bd1ea13f467ea8edb212924463c487910f262444038908492231da404c8fd50e9a06e427c92911221180e6068d51186e17ec301491183722bfc94b89bb1c6a3e748cd8be5080e24445de8b17061e3602650c76910fa480c4e6cedd109526763b485e71382184c2ea87fd13a231c41a889cc84931a3c07580b30222328437e8735131e1cec4188d5d0ffa27444ec8cbd113e334c91f8827211609245968b2f08a635446c28f771339092639a898f049134fe6a689ba939b209c739468f8d1e03ac31a8769016634fc2d685df0bba13c427b8f510f7a433c948834b139a058490d80749a7f18d44e091ed1a230c5c3b4904707b63f42347c11101d602cc34786351943493c9154c8b876e0dc4214468f8c6a1a3c4c7c76901da184c2ef85dd109216b4420858709e21ef431690cf07b60d12347c6fd0e6a1da4076868f131e3574880498f8dfa1ff44eb8be91a1a27446388cbd0e7620c439a8cd31aba263c25b884f211633ac5ab84531b0a35447a5899da46e180a4c7cb450c822d22347c6350ed21a3c30985df0bba15fc2c384f10b521094808468f8c6a1ff44e88c71197a1cec4188cd30492209c5968b2f1522114c6c28c0d1aa248dc288c5110c070b1c7c545978142027434942498ed2411c90983db062e0a9c947899d1ef2278a075d15101d6092213eca21186a27343b68a0109f238142cb40eb8222458c8a686fd1a22180c13e80b30e6a1bf440d8ba10ffa27444eb89cf197a2fa46788df5131e47dc075868f13be28840d787b70b4705a494840eba532168c40d827d0dfa1ff44e78cf101661cd430180eb1742274465e8df513ae2fa44c791f713b2227c5ea8cc116220fb442b8789191641ec4ef8c131a7e466c20391eb110238d4650507b855e30cc513874f09ee01bc3ab824d0d8a19b40f5808522b532861f68ab914f228e4055816b182634fc6e88ca1233613c42b4840720322ca43ab8a0117da3854480817508a241ea645cb8f0bce3814345876d062e44524c7c4f91a7a058c30a85e281d7180c0598735022202fc86d898f1c0a13c46be80eb1916391a2d1c60304fa044405987350c1203ac2d186fd1036455a2d1c6090b4512de050809b153a120c25b40eb81d63ef42cb8a00931f02fc4c74d0f8dfa343a94cc0b30e6a206c5a9529786e22bfa4c7ce051956316403a83a922b2263c07546038c060922460c47d1181480e2b292028c071cec08880b30e6a1bf440d8a3915722e645a98b650c06114c6c287fd058e27446388c0d246e14447c5427d84fa092288ac5532229436e12680bf8eda02fa7e8c2a71ef2)) (q (ReplayFast.packedGroup 6 0x446563882115b502ce059855b175a04443098ea3076a096c3e280ed02262c4c92f8ff08227156c08886131d46096c3e280ed0b0e21f43e981130e6a138c0598153065645ec2128e4701c60ca490486690cda012c14484ed200a08e401f425b8c262bb2088c0b302261cd45aa82550ab6138c31a811117362e8c5d68a7d147a2af437e8b6708a6096c5c88d850ffa27444eb89d9197a343444f8d511efe3ddc1638d5f1162229412f8b1303ea00a406180c91a55097e08880b317362e8c089873516aa2eb45b386fd09c6156c12d8b910ffa274465e8d51106218d44ec889f1eee36141638a3d157a3dfc45a89bd0eca1cec0a9903c84b718d471b865724be44bc5bb4113816604445d684e30ab61ce44758b91094e2be431a8b9b174629f455e86fd06f61ffc4e889d7139e27644ed8cbd17d233c465b889f113a37d4089856b0c26161c75190390afe02ec1da8b770b7a2b740e4864d144a404c348813102560684173825f04b61b1c3748bd30a5e3df422b4113822202cc5d6855b11d60c948e1868f0ab604440598b9b1182044a192c0b302222eb42ad873911d62e4457c837b0dfa1ffc5b38b9b1746274465e8df5198220c451e8abd02a62c4c88f81fb112a143c192873b139626e41f6920a864b2eb457c86fd06f61ffc4e88cc118520c924e5d2871fa9054e2ad84e307b20e744e085d502a61e041a848eb95f22e6c37e8e3716260dd440188eb13a124f65e7884091d738dc589887d1982292c79e8b408ab702cc5d78c3f0dfa02cc0888b9b09c618d42ad873516aa23ac5d687fd13a22ebc5d18cbd127a22046fa89cf19e2272c589925f21fa0f2440e8ba90cd219b480283150f3e0ab45228a010c2a3fc2522c7df1ffe1d424e5c6fd17361cd45aa893d1396391c70280bf23d1272e5cd863516aa2eb45c8893d20ce2b746ef85e7188524f65b384531c7523ae2ad80b309c61cd45aa8ba30cae2ddc5d686350dfa3d622adc0b324da044439c84a701662be45d784e30c6a2e6c5d18bad147a2af437e8d0f227e0dec4cb89d113ae32f46608be91bea04a42ad8b9111d6180c56e8bb7148e2c4a301cddf039217f42ff86030d2123ae31a8a3d157a2d9c80685f91efe1a2c301cbe512d615642978f2a8ab72eb45cd913f13a22ebc74c86590cba401437e8b671226480c2ad8dc30c05156e5cd8cc115f22eb41bd8a7d147a2af4589911f0ab626fa301d203055a0ec462c85db02c603aa2d1c5bd1d9515d63b588ea89c702cc0888b9b0b4615d427188c1076a2eb437e893d1626497c83887ff20c62be44e880bb197a37d42c386fd24be1ffc4e8873516aa31c465e8831147a2af45b3903d0e7635745c88a450bee180a49ec5750b4602cc0888b9b09c62304347c68f207923065d685e70c26185c4b08a4489c715d42d180b302222e8c27185a30aea0f741ed8d890166270460989cb1dba1dfc07683d90222177c78585dd08320e9c1d281690e7213a43de87d324fe4012271cedd0efe0f741ed8d891382304c4e588eb175a0f6492f84e31a0a2e422bac5a31b762304751811381662d045c8811117362e8c5d686fd0bce184c4e08b6705721ff44e88cbd148a044c6d585750dfa1ff44ed889d13b2227c4eb8be914fa28f455e84a70e6a2be41bd907f19c23a240e383bb0d2624f42154e899abe2f9445c896b038245c2522cb6716822c4c1db906e82271bf45d68b670572179c5a0883117362e8c08985759fa62d52089cb910dfa2d9c3fe89db113a276444f89cf17aa274463885e7173629f451e8abd094e1cd457c837b1d0a2cac08984551b8e44842ba8add03d602ec69a41138bce044c7bf81c707761a4c215852d07e224f61f98eae822732f42f388b5137a1d9408986c5089a07ac04b80ab148923062d18dbb01662e445d68ba3022224f40a9839d24be138c4fc87c51091138e58986fd17362ea45d687ff13a232f43b98cc114fa28f455e8b671b560c942fd8d5f18521cd45aa84531b0a07d401480c30bba2f8427188c098532c4c5cd8af9223e156e0fd90de864b2eb45d486fd0ffe274465e8b9b1b562c4c3b989d9113e275c5f48907198231c453e8a3d157a25047ef8324873b02643e28cdc82a702cc5d4811117362e8c5d68a7d147a2af437e85e70c26185c4e086190c1a2d9c15c8b910ffa27444eb89d9197a33044838be9113e36ac0a98b1324be3ebc4a0832596aa1cd457c911f03f641fc2268ce1064a06066af8be500d6254c5f0896b073a190c82e41538dfa02cc5b38bad0ffa2744638883102a60ec4166885f1d29054e0598ba302222e6c1cf8b6705722eb437e87fd13a231c465e8dab063630a40a9816b0302156c39c418186361bf43fe89db113a276444f89d717d20ae41cf8a7d147a2af4253873515f20dec83f8ce11d12071c0c0842b01760fb41234e899abe2f947d088b912d606941ce4ce18f1a1b9c29b8698985328f455e90ed00c924f63b48ead13823f443de88428b4702cc0888b9b17462ebc68789e9185230fc5d783b5103a2ea45d6893d049a1db416c82d507aa411c589925f19c2304c2ef85a3139533865d686fd0ffe27446608baf103a2ea4126876d208e01cc304888120c60c7c05d81fb15f21cd467085e509ee15a43ef87890f3e26a48028c2d044245540454ce18bb205ac90889ca927b2ebc1da881d1752) (ReplayFast.packedGroup 6 0x1bf48738f4504fe27447028f5d19820ddc17a86712522266c4c18965148e277a433c8670cde15a2271c07109c5219e3cd886b1ab63b8c7f5421b816614fc10d46b99382185c18b915e8a7f1ae44e6421b8166219c3f7853f04361cd408686fd0ffa273c6788a451d32362454f863519a52a7e3cd87ef0e6a172443587f11ab61d3c8a484f109f2378c61481932321291637e821b0e6a02cc3cd88670ffa274429f865b240621ac3f88d5b0e9e452427c8a45082a2a7c6f18cc50bce3e9492680b901762fc45e58b9897e331c42b891b690cf14fc10d873501661bf443788770ffa273c6788d8910ce2fc431a866b1d32334e6698d0f9a9a2e82669cd4d24450bd627c82f497e31e6c3f78ee30e9a3a6427884f917e2177c867925519a52fc627c84f10bb218cc0c9818f17e203bc05c81bb19a74a449264bf1933a389c5d0499d9c4e488a433c85d016514fe059879b0a7e21bc433886b133a2faa433c6b910ce484a29fc10d01661e6c37e8cd30ffa27445f88a2110d619bc338865b202e00544f280110a7d2fc6206840f25222fc44338ee32472452c7ae4cd38f361bf443b87fd13a22fc442e8a2119a61d3c1568f5d0cde19c41bb80150a7e2792669c79b14421bf42f38efd07560ab4669866f0ce20054615c0111855334e3cd8a210dfa411c8928c2a8a7f44e429f4c2b93be14fe49c899b13c600c402989be84370434059821b0a7e27364e08bea8a7f043437e821b0a7e1ce407680b3139a49f46158074999b2a3c4109185188700b457e4c2b894e19f432d88770ace4a4a33ec7f1151e343c33e49cd821a14fc37e8739094e02cc2f3867da1ce27446608f450fe22a3c6698ccd23661b0441a8821063e2bf229fc10d04361ce407680b30a7e21bc94389c1139914fe08686fd21ce086c4ec889f016614fc91c81630f3619f4771874f202e177c27c82af063218d4338865b06ee216c3ef89e5211244e47c0453f81663d8477e879b1dc61d3429f851720a1086e059821b0d7301bc3cd8d97059e2fd210dc0b30e721ae413f8a97043623a2512c0151df123a63cd8fa500e61fc433e8ee30e9e487454784f91bc6310c900421b81661ce435c8a9704fe0f943cd8fa5043601cc7c182a10f361fc442d8ee3151e16b42ef90cf24011ae63cd88770ace45fa13fcbf1016509de153874e821b02cc086827714021db43f7861501ca1f2435c85831f7a1ce42f185dd030e196c69885ce84ef0434076827704fe1f26037915884ff02cc13f84e380e648e213fc075017e1e6c271827f09b30b3c49a427f841e3e943a6833509f203749264277821a1ce40f782770d7201d213bc0b3021a1e6c81187f10e9e0b34736424380220054121410d8dfa02cc2718a250f3630ac3f787fd13a2326c65e876b0eda28043e387c90eae043439a827f09b2459447483b51c5e006c25091d9040a0cd46fd9209030a09dc3a48eae9c5f46a406c920909f24932698c0df22f913666988a0084ff0f5c655886704fe3d72121cfe31a7e0222086c6fd0166138c512879b18561fbc3fe89d119361dac3b68a010f8e1f243ab8739094e38bc756810d003611d43f88a8f11d20ed4121804f0b9a1362121c0df04860cd2474cd0f1071090e47482430eaa13dc71d81871d5f177c3388867060e004a687c82121a904363f787fd0432043402785cd1d5e13e490485e3030e343a757c47509b313645e284a4821b037c08684f90bc6061c19a4ead89c6064c0ca8e3b8fe20cc41ab8cd2821b037c4e78cf1249a058405c85df01de043431a8eac99a71ffc4eb8be913a232f454792232366334c70a882124a62a445978ae3162a36ce2268db29c5f1dac3b68a0107ae058c62c8ccb048637ec19a80df0735310e338886a9857310c05984e30f361bf46158e2f00e201bc7f7874f0ffa273c6788e3b249a0364921924d0bbe02e431a866b01de3ab62c88e999c6e2dd271dd2910ce2433c2ef4e3790422cc2717cc2b188602cc71b923909c61e6c7d2820f1dc61d3c3a6921d059e38ba71bc0b30f3603b4621873924fa01d47d28c2b09c63b8c3a7874d243a0b3c1668e2f89f2493476380110ce2177a6f1c8670fe229142ef4c2b9886289405984e30f361bf46f1807100de0f5c0b18cab18b22ffc66583ed081e1d3415786ad09ee13e44ef89e3130e00c402989391306278489c87fd0fde0d944eb89cf003a30ac5f48bd519e211346268e2e9bc702cc91c80bf188603b439c927d00ea02cc3cd80731f4a0a9c1ea88c120a2424c5ef898712ca27841f691c4988702cc62184e390de138a6aec40f2286005400889e2988728940598c431aba1ce26c4d17916a535766148d31832a09fa695c10d0079343e19b87f10735310e39a8a2501662a5c3cd8c29032606543a78243066930a654b9238944b02cc32d8877240628945e7c7c714021db494a4a2590ee1e6c32d87f110d638dc6ad91490e9e13e452285df1ec228941538aeda36e2d92522d0cf07521052512c5e71ec20b3c166832f1bc60cd2453c0e1114d2756061832c939748242c3498b9262186447ec8fd108923ae362832d0d8522ae455895091830a9c7bc468f8b7a15fa32bc371161518160b189d518b1156e27484ed0949138e6988cd8864b083c03a4289a22212245f1834084bf28ec126425b80c2262c302415386be0cfa089c2af03d1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2edc4ec839b1e5e32dc3f78bf119a7161c529833304123812666c0b3003a21bc47487350dfa2902651c81d097d29063f88a411887439c4eb8be9148e20745d08b1116522bdc6f2873d112929065d38b0d131f0f248b748e9816621bc3e280ed10ee007437e88e91482310c70889d113ae273c65e8c7117d233c43f7898f148e3276614867da266207433e8b8e931f0c444c74c4381661fbc723431186222e9a520c0b310de1bf43f891eb003a1fbc5208a4717972f2c3ff4a4190de1bf45ca8ba7161a0dc43fe800f148123a6059886f003a1bf42f388e91c222744638898f148e30a640e8b6516a6114c817494198522504615cba7161a2ac45388a31137e2d82614ca29155229a45cc8b5d137e2c224a0c81d16ca25045a948e98e7202cc43b886f0fa200747028611057223a470889d9196e29041078dc31a3a3a5492d8357071a2fc605d8bcf979e20745eecb8f16522dd413f8ada979f0d245b84a4193b622744e78cf117aa275c5f489d1197a21dc43786fd0fe247ac5208a471797207451c8ab917422d4c5948b75153f275c5f484830dda33ac3c689cf19e2274465e873d1c4e1b0c2238c1e94832e745b88b4f164a290424186ed0676389a523c81d173129065ce8b71189a1f4a474c7ef01651f4e5ca8b9d174e2c345588a7114622e2c5a78b25206a32745f6823313651f4605987d10fa623a4516c65b0c1a1062474c0b30fa21f4c00e88e9094e1cd451686350cd61bf43fe89d1198232845238a41153e3d143fe89d9113e48fc4e78cf113ae2fa44e88cc1197a2cdc5098a5516722cec59a8b31165e0ef45718afd23c23dfc6d58c4d0eba41fc727856d1d11291e3fe89d1198232842f389c1057233b45238a9f953e20ac5ca4a9f90562c3457981fb1ac5291e7a287fd13b2227c91f89cf19e2275c5f4890713a231c465e8b371426295459c8b3b166a2cc48898b2f15c62bf47bf8455089a3f7c626907f030128b6474873501661f443e986fd0ffa275c5f4801d083227043c08ced0fe22fd41da916f10562ce41de8ae3162a1cf46f248e981661bf43fe89cf19e200743f788e90c6a28b48ba4a45972635345b64a4197d63c247514a2d905647e235cc9c10f021ae24eec7890f5202240098011002a3f8c67589ba91d31f443e98ca10dfa1ff44e88c71003a10642f388e91056263e5ca8b61181a2d3a474ce73166d1f4e00e916889a7196c26985df030628b23e8c01d016621bc8b44603973a28c45c58af315ae04a4301467d97422d946268b991b562ae453c8a3916a645948fb848319d6114c3ae86430dda0bbc91b88ba86932e2c56b8b2504ff07240154277967e2c44138c3b71221043600990b2803b00743b680b304e2043432d85b4821b02cc00e82711402058c5ff879b0eda1da43ab810d0dfa09dc3fe89d1193609fc337867106920ddc00a89e51d9e004c89c8388869319c433785e71dfa17541d68c33081a0d24615427f9eba179477e8ca284ef0074500827102c602cc3cd87ef0eda1d5c08686fd0c2a09345e285e30c6a19c41bb84f904fe3b3c009827706e2260c39a8dbf1b0509de3fe89cf19e209da13fc40d1442023213bc0891fc6004c69f4271803a1f1405982710cb62f3a138c277003a02cc3b48757021a1bf43fe89d1197a1fc413890d510422a3c39a916484ef09dc00e8a0101661fbc3b48757021a1bf413f863523f61cd41de882114810ef68078b3684ff177c0ae91a3032d09de059801d0eda28043b48757021a179c30a8f6104e31bf43f88271094e1cd433e42718ffa274464d8c71197a45946c48bf1236620e46148c0d063a2c0210dc0111aa63b3c1de8d82832f291c2ef401d84360434059879b0dfa09c43f78ca1032e09fc39a827705ea273431a86710cb60ddc94887fd137624e44cd89dd130e00c44c18053003a277c4e889cf13b20dc41e48cbd198233c444f831f20c638d464e903b03ea0efc7f68bdc84ef1e6c3048e050c22219c18b87de832f02cc086821b04e209dc3e882f50ce24a4432d866f09c61e6c07687d30e6a483494883e505ea0234474819724711f4e39c85690fbe0c548c747d18f36285213bc0b304e2138c3cd821b021a263c43587f12292356c3a784f91bc6182470282cb0fbe219c39a8ccc84e3086c076810d01661e6c43787d104ee0f945228739153e19bc33888612522310c17a91af231e0234138807501b6161a138c7d317960a841384c438ce219bc70285d5244e289254fc2770fa2086c07680b30f36310c2d685df235e2a7a621c6fd04ee291408680b30ffa275c5f489d119821ce443787d3043603b43cd86151c0a18447d28cd31c5e310c5d08b3f16220edc1b88d631a7a0c840f5924d219e38ea621c6fd01660434076821b10de09dc52287390c221e6c7028fa519a638bc3fe89d10c2a275c5f48cc10fa6488c4108c4315fa34f40f583c906e2493486783211c7702ec3f880b904a6042491d4e2f9dc62892621c8211885334e10d8e05243a02ca614ccbd23661b14410883515fa112458a419782c2036c2c081970b7a075a5e5c2a11f052a7e8678a47868a161a522c10d0e6a09dc059886f0fe2333213bc0b310de086c3cd86fd04fe1cd452286350ce219ac94887fd139e33c413b837705ea26ec4c38d4d003909de13b8e04948b1e6c4e6c277049909fe10d810d0166) (q (ReplayFast.packedGroup 6 0x13dc12f434984b609e2035c01d00d602cc12d8b3d04f320ac5d2425b8ed214fa0c0ca011dc504a6435879b23ad01ae00e91fe808f179c2f1401d8fa223a40238353003a291c00e80b30fa204a43f888e9008e0d4c03586fd03021ce425384d30bce1ff44eb8be9103a28e453c8ab917422d9457b8b291a7a40ba0c0c01d016604a434187d111d2011c1a9806b0fde1bf42e887350ffa274461489d71a1a32f40bb881d14722d9412d8b5282ef2ab425b8a94803b02cc3e881290fe223a4023835300d61fbc00e884d0dfa2e545ce8ab114e228c45b08b710ffa2e9c59289d113ae273c1b28cbd17d233c48068c4d02ee2d3c39a84d315e6179c11582790dda11346244177890633ac2298d510dda0bbc3cb92370ec218c2094c0b30fa223a4023835300d61fbc37e87fd13a2275c4e789d9197a2fa4678889f02ee1cd40c081290fe2291c31a881d06910d4e67689c107390d2691f824f147229e45d08b65171e2bdc9418b290b223dfc83f8437189a040445d4129830205dc39a806b016623a4023831b0fa204a452380b30fe21bf43f7839f103a1ff44ed889d139e33c44eb8be913a231c465e824f147229e455c8ba116ca2e3c57b928316520dec83f84371bca31343c4886b07da43c47d0424f903a2dd20c0c1770e6a129c03586fd016623a43fe80470fa200743f881291a7d05de03586fd016623a43fe89cf19e2275c68680470fde1f4400e87d302ee04a452341778dfa007405988e90fde01ac3fe89d71a1a273c67887d317d2274465e80470fa23274094ce7519da2702035c04711d21f44059806b0cb6182464391e324ca17740b481630e72074c35a87c70f7e144c4358dc300ea0ea4107835280d701ac05988e919421f4402387ef02ee1cd43f88a470dfa1ff44e889d9197a32dc6fa8bb707363cbc669881d025105de37e87390ffa27444ec8cbd196e291c6fa8e471c0a184440e820f07aa347474a925b06ae0e34094c0bb17b901ae05988e91942011c3f787d1003a1bf45ca8b9d156229c45188b8b16e22e9c3fe89d113ae276465e8be9196e227c6fa806b094e1cd45db8af30c063c9c56b81290c8618fc0e481770bce17f42ff858717ca02ec5de812b0452163437641778392274465e812913b622744ec889f1b8e1a4c2ac896912d622e45f2830b079901ae5b887391c8e3814308820f07aa347474a925b06ae0e3405d8348808f02cc3f787d1003a1bf448880470c6a196c3fe89d113ae273c4ec8cc117d233c444f923f049e129c39a867d030201ac5c98aef170e2db4584907f0b2231340bb86988d73004c00a89828d332d747bf8a6914524624346868b0336141c6ea406b8cb618d433e81810ce219bc03581778bce39d2035cf450ffa276444f923f139e33c44eb8be913a232f435c86bd00d629b45858b5f171202243b98dab05c21a642c7406b9e8a1af43fe89d9113e48fc4e78cf113ae2fa448389d118e232f492989411b5616442b88e3d189a3fb422688470d1a1a2c0bb819b0ab201ac4b58adf0ee62f924a0cb5b16021674573868d0d161dcc7fa81c70a0e479235ccb6f16ae2dac50f8a5f15d236ac7bf907f086e3384744467d8ffa276444f923f13a22e545ce8b0d14622bcc68781fb10624a32127c6fd016623a448880470cb61ff44eb8be90ce219bc31a87ef0fa2007439c824f13ba1ae473a4047922202cc47487d1003a1bf4023873521ce27444a0867d09a6179c61587f1188519f63e880470e6a2504253891101661fbc00e86fd0cfa060640e81811731250614080b28303439c4ec889f139e33c44eb8be9120e27446608cbd1e8a20748d58a3914f22ae45d08b65171e2c445ba8af7250611343b9907f1c9e3134061856d0196060233ec6fd21ce27446608c71172a2c345588a3117162d845798d0f03f622544188e751e96270415c89b8808f244405987ef0fa2007437e85d10e72095433e8683008e267c4a08a46933f183473a4941928220745a949418ffa27446148cbd103a28e455c8b6504b7459494184530eba48dc12d4047972a2e745868ab114622d845a78b710ffa3614229848313a2275c0fe8279246e32f46388d0d1aa23e9c023825a8cfb02cc3e8867d050339d44e0878105011f4e5ca8b9d17162d845a78b7122ea120c2298c750d0a09e233ec6fd12221ff44e78cf113ae2fa44e88cbd016623a43f7801d0fa619f44a049118dfa244439a80b311d2328400e8a40922302cc47487ef1942007437e899f0cb618242ee8fbd17962e9c58683c91221267e05988e90fde328400e86fd0ffa333431a8d83133d333637e80b311d232843f7801d0fa62f2e40e8b9916220dc43f88bca8fa71ff44ed889d139e2f544eb8be913a232f45ca8b9d174e2c345c58b4f16e233ac1b88789001e21ac3f883ed199a18fc3e944378eba10da522ca451695343e5d38b0d14e228c45b08311137d093e3fe89cf19e227444cf8941049e44cc40e8d0e9b6733346c1c81d2261356e3c68c1f0dd933364e78cf122e92fc600c84fc91d302cc4378877003a1bf43f888e9094e1cd46668bf11c221fbc69f8a470166275c5f48735094e1fc443786fd103a28e453c8ab917422dd45948af706ca08ac3768489189134fe4eb8be9172a2e745588a7114622d845798b25062209e469ec3651b652fc639a87f10f8a03b443b886f1c22) (ReplayFast.packedGroup 6 0xfcc0e08ca89b6f032c6db4f3d813a027c2174f2f8ede1b5a795c0cb0bf63eea785c643117f070434644e791ca22fc2c7863f09cd3ade75b8e35000603f47d8479387fa1e4c42b4f098dfe3d2c71a8c4d1abe22e477cc78f04661ba213ccd6704f13bd63b1802c9de71d9c7714eb78dfe3d2c71a8f8b11d536fe3b786d51b7e1b5a757c3b70cc101b623c806c9acf1f946b3881112ef21e475b8e730fd604de3b4887910863d444e082cf17be183477987e905aa3bc425287db0f3e0b648cc89771d82171c128881909ba04dc09e875303d2176405c803a92ef21e47a887691086270464e860d1de61fa416a82d9076a179c75781070fc63bd41ab8fdb104e25da77ac81909aa0a4a779c6170c3227044f9884305aa3b1e3f18ef10ad13ade3f2903c9d5f2cd45988b41158e35d458a4eada03632bc7744e7394c21de44f54e6b9d6e2d5a727c70915ed39064bd829096a3208c5b0436796be2d5c5b38acb16322d445a18ae70f82120c1b34e3b8426496a711c20d1c4527f6064835d13f9301e2e38c069bdf17146f74e3384260e3c7114e2f85260a3c18a82529c2317141c888188bc31ad48f385e09beb1d9c36a86d72326407a6f7c3931031378e2ef85e51ec2464c6eac77d0da9371643f85c10ace206435b86af123607447b0895d141a0b4c3f14dbfa32636ee91680a30ea5367e7fe8d9d995e363255dc87f0b82206455d891a9b1b0d8c6cf4d2388f2154c26b4abb90fe159c69186af028630e426f843b1575246e43f85670d6e1abc0c78f6103a6024c048891b1b0f1f8c3f0876d0f69360e0f58dee9acf1f947dc4d3f85b201d269ec0b5030a03a2688ce3315b5343e4108fca99c3208c5c54c15940218cc28e87e2940f1c245774811803a30545038e410c2620442c185df0afe0614076893124dd281e00e87e5140d335600c89cd0bc9281e00e8725140d334e5198a6112c1281e00e87e9003a1ccc00e8731140e333659c8c01904e2e8a503cc15003a21e45038d671b75281e00e8c1510f2333437e8a072386300408385e716622cb459a8f51090619048d08e2a9803470c0838b31165e2cb46008b34999b007464e8c1499472dc47e68b8a993b21e467689c11e2d31d6008898292ef2d9c4bb8adc988718242db857e9883114c5aa46b980221ae261ac1eb1b39305600e87e5182a49b243ac0e3072216fc43a43679b0e03e41b389859a222612615cae916060db46a34c2988a60cc419780bb03d6335260ac01d0fca4532600c64117f92f2e59c882117412d468f98b2e955b2e7440e8ba094df184c20c4a618f06185c42043cd879a21aa520c35b161d275606589d4943f20ac57949cd8a9213f24dccb71181e2b5a4cfcb8b03922b5a4cec213229d26661b28b2484ff2cd458a8b3104fe2b1a279c093003213cc0b685e492d713c43a649658a1a4a024a0c2cf056124461f78c7e91d3083c92d43cd8c120f32433c7b11de51f4e7b08cc50bb91f1e14c9255011912de30a8e050ee23e54166874e87d313dc51d439d926a0b3c1f44327835606d40a7424389e2300200ec0b3003a090c25b86cf17560c9c6eb837723ad0c9e059801d096e1b3c12187290fe21f1c1ce83270d9e1e6c3b387d2873b007412180b3096e1b3c1ce8baa8f8f02cc36787c50f7a1f1c43387d39b1a411c3a7834b055e1f423e3c7c501661b3c77188668d7b26c44728d4c896f090c59e801d0e4e2d443948af5173e02cc3f78b730fe2120c25b450990de3282271c483049512de593824b9d0a30546714243803a1ca4393805101661bf425b86cf09c618d433786710cd6196c35e85c90ffa273c67887c704961dec50681630fe2090c20683ad1b8606340c88509072e0542121c01304851f1e393876706ee39ac12146bd8166196c33586cf0e4e1ca483c86bd04961df45068e0514de161c07085ce8d9f1de43e344e3803a12dc05987f10e4e1ca437e87d309c6219c193c24b0ef61edc44d832710d5138e37e80b3003a1ca439384b70fe2138c3e987a710ce21ac1f6824b0ffa1b3c50689d102c6177c2f3918b194630aa433c7c504951f4e3cd87671b1a411c3a78ee3055e1fbc3e88fe30022022463f87fd13763bd44b247d1881e449404544e3816618c427187c790de2662271c0b30c62138c12546318efa28340b187d489c71e6c3b389cc896f007439380b30dfa12dc33786710cd6196c271877910de2fac5fa89c10c2e0b542b487fd0fbe275c5f489dc89c702cc25b865b003a1c9c31891690f361d9c271886724cd1af632d866b0f361d9c3a78a151c8e298225bc01d20f202cc25b877917d62fd44e082d90db512de05984b70c6221ac3cd91688d33069c0c18dc48c6318c48b4467d842a38147234631803a41e405987c50db61ef43f787f10e4e1ca437e874f0e9a44d405182cd03ca13e491c808d2486036405c8a8f0ffa03bc4e78cf11b12267474c44b7803a41e405984b722d1180e0d186528a7f13a403a44d38a2e179225bc79b0ece01aa1e6c5df0b0e06c41a2406ba2921d3c05186da803b02cc0358281003904a64e087811a05007600e80b300d604a46eb83a9a3be0dde80b8a0102c62ffa13ecdd70f52103413e90d106ed04a600e80b300d62eac1d4912502521f143de8c3523ad0ea600e80b300d62eac206840f06960e768eb835389ee06046208bc484bf))) (q (q (ReplayFast.packedGroup 6 0x11644a890f700c1228602488ab1142228c003848911e22f9437883c5024a08d2259ca6102521cb485d89f113d212cc1ac8ccd12f2248c3b180f3079217e41c48e17063d1d8e82e81288b8f1b8c2c683408967301c40d905d20f500860948a61217627c401087e5079e2af453e87eb16560d6467589ab1982417407983c90bf23eec3b18660879f1904726402194c204a43968255217627c44f489970042047c3f285c712de25e461d8cf112460f3c603905d01e60f242fc83891c2e19821e7d04d0c823f341e7858f1ea61e4c42b848b07f612ca2e3c12914c242ec4f880210fca333460390dd0ade15cc2f380bb0fd6171c58b50dd9036444c0944ccd999a35ee3208d7a999b2d54666905d175d3336391844321b912ce04188b30dd223fc46a82350006040a079cbaf220e35ea010c2550fca4404064836f039233344b78979187633c446e892321fa413401084b3026203cc02488a117c21ba40ee8df0999b33348808d692227110c82e90ed2289440656e86411af61fac56250fd89121b9a7ecc7eb1519171e1c9804d12fa171c2ef80b7029922ae02488ab08b104be7ec812ea17704a43f290df0ff60d244238a610fca25cc0948c9921fa41744bf8929217543f64b987230886244c876c7252049379e3928de6a1bf2c4c82e881b162142ee55c8baf220e163c3f5848b091242ec59450dd8e5a171c760804d09c21f2c36a4de7888640948a84ccd9bce206c56e4a61999a04a24cac995071121b64368a339466298476e4ccda0ba2d943f28ccc838b071434650db83821a4282dc4b320b6164285dc3fb06b23e82859c039006a00dc8254925908224944215095881e3caa63acc751e560ddc35c4f2b82d206bc6ae4c75881a450c207801518e9357604886710fa2247627c811690f710346ae41298ff60d2443d88790252337243dc7e5212a24743f287fb06923cac5d78ba116ca2e6488c84f710f6179c2f1906f82c6060243dd107157229e451c8b8f175e2dd43f5887b165124763f290950ff60d243f2906f0cfe06cc0db81b90fd618d448e8b75175e2e3c5d08b65147229e455c8b991652446443d81af0bce405427c8a1d134e0bac51780b8a0df1f9483790959622424e40d8b12a0df1f943fd83491e562dd45d78b8f17422d945cc9107223241bc83dc7eb165141be55c8a7914720fec43d85e7182616b44ef81db20de27c442b8789144e01bc7ae5071a18e357a837c359125225fc3528bed067e48d42c7487b86b20fec5fe887b132e27c43458f0b0f26215c3c888b912d21564879896f17aa2adc0028fa090f725cc494897f1fbe1a945f6858f046621ea795c7e5123b206c5d18b9b123a301e3f58b2a923b2d9c5c88de715ba0f242fc8abd14fa28f45bb83591f763cac48e899713d23c2c41c83cb180e1d7c6af863f117208cc1fb8bed124e33043b1831e980f02ec5fe8b550d161a3428581bd1b52301c297852b15f21c0c715491d96ce2e442fc8fbb157a29f44b9891d21f240be4ea831e9c1713dc70581809fb702440b485df0bca145c77e8a970c660ec40c98c2d1d3e13f400d82b29d3f13e4157808a9acf2d94666c81b16cd29fe6668afd1ace196c64e8a7e9a8721fc2e085671032350c7524ccd999a32748378d66999b359c32d8fda8693333459e9207199a0d24587902f19da2eaa6d1c1c906c636346d1802a99db21bc67689c11d3e2faa817d1b5199b0d246668afd193a40bc59f4ccd8692333268ccad31642343e6e58ddd1b1933363f28d0f193a3f6a55bcbd519e21a945f6858f10f708c44994349826e2cf4903882106922eaa13cc5c110fe1cc440c85671a321f8c36b801305a609ec10b413784f204dc32d8ccd04f204dc32d907116622d0418d919f0c1a21ec420884505ba0f8c0c6907b165a1d5c597905d0ed22cdc8d08ab6a0f721ec690507184f204dc32d907b20e1422640c87eb072941ee43d860d108241e63b4903c9a431704690507184f204dc837c65b1a1d408e05488189a3321fc39885671a313f2e18a90229c03028c3a74c018fc238043ed4137826e2ce43f28c009d73355456e4c9795ba372c595495b802200544ad4a4b9496325c742497d8b8e013439b8f3b0cfe06dc0d68eb892ef004400a80131375256e00989e2826f09e4817863512ee2cc459f8b2f10f2417459b87e5026e47e4596897d08a61c045fe8cbd12b504de82e8731026d25de817831b0fca041c39989771f9504de3f58137207930ae5a283b71855417643c87251ce541567ef88eaa05f1f9461f50238e661f6a776c5c30ace3bb2035c76710ee1e6c43587d90e9a01ac2b39192a03f159c2e186f6a01f032c2b842799ace2cf44108d671756359c59e920704b609e2624c703189136a60118da8a0131c146754ffd809a487a2cfc0170b3d3f460dc8fd09a271c9c6894fef8e0233aa7f5c87d19da282478b4fa1867e040407f90ba80d30dbc0344e5f85863e826d4cf531b5118163028074985b05ac616459f9cbe05ca1b6c36d0b3d3f460489054957f1d2455f4dff80e637fa5fcc5fb17f1091e03982469f0715f49374aaf8bd22aba350c3710d41229e30a88a681d701bc0754f8182c6490a532ca650b593df637f88029eef0e7c86e4cc78c2615fa2ccc54b0b31140e04a8cc6886b140c21a486990d2402233dc43d0cf5002616e80089953) (ReplayFast.packedGroup 6 0x1f6c34b8a0d02c6178c8c984fd00363dca487cd05199a058c4ae8413121d333685283b30c1e0aa42f191931ee52ee60108d050fd611bc32e865910fe1c946f7878b0bc21aa48a8488396ce2ddc5958b1311062b72354c767202d11be3f58725004221fc666846f012a158420e8bb90d5226443078f61141a3bc4616c2cb05aa0eaa5dcc5610e4a21fc6f789910c1e3d8450683171de1264635a91ef0bbd11be0108ccd08de1fac68289910d52334c6798bb90c16183c7b0889b18592ee643f8c1304ba2ee410682151a2134b660982a9053e34468b5808c84bb370c1eb856504b933ce7f18977011231fc5f989491435334e35487251a0a21fc2f090891bc6058c506895d0daa104c4fd91930756177435190188d5301443928d0510fe17147088de302c602dc75f8a0d12ba052436a841313f6464c1d585dd1b1e107417b86a90fc12646010872510fe37bc025878b0bc20c5466789910c1e058c2ef4991862a1c9450680751f9608444bd828c8bc327947f1895b200a31fc5f989911d9d11be43f90ed0ece464c8238d2f08de159435785c50bc13336392802102d2378a64ed005002a00440098fe312ee022450d89c509061c2487d4c77854e1dc43a94c3b9baa1b5428c8074985b08546394c2982d20f0a60bc91d02d244940d7808a923b0244049891c982b28c45388ab1117528a65148a69155222ea20dc41b21c9301e18a823f05212ee61558163156736541d842f98fc61f6417c831894c318644f94a5396ca2e645a984532215087610e8e2e93d325b42ac49b5844207ac14640218fd200824c5c973160125fe2f28ab30bbd25f61ac836115bd25ce1ac833e92a318644e08a5b124b084436b421f85b2087a46ec2dd07d511de29184769157262c492480d88c61b52404d22f07551ab63808c288aeb13dc2f1441f8bca058c31940218fca008206cc9231aba3f8a024c82316e1008606c8b770042327402440d98fca0362194c013232903660108c9d22a21fec1a48021022e1f9406c4117855e25e4841879d002605a41d885751b8503ce40d80f281b3008464e841f0ff60d243f589791156045c0b586ad11ba024c4be897f01b225444048329101a23041d68319182a31724a8c9790d5a024c0b5897d12fe036405d8e4300e613c48478dd10bca1e242f38635136a25ca08bc8ab0ff60d2401089790fd6327420f8d7709f2254480a80930bce2a5c08b8219063218d44d3918b1b86423c2908789148611e42518731182a202452980bb19e625ce5af8b5d16ce2c6460d8ae691571fec1a4802112f21fac64e838f017e25cc0b586ad012625f4455897f221a390c05d81910ed613c4847895f0bca1e242f386351ace26d62b8896f18d633c4079881b192d1ab60b5841d00221ab41d680091dc522ae0b5809312fa25fc1958f79134e22aa4bfc16b01723c4c616497d81aa042405c49738ff60d2401089790fd632744b98d7692f31e7c156908292e713e40108c9d0ff60d244a88093202a045c2f38635134e370c12185210f12290c23c84a312fa163c4bf899713e203cc846868d1036072456e40f381e62ca24a8c015083a06040388caa92470ddc00991431e5523c64d3841c865305ac6e1832909e202e478985e491bb48bc10c82d91ef122ae0b58f5d224a17941d184f11a59107e3f2841e915319c43e848a18ef63a9a436c06f042a25723b1cdc300ea058c358441f8042107c3fd83490ec64542409c56309b5107e3fd834900421d8c3f587251de643b43b390170dae083410a88131956370c03a841f083a269c04580d91859204e27884630a4242b23c5c72d1c651e0e6e18e430662085406f80748ec7334c1ec886d09661fac3b1883b0c2e18644e091d30556390c0b58f791026329414f90ff0db91d8e1ec809914b61e0c3c2816318b2329476c82a90e27305c20e44b38ede474c094c6db01da1b5a010c7e500422ddc3b1804990362dd2010c12900421f9402444ad903a2e72024cba320ba449a010c1290ff60d24010905d009212b43f28b90895b1e24392878b17161d9c77986d7202e1d343a78249059a05a474f908f1fb6269c0db8f2280931f9402443cf9b6a1e5a024ca61025241741e7881b16261c94603804913d225cc6f38722879f1fec1a48129004241743c48baf220e1c948c08ee121da1d9c77990170dae2ee43a789e508de27ec3f58fdb165225f4688402180421fec423834886df0bac15940498bf20e243ab84ac80431f9485d89f100422c4c6bd87eb15f50086094802114c242ec4f4804920ba0dbc5d78c070bf20e243ab872509590dbe40d8e4f079d012653090bb13e227a40948763009203cc6bd85f907122d543ab872b09590126603881b20f500863f2802121be04a2010c129217627c44f4899714c2008402487e506dd12b61e486d7095a1b521b7c72d20ba12cc1b745c790362ca2259c0f3079217e41c48757122643b436b84ad888607ac3918c770cc10dbe4558d4d17ce41ec2fc8723095a1a2a024c7e5004242ec4f88997127e298409484b32202171c0e4836f0192095435d87fb114225e446e8131009222a44da87128b8f07241b780c901f200ac82d88d717aa33c42e385929143095435d88a11157190460348a19aaa17dc6b48db7193207241b780c91ea623c409888ab114238845e948f191b2235c6608cf117a6)) (q (ReplayFast.packedGroup 6 0x20744c74c9f8ad21f723accba5172e1d645d54c9d973245849124c738e161c3457248c19c0a18442eb829f062615a446083ae98b3071c2154c519d2a0f5416683b08fa300640b587d10236304c2bc80b888df103c0b4846e97770f245dd4c4b93223aa2622ccc70afe41248689124985b19bc338801497772eec1c44c258176179c2c1425f8cde1ec412f499b8022005401d499183aa062c0c7858291530ddc454899b1d9e05ac4c849119222354a5e8c0d70b092a2e6ce8a8a97832cfc5c78b2915b62c447568b749773072407c8a06957720841c48afc94ff0e3c68e4a5d8022294e0098c50940f0cfc657903493ff2e1c5698b21166e368c5b649bba4ae161a4c8c66f193d25ee38d890e92f313e454d47af8f5e1d52279c5e50bba0624279491b82d2103c456490f8f4238a2460c0090fb922b6048836e91370fec594436f86de0eca441cb09102f2db45908ee915a520265bb8b1316563ba456e47bf9d722d9a3dbc2a70eda1d3a269c16b09a6304a3c3c0711df51ab615183b089a7134c44d45e18fce0972237c11903b206ea17fc641189635ea12ec7e504b90a0e43f87331bdd09e62a284d684bb1fa40744137915a0eac1d982d524ed03a601087fb026e008407485c110fe1cc42b388190fd609e412e8d431c22196448d42798b8e19740d586b684bb11bc01080e90b821cc443f87eb103234142b382791576196432e8ea50d5a1cc476082830bc21f843f182ff04b909e6398887f1b8a196432e82790efa28347b081631a4215760c683ac88df0084074873110fe1fac2b3846f0aba2aec32e85c79b1e327420e455d8e62371432e855c88df008407485c10e6221fc3f588191a0a159c237855d1576196475285c70d5b42240a18d210c16175c6b045c78e623b0414185e10f3e1f822aecef30ece09e228fc65d1eb9128e276852688e739fc5e0845f011d11be32e8c1681d300843fd80e9026f04dc53f43039a4a0c0c5a5436d96da2d2c5c98b2124962bba006c00d172903a6010847301d234144bc91508607281c5c94285855a281212ed09f177103a612e846f0042341443f828501d211cc3f5851f0f7e0db420e91250606182c3078dc3101231ca1b6c7b701da1efc049836d09461ed40d581172406290c8658dc3011623047b0451f804211bc12e84730fd6341414280e90a3e15942b0855d083a004400a8013200a32ac8e7455d9b8605a461483b10c1e3d8491782a711360aaa28fcd0510fe147c2ae841d224a1a6c18187df0c16183c7b082db18e5157643f80930aba06ac86586b70c16183c7b085c5102e226c63982091c9115760b4869b075a0bac1d987df07ae3d8442c92788a3f045c901890f1b8632ac3ef9047083a0c64460808a88e70084682846f04ba1fac529881b16ce2d545cd8b2b16262be41e4897d1a8d0c0e4c885c50d5d0a1632c865d215103a612e846f0042341443f83030fd603a420e809302d2147c3da891d022e11cc62e808b050a3d846e188c08a3f3fec2b28dc307622f4416889ba81d3008443f83031c221fac12e846f1a0a449434d851f06da33cc2b08ef10f3a264484f8f6101d2091a28fc51f0fb6370c6558787213e0b6c155430384ba11bc0108d0510fe1ab484487eb21ea0c0c20e809302d2177c2f28f610d463fec6c387b50e960b541d84303a24a1a6c181878906da15742b08ef10b8e2642356c25d00423414237887f0b8a1fac40c8a53103602a234dcc2d0631171e7b080091849157650d86b914ba02221b6c093182e1ed2181cffb0a3e1f6c2b0869702d2058c50d801500261ae4044900518fe3b3c500870306da271212ec0211a0a21fc3998def0096097432c865d21520c542ae838f10320a4434d83030fc115760108d0510fe1fac3998def04ba18d432c865d21520c54025846f0aba0fb46c78c4505fa3f2c28f828d05b601d40b183b1076a171c441455d9a0a21fc18a87330aba3f2c28f86ad214a0ecc156909e84bb008443f87331bde012c3f58d0504ba024418a897b071e0a441498c450472083c892808d1ec245aa4bdc25d062a0244010887f0e6637bc02587eb08de34144bd8d8f188a3f2c28f828d05b626ee7b08f5d0f0d25ee12e802110fe1ccc6f7804b1a0a25ea4c3cb61103a2d924bdc3150e6615747e5851f0d2e1ab60b1807511ba33ea34bcd610bbd1576048809505fe25ec1d983ab0aba0a3212ec02110fe1ccc6f787eb1a0a11bc34b838f1032316420e912513fe083c1028f6122d6260c4f189bb130e09743564c59812605a42ef8f610d460c5c6c34697804221fc3998def0fd6341434b841d0bc215844c8860f1ec20c5c77882d1177323741d546978042024c34b87b502d21ccc682887f1852183c7b083170fb627f616888dd0761243e3b685b48d2f008434b83ed02d2024c43f87331bde1fac68285df0fa60c5c1538d8707621a8c1da88190b8e02a60548b128b8f171c40d8b7516ca2c444fe8ada8d2f05a443f87331bde1fac6829125023206ec0e690a488df008443f87250fd611bc32c865d17721a5c679890f199a363c17b82fd199e1f6c3be8c58999b33340b18d3d141a091c03a85651a2e333a666c3ad0766370c1798cce921f1974392887f21121a6c4878d8f193b0bdc3f0469797720084237865d0cb218d43f5872510fe38446fa8c9d121e363c17b87e1199e) (ReplayFast.packedGroup 6 0x35de2d691bb032d352e13b8d430fda488a13bc7e50266096c6a187ed003a1e6c5d08b5316ea1c1424187fd13ae2fa46a5809104ee35a63b38d5b9c021b5a13bc13304b61fb45d08b530e0a1f9400e86ed04ee024c099869904b61fb45d0879b1ab62bdc1158d5d8fe22ca213bcd430266096c3cd815d140241ac3a685d904ed356e2f287d51ffe1db418b87dc9a971f94099825b0fda2e845a987050ffa276444f89cf17aa275c5f48d0d13a233046a18b3f171e00743cd8d4b17321d9c7798d3b0dae1d3c4f28fab13f5352e12d8b5309061c1453c8ab90e7621347f786ed04420bbc6a589e50a522f143cb85e7138e3c2c0414d4b96a61c1453c8ab914722c446b181eb12860c54146828b0086012c1c38da1200e35245944d4382661a64685c79b19e71edc1264cd5842a3e52667ced70bbd327e30987771a151a663f281330d3209f428491fe94bb0c0c38287070ece4264572469994ba04cc31a866b0fda14246678699193e45e252ec66b0c6a04cc3f68509199e1a6464f8a5c999f14243f68ba10266488c64fc6710cde19ac31a837712ee022410f8fe295071fc463f4a5d843e38da34ccb53043e2dd22dcc751079b0b2c3ee423f961609c459c421f8e0a3d62099c7ef0266087c67987e523be04cc10f86090bba33cc3f68a83102216e489d887714ba15942b08df90f920f3403a878910da1fc411f8d248b732a0c099821f0c121774643887714ba15846fc83cd0f521a6435985b91dad2a0e099821f190e05a430485dd10ee29742b2856109fa2f1c537c40d1ce1297643b8c870c121bdc35a85b923dd087e10f87e523be04cc4378a6e843f1fbc10f48c1862e083c149467d9a2a2c8a10fc21f0c2645a410f86111c0a18543f2867d0aee15f44608dc3048e314474a8331081e102c05b820f03aa01448ee48c1843e19f43f286130c22381409987ed109a007452e83ed08162ecc46088010c6211944e7822717aa2a0c7998a9f82d6134c66a85e50a7a1f7416582d51ef12a0e5ba8b291622277c774897302d62b6c077808694bb1fb43f2801d0266213489287f1118218c42328227233919f63f2821f0c26184470281330fda0074541840b14ba370c54f86310cfa1b7254fca9f100234941ab90a2953f275c5f48c9f095a20745b88b4f172a266459284831a962a7c7464c9f97422dd45a98b291732120c1b28ce31d1a2bdc54fc221062e4814107828d071a012a52ec7ed0fca007452e48c1976620044eb8d0d11812a0e3f687e5003a1fc452e8dc3048e0eac071829f059a0b2c151804b19f239b252ecbb31002275c686884d1baa230611f88c1095a0c0c0bb8bb31002275c5f49253139e33c45ea881d16e22c3459286a5189a3b4c1e749bb93921e5a460cba114722ae45ba8b53174e2ca45cc8303153d08fe4eb8be9047e12b440e8b71169e3fbc5ca423f97422dd45a9830319d5087e3f7850922d21fb43f2801d0266177c2ee8163043e3ef48cb926b141a089e10586d6843f04cc2ee85df02c61fb43f2801d18761f942848e470266177411f85df02d22f1c0b18c130fda007446087f1043e0fb4529852909d214f403a82b9044e0c5c42e87e086071bfc3828b4a844f0c0c11348c18f4e294a10fc7e50a1204cc2ee85df02d22f1c0b18c130fda00742c3857f2022050409f8a5309d214f41f38075054635541d5821f221d218652d807510920b6436b4859874e2164424423f8fde1fb43f2801d0a1204cc2ee80951bf202442ef8e47032e1ea404a840d02c634b41d588dd07d61e1c1898c9e826714243f291df0fda1f9400e865b0cde04cc30885691c0a0ae430a85e70a1219ac31a89bb05c21ea418988c118021f744308009141a0b4416d8307199e1ff44008e5506ae08fc5418d2501c60cda4ddc6710cde26ea460c65b0cde1ea420688c0826704cc68849bb985a2972431cd93043b308c70a41338a121f948ef87ed0fca0074099886310b6196c3378d3b0fb21dec50681631aba26ea099c66f0cb61fb43f2801d10b6218c60087f10a1219ac33886350266110c6ad8315011225dc382912282671fc43f687e5003a1424335865b0ce219bc31a8e470b0e15fc2e781410266038409f821d1a85356e18187fd13ae34340bb89cf19e22fa44e88cbd1ab620746a58f2c9acf20745ca4d5d8cde058c0c885e3156630b427e4d5b974228e45ba8b53174e2ca424187051d3a33ac81d8d5a93bb2074592421d843a15a403a89dd1caa0c5c7208d5493bb08742b48bb31002275c5f489dd131e355618b829305b61f7210ec0730f0e351c10e8303131d352e5ce8b71169e492c5794d4780260aa48a183aa9a872e8451c8ab916ea2d4c5d38b9913ca2c4437f8d9309063a742068371139e352c7468cf10f1a088481d8355183e2ca241ac38d1b910ad61de82b5104220d45538c8e9a5f2e64588889515ed059e0b3897e9a4b3cc44004a8390022a0c38590d29a2f2dd46c68b288d9b1b340764d118a1245a2679c87114dd334e78c8baa999f276444f8d891e3248fc51c8a79171e2dd4346868b1e16071c2ab8f68976b330478c916717310ef641083bc844f1ff44e78bd513a232f4113898f931e2ed2113ca39157229e45c78b2916ea2d4c5cc8b1115ee2fb44a186c70d421a941138451117533368b7881d16522e6458889430891331e20690d0931f)))) (q (q (q (ReplayFast.packedGroup 6 0x47442a842db848a03b43f2802d099a16f426a861104f2160416d427989a605ac13c85e485b703b401687e5099a09142de84d50fe218542f3850905b516060b4840f1ac10b6e2de81d50652157c27084d7009a11e424c82db0fde0e5c05d811d02950b6e16d8bb3100227446608c9d1caa263c5888ba112862bdc61e8b2889ab17742ef8c1302d22f1c13c801309fa01044cd856314f509e62af8278848b14241229168860f07542de8da0822334944e78bd502223c6468b4245825a381418986150bce1ea43f2802d099a14243f6840d0fe20a7c18382211baa320c1da800908261f742a982450732311426a829308222e345878bab0eb22b640e489948823395466642458b7a161405d824505b72c3c5d5875922da2eea122cbb310021b044e8804d1982137464e847913fd04b60768c87005903b63f2802d01da19bc3388011048a1ea47c7812d05b6331c2f386350a12160420842db88ce41cc6e8927302c201d418982db1e691606076812d01ba1f94284802d0cde19c400887a90c6a13342d185e71c0a331c1898d5b1b621f741ab8580852b0b443ee412d825a1424076866f0ce20a540084531809a0a32266c71d00390ef65878b3d172e2e7c2988af4825b19bc33880ed002200b4122846720e6058403a8313025a3e3c3d49273098e133442d87e085530ef46974295998e45a2122c0ed0cd600b4122917b01ba2edc2eb80b90fe23c4a122c66f0ce203b40088245198e179c31a8509005a1f946a58410848b19bc0768671002204b43f2866b005a03b414a85090b0e02ec09b412d803214240b58dd1081a0eb43c384fc81db19c43378509005a1f94154844308d611740768dd700ce279400991a70d72010437f87a1011103b601682a908ce117409686710cde19ac31a85090fca1ea404686991f06243c2f386151c0a0c4c14e8d5b048a03b43ee90af14ee132c3448410921f19bc338802d08ce117404686991f061f9483985a30fe216545eb8d9506610aa6338866f055230b400989c50cde19c4284881d13c91e863d0873f8e3a1bea154c12d005a2edc3f286350a120aa42f38cc7082116062a985811002334a2c0c9d9113e3c642c0441199a6044478c8ddf171d0aa60968587005a2edc33587e50a120aa209bc7f1026e09fa154c0bb0fe2477c09bcd251e622f3a096c6710cde142401687e5025a110c23581371bae27948d386b90dfa1bfc4878088826f00b4096845d08d61f94284866b0f52023409b86151c0a175c2be8313053a091420890af05520e645ed8bb5124e27446928b3d16e61cfc5934bdb86261cd411c8203051510462068ec4848b10441228306826f04b4016845d011a142409b916920e640443d4802d0ce219bc2848d4702c623741f58313056f3cd42c14137825a41cc016845d011a3e3c2de813724e50aa62de8a7702961a240268396826f00b42de87a90ce219bc33585090fca10346a38163055223741f590af026e03b4189824504721f741cb84cb1d5104b6338866f0a1204b46168a52825b19bc01682b70e4e33f436c88a11baa16f4702858720222f6c2f184fd0036085c70285870a1245a418a901101761f94284866b005a103466583af07320bec09691de856f142415b9168980f0e1c0268c069b433ff41cb814a856f331c15b4a47948e2e524ffce8d15591cfe6c68ad88d83395487389d1198245bc64e881d12861b021e6ca8920a62a1215bc66f0cd6142401687e50afe1cfc1e685870b7a01bc05d8bdb030a178c27e801b15660adc3f691ff0f5208fc20882711caa439c5da89d084e30c546ec423f847e09c437f89fe9b3b477c6928bcf93b232dc5e74d95840a0e6a16dc2dd05b637f26bdc04d1d4913262648b089aef19c433780130f66285210ec21d0ff9345e68b8b3e9ab700246f5425f84be42540084d4b8b7a2f4254dc09309ee2a6a6a1c399051533ee8b68bb3161d09c6138827f971a2cf45938b731b462b62138c7fd13b232dc5d9827f04e22c1c5618afb02662c0a667c7171ba9321e3478cce9907103467d4abb9a5a442240bc6db0dfa07ac64147d1805a16942de80170fa11f1e207816905d51b065888449165104ce0e48363005504b669289d9196e27446608bb30e5e0a2c14881eb008604cc1918b03158603e409646999b86351a286c50d0a0e1a2a2c0c68b171d13ce24b844089932c842648816879b01c4233873e852b035c2de858082672c7c66f8ac4805b1f94016813304b62eac6a191b484ef42541a5402d8d3204cc3f687e5005a18246438bc50b5a1774278879b003a12846798d770ece1f1c6ad402d8d3204cc3f687e50f3600746a1802d079a09dc3b38ef3204a21b477086d70e9e0a543ea87c701450f3604984a10c2a38143088a011f4a15a43ee82cb05aa0b4c5ef8dfd011509de0168d4302661e6c34c8d770c2a38145008d7b1f4a025427b84f3011e1d4406e80a3238d00b63f781330f361fb43f2801d1a8609dc34c802d0126128430a8e050c2228042b483cd0e9d12862d685dd0bbe13c40ae8a01219d09de3b38ef31a761b5c3a787dd01460c544fd402d84ee04cc34c825b1a861fb46a583030ffa27444eb8c9b1a1a35ec5e284f709e6179c25091d90aa636248d9882115fa2cc4241802d15761b042584d7b9a8604cc34c825b0f3635dc30a8e0514023e94512921d0265) (ReplayFast.packedGroup 6 0x7840f8812d9f1a2f94088d0f30d1503b6660882f118a020c78581a10bee41c2075c9c10bae1502016c02d01d6196c43b91e281d704dc70280ed0f3618545008fa524ea044428480eb025a065c045839d0e9e028c6fe40eb826e3814076879b0c2a28047d29275022203ac3f2802d099a07bc2848d0b032e022c86787ed23fe1fc4668874f04a62ecc05182cb1002276c44e808707320a2c15a8a8e810f0424043419781da1f9401684cd01d6044409b8d0b0a121e6c70286151402065c7d28a24832f157c27b85b8826f03b45e2811101d61e6c250850913ca46c4096c0ed01d6342a088c02d01da07bc0888615047d044607580ed0f361fc41bb8091005a07bc3f285ad0bbe0d1408885a3032e160c0968161030e02341988d95066904460768377012203ac2ef8345005a04dc088816d8b4a160a09bc0ed06ee14243f291fe822300b4088850901d6177c07685ad0f361fc43f6837708d6110c048834503de05b42c18d25025a27444e78161197a2f5404684c925221d5c70a8bca822303b41bb8091032e03ae338866f0cd618d43f2802d099a03b43cd8509022203ac6eb8c2d1c522a1c12489e50026266c788813717e6038c2de8991029104de009899b1c5202241be8ddf039220044e889d913b632f444f889d0d22154c26d8ea5088611ac35c8e150eae20dc79a8309085d03ae07680eb01da0ddc08887e5005a13340f7879b0a12168c42d87f1038603943e48583088611ac26387d90fc239dc3ab830907361fb41988a8f076a37ec0f58137167a2e7c59389f715e904de69289d1104232f43648b36825b280403a83131e690446076812d022203ae70285d501d504b609685090ce219bc8c74111805a1f9426680ed03de1e6c42d81c3114e03b43cd802d03de1f94266885b03861fc4284812d07ca044422e846b0ce2075c1cc81370fda02349488757043639dc18a823909960a4210dc2a90779070e500807506261f6a0b6ce5b114e3f0c046412d805a044422e846b088619c4337866b0c6a1f9426680ed0f361cec28485d104fa0ddc491825f18ea22a45418e29049227947f1808900a600c449c8fa903860d941e489cf13b20874831844919e2227c3af8761077e3fb40fa8d5f12c62f8424484e6822319c433787e5005a1334076879b0a12044409686151c0a35dc25b85d5140249d407587511bae019c4f2899b01460b2c146821a825b044433587e5005a1334076812d0fe21fb4812816d0b0d08fe500924482db02ec11f827e826f0584801412d8d1e00b2088c6710cde18d43f2802d099a03b4284827d06ee248c12f8c2d150609244cd804106ca200426d84dd13b2154c2de889f1ae22fca076c12d026e18547028611005a03b422e857d234a00b43f28dc30fe23a5462887c70662083c104816b03aa0e6c01d803d0d1103b63f887e50a1203b4016812d176e1fbc0888cd281db00b40968bb7026e184470280ed0fca13342848dc30fe21f1c64182790fde05b43d38dc3190605b42af82a31d2a356c16987dc854702ec2bc830709c105b634c9194826f04b407687e5005a13342ee85df0b4604dc1518f830b06133c3f68f831bf2024c016846708d61f943f8816d07360cc452b859482db37e404a809302da05848c3820517ad05b603a816d041e0c5c00b8cf885471f94096802d0b4603b409b87ef0a12119c8cb926b0fe2370c1048335065e02ec16d4137825a00b42d180ed0bbe1f942848587207202ec15187a90f4e04dc3f2816915062fcc1a582491fc604cc65c8d14854704b42c380bb005a40e42d187e50a1204dc096802d0f9203b42ee87e5099a30ec07687f1025a161c05d802d20721f242d185dd0fca133428482a30abe13a42a284db00ea370c183c04f240a0b6e1ab8d9c85471fc42ef81690b0e02ec01690390b461f9416d840d1c520a8a16dc7f10bbe05a42c380bb005a40e48bd85a30bba1f943f682a315760a746e1804f0ac6156c26d42a397e61ae41a582491fc631fc0448d93197204ca14ecd2d15760c5493f91d51b8509160268688825b3444016812d08ba03b428482451e1a1ea43d385e509a605a45294245805a04b4233846b08861f9428480ed099a1fc412286151c0a15f42c0834d060e1fbc14e83ed0fda0b6c8ef429d8fe21f941cc802d08ce1604702845d08d61334284912505d617643f6829d0652157c0478551054613046aa8410853b0e640468bdb053a10421a6c7f10a121fbc05b811d13fa2a7a15bc7f1224a1fbc08e424581da1fc4016812d08d6110c3f28509099a17742ef8df90a8a1fb40b481630abe1fbc05b824520220adc1f682db171a2c3c5d58b7315b22c9c8b68bb885b72ecc69289d1139e32f45ea888323b612b437f8f2d1e0e26e215bd26b232e0a8c01683ab05ba0b5415b42458b7a0c1c26f80bb009a442c8ef8bb31caa1ffc4e88cbd19820d3464e412d8a1245a4076812d0fca00b4266863119a104b612280ed0fca00b4266850905b604b430a87f10fde09e424987a708de0ca2249c7e5005a1334076812d0fe209e416d8611048a14242c0849284f3142401687d104f1124e1cc8e050c2a1334194855f092613148244493809e136c24c849300820a8c208c41114e62c3c5cb8bab0eb21b445cf89e715e9104672a8411076a263c1d583ed097d13162af83171aaa1f7426288dd05a2)) (q (ReplayFast.packedGroup 6 0x22e4459803b11c6357c02fc0af00bd0ad61b4835f06d62bdc588829d906a2b6a10ecf970dca0d020e1c7ed001a09fc408858b005a07bc170884d0ba20a743f891690e76070c5e5821d05130a2437f91b2851342348d987fd13a231c4391845508a617e42b889cf19e24134321863f1932276444f8bd513ae2fa464d882107962a4458a8e8911260d940608967049f093c144421d957228e453c8b8f167e2e64594863f0c861bfc1e7821c8547271c3cb429d84fe00b40f78aec84ff1fb401681ef012a00341bb840d04fe007414e82a305521b546fc8521083d0aa6506877b02c61a5a151c0950bbe17740b18df918750a761bb829d155a1bfc523429d86ee0b8401687fd13a2275c4e789d918e2326c5f48cf1113e2ab49298c4d053a2ac45c5918306222e9c5ca845308aa3c2c1e58893182a25b40e39170853b0ddc556881d0ffa273c67889d717d2313492989d118e2326465e840d001a1ea404882b70fe244941bb82e115722e3c5948b9904be224c5de88b912da0a3458882970bce3e342ee8437053a2bda14bc7fd13a232f45cc8dab157231c464c89d9113e38f42b8845301763f142ac8693037a071c0e48d5f15b610dc57b838d1d790a366d587731b6e2f92145c7fd13a231c464c90ef1abe0b241628dc084ff07bc1bb827d805a261a13cc95d042201d212fc6432205093e321858d01fe1bb41278be281db1ea400e80ec849f113427340eb8ffa273c678904d13a231c464c8bd513ae2fa45c48aa5166a03ac2c78f97189a180a11ccdb71e1107be3f6800d03de20443d480ed90de03b417b87db14c2106210ec365100a275c4e78be917aa43f46a441ef801a103407641e18912122c60f859081db1ea4605405f877210a415d83a0807722cc466880113a23304638805f0bee37847e780cd03ba358a006c02d0cde19c4006803b12f6097201dc6710cde00340098c2d002209243358fe3005a18d46eb87ed01da279489c8a83005a256c04480130022010401d8d1513a2273c4ec8c7119e2227c3918d4d0d16110c4bb8553003a136a076c00d0cde19c43f680891bae09240768339150503b633786710cd63f8c0098c2d002224e402980310c6a31fc6768ecf06be20044e78cf10b22163c2458489005a256c63f8ced1d9e0d7c40089cf17aa3e8408089d118e236dc4ed889d13b2227c67889d717d2330465e8831109a17446a483f712221b3c0768f090d7100363f2802d0c6a19ac00683770fda0d240f0801d0fe2070e5768e9905c208e45e581970072122c24481ef0ffa20043838bb3038629720f7c9d1139e27646388bd5113e326491f821c832f07bc3fe88011b721c1438383651b1220840cb4239966a29545488b39167e435458a8d1513a227640f78c71113e122c24187231e161a2c449850d13d108766a4821b90422ca20f0c25b001904b63b78f2f0d9a1b6a075c03917122c7c24584891a9100363f2866b005a1fb400e800d01d60d240968e99005a2d5c5988b6f19da1fc45818bb316360edc40083ef1f9227444e791c5159a33045ea8a1f009a358c5f683151369070e4008db906ca065c4108ae3158e301c58a419795ee2b6c6038b28825b04b40759168825b1fb4335802d01d60d24170863519da1fc45d98801139e04b46788a3115622e7459d8b0d164a16441f780ff156d04b601686350f5219ac3f6801d01d60d244378ced043a003425389d1139e276444f923f1cca04e40968cf10b1e122c8268c71193232f41708e7d1efe20ac0e18b36827320ac59a412d9ee21de444c40eb81d6477c075866b03ae00b4075840d001a129c33587ed003a19c431a812d03c2086c09c88010ffa0d5c72a83150fe2349408e804d1342230414982fb04721d8c1d58071065642c209cc98705c227444e789d9197a31c464d8cf1113e32642c78591209a48fc0cb84ad103a2e2c5ca83111efe1bfc80683cb0271065e1708ba717422e3c5cc8f7f0dfe36ac6ae86ff091603fc0808bbd12662f943ae8196843719c433788a110da1a643b1412d843600b431a80eb130e003425382e113a2273c4ec8c7119e2227c2c78591209a48fc423812d0bf21c8c345868d0a1a14ac2ac819b179904b63f680eb005a18d44c389d118e232644e78cf10b1e41344ec889f247e211c2c88bd505c22e9c5888ba117f2122c24487f1165203fc0808c1f0259070e37f8dab0ee601845f2896d177a156486d400d801a33b48b4800d19da477c006840d005a33b433587ed003a19c43378635049e36cc40083571c46070c66d83ab076602346e185d71a761dec23184a28387103417d82f30fe2349463681c2849f36cc3fe823f86062d340f9c70b172500360f9916903e61fb400e87a90cde21bc60083150fe239cc006421d9cd22d820f9c0eb23be07cc10dc8010fe22eca0f9c0eb0c6a19ac3f689cf19e245d43358635103a47d412740eb881a03ac73a41ef939e33c42c78e9883c31ea4206816b19b60eb41798dc30ac61f7400485191ba1075e1278b70801b00b40eb81e1072e07bc415800c83e330ac58141ef80a219ac01685c90ce219bc75481d50306062c038818f1f5a178c5f88a7683c32cf459b8b2d230a36120ebcb63165e2d745808f5f15cd070e02885c91d5207540c1855c832f07cc6e0412d826e24cc5de8297025904de2458c7117f21a9407f8933177a) (ReplayFast.packedGroup 6 0x319c716410d86be3ea44e889cf197a31c46608cf11c6a36dc7a582c504be22ea075c707100500163f2800480bf462c155405382d225fa018c77d0fb900364c58b18800b1fbc0028031001a2cf412d91fc807731c4660902f0add003601880050076003402987b109ee0fa43aa8a9b002e0ac2029c7f1000a014c09c80311d3203ac0168bcb001a20442e88aed00be208459a8b151a2a2744638819680bf2e3c59f8b29056a017a075c0050062014c01d87ab0e2a35a2029c7f1005a04e401880050e7600ec42685d10fda3a645e58aed00a62bb4075805f06ca086a02fc80113a2273c4ed8c7111de2f54678889d1932086c16482c504be0fbc74182c321e20cfc1198231177a03fc470805f1f81014e58f8b870dfe014a075cb35142629545488b3f21aa2c546a98b3706ca34540cc86ff1bc227444e789d91c7a326c678889f08aa0f2c1628ef501d60fdc5de8be505123dfa075cb3514262a4459f90d5162a2cdc68a836513a2273c4ed8de118e22f5444e824e81b307ac75740538ffa273c5ea8b8903de03ac1b282a88063001401d800d005a00c409b805304ed00c6002803b001a00b409c87f100620364029c7b109ee2f0c2f28a9702c6090c03a4031800a00340868865006213dc8e5875480630434207802d027200ec00287ed13ca31fc00880150026092489c840f13ca00b443d8d1513a231c4391844306ca0fb44ed889d21e2273c5ea8de10022004c00a89390062014c00e8ef50502409463a410d800a04343d88867178a00241219050821b04e40068005005a00ec3cd8c1713ca28141538f5d021a090c319413984b6001209bc8ab2426217476d413583c6094a060c8b11abe222c09a80ff2101001609c91df0fe204e48b4813903ae04e414581390fda007413e80c1109a0d9440089d1139e27646388cf1113e0b2400288470bf21c8c12f8de1088602ec2cb881d173a0b1409b870715e63bd458682130dba1dec74a413786ca378405d880113a231c464c89cf17aa275c5f489bf161a04dc0edc3f7055104de1b286bb177a22f4449894f13921e5c87e8eb1111603fc804834108b208ac2808af304263a52002c3651002273c67882c917aa0e7c00685d115722e3c5d38ba1051a04dc383870515ee2d4c14b83ed0566179c60983e703b600141198bed06862c4407c829c800b0d9440089cf19e20b2455c8b8f05661c1c57b825f058a27446388c9913b622744ec8cb717aa26dc5de8005121624347c68bdd0ae610d473382b7106a1d0c58886e117d90ace1b28801139e2f546f08005055308cc19e400586ca20044e88c7113b6227487889cf19e2097c1628c9917aa33045de88c91a8a303c0028007019a431c7e04297a24a0aca09bc3651002273c6788b8f04be0b1455c82c913a231c464c89db113a276465b89d717d226dc1cf800d0ba23be45de890b121a0a5c1f682a917ba15c401485e71f1a10d460983e71cce076c15b8743026e2c448e2883515ed0ade17182bd08510aa61b2880113a231c44ed889d21e2273c67882c504be275c5f48ef9177a232464c8bd51a8a303c00290fd026e033214bc2a90daa110c71e85e71f1a0ae4935428d807600344f2891b02d2103c1d983ad0bbe07940ca895c81830304145c9dd1651030655685d106ca20044e78cf105920a2c06086ff1acd03061b2880113a231c464c89db113a276444f89cf19e22f544eb8be91936313442385f90e46378440e8ab1172a26fc7a583cb08a636a4060824fa1e20a02060c365100227446388c9b0bf20f2c7a58ab11bc2273c678825f17aa275c5f489d907ee3fdc60a890d0182093a145c3651002273c67882c913a231c464c89db113a275c5f48cbd155a0e7c0068ab9171e2e9c5cc82c504be1bfc6d58ef9177a22e4146828b16220b6c14b83ed21e210a472f82bf0eba370214bc09312d22e6437f8ba715720adc14b85e71f1a177c2ee82b902c614fa16dc03b001a279448d8169003625fa159c2a908e50a0664d8c711e960f2c44888cd067e303c07f80cc82731fc409c421d859a0aca09cc7ed005a04e4140834882731fb4418802d02722d845188a7115622e2c5b88b2513322e74676801d10022c344e889cf197a31c46608bd519e236dc162828116760b847418aab172a08cc75b413982720a044158b3082731fb4140813910562c5209cc00d10220b6c09c8e65043a20044e889d7139e32f46388cc117d233c464c82c904be33b44158a9115fa0b847ce8f09166d0b864378e72843b33b45d941379002273c67882c504be27446388c9913b622744ec889f17aa275c5f48cc11b6e08743a0813704620cec8638fb0826f31c464c86ed0b1a04da16dc02d050239a2162c48b05890b2601c80350b26297a09ac8b917c203fc09a42c58c7e163a15dc4530e16361401481eb038702ec24840ed88a600a201dc7e5038603b401d87ef1d3109fe0488979011907be59a83ef163d070e01d837701da1fbc0eb40ed801a02be3f680ec807700b42c581ef0fda00ec1d4834880771fb401681ef001a174413f881103862bb43f88bcb0076423441080ae832f1c8c3b38c1c815f1fc458a8d1513a231c43918443103a409459d403b8b160b8455c8a3914f22e3c59f8b2906ca0fbc40089d1139e276c63888ef17aa33c444e8d8d1d060cfc12f90f1046203fc49981970c7e))) (q (q (ReplayFast.packedGroup 6 0x2f541004219895a0d2c1c98a1b0e0e106c401821913a1106e1c98a1b095a0dec1a54219800a2a8c2608cc1002a004c00884a3130612b41a5839314361c1c10c8ecf06ea200c0fd831f13ae273c4838bd5150608ac5f6842104c508660028aa304321da420d4219802a004c00884a313060e4c50d84ad069616cc4e78bd504321fc4256834b0726286c008801500260dec63f8e8512b20f6424880991cda02ec2f38de113c5086600984a3072608641ef8bf48947005400980110992277c251854107b2386a2a0c013002a00442a089e3000a2a8c1c98a1b095a0d2c3838551049217a471e84430992277c41481450ede156436d84fb00e6085a2acc76f204115462518013002a00442648d0513bd128e00980150022001425145438456275c5f487070dd115062a084c913c915061c98a1b095a0d2c3838015002600441bd8805139e2f545418e851d16256229fc70519fe389a299c0ff03390e4e1c9846fa00a00145518013002a004440f882913be0514437879b000a1da4237441b905205121c9d09d0836092400a80130022209c1c945098eea25aa274c0150026004441384cd12b218d423185b489cf208c0a2441b88361e2442680150026004492e88251046252c0a284e706721074502909b08f9139e41181450022004c00a88251296106c426925d213a1e2434189e109a71fdc23182a92425106e84e84cf095a0d2c26689f1195a3454256834b109a0054009801113c2134c20d87f50112364c35c8d1f1d9e13561ec8e3a89a712b4447834a899b213400a80130022497442b882510460fb44a581451faa01c43ba861709e2257c26644cf909a005400980110c6a190431d8fe312961fdc20e881b13be209c41189591c3e0512266d25112622122093c71f024d13163098c9f1eb912b63f29005098a00540098011099a277c43c84ac899b1f9485e44c9800a3cda262c4c50fca4012262c5e11e01130640f89e4895b328478044938b82124a251c5331545126630e8f5089271cc468d448d8c3a160a23ec0150022004c802882712b2107440d882513be3f544a544738ef22faa237cd390e99118e03782a71b2d0e4e6828958826b16fc0268ec10726312c04980911d4a1f5c4d08135052511666b791511c0a10d63cc87b687430e845ba4433818e15c220fc521066a462c2be862a83a73a940498f3b0d5e1adc0c781d285cb00240ca82e4883300240ca86db05cb148421e82e500e9105655080051579104640f8b2b000a2c721f4c6cd18850f9e2db9058879f1f941dec5e11add0e861d08ada87732c7c5688d8d16690e861d08b2887530d4c5c88b2b175e2ddc56e8b4114e6367a1d0cd75175d0e665c2882716650dde8458b9086d70ec41d581b11b1d0d4e7aa8f77241d0d364138b1486930fec58e434590422d02194cacd1be62daa189cf7706790c1e1db830683ab0bac51783ac834f06340d381d486232c4c8508bae860f330c6b942fd904620945bf42fba40a01d217bc5bf17a10b8e5958e0f17450b8610a807485b7343c59542d788fa12045df41c58bde071215fc433091905560aa8b83171e17a45b242bd908621041ed8a08856f002478d42b5986a15ca159c1b705510aae2b98b66855319e4002867e853b1494315428d851a15c214bc5e90c6e01b2146c1550bd22e0a145c20504760a3a036c9d1139e27646388cf1113e15bc017868b088601b2144c5430a9e1ada140c72b0b7633f20a8c0e5072216fc701815084ff1f9c3f490f484ef07ec63c425b8d06162c5c28f3f0bda3862127c9f90f7221220cec23711f623fc44380830c7e12142c7419b9626202456e8929127e3bfa0cbc7710db608541068c050a2e01d209cc25f16ed02be0ce819b067d01ae5b38c41173500b61da8ff0800b1f94002865b015e0d4c0168139032e2eac03591b484370d8c56c406b805a02bc1bb8276805b02bc002865b06a602bc09c87f1049e001432d87ed0436204412d802d0f3621ac035827d0fa63d8491c8085082a177c17e82f7229205843f0875704fe159c5e581e906061ff40f589d1197a1b148d9427d8eda299c3ed424f800a196c05781390fda00b412d821b10221fbc341884d0ba22ae453c87f117422cfc5ba8b29151e1e6c1b2886b100229944eb89cf00d612945f48bd519e22e646c68d9918f61bfc56d810104663134776865323ed086e002865b0f361edc2da413b842a1b5a057c0af0272065c8ef40af827620c4057916883df183c7b081d784222572057c21b027202bc0eb81450fda07ba10dc81d027507be002865b003a15843d387d90fc20b5c7b086b50bba177c0c1853e828b00540088013138904ee3f78139032e45a409c8197174e02bc01687ed17422dd453c8a3915722d94002865b03ae279429485610f4e1fc44358b2907da0d9409d85e71ec207bc5cc8f7d028a273c2448bd51a8907be3be812905a61f7a0a2c6ff1efa34044eb89cf089a2fa467886ed183e164a09dc7f11652001432d87a710d60d942b0852903ae29e451c8ab9005a2d942ee85df0dee1ad42748163074a074c09d8075203e051419882b916a62c443828483100627444eb89cf18e233046868be917aa3e747d38ef90d4a22ea0ebc0050cb6103c0b486970c16177a057c1d722d2001432d80ae83af04e4002865b14dd065e5168004827321dc00241378dce) (ReplayFast.packedGroup 6 0x3eac1848317007e01c41398b131a3e276c44e81271dba21240c48d61083a024c084427380e22584212918b032609ec198410980e21da468f89d113b631c444e81271dba269c0849213173619ec812412796820d4c645410980e23b7442485e70c4e30345b3403f84d61da43cc871f039a1d340378bf70fba0c5c1848fab16aa1fcc5bb87f516562eb41b2874f00ea423c770851709de13ac79f86771736212424e801109460ed409389cf13b608f40538cf1113a00fc42c83a3085e06f40dd8109192d01be0e687f316ee1fd45958bad04d60d943b487990e9e2e4438f86df00da01bc56e804d04e60c5c23182cd06a614c41108c9084e72ddc3b4874d175a01d484785150a263cfc6f484da80df2eb41b287690e9e01bc42482cf211e2e1482f8e1c80df07243b4874d0bce145c03a831708c61f745a085531b1a4474349406d96ee2cac1b28b9100de01b456e80f904e621244e08f3f20c109ce03883b507c23b741a9819a80db01bc0388b7716560d945c88255157a29f451e804d04e62c4c68f89d1139e276c6608bd519e22274352806d10920ed476e8b410626366409281cb0a6501b65bb8b910bce28444e08b67170a3cfc036427380e22584698426b839a22020e8c5130e99073638f8799039a0744135876b0aca1f720aec15d0bc509ae3fa8b2b175a07341b2887d175e1c7c3cc826b0d4e1a7c35587cb0ac2159c3a7874d100227446388273094216b414c85df1f020044150807484e72e1433d90250afe2d9c0358d4e84d7073443e81d1175e1c7c3cc87dd0eda09cc4108b4104d6147c6b7426b839a21f45d78bad03a21e6438f87dd0fea2cac1b287f30eda20044e88821168209cc660826b0022090409382ad0f5e335c21f8605093a2c4c1c283c91d5509ae3b6827324b235ba0e8c87d0f9a0c5c3cc855b062a00447778d6e839b1fd438f879905620c5c18a826b00ea0734008841d0ac21f643b48baf10422d0413981d10d6a19646b741d183a23f948f783ac839b0ac418b87990e3e09ac0e681270a121d343b48baf10422d042a882739ec235ba135c76b0aca1f620e6c7f505620c5418b871f0f3208f4139826b04ea07343b48a090e9e1d343ec884b014e144c76e41cd975a0c24595836504422ebc2a08b411a2a27444e78c9b19822f542ae87570ed628043e781cd0b262c4c2c0838916ee179c32f86b48b2707341eb903f134e1ad22c0cb2b06220d0405d80ef01f2051c56e455d8f32156e2ad874c8a833ce4657831285631c7c3cc8bad0fb61f843b485610ace2ebc2a0801105621da43b687990eaa156e6628d6e85631c7c3cc87e10ac21f6c3ab85670ece2e6c3b48baf0a8200445aa876d0fea2cac3a482b10ab6049c3f98fbe8ab71c2c2ad80a685631e6438f87db0e921f842b087570ace1d9c5cd8769175e15040088b550e161db43fa8b2b00360ac42adce2d13a232f46a88b670c36154693c8d6e8a83090409387f3093a10fc61882ad187d14266628cd689d307ec1ad8df118de446a273cb770f7e2f9c64b44e58f4a1e8c00844d3904e20b45bb800516d1133e8648baa870b14c46a14219870a0862266ce8f08e1132670285a2898b07d4001805b063e05ec7ad44c187023474508809889471c2c3fe447d9c0a272a237c72f19a1111615e8a5b0c460f7442244218c9643ea20dc82516550e4e3b7834b90821b5429089ea85a321143118a3e84933d04054421996da346459b405f90f2017a100c095083905161ec83b10d6201bc03982d10c560262096cad517462dbc5918d75171102ce0728930811315fc2c185230c59017e1ec88450112017c30985e081130f6442188450a4a315c00b8067147e01d476c80b51bfd019e03781930889017e1ec8843108a149462b84e505a2284403a805f03260794222404187b23b9c7504013965a2d145648d0f162d0046237909d109a02cc0448013002a004427380410d721dbc03387890fea1d3c20e8825129604b42848fd50145019e02086b909ce12b41a5839314360dec0a289cf18d600540098011104e13344128959099e252c2598249025a085c30683db201501062738011002600540598089095a0d2c1c98a1b06f605144e78c6b008220944a58799099a133c27482488083004c00a8011040225dc059808900ce01043c4873e8403139c05980890022004c00a884d0402278c10c87890fea1da4412874d129613c423e421989ce12b41a5839314360dec0a289cf18d600540098011104e133441289590c6a13144a5420189ce02cc04484530f3212b41a5839314361c3427380b3011200440338013002a0dec42680410fea1bec20e8769104a34043a7874d1296179c2788ea31faa25020a2c4ad10020d2a059c219200a02cc4298145095a0d2c1c98a1b06f61c1c10c9005100a273c63584cd21390516059821910a24012059c0150022004c10089e101661fdc7f140b3895a0d2c1c98a1b06f61c1c10c9005100a273c67889d717d202cc6a6884f19d502ce009801500220e4c50d84ad06961c1c10c900506f62014100882712b220944a5881b13be273c6358823028a27844bb80b30492190442b878909a502ce36f8219095a00440098015200a20944a580b3104e256440d89df0726208c0a2860d0ed221f42b3884b07b60be2100c4ad06960e4c50d837b0e0e08648028805139e)) (q (ReplayFast.packedGroup 6 0x147a135c0130e621c6c399818504d629144c08be906d909ae43c81f119ba179c00987310e361ccc229856f12de33c41bf82771a9a09ac4848ae884ef004c229871b0e661bf4585827715e107c612480130e361cc4399818510f209fc0f88b2f16622cb40338b3883e339e40f882fd905a2d1a0f8c27f05f2019c0f842f9905a2df2033cbfd0bce3d4403342db9e8216ca13fcaef166e2c845228b931bba3a12124c0130e3621e4650825c825b004c399871b0e62061443c82db0fca09fc0968273049227e430e893d091904b6412812d16390b6e405801284e721e421f89f88493041c766421996820b6c56e412d96f62d1c5758b05159e13a45ac40b9825a40f2010c0b9008d004e01088790026337483c8879002633740108769025b0014033411585fa3f9c5c2403d822a00f2033cf1f1d022cea009c02113e6064c3c08a11138206143b489f50012179c3bf87570fca1f9c3f587e91e7e04b410c80670aba0cc41ca80130036013c4078475187108660108781142227040c2876913ea1f944f9818900121d5c1398476825b00843c08a11138206143b489f513e606243bf887905f212942b487eb0fca0804124401380be1574198839506ce08640968d41002512960108781142227043f481850ed227d43f287e713e6064c0c480090eae157c139847700ce1574198801b009e203c25284dc88ef1f943f587e7207a0eb41f682fd0a262c4a139c27320790e561c7833085f31fa44fa87e50fd6064c0c78189001211dc69984c70996006400d881900ce02a417c82731e810be61ca8149023a06d4124cd61207900863f288791082210c01080730c42185c312851d0492017c17c85b39e9e2d0217cc05f10f2210430b8f40849321e40ca82f904e60f8a010c7e510f22104421819500ea258476e82d50fc6008430686a304910d2e5b7864b16f9008643c87e51d8e008431585bb0493092440c40218fce21e46508020830b1de43928879069502d61ec8491076202d40c280408b2f1c9c450459586a2118c2a4867a853b211414e88428b272c0c7a38641000a2c4a2c0c1b90551159606f83830661065e20f88488017315c3b78cd9189e002c0ca819682771e1409d44bb897642fa2a8c6650aa115862a782a885c30b84197455d87223e422adc7671ecd154633380108a83048c5ad45338b6e21fc81145318f3a1e7c008451f8e0622c47e390b68403024c100451397362e8c5958af906b6144a225c88708962f921c2c7350709144e4f68695180514263cd87690f3e1e740088513082e1da43cf87470f361e7400881b10e8a14241d84513881248842048c3e8a13002489e8d6e89431d3c2a48752893b1d3c3aa851909f5125e2038946887f3b7443c862519b90e4e2df839101c60532139c5e10c5221e4139429987620eac0d8841c84e71784314805f0bce09cc3f587330fd2125c21f8b79163e2dac14c8ec10fce2d245c48bfd170e20a41c98b8a887f125c2f085e70c52017c13987e90e661fac24e843f0bce1784314805f09422c0c8608acc89431784314805f09422b0c6ba87e51625139e4148b0c8943178431485e7216a2b3c41284e72046172c250882915ad12863b4879b10861f642b18edc893b125c2f085e70c5209cc3f487331d821f9c3f2849d170a2d545bb8ba317fa2e6c4148393175112764128b4716d22df45fe882316f60e4c5bf44978bc22d643f2882516cd10fe57d90c115890f8663882b10ae21d5c718803a856332f4638905485332c1c5b590b515a109ee33a801084eb1fa45ab42738fca17843f48f3e84d72bfc6a68b0283a3185412e408b8b6e022c2c18fe101b7036c02341cd8b5a304c023412797462cac57c8e851681042615783b0811f125c046c45d09ad022e30d8fd6810f1b5c36a821508da01d2037c0e50c3e160a036cb490c762d52023c08b011e0234008403f80da1da45d7834500da1da45d78a010ed61d5c0e687f516561e645d6825506ca021c4e88c9b103e2e140b1803f00de1d54156804707922c4c6558127083901be3b48baf0eae2e443b3879917362eb41b2808713a2326c40f8b85139e2f545008175157a28f43a4908316260e240078ec90bfa222201fc06d14021da45d78757039a1e643fa8b2b175a0d9404389d11936207c5c2816313b62274660876b007e1c7c0e887e100de1d245fb8109210609045598b13070a0ed4755406f975e2e4440f8b8502c61d54156804707922c4c655841d00de024c60041d180da28043b48baf0eae07343fa8b2b175a0d9404389d11936207c5c281630ed600fc38f83150f9e042402383c9162632ac2e3812783721792023c047107104263cc8769010e276c44e89d119362ebc50087570e9242ac27b84f902c6420c0088b1307920e2421485e707da177c5108cdb0cda2872043c801175901b601f871f0f321f640368baf068a07443cc871f007e1f6c18b807500da2ebc3fa8b2b175a0d9418a83090fb207345c88abd14fa1d3c3a6853d17ee00440ad8d1513a2276c660889d00de0eb41da83d7032206542178b130622072477a8add16ce16f404385891d3e19ea037c3ed036a06ac214842d079207245898add071a037c75e406d8f321c7c01f87db062e1f640e687f50dbe2eb43a6851317ee01d43f9806c807f09ac3b487990e9a07343fa871f175a01bc5aa8bf70fba) (ReplayFast.packedGroup 6 0x124c09e814307ce3ed435b8289012a024434042899ff60a2427d8d870f6a1eec16587528b7314d404a854d1ff5074e2b3887f0e62170402787e70fd2074a2dac013175d16ce06a8020856b32f463882b50d8d16763cc874e8ad31aec3fd8f290dfe00fc5d1455d8aba2acc2ef85e30a8e00422aec1691831045e655811709e21dac30885e305ea05aa124ca1107be284410a8335142208543138a5b0afa1b6a0cbc2490aba2844309883b042a065c36d455d8ef20262135cafb15be1574587826b161615a413a91c48ad31674582856916222b7c2ae8b0f04d62c2c3838ac315f625f42d98b071006273c6788e1d0fde2c0a2d9cb0b0e0e341457e8d571d0916761358b0b0aba2c3c56f800504ea471457d4569903e2c14002909284d715a43f6826a8ad315745878ac3160a15a42ce892f13b636e22cecafb158600143658b128ad31fcc581455d8fce2b0c57d897d15be2c2c2ae822b04ba2c143f48b0301f21f945898275130a34a22aecadf15f62c2c115804f158625f42b48b090e0615743f287e9162609d458180f91aea0d0c583892b17d21bb423c84928abb2bec56f8b0b0aba2b0a2b4cb0b15860a042aecaff12921fa45814545860a4722145c87f0b6e20620a6c04d0516159c2e18eed09c210ec06a810b0299023624a808c85df1bb417786e689cb0e0c851427b8ce609ea181c54b0a8a1772042c4e5010a1bea0f9c30303e5150633686690021147e08384768a27110c78a44e98aa221aa271c77d1c711366345868d0a1626ca24cc87d0931134e38c801c899715c42b78fdf2171021e36b8087042a083404544c78c8e436a252c825168112362f686371c26048a15bc07f056e336223bc01308e9116623a8459017111d659f8fb9000a29aa22cc459168221c421f445990fa1da46c58f40887f1e6c7a8862314121364168442192ca395a20dc70b0946308c3614403817600821f0c0c30645056601e815900410e8600290cc851b15ac14640f3909a03ca12dc81b04b50c1e1ac830686270ce4189439988b23ee21cac165115905ce32e87d281d31e6450c40dd800a03a2023c0dd008d057e0af804682b30564023416582ca011a069c0d3008d035e06b804681ab0354023416b82d6011a055c0ab008d006600c817282df00640b741198032046200bc01702dd0e4e43b86b486e717a445f436796ca207c5ac418d97062e3c31b8b74830706340c181088667226c5d7427584ea2bea045c61f011505860b0804685ef06bc8008c328083064c508861301ba0b3402041a988063b4c42b415181c218542c1411d81c60e440288151023a1fa443a846d214634fc199411d87260e442df8e0903520bdc833811c86b7038c69a434b84560d6c381905680ff21143138a3e80fb01f403f8794861b38142bf858320e6119c316430187f244b217ec38f0b7e038c765917d1ba60cca13fc4e50df509de1d08b8e84eb0fec589416782ce17948c3904882cf006404981668497092c002801322a109ce586826590462c4a125c013025b3c3c0968ba684933acc50887851a0507c61808250830b004c6b7412d90522e0a033c7b10f660042022c15b0765004e3f5824900261cc4033827304fe019c0098733030a1cc402880450fd221d4096871b04e6092437e8879061a1f942d9864b06cd019e0f880670492004c398873316862d645738b1904ea120c671824b13622cbc4728d050a8107c6009871b0fd209dc03380130e362d7c02282490e621ccc028818510ea0d2c0964045808a21e478e804500be019c1248e7a808b019c00987310e361ccc37e826503e209cc5a18ae716be2c645658b010b3a1f041b9804511861fa473541f18492004c38d81f10fd204b41a582778fca2e8a0f8c24904ee004c124873303e2004c398824904fe1fa412482fd159e20b456342fd9292134c598426580261cc438d8733030a2bbc5a58b9316422b4c3f4894916d9019e3f280130e6209240338b47104a2d52033c24904ca017c1cc826505fa017c12480130e621c6c37e88790fd23fac79f839516ee019c5d14395872a2e245b5848317fa10842f38cd917150e562f48c0d12de33c41bfc82723f10bf6124818505f909963f5818500261bf4399871b04920d9c132836d904a2e8a132c18500261bf4399871b04920d9c17c841b04ca09ae4128b1284cb004c39984530dfa0614135897d04560994870911686cf2dec5758b1d16fa2e14582822b06c20994870430d96da2d1458d8ae916de2cc474282651e3a2c0a17ecb7b05f320945cd412d8fd204b2135c82515f109964958be9120e249c65e822b19c607ec13284a91fe904b612480130e6204b4139826b04ff0bf4596426b825a09cc009871b0e6606141358aef166e2db459084e3172509ae096827300261c6c399826b16622c0c58d8ae914962dba135c12d04e6004c38d824904d60be459c426b825a09cc124826b04ef2c544168b1c84d7004c3998249025a09cc35e848319c607c6575882d15c504b6009871b0e621ccc37e812d16ae2d0c5738b5f1632491c11584831ed504b643c81f119ba179c00987311a0a0924096811f0e361ccc37e8185106209ac52c8a1716962bfc5728a95162e2d345a4835b0456242422a8277123e2484608890717d231f44f6830d0dd21cf46db8f8a84ef11540fd85051f3a0c8c1f080c31206))))) (q (q (q (ReplayFast.packedGroup 6 0x11b41038211011601d2025c04b0b6e017c43f873301522062025c143002645440098d6f00be012c5c880d10b0602ec08b8b4124e613c427c819b15ba07241018b1301ca07bc03a42038fd60c1c59541ef8fce0e3c3f5820303dd066e00982fd02a2035c1f28a0100ea0c5c9474117809603442c1811715ba054450082f508f6405c06b84ad055e05a462e83b2822f03443f58b2b0096160c05d805f00262ebc5c883630fd22ddc09988d91982428458980e514fe045c1268869211d012e3f381430b7e012c58987eb0335012e0098baf0fd6017c39981430b7616fc025838f11822e442b58d2716aa2b740e48ba3091a2e1406885a71656092c5458b411eba045c7818ca683372e8c56e8b2b0ad6169c2dd8d2716aa0cdc4c9893b1232235c0cd88730b69066e5958add06ba2e4418d805f04aa29f455e81c9026635fc761831d033610bc1fb8300868b245c187433789063912188c46b0b0d05de6308176852b275c686906885231ff44e88c711fbe38f46db90b681a3001400983bd0fce185406880050fd6381430480a904070014009805f0b762e4418b8baf0e662cac3f48b77026a2b7407c8363151607245a08a7f1626281c1f690a52022161422e816b040645541498221008636941a040d1800a018c5cd8ba30fd6017c70283170c22004c5d7873316562d543f4870116ee02a40f78b1301a216fc1ac881d068a2ea43db82a70f120dac6758391135602ec660831081a32ddc56e804b06ba03e4148822101a20d3a0f7c73305fa012c46040a980be0e3c054406380c61fac0f78005175a2ebc03183370bce0a5440089d118e230fc48986a91de640142048169182e06bc31a85d521a215041598b6716ee43e46f08e3f088602ec23c844100410a5600281ef1f7207bc002806322a2183c7b08c77054e176427b8295076507be264871503dd0e660b583b080c700141cc81ef00c613245d741ef800a0074238805e83af1e346f24063906200141cc8ba3066e075c5d681ef162621b47b08e0517222d9c2998cef0daa2be4221870700c5075e002805f03ae09720f7c005063620c41cc83370ba210541e484d116ce09745d684df1722183c002839917462cac0f7895d15f207ac383844889a300141cc8ba31656381430a84e303ae25745aa805f15f207ac5d6870908910e6600283370ba210542e38bad09a22e4438a84c90b72137c1cc8b6689bf2c4c5d78a7d100227446608ef5062113264e084c91ba9134600285c7175a0cdc2f38a3d14fa174420a8f610c1a182426f8baf16ce2c4c2e48af909a22d546678443197d13466e6871109a117263068f61042200144d281288b8f001402f872d12a2075c1de45b9800a2eb426f8337175e1c544368e051002274463885330daa110c87c4533800a269226fcf610c1e08542e441d79c0a18540eb44718e5a007219bc005066e14cc5d68a0d0fce074219bc005066e2c4c2388129042238142f084df175914ce002833724bd11c602f8af906ea2eb219bc357000a172c19b82150426270402f84710a6616e400485210da90cde2e383368b9700142e58bad0f16017a2e5c1930ff6172c10a80750a4a148423886d48b970d5c2e3832e8b93283409445c7801204a22e0c0d506fa2b722dcc5331b8600246d781288a670d5c19844df800a0c6c92f40e792c20cbc19a83570176039c40044c98d9a270400289510276017c57c8b13175a0dd440089d118e200143098b670bce4112238c715003911a638f801c86070c0c09443cfa02a0aa42ee43ab849218ba1b9c63d06e50e462c1858505ca11c203fc3911d0e01fa1d4c56d06410e4647e884082bb06540c8815d09f200821a5c60918510d0e00d8288861b0b640c880748607081c108807502c21f5214fc56f08861a2c691858e823b3cbc3b78dbb0daa19ec234845f012a028c144405f8026017c08e82810779017e08e805f16261f9c29985bb00261cc45d787eb04b50a5624b84090021096e1e48b9b17462be438181fb165621cc72e891f0886241c5f4834b1e0a010c23c84dc80bf1f9c3f4811d00be061410cc39104ba13240718ce92145017e5bb8af90fd62cac1b08ba3045604741e78b91009e2b740e480f900be09742dd8013075208642a985630abe370c12d83ed068624b465b889f02663094349425ba0a20eac1d6830d053e05a400842198e6209742dd8c391d4a137c233809504020c0c2a68dc30d360a6414a8e0480bf2b745bb8b2b17223cfc12d821900be2eba08ec11d15ba2d543f485b915f104763f48b5515f21fac59585330b7e04745898013175e170438781fb079221cc48f8be91cba110c2bf8399174608ac1a745c1849614cc5cd87eb165604745898af90fd2004c5d78b7716aa1f9c3b3855b174607ac4fd87090456120c439874f135e247a299c013175e178485543cf95f204f45aa81430fce2e8c38485330fd6047456e87e9079d14ce09e8b5515f2050c3f38ba30e12004c5d78b130a661c945cd81fb0fd22ddc24187eb16563c144d58cc110e5050e3f38013028516e63f38ba30e121fac1e7cb77165603e4241822b2095005e0d8801685131d3c3a9854909f5074e1d58409080e004209ec13d00260f3a0a1c25d1add04f60e985c10e6221fc40c85670286161409e8c38828721fc39887e90fce074c2e088190ace1f9422e84670b72) (q (ReplayFast.packedGroup 6 0xb645ef83990a3d03ce0bc878900261f9402587e90fd61f9c40d8ba116ea2e645a980f3135a3fba0bcc24b0fd21f9c06e82c3059238140f783cf0bba1d3423e827d02f107be12582c9211e1fa43f380dd1c0a07bc3f2804b058611dc20080130fd63ef414a87c901c2206c5e042c98eda28ec3a78bf705961f7c40387dc85871fa43f380dd19e61edc50a908f02c6178c2ae8191052907be3f581ef057b1f9440d804a808b1d4c3aa8a010a12011429842958b0e160c2dd8fbc84fb006c47341738606084410382b30bb601d406d802081a31fa43f382890e9e099c29880d1044e05ca130c7e704c214c209ec283027909862e2887f0fd2004c3f281cf04c21acc6b782678c120372130c65d1add09766398f8515dd07be0098b2883370f64853829c82bf1cd426b414d8eaa151c24e409f813e11d208bc81b082100e62f38098806f03944f94035806e297c01a87f314d900de01b8a75007229441b2858b006e29d482f82c8807300d43fa8a6c806f00d43f38a6c806b00e452f87e914ea00d453e80390fde297a01ac11714a20d9401b811714a200d462d8d90822f00e43fb8a5e81d724d4157839c807300e407587e514f900e653a803914c6045c40f8a78822f42cc37f8a690e0a29640758a7d10de344a075c1170073053453a800514fa03ac2c58037006a00e47cb82c922221c1c37f8981149229a45f48cb314e21d9c84c83711499056e43f825d0c120f9c2db85671a42062c792414d800a29f4009881b14f103ae01b80390dfa1bb44d888e5209902860b08020813f29ac4168b82813b207c3738b7c8137164c583407b855e0a9c0b2815b09de01d203cc0910126074c14c402b80562ad417e881b04f901de76a885680af09242c3846d12c20cd2015c02b00ae053420a4057866e00ae01580eb0be20b0a015c02b13b2015a02ac15f00e900ae44f802b157a10543f78a9d00aa01dc03c881f157101e643882bc80ef2a9431b923e80b330bc76e405590522ac440f8769157100ae179802b151203ac40089db113a3cf41db8a9106022ae46828076805700ac542838100aa027c55280eb00ae027405089d913b6227c44e86911e7a0ed427287f715322a74557805880ef2a9402b89d9113e1fdc54e8f530c6e0166320841480af03ac4004055950200ac54280eb0136027402a8aa9133a02ec6644055950200ac542838101d6026c03d807900ee016404e805500ae1fd43758f7d13b232dc09880bb066203ac7be89db113a07ba0bbc72f1b9103ae1b28a8d01d61fc455e414d905a2a42075c365151a03ac552807b00f201dc02c809d00aa028402b814d153a19043488997195a1fd437587fd0dfa03ac552809d0142053454e86410d22265c656837115120d5c0158a851b263724554414d86ca1fdc54640eb81d60d9454640eb81d60df454040eb86ae027c1b88a88813f00ac54287f7013e05340758aa91b9200ac54286fd0e3205dc3fe414d80562a1439a802b029a2a12075ca99152a1c2c3fe84530529027e0718971041e3ed2015c261156a0dec18c90e300ee01e402b807b00aa016401586eb04c22ad43838c4704c22ad40758a8900ee01e402b807b00aa016401586eb0e0e066c03b807900ae01ec02a805900561bac04f809b04c22ad4383826704562a347db81eb013a0cbc19a838301762a0465d880481d701dc03c805700f6015402c802b0dd6098455a870704aa0274050831b01d6275c4ec89db120e227c44e83cd0ef20d3c43e8956869f0c641a78aa5104e2a445198aa10c7648fa1a7c3191a0a0cde4138a9081d7098455a807700f2015c03d805500b200ac07586ea8633098455a807700f2015c03d805500b200ac37587070ffa098455a837b13ae241c55e807700f2015c03d805500b200ac3758261156a1c1c04f809b04ce08ac3f88a8c86030f2479e426184c20d847ec426184c20b0c3f58a8d07f61f9455e426180ee01e402b807b00aa016401586eb013e026c49f890506321c0c55487e5157a0c043f581eb151a08ac130430180ee01e402b807b00aa01642ad83008633241403b807900ae01ec02a805900561bac04f809b04ce08ac7ec430788ba15fa015c05700f6016403c805500ee00ac60a87ed10462af2180c82318290bf60098ab883df0ed479e419b876a32d479e413b88ce1622015c02b02762ae43f38ab506f607bc5548767204a3e4c22181eb03361c4454a8e39153232fc40085f313b6105444e87f505860bce1fd8a8c8337066c3ff41ef8fce2ad438681ef0fda2af213ec81f0829080e3b3859c8337317c7db413b83362aa4015876f0daa110c0098ab506f6080c08e80990bce092465f8a98823b3cbc13e813b0ede1b546dd811d0a2a464c508842484fb12cc8b9420384aa00ac0cd8aa90ede3cbc4fd859c833700ac12a8013156a1c340cd886f157a07be1bd809f013a1ffc4ed889d085a0fec3fa8a8c83371e643b4874f0fb609f4179831882870b3c504402b8e2a1bf43f387f50de61fcc55a8a8d153a00ac38e8a9480570da402b805900ee01e403d80551452095404d80a11006275c4ec89071a1a32dc1e68fb7097207ac2218453153200ac19a85870012462c3a6874f0a2e0b3c03a402b813a02ec071802b1501045e4128a6281a348641e140a9902a1a32045c4f905ea0d447b0404b8096050a02fc6d50dae) (ReplayFast.packedGroup 6 0x2da468f8ca913a2273c4ed8cc117aa33c444e8d6306423a0c21481eb1fda08840ee8257024a0c24575819d070a0bf21f2c82b16fd0f560c28b810dfe0f4e3fa8b7c868b0d1453543cf8c020dc465f88010a1e0f4a1e6c101067e069483040cd8ae648dc06643c38e2e33443b3871719a21de48e043bd8c6a3cfc7028c8681b715fc2c1846701b601d21dcc08308090eae22386c2853b11b41d5419b83362cf4002882d1701066e7438e74828b0f6414e819b231606240f281448743021c40f8a22815f276c44e89cf17aa0fe4057842a868b20c46b78f0f10ee1e6c1a2439d8106245a1ccc6ff1cce39846e041cf87321d420a7c0ad067d043e0e7810f029d062e0c581d8873313dc008439581e625b21c8c40b14410e3e21e86d486eb030c065815a86d3189c4f9435d8c4a28443098edd0b3e1ab21a1c6251422184c152834286b30dd40fd8c8120ed0d3e37f9062869740ac3ff41ad9e760acc15481ad029d0d166b7812d068a0a1614284e8868b20c46b7812d14d6103c20680110f6214a440f840b163a0fb4511881d1ada06143f687ef10ba2e045be8b69238a2bac1a28b7b0ece1ca43a6853d0fb10d161b286ff1c5a275c4e78be917aa0cfc19e8267020208cc87e833781e626ea193c09501220aa2181c0e505ab27cc424428f9076498c498412f849a04ba132c6250efe119c861425b81060d12129c7271fd107c675d8b12835710b40b3c2c100c904a60e4837d11da2012009c005012205a4009801b02520dbc0dc85df0c264542094c013123a13e480a8e05054e0d4416e90d680a700148a8401d82d2024417583ad06de05741f5401382d2059c2ef861302521f5400282eb00a60a9c03c82d505b200241a58409036a18440488093002622043a78789035607a411086f9003a1fe40f88d871d8e16942d084c305260d5c0f3881b17562e844d48b9883cf2eb45cd89a9174506ae029816902ce1f5415385df000a0bac03c80090812004c309812907aa0b5416c81b507da0244010857901ae06ac3f983a1003a094c1c2826b097e206c12d41ab800a16743fc416780a606e40db90d1044e4052029c0130126014c0dc90d1202a13f4038816907660e540f281e7134e00140b481b902ce32948a84167800a05a4839857f0b0e02ec33683b5036e06e40948721028216f409f83550ff2059c0d5828e82cf0c0c8a0825d22de208c0b38b1283571c7c0b49073076a04a418186fd000a45bc1328587017600144118167975a2e6c57c81fb1b3504a60b480930026059c0d582eb076638143ea9015036e089c27e83950a320794094422782d20eb417584f1035e057403a41ab83561d9c5ef82f5054e38120d5c01b0026059c0b488ac82cf05a40dc87d502ce089c6ea801d037205a43ea8167044e375426985850812177c19b81b503560d2c3f98ccf21b20c9a113c16903721f540da86cd1dee11943b3822700410c9e2bb8ccf0b9d059e0b484090372177c3ea83370af215f46ea801d0e2e059c2698051072e0c9a0b3c1690faa177c2be8dd50af2185439081670de612da19bc61118a208547218ddb0afa134c36c432d82d6178a18cc2d904120e0c06a833086073d0c57a8a41164d0c065be82fd9a9a2d1a179c3b916d50b5e1e38c5882b7056c0374291826a01ba0c2c7e50026061201ac6e318a61b1a015c03500560a42165c03500561362164c02b006a132a158c03500560ac2161c02b006a112a15ec02b098907de015803503ed0a5601a802b05ad0a2e01a802b216d067601a802b03390a0e01588f683c300ac0f040c1806a00ac060403b805600d401d410d806a00ac086428180563e2a11cc035005608e213ec02b006a275213bc02b006a23aa034c02b00d1099e01a802b1a89098601a802b189101960158064812f00d4015809684a300d4015832c849b00ac01a909681ef00ac07b424b805624ca10cc02b210d085e0158f8c841b00d40158fb0841700ac01a8fb283df00d40158fce83a300d40158f4c82f300d40158ff682e700d4445415b806a2f820a8c03500562ef209ec035005622f209ac02b006a22e2079c0350056224a06ec035005622ca041c0350056020a068c02b112102ce01588b480c300ac03040a1805622c2043c02b17c901be0158d5e80bf00ac60f404f80562f8a009c24b00261fa43f380dd0b6e310c133804f0ece0fa47f0846d0ab6017c04389fb01a1013e3f487e701ba16dc02782830e660a2c0ad838f149d013e3f487e701ba16dc621804f02a204f4130906a809f1fa43f380dd1886099c92c85350b6e013c2498a4f1f7a01bc80a80458a622862009c7e90fce037405085bb00261f9412580f3008a012c3f5821902f101163098425016640c2009c0130fce1fac3f487e501ba02840228737026a0af413b40458fd21f9c06e81731c0a092c3f28613020e11dc15381d100961fac50087b7008a405c5ef853106d617641288e530826455401080d702f3206c13b41738fd21f9c06e80a10b76160c12582810fca004c0838477058614c40b48c5d03a903ce3088cb08143092c07987e90fce03743b3812902f2381417a847b079e13c403a817301ca0834050816105661f520b9c7e90fce0374079876702f2381423d83cf09e20bd4094817300ea1f9410b851f049a058c2c081ae82f303cc3b381290fca084410a82cd0416))) (q (q (ReplayFast.packedGroup 6 0x1da404c85e7032637842b8862b06ae0d941bd8c710a422c7457589d1146e0f4c5bd40ad817602b42f3800f17062f240078b8307b202e405ac86f107d02b60c28b8100ae2d646f0836504b5015e0078b8320ca02b40078b8300ae284416d811500820a9c05a40ad801e2e0c02b8a110c4a189c05682db022a091c62882a7126206c40b78288815b003c20a4057801e2e0c02b809920ca0b6a02bc00f170641943b48114806b161c02b846d0da61092007c18517020d1441882fd14d635bc0078b05015a2df43f887ef16d220044e88cbd006a179c0aa8833019e161c2218e1516f610441f440cf868a20c401a8155030a2e0417e8b791ade1fbc40089d9196e2da43f88b1d001e0d745824035815a2df40078b051e1e06145c080350e0e1bfc0a78aea806b20c46b787f1163a1fbc5b4834516f206145c082fd1002273c678825f015a2df45ea81db13ae2fa44e88c9b197a003c582881d1e1e206c6268135010623cc4a689c70f2e150c75881370dd243f46758aeb19ca2dec1e580cf03fe00d4362847d08ad072e0438f20829f33945bd40cf826a25a40a8834516f20bf40c28b811002276444f89d1193631c460683cb1e9602a40e383a0815b20c43f68d6e813b1c54812400f906235bc3f6800f068a20c40a781550bce0f2417e818517022de440089d119820c8405d89d9113e273c67889d717d22df40568c4d013a2da4297853b0d2207248198ace815b06145c087050dfe2d1c1888b7a813b2df400783451062053c0aa85e707920bf40c28b811002274466083210176273c67889d717d2313404e8b69090205b45a3400f906206145c082fd1002276c44e83c91ade072c129800f085e40d41738135015e096a007ca23068a2de40a785fd0bfe072c00780a11196094c2fc83c905fa06145c0880113a2330419089db113a273c5ea88311ade07040e48135019e0494056834104b5003e1a28831029e05542f383c905fa06145c08b791002274466083210176276c44e89cf19e2323c6b7800f1afe2dec0e48311159e40cc5b487ed0601094e1a28b79029e17f42ff85f9106205542f383c905fa06145c0880113a2330419080bb13b622744e78cf1191e288c463806f1afe072456780cf20663fb45b441cb868a2de40a785fd0bfe06145c082fd1002276c44e89cf17aa0f2464788311ade288c34387f1085e40d46bf8b1d1d920fe4148414f830a2e0417e8801139e2f544eb8be9079220c46b7881d1036072c0a78b4704a60b2c3f88b1d015e111c38281db01ba020c4c689c70caa1e5c67542cb839606145c0834516f20bf440089d119360e240a78b4704a60f2464782c713b2227c4e78bd5106235bc40d8a230596112c0ed825a84a706145c082fd068a2de440089d9113e20c46b785550d161fbc31f8b68839720c46b7879b1e1d053e1e482fd030a2e041a28b79191e20044e88c9b07120b1c3ab8cc10642276c44e89cf17aa31c44188d6f14d6288c256825307da102c207903505ae10a477f8b1d154607047648bed029e14a40e581ef026a3d92129c8311ade094c3f78b6884a73c3c535818517020d145bc82fd1002274464d83890eae0f4418d874f0e9a01541e48c8f058e276444f89cf19e22f540f588311ade288c78587ed0fe242945be8b1d02ea076c259863f026a01bc1e7875f16b2094c5bd44b38d16163c29582ca895b3c3c8748a6a89271bfc1b8805b03ea240471a83bf1f36143c14043d3830a2e046c983d285f725842b282fa85c30e0c4b0856505c10fa658e818517020cc419a821315d60e6c1f49269168e16f4816448d8a5a101223ec7570a021d7c5c1896117e90336050828b11960332213c1c1034210aa134cc0d015200cc213826888f7038c8be447580e62844238c46d005b00b4424446f9efe09da235c79b10de1da45fa8edd07ba30bc50c444b970a111e3f68b7c87df06145c083e90dfe0fbc575443f830a2e0431a88530b421fdc07781531639101632a80dd1319036e2de80da87df11bc5bd435d8176038c0998ace837f189c1ae41a5837e03d40954029888600a20d0c1a1034a16421a2c345080a2c121a2c12116660d141f74415a0ca2e0a208c46d1b850c1e1ec80b881b70c1c06d44059fd60d145c14401a4f60a2203dc3050372153c0084055855a0a9c03d801109d6140c02a43ef9a0a2e0a1f4c18517021c44383870d168e2df41e18b7a85fb06145c082fd06ca2c7217ec8310fe235ba12bc86f0ef22fd466e85211db9092e07f824a83bb03d409a419d87f205420bbc38d02ed04861cf82db076e0e7c0c28b8106e20bf43f88b1d07de0f944e889cf13b606740578cc117aa22746b183211d0636648638429024a095c056812103b90f960c28d1f17010bf60c28b8106e220044ed889d1ae6096e3f88b1c833b2ccc4e889db113a273c5ea8cc1076e06145c08371033a0b6c3f887ed05fa2c745be8b7907de02bc0ed91c50c7e431c12d842885fb2ccc4108b8310fa10fc1f2419d966620845c1819d104e2de45c2887d087e02e20cecb3305fa067441387f117090bf60c28b8106e2162c17e880087cf1fcc5be42fd830a2e0459983b706e227444e789db19822f5444e8d630642209c7d18b850fe22c741f78e831b32431c214901b04ae049405681dd820a0c3c48a88d4833b06145c083b706362c741f783651446) (ReplayFast.packedGroup 6 0x2e642f285e71a6e2bdc31a8659171e1ff44e889d9197a227c34581811dc628540ba875716ca37046a8842103f2072a04acbaf223235bc2ba82431ade2ebc88c8575030206540a4809509ee17947dc8ca720a105266b78fb902ba14c40a4801109ee41bc0a586590bc9052e0c28fb91ade05742988149002213dc619906f0aea05945ba8bab0fea2e847798b990dfe441c0af8d9308f23d8c4e889cf0abe32f46788eeb0b2203bc7718a150eae1afc0a541658a82382a0afc18517562dd4883858f1b9e364a0aec1850fea2e845d580910812004c0b48c17075a06bc17586350cba06dc2a0822702ba2dd480a8a0100ea148428e814b1c7e163c1ab898106aa2fa4110874d0f121bc20a5c18508d211e47b18a4302be136c010813f0b990526156840704e1045608a81218fee2caa08acbaf15ba012c1b281491736052c589819713a233040b280bb01c20d64191832113e62be40f583b519ce21245088121022905965d78add20660da40b241979002012a0b2cbaf15ba40cc50885a9206223d42ca8114829705245cd8d05009624dc83383d908f6184c221841f1e5244fc0f58f98829334140a483d9032d0526025836506722c4c40089d11982052405d902703fd05260c287791c7234142d4903311ea18943138465037e34ac01081651322052c0a490d9050e09e20ffc0bb01c2296c424857d102e1b5204ec005013907960f2821c80a3014486241fd858605420f7c5250a2e1d42033c0671b1d064e0ca83ea82cf110c293414f88ee2cf2025c04b175904861ed8057854e059a007c09d022a06145c08057160a0484599814f16f6003c5c1876f07ca2744660837103260ed476e831f0b2e11d40f58f2f1af214848c98e631d65064e04e811500ae2c140908b33029e2dec0c982a7001e2e0c3b783e513a231c4627900b0bce28445ac875b0ade27ec22187290da9064e0078b83013a04543b78057160a0f944e88cc1030a2e041b887530e9e152433d8d790daa07ac18f817d876a1ef4627414f830a2e0402b8b05001e2e0c1f289d1198206c40a78b47013a0454638834516f204845998769032614047a58edd16b221242f38a11054e05f40f7809d068a2de40c28b810b4a16f479f8ddf159d07be02b8b05001e2e0c0c28b8106e2027408a8769069616741f78b7c82fb027408a8057160a048459982a7001e2e0c3b481eb03f605f20d8c37121d5064e0a78b47068a2de40c28b8100ae2c141b8800f07ca274466089d9113e276c44e809d170a055441189cf19e2288c140806f0166225448b8193036207bc1ff8349084604d43fb8e9116d107be1a28b79030a2e0402b8b0506e20f944e88cc113b2227c4ed889d013a2e140aa8a2300de06c40f781cb098e04d20f7c09d170a015c58283e5139e33c4635834516f2191442b8dbd0f220f9c5b441b1813a2e1402b8b0507ca273c635834503622c743fa87f716fa3cfc3c941b1813a2e1402b8b0507ca273c5ea8c6b030a2e041b883450352076c1f38f3e83272bac39a8057160a0f944ed889d139e2f544e88cc1030a2e041b8834516f20c7c72c81eb03922b3c026819308520c2418782931d920e1c58e4193868a2de40e0809d170a015c58283e513ae2fa41a483fd0fea0f543fb813516fa193c5b44155878e0b5c1908853077d053e04e8b85104604540078b8300ae2c141f289db113a276444f89d118e232f40c28b81068a2de41b88a23028a2d643b48155088611440168a1103260ae40a74193813a04540c28b81068a2de402b8b0502422ccc0078b8314460f944e88cbd18e22e14411814516b20dc403f876902aa110c0168a11054e20f43858dc1112a07ac0becaeb02cf0c5c16f4155813a0d140c2800f14462e045bc8057160a0f944e88cbd18e2275c6868b85104605145ac870b13b622744ec889f139e2f541b886c70d8607f40a789650aae39441c5868b09622b3c5b484790b5210fa0a7c2810eca0b5c0e389bd07fe0ff46468082828b36dc7a58d511b0a0b1c140409d830a2e041a28b7900ae2c140908b33001e2e0c3f78b691d162d642358b7f013a2dec1f289cf19e22f544eb8be913a233046388cbd06e2288c3f88b1d0d4a08e422340cfa0261a34037817d078e0c8204ec057160a0484599800f170611ac0078b8300ae2c141f289db113a273c67889d717d227446608c71030a2e041a28b7902422ccc1b88a2316fe1fb45be809d15d61414383907f1d16386c2398b590fde0ed42f38db716d20c7c7ef82c5084e07b40f7409d813a003c5c18057160a0f944e88cc1030a2e040908b3306e202b670d82570e520ed4768409d801e1de45c14057813a015c0078b83068a21bc41f8f17028a02e204ec0ad030a2e041a28b7900ae2d640078b8314462e1416d811507b21244198876906ae026440085e713a227644ed8de118e2227c44e856f0886033c1a4809d22fa084c5678b7b0392031c6ef8c0d1e961a4c215842d0c8a0b040e5409d970a0d2458e800f170604543b482db030a2e0457591c516fa007c14c809d245d033e0c28b81068a2de402b8b59001e2e0c16d8115170a1da404c85e7015a0f64198835710022744638856f13b622744ec889f1bc23d3c18d8a2307020e0c5758acf0392031c6ef869310a6141c8208167085502b60c28b81068a015c5ac800f170602ec05682db022a)) (q (ReplayFast.packedGroup 6 0x47dc6e58b650d1e2b6a00ec005002a002404f874f00aa1d3200dc185000a003c40f8d6f0fe22ca45d58365030a0014007881f002e2e646b7801b0fde00744e78cf117aa275c5f4809f002a1d3c004874d00aa0eb41da8bab0fda2e8437f8b750fe22ca451c8d6d0e7602bc0ed803d108e06340178c4d03c203cc4dd89a8807b00146b78fdd0037061400a874f000a027c004874d00aa0ab4007881f1ade1fc4594801717322eac1f6840f002213d4275836508021fbc3f68b7517421bfc6ab833f181e03bc00d8ada803b0614007881f10022eaa00bc0051ade1fbc0c28005001e207c5d58d6f013e1fc45948365002a1d3c004874d00aa0a9c5ba8017088619ec21e85150126100400e87ed075a35845d08191004203bc08d853f16a6036c1b38cbf0ba6418200ec005002a1d3400b867b0a7a35bc00e874e802f001400a874d013e1d3c1568d6f002e103c008853d1ade007642e906c8037034c0104017830a0014007881f175635bc04f87f116520d9400a874f00121d3402a87ed17421b6c36a83ad03d61bf41da84491c5a2c444e78dc304260cac5ea84ef15ee3fe401040158ece00146b787f1000a35bc3f68005001e207c5948b99174200540c28005001e207c5d586ff1ada1cec1b28e2d07ee0fe44e78cf1002e3a344d48539066d005e002809f1ade0fb400b8847001e207c19d87ef13a62dd200ac185000a003c40f8bab17421bfc5948a0102ea1d5c51c809f1ade0d94716801313a2275c4e789db046608c465e8be917aa33c444e86c50d860cfc7308015081a103c00885290fde2dd408080ff03f90056002809f1ade005c3f7800f103e2dd40c68bd30029005e43b8284802b28e45ba8c4d00bd004e1b28bd880130614002800f103e2eac04f8d6f072230cc1e88a21165214641f68365001204241da8dc31622004c5cc87ed17421bfc7168449139e07ac5ea8d070225004e002809f0ece0f42004c005001e207c04f8d6f07222ca45108c3300360abc24e814d07a21d9c29e80051ade027c00b81890306003c40f83ed0eae2e641c981850a520014007881f175628e46b787ef0fda06345ba8ba11b26218c4e78bd519e22f4c1334005800a3ee40048169002605ac15780150eaa28141e88abf09ee126c20e4015800a3ee40458008802700147dc800902d2004c2989274802713e40028fb9001205a40b18075002617742988242802700147dc800902c6175c50082f4801300540028013008a206c02584f90bc6018c5cd8569191218d47dc83b3075a0ab417280090a8211043a68b7708f21e243cc8e2b174500560028013008a206c02584f90bc6018c5cd85690bce32247dc807b03721d5450a82ad16ce00542898e3c802700147dc8013003a0eb41d88109054e157404a803d00cd02560dc81b50bca12d4010403d800a3ee400e83b1054e04242ae8f61108e38142f383ad1566206c025806316ce2e6c2b487fd1c7a27444ec845308aa31c464d889f0ae20f2c05d8021036a004429484f7068e36a200ec013000a3ee404a80051f72004c01e881b00960ed4589801d01d60f440a481950ece045c0ae8b9b03d615a4224401d800a3ee4009803d0f0e057c0a581cd0aea054c24b8011037206dc00e41538aea0734002881b0096045c0a980750322008407781b700220ab41d983ed11b5054e15382dd0e9d052e002803d10362c4c7dc801302be012c1da81930012018c0a582a705d62e6c05d875107da15a401084f70ffe03bc72989cf00222f5424b8153022d057e002803d1036012c92f800500263ee404acdc307ae13c40758243065900f60c28013000a3ee45d5809506fa0dc41b28adb16222ca40a4803d0b6502560c280051756004c7dc80951b860f5c2788d7d01d60cb45b285e70bca019c6f081b70805025600980051f72025424b8149007a00840c881d511ba0e8c20481ce807b00147dc80130292125c01e801100ce15d20a4cc33035e13dc24d4095830a2c445d583b5002600147dc8333165202540a480eb032a05740f58c8e82bb00147dc81af22ba1c4a0a4c1851756008407788da812b06440ea88dd07461d3a009c185000a3ee404a84f109ee1d2c3a283b3076245241f6854500f60ed46e180110026102467d85df0bce06540c984130292008405d814b10362c447dd8b6482970014025806316262e6c2b49062829300147dc9155029206141108cfb17562ebc5948c5b21c105260c28cfb1036045c0258b131a2a273c6478bd517dd02562f28185000a3ee404a854f05ee0cb42f38f611c0a01ec1d983ad055a150426782b3004202ec0a4881b16ce3bf42e08de0812b0a9c1d882dd0ea5011627c80450bc5022e0b4853080cf00147dc804500ce289c500816b012a43a400840679f7206540c48ab3012a0042022c0051f7213e4022818500ce2dd427c80051f722ebc5d58c890c6a022c0dc865d171e0eb400482e50e9a11043c484791c7e0bfc1bd8b2902ba2bda045cc89000a3ee404592751ec2052c154408b8ac23d8421c808b054e0b7418283ae80cf13e40028fb902be32243368541055a125c91687550012019c1d7415f89f200147dc804582c605a4022414b800a02520a4c18516ca2eac05d8de1029203541be8ada829306145d58b1106be3d140a48b28812b06146b78baf22322eac51c85290f3a3bcc27b8575012a) (ReplayFast.packedGroup 6 0x21243ab80eb17362d5420d8443006d04ee6e0915281d7051c031884913e603ac7de813a828f02bc03188490eae00dc4f984431f7a1fcc072813b8172209415740e59736218c5d14037806e161a057d065009602bc3b480e5021720940f340bf8ed20d0c15b883d142202fc06d80410259039604c829c815f025417b40638ef209242128035109201c4039832b14550026832800901c9017e2988e068013017c0578ac100c601c400489f30981039602f80af06fa2b1c4138adc815f018c3128feb00e200241ab835b01c6096c2728937015e08142c3851508c2042c01081a7028e09bc1aa87f1237244dc0b882a9040d02be02f800904b64194044837b250902261bd8af880c7017c004835712c21394198832f01ca01d41078ac080bf0024031828b00be0de4057899d042638ec0728e9712c1018e0048063011202bc1bc805f06b6038c27285bd05b22584508813a8113018c004835705c22844832804b0112039403a882504ca06bc13c40898662161c233896080c7419400480890fee018a170c3df11d1022602588250b160d5c17080e300be0de40578feb01c6079c03380eb1f7a0a0c0078d1d01120262170c1e70b16012c1ab83310b06161c4b08fbd0a46003c103884103661a742b0874d01290026175800906ae0b8417282f485d70bac17bd06500950bd61b2906516550bae004835705c20b941ab800905c20a72172c36506990b861ec90a2833b0fdc0ce42df80ea28442c1819110910b7622e84f281a3181c068898885b7058c1658a2702d50b2e0da874c852b3ac437486e704660a52160c7ad05810b0e161874c858f1d343db82c3835e01d2160c1b90e990af60d7820685671e243a642af82c6003a14fc16b03fd0a76413814e84830e0c3c1414d829a386a069c7190f4a090418a86fb0fba034c36a41f383e605ac424880d1db900c63948e7f0062058c0b5838f0daa066c290820680631ca40ff809303f207541c784fd139a01d429e831700610a66759884303aa3b72148c4650da90a3638c8924851307e4144428b853a0b820bbc14b02ee01ea144c1d500e907961d88ab303c9024604881e500f10a1e1ec8ea1194a34f41988335070248ba0dbc1cf036e0042142c5fb08650a0e10391f1001d09ee7c78df9247a07fa13cc095009509c62de8cb084cf095c21540959046025212fc36f064e07fa12dc3d909c9095e0e381c10521094e4148094849720a45ce4247813a006c2734243824a41f211cc78d18c501ee37a807b06c202ba076c70b01d9089e2e8862a8033174400c416f8ba205ba10fc5d109fd08762e884fa82e317440b8421b8ba219da007c5e3001d081e2ee800e83ff177c007416b82d6003a0b0c161001d07f62ea800e83f3186400741f78bb2003a0f9c5d7001d058e0b1800e82d305a400741e78c26003a0f0c4ed001d075630b800e839f19b400741cd8c1a003a0dcc4f7001d06de334800e836b13e400741af89e2003a0d6c10f0471000600082bc807700ec7dd41a582a63c120cdc72904f100d6124803483330d8c0d241938dfe3702011c02306e9009601281f6804f009c145418f804a0a0a0c6c07318a106161c182fa811b1694046409f941e027a0c1c62520e9060625381f282eb15a4025403f803600fa0b2c9990129057e92f804a82bb3c9c04a41539e52012a087cc65013d034e21d84ba802b0dc40a5837d1586034c57f87f50029034e08780d31605043e3fb814a81a7052c2c5809b043e1fd458540938bca003a00ac14b1e8a1cd4603804d0cae0d5c0028153002a043c2b38eed10fa3b3c2a6854b0fb23dc46aa86af0ed227d200ac35702963d14002865702a61fc492f804d0e6a2c1c3fb8593160606b40f880d3008a27444e789d918e233c444f8823161a1da40ae8b0102be005427080930f3a117481483d10215057e2a9856307163b746d6415d8ad620942c7829f001e11e42f385ad1345034e0698eb482a7052c0a987f11625054e42682730b622c0c2e1809b02963d1439a8c0706ae3aec0698045104a273c0078cf10b2203bc3b48ee3002210240b4822724a2178a069c769009a1cd479790250b2e081c22f8edd04f2042c42480d3031e051a0a6c1850335052e0c28cfa829306140f3412d830a48c208dc185242d00fe0c2803e822f06141c24113830a4362075c1851c8d036e0c28e6c816b06141cd40af830a2bd204fc185146902560c28ba4811706141cb407b830a2c9a033c1850b9d018e0c28b7280bf061456c4055830a1fe2029c1850e71006e00d8004808b20046c98371161100f66c9867c803b34545908d931645006e3b48bf510de3d4405a846b0f36065490a40178e163f4a00ac7351af500260c28f3104362c9a002c00500a604b2002c0051ade1e6c0c28005001e207c5d58d6f002e2e6400486ff0fda2e82004c185000a003c40f8bab0ffa06140028d6f013e006c00a80090e9e0ab413d85510e9a151c154840f0332003c40f8b751756211c277801d0c6a005c5cc8a3913a2273c6608bd519e200bc2c887f10fda46344d38b2917422c441da8365063e07d40ed824a801300543a680051ade027c00d801d001e207c5ff827b0aa218d400b8b990012151c33d84fb0566145c0c2800f103e2eac6b787f10fda2ca45d080210dfe02ec3fe800f103e2dd404f884713a2273c6388cf1051a)))) (q (q (q (ReplayFast.packedGroup 6 0x330444f81b1105a2e4451e8b130ad620c40f3805f00ce2b7431a81c9018a023a016c82500021fdc016405f83ce40cc7bd8fbd050500b6027829d0012013c00081e700ce052c05c81cf03e214c43b482cb10921334016404f80020024031883100be02bc589815f022a042c3fb804b17222d540e48d5913b2227c01b89cf17aa27446608b9b147a2cac0d887f31746076c06b804f019e0774126404f9ab2274465e811f0c7a05444a280870eca03142f780d1009d042e414805e81d30bb40a440d78bd6371a068c181075502be412805f80020024031856b1062079c0338635039e06dc02f80af17522c4c0258a3d02be04545cd8b9116aa35646ef81c90e1627444ec8cbd113e1dcc04783bf02fe418a057c0010012079c03381cf036e017c057809480bf079c156805f0ed206bc76f40af8012018c00a800103ce019c31a856b106209cc423882314622d3c5ca870b094627444ec89db1982227c44e81b102aa023c4cf903301c202ec16a83b5024d023e346901301a1019e04781ff040e16a48088fbd0b0d0006000806702e22094033c0010172079c000806300123d443b48849076a04641f18e6f059e0b6405785870afe02ec033813f028224d43de8293020e46140a78afd002a366a000c063001200040f38a1101ae042c589804b17222d545bb8d1f139e33c409184351745035e00081e71fce042c000c063001200043b488491dba0f7405b812d016e005440089cf19e204ec5c88b5516ee051c0918ba30f321fd407483d10226325c7de80d70b0d04ee41280b6822713bc3a640b7835e003c029c2db02d214c2000c27900a62ea44148053175200245898063002a20044e88cbd17362d54385877316ee2e4451e89d9113e273c6788cc10ad604ec16a83b51dba140419080bb0b06161c0338fbd023e081c000863520760efc7f6815a80a720940048063002a20044e7813b13e60b5476e816d0b06161c03384431f7a023422d851b040e069c1d283a702d205ac2cc83270ac202dc3fa8053022607ac11f89d717d2274465e8d6a80a71a6c02987dc822708ec0f440b7816e044c772871f02dd05b6031813b05aa3b741ed83b513e6337400480bb02da07647de808d08b6081c0b480d7064e00442b0854b002a20044e781270dfa064412e41d982da15fc0a0813f0176005440089cf024e1bf412e8d650fae1f0c293866303c2035c0c8cee502df08f437d416d80ce4044046857e8277058c04685870afe0384033412d904a012a093c27306e2418a08cc191030e161c7de800e81c720b422c40bf80fe09c41478ede815f3ef43a9408f9fe6081a036d0110119018e24c80479a0a02e2021c191030e02342c34041810e0672004d065001100d65c883f516690026004896107b200d40c687750c4a06bc103800f036614c43a640378aaa18e43484035860e002200cc0bf0b050026832801908f601040718035066a48bc27282b7015e002403181e71422189c312883b02de167472a8805139e2f5441281268033419405780630c3a092400c8a1111d2079c2f387f703b100660318249142204b4832804100c60adc41d8343008e15e42be80bb0492079c30e85e7006e02bc00480190fe6125417c808f00da010c93884dc811f05d437f8b891d262b52036c7ff13b232dc848882519be2b72031cbfb0083419401b80af0082038c2de847b0b5e018c0f5808f03ce01b42c240db87da3a841a9408f8082168c01b406d8886209406d40418082018c0478a1100da1fdc096406d811e28440f385e700823fac03180af0412079c2f380af001201b440089cf13b22f5444f8118811f010401b816d011d036e5cd81531f35023e01b8041011e018c0578849049e3a8c3ab80db0b0e110c3fa882501c9036e2c18587097a0cd419880b504da1bec02a408f806e010403180af108a212416a85830b0e1d5c3e287b90886117425e833503d602340b0820503c61bec72a813b01c902360078f8f03fd010604787f7006e023c18180b90afa079c0c181bf0082036c0238735092a02342af821f0881023e0578feb00c60c0c2f381e7011e2844104c8e903b320940cfcb9117362b7457c814712e9023e0578d251fd6273c4ec8bd5113e0c0c2f381e7011e046617981470231023e18181e70af2189401b81bf0082011c06d8735011e0152098c1470d15023e04782dd0abe087a05fc28304f615fa01bd065006e284409886250c4e079c05f80e309ca05bc0c6c82502e320b45a0416f9db60a9c0c68079040205bc10e805e817f04c401b80bf02e21fdc01b80bf049204b4508417194221ddc124861d00ce16147de83511b760cd205fc131006e02fc3fb8037026202fc50887770686011c21880bb0c3a09240f385e7015e00243f9880113b2227c848804f023320940cf40bf942218743bb8343008e079c2f380af001242440a380190fea20044e789d919e2227c194882516aa048c5d140198c3a079c10d8a110c4e05c40ec8249017e046420b8019037505c62988a191b2e13d415080108263419401b81e7104a3f9a096c335041204b2036c2490c4a28440df8170809f20044ec8cb71406227c31d863d0c7201b45cd8add16562e8c0e48e51025604c407884ab009e3a32096c12d066905c674a812d841e04b20a3c6370c762dda01bcbfb20ca3fac01b40eb9046492201bc063015e) (ReplayFast.packedGroup 6 0x743fb8043139e31ac01e801900022d446708823173a1e4c37f8a3113b2227c7bf8cf113a233046388cbd10622dc465182c51e96031458681b10502305407e846e818b0004021803d003200744e889cf18d6276444f8ce116a202e44118b9d0f2633c46518b7118e23d2c07786ff1efe209c4ed889d13ae2fa406288570dd20fb4110828707060d52062c31b173a20c442880c506ae0dec0ae8f8915c207540c240c5858a28c41cc8c1500ca109a00ecb51003a27444e789d913b631c46358bd5113e227405c884710463dfc5188b9502ca49245928b9d1e96215c1cc81a90f22471405980ce803300f43fa87f30dbe0064400882302c9027e7c483d90d62075431683308033273c6358bd519e2208c5b8816524922c942c788570a720062024c6ff013d00f605e86450c8e0314000804916a2213c3fb80eb22a600f44e889cf13b631c45ea889d104628c40b28b25173a0e6460d81db1e96034604180cf84ae245c03140c58fe6012203fcdab00fd012605e8641009102fe3ae8e610d8902f6021908a814f075415e40a5912a08d204fcc69198231c465e8645084205140aa8e35010e0a044aa82bf1c2902563b7874f0e9a27ec8c98d7880e7027c505406d99b207e40ea8961147d0146759829903f2296a021c073008e010c0368b9b02ea3fac589815f00022d9c51e87690e7621f4418880313a231c46608d0516823e7c0d8809500a20a0204accc1197a1b1436182b104fa179c7b7408b83420ee417880e880db1da443e806c810b00048a3407f8ee601ba03cc5f5201d01ce021804a80db21040e68feb0ed221f46828c4f108201cc747806d141101ce43e8f5102860b42036c2d909421d4c20c821c8087341402140679682047479780d91625018e2168df70855017e295852d1c7d015e498802d00e61092028c50f08fd013e467813507ee040a021c82708b100de328810120c100b649882c280330f3476980ae801308540e14001800200240a6800900960a74004804b012a09e4004c0190036002200cc0b91d16002600087791c7200dc0c68037005a00040048063002a20044e8801919822d048e18d630e5207ac79780b8803300240318019006e079c00087791092010c0278e8f00a2073c0db80b90a621d3c150859b05bd014674783b503fe081c0c380a500ea2a4c2d082d90fee16a40cd895d06a6041c37e8129158d013e00a8801139e33c4027837e8087018c1bb403780021de471c8043005a00640048063002a20c402880571002275c4e789d917d22f5465b889f00be28f45aa8ba3022a1c140e4803700ce1fdc59581db00da01e41fc80f512e501e604182a3052901b605e80f10255019e414804280bf209402140579002273c678836d104a2d540918b7680a3010c0319090808700b400087790012018c00a81e7109211c476e402d805a00240f8402d80122c4c4128066803300240318015000240740f58019008600b42528c851ac5010e00087150ef20a4480e849f078600243fa8edd109228440df828d05a60b343f991cd00f23a6c1008084803300043bc8e25093e00245898019104a00b638a87790522407424f83c303ce212443082d90086061c16f859d0f3207fc2cc80a70df5006600083c300c600243fa8edd1092284431385770afa0a34135808b00a10006000801b01723a2c000c001005a00645cd800902be2c4c5a083b7032e274466083210176015c2d28583105a079a02bc00902be2c4c5a083b700c6065c4e88cc1064202ec02581b113b622744ec889f238609545c88b77105a3e8c1db8a3d0ad620c40f385830b7a2b740e4901b0782023c72c83f10c7e0e7200cc02d053a209400080570b4a00240318015005a079c00c85830176209c3b487f315fa2cdc4248b39076a0d3a02bc8250012018c00a880113b622744ec889f139e33c44e88cc1005a00042b5883103ce02e402781f118aa422c413876916622cdc424859102aa06c41da80ef011e323c19081bd03922a9c05d8245158d013e4139260805b000402f802d03063b740278057142220a45d482a708c601e4298405780be012c016800103063b7481c884908861d5c3f980e4809f013c036402d8012018c02f815f1736065c4ed889d13b2227c4e78cf113a2330465e8b91147a012c5898001094e2ddc016814710522ea403f81750ed203143fa8ba30c9206c40678add0b7a02fc67a8f87142220f40f5805715f1033e4ec889f0392035c0e281cb0d2103160ba814716ee012c0178a3d094e325c2de80bf0362179c6848131038e14ac0e5850d0a161b0a016c04b00c62e4451e8009162615ac41881e7005a033c56e81c9018a0fb435080d11dfd01b62d2800903ce033c036405f80be0256412804e80bf025441280010012079c02780cf00be1694036d03900da160a02fc0630002079c067804f001200542b58831005a20044e889d913b6330465b889f113a019c02f8a03018a0fb4411912902aa267c068c3c5011d033e2de82710b063b7407082d4818b013c0f38009018a3b741ee846704e2161c808872104bd03160f382d502c60eb2057c0831ead019e027800904e5013e0f38769009e212202fc0632115013e05b8edc805b079c004863503fe058c16a83db1dba119c1de40018012018c000804f005a2c4c025815f16822e6c5aa83b7032e1c2c4e889d920c6)) (q (ReplayFast.packedGroup 6 0xa22019c801139e33c416289d1198231c46db89d717d228f431a864300822be4383907f02a204f44528505042e021c1068cbf112e113c11281ed00663252004c77909aa02640448af90bce07e40ea8707110a002403a40278032001c021882317222cac68a89d118e2009c01c8b131b6e015405c858b17462cac68a89cf17aa0d940ed89d717d227446608a3d009e00c457c870705c647142828de507f21e340a8813d041a085c4698ddf0007000c082403180a21de401887291cfe06dc0f98ab3076a20f4330808d1ee9013e5d18b2b0c6a010457c870705c637940d1853b080901063bc8030807302e4014c0070ef202642f381f903aa01d410a80e708861b6a013cb2b1a2a27446608c71000e1de480e8e2503d6110c0138b130cc20ed46d38848804f15bc01c80b88047200468a8d2502ee2c8c7068b16803300048de400784f200645cd80071a2a364c011400780322ea4414800680472cac3fa8ba2803b071c0bd80a9085e10ac4b482e70269001e4ec889f13a232f4000801916ce010c5c88b9b175228f40208f7f003a0054589800717461bfc6d587730166021c48b802700c200f456e812115f2276c44e89d717d23be41878d8102a21e3411c8c691d622d5423c84870e6a16c402680230052137201ec9d9196e27446608c71019203b4034402796ce274465e8a3d13b2227c7bf86ff00fe233c6d58773139e33c44eb8be9198231c45bb90611a9a0b145aa81cb0d2207040e4825700c206b456e878f15f22cac081804d13521cd41c38d8307c1001e3f986df003200745898043002a00045b38b9113b2227c0208f7f196e273c67889d1198231c465e8b9b175228f45bb8f4b1056418471f8b41036201bc4a980270dfa054c385870d0fea2d540348b2b027200f400381f500b6123c647805f076a1a2c2f3856d111a1b2201ec0ff13a233040d8806f11f2021c23c89cf10561b7c021801513b622746788bd5136e31c406082c904b212142f38151009e3b247698bed085208840ef83b504fe1bec3a180910eae045c3e1884a804f2d9c5cd89d118e23d2c4ec889f1efe28f46608b77036201bc4a98e3f20c21b7c4e78cf1197a1fd459581391b96009c00381f500b63e6c61b8dc10ada123c04084b2804f2ddc07f8a3d13a233040d8808700de276c44e89cf19e22f546388b670182009c24282ab1f360544027831d024a2fb200ec04113ae2fa44e88c71197a000400c8b6700862e445cd8ba9147a027c05c882b1e960aec01e8ba30dfe00745bb809b03922b7406387f715f22cac21b907f1bca1e3412b401d97362e8c37f89d118e23d2c18d89d9113e3dfc4ed889d139e33c44eb8be9197a28f441882c5003a2b740638af9086e41fc0378065084e04d200ec9cf19e22e8c1628b9b13a231c47a589d9113e3dfc4ed889d147a372c045801c807b000400c8b6700862e445cd89d118e22ea4020809f1e9602e418d89d9113e3dfc4e78cf113ae241c51e87f316ee418471f87f51656325c07f81391b96031c01e815315f212147488097016a0cec6f6409f939e33c44e8800116ce2e6c1ab808906fa0d9456e8b2b0fea06145d186ff0fee2ddc15a858f088601ac23c8735009a204a04dc39f13a232f45b38b9b0dfe36ac18d89d9113e3dfc4ed889d13ae2fa451e88310d22027c3fb80bf0396075c595404193b622744eb8be913a231c465e800100322d9c0218b9117362ea451e804117461bfc6d580b91056031400a82731b6e1dcc03f80b3010e018448b88a3013602c45bb87f716563be41878d81026a1e3429b81368163274465e86ff18e236dc03f88df0ee636ac05089d717d2276c32180cd02ae1e3c17789a921fa163411780b102e503160218b9100020314044837d018e2b72062cb6717360aec41589d1197a2e8c37f8dab13ae2fa451e80c515ba031c57c843720fe03345bb87f7165606948e282610a220862066c9d9113e273c6788643058a03cc0a8825712da085c05440c58636274465e8b6717362e8c37f8dab13b622744eb8be918e228f441881c9050a031404f8065010e2ddc12181790c99031e1ec838d22fa3e2419780df03aa0c92062c39f0636162c5b388310fee2e6c5d186ff0392027c4e88cbd1b56276c44e89d717d2276451e8b2b1df2031405f808704aa471407b81a4813f276c44e89d1197a027a062c1c9113e32dc2fd80c70d26066424640bf80ca02cc827409f8eba309a020c7f5008101864e88c711e96276444f89d7120e36dc1ac81fb00c202840648f9b191e25b4452809e80831fcc020409f8ada09a204dc9d71a1a2744638870b08a6303492086852515010600c8b2b06ca00045b3804317222e6c4e88c711e9602e44ed889d139e33c45ea8cc1147a2ddc09c863f007a026c6db81b100de021c09a819d1d922fb4216822d0d0e0b2201ec01916560d940008b6700862e445cd89d118e23d2c4ed889d13b2227c65b8ba9147a0c6c1ec82bb007a054c57c809f008217ec0e390f101520fdc1ca404193a232f405f8041016902fe3ae89ee816b0d944ed889d139e2f544e88c71197a0cfc19e80bf01fe088c066409f823e04cc05a88ae807b2d5438e8255007a2b74026838d11822ec404f403d93b232dc4e78bd5039203e4097401d839206ac3264019904a006400e87fd235a1bfc8a9401da2a6010c000803d0032) (ReplayFast.packedGroup 6 0x274465e8ba30e7620c431a80370bce07e40ea8075057200c4373853701ee04d4019894512d201740e387651aa202a2018c53b066d009e0068b9b000e000c0ba87fd01120df404f8add0c6a00e40c2402180da2d9c5cd81750ffa276c44e89d9113e27446388cbd174600445a080270732008401885e7107a37cc56e838310be0cc2018cb9b147a1da439d8831084a14040d782811c2a110c861806a80432e6c0ba87fd13b622745d1839900222d04013831b13ae2fa44e88c71147a1da439d88310c6a00c40a486e70a6e00dc01a8033045208bc01040318c6a01b40ba87fd13b622745d18789059600c40fc81d5107a01d401f82e9085a072456e838306320cba01fc53b00a200d6321802b8fee2dda006c0070006004419c873b00860004418802b07ea00d48df83fd14262cbc01f801515fa20043fa89d113b2276c59c8cbd18e2330444f889d0dfe36dc0228851084206c44d480870502124c00640458c822154024403f80220fd459787690fea2ce437f8d9313a2273c678803f06ae0dec1be8ae3158e06143fb81d5035e49848fc82b50ac6059a01fc3f500221fd459c8d9313ae2fa437f83ff07fa1da401f88510dce00f4007c425006e06bc02285310366003a022c42500e2015a01ecd9313b2227c7bf85e7251200ce0fc81d50b560142015c007000600443b4873b008600ac05e803d009e0054413804513b622744e88cc1197a20c459b8afd14261bfc1cc82d7084200ca027c03d005602f400380030086013c1bd837d104e00443b48b3715c62b1c6c98185139e06bc01c8c6b0c6a0acc42b404f802220c44008827009d014609a880113a232f408786ff084201ba027c9db113a276444f89cf18d6274465e831b166e284c37f8399084200fc3c988571efe1e440328266807f1fdc930403d800e000c00887f5245100e60ea80378ed200c605384248057001c001808500231da402980110053075405b4011892e3b741d683b108120a9c0088075037207e4157401f814e07fc009c1f900e9000e003873b008600044188003147a2d9c5c88b9b165605d41b28d1513a2273c4ed8cbd18e233045ea889d00262e8c00f835316820e641898e850462009c01083b7084200ec1d4828110c500867a58020804f071c1dd842a8043063c1408192803f34544e88cc118e232f41b28175147a1cec418839f00522c4c6db8e35118a10840594013800e010c01f8027003e470a001c0070e76010c0008831002600c40018353228e005440089db113a273c6788bd518d627446388cbd00e6422c4138b15166e2bf459c8019067a0cfc60186ff07323d2c6db81db046200b4140802b10ae385413b856d0f2203ec1054003806200040218013002a20044ec889f13a233046388cbd00e6001c39d8831108e000c42888530af60ff41fd827516322c846db8e3500121bfc4d4808705022404006c8fb0149000e0218847000e1da402980310026005440089db113a27446608c71197a01cc39d8831001a000c0108b2115f61bfc7a583991b6e00ce1408e150562410c1d44021800e1da4029880113b622744e78cf117aa31ac39d801918060cfc0ed80ef005a215c3c482cb07a2008405d8de10bce0a7c05b8edd075a2acc478402d8c8a191c06e808311aa245c03181c90d0e40dc6f040039002276c44e89cf19e22f5463589d1198231c40398b9316462c2c7a58019067a0cfc6db90c7010e0a0446888fb1386225401e802d10ae06a403e8003046d00b631a864703fe40dc2f38de0801b010c42380070ed2014c01880010026005440089db113a276444f89cf19e22f54635807310622d7458c8b5f16020034601839903b60b5c016808f00ee215c0e081c90b1e1e243c881d105960f44055402d8dfe276c44e89d1197a18d432286410c8e00b406e850112ca371c46a8edd020a024c08481b5015500c60218013002a20044e78cf117aa31ac003801f06a61cec8458827162a00643f98b30803f001c3b487990e9a06bc1658053003e0f441638edd075a329c0fc829e8027001c01483530002010c0139147063620c48458827162a2cdc5098b3906ca34548e286ff13a2273c4ec89db002632f4635889f113a08cc2108399005a215c7bf879104ae02fa016c6450c8e0342014c76900a60f6404c83b103f2075493d4027800e1da4021879905823024165874f035e258421281f903fa07dc01682c7054a0b341508417066a004406a9233031606ea003c00704f100262fb8110800f001c00488251751002641480078172009c3fb839f004e010c0048b8b00022d845d48a31000e1de45b887f50c822e740148015161a200471f8bf913a2273c4ec89db0916120c6608c6b19e2227c44e8b4f0f26010401c815115e6242c282829b116e0832014c0990bce07546ef824115ad009e05c800900862ea45c59249164a059468a89cf18d62f54678801916e2274466080070fe62e740138b0d006247145794027801200040148b608033190401b88571c7e36f47698077015d002601387f70172208c00c80270fea2e8c5bb8043172228f4003877900120054589880113a2275c4e789d913b631c46608be919e2227c44e8db7058a00cc6a68b5500722be4383907f008205442828217010e143465f40419e16410c21340398e4e1de473f80411fa207cc15485610abe151c3ee800f062e))) (q (q (ReplayFast.packedGroup 5 0xc000800916ce010c5c885e90016001c3b4880113a2273c6388cf10ade110c00686d51c4a1c9c5d18b55024600aa006c003001205c400080430012000c5b38b911eda02ec2f4800b07b20cc41c183810fee067a005c003025a00340a580070016000c021800100122d9c5c88b2b162620042f489d118e233042b784431af240940f587270e5219840be8094801b000c09680070016339403d80030ed21cec021800100122d9c5c88b2b15f220042f489d113ae2764638890717d2227c2b78373088635e4712902503d62e8c37e872704562d5464a8263095212bc18586ef00621a2a005c003000e010c0008831001a20b4005400d825a052c39d8825147a2d9c5c88b9b1626065c7b685e902ea274406580c3007638f412883c508aa0a046e0400b800604b400184a50006001c3b4804300020f6404c85e7001600245b38b911656377c1b28de115ba02ec248917d245e0ec41b5818903de089a005c0070ed202642f383d900061cec02180011062002451e8b6717222e6c59581470c7218f40ba83651a2a38f46f080170fe627644ed845501762e8c44f889d09220cc400e81eb03260a041cc8e4b01b60724917838d15b900264128003800e010c0008003001a0044005800f020e00240a7400f8fee00443b487291cfe36fc79786d50b2e36ec108845f033606e40fc81611092007c186815905510026000800700060034008800b008600543fb880113b622744ec889f139e33c463589d1198231c43b48b41166a2bf49308b310fea010459c8793165e36dc59c8a13166247e400482c50e4e0544797808703d633da006c00d023600040038769000600340058043001e041c3948f2f0026209c59580671842008a009c20301a6028a007c043002a0d4c003873b00022d0458a8a13165e2cd457e8d1513a2273c4ec89db18e233046358bd519e2227c44e90c71f3a438419f801916621fcc59c91c503b608c4571800f0e52215c6df8791094e002410681cb098d003e68a89db113a00b2005c769001604743938e63035e464c2128cd50025000e00380030096003c008829c801f000c025829d001b001c3b48029000e1da4029800d001e4524653400f9dba0ebc1538013109100363b480531dba421400f4003800e000c008873b00860004418800d147a2d9c5c88b9b168205d43fe89d1197a31c4660800f002a2c4c0d88f9d076e0c8406182771e960a02007c043001a2e440008b67000e2e6c0ba87fd13b2227c4eb8be9000600445a087f51746009c01083f307e200d47bf800f0bce00f4019868b0a5e1b9a007c769001d00d60088b4107e20fcc5cd81750ffa276444f89d717d2) (ReplayFast.packedGroup 3 0x17a45188b9516e2005c6f08cbf1f5e200431b80cb08aa113412889d91c7e323c44f83c5155e028402f91048017000c00d8046801320a45b040078006006c001886f01723c5c1ec8c9313e6462c0c481e48007000c096800d008600540058003000e1da4000883110022744638800916ce2e442f4856f0886003c36a8d790e4e1ca44fd91c30ab2025425087bd00b2074a007c015100227446388b6717222c4c2f4856f1eda01e451e8cc10e762e6c0ba8f4904fa37040d88280801b000c096800b0006001c021800100122d9c5c885e9001a02241be8ce50fea2b745cd8ba3002e364c5aa804d0e6a1fdc14b8b76801b)) (q (ReplayFast.packedGroup 2 0x36dc7d7824b10520c7c0568b7115e600bc24480248023000c04e800b003621bc4148b8b088a038a007c7ed0005002e001809d0016003600d82528017002c3f880028017000c00d80070016000c123809d00021fbc00a8801139e2f544e88c71001232648488829001a2c945ca8b7103b60432006d0911052) (ReplayFast.packedGroup 1 0x14001809d001a002c0018e1b08e606542f383b50ef2006c0078007048e0dc404e800100221a0c11388010a023a3c4e889cf0fde31c46608cf10012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H4 := by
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
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h64 h120 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z868,Z3902,Z868,Z868⟩,Z1547,Z2346⟩,⟨⟨(R u7 Z297 7),(R Z3313 u96 96),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z993,Z3979,Z993,Z993⟩,Z1752,Z2434⟩,⟨⟨Z493,Z3508,Z493,Z493⟩,⟨(R u71 Z1153 71),Z4052,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1905,Z2650⟩,⟨⟨Z656,Z3721,Z656,Z656⟩,⟨Z1403,Z4137,Z1403,Z1403⟩,(R Z2165 u105 105),(R u120 Z2794 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u61 (R u57 Z3112 57) 61),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z898,Z3920,Z898,Z898⟩,(R u32 Z1589 32),Z2369⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3351,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1034,Z3997,Z1034,Z1034⟩,Z1796,Z2470⟩,⟨⟨Z528,Z3569,Z528,Z528⟩,⟨(R (R Z1292 u25 25) u58 58),Z4070,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u70 Z1949 70),Z2682⟩,⟨⟨(R u7 Z703 7),Z3778,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1449 u25 25),Z4156,(R Z1449 u25 25),(R Z1449 u25 25)⟩,(R Z2218 u105 105),(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3205 u122 122) u125 125),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z931,Z3940,Z931,Z931⟩,(R (R Z1687 u105 105) u113 113),Z2388⟩,⟨⟨Z428,Z3388,Z428,Z428⟩,⟨(R u6 Z1071 6),Z4015,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1829,Z2560⟩,⟨⟨Z569,Z3618,Z569,Z569⟩,⟨(R (R Z1346 u25 25) u59 59),Z4089,(R (R Z1346 u25 25) u59 59),(R (R Z1346 u25 25) u59 59)⟩,(R u71 Z1993 71),(R u61 Z2715 61)⟩,⟨⟨(R u32 Z749 32),Z3818,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1487,Z2266,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3247,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z972,Z3960,Z972,Z972⟩,Z1724,Z2414⟩,⟨⟨Z460,Z3443,Z460,Z460⟩,⟨Z1110,Z4033,Z1110,Z1110⟩,Z1851,Z2601⟩,⟨⟨Z613,Z3658,Z613,Z613⟩,⟨(R u32 Z1380 32),Z4118,(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R u120 Z2045 120),Z2771⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3868,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1526,(R Z2326 u125 125),(R u120 Z2910 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u123 Z3085 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,Z3906,Z876,Z876⟩,Z1572,Z2356⟩,⟨⟨(R u71 Z303 71),Z3320,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z998,Z3983,Z998,Z998⟩,Z1760,Z2450⟩,⟨⟨Z501,Z3515,Z501,Z501⟩,⟨Z1163,Z4056,Z1163,Z1163⟩,(R u6 Z1920 6),Z2657⟩,⟨⟨(R u70 Z668 70),Z3746,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1410,Z4141,Z1410,Z1410⟩,(R Z2169 u122 122),Z2806⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u61 (R u57 Z3122 57) 61),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z905,Z3925,Z905,Z905⟩,(R (R u32 Z1609 32) u64 64),Z2376⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3357,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1041,Z4001,Z1041,Z1041⟩,Z1803,Z2476⟩,⟨⟨Z548,Z3575,Z548,Z548⟩,⟨Z1307,Z4075,Z1307,Z1307⟩,Z1958,(R u120 Z2686 120)⟩,⟨⟨(R u71 Z717 71),Z3784,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1468,Z4161,Z1468,Z1468⟩,Z2253,(R u120 Z2841 120)⟩⟩,⟨⟨⟨Z163,(R (R Z3209 u122 122) u125 125),Z163,Z163⟩,⟨Z939,Z3945,Z939,Z939⟩,Z1698,Z2393⟩,⟨⟨Z437,Z3413,Z437,Z437⟩,⟨(R u6 Z1077 6),Z4020,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1837,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨Z575,Z3627,Z575,Z575⟩,⟨(R u123 Z1355 123),Z4105,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u71 Z2000 71),Z2736⟩,⟨⟨(R u32 Z758 32),Z3825,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1494 32),Z2270,(R u120 Z2898 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3257,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z977,Z3965,Z977,Z977⟩,Z1731,Z2419⟩,⟨⟨Z469,Z3470,Z469,Z469⟩,⟨(R u7 Z1120 7),Z4038,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1880,(R (R Z2616 u49 49) u59 59)⟩,⟨⟨Z622,Z3689,Z622,Z622⟩,⟨Z1384,Z4123,Z1384,Z1384⟩,Z2059,(R u120 Z2781 120)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3876,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1531 u96 96),Z2330,(R u123 (R u121 Z3028 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3095,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z884,Z3910,Z884,Z884⟩,Z1578,Z2360⟩,⟨⟨(R u71 Z311 71),Z3327,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1002,Z3987,Z1002,Z1002⟩,Z1772,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z507,Z3546,Z507,Z507⟩,⟨Z1190,Z4061,Z1190,Z1190⟩,(R u6 Z1925 6),Z2667⟩,⟨⟨(R u70 Z676 70),Z3757,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1417,Z4146,Z1417,Z1417⟩,(R (R (R Z2193 u41 41) u44 44) u59 59),Z2823⟩⟩,⟨⟨⟨Z88,Z3158,Z88,Z88⟩,⟨Z913,Z3929,Z913,Z913⟩,Z1640,Z2380⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3375,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R Z1051 u69 69),Z4005,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1820 u44 44),Z2483⟩,⟨⟨(R Z553 u44 44),Z3591,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R (R Z1318 u89 89) u122 122),Z4080,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u7 Z1971 7),(R u120 Z2690 120)⟩,⟨⟨(R u71 Z726 71),Z3791,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1479 u89 89) u125 125),Z2258,Z2846⟩⟩,⟨⟨⟨Z189,(R u61 Z3226 61),Z189,Z189⟩,⟨Z949,Z3949,Z949,Z949⟩,Z1705,Z2401⟩,⟨⟨Z446,Z3424,Z446,Z446⟩,⟨(R u70 Z1093 70),Z4024,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1841,Z2583⟩,⟨⟨Z579,Z3641,Z579,Z579⟩,⟨(R u123 Z1367 123),Z4110,(R u123 Z1367 123),(R u123 Z1367 123)⟩,Z2005,(R Z2750 u125 125)⟩,⟨⟨Z778,Z3859,Z778,Z778⟩,Z1500,Z2276,(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3293,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z981,Z3969,Z981,Z981⟩,Z1742,Z2424⟩,⟨⟨Z477,Z3479,Z477,Z477⟩,⟨(R u7 Z1130 7),Z4042,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1886,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R Z630 u69 69),Z3708,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u32 Z1388 32),Z4127,(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2785⟩,⟨⟨Z850,Z3883,Z850,Z850⟩,(R u32 Z1536 32),Z2334,(R u123 (R u121 Z3038 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3104 u122 122),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z3916,Z894,Z894⟩,(R Z1583 u96 96),Z2365⟩,⟨⟨Z315,Z3335,Z315,Z315⟩,⟨(R Z1025 u5 5),Z3993,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1778,Z2464⟩,⟨⟨Z524,Z3563,Z524,Z524⟩,⟨(R Z1210 u96 96),Z4066,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u70 Z1941 70),Z2677⟩,⟨⟨Z686,Z3762,Z686,Z686⟩,⟨(R Z1424 u96 96),Z4151,(R Z1424 u96 96),(R Z1424 u96 96)⟩,Z2201,(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3184 u58 58) u64 64),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z925,Z3935,Z925,Z925⟩,(R (R Z1661 u41 41) u49 49),Z2384⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3382,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1057,Z4011,Z1057,Z1057⟩,(R Z1825 u44 44),Z2487⟩,⟨⟨Z564,Z3613,Z564,Z564⟩,⟨Z1322,Z4084,Z1322,Z1322⟩,(R u7 Z1977 7),Z2697⟩,⟨⟨(R u71 Z732 71),Z3810,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1483 32),Z2262,(R u120 Z2887 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u123 Z3242 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z954,Z3955,Z954,Z954⟩,Z1716,Z2410⟩,⟨⟨Z453,Z3433,Z453,Z453⟩,⟨(R u70 Z1100 70),Z4029,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1847,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z607,Z3647,Z607,Z607⟩,⟨(R u32 Z1376 32),Z4114,(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R Z2034 u56 56),Z2758⟩,⟨⟨(R Z791 u96 96),Z3863,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1514,Z2311,(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u120 Z3301 120),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z987,Z3975,Z987,Z987⟩,Z1746,Z2430⟩,⟨⟨Z484,Z3498,Z484,Z484⟩,⟨(R u71 Z1146 71),Z4047,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1895,(R u123 Z2638 123)⟩,⟨⟨(R u6 Z648 6),Z3715,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u32 Z1392 32),Z4132,(R u32 Z1392 32),(R u32 Z1392 32)⟩,Z2156,(R u120 Z2790 120)⟩,⟨⟨Z858,Z3897,Z858,Z858⟩,(R u32 Z1540 32),Z2341,(R u123 Z3050 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3076 u44 44) u58 58) u59 59),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z872,Z3903,Z872,Z872⟩,Z1552,Z2348⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3317,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z994,Z3980,Z994,Z994⟩,Z1754,Z2435⟩,⟨⟨Z495,Z3509,Z495,Z495⟩,⟨(R u71 Z1155 71),Z4053,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1912 6),Z2651⟩,⟨⟨(R u70 Z661 70),Z3722,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1404,Z4138,Z1404,Z1404⟩,(R (R Z2166 u105 105) u122 122),Z2796⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u61 (R u57 Z3116 57) 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z900,Z3921,Z900,Z900⟩,(R u32 Z1590 32),Z2371⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3352,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1035,Z3998,Z1035,Z1035⟩,Z1797,Z2472⟩,⟨⟨Z529,Z3570,Z529,Z529⟩,⟨(R (R Z1293 u25 25) u58 58),Z4071,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u70 Z1950 70),Z2683⟩,⟨⟨(R u7 Z704 7),Z3780,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1456,Z4157,Z1456,Z1456⟩,Z2250,(R u120 Z2838 120)⟩⟩,⟨⟨⟨Z141,(R (R Z3206 u122 122) u125 125),Z141,Z141⟩,⟨Z933,Z3941,Z933,Z933⟩,Z1693,Z2389⟩,⟨⟨Z431,Z3390,Z431,Z431⟩,⟨(R u6 Z1073 6),Z4016,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1832,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z570,Z3619,Z570,Z570⟩,⟨(R Z1347 u59 59),Z4102,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z1994 71),(R Z2723 u49 49)⟩,⟨⟨(R u32 Z751 32),Z3820,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1488,Z2267,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u123 Z3254 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z973,Z3961,Z973,Z973⟩,Z1725,Z2415⟩,⟨⟨Z463,Z3446,Z463,Z463⟩,⟨(R u7 Z1113 7),Z4034,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1852,Z2604⟩,⟨⟨Z616,Z3661,Z616,Z616⟩,⟨(R u32 Z1381 32),Z4120,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R u120 Z2049 120),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z821 65),Z3871,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1528 u96 96),(R (R Z2327 u105 105) u125 125),(R u120 Z2911 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u123 Z3086 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3907,Z878,Z878⟩,Z1573,Z2357⟩,⟨⟨(R u71 Z308 71),Z3321,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z999,Z3984,Z999,Z999⟩,Z1763,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z503,Z3517,Z503,Z503⟩,⟨(R u32 Z1168 32),Z4057,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u6 Z1921 6),Z2661⟩,⟨⟨(R u70 Z670 70),Z3749,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1411,Z4142,Z1411,Z1411⟩,Z2170,Z2817⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u61 (R u57 Z3123 57) 61),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z907,Z3926,Z907,Z907⟩,(R (R u32 Z1610 32) u64 64),Z2377⟩,⟨⟨Z368,Z3359,Z368,Z368⟩,⟨Z1043,Z4002,Z1043,Z1043⟩,Z1806,Z2478⟩,⟨⟨(R Z550 u44 44),Z3577,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1312,Z4076,Z1312,Z1312⟩,(R u7 Z1965 7),Z2687⟩,⟨⟨(R u71 Z720 71),Z3786,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4165,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2254,Z2843⟩⟩,⟨⟨⟨Z164,(R Z3210 u122 122),Z164,Z164⟩,⟨Z945,Z3946,Z945,Z945⟩,Z1699,Z2394⟩,⟨⟨Z440,Z3415,Z440,Z440⟩,⟨(R u70 Z1086 70),Z4021,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1838,(R Z2567 u58 58)⟩,⟨⟨Z576,Z3629,Z576,Z576⟩,⟨(R u123 Z1357 123),Z4106,(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R u71 Z2002 71),Z2742⟩,⟨⟨Z761,Z3830,Z761,Z761⟩,(R u32 Z1496 32),Z2271,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z3261 u125 125),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z978,Z3966,Z978,Z978⟩,Z1733,Z2420⟩,⟨⟨Z472,Z3471,Z472,Z472⟩,⟨(R u7 Z1122 7),Z4039,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1881,(R Z2617 u49 49)⟩,⟨⟨Z625,Z3690,Z625,Z625⟩,⟨Z1385,Z4124,Z1385,Z1385⟩,Z2117,(R u120 Z2782 120)⟩,⟨⟨Z845,Z3878,Z845,Z845⟩,(R Z1533 u96 96),Z2331,(R u123 (R u121 Z3029 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3096,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z886,Z3911,Z886,Z886⟩,Z1579,Z2361⟩,⟨⟨(R u71 Z312 71),Z3328,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1003,Z3988,Z1003,Z1003⟩,Z1773,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z510,Z3547,Z510,Z510⟩,⟨(R u120 Z1193 120),Z4062,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u70 Z1935 70),(R Z2673 u56 56)⟩,⟨⟨(R u70 Z677 70),Z3758,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1421,Z4147,Z1421,Z1421⟩,(R (R (R Z2194 u41 41) u44 44) u59 59),Z2824⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u61 Z3166 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z916,Z3930,Z916,Z916⟩,(R u1 Z1644 1),Z2381⟩,⟨⟨(R u65 Z396 65),Z3376,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1053 u69 69),Z4006,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R Z1821 u44 44),Z2484⟩,⟨⟨Z557,Z3602,Z557,Z557⟩,⟨(R (R Z1319 u89 89) u122 122),Z4081,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u7 Z1973 7),(R u120 Z2691 120)⟩,⟨⟨(R u71 Z727 71),Z3792,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1480 u89 89) u125 125),Z2259,Z2847⟩⟩,⟨⟨⟨Z190,(R u61 Z3227 61),Z190,Z190⟩,⟨Z950,Z3950,Z950,Z950⟩,Z1707,Z2406⟩,⟨⟨Z448,Z3425,Z448,Z448⟩,⟨(R u70 Z1095 70),Z4025,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1842,Z2586⟩,⟨⟨Z580,Z3642,Z580,Z580⟩,⟨(R u123 Z1368 123),Z4111,(R u123 Z1368 123),(R u123 Z1368 123)⟩,Z2011,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z786 u96 96),Z3860,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1506,(R u61 Z2279 61),(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u120 Z3295 120),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z982,Z3970,Z982,Z982⟩,Z1743,Z2425⟩,⟨⟨Z478,Z3488,Z478,Z478⟩,⟨(R u71 Z1139 71),Z4043,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1889,(R u123 Z2625 123)⟩,⟨⟨(R Z631 u69 69),Z3710,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1389,Z4129,Z1389,Z1389⟩,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2786⟩,⟨⟨Z852,Z3885,Z852,Z852⟩,(R u32 Z1537 32),Z2335,(R u123 (R u121 Z3039 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u61 (R u57 Z3106 57) 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z895,Z3917,Z895,Z895⟩,(R Z1584 u96 96),Z2366⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3337,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1028 u5 5),Z3994,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1783,Z2466⟩,⟨⟨Z525,Z3564,Z525,Z525⟩,⟨Z1269,Z4067,Z1269,Z1269⟩,(R u70 Z1944 70),(R u120 Z2678 120)⟩,⟨⟨(R u7 Z691 7),Z3763,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1426 u96 96),Z4152,(R Z1426 u96 96),(R Z1426 u96 96)⟩,(R u123 Z2202 123),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3198,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,Z3936,Z926,Z926⟩,(R u65 Z1670 65),Z2385⟩,⟨⟨Z421,Z3384,Z421,Z421⟩,⟨(R u6 Z1060 6),Z4012,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1826,Z2541⟩,⟨⟨Z566,Z3614,Z566,Z566⟩,⟨Z1339,Z4085,Z1339,Z1339⟩,(R u7 Z1978 7),Z2700⟩,⟨⟨Z735,Z3811,Z735,Z735⟩,(R u32 Z1484 32),Z2263,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u123 Z3243 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z957,Z3956,Z957,Z957⟩,Z1720,Z2411⟩,⟨⟨Z454,Z3437,Z454,Z454⟩,⟨(R u70 Z1102 70),Z4030,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1848,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z609,Z3651,Z609,Z609⟩,⟨Z1377,Z4115,Z1377,Z1377⟩,(R Z2035 u56 56),Z2759⟩,⟨⟨Z792,Z3864,Z792,Z792⟩,Z1516,Z2317,(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3302,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z988,Z3976,Z988,Z988⟩,Z1748,Z2431⟩,⟨⟨Z486,Z3500,Z486,Z486⟩,⟨(R u71 Z1148 71),Z4048,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1900 u69 69),(R Z2643 u113 113)⟩,⟨⟨(R u6 Z650 6),Z3716,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u32 Z1393 32),Z4133,(R u32 Z1393 32),(R u32 Z1393 32)⟩,Z2158,(R u120 Z2791 120)⟩,⟨⟨Z860,Z3898,Z860,Z860⟩,(R u32 Z1541 32),Z2342,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3078 u44 44) u58 58) u64 64),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,Z3904,Z873,Z873⟩,Z1560,Z2353⟩,⟨⟨(R u71 Z301 71),Z3318,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z995,Z3981,Z995,Z995⟩,Z1757,Z2437⟩,⟨⟨Z496,Z3510,Z496,Z496⟩,⟨(R u71 Z1156 71),Z4054,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1915 6),Z2655⟩,⟨⟨(R u70 Z664 70),Z3724,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1405,Z4139,Z1405,Z1405⟩,(R (R Z2167 u105 105) u122 122),Z2797⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u61 (R u57 Z3117 57) 61),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z902,Z3922,Z902,Z902⟩,(R u32 Z1595 32),Z2372⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3353,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1037,Z3999,Z1037,Z1037⟩,Z1798,Z2474⟩,⟨⟨Z532,Z3572,Z532,Z532⟩,⟨(R Z1295 u58 58),Z4072,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1951 70),(R u120 Z2684 120)⟩,⟨⟨(R u7 Z706 7),Z3782,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1457,Z4159,Z1457,Z1457⟩,Z2251,(R u120 Z2839 120)⟩⟩,⟨⟨⟨Z161,(R (R Z3207 u122 122) u125 125),Z161,Z161⟩,⟨Z935,Z3942,Z935,Z935⟩,Z1695,Z2390⟩,⟨⟨Z433,Z3410,Z433,Z433⟩,⟨(R u6 Z1074 6),Z4017,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1834,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z572,Z3620,Z572,Z572⟩,⟨Z1353,Z4103,Z1353,Z1353⟩,(R u71 Z1997 71),Z2729⟩,⟨⟨Z752,Z3823,Z752,Z752⟩,(R u32 Z1492 32),Z2268,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u123 Z3255 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z975,Z3962,Z975,Z975⟩,Z1727,Z2416⟩,⟨⟨Z466,Z3456,Z466,Z466⟩,⟨(R u7 Z1116 7),Z4036,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1874 u5 5),Z2613⟩,⟨⟨Z618,Z3663,Z618,Z618⟩,⟨(R u32 Z1382 32),Z4121,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u120 Z2051 120),(R Z2777 u56 56)⟩,⟨⟨(R u65 Z824 65),Z3874,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1529 u96 96),(R (R Z2328 u105 105) u125 125),(R u123 (R u121 Z3026 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u123 Z3087 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z3908,Z880,Z880⟩,Z1575,Z2358⟩,⟨⟨(R u71 Z309 71),Z3322,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1000,Z3985,Z1000,Z1000⟩,Z1768,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z504,Z3519,Z504,Z504⟩,⟨(R u32 Z1174 32),Z4058,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u6 Z1923 6),Z2662⟩,⟨⟨(R u70 Z673 70),Z3754,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1415,Z4144,Z1415,Z1415⟩,Z2188,Z2818⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u61 (R u57 Z3124 57) 61),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z909,Z3927,Z909,Z909⟩,(R (R u32 Z1612 32) u64 64),Z2378⟩,⟨⟨(R u1 Z370 1),Z3372,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1045,Z4003,Z1045,Z1045⟩,Z1811,Z2480⟩,⟨⟨(R Z551 u44 44),Z3578,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1316 u89 89),Z4078,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u7 Z1967 7),Z2688⟩,⟨⟨(R u71 Z721 71),Z3787,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4166,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2256,Z2844⟩⟩,⟨⟨⟨Z187,Z3211,Z187,Z187⟩,⟨Z947,Z3947,Z947,Z947⟩,Z1701,Z2395⟩,⟨⟨Z442,Z3417,Z442,Z442⟩,⟨(R u70 Z1089 70),Z4022,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1839,Z2579⟩,⟨⟨Z577,Z3632,Z577,Z577⟩,⟨Z1365,Z4107,Z1365,Z1365⟩,(R u71 Z2003 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z769,Z3854,Z769,Z769⟩,(R u32 Z1497 32),Z2272,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3291,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z979,Z3967,Z979,Z979⟩,Z1736,Z2421⟩,⟨⟨Z473,Z3472,Z473,Z473⟩,⟨(R u7 Z1127 7),Z4040,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1883,(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R Z627 u69 69),Z3696,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u32 Z1386 32),Z4125,(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2135,(R u120 Z2783 120)⟩,⟨⟨Z847,Z3880,Z847,Z847⟩,Z1534,Z2332,(R u123 (R u121 Z3036 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3097,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z889,Z3912,Z889,Z889⟩,(R Z1581 u96 96),Z2362⟩,⟨⟨(R u71 Z313 71),Z3331,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1005,Z3991,Z1005,Z1005⟩,Z1774,Z2462⟩,⟨⟨Z512,Z3548,Z512,Z512⟩,⟨(R u120 Z1196 120),Z4063,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u70 Z1938 70),(R u120 Z2674 120)⟩,⟨⟨(R u70 Z679 70),Z3759,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R Z1422 u96 96),Z4148,(R Z1422 u96 96),(R Z1422 u96 96)⟩,(R (R Z2195 u44 44) u59 59),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u61 Z3167 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z919,Z3933,Z919,Z919⟩,(R u1 Z1647 1),Z2382⟩,⟨⟨(R u65 Z399 65),Z3378,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1054 u69 69),Z4009,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1823 u44 44),Z2485⟩,⟨⟨Z560,Z3610,Z560,Z560⟩,⟨(R (R Z1320 u89 89) u122 122),Z4082,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u7 Z1974 7),(R u120 Z2692 120)⟩,⟨⟨(R u71 Z729 71),Z3799,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1481,Z2260,Z2858⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3231,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z951,Z3951,Z951,Z951⟩,Z1710,Z2408⟩,⟨⟨Z450,Z3427,Z450,Z450⟩,⟨(R u70 Z1097 70),Z4026,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1843,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z602 u5 5),Z3644,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1369 u89 89),Z4112,(R Z1369 u89 89),(R Z1369 u89 89)⟩,Z2016,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z789 u96 96),Z3861,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1512,Z2304,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3296,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z983,Z3973,Z983,Z983⟩,Z1744,Z2427⟩,⟨⟨Z480,Z3489,Z480,Z480⟩,⟨(R u71 Z1142 71),Z4045,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1890,(R u123 Z2629 123)⟩,⟨⟨Z633,Z3712,Z633,Z633⟩,⟨Z1390,Z4130,Z1390,Z1390⟩,(R (R Z2143 u44 44) u58 58),Z2787⟩,⟨⟨Z854,Z3886,Z854,Z854⟩,(R u32 Z1538 32),Z2336,(R u123 (R u121 Z3040 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u61 (R u57 Z3110 57) 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z896,Z3918,Z896,Z896⟩,(R Z1585 u96 96),Z2367⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3339,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1031,Z3995,Z1031,Z1031⟩,Z1794,Z2467⟩,⟨⟨Z526,Z3566,Z526,Z526⟩,⟨Z1286,Z4068,Z1286,Z1286⟩,(R u70 Z1946 70),(R u120 Z2679 120)⟩,⟨⟨(R u7 Z694 7),Z3775,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1427 u96 96),Z4153,(R Z1427 u96 96),(R Z1427 u96 96)⟩,Z2203,(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3200,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,Z3937,Z928,Z928⟩,(R u65 Z1673 65),Z2386⟩,⟨⟨Z424,Z3385,Z424,Z424⟩,⟨(R u6 Z1065 6),Z4013,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1827,Z2554⟩,⟨⟨Z567,Z3615,Z567,Z567⟩,⟨(R (R Z1344 u25 25) u59 59),Z4087,(R (R Z1344 u25 25) u59 59),(R (R Z1344 u25 25) u59 59)⟩,(R u71 Z1988 71),(R u61 Z2702 61)⟩,⟨⟨Z739,Z3816,Z739,Z739⟩,(R u32 Z1485 32),Z2264,(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u123 Z3244 123),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z958,Z3958,Z958,Z958⟩,Z1721,Z2412⟩,⟨⟨Z457,Z3439,Z457,Z457⟩,⟨(R u70 Z1103 70),Z4031,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1849,(R Z2593 u122 122)⟩,⟨⟨Z610,Z3653,Z610,Z610⟩,⟨Z1378,Z4116,Z1378,Z1378⟩,(R u120 Z2040 120),Z2760⟩,⟨⟨(R u1 Z795 1),Z3865,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1517,(R (R Z2323 u105 105) u125 125),(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u120 Z3304 120),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z990,Z3977,Z990,Z990⟩,Z1749,Z2432⟩,⟨⟨Z487,Z3501,Z487,Z487⟩,⟨(R u71 Z1150 71),Z4049,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1901 u69 69),Z2647⟩,⟨⟨(R u6 Z651 6),Z3718,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u32 Z1394 32),Z4134,(R u32 Z1394 32),(R u32 Z1394 32)⟩,Z2161,(R u120 Z2792 120)⟩,⟨⟨Z863,Z3900,Z863,Z863⟩,(R u32 Z1543 32),Z2343,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R u123 Z3083 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,Z3905,Z875,Z875⟩,Z1571,Z2354⟩,⟨⟨(R u71 Z302 71),Z3319,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z997,Z3982,Z997,Z997⟩,Z1758,Z2439⟩,⟨⟨Z500,Z3512,Z500,Z500⟩,⟨Z1158,Z4055,Z1158,Z1158⟩,(R u6 Z1918 6),Z2656⟩,⟨⟨(R u70 Z667 70),Z3743,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1409,Z4140,Z1409,Z1409⟩,(R (R Z2168 u105 105) u122 122),Z2804⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u61 (R u57 Z3118 57) 61),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z903,Z3924,Z903,Z903⟩,(R u32 Z1601 32),Z2374⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3355,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1039,Z4000,Z1039,Z1039⟩,Z1799,Z2475⟩,⟨⟨Z538,Z3574,Z538,Z538⟩,⟨Z1306,Z4074,Z1306,Z1306⟩,Z1952,(R u120 Z2685 120)⟩,⟨⟨(R u71 Z714 71),Z3783,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1462,Z4160,Z1462,Z1462⟩,Z2252,(R u120 Z2840 120)⟩⟩,⟨⟨⟨Z162,(R Z3208 u125 125),Z162,Z162⟩,⟨Z937,Z3944,Z937,Z937⟩,Z1696,Z2392⟩,⟨⟨Z434,Z3412,Z434,Z434⟩,⟨(R u6 Z1076 6),Z4018,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1836,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z574,Z3623,Z574,Z574⟩,⟨Z1354,Z4104,Z1354,Z1354⟩,(R u71 Z1999 71),Z2730⟩,⟨⟨(R u32 Z755 32),Z3824,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1493 32),Z2269,(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u123 Z3256 123),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z976,Z3964,Z976,Z976⟩,Z1730,Z2418⟩,⟨⟨Z468,Z3469,Z468,Z468⟩,⟨(R u7 Z1118 7),Z4037,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1876 u5 5),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨Z619,Z3670,Z619,Z619⟩,⟨Z1383,Z4122,Z1383,Z1383⟩,(R u120 Z2054 120),(R u120 Z2780 120)⟩,⟨⟨(R u65 Z830 65),Z3875,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1530 u96 96),Z2329,(R u123 (R u121 Z3027 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u123 Z3088 123),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z882,Z3909,Z882,Z882⟩,Z1576,Z2359⟩,⟨⟨(R u71 Z310 71),Z3324,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1001,Z3986,Z1001,Z1001⟩,Z1769,(R Z2459 u64 64)⟩,⟨⟨Z506,Z3545,Z506,Z506⟩,⟨(R Z1186 u56 56),Z4060,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u6 Z1924 6),Z2663⟩,⟨⟨(R u70 Z674 70),Z3756,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1416,Z4145,Z1416,Z1416⟩,(R (R (R Z2191 u41 41) u44 44) u59 59),Z2819⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u61 Z3129 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z911,Z3928,Z911,Z911⟩,(R (R u32 Z1613 32) u64 64),Z2379⟩,⟨⟨(R u1 Z379 1),Z3373,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1048,Z4004,Z1048,Z1048⟩,Z1812,Z2482⟩,⟨⟨(R Z552 u44 44),Z3579,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R (R Z1317 u89 89) u122 122),Z4079,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u7 Z1968 7),Z2689⟩,⟨⟨(R u71 Z723 71),Z3789,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1478 u125 125),Z4167,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2257,Z2845⟩⟩,⟨⟨⟨Z188,(R u61 Z3225 61),Z188,Z188⟩,⟨Z948,Z3948,Z948,Z948⟩,Z1704,Z2399⟩,⟨⟨Z443,Z3422,Z443,Z443⟩,⟨(R u70 Z1091 70),Z4023,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1840,Z2580⟩,⟨⟨Z578,Z3633,Z578,Z578⟩,⟨(R u123 Z1366 123),Z4108,(R u123 Z1366 123),(R u123 Z1366 123)⟩,(R u71 Z2004 71),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z772,Z3858,Z772,Z772⟩,Z1499,Z2274,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u120 Z3292 120),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z980,Z3968,Z980,Z980⟩,Z1741,Z2422⟩,⟨⟨Z474,Z3477,Z474,Z474⟩,⟨(R u7 Z1129 7),Z4041,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1884,(R Z2619 u59 59)⟩,⟨⟨(R Z628 u69 69),Z3707,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u32 Z1387 32),Z4126,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2784⟩,⟨⟨Z849,Z3881,Z849,Z849⟩,(R u32 Z1535 32),Z2333,(R u123 (R u121 Z3037 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3098,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z892,Z3915,Z892,Z892⟩,(R Z1582 u96 96),Z2363⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3333,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1011,Z3992,Z1011,Z1011⟩,Z1775,Z2463⟩,⟨⟨Z522,Z3550,Z522,Z522⟩,⟨(R u120 Z1202 120),Z4065,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u70 Z1940 70),Z2676⟩,⟨⟨Z682,Z3760,Z682,Z682⟩,⟨(R Z1423 u96 96),Z4150,(R Z1423 u96 96),(R Z1423 u96 96)⟩,(R (R Z2196 u41 41) u59 59),(R Z2830 u56 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3178,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z921,Z3934,Z921,Z921⟩,(R u1 Z1653 1),Z2383⟩,⟨⟨(R u65 Z405 65),Z3380,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1055 u69 69),Z4010,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1824 u44 44),Z2486⟩,⟨⟨Z561,Z3611,Z561,Z561⟩,⟨(R Z1321 u122 122),Z4083,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u7 Z1976 7),Z2693⟩,⟨⟨(R u71 Z730 71),Z3803,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1482 32),Z2261,(R u120 Z2886 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3236 u59 59) u64 64),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z952,Z3952,Z952,Z952⟩,Z1715,Z2409⟩,⟨⟨Z451,Z3432,Z451,Z451⟩,⟨(R u70 Z1099 70),Z4027,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1846,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z604 u5 5),Z3645,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨Z1375,Z4113,Z1375,Z1375⟩,Z2022,Z2753⟩,⟨⟨(R Z790 u96 96),Z3862,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1513,Z2306,(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u120 Z3298 120),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z986,Z3974,Z986,Z986⟩,Z1745,Z2429⟩,⟨⟨Z481,Z3491,Z481,Z481⟩,⟨(R u71 Z1144 71),Z4046,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1892,Z2630⟩,⟨⟨(R u6 Z644 6),Z3713,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1391,Z4131,Z1391,Z1391⟩,Z2154,Z2788⟩,⟨⟨Z856,Z3896,Z856,Z856⟩,(R u32 Z1539 32),Z2340,(R u123 (R u121 Z3041 121) 123)⟩⟩⟩,⟨⟨⟨⟨Z35,(R u61 (R u57 Z3111 57) 61),Z35,Z35⟩,⟨Z897,Z3919,Z897,Z897⟩,Z1586,Z2368⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3341,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1032,Z3996,Z1032,Z1032⟩,Z1795,Z2469⟩,⟨⟨Z527,Z3568,Z527,Z527⟩,⟨(R (R Z1291 u25 25) u58 58),Z4069,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u70 Z1947 70),(R u120 Z2680 120)⟩,⟨⟨(R u7 Z697 7),Z3776,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1428,Z4155,Z1428,Z1428⟩,(R u123 Z2215 123),(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3204,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z929,Z3938,Z929,Z929⟩,(R u65 Z1679 65),Z2387⟩,⟨⟨Z425,Z3386,Z425,Z425⟩,⟨(R u6 Z1069 6),Z4014,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1828,Z2557⟩,⟨⟨Z568,Z3616,Z568,Z568⟩,⟨(R (R Z1345 u25 25) u59 59),Z4088,(R (R Z1345 u25 25) u59 59),(R (R Z1345 u25 25) u59 59)⟩,(R u71 Z1991 71),Z2703⟩,⟨⟨(R u32 Z745 32),Z3817,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1486,Z2265,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3245,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z963,Z3959,Z963,Z963⟩,Z1722,Z2413⟩,⟨⟨Z459,Z3441,Z459,Z459⟩,⟨Z1105,Z4032,Z1105,Z1105⟩,Z1850,Z2594⟩,⟨⟨Z612,Z3656,Z612,Z612⟩,⟨Z1379,Z4117,Z1379,Z1379⟩,(R u120 Z2043 120),Z2770⟩,⟨⟨(R u1 Z804 1),Z3866,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1525,(R (R Z2325 u105 105) u125 125),(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u120 Z3307 120),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z992,Z3978,Z992,Z992⟩,Z1751,Z2433⟩,⟨⟨Z490,Z3505,Z490,Z490⟩,⟨(R u71 Z1152 71),Z4051,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1902 u69 69),Z2649⟩,⟨⟨(R u6 Z653 6),Z3719,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1395,Z4135,Z1395,Z1395⟩,(R (R Z2164 u105 105) u122 122),(R u120 Z2793 120)⟩,⟨⟨Z866,Z3901,Z866,Z866⟩,(R u32 Z1544 32),Z2345,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
