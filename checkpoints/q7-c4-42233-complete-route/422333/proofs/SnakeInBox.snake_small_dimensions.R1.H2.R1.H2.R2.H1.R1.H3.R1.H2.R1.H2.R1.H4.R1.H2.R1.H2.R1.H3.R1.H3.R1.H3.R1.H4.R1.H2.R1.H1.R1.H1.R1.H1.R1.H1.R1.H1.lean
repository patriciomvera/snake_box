import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1812694 : Store4 := (node (node (node (node (node (lf 548883) (lf 46734143692867) (lf 6913040483) (lf 3326223)) (node (lf 837756402579759250) (lf 1053955576194228418) (lf 15638257865) (lf 3375473)) (node (lf 15436464295) (lf 121510599237829) (lf 69826438291535) (lf 128657088397396)) (node (lf 1466531) (lf 123709890978005) (lf 8389615707) (lf 1466531))) (node (node (lf 13825851550) (lf 1026937276696404162) (lf 15772442787) (lf 3342663)) (node (lf 14832345237) (lf 15906611405) (lf 1071986469458690250) (lf 3416479)) (node (lf 837765199746654370) (lf 103367511432038389123694614) (lf 140203773452463) (lf 139652607492186)) (node (lf 105016045559987) (lf 9298167940976408625308) (lf 140754468831452) (lf 105016045559987))) (node (node (lf 14295408787) (lf 118211393151171) (lf 1044961022799544484) (lf 3408215)) (node (lf 14966841503) (lf 14966972615) (lf 68726792429613) (lf 125356808634426)) (node (lf 12685025453) (lf 15101272277) (lf 141303419347177) (lf 131957099724906)) (node (lf 68723570860061) (lf 123710025195727) (lf 140203706269886) (lf 68723570860061))) (node (node (lf 118757323341960) (lf 128107668906181) (lf 1071983720075411622) (lf 3375461)) (node (lf 1351717) (lf 1080987069898670284) (lf 9298240007368016167116) (lf 2080894)) (node (lf 12819226791) (lf 999920078253801626) (lf 1859763) (lf 12819226791)) (node (lf 140200551866527) (lf 53332690051153) (lf 3350935) (lf 140200551866527)))) (node (node (node (lf 1597603) (lf 55531042086981) (lf 7181492323) (lf 3277077)) (node (lf 4093878299) (lf 5436448837) (lf 16175145161) (lf 3482023)) (node (lf 1400875) (lf 120960776315076) (lf 140203907735787) (lf 119861129461846)) (node (lf 12013838485) (lf 121510733455565) (lf 8523833403) (lf 12013838485))) (node (node (lf 10134659219) (lf 47834058006599) (lf 13134568226422340206660) (lf 3162443)) (node (lf 4228112411) (lf 6376005711) (lf 1071985919098699946) (lf 3359103)) (node (lf 1417261) (lf 118761685827734) (lf 9372026984762365821102) (lf 131956428636256)) (node (lf 103916399583387) (lf 69825498701915) (lf 2089087) (lf 103916399583387))) (node (node (lf 14295474325) (lf 963883583378350274) (lf 56631493189671) (lf 3359067)) (node (lf 123156108132508) (lf 53331750412361) (lf 132507057873069) (lf 138550948364346)) (node (lf 8707709976289488486564) (lf 1777877) (lf 8892402629997261095088) (lf 139654083887216)) (node (lf 16980091067) (lf 140202833862863) (lf 17249067233) (lf 16980091067))) (node (node (lf 50031738724379) (lf 58829979623499) (lf 7047274597) (lf 3359079)) (node (lf 11611185315) (lf 6107603027) (lf 9298226494919463764140) (lf 123158724870216)) (node (lf 1450033) (lf 53332555817045) (lf 1040503) (lf 1450033)) (node (lf 139650795946142) (lf 12986944728738332016672) (lf 3514795) (lf 139650795946142)))) (node (node (node (lf 1417373) (lf 125907840311491) (lf 15504023779) (lf 3359035)) (node (lf 6241624093) (lf 14027432139) (lf 109412288176133265261609034) (lf 3473779)) (node (lf 102816082665643) (lf 990910679573102740) (lf 132507192058031) (lf 128657222615126)) (node (lf 11946721428) (lf 139103053766813) (lf 2072701) (lf 11946721428))) (node (node (lf 12013756563) (lf 56630687948871) (lf 128108474425541) (lf 3211601)) (node (lf 10805829783) (lf 6375989319) (lf 68726792478821) (lf 3473791)) (node (lf 4094009381) (lf 48934106603593) (lf 13577312605488510992464) (lf 128658162139236)) (node (lf 102816351084699) (lf 53332690001951) (lf 14093884494345342271550) (lf 102816351084699))) (node (node (lf 10671546515) (lf 44535120453701) (lf 108203214782563847118569510) (lf 3342685)) (node (lf 11208532131) (lf 62128917192781) (lf 139104127639757) (lf 1753174)) (node (lf 7449485359) (lf 1794139) (lf 974931) (lf 7449485359)) (node (lf 16980091037) (lf 140202699612367) (lf 17248952545) (lf 16980091037))) (node (node (lf 120407194837147) (lf 120410416455883) (lf 62129454227529) (lf 3506535)) (node (lf 1368103) (lf 5839151171) (lf 69826572574827) (lf 131954818023496)) (node (lf 11879694508) (lf 53332555767885) (lf 17248887001) (lf 11879694508)) (node (lf 5033746499) (lf 141302345490593) (lf 3244301) (lf 5033746499)))) (node (node (node (lf 148439304618014) (lf 125908377215173) (lf 15772475619) (lf 3178821)) (node (lf 14832345243) (lf 14027432133) (lf 130307900137643) (lf 3187075)) (node (lf 129205167038635) (lf 103366625961301253300994070) (lf 131407411994799) (lf 123159932829786)) (node (lf 1531963) (lf 139103322218653) (lf 14020088513050138345532) (lf 1531963))) (node (node (lf 1220755) (lf 127007083520195) (lf 130307766132901) (lf 3424597)) (node (lf 12819095707) (lf 16040730831) (lf 62129722662957) (lf 116560715481146)) (node (lf 11611234469) (lf 14564384981) (lf 132507192107241) (lf 128658296356966)) (node (lf 846779546229620890) (lf 69825364418639) (lf 140754603065566) (lf 846779546229620890))) (node (node (lf 117658348609682) (lf 128106595147973) (lf 1071984270166999238) (lf 3408225)) (node (lf 12013854883) (lf 132506252353743) (lf 139104396091597) (lf 1884262)) (node (lf 12819243183) (lf 122610379350219) (lf 811091) (lf 12819243183)) (node (lf 69823216705583) (lf 8265145767599913156766) (lf 3195139) (lf 69823216705583))) (node (node (lf 102815008776339) (lf 120410416439491) (lf 132506789404901) (lf 3457387)) (node (lf 6912598055) (lf 12544200349672429731860) (lf 62129856897071) (lf 119860995244116)) (node (lf 483379) (lf 68725987057693) (lf 1900760) (lf 483379)) (node (lf 13624729795) (lf 8302034753247350751392) (lf 3211535) (lf 13624729795))))) (node (node (node (node (lf 141841429446674) (lf 55531042021443) (lf 7181475939) (lf 3178773)) (node (lf 981871590655615122) (lf 1679437) (lf 16175145189) (lf 3408241)) (node (lf 3288653861) (lf 121510599237781) (lf 69826438291503) (lf 131955623329876)) (node (lf 1466515) (lf 123709890977997) (lf 8389615675) (lf 1466515))) (node (node (lf 1543675923) (lf 1026937276964839618) (lf 8634112179769926238370) (lf 3375433)) (node (lf 14832607389) (lf 8707854109071898132676) (lf 1071986469458690218) (lf 3441021)) (node (lf 1053937981860438178) (lf 122610110881991) (lf 9372026984762366017742) (lf 125359358771296)) (node (lf 105016045559979) (lf 1826911) (lf 140754468831420) (lf 105016045559979))) (node (node (lf 1286293) (lf 127007486173379) (lf 1062975421309026468) (lf 3424599)) (node (lf 1318945) (lf 16040714439) (lf 110016382146554406048989228) (lf 126456320278586)) (node (lf 12684992677) (lf 15101272277) (lf 132507057856721) (lf 138554169589866)) (node (lf 1423171021246398492) (lf 140202833862875) (lf 17249067261) (lf 1423171021246398492))) (node (node (lf 118757994446984) (lf 128106595131529) (lf 1908841) (lf 3391845)) (node (lf 6778298403) (lf 1080987069898670280) (lf 9298240007368016167084) (lf 116561655005256)) (node (lf 16040452263) (lf 120960977551514) (lf 1851570) (lf 16040452263)) (node (lf 105015844126878) (lf 12986944728738600517712) (lf 3416479) (lf 105015844126878)))) (node (node (node (lf 13020446866) (lf 11953940561512800755778) (lf 6913024067) (lf 3195163)) (node (lf 4093911069) (lf 6241787981) (lf 1080992019110461640) (lf 3359091)) (node (lf 58827026571307) (lf 120960776315028) (lf 132507192090831) (lf 123159664394326)) (node (lf 12684927125) (lf 139103053766869) (lf 8255266907) (lf 12684927125))) (node (node (lf 10403094675) (lf 56630151028807) (lf 13134568226422340206628) (lf 3244363)) (node (lf 6375596055) (lf 7449747535) (lf 1941613) (lf 3383707)) (node (lf 7315234859) (lf 122060220711062) (lf 9372026984762097385646) (lf 138553498501216)) (node (lf 105015911276715) (lf 53332690034719) (lf 14093884496544902529118) (lf 105015911276715))) (node (node (lf 1237015) (lf 1035941177416278210) (lf 108203214782563847118798918) (lf 3391835)) (node (lf 1335331) (lf 62128917192783) (lf 139104127639781) (lf 139650460008506)) (node (lf 1433647) (lf 15101272265) (lf 9445818464107209818288) (lf 139654889193596)) (node (lf 139100906021037) (lf 122610245099727) (lf 17249050865) (lf 139100906021037))) (node (node (lf 50031738740763) (lf 58829979607107) (lf 62129454243913) (lf 3408231)) (node (lf 15369281699) (lf 5704933443) (lf 9298240007367613317292) (lf 125357748158536)) (node (lf 62125695688749) (lf 68725987057755) (lf 7986798679) (lf 62125695688749)) (node (lf 1144019321196232862) (lf 12986944727638820388896) (lf 3383707) (lf 1144019321196232862)))) (node (node (node (lf 1679517) (lf 125908377182403) (lf 15772459235) (lf 3391803)) (node (lf 10805813403) (lf 13758980293) (lf 109412288176133265261609002) (lf 3506547)) (node (lf 129204361732267) (lf 1761367) (lf 140203907735759) (lf 131955757547606)) (node (lf 103366039732372) (lf 123709890928845) (lf 1711436586065690716) (lf 103366039732372))) (node (node (lf 801725406134829203) (lf 12027664488512367419458) (lf 128108474425509) (lf 3342673)) (node (lf 12819112095) (lf 7449862223) (lf 68726792478797) (lf 3506559)) (node (lf 7315234853) (lf 53332287348809) (lf 13577312605488510992432) (lf 131956697071716)) (node (lf 855787295844221098) (lf 69825498701903) (lf 141304358887615) (lf 855787295844221098))) (node (node (lf 14429642899) (lf 48933166964805) (lf 131407277777123) (lf 3318163)) (node (lf 11476967587) (lf 62128917192777) (lf 139104127639725) (lf 1785946)) (node (lf 4228243495) (lf 104576584825608357357961290) (lf 974899) (lf 4228243495)) (node (lf 1135011022429847708) (lf 140202699612319) (lf 1157564759124345056) (lf 1135011022429847708))) (node (node (lf 102814874558611) (lf 129206509478091) (lf 7584161893) (lf 3359083)) (node (lf 6912598055) (lf 5839151123) (lf 62129856929839) (lf 138551887888456)) (node (lf 16107577518) (lf 68725987057749) (lf 17181769944) (lf 16107577518)) (node (lf 13356277955) (lf 141302345474209) (lf 3260685) (lf 13356277955)))) (node (node (node (lf 1433759) (lf 125908377247941) (lf 15504007363) (lf 3227973)) (node (lf 12684894365) (lf 15906513101) (lf 131407411962059) (lf 3219847)) (node (lf 102816082649251) (lf 103367511432038939215151126) (lf 140203773485263) (lf 126458467762266)) (node (lf 34638710399019) (lf 139103053717709) (lf 1711436585126035516) (lf 34638710399019))) (node (node (lf 14295408787) (lf 118211393167559) (lf 128108474179749) (lf 3473749)) (node (lf 14966579355) (lf 13893198023) (lf 68727060930637) (lf 117660227125306)) (node (lf 12684992683) (lf 15101272279) (lf 141303419363565) (lf 131956831289446)) (node (lf 855786745484361882) (lf 69825364418591) (lf 140754603065534) (lf 855786745484361882))) (node (node (lf 87970997764232) (lf 119311039013063) (lf 1071984270166999206) (lf 3440993)) (node (lf 12013887651) (lf 123709085556937) (lf 139104396091565) (lf 1917034)) (node (lf 11745452199) (lf 122610379350171) (lf 811059) (lf 11745452199)) (node (lf 69823216705567) (lf 9371954918371161129118) (lf 3219847) (lf 69823216705567))) (node (node (lf 120407194820755) (lf 129207314800843) (lf 15638257893) (lf 3342701)) (node (lf 127005338427555) (lf 12544182333624451366932) (lf 69826572574799) (lf 123159530176596)) (node (lf 417811) (lf 68725718556749) (lf 17181769944) (lf 417811)) (node (lf 15235342531) (lf 9445746397716005126304) (lf 3244303) (lf 15235342531))))) (node (node (node (node (lf 1335443) (lf 55530505183301) (lf 6778806339) (lf 3195157)) (node (lf 2214830107) (lf 5167996997) (lf 132506789388489) (lf 3441009)) (node (lf 319525) (lf 119311307415701) (lf 110620845065368920025317422) (lf 138552693194836)) (node (lf 12550824099) (lf 139103322218715) (lf 8523833451) (lf 12550824099))) (node (node (lf 1812111379) (lf 1026937276964864197) (lf 1876069) (lf 3408201)) (node (lf 2214846491) (lf 5436465227) (lf 1071986469458493610) (lf 3473789)) (node (lf 1053944578930204834) (lf 122060287959238) (lf 9372026984762366017710) (lf 126458870415456)) (node (lf 105016045559963) (lf 53332690034775) (lf 140754468700348) (lf 105016045559963))) (node (node (lf 14295474325) (lf 127008023044291) (lf 1892455) (lf 3473751)) (node (lf 158331889238044) (lf 16040845519) (lf 132507057873125) (lf 128655343566906)) (node (lf 15906218149) (lf 14564368585) (lf 141303419314353) (lf 139653681234026)) (node (lf 12685107373) (lf 123710025195679) (lf 141304359002353) (lf 12685107373))) (node (node (lf 118757994430600) (lf 8560262142083443769540) (lf 62129454243941) (lf 3424613)) (node (lf 55528357404707) (lf 1080987069898653896) (lf 8855504637150434525356) (lf 117661166649416)) (node (lf 16040583343) (lf 122060489179290) (lf 8523800679) (lf 16040583343)) (node (lf 139650796044462) (lf 12986944728738600517664) (lf 3449251) (lf 139650796044462)))) (node (node (node (lf 1638537) (lf 117111478853827) (lf 6913024035) (lf 3277089)) (node (lf 4093878293) (lf 6241755205) (lf 1925227) (lf 3391859)) (node (lf 58827831877675) (lf 118761551593620) (lf 132507192090799) (lf 125358687682646)) (node (lf 12617924772) (lf 121510733455517) (lf 8255266875) (lf 12617924772))) (node (node (lf 10403111059) (lf 56630687899719) (lf 13134550210374361710628) (lf 3342667)) (node (lf 6375858207) (lf 5302214727) (lf 62129722712165) (lf 3408255)) (node (lf 3288703013) (lf 1777753) (lf 9372022478413690945710) (lf 139653010145376)) (node (lf 105015911276699) (lf 53332690001999) (lf 14093884496544902529086) (lf 105015911276699))) (node (node (lf 5838659603) (lf 1035945575865450695) (lf 108203214782563847118798886) (lf 3440987)) (node (lf 2885984291) (lf 53331750395977) (lf 130307900350669) (lf 1638472)) (node (lf 3288719399) (lf 1843417) (lf 9445818464106941382832) (lf 3288719399)) (node (lf 139100906021021) (lf 140202699612375) (lf 17249050849) (lf 139100906021021))) (node (node (lf 50031738707987) (lf 12175256455500821782594) (lf 7584161895) (lf 3424615)) (node (lf 15369347237) (lf 5704933395) (lf 1957999) (lf 126457259802696)) (node (lf 7583703087) (lf 53332555816989) (lf 974951) (lf 7583703087)) (node (lf 4765294659) (lf 141302345490653) (lf 3178765) (lf 4765294659)))) (node (node (node (lf 1679533) (lf 117111747322053) (lf 15369789635) (lf 3277117)) (node (lf 10537361557) (lf 14832738507) (lf 131407546245347) (lf 3252619)) (node (lf 102815948431523) (lf 48934106488855) (lf 140203907735727) (lf 138552827412566)) (node (lf 12617810068) (lf 123709890928797) (lf 1711436586065690684) (lf 12617810068))) (node (node (lf 1220629) (lf 113812943986883) (lf 130307497681093) (lf 3375445)) (node (lf 14966595743) (lf 14027448523) (lf 68727060930661) (lf 1523770)) (node (lf 7315365933) (lf 53332287332425) (lf 13577312605488242360368) (lf 138553766936676)) (node (lf 855787295844221082) (lf 69825498701855) (lf 141304358756543) (lf 855787295844221082))) (node (node (lf 14429708439) (lf 57729796874309) (lf 128108608643271) (lf 3342687)) (node (lf 15235063971) (lf 12396644407632502292552) (lf 132507057823949) (lf 1835104)) (node (lf 7449468967) (lf 104576584825608357357961242) (lf 1007715) (lf 7449468967)) (node (lf 1564735) (lf 140202699579599) (lf 3162371) (lf 1564735))) (node (node (lf 120407060603027) (lf 129206375243971) (lf 7047258185) (lf 3391851)) (node (lf 843815) (lf 1744981) (lf 69826572574823) (lf 139651399532616)) (node (lf 16107577516) (lf 53332555767837) (lf 2097384) (lf 16107577516)) (node (lf 13624713411) (lf 141302345441441) (lf 3326221) (lf 13624713411)))) (node (node (node (lf 1695903) (lf 954875284611965122) (lf 15504007331) (lf 3342661)) (node (lf 14832378013) (lf 14832738501) (lf 131407411962027) (lf 3375485)) (node (lf 129205167055019) (lf 103367511405016791359471638) (lf 140203773485231) (lf 128657491050586)) (node (lf 94905178124558541550665770) (lf 139103053717661) (lf 141304224653533) (lf 94905178124558541550665770))) (node (node (lf 10537312403) (lf 127007486189767) (lf 1062977070778040516) (lf 3490133)) (node (lf 12819095703) (lf 14966972619) (lf 68727060930605) (lf 119859250413626)) (node (lf 15906218155) (lf 14564384969) (lf 141303419363561) (lf 138553901154406)) (node (lf 1548349) (lf 105784551419033653416149022) (lf 140754602934462) (lf 1548349))) (node (node (lf 972865490509791368) (lf 128107668906183) (lf 1044962122311188646) (lf 3490145)) (node (lf 15235113123) (lf 132506252353741) (lf 139104127590605) (lf 1966192)) (node (lf 12819226795) (lf 122060556427466) (lf 679987) (lf 12819226795)) (node (lf 8523341855) (lf 9371954918370892693662) (lf 3227907) (lf 8523341855))) (node (node (lf 120409073901723) (lf 129207314768067) (lf 128108608659657) (lf 3285391)) (node (lf 11678310562) (lf 12544200348022960848916) (lf 69826572574767) (lf 125358553464916)) (node (lf 3959840787) (lf 68725718556701) (lf 8523849851) (lf 3959840787)) (node (lf 1017924579749298371) (lf 9445746397715736690848) (lf 3260687) (lf 1017924579749298371))))) (node (node (node (node (lf 1597587) (lf 55531042054213) (lf 6778806307) (lf 3227925)) (node (lf 1946378261) (lf 7315497035) (lf 15638241481) (lf 3457393)) (node (lf 401445) (lf 121510330671253) (lf 132507192090855) (lf 139652204838996)) (node (lf 12550824083) (lf 123709890977949) (lf 8523833435) (lf 12550824083))) (node (node (lf 3422724115) (lf 1630279) (lf 59930162520133) (lf 3424585)) (node (lf 2214846487) (lf 5436465223) (lf 1062978719843958954) (lf 3506557)) (node (lf 1053944579064422562) (lf 122060287959190) (lf 8855513644349823500462) (lf 128657893703776)) (node (lf 103916399648923) (lf 53332690034767) (lf 139104060407996) (lf 103916399648923))) (node (node (lf 1745045) (lf 127008023109831) (lf 61029942616135) (lf 3490135)) (node (lf 15100813469) (lf 8781650092566125297862) (lf 132507057873101) (lf 131953878499386)) (node (lf 15906349229) (lf 14564368585) (lf 9445818464107210014896) (lf 138554572243056)) (node (lf 12685107357) (lf 123710025162959) (lf 17249067249) (lf 12685107357))) (node (node (lf 1269787) (lf 1663051) (lf 57731273498697) (lf 3457381)) (node (lf 6778363941) (lf 5839167571) (lf 9298240007368015970476) (lf 119860189937736)) (node (lf 8781505959783715651750) (lf 1810525) (lf 8523800663) (lf 8781505959783715651750)) (node (lf 139650796044446) (lf 12986944728738600452128) (lf 3482023) (lf 139650796044446)))) (node (node (node (lf 147339658756124) (lf 125907571876035) (lf 7181459491) (lf 3424567)) (node (lf 6241361941) (lf 7315497029) (lf 59930565173323) (lf 3424627)) (node (lf 58827831861283) (lf 120960574849172) (lf 140203907735783) (lf 126458199326806)) (node (lf 12617924756) (lf 139103053766861) (lf 8255135803) (lf 12617924756))) (node (node (lf 12013723795) (lf 56630687883331) (lf 13134568226422339960868) (lf 3178833)) (node (lf 10805829787) (lf 7449731147) (lf 68727060930667) (lf 3441023)) (node (lf 4094042157) (lf 53332287348821) (lf 1974385) (lf 126459138850916)) (node (lf 105015911211163) (lf 69825498701911) (lf 14093884496544902398014) (lf 105015911211163))) (node (node (lf 5838725143) (lf 1035945575865442498) (lf 108203214755541699262988326) (lf 3490139)) (node (lf 3422855203) (lf 62127843418185) (lf 130307900350637) (lf 1736788)) (node (lf 4228259887) (lf 1777865) (lf 974947) (lf 4228259887)) (node (lf 16980091053) (lf 122610245099679) (lf 141304224686305) (lf 16980091053))) (node (node (lf 10404224882845128286226) (lf 12175328513094859710530) (lf 7047274569) (lf 3457383)) (node (lf 125355869642914) (lf 6107619411) (lf 62129856929895) (lf 128656283091016)) (node (lf 132503030849709) (lf 68725718605909) (lf 974935) (lf 132503030849709)) (node (lf 5033730115) (lf 141302345490649) (lf 3195149) (lf 5033730115)))) (node (node (node (lf 13691617436) (lf 125907840344261) (lf 15369789603) (lf 3350935)) (node (lf 12684861595) (lf 15906480331) (lf 131407546245323) (lf 3449251)) (node (lf 129204227498147) (lf 103367511432038939215151174) (lf 140203773485287) (lf 139652339056726)) (node (lf 11437512784544167936022) (lf 139103322218701) (lf 1711436586065559612) (lf 11437512784544167936022))) (node (node (lf 151734483853330) (lf 118210990497987) (lf 130307766132933) (lf 3391829)) (node (lf 10671579287) (lf 14966989007) (lf 62129722662989) (lf 109963645616186)) (node (lf 11879686315) (lf 14564384981) (lf 13577312604388730732592) (lf 139653278580836)) (node (lf 855787295844155546) (lf 69825364451415) (lf 140203773386943) (lf 855787295844155546))) (node (node (lf 118208171532435) (lf 99135754527527676485877828) (lf 131407277777095) (lf 3375457)) (node (lf 11476983971) (lf 12396716465226540220488) (lf 132507057823917) (lf 1867876)) (node (lf 7449600047) (lf 104576584816600607743361050) (lf 1007699) (lf 7449600047)) (node (lf 8523341883) (lf 140202699579551) (lf 3187075) (lf 8523341883))) (node (node (lf 120409073885339) (lf 129207314784459) (lf 7584161865) (lf 3441003)) (node (lf 6912532515) (lf 12544200349672429731908) (lf 62129856897103) (lf 117661971955796)) (node (lf 1466419) (lf 68725987057741) (lf 2097368) (lf 1466419)) (node (lf 15235326147) (lf 9445746397716005191888) (lf 3162383) (lf 15235326147)))) (node (node (node (lf 1695919) (lf 1026932878649893058) (lf 15772442819) (lf 3211591)) (node (lf 12684861589) (lf 15906480325) (lf 129207851638955) (lf 3391869)) (node (lf 129205167022243) (lf 103367511432038939215052822) (lf 140203773452495) (lf 138553095848026)) (node (lf 94905178124558541550665754) (lf 9298167940976811278492) (lf 141304224522429) (lf 94905178124558541550665754))) (node (node (lf 117108525670547) (lf 127008023060679) (lf 1062977070778040484) (lf 3359063)) (node (lf 14966579351) (lf 16040714443) (lf 68726792429645) (lf 123157785346106)) (node (lf 11879686309) (lf 1777879) (lf 132507192074449) (lf 139653412798566)) (node (lf 68723570860077) (lf 123710025195735) (lf 1153061708313116862) (lf 68723570860077))) (node (node (lf 118757994446996) (lf 128107132035269) (lf 1071984270166769830) (lf 3514795)) (node (lf 8338730055520019054755) (lf 1008921229322191048) (lf 139104127590573) (lf 2064508)) (node (lf 16040452267) (lf 122060556427418) (lf 13651140118577370775602) (lf 16040452267)) (node (lf 140200551866543) (lf 1843297) (lf 3326211) (lf 140200551866543))) (node (node (lf 120409073868947) (lf 981897982156300482) (lf 16175145191) (lf 3309935)) (node (lf 15436406946) (lf 12544200349672429617172) (lf 69826438324327) (lf 126458065109076)) (node (lf 1532083) (lf 105181121531399715726917660) (lf 8389615723) (lf 1532083)) (node (lf 1613893) (lf 1859683) (lf 3293455) (lf 1613893))))))
set_option maxRecDepth 524288 in
private def p1812694 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4362c6810c91071004441426b88ce09aa3cfc56b0f3d20ee018883a919315a4464489d8ad2227243dc56710f51f3e2b287ce8fd716243f548a588ca22923dec17f0f791d662c487588f0f15fc3c3488585262212467c27b06b91a2612885308cf31a2433c449989320d8a33ac6a10ce9132626384c9002d233608c81b28bef17dc00c48cb827a048a464c1dd118f0ed42d748c5876e0bbc18b48c38ab210a2460c4af0b2922fe1b586f8917b151c14d854c91771a7c32048b98afa16522ecc5d90005186e34a861a916f12b438048b581b2035c0d946a98d5214ca459c58111630dac2c948af827206ca07bc56d01ee103422648ad89fe16aa455c11f036522a611b832490970f342e04669909619a2453c2ef0df11f5629985950ecf1a7c34144e3837606cc04b876689af135c3ea44e189c2005427148a58802159427a844c914715a42b7871691431cfc2b3870e913f0e2c2d281e786be0d740a380970efa005a0f2c1e70036079244ec1dd077616ba426c84d0eb1226e1ce839b002d0e5e1cb8399002d22662e38572912f0b4c277846b095e14c244ac32f1045224e14d82de84d71004135426985d20cd4134468d8d1a157a448c5c7106d223e24186d6911b120c2ba488b8a2a077c2dd4825866a0ba44124889866e0c2a443c40108061ce234cc09706c517de34c85f6910b07d4140488388961f7421448278abe209c18b488185ee18ec216486d8ad621b2435c86b062d1eae232820704ae1eac17b487f8b8616e243ec57f0962164a43dc57d102521e62be859290ef12d410385930fa20bda31cc6970c71199634b866490e721cc3584875893e0d92313c6970c4d21ce337844a9033001c016881890e316142d6486f806202022e2c5c50a1e16e2436c317089621ae3378644905f0ccc4174869905a16aa433c47b08b5219601a80648d0f1a24343486385a6095a430c1830ac5217e27a822d0fbf1f7c2d545fb8bf6006242ec4790879216e23f85748cbb197c32e48598afe12bc2c94857800e01fc40c485590a20f92429c1bd0b2d214631f8656909f1e6c34e484d8a621aa6354884b8d561a02424c52b0941211e0bf81b4908b011c03248438fca165a420c7e50b5520fe1f285970d3e196241ec4ef0812112a41dc8290ac520e624e81ba906f0cfc2bb481f8b0a207a081c1030a6520d6255842890670cf42bc4831866a20be16983e28bc703d42af844d0bc61a32307c6970c1d20b6357866d8d2e19b2415c03505f920a600280070845209e32086a10d191db62b582e7045a081c18b876d05ed209610382f690470b9c17b48218b8e15d240fc4f10b55207617382f890370e142d2481985020d9240bc5c50b41205627f844a90270ebc2d5481185ce0dcc17c87d10b3117962f28664901f0b4c298480d845a113a405c4ff089920261028428900f12c42ca480581ea113a401c47f1003172c2ba467f806a0642329c1bd031917fe2e185a08bb31a6c2ec45ef8bde00622f6c5ed001d175e10384288bab175c2ea4505845a0c5a135c20704d310a431d82f6821f006428285ff0ca619fa086c10d021e0d541a9806900da09ac134875e8c531a6431447ff83ea0a4c11145eb8afa165c34e85eb0d521d623fec29d04391fee14e82228feb1fd423b84730dd51fe6288854c8feb1fd439947f7882211023fac4750de11fce23484750dd91dae1c8876a8fe308f422c47ef895610f23f6c3f100c51fae0eb87ca8fd3050c00b47e78b261f963d3869c8fc714243c147e1875e1f2c3efc79d062d190e34b86428c7f1aac31f47dd8f3619823edc22d08951956209856285570aa415546018caa178600c85e10c0118de31b86a10cb11f662b285010b551f5e03f81ba8fab135400b47d38f4e1982333c6670f2d1f0626c87c08fa3179431c47cf89ea1f36200844a8f970ebc2b385ae8f93147c2dc47c78b561e9c32b463d82c200822f4c63d0b2e17a435347c588fe15ca155c2ab0b551f0e1df83268cc71a8433147c189b6005a3dfc4890ae5182e34d860a8f7b07240da47bb8436005a3dcc3cb04f60d923dbc4df002d1ed628785ba8d3f1a8434f47b3866e15da2f1c5e30cd51ec61c0835e8f5f145401047ad8bd218f2333c2fb0c77199c344863a8f5718943d4c6a10c6d1e9e35586a88f4b15840c647a3879a0caa308c5eb0c211e8626585a28f3f08c418b82b308951e7632186970d5d1e6e35586688f330a7400b4797840e10b23cac40108551e4e2e48791869a15da3bec2950ef91e3e220843f053e135c00b478d888210fc14f821c8f170b0c3c24789823e12a23c3c40309621242339c6ab0ce51e160b280208f07171c2dc4781852e04f400b477f852e0d8a3bec2970b411dee08881b68ef307840ef80208eef013c02680f88cdf1a2433740f981ee03e43a9c75300051dd601a82f88ee707841eb85c08ee303041af476f80fe0d7a2f3c5e70ccd1db631f85eb0c691dae1c780168ed307342694767894612a40a38765852e005a2fcc5c30b7917be2fc85db801e176c2f7476389de11322eac5d500051d8620f827d094d1d7e001800f0baa1a642f644d389a6134400b475d84f61d6e1e8835c8eb315a40eb85ac847f08fc19247578ad6112a11ac2350eab09e40fe47538032176434d85f88ea317e400c45e58bca1a8a3a7c1f703ea12823a6c0470619) (ReplayFast.packedGroup 6 0xba41b782f8930305940f44977823a077c0dd48cb89e221c2463c0b100b107b607a81ec8c2b03f4230426d83de09b20e1c5df0c2a070a2f1c4ef0812178a1dcc58903b6231a114c3b9045120be1e185bc82ab0e94417413382aa04cc2f744278d3e164c3d4865f084e0bda42ec45d0a2203f2203c06500c201540644405880a101c2ea43f987f615c41fc45db845a10242ed485180ca018405880c88f330b9c282885110611d5e00f81e28ea7120412446898bea1a72317c40910d9188615e83628bc302e40f140b5816a0322282c56b0a09176e27787568a0f133c266801687c3011c0c742cf80260044274428b845e08c43a94289839e074400b42518b4616840e781d10f3108ce2d185a1087e028c3f441ed8cd611320a9c1b5027606ea0a7c84703720574465412f8cc61a0a083c9770851040e20c8506815b12d420084650aca13d4056844b0cd619b433186850f2a041c29940ad89ea15942be81030b5a053c2d58465080212d405686850d06199434f87950852164c2ca828d012204c40a940ad8afa13d42b281030b560ac409785ad029e02b42328401096a14c42fb85e10c5e18840f684290bce1a942c9828b07c20b520f6c2b103da0a2411983af05a9040e27a84650d5e1ac4332866d0d0e040a097c4f50aca1194200857d096a04bc2d586af0d62199434386890851081619b8324825f04bc27a856508ca10042be84b50d0a1a0c34086650d3e1e9c3ca84290b2616542d68131040a02440a781538bb62172097c4f50aca1194200857d096a14c429982cf04a210a433085e70f4e1a942d685930b2a053c42e8091025e176a0a7c4f508ca12d40a9814f114a19a4299497f88361074005485d856202b43a847bb86160c3405187ba8ec710243b147df8436217227dc2e906a908a627d82290fbd25f625a853092f71a7432483528f5b1eb42af497984b207cc10f460187020c2a1dec6010779066e0cd85ac92ef179c2f941d98b12076427e85ac8f6f13743db49758812197a319c00f0c6525ce256842892e30ccc116844b0ab20c5a4b7c47f0af10de61bc81c10b2d25b60df84bd0b29040e45284b502061e524b5c1f512d30a4c10f4219868a086231fc63f04ad259e1c5830a90e70d3c34847d9887e110c243821c8a03140411588730fb1086610c830c8c7f18fc311496585ce0c5a30fc61f04651a5e1a7869691cf1624473423f867a08fa4b1c8f106c5257e4af835c86db131421e406986da01a24b0c4210ac501a6034835492bf02ec1b14019818a0064306495d8996169a095c1bf0b2a04ac0ce495b89821a3a16fc29105bd22fe1b988be86ef03d422842cd86ee0b324a7c5e50b29244e01182f306350aae2ed87510766253c155837712260fa24acc2130611255e33785f2929f0ecc4a749558b4a168c26f876a92a71ca42788726928b0d3c4a2495185ce1c5a4a7c2ab07c52536103842e924b1b5c49d84831249252e39984f10e61252636d84f10db9251e2018710928b121c2b941178842045c251494385ce0c6a4a0c413099e110a49fc5a503cf079c2d0489f89a6168a34cc38b0b4a16840a3889f0d32132c26e8017012e027c1b1830f057a221234cc38b0b4a16840a3889f0d32027c00b877d06c600ac4784699828e0e2c185830f068a0a7c10f801703ea1a62283c50708b124f617582ed0ba924ee36b847b0db1094e129825107c50b3616683e2927303d440549378e820b4c37749358c5217b2499c9270b5518de31b82f68f8f13d43e38830926324c437d83310dd124c619783330dc524be116886c925b11ec24386ec925711ec2ba492985860922493c6d9124b13d436e4923882211ec22c4921842607f248fc411087924760ed81d90bdd246e1a485769233082c001861c821b1924339810d0925245e47389158cbe1ab2489c0c51223177c306490f890215d2486c8f7121716242c386bc921324244858719076e1c2a485c3a9075e1c22484c72d0e2e0e943904113822612921ebc3d507ae0082483c00b03f60ca2482c11f09c5240e16882cb0bdd240607d846091ff007c15e84a9027a048247ec5830afe1b1247dc2c1057a07f2171c2b705c523e62c0857f0e39202e2048565101523de47386b491df23bc47ac74509621cda479c4ef092123c605d808091df1d14474873691db221c475c4b1085123a6201842891a323443a084b10e65239e2b481d70b5d239639b873f080215b440248e3858a14ac470c01b07b9237e21088dd8302158a46dc5830afa1b2a46cc41f0ac502fe05f805891af106c22c48d58302158c06a818c91a7063c0ca818101dd234625784b50e61204618680a10611201e2c085830d791aae00281830d551f3e00980808edb128409e84ea8d570104350c191031e050c077469b868a1a5e24085788d2b09f40fe4693868a1a462438578827b128409e84a88d1f039c3ca468d865e2042345c3310ed919f623287ce8c2f15fc403400f8c2e003a001c6170005006633e80188bbf19f42ef45dd8d2a1772303c6950c0d181634d86048bfb1a5c2fe465f8d421a32325c6a10c95184e35086128beb1aac2fa46498d561922327c65f0c9d191e32f86468abf1a4c2af45fd8d1e157a2fac68b0abd17ce348855e803317f400c400f8bea003a2f8c5f1001d177e2f9800e8007177c00145dd8bba000a3c4c4210f11)) (q (ReplayFast.packedGroup 6 0x2a4e1d787228c430dcc39144e1830a138420b856289c30f445498185000a18840d781a500ee0d742b18271057e035427085b8952f16cc2bb4a958ade15b43874a93952609c40e685a695270d840d285a69523105c5014a8f86e61b52546c17f0946131c2648a33936e28ca545c0b7005a0162515c56914552a262568403020d2a1e0068064950b061c0dd44db839e136c2d14a838c4222141b14a8190460bdc174870894ff05f42fa4a7d8a2e170253dca6b0ac529e62b081908673011c19c4a7782c203f253ac245001529ce122846094e305642a54785858a03043c24a6f802e086c184434386860e541854a6d801a018a1fac06100b6024c06483f50b7129ae0c18181001515161738567104d0d5e1b7835689c3007c00e8017010609ec2a2817309c205222a2c5450a82052250ec5750aee0d3c24548cd8396233235ec58d0b161af244cc3450912226231bc369040e18dc50e486989fe21a44054a698b4a168426cc4d9051124a622d892908b9299e29085ba913706e405c8082839b07340e580168b9f072c44d43978b9e0e5a431c20710c52996285850d004127c601d89f0838704d40e14389871a0e2400b4a6385de0e94282433986720c32530c047013a0c2a319c4030c65297e0a281928aaf12c42ab4a5d853e0a841874a5b8286028c0e94a59828e05140ca4a5786e621f252ac48104c9294e26984a28ecf1d9c29847a3857e0d943d1835d14a302645094a4f83be06cc0af85c0949b158422e88d71497058c07e439587260e5400b4a49866614124f4c5650b6220b44f248a58aca13d44f488a4948f291c3a585810e41291e2be85870e3d291625384a102be0482521c4a1094a1084520c15d024128fe1c783910512227a166c2cd0b41271633786b10ce2191c27a856706660ebc4e2850490bf0ebc42f4a3d81ea11bc2274a3b857607e413f4a398a421702509c0b7142528d60608a34946f11e422d4a3581720d7a519c077037128c600e801f03d128be06b80fc945b144c2dc468f817a00ca16bc373075e1a2c19782e70aca15f435786ad0d6618e4321869f0cba208c40e831710f2165c3478209011a08c426082d69457075c0bc819694530b9c1988876908315f443c8569108109961a78264944f0cec1924a21840e2882512c57f108221f2087c7a70c9216bc2d5835302ae0abc08748eb880623aa511c27d049128862338882943f0a541404a1d865e0e941f14a1b8db21b5436e86d70d9e1b442008373096a286617386898d12164a50bc36506ba02640404a1580220e82509c02d010128362de8a0d0b7122fe23384650de11c66200846908950b8645f86fb06de1c6215ac3b101f10a4615a829105c128463ff836506ba026414e83a080bf0d3c02f463f865e0b9c232822d040e0b4c31f8504941f05942934a0d817a1e2a505c1630041282625884b50e22142438949fd917e164a2abc4670aad178e23685e2939b119c4e648ed891a23b24cfc465133d20562b288148a4b025400b45238a46007c29242ab8afa0aaa2abc4010aad04be238812e8bc715b42f149ed88e227b24b8c56b12e104ae2c1812a93c3159c4fe4491880612421bcc58306f11f7e26a87de92db160c4b640698b1e01a247fc2c511fd2056204881492b711a44ad45db88d6176a2ebc4030bad21c627f8870932b159c4ca431b8ace0c6a480c41d120126ce21089b29337145c4cd4921882a24824d2c2bb13c110d621a89a4933b034c4ce4a07806a017a3f8c7f1004128161b98894940706142b14a0187520dac1f149ff8b8615d24fec3af103d27ee06c80fc93f3034407e49f788f615e24e6c401139927d606980ee93e707242d349f1868e0c2a461c7a90cc6230c17b49ef801203f24f6c20713d70dcc4e549e9905a16c24f3c8430b5922ee2b383af05ce0dcc18b88bb10f12796200844c93c712e42f649e183f2092a3f7c6af0d5a18e434f82f70567164c0ff87ee85530aa4159853093bf03843ca49dd84fa0d724edc1fb0495276603f81b88c6712c421542d78c660b5a4e5c4b5139610a2497c2e7125d275e0fb82228baf11c42eb49d580fe0d8a4e9c89706e61a0c4e8c69f10b104be16982070a6204bc21449cf905a16b24e6c373066a155e103826b0852155c4e5c5e70d4a164a4d2c1f7134927260bc8956938f22d407e49c58aae16aa4e1c06300ca00a402c49c1808e0c2a4dfc1c9137b05fc0d94491895a12424b4c74f12d126ee36589390d8921c62b288709367047c253409f8322063404f89b2937305fc0c689b7838a071c00b49b58302105c0c8818d087e110404f829f1367051c00b49b18b26165c25d81c10bd9175e25685d6935f0cdc18449ad8542028c00b439982fe0f821cbc80907320e5c3e081cb0b4520262d285a1039a1f02166c4d303a21692164c4bf1011022e16683e307ca0b2404585ee821b162c08649ab801e19ec26146218c420d7a4d4c2610ff9269e0518099036d269614f821e93470a4c13f49a1812e02024cfc4b50f29267609c812093371064230468f875e0f8a071c7950d1e038a4ccc0e701c7038c3af49978a2e16ea18dc2ef076e0c6a4cac587076e16ba4c9c2ef074a0c6a4c8c3731045263e1ae898d858a12824c5c51b07a2170229ec5c10a7a16f24c4c57f0b2d261e0bd82ed0cbd25d62bf8974930b0dbc2c085969307) (ReplayFast.packedGroup 6 0x2c4e2418489043d2c460ae815902912c3e1b2809907412c3621485e70cc61a9434185330e8e21f43a04b0b8232129a584c43b086202740ac81a18342158a4f8c0c113e1251e4a3870c960f05fc4db818e95a30f34192475d82fe1d720d5cac30232128c253827b0a5506860d581a1029126a60bf85628b6b0d6425082c50a55045e18089a8813b079408b809d086200c42da8485160916d61ac85b709411216003827d0909045e08b81e483d70e1c00b4117813a045c10981eb006210ec14e83c30b6a0944538c3a10142028c0ca411783ca00c408b830115a207aa438c70110e21c1a0f5c1eb03ea29c4018487190e21bfa569c0a10146064a54bc7430de61c5439e85db0e8d178e0b285b883d700c404e8431022e0e344f881e3003e22141b288610101045e04e843b086200c414e87d8822705e42f1409d813a00c408b8359022603040f1411783ca00c404e81eb15a608341308a970712045c355800a960b2184572c8df00152b7620089ca95a71ffc3fd8a71800e12120f5c29d044a25ac10f838d06ca001c0f5483b82ca29c204ec1e5006202741808ad1107528d65578acf0b261a8c33284290dad20ee018883b000e07d4242483b93e200c414e821f1076078a467caaf119d1216242836493e3007405c888506c920ee018809d071a007c00d888506ca0204240883a813b00c414e87ff0ff6001c242809d06ca07942da89738512168a4b4c179020d0276018829d0ffe1fec112826104c60794003848506ca03041e683c307420164050809d00b9233e331869f0b2625ca242c09903d702e40404031806212142188ac303d625a406081e883d7121421881eb006225a42db84a3035619523aec9b7032512163ae8a35090a07a23aeca3512d212141e88020890b2b4c0f58031090a05943ae88cf13e225aa4b4c485006207ac3b789dd0015233e25281af06c51d760b2874f001507ae51a803103d610c45618485119e2b0c3ae48cf91fe00823aec8cf004107ae4b48a3503d600c451a89690eba0082521c35d06be25ac5608ae492d312140188a4302ca044c3a7896900160984020830a94871ffc562811300420d7447f82c513ae0054521411382ca044c521403195ba00c42188a83035a158a581c021057a2752580c74312721cf257fc7450e961c1c37a87490e7e274c3964afd867e0c9257dc19515820d8a4ddc9bb0d852bc6578870695f30a4c0fa821c95ef1ca439287630e4d00c601881e495e31bd4198871690db1d1437a87490e2e1cfc11682e7081213bc4364757905a2052018c75715ba10c457883d1110a158c1b18031158223c404b8af588760652579c6d10d9a1b642ed86dc95e300744428ac495df1b6c43886d895c7158c1af835d00622bb256ecae3090a2b745414aed83ea002a575c22d11052ba60f9824895cf1d0c27f873c95c72b4c5718a8295cb09841854ae381722b041a4830a8eaf2a0c05c835d0eae2212570c2e710d92b7e19a870a8ec703d43b14ad395a61ffc242836315bb01fc0d6800b03ee158a56dc7450e92154438b873f0dea19843cd85da95a72b4c3ff8ac503d61ffc3ad802095b31cdc38387450dea1d2c3a4872d080627b256bc22d0a892b5656a85890b0a1b1256ac6cb0b1a1d12560c02b15812b4e3ff836306ba079400d829904c22b462da8576959f23f4364858d0e8525ce39a874312e61d1a47ac8d10b291f3e39b87070dea1d2c39f88f5139a1cb22a8c8ef0e950a661108225000e1f3a12fc25f05320892270c013002a074a12cc25903e60882242c4e1146a00842a884851506069446a4ab58ad215b439f448589c228d4010815d0c7a121420b843b0302037a242c551090a006c55a8261000a2a0c560830a956b006c0048005043e004c0408a82955f234456887348aa31084561448589c2002455a8551082e10ec3bc8aaf004201f40608361110a09dc08f821d094611f4242852a955f06140b0811b01bd154655a84e1001207540ff84630ffe08844d9825906ba03043c2802103be24042448acf07462b342a983a30aa22aba566c553110e2a7456685af0d5e199421488d115a31d0c2568746959f169c0d28362959b1cbc3988871158f20b449c4a9d8e961cfc3a2874911de03d4330879b0ec5154e54e8552956b2b1c2438ab49597236c2c486c8959316bc2d68aab09ea2ab2561c16502ba128a55ac00904461ffc0098ac28aa72ad43a545518ad2154c2a8873f0bc61d12563c009043a004c1498ac395862b1606080b906c12b0e002808106c52b0604a8080901b228438b873f101a1bd2334c5db0cd2225a270c4e1157f007c00e81e2957b10242264abb8e060b9c38948698e0221a437f4ab98d760b9c35c4ab784c2096419246218c421bf254cc7310e1a1cbc375822d1029228654c88a10e2d2ad62be85850e852ace39884ff0e5d2a963798aa50e8d2ac646887490e761d0439987131542228427f8882955f1d2439d87410e6613fc4f4c0f513d12a4e549870c955b1c941d7870e95571d2438983af0e512aa620e8562954f08b43884aa58e961c543a1872b0e7a27142ed462f8e921cec3a08aa109fe18ba551c7490e7621a43a04aa18e7608b437844e189c228c2450c5651141221e443873108121cba54fc72d0e0e0cbc38b4a9b95361c5a54ec57d0afe1d1254dc72d140a1c1a54cc56b1141))) (q (q (ReplayFast.packedGroup 6 0x894591857114ce122a14cc3d31666001c4d081f508762bea092cb0912c60e8c0d081f503ee263c01881ff08c624b45218125112e0a6424089eb159e2ad45668b1d0fa6179a44bc463041e11ec57f8ab5163a2cdc35786b10cda1a1c57b86db0dba1b6444b86cc824b290c49681f503fe049414c8481077e22842318b6e8533006c14c4a99910e2a62092c92d03ea0024003847b0a460d8c4788011024a05d45b04a43925a006c00f8a4307ba0cdc4e04a4384260d04521492d87462bcc580892d04ae0f2c1e78020925b07dc0f98009042608344968b01858a14a2579c3c1078a008254ecaf30db524b630a848a84af07dc0f9800903fe118c30a88a304ae2bfc2438a9c84af228c2a981ff08c62dc435786ad0d661994336869f0cba2c0412b8aaf110e2c7c43c425788c619b457b81ff041e24c412b873b125a1bfc597883095331994336842915312dc645085e696df2a745b6c6d90dae2c9c36f49bd801211ec108852301fe005c0888167028226f25b5c4af0db5258e0d081f516121224241800716d20894009896296132c240d04b69869227025b3c5d10aed0a6614c836296872d0c2d54ae1845a0cc45704b65895a100c278812e96c726dc0d9481f8db6207c36e4b6181fe059a5afc2e70a092d2615b82c50a952bc633687da931f257c4c78b2d00411ebe57887ae938b1c3437587330e6e2a644e28722915f1ce43a286ef0e221c9c3a0809d138a1f6a455c5c7111521b606e8562836306c4253485f830a22aa3ecc187001508860c282208bcf02742d5452580fa06ea182c6ef0e82217c393425996a61c0a110c11f03750686300803102fe0684110829d060e0e244db88af0eb908860d0860102fe088412c8261060a087c0c88563002a21b212cc9c10341088621d821b13710686300817f03420a743fd89b7087606320d0c601006214944ea89f303fe118c3ec82230442097c12c8015091212040d0800b13662d7c0de8887155e1b5c21485e70d4a2d2436f4b5f82fe06cc069818c9693185c2cd88f58daa0dcc38041a193aa27cc0bf882f16922c6400588a11366221c2a985230342008408d81b3037a1b840ba809d0db2059c078844d0dbe19ac34f88f496af23b42f28616963301f41e283608fb318040bf87d895db05fc0c84ae589422cb4295452582fe0a4c3ff89b7087606cc423875d00fe149408a8aec8c03180408b8b190b4e0744144829316a2158c5908b6114f1180608b8b570c0212044b58b5f043d18065ab811715ca1802470c01f11c12b962448b13053a00544b584e115ca0c144694b5f80260a745a884e1031e0c14572cb21061518062298601022e2b7e2e98a1c8c032d5c1a086010082045c58b8ae515c52a9e351869d0cda1e9c3ac89ba93d71cdc3a5873f0e921c1c396840111b627aa436c0d501dd045e08b8adf0716169c10d82888c4f02743ac86af0db2095e313866d15ee24e412b47af90da1c1a08bc48308a61ebc553811716bd213e427885896bf0e0456e4b59963a1d2a571cb211506221400e8ac0954f11ec241843108a62b8c424843b1506257c59087d9154e0652424cb2d131e2122571c431160a221415e8ae30fb12b762e985768fb310c42b147af887610c43ec848715f21ff421d801309c22d440c6445380622d643d7847b090225ac10f822100260a745a88b210ac60c2c2298adc96b3170c34c85a10b460a743fd876b028610c43ec4add8ae216ea3d7cb5900622d5c56e85c70a7a16ec1e983d10f5d2b7624586df03fe118c35a8b5f06ce1b6436e858315ba1b5a5b0c0d50d412d7e1308a4306162d7646f8b5b8082002a5acc43114f52d5e56f87fb04461ffc5ab488185ce0cbc4404b5789c2004c5a88b21031d2b7e24384310ffa2be421d87d900262d442b1493192621b9456f86f696ab2cbc37f4b3196621c525a9c74706e61ca2597cb2f0e792d461b1895f10dd20be2e4882e969f236c2cb424b95a2212c161824a969b2b3c54b8b4b8b261b6c25786dc96930efc1ae4b478b1224ca58ecb01105a2c725a2c82d0eb12cfe36587450e7e25440bc80f508122cfc2f94b438db613fc36c4ae383022b8a59bc8e7166e1b125a0c02d00152cfe337880c967b1b2435f83730d712cee43d86be92a325443834b39965616aa59bc81f0d8d263e13d898e931b09ec4c64b35875e1aea553c09710dd095e39c86ef126e2a9c12b4b3386be0d8c1e8888494931bfc37b86fb14921b8a598c70b06e61bda597c3730e492cb6250815f094d2cae59484f511ce1b1a594c8e70d8501ee03d800a964f02b436e47d38fa6231a592c2e7020d2c7e21486209487290c5418b1f06152c8e5218a8306160f4c56040298052002a409c6e10da21b54565881296430d741b18b1f81762b02475c0b500c9231e0eb88ea8d57019435588c700c1154639b87450e9615442f2887c963b1b2439e874309fe1d62475c6c111d61b1258dc0ff024a059a58cc38b0ff52c5e1c087fa94870d74521801d11092c5636b887d0db5027604e84f509e21ce204ec73b09fe1d02018c09d00622c260fb89a883430f041634031813a00c414e8b1316122c54218843b08f61f641c481a103552c26018829d1626027458a843108761f641c489f1034207a4018829d162a10c421d87d916120e220d0c1df02e6068258ac031053a02741118307160d) (ReplayFast.packedGroup 6 0x10840c289048897061c12f4301883e09f418042a7854e112a41ac2890b4d1a561bc891c851b131c018828c8c2f107c34a40f381e6140c4f2428d898e09dc1c182a280bb118c0ff883500b909b609c89f48263082425f8428812316142d586ad0cea1a7c3578665144a18cc47686170f0e0a340988091055a24d413642618cea1a7c43e82610f0d21a636184ff0d89202e020830e856b202c434420184020ad2434c0ed0ed62572405c1430996104c075828904ee2912402c7590d8d1a161be837b0bd910de209827d089a27741b280990a0d0cae1a3874c8563010c0ca42a985520ac4342866d10290976195825d064d10b6024842c85db10dc02e41dd926615f436f40f9881213bc42c88410d121a8c352869d05d60bb433686870f4e202c15485ad03ba03e23ffc7d90de51f9e11688048fb31b8c1b986e88f5f0f4451641cb83961daa313c18713b117e64f980ed0ed5113613e81fd09420b0c57244318fce16b2216c389061d045e0bf807f022e1dba180c23703f909861b3826706b9097e03f876f02a606d41b2838903d6028c14a83a0846b08d400541eb870607aa111c9a5065505ce13d850b0941052628185f6824f09e40104125802a285208bc365052a26dc050c847037205740914093882a105c005403181260a7402e847b0142095c1c5847f06ce00c40ff84631612045c53e86df146a1b6c20186d6822f0174049829d04ae0c041c0838b08fe2b72078c02100fa0d9202ec0a1006203c42fc80f101420174049829d022e08941118ab7016a1ffc1b2838507221dac004800713ae0d9c0ff8463024a020400e801b15ca05cc09382890292038436b8887114210b4330879b0f5e2bda092c0a100ba024c14e8117044a2adc07883850ffe0d941c8826304c201f40648a8b00c503c602e8117014200c4078882f142103c6078805d01260a7408b80b50446001c4eb87ff01420d9c0ff846314220d941c38081003a2b942a88b1d013a2a9c58a40f180ba024c14e8117016a097c4eb87ff12f202841b3803103fe118c5088365070e289c03e801711422c2c29182c7004204442918aaf0aa6221c2a888cf013a1b643358683089a03c40b38169161a14cc3994117814200c431385f90126189c02e8125022e02841c881f506ca0a7405a80070102006c0b98009003a1dac21d843115ca049c14481488c4f049408b81f500ba0284049829d0062189c4178b0e8c4f024c14e80a100ba10ec092811703ea07cc10780b50c4e001c218836708c60d9404c8081003a2b9456a86e1163a1dec5a547d383ae1ae23bdc6a30cda2a72313ca2714e118060eb86e08bcf1c3c38880f51579068637d82d30dc5049621d8093053a26e202ec0a10062017429e81250bce06820fbc1850fb101760508093053a04944bc8205070201741c5838d06ce07fc23185e70c02001c0fa81f7041a0d94040801d15ca221c2a98aa51562272c47545e781260a741c483070062151202ec0a101260a742418979040a2c4c0038489001a25ac1c08307071a0c041b285e714260204057805c8bcf003403e8a8b019201722a2c75d02fe04e45b143cb88021f6a12bc47b0902089205ac48309120892050c09306b20e8c14e84630ef602841e683cb016a095c243848113ae2b943708ab5013a1b5c36c881f0d5e19b4229c0f513c9095e05a80a1079e0f2c1e683bf0ef6024c1ad835907460a741b3803108c60894218843b08f600845728a710ed615143708ad5043e2ad440f86af0d6619b432e86cd15ee20c437f80f510d1087e55a873b01ea2a8a05ac09307160c0405083cd077e23c2050c093053a02d405085c312e502fe37787270e721e6438040a1816a00c44178093053a02fc1d080110142028c4698093053a00c405a882f017e0e8405180a115e902fe05a8031105e024c14e8301071a0c1c0928257090202fc10f42578ef602d40928093071200c41ad85e70343114c106848a824b084c0d040b58ef6024c1ad829d0062095c3b58391070a0e2c09288e1001207dc313822504c2098c24085b50f7a049c05a81730512158c0a4818900c91ebe44386d70d9e220436846278126095c1c2876b024a07dc470838b0ef60e8c0ff846308f6121c45085b512621ebc04e87d315aa16ac357866d1142189c4dd47d38126095c1ad80310f79095e3bd809307460a743e9889711c224b411189d7044a120447185b504ad24b644b8093060223c63bd8adc91d72714397412581260d6c0188124912f1f4c3bd809306b20e8c14e836703fe118c58b838103ee2bcc1128b2d09021544443855316e2233c35647d38ef6024c1ac83a3053a10c423d84870fa6238c47084a1112e095c10e489781260d6c01882130712049630081250fb2054a3e9c48708f610c43bd809306b20e8c14e83670062118c1c0838707820f1410e8ae500421ebc2a98b710d5e1ab4336869f137a2d323bdc093053a120c2448225001a0c041c68307070223aa05fc007001a02fc05a805c8bcf05fc0a9454583961dea092c185022a06ea049c1a1000e07d40fb812501260d7214cc6bf13a61ae20d3c9310d921bcc39e87150e561c1411683af02f21512092c5a706c6257c2b181a71341024e4b181a103ea07dc4c7800700622c240928b3307a20f4c1e68b2111e2008404982990bce09841318a8b00b9179e59988f10026)) (q (ReplayFast.packedGroup 6 0x15943f340a78802159423180a70cd61ab409487e7166104a61bc890510f212fc28040a7891224c4200856508c6198c16480a7166208b43f5882d1479029e1bc890502921404359865d0d5e183c09483b507ca029c07a8a2a8a0315941dc81298aca10040798129045617ba0a4c3790aca19c4337865d0d620ee42ef860d018a05241f2426b8906024424488df15fa26941b2835d0132049426481d301de1e945224223938a0c9a094c5651479024636c822308c62d640488541006217442b882230906118c135830906ce1b842b28129162a1a743d382f38db613fc4094129840a089c58a86a30cda205436d40918446120c4438acf0912118c2f9850101221b0c39787250e7e1ce4376873d0f662284556870f165205e435786ad0bfa199434f82f105e618cc16483791331024636f82230dc2118c2448483044617cc28086d7159e0d442b285e501221e1c36287110e4e0ccc1d7812916d11e1e1a8846309122b3c2f984830446140436b88870bca02442b284ff10261abc57886d08123159418f80908d2b159435d87db0cde1ac459d45e5959e081411386db0aca12c427f8815110619ac0ff869f135e0d9c2c945018be6120c24484630a021cbc39287390dfe1bb439e84b1040e295c2f288e88a03120c2f982230912118c3e78b1d04d7120c11184890f9e1b3c231826b0dae1b342b286db096213fc510822715f909ae56788a104d6140437786f50dd61f643c3831f1449140649888870a021cdc386837f152624ba280c8a1040e140434a87110e4e23d43d1c3af0d151a5625884ff15322bac3518b3110f1140654d863b11dd09ae45088870df61bdc35c86e30dfa1c1c13583af10f6140435686950f4517ce2f9838106820fdc1848543006117ce2f986d8811f1ea404788228be7120c111848908c617cc51382270d9e1b7c36686d70db6081c55a84b111da220c33084ff0f3623922f9c5f3156a1b9438a87110dee1c343ff82070bce1f7447645f39142221c5678957167e21a449c86df0fb619ac3378663118e1f4c1738207118617ca047c08f05f5271619289a50d01255e18988a1110e2b3c59f886912ae24e637786e30d6e0b9c4e4893892af273c3ed48c382f21b02434c313114209ac3c3886910e30b9c11689568fff1c5c27f87108f470c4c45088870fb619ac33786630d6216b4438820711dd1e1e37784ff0de90dfe559873684d71c0427f87068447120c24484630b8e16f411187af0b7213b428a8539006209ac1758367004202e454a836504ce1b643c3871506fe179a3c3c8870dbe18443518b148c2319b43d1437f8cd619d436d87870dad09ae1bf85c70b72088c241848908c624c4276826b1662230a135c9c51262221c56787ff0aba05e436286b90d921adc3608b3d096209aa1bfc5c70b7214e4018837f0b8e16e411185bd090614fc28a84ed0b8e221c567848908c618440f1836701660ff419688c3138a1ffc0bc86b4938b2a544438acf0d861ce44e2873c91872a5427686e50e2a1bdc38685e71412081c461866a8fff2a543ff82e70d9d1ffe2f9866f0f471f6c36645bf8b721e8c2de43fb89ba0e3c2d0437f86fe14fc1fd437f8ffe16fa047c08f06fd271639786ff0e1e1bb4258820702f22c924abc17912ae28f23d1c7a3141d1a061ae8a5106c919ce3398680937b0dcc50c43018ed61674076844284f3002458d812681030074003827901020d9202bc25d0602015c01043018602002a270c4e10501206616182bf03fa002a293c01d0036149a3ffc38105d5125e2838497070e01c41b047a385861e8a016c02d10320d9414a835e88671584219818c824309643ff8b3116aa176c47a40db8826007c13d89bd0952048406d856291e7102447949bd84f604f24ddc0b3017a018a4d9c6d71343164c25a86dc931f2aec4c748ad83c21ec6225800a87f70e043d8830f07f602bc56046118a7e14541fd80b303c5130614a836485d70d7c18780b91581067e074818c819b10042c183730b2e1a8c33281310d3a184431c8335040e1e5c4e682f705fe13042ae82eb033e067404380cd1159263e0bc865e92c7258c37548f591ea1d0a4b1c72f0dfa2d7c386453d8d861aec35b8ab90a09088e1e689630f5e14f428a8021079a02f405c822306c9188658a862111ea1b3c52b86d484470974111498783be2204005487580fe21d43134973894615840dd442d802210b24b8c3e50da9258e1e685b88a67014c005414d8cde1a1c27c89e5029a14ca4aecb21061d1da63b485a4927b0464313493580fe002a24cc077093223aa496cb350da9247651f82cc8ca329641c440ad815a1ca21bfc00f0ca20dfa454c8a914d50b6e1c182db07ed23c638180ad0e090b7e2a582df094922b62f6893d14fe1752347c4c70d1d035607780d501a623c2414c15d03691d5e41481870ac5140e2c288ac863f1b941d786e881231bbc27f85ab01221d5a094c22d06ce0e2409488e70d5e1ab435986430cda1a7c32e8971063e2d3c1f28503014e022a34ac6630d3e0b244828694851b0b7414641498afa0ecc1da83790d2a17b40a485ac920b13040df88b88d1f09dc4d9425f830e097c347802091e323ac13b84a691d705fc5198016919f12c42be8401127219ac331869f130e23b4098887d04060df4071489780fe061c12f87b903760f3c08e80209103) (q (ReplayFast.packedGroup 6 0x17f420486da89b703ac3c644d9965a12fe4ce84a689730104227c34f0af110de197843386e61b4437082e70fde1faa216c5d30ae90ef60bc86a30d3a1e9c17989510e8a10242fe405780ae1b7a1dcc5c90ae90cae19d8327144e1724506431f840e2d5a02bc6d70db20c7c02b832b00ae01041c0c34d0af50cae2e485e4863f015c182c04101b717442ba40578dbe1b5c36a80410af20cb402b833f069e1b3c1b980db0d861cec38786ed0b0628a206dc373080214042b582e701b60aac25a86b70b061502181c46b0dd5015e02b82eb8082208202bc0570ba6069a056c72b0e461c94056872c815727b42ac8876812b23c437e40578daa1b6404a8057008215e419e80aa80af1b7c0208579069e015c37040958db21b540208579067e025216bc1770aba1dd40c740958a5e02540208578812b1b3c04a86bb0d961b2436083af05ae2b2c47b409586ce025216dc68b0de5069e0208574812b2284196834f0d9e1b640bc80950e961cdc4a886f511b604a62008207043d025636c8acb00ae1cd420081a680af1b3409486d68083010402b8699071615c4185835f0612025401884d315c50aae11682d30f55015e02080570447170c0f6891d0381025e1c7876b051205142d140578082015c11185cd070a206c2d087b7012e0d7a111c04100ae121c15482230ae20962154c4871262120c176846305321b8436c8197813a2b5445083050812065c357881f0eb224b214cc4cb0971097612c83010b3e10ca12cc95507f60a2210fc7ad05ed015e02b86d883cf17341c281e7103508061d7863e80af01040f6848b00ae087c100825d067a1a0419281f905760a04009838f14260d7a10fc5cd0696206c16d828880af01040f68057123a1734100c6b50daa118c0ebc6e10dae1b4449381d7075e27a20f6c5cb09b61dac534419389b21692020c0410db1036e3638583097d02ae1ae89a515f902463338736811f1d1c39a86f30e2a023c3a384f50e95020615084ea808302ac0c982ed01b607b4055838903260bb40768941159e121c155822b085a0244231821f0082002c20a808108860934255892104ce1b7436d8a95081223cc2778677032f19b430885e681b702440c980ab05da10b424382ab0402118c06d8acf032e076c55a822b04b2202c187835d04ce002c20a85630312110c40986db09561ab433a88f284b302ac0c9809105da036c1c4821f06062b72115c41711b9087e0768a7914b2110a100c2ed0a0e12e20f6c30905d615c42de419381560244245819303d907060e085bc83db0cac13182c883b702742778744832f2aac10f40db87020d0418440ab81561b7a066c09910dd02ae05583b9090e024406d8197019a20bc2e481c18b722afc5074197844615c42df40cd890e024423180cc82fb1c040be86e281b70ee424384e101560ee406d851b05da121c126861708262c1206dc413090e0bb406d824d0c2e2c12066c0cd0db61b340be89d30da905f637d86690ded03364988acf0d8e1c4c3a0870315761bc412c8aa10e5215ac2048b4b0d4618e4321866d0bfa2644282879f089e05f410040ab88c610dc5ac80cd086e0ee4243809108c61b8455a809d0156289c113819b0db620f433786b101f31d6435a40ab813a2ad4567819b01561b8c35b86ef0fb212bc0bc80f8815702740cd8acf01560a64257809d032e274c5a28af6832f068442640ab83361b1438088f50e4e17ac19a893703ae05e43ac80f503821abc35886b30c1e19b4343865d032e114429a883107d602ac115816d0031066e3a08ac71009033636f88a1086e2b3c1dc84870122118c1a880cd167e22840cd86e50dde102449c419b91421ad404e81ed07be2dac0cd87110bce20b40ed419b83361b6a0f6c6c70e8210240f640cd91422b3c57f89310be602741828409095e0c7c34a80cd0336274c37b41db8b5616b40ec82a903b60ef20cdc4090bb619ac337869f0cea1ac4460819b09250c1645088af0e22156418245f392621c4c55d8aab0c5d138619f8222818f0d3402180c7150d10de1dc8091086d0c7e18f87d9108110de20982ed086e2c1225cc4130886113407588610015126e363871315761bc439481d702910ee61dc81938122122c19e825d064a22a4340823b046e158c0c9842109c223520c9c0290d4105d610386f480af122c19e8325046e08ec454825d156e237c2b1868100ae03fc014849b093e07940b38175027f04fc0a0819287730ee436f408f85ce15ac103833107962bac33584b9096e023a1dcc3b9012219c42f986d68ce3172450e46678e0e1bd41038ada8c67081c4b4460d8ece164a2f9c0910bcb2c9c37043b987721b7a2a0c179137907b64c781ec8a031c4c38586e50dee12d44e644bf8de20964394820713421f4444a43b98d6a0244053ca950b0605e450d40918db202443f186e10dbe122405382ab0906122400682c9808e0d2435542ab866e088a053c0a704d717443c840f3840e063c0c6803501c2199a068c0d10015029e244888f04d603cc04887e31596029a0a4c565045a1f82094c6cf0da20dcc3d140f38d761ae435b86bf167a1e8a053c4890a5e029c37486e30dca0c7c16b88e6814f10042b280a7019b1c2c43886fa814f122449884010aca118c05386a30d3a1a9c332866d0f4e197416483b902521bdc079895b03ae0aac0e080cc8253) (ReplayFast.packedGroup 6 0x25144988aa515fe02fc37f817d0e0502fe36a82e7013a21ec05f83730d5a1cec3a0840905ad02fe43d83af06e61ab44e880be89bb013c21bc17f0ca9053e0bf89b71372063c0768043002d046e0bf8259039210dc2a0811b0b3a17e40c6411b839227cc3db84dd09be01dc47587bd029e046c3b881e88a83104c26585f90a7b110c018843e8a03054c09140a78906029a224c1e10b7910de2e1895507f60732206c8ab0b8e1ebc3bc802107a616f20e5c5a10396168a182c305030e01fc4bb432180fa088400d83d3115a03c613e80f0860b147408e8305083e09f425441d787a2262c13d851b0eb60d940928081035e1292095c1250101025604a8706809b1ad40eb812b009a1b62095c5cd04b101362808381004610dc1e188a10d9e1b441e186df0c020e8c5a386ad0c261a7c35786430c1e156c095840d08161b74190804d0baa1774242837b06fa17c2190c55906421124515450180460e8c21b83c30d9e1b4417388a1034d0e062e88483070110de01183c30dc10aa61a5869083af1b6436881d705510db62c185890e950ace59386d685531b3c01183c311420e8c37082e7034f16240bc891683270dcc3d4869f056628120a4c193102d029e209836c809f1b6435a80a7081210042ad85590a9e155401183a3086e14f402786d70552069c3a28b430a021aba027c4010ab20ffc2aa86cf0da21b5c30086d50dc21b7c0a4804f090e1b3229ec4370a7a170c48e8259110d14f601183a30da2075c36786d50dbe1b741b98433097321cc3664437897207b436786d108021b5c24183ff0aaa1b5421b86de8973075c16fc5c71119075e20086d6814f1b6435a86d500461b3c16f84b9014e22841d181d70552069c56a86dd0dc224cc357866d0a070dc436d41d780461b3c16f84b907461b5c281846503ad140e45087490b1224cc4c786ac89730b7c05385c304b22872053c02305be0e8c05342d78f521a7c32f885305ad029e36f8a95014e24c4368858305ce05e4413822d0d99029e43980a685bf008c16f81ed11420e8c25c844f8912113a25cc60109721c54395874b0de60b9c2c481488973160c368817909710b7e0f6802307a60f4416f888f10410b7e2e382f10dbe2a5436a89310b060dcc28185090b76078c0ac815d05be12ac4e685410dc9140e36d85570d9913962c18a8f0b25138607a88a487e30fc44e144bf8ba21efa25cc2e70abe191c18486cc893715344498546892f171c28a85ba85e3171c2448574845f0bc4117882681c711a4071448592da126a236c5a9092d119e1978484875b119c1d6437188da0dc21abc2e906ad076e29781da8793145c2e485b9078610641e485bb018218f4230802102ba12a456182971475043e2c3810e87eb2b041fa449b8b0626c224cc499002d097e03f825e892f2284564448585ce18da0a4c333029111ae2a98ad888a723f45a542298ace08a2219c3350f310f2e2c4884c829b11940a643bd82fe02821d8c873150d053e0bf814e86030c0412c43ad8ad60f2a1bac0150a890c1e1838ae286e315b43b143578b020d5a195c56d14790c760048a4c862b1594281430986622d7a182c51d130d076e22281da85ab2c0c3b742b5890a2772155c33314c50a2e1df832a84470e2c184420188221f7a0cbc5a91595051e0fa89a28267051c4d6404189ee1d42011c0410046079c099883309c104ce36c828b0046065c11181330972010415582b5040213d445087590d5e19b4366846b08a61b5a100c6b90d7e1aec35b82010d810ad649886c70e76162424d42ab8826132c2194133844622840cb828b0046010438b87070e7e1cb454f8749034e1cdc200846509720aac37a837506e208b431f820710c60eb41d886250c46198c3cd87970852203409983ca834f104c26582b5087d065e02081c10db20b54439802304460a2c0d385cd0dc224c4118819685ab0104011828b0446069c2e682d486070a5c27242d58d9e0b54179c6d105d70cbc36a42d58dc21b74227819708ca0c0a155c70705561d22097c6d50db604bc36642ab8e6e1c5c39f872d12a20aac37a419b8e921cec04e819a825f12b4097428b83da008a111c223004508c6237846d0de1008e011804103830cfc2bc40c581d626d202bc29d0879013e19782e706e60ebc3f78b2b10f5008e36f86b50082015c01180c5060a228446d83df0db21b7436786d10dc2249c17381790eb21abc358860f0cda17f434383ff0816103423680f514561144027804d062a08b4118828b0bb21fbc0b6863106f60b5429a40c585d601042e48573069620bc2dc81650382078c2098497087a10fc57c84be80471b7c36c84b91262031417980230d721afc59e86bb0d961adc36383af0f31008e36a84b905e6008c36742f3818a228425c893100ae01042ae831d0d7e1aec36583af05e61e7429e431d8082015c25c80c51142157449886cf077a1c2c17381790639157620984c5086710f421f8af901da03ac52243bd91b610cc1b988db0ac2104c20a8417077a165c00581bd07d700e40c7431d8e5a0bcc39389750d59031635a86cf09720bac36a802392621b441b98583152a1b74366822d0f320b4c2358179075a0ec4011865b0d460fac2c9837912da031425d891080470b9c31c86430cda17f440e831d0816103401187770bb2114427c87508a0b1b6c4e986cc8a03))))) (q (q (q (ReplayFast.packedGroup 6 0x3c400e801b00ba002c01c825e811f1cf439a88bf011e1cf2108c0f100fa112c110800a81e3006c00e80f083cb013c1a6800d1376067e027819f039717341c2881b0396073414d81d7869a0fda027c04f00520f3401181d7067a2b441938227047608dc50685c30b8e079401081df060a212c22584ed001606145488a4f155e06f436b86d90ada1c64335869f0dbe166c13088f483af013c01483cd0046084419f8ad103ae269412088d506ca06941254211809e00a41e6802315fa276c4d441e5803a1dcc0f083210a4d075e1e68ad1064e0904299419f8896066e04989a881930a8427340298192008c1d18029009e07b40cd84830381066e0e08489001a1b84366833f032e23dc359865d0d5e18e436f86d50d9e0dcc19a86d712e2081c061886505fd032601480c9091220cc027418b905206e20b4c0931406002a064c04f0052020419f857908c6120c06486df0f9e1b3c36b8ab50db2233c36d40c982fe017446c86a10072002a040c5cb039620241c887c080a7014c194405d830a2582014c6e1009e0cfc0408023074600a42bc86dd03161abc33686650db2140c46f805c813b1f4c27086fc80bb1b5c33e8401044e017419486170a6500a643986e1009e00a4031c48b038100a655a808100460e8c0c586af0d9a1ac4343866d02360034171804f067e07941e785770ba615e4176822b053209740cd8523013a2bdc16985310a6a12ac0b485a7106a07440e782a3019209e4032802900c5062e47386b48103013c19f8080823708c439d84770dd902b61b28a1f06bd020656e80ad009e046c3ab833f010104be1ae82c7071e0b92040c0ad0236013c097819f02fe07240c5818d010203bc1ad814513e5067e19282370016062e0e488d4825f122c2bc411f8dba04bc36b40d58db20c5436d40bf887a169c10881cc815b013c0bf88df0caa158c46c80d50016225c03f81730f720f3c0108981023a189c4db81c504ee062c2524097864a26941ae405184da06ca027c6d10d9e025c027840d017e025c0f68051009e05fc36c86d50aa62a541738887065e02b40cf86df06e60b5c2c986ad0d46199431c881d006a0644070842b023e1b820cfca95065e02b436f812189621b6a08fc8bb088e21ea056c55305ce221c39187370e6a0dfc1b9854110f5025e3678051017e013c05680970db21b5436e8aaf02fe067c090832f0dbe0b9c08f81bd031a063c0708035133e18ec17c411f833e1b7c232811f0b3600d435181910cca277a0cfc7230e6a1cc40b1c37106e6213a08fc11f0daa0b9c197812105f218d431c879b0d46166c1b8874282430dcc36f411f86561c9204bc17f0392170c2d28097031902b602880bf114202b40b1804f02fe0724090811f0dc104860cf876a823f02fc0b1804f03921b541d780510d9e0cbc36b80091142221c0bf89f30956063407080e901a623ac18189bf053e0a6c0ea8ac503d2047c00f86af049e199432181210856118c13241639142014405f8163015b2abc05680950aa61b7c1b985930d3a1e9c37083af03b9058e4508051017e013c0bf81c9031a09b407789bf028a07544f983670d9e0bac36a86a1006a207431a87a70f36047c39f874906e21d1208fc3af023d0486173831708562a8423284710dd9047e04e85b0810305fc1de81b9002a09b44dc4051809e0204080840d00a104060bf8421023e045c546850b004201f40dc868f136d0146027817f024204040b988e10102013c0bf80bf03da0484080805114ca05cc1d1807f03d2008416a8153036a0adc1b3813302e206f42a486cf091224c40b186a1006a1b8440e857d0bd1014603f817f00a105ce03f887505be0d920b1c73d05b61cd2090c081009e058c0bf8117024201fc0284163809e05fc080412180fe07a401082d5036a04cc0b940518072014401941178a1a0474546410191b2002a040c0bf009e020408081d7060a00843bc83208203170c48e4081817e013c040841f0842035456f40df84da03bc0a1862681ab072406a893d001503563b589f309a21262040c0bf009e05fc08b811f0102037c080816102c6138a04ac0950dfd020602780bf022e04842e980ad023e038407480d511d612ac04082970f1213b4471836100fa260442f81bd0aea118c36f84091172166c1b9870688131a8c34e86650f4e21ec39f87950e6d048608f817f039226fc0dc807709a606340d580d4822f013c0bf8117081206344db81c504ee0484005807f03160d944c68ae48813013c0bf80ef04da05140a181ab03650b7e13b89b6831713ac040877e824309f409084eb01020a7c4ee895f11f60f72090c27d1092113459685b51421045e0bf81c9031a05fc07781450356233205fc0bf05be102409081170d9d0486049803914f1045e2048417009e10dc08d80930daa0cbc0768a95009e05fc03f8117077a0e8c0de818b0066012c4a188730c821914321869f0cde196c54b812107c6262449b44099352013a196c0130022139a195c7390e7a15fc346417d802203b43c740bf8d9e013c26e811b0aa6228417380bf0e7e1cb43a58a9f0e8a0dcc20482d70cd621cc37a822d065502fe05f804f029e135424180c509ba05f41ff857910e60cb436a84ff0db1150616b86ac89ff0ebc36d86cd09fe11bc497417d887a0a4c108829d13aa002a05fc4dd009e046c2e985531142) (ReplayFast.packedGroup 6 0x2c07d887f142101fe011802d023e001403f876f00420d9428f827b04e221fc078411f83be28e208ec11d005a008c4bf800b023e045c51c8020823f147c1218458822300b401185c9078620bc3e48778805b008c01689a90836107420c811100fa03040cf4111823e0444011847f1352106420e8561005a25fc03f815f003e144447081cb08be18f40e3411f8222036c01141118046044424089a90822047c4bf807f083210742b0815f031604bc0e4856908d504be0de8023090226a42088419005a0e8c0e4812e823f00b41e08023022212044d4856112fe01fc010818b005a0efc45180231352104420c83a3037a047c097c553155e04ba08fc5cd070a07343be89d4822300b408f811105820f740e5c3230af1044601189a90832107420d8561005a044400f800b00fe057e0f48140823f008c4d48419083a106c01683bf0782047c124811182be18f4088845e82bf057c010845f0016071e0ad80b282bf2c040af80b30015067e00d800b030e05020cdc57d108616aa0b9c29d044905be13681b882d30b04162845882cf1d2439b84710de9059614f8256825f1b7c097859482a70f7453a8096828314040dd412f8d461a7433287a7103e1c1c3a487450e6e175c37a411582b6057c22d402d804626a420c802d022a25fa016c02d0396008c4d4841d0836007400f800b03d2112a074c0e90e05036e23f80da824f252c39b411f869615e208ec1851552008a08ac07f023a1dba078c1250742048c051862680a304540dc402d805a28c401189a908320144078807f023b130442b4117812e18f43c5845a822305942944081830a2aa2016c02d0102112c088802281f7090c3aa405192fe008a016c023005a158420d841d001601fc225876f02a61daa016c0fb003e00740168023023a120411e87f10572045c028844b023e00243fd8a54823f284411a4051822e008c07d801f023a1204028804c823b03ec0168023022e0474225811f0486002c0fb8aa8823f00b408e801f003a013c0938a1103f90476011801f003a0e3c1128563030a061c0fb88190486049c097411781f6013c00f801d024e0d7207dc02301f6112c088c97f135103ee01189a9083203c41c7885712fd03c6011876f12fd03a6278870081af254c39640d188b603ec06b8525004102fe36b86db0806047a04bc45d14161162016c023082211ec0168a910ac6061c0058a75063900b6011847b085a008c23d8411005a0134049801f00a20d72049c2bf05761162028c38f039a271a026c45b05861172016c023005a11ec208804d0ed60794107804f83ee158a026c35f00ee1edc21e85a7042e0732016c02308f600b4011847b08220e3c3b5856303ca0874574831c805b10443b7835f00ee1edc21f843d017e2ba4068845c8047008c3c9804e8047013c02683bf00460cec1938a27039601440bf856303f6025c11d81010ac619540168092812f013c1df802302fe289c19d8097134a0e0c0f58365136e01fc0c680e90015014619d8b66809b013c026804f00a20d2c25f804f01e204042e6838502e5040636f80ff82d21b82078c04f05520142059c1870fad014602780510099023e3f981110dd50146047804f072e17440cd805102fe02cc286815f02ca221c0d981bd136e0b741c181d70746036c23180f08167013c04785d1033601441cb80b303aa05640ae80ff08c6040408b82dd0a8626dc4758b1101c21b8444386d70d9a1b3c3cb86610f4e2bba08bc08f009e0e5c028819b0ba202cc0ae815901fe0404231883b0956045c1d186e10dae1b34367820715321abc06a411782fe045c0c6814503d6075a08bc9b7034a04cc14b83608203045c080828d083e26dc313800a81ff22f42a3823711d502ce00f824d009e04740de89b705ba03fc1d1822108c602cc44380f1828203c438386f50e6e0c7c3a240f18dae1b3436782070da203545ab80f10d5d050638a87050e7a1d2c3798ae715c104760bf81c703650446237872e816b15f42d787e5117102ce08e828d022202d44b9807f0165044626384c9044a01dc54280b281ff17440eb81eb022205bc2a58167026622d407f40b39102185c00540518336023c02783970ba22bcc118817f028214fc05981e903ae0e0c4db8051137102ce29c80310a7e00740cf824d0a5a02cc080828d0c2e0fe44db800b127a07aa0a0c04f011e066c579814105ba0b6401089b702fe01f40dc81c784da06320a0c17f0ba2071c0f4814103ae152c1c181eb046f05144dc41c78ba2071c059834d07f9071e03e817f0282211c0a981bb0a96071c0f58781163108c6047822181b6013a108c57d13cd05060b88137028206ca0cfc01d042214b20cdc04f0702023e027808f009903c632180f082e707242d240f18e021ce418486ee811f013c04783c5069a00341f88576812b07943b2843c812315f4218408f809e072c1ef835101e20254047817302d202420b9c05d0336061c0b985628337002c20f827d13ba0e0c112876d0c2e2064126416985661b62078c04f04420e0c0b480f1033e07a400f885703350886548876f001606ae20a89a882d3013c0e5841302d20e1c0f58507161606ac548827d0f6105a64ee876f02d107962208145087903c602781cb00fa0f7c1a881e5012a023c07888d101221dec43c836706bd024639f8091117e1cda078c04f0396)) (q (ReplayFast.packedGroup 6 0xe7a068c96f0692034206dc3670026171c0a4819281a3059423f81c101b61b54081807d01a205f406d89090dbe1b5c37086cf0da21b4c34b86cd040e281431a86390f4e078a0bec17f0b9620240e485a30f822b4c04c816e820705f434b810282fb1b3c17386d08207036c068847f10061b84368893111461b540cb8107075e1f2c35786ad0c861a7c18b8227020618840e381a70d91057e38686e5128e11d4319415992a2004c0a7c20f02be1bda083c6010d6903f61b7855081a3034423f80c481a3079c07e824503ce03f40f980d081fb11fc08340d190b6174423f81e7040205f449885c70b96001c20880a7087a041c00685530956135c26a853b0086053c0ac80fd0036238402c805b018603440c989090daa0f9432c86570d3e1e9c47b874b0e0e1394365420f82be229a100c239020d05f6208847f02fa0804095801683f71b7c1b786ce820f104442e810683cf002c208886083c71a8c326857d11ce0dac177835506a615f443c8597050e02240e1418586ce26ba028c18500a100ee1a4803a839712dc4f1419385c21c7c39583690e09061e1f080470b3e0a2410a831082eb15840fe416187b2004c1ee415d82be057417c415f85d20b9c384415d85c20da438f412b80920864006812580920d245308064819b00a4208847b0fee0c04075856310c229ac18e81f901f60d744af8152812b104c283844301da03ac5228295002d015e38381750e6d004e02b83b90025015e009803100fa0f0c01181250792079c567815f0516118c23d8481155e1b3c04a80570e822aec39986f1080618ca04ac0310026008c03e83c30b9220bc04a85e1019a00c40098023079201f41e1815f08f61b3c240835f06ce114c351866501590496018807d0d69033600983c303ce1b7a064c0ed087d025e34f8452812b14842dc4071882229ea02bc56f0e25004e0188097004601f40098a7d08320ad453d4013812e00c4011815f025601f4009847b0822024c2b1835d06ca033401880230256004c23d80930822025c1ae8365024a03240388057002d004e09580310046025c009818702ba143c55784ed047e01f404a80310046025c009818702ba143c0958aaf047e05820c3c03100fa04ac04b8193004616e42878aaf030d064e09585c7155e00c403e81878d9e2b3c36a86db0d6a1b5c20181fa812b0d9c4af826701290586276807d159e02fc38287030dfa075c0b086e282bb007401881870045004e0ae803100fa004c0f1416188e218320aec0310046004c04b85c10a3e0082095c0310046025c2e185bd02ba02e4095847b082225541fd835f026608ca095c0970b8616f40ae80b9025600c4011887f0a2e13b42e2807d127e27c41b2876b04ce0a440e785a30956295404ac0bf0e021ae438186fd03ae1b8c2c68471012a12420aec0310046025c2e187c900260082095c031012e170c011887f08ae15d2083c41108f2116206fc96d0d0a1212056c1070db5004e04b8031004601f451c852102ba1e0c43f85b9015a004c20c81cb158612a423d857102560a5c275832706be004450940ad812e006c01880230a4201f451c816101be007c00981cb0ea6266a009c01f0062008c29080971472058400d807d01be004c0568697032507ee36f81790da215bc4de41938036148400683f482b3104451b41078d9a175c36b40df800e106c23080d183f2285a04bc3d307a200841e680df05e60f34368815900620e8c1e883d301a20c1428e80230832041c24b80df0d6a160c22282e70daa1b741b9856f02f2025c11389650c82109c49d81930dad025e49180970dae12040f2ca290d99056606880310046041c4cb85c30dbd045e2b88a6c820f00c401184190a3a0f4c1e883cd02c2057408b899b0952120451140d187a200c406885150046125c2e3847f02c205643e2845f0936096c3fc40d18062008c06881070d2e1fd2083c0d1006201f401183cd03ca1c0c55d87410e661b1c201858d0d2e1ca4389832f0de2081c0bc856f043e041c1b38b53095617fa0f2c6db0062008c1e6807d01be1a5c35a86d10b1a0b9c36686d7040e100c25681790ade041a06fc0310d9d034601880230a4201f41e983d1079a11ec20881fb1246045c06f8ae914ce034421e81e50b86158c19680c916a107ee208847d012e08e453d41df80960c620ebc1a10e05075639286fb0dd20c2438541cb8036007c53e8419022d071e3a184030e69067e205822e82871edc00b85a7028610fa04ac6730a61024e2088093110a10f4196809480271a0414080ad0026284a06fc3d107a6037a0c3c01b0b8202e405683650012106c0fc861482cb171c42d415f8a1e1e0a097c665133d047e1a48578807700ec186403186922704023865106921d340188578823b13bc36c41118a3a0082078c96b094a25ac21a84a881bf092404b40d1812607e404b40b3804605940184081895610f4557407f8a3212a203ec023005a01fc1e981e114fa020403e81e1003605fc0a0407f805a008c03f83cd07a202cc23d848101a203c40c380df00720642068c009004209242908900816700b403f83d1079a008c06880f1000e008429081df0166056c22f86970491034620e818500421de429080d081e3008c005841b135101fe088802300fe0474040802308f6044403f897f022201fc011802d023e008401680230a3e) (ReplayFast.packedGroup 6 0x1b4c17486ce80ff0f5c192406587ae11240104049901e1b3201fc03f0f2619540c081830016141c032804904260d2418640658052132c2628873001a019436881930d9e1b4c36a83a5043101962838043067e0704032809b041d01de4038592807f10dc01f812b0a0d00fe2658029148e141c26284ab156a041c03b84870dc21b7c01f80c7032501de2ba85d3069a15e201fc927086100a6267801300ee00fc0b6807f005105b623d80130996131401f842c82932cf427286ce80ff104c03f88610456002a09cc1d902da1aa204fc36d11b61b2203fc27d042604e201fc41310c2133c0f58413013e002c4ee827d15e600fc011847b022a01fa04fc4cd030203ac04f407780fa141c03b84cf07120d8c13e80b183ee195202cc045071a0c2a01dc047069200340928845044a02c401d814900b20b240c1821b07c21fa40c84149829220da01dc22506922114058803b067201620b9c35506a6021c0f7875e82cf16941ce889e82b307444694149867e27040a483f31089014e4bf845500a5002600482450265036e1b4820708ea09a2066c04710a103261a28238815b0c5440a83a3044e081203ac94f085d01c60c080da805b01c43b580750046073c016856107d625fa016c0710ed6073c03a802311aa075c2b1886114d603240b9802d067e29d4192835902e900b604c8075004601c43b580c90ac605dc1c2801303ae00b409480bf015a1b3a064c47b019102b600986b502b20b9c36d80ad019a1cca0acc6e50e1a1c2c3888b650e2501c603880e98b9a1e42038c075004601c4074815388f60702074c01300ea00b404c81d70db61b74056c7f502a602b40f180e90d71054e08386610f4e1b842b488ca819b041c451821f080624540e440bf91461d14365815902f21d240b381ec80e3004c0eb809900ea008c01680cd017e11ec2088259049a27dc046886100e207e41218152817f1ad436b86cf017e087e451874115562aec20181a6817f02fc36d40cd8026228c0eb8075005a026409487450e921b2c0ac86f508ee05e406681ed8e6e015c54440cd8026008c23d8411019a093457c808d06ba0b0457441d780ea1a5c01141c991961b6a05fc4f1017d03a6381870703ae03a41e54143848a235a03ac01d0d3217341c5809900261b7436d86e10daa25240e483071506259c4448571068a1b4436689e105a61abc358866d0d0e2a7403a86d7095a08fa03ac38b0426086c20889290286158c06c8075001507261a48222825304a400986db0b0a1b82094c1c911f204a43a141c9803a09420bec3d5145904a62c5871e81a7160406941118a36044206dc18314ea023204cc25d0d9e02640be827104ca224417a826103da2004244847f08c602642e5879301b624c454a803904ae096c2768509110e094436b820705ee087c0e4863502521e6c1d6871a82530bd41038129043e0e9449781790d8509c640084890d99099640084890d9a07b43698265003a07b4400847f0b9620dc36c86e10da21ad40bc840112160edc1988ad684cb026436b426183da098417486d284c30974367425f8dce0ba4371425d8692172c2bb40338066002a12dc5bb018216e212bc02102c214543c142518d7a1b142c7871c811b023422c424f874a10ca107c20f0a0d0936004841709b5092e41886cc8483170c41b40998b96223204ac09909960b343d082510146025201ec03d0015032626f80c8847f11c4298423d869a27da11dc2c502c108e62bc85770912174a11bc46509ee0a9c298423582fe06e2119c4a309520a5c13f42318b7216ec44580c1004108be14e830c844b0d240238060842b085437d41298df61afc39281790251086636886d50dba075636684330db100fe1a082190616256401f800a82bb190c31c814f126207540ae8a4884430dac4bd88b284330e545374145828a03ba10ac1d707c507a62c4858f0e2e004c38441c982f21aea0c5c9950f3a0c6a0b7c5890b1e055e37080130da5054e1ae895f07de054a09cc38912b9048e2d581570b5d034e169836b0c19019e1a0857680732afc2dd82c50b7900760bf81c9073206340c7807d008600e410a8139002e00742d182a10b4900760bf81c9031e00e40c6839900fa010c10a80d3001604e400b85cd0b86086411089091146062c00d812309a609d420f84a109da00742d585870da500762e686d50d5e18e40bf81c9031e010c1cc807d007208540c680d30272170c0c5801b0246134c005841f002e27cc14e801d0b9609d4250852b03d215c421e83670b9a08840a78909043200d40b7858700cd07a64fb826c831705fc041818b03d2211a110c17f031e00e4021839900fa0cfc005817f0ac6241c20f805501060ef210ac17f0392085210cc5c30dc1085e169846682df1be4384832f1039019e356864b02fe07240c6835500ce05ba10ac89b137d02660bf81c90b4616943d087b709be026456980eb0779083e21c82b0840312d445941e78dd612b437741e3916e1bf20e3c56b10d611420cbc30d053a22220b2c3a91061052619b8125008e101a099c41112460236525845c804f084c18781330885000634f87a90b020ba44c2859305ee04d4046828f0bbe003c304861d0cf6052401b8001004e109c10541498f520ba417b828f0b02192c10384c3006e009c012865f091e0d5a081c349024a00c419c89c1053a))) (q (q (ReplayFast.packedGroup 6 0x1b5437083a905d20d440c1859105ea027c1b982f7066a1bb4378811b09ea059c1bb4001804a1abc31c86ad05d2022c0c186d506e60bd4241800105ee01860e08930800314bc1b986e10d3e21e42c882f5013e0ea4174864b06a60a1c2cb813506aa022421281ef001e187410583350001009636a86e107520ba404581830b220dcc052802500de0bdc0ff8061014e0352030c6e1156a0772012c6d50306022c05282e9084a0dcc0878025095601840ff82f700df0cd436640258dc20ea42c882f5013e048c2d585af05d20dcc45982210d3a0abc3248355015217dc3a886190c16239c01282fd05f207bc142833504150096012808700dd043e2b486e0814b1b841d482e90b220bd404f83730c6a18e432486a310f2165c2b4813506aa02241a982870b5e16ac09180a9055e17ba045c1830d9a1b5c36a837305ea164404f80ab0daa0bd40c1808b0da6072436e408b83d21b842c882f5013e0dcc17483a90dae1b3419a88250c6a1ea431c86490cb21a8c1aa83e510f2165c08780a5026a2ad4091808a821f1114370859105ea027c1b9820110fa0ea417485691192043c3668635104907a61b986ad0d3e07ac0f486d283d7164417a809f004603444d941e98b220bd404f83730dc21ab434f81c7091a165c43c81350d66197432586af0c720ba41d4835306aa0a1c04481e9104a1b320f4c6eb106226aa0c1c44f0b2203e206fc2e7096a1abc35686650c72190c34f842905f607a406f40298052060c57c806081d303a436f41e9922610120f2c27f094903de2b684650cd61a0c3e680f702da176430f415b82b628ba0f0c5c70f69006e00d85c0830700a40c141c38b7a16e40f0851303c904e627e813882c3070c2cb401f92161b8200dc01f00360582013c349004d061e1a28099143a04ec0c3404d803e158c4fd804c83cb058401085e30b79076e23984690e75076620984d90885071e09085928327012c0618a0682cf192c34f819310b2164c2cb835506a612f425d808903e20ab40078166825704ac38740f58dba046c36c84f5029e1b4436986cd0d9e0edc07a822d0662071a0ebc6d500a61b420a4c1490b25074e3c281718a9620ec0b841d18b7606ec05d823a832b12a415e8232816f02dc194413b94d60d1c023813a831b16041b588b30b2e0d4c1aa8135050e02244d541758dbe079436b41678c5a09ba0abc44103e61e320aac00d019904ee106830c825f12d437e412b88021c32093c9ef0491049616583a707c504764af816106b904160f7820a81fb03f42e7816681fb1da42d040f98d2e21cc080409f948e01f404f40e194d6063206dc201025e1a8a06bc2130161009e0238026818f2d6c18540058172001205fc697007500e607e80e10d2e019c36884ed0dba038407c8013007227fc05f86db0da61b5436686df01da014c19981550ade196c32c86430d3e0c5c43e822712461b5a05fc06701f2004c36882ef0da5026e25788b080e3050c53d4067838200e64a4807100ce090403884ed00ce170c12d887f0f2605842e1801d0071019e3a480c708f61204038809b00ce00bc094801d017d019e033807081371d143a480c708f6049c20184ad09021bd4038802d0e42035c06d803b0e0d01c604d894900e1026e04d80fd8f2603e64a486e08137026c36d40ed8da60dac36f409b81c211ec04d86d5155e003436b86d30d9a100c06d80eb8d9e03361a481250199038636e86d909de1b6a063c1db0e7d026e36e86db09020472038c0130dc1002623d800880c311ec48f40578832158c535807104fa09140598174804f009c07687bb061a063c1098a6a804f0644013819480a70e941d78156806300c401140278ac2009c535402f867615dc0e0802f13820ce402383f307da0e4c1d88979040900be0e08463067615dc2e686dd0f2600bc212823d018e00340118057156a1b8436f80530826074403080eb01da10ec299801704ea07f4113892501f21abc33683770db1018636e833b0aee1734017823d018e008c02b8793156a041c37086df00a600fc0308413031a110c5358af90e9e07cc5968a27078e14aa030c1bd03a603b44a0813b15f21294276812b0421015e11e833b0aee173436e8023086e1b7c029c12b0db21b6c4278370805f0704231833b0aee17343c9802f00fa018c02986df00c21c1c02b80fd0e4101860e0833b0aee173401784630dba1b5c367807d025612d403e817f10f21a8c33286390d9a026c103894d01c20bf2029c419135100be0e0848b067607043c986e100a607040068793067615dc2e6809f0d6a118c36e86d70d9a1b7c25a80610dbe1a8c357859311ce1d641b3812b074625243e189dd0ac6237c01740618d9e081c33286390c1e253421481050ab228ac02587c300c204ac41541d18fda0c9a020c4f9008106060c08aa8830b081c2588a810c7623a20bec6630d3e10a42c981ff030900061b7800080cb171c455817d00c9073e2b388c483930344011412182421b5a05bc1c9016e00120e4cb41016e001a055c3350155069e1b4824e833f0e9442a82aa81c3038433f40678b9a019a0c1c4d90a7900063d48001130505de207849282bf07a40af41498b2205220b6c401046d020e2b5819e80e715a40d3400b80e6002a03cc079001500be017800a805700ac0054007800e020a002c005010504ae0fd86d28137) (ReplayFast.packedGroup 6 0x1e4c07c40018002001436e4001800e0004001800f0746001400d8063007e104c21b856314d62bf44d281f303b1000600186d5000a006c00080090e710006002803900061b5400d800100261b4c25780190dda046c069401982c61b5200ac6a30cda0dc2001c6d5000e0c4c00d800100261b4c36c80030051003e0078001000e0c4c002801b00261b4c36a86d900061b5c43981ab01620022001c4010005003e36a80050002004c369858106e61ad400a8335001e12d425e84bb003212e44d9401985d21a8c34e86390c920d4c1aa806900da177c2f886090c3600dc08282fc801f000400986d30d6a160417486d506e60bd44fe869d0c920d54035806d00d21a9c32e86a50d0e1a8c31c8221002a0cd400381c108c60104028800f007a25f41f3853702a20062028c37300820a1416882fd0c1a14dc01b81510c0e17ea020c2a5055e1832007c0070382118c00080130da6160436a82f513fa1a9433c86a30c72006c1748373001e0bf401b86030c1218142fb85df02d606fc3ea802900821bb201ec6d50002004c36982e90b02088415282d10d6a0dcc17a89fd0d3a19241aa806b00da01a401e85ed120618a420289cb03de09bc279810c807b000400986d30b021b5417a89fd0d4619942128639000e001400d82e906e606fc01e8603006e0bf40f78061025a03943ea85dd00ce18ac246826e807b10144e5842b03de03942ea40158d6a1b5400380050002004c369858105d20dcc17a81c1002a118c41883e3024a0b4401e89fd04421a8c352869d0cca18e433c864905f20bdc1aa806903de01b40358037001e180c30484050baa177c072842a807b1b541b98831096a1b34014c8730dad003e0f7820b1232186430e86290bee003c13784f3021612f40bb40158b020ba432d86590c721a7c32582f70b26114c4d9835303fe12ac13381d8800f005436a800100261b4c2c0801b000a075c54a82e906e60d3c43989b30da21a8c353832f0c72190c32e8006802b1b5400d800503ae005436e40218dda044c377401586e60754368400793260be40c983e4800b000417880010b8e223417a80211262006c54a81d70002004c36986d5011e00a401e8887000e001435a400782421604174837302be05e441380830bea157c11686610c6a191c32786eb02622074489806901c5001601e80210002171c0bf81c3111600140e885bb047602ec4368140800b008400085c7038605fc009803d0242006c443802905ea24c454a81d70da6160417486d506e616442db8231056e001c065856301ba00540e984e9059e0a0c00281b9037a1664351869d0cca18e4321815d0bfa192417b896302f6256c0b94015802207140028050800f008400085c7038616dc11882b702fe00f40eb801b00261b4c36a8007002a016c01a875d027e05142a5405b85ea16041b9859102ba1a8c0e34007804200042e381c30b6e08c415b80c102fe00f409081d70036004c36985810daa0dcc17a859102e20b3c02d803502ba158c35184230b32001c0de80a080b703bc576403d804200042e387e30a1216ec0608257057a016c26484c7007a12a413688df137223fa01ec421083e00f45838abe80b71f8c15b82bd0b8e14242dd84a5169204dc0b840298036000404782f5004224c40eb85c700261b4c2c082e90daa0dcc39786ed104a061431a87390c921f8c28483530b76099c0608257005212ac25084a516920ffc2b08421026e29040d180f280531cbc1b986ed104a18e435185810b2500864488000800715b42c082e906e6080405584b508ca036c35186a50d3e1a244e580cf0cda1a1c0a6817b0406082400185d902da03dc316875109de0eac137822080371a5c03780010036078436e401b8daa14bc00080130da6160403d800100de004c0108517083229f422c845b02d2006c0a183d7022a065200dc01b024d008603780210382000417a801b00521044491886713f2055a010c0010daa14bc03780130da616041b982f50a3e1484010805b018602bc0e081d7126220fc1f281bd0cb2211c04b405b8382000428f800d0daa14bc00986d305d20dcc17a859103ae24c40148411018a02341138ae902ae02042b189a900ee0624351805b0da2190c0ef40298a5e1b5400080130da61604014406f8d2e021c000806f0b8e16cc00986d30b021b54044845b082200a2044ca7701b22aa2043c00100de171c00986d30b021b5403dc47b005101be42d86d5121e000400986d30b0224ac01440618dba1b5c06d86d880530dcc36e86d701561b32004c5050db90006370856905ea0004369802301a20bd40c1808b0daa0004369802500fa008c208847b0dc20dcc2c8803900120204083809080131b54370802903ae0e8c17a81830116000436980250072008c23d8591012601f435a809f049a0024099821d0ffa091c141836100f600840a58759076a0ecc1b986ad0d3e21e42cb8379026a17ba014c2f50306022c36a80010da6009403e86e106e62cdc04b86ac804b008c208807d0051000604581830daa164417a809f06e60ba4012800108f6104403087ee80031b541b986e1004a1ab434f88790b220bd404f83a905d2192c1a982870b2e04d41aa80890d661974357866d0116109455a800100de07bc007861d04160cd4418825314021cec0c68255102901be55a8001004a1abc33686390d5a)) (q (ReplayFast.packedGroup 6 0x1435a800904be0082004c03b0dba000c01186d3001e1b64367800b034e1b8412086d0800f001c0048011019a246c2e1800d0027011c1a4811f000e0334002813b04c60f840c88a5b0621004600480170b8602540018099143900260048027002e002401386cf000a1ad400780030dc200244398027004a026436e85890ad21b4c1d48b390d6619741b4824a8013002436f80010022113c01d86ce8023000c0804009800a041c00180090d6a1b842c48007001e026400a86dd08da008c35786b30da6053c48486390cba01cc00d812b065e0da4418818b103a0f94366804b006a030c02f4009800a1ad43708589000e000c00781c1106e0cfc00485d3020e1b74245801502f2008c36983a911ee1ab4309864b0022134c00d836905d20d4c039826707fe2b9425084a7058a22a4009401b813a1bfa009c10904da194c0ce4003801e001400980990006006c2768039083200a423d8837017e170c00e81070dc21b4c00f83a9121a1ab4309802b14a60046008804302b100ae00286b502f204240ad826d033a29cc0de80e0805313b404c8039083201c200dc00302a6004c04c801b0db9007602b802c8037000c009800f000a1ad405f81c1106e1a5c23185c30dc21d6435686b10d66192c343865d0092006c02b86d30d9e0da41d4858905d220c427d807300d21bac03684050395006e01681e303ce1b4c1b481648007000c36840138026006600686df0002001c0754013890220cc36f800100061a6c37b4003817e005c001892b01321b7434b80130da602fc00786d70d9a085c3674003817e001c18986971262026436e80130da6003c02980050d6a170c370810711ce062c359804b0cba00640618117017e001c18986971262004c36985c30dc200140838003044e053c35a800f00a601cc1ff8563063a29aa00cc3e907ca0da40d04013817e004c06886dd0dc2001435a8589000e003c02988e70d5a1a7c00c86df0ba600040a4892b025d0066007805300261b8400286b5000e239c359865d0d5e190c05f802d08320c4c34b80130dc2159c06881810ac629ac13e8019062624c4046804d044e04744b2836704290066016827d083202cc30b80fb08ae047409e876a8013001c04c8009067a08e200ac155004e1a5c0c3400f800e1b52005c565000a1ad40b786cf00461b4c1d483690f8d002604c86df00021b3c04c800d0206001e007834116ce00ec07485910f261b84349869b16d9001600c80050f2603a4370859100021b3c013803b023e12245b64005803200c436a80190db2002c36d80050da2005404c86df03ae04a40cc86d301da0bbc00386cd05560ccc0cf86410d3e192c0048355096602140b0400781321b7c00080070d9d005600c800b0dba1b6c36c86d5003a1b7c257803106e21b4c004866a800b00a436b801b001600a400a80990dbe048403286e10032221c094802b000a1b6a015c0190db1006e00a8099002d005600d802f001600a400c81290066004c36986d500561cc439980150e5d00ae00580190052221c01581db024200cc00986d311661a8c332842903fe0ce2019c029003203fa017c01900521e4c07f80e8805700ac007c00f01d100ae03e86d30032002c09486dd003a1b7c00087010dfe1bec00ac015013500a600d8027001d006605f80188037007436f400b8016006600e80178dbe003e00086ce8017005c00d84ed00320174014803d03ee013c005802b126a01e420c849d022206cc007802f06ea0e52017c367037a1b8454a8909005e0e6c0cd86de805f07341cf400f80ba00f400740298032010400d40178036006402e802f002e00a4005803e80530cdc4088011083e07d40f98b2d06520c9402c8045068601fc02a82c507b5005e017805d003600640198017005200dc020c03d007f07dc41c804e807b05fc46c40378056236420f8275036100ce00c8337005e071408c81b3036e15840fb8b0b0ec207e405b402f803612544d4401b82fe006444088d9001e0064440801b023200cc0da80a3002e23645ae802e8067006c00c888111b200ac0d4818e80370064440801b02fe236401581ba803700cc00d82a1052a129200dc0190066269c00d403386160c3c1a280d701e1006e00c8375002d006600c81ad035e02e446c805d126a00ac0058655003600f401b803309a60e6c51881e4806f00640d7805d035a236401586550172006c01e800b126a00dc5188793073e09cc52e84a4807b0c2c187834501e100de00c81af035a236402e89350056002c05c801b034a00dc2528a5d14be005a01bc27f028e0a5418740338b8603f2017c349045e003a014c337032d00660bf88d900ba26a45ae8033017a006400d80290346063a014c235094a29744db401b8222260200cc49f046a26dc14a8293061d003e1a480c680131a7c459400588d205f4002400380062652003c8990191001633586ad0159000e3ce81ce800300140018001005e001c0008009069a15e4231800f0b220bd40008793013e01f435a81070da2228c00186e10dae0b9c25a86cd040e0cc4514822902720df41bd8019037e17b42fb889d0776037a00cc0b500ea0eec07385ee801f1b44369836f00021e4c001859105ea027c0ba4009800a1b72003c007047a0002003c00305ea001400087930dc2008c01780f4800b09ac000400380020d2c25f85910002) (q (ReplayFast.packedGroup 1 0x40c380128003000c0048873143a001c443800f000a1ad401186d30d9e000417486df0b861b841d48072801300ec00b80030076008c00386dd0252) (ReplayFast.packedGroup 0 0x404c844f00310006001800910e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1812694 : (runProg 6 (evenMask 217) (s1812694,get4 s1812694 0) p1812694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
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
  intro h28 h32 h58 h64 h84 h91 h96 h105 h122 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u20 := (R (R (R Z4035 u32 32) u84 84) u96 96)
  have u27 := (R (R (R Z4064 u32 32) u91 91) u96 96)
  have u26 := (R u28 (R u27 (R u20 Z1377 20) 27) 28)
  have u12 := (R u28 (R u27 (R u20 Z1383 20) 27) 28)
  have u60 := (R u28 (R u27 (R u20 Z1384 20) 27) 28)
  have u76 := (R (R (R Z4019 u12 12) u32 32) u96 96)
  have u90 := (R (R (R Z4050 u26 26) u32 32) u96 96)
  have u124 := (R (R (R Z4099 u32 32) u60 60) u96 96)
  have good : Claims4 f s1812694 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1695,(R u57 Z2490 57),Z3390⟩,⟨(R Z627 u69 69),(R Z1901 u69 69),(R u124 Z2681 124),Z3826⟩,⟨(R (R (R Z949 u67 67) u84 84) u91 91),Z2154,Z2823,Z4118⟩,⟨(R u121 (R u90 Z1251 90) 121),Z2356,(R u57 Z3111 57),(R u121 (R u90 Z1251 90) 121)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1743 u66 66),(R u121 Z2532 121),Z3651⟩,⟨(R u70 Z677 70),(R u70 Z1951 70),(R Z2747 u125 125),Z3875⟩,⟨(R Z1051 u69 69),Z2196,Z2850,Z4139⟩,⟨Z1455,Z2381,(R (R Z3205 u122 122) u125 125),Z1455⟩⟩,⟨⟨(R u90 Z457 90),Z1783,(R Z2591 u122 122),Z3718⟩,⟨(R u71 Z732 71),(R u71 Z2002 71),Z2771,Z4083⟩,⟨(R u70 Z1097 70),(R u124 Z2261 124),Z2896,Z4158⟩,⟨Z1491,Z2410,(R (R Z3263 u123 123) u125 125),Z1491⟩⟩,⟨⟨(R (R u76 Z577 76) u92 92),Z1839,(R Z2646 u123 123),Z3775⟩,⟨Z845,(R Z2061 u72 72),Z2800,(R (R Z4101 u32 32) u96 96)⟩,⟨(R u71 Z1153 71),(R Z2326 u125 125),(R u121 Z2943 121),(R u71 Z1153 71)⟩,⟨Z1576,Z2437,Z3328,Z1576⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1710,(R u57 Z2499 57),Z3417⟩,⟨(R u6 Z641 6),(R u6 Z1918 6),(R u124 Z2690 124),Z3830⟩,⟨Z1004,(R (R Z2164 u105 105) u122 122),Z2834,Z4123⟩,⟨(R u90 Z1303 90),Z2360,(R u57 Z3118 57),(R u90 Z1303 90)⟩⟩,⟨⟨(R u65 Z396 65),Z1751,(R Z2562 u58 58),Z3661⟩,⟨(R u7 Z700 7),(R u7 Z1967 7),(R Z2752 u125 125),Z3880⟩,⟨Z1057,(R (R Z2220 u105 105) u123 123),Z2856,Z4143⟩,⟨Z1462,Z2385,Z3211,Z1462⟩⟩,⟨⟨(R u90 Z466 90),(R Z1794 u67 67),Z2610,Z3733⟩,⟨(R (R Z789 u72 72) u96 96),Z2016,Z2783,Z4088⟩,⟨Z1105,(R u124 (R u76 Z2265 76) 124),Z2908,Z4164⟩,⟨(R u90 Z1514 90),Z2416,(R u124 Z3296 124),(R u90 Z1514 90)⟩⟩,⟨⟨Z590,Z1860,(R u20 Z2651 20),Z3784⟩,⟨(R u90 Z876 90),(R u57 Z2070 57),Z2804,Z4105⟩,⟨Z1163,Z2330,(R u57 (R u27 Z3012 27) 57),Z1163⟩,⟨(R (R Z1585 u91 91) u96 96),(R Z2460 u64 64),Z3337,(R (R Z1585 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1725,(R u121 Z2516 121),Z3589⟩,⟨(R u6 Z653 6),(R u70 Z1935 70),Z2721,Z3839⟩,⟨Z1032,(R Z2169 u122 122),Z2839,Z4127⟩,⟨(R (R (R u90 Z1319 90) u92 92) u122 122),Z2365,Z3158,(R (R (R u90 Z1319 90) u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z411 65),Z1763,Z2570,Z3690⟩,⟨(R u71 Z717 71),(R u7 Z1976 7),Z2758,Z3884⟩,⟨(R u6 Z1074 6),Z2225,(R Z2880 u64 64),Z4148⟩,⟨Z1471,Z2389,(R Z3236 u64 64),Z1471⟩⟩,⟨⟨(R u76 Z501 76),Z1800,Z2619,Z3749⟩,⟨(R u65 Z821 65),Z2025,Z2787,(R (R Z4092 u32 32) u96 96)⟩,⟨(R u7 Z1120 7),Z2276,(R u57 Z2921 57),(R u7 Z1120 7)⟩,⟨(R u90 Z1526 90),Z2422,(R u124 Z3307 124),(R u90 Z1526 90)⟩⟩,⟨⟨Z610,Z1880,Z2659,Z3791⟩,⟨Z898,(R u57 Z2078 57),Z2808,Z4109⟩,⟨(R (R (R Z1210 u72 72) u84 84) u96 96),Z2340,(R u124 Z3095 124),(R (R (R Z1210 u72 72) u84 84) u96 96)⟩,⟨(R u1 Z1653 1),Z2471,Z3375,(R u1 Z1653 1)⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1733,(R u121 Z2525 121),Z3632⟩,⟨(R u70 Z668 70),(R u70 Z1944 70),Z2736,Z3866⟩,⟨Z1039,Z2192,Z2845,Z4132⟩,⟨Z1428,Z2371,(R Z3183 u58 58),Z1428⟩⟩,⟨⟨(R u90 (R u76 Z450 76) 90),Z1775,Z2580,Z3710⟩,⟨(R u71 Z726 71),(R u71 Z1994 71),Z2766,Z4079⟩,⟨(R u70 Z1089 70),(R u76 Z2253 76),Z2886,Z4153⟩,⟨(R Z1479 u125 125),Z2399,(R (R Z3258 u123 123) u125 125),(R Z1479 u125 125)⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z1828,(R Z2641 u123 123),Z3759⟩,⟨(R u65 Z832 65),Z2045,Z2793,(R (R Z4096 u32 32) u96 96)⟩,⟨(R u71 Z1144 71),Z2304,(R u57 Z2926 57),(R u71 Z1144 71)⟩,⟨Z1549,Z2430,Z3319,Z1549⟩⟩,⟨⟨Z618,Z1889,Z2674,Z3806⟩,⟨(R u27 Z916 27),(R Z2140 u58 58),Z2813,Z4114⟩,⟨(R u57 (R u27 Z1229 27) 57),Z2345,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R u57 (R u27 Z1229 27) 57)⟩,⟨(R u65 Z1679 65),Z2483,Z3384,(R u65 Z1679 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1701,(R u57 Z2493 57),Z3412⟩,⟨(R Z628 u69 69),Z1905,(R u124 Z2684 124),Z3827⟩,⟨(R u20 Z952 20),Z2156,Z2824,Z4119⟩,⟨(R u121 (R u90 Z1252 90) 121),Z2357,(R u57 Z3112 57),(R u121 (R u90 Z1252 90) 121)⟩⟩,⟨⟨(R u1 Z370 1),(R Z1744 u66 66),Z2537,Z3652⟩,⟨(R u70 Z679 70),Z1952,(R Z2748 u125 125),Z3876⟩,⟨(R Z1053 u69 69),Z2201,Z2853,Z4140⟩,⟨Z1456,Z2382,(R (R Z3206 u122 122) u125 125),Z1456⟩⟩,⟨⟨(R u90 (R u76 Z459 76) 90),Z1784,(R Z2592 u122 122),Z3719⟩,⟨Z739,(R u71 Z2003 71),Z2776,Z4084⟩,⟨(R u70 Z1100 70),(R u76 Z2262 76),Z2897,Z4160⟩,⟨(R (R Z1502 u26 26) u32 32),Z2411,(R u124 Z3291 124),(R (R Z1502 u26 26) u32 32)⟩⟩,⟨⟨(R (R u76 Z578 76) u92 92),Z1841,Z2647,Z3776⟩,⟨(R u20 Z849 20),(R Z2062 u72 72),Z2801,Z4102⟩,⟨(R u71 Z1155 71),(R (R Z2327 u105 105) u125 125),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u71 Z1155 71)⟩,⟨(R (R Z1581 u91 91) u96 96),(R Z2456 u64 64),Z3331,(R (R Z1581 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1716 u2 2),(R u57 Z2502 57),Z3443⟩,⟨(R u6 Z647 6),(R u6 Z1920 6),(R Z2696 u84 84),Z3833⟩,⟨Z1008,(R (R Z2166 u105 105) u122 122),Z2835,Z4124⟩,⟨(R u90 Z1312 90),Z2361,(R u57 Z3122 57),(R u90 Z1312 90)⟩⟩,⟨⟨(R u65 Z399 65),Z1752,(R Z2563 u58 58),Z3665⟩,⟨(R u7 Z704 7),(R u7 Z1968 7),Z2753,Z3881⟩,⟨(R u6 Z1067 6),(R (R Z2222 u105 105) u123 123),Z2857,Z4145⟩,⟨Z1465,Z2386,(R Z3232 u64 64),Z1465⟩⟩,⟨⟨Z474,(R Z1795 u67 67),Z2615,Z3735⟩,⟨Z792,Z2019,Z2784,Z4089⟩,⟨Z1110,(R u124 Z2266 124),Z2909,Z4167⟩,⟨Z1516,Z2419,(R u124 Z3301 124),Z1516⟩⟩,⟨⟨Z596,Z1869,Z2653,Z3786⟩,⟨(R u90 Z880 90),(R u57 Z2072 57),Z2805,Z4106⟩,⟨Z1167,Z2332,(R u57 Z3013 57),Z1167⟩,⟨(R Z1586 u91 91),(R Z2461 u64 64),Z3341,(R Z1586 u91 91)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1727,(R u121 Z2519 121),Z3591⟩,⟨(R u70 Z661 70),(R u70 Z1938 70),Z2722,Z3840⟩,⟨Z1034,Z2170,Z2840,Z4128⟩,⟨(R (R u90 Z1320 90) u122 122),Z2366,(R (R Z3179 u58 58) u64 64),(R (R u90 Z1320 90) u122 122)⟩⟩,⟨⟨(R Z417 u105 105),(R Z1768 u3 3),Z2571,Z3696⟩,⟨(R u71 Z720 71),(R u7 Z1978 7),Z2761,Z3885⟩,⟨(R u6 Z1076 6),Z2228,(R Z2881 u64 64),Z4149⟩,⟨(R Z1476 u125 125),Z2390,Z3246,(R Z1476 u125 125)⟩⟩,⟨⟨(R u76 Z504 76),Z1801,Z2621,Z3756⟩,⟨(R u65 Z824 65),Z2028,Z2788,(R (R Z4093 u32 32) u96 96)⟩,⟨(R u7 Z1127 7),Z2297,(R u57 Z2922 57),(R u7 Z1127 7)⟩,⟨(R Z1531 u96 96),Z2424,(R Z3314 u96 96),(R Z1531 u96 96)⟩⟩,⟨⟨Z612,Z1881,(R u20 Z2660 20),Z3801⟩,⟨(R u20 Z905 20),(R u57 Z2080 57),Z2810,Z4111⟩,⟨(R (R (R Z1214 u72 72) u84 84) u96 96),Z2341,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R (R (R Z1214 u72 72) u84 84) u96 96)⟩,⟨(R u65 Z1670 65),Z2477,Z3376,(R u65 Z1670 65)⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1736,(R u121 Z2528 121),Z3635⟩,⟨(R u70 Z673 70),(R u70 Z1947 70),Z2738,Z3868⟩,⟨Z1041,Z2193,Z2846,Z4134⟩,⟨Z1430,Z2372,(R (R Z3184 u58 58) u64 64),Z1430⟩⟩,⟨⟨(R u76 Z451 76),Z1777,Z2583,Z3712⟩,⟨(R u71 Z727 71),(R u71 Z1997 71),Z2767,Z4080⟩,⟨(R u70 Z1091 70),(R u124 Z2255 124),Z2887,Z4154⟩,⟨(R Z1480 u125 125),Z2401,(R (R Z3259 u123 123) u125 125),(R Z1480 u125 125)⟩⟩,⟨⟨(R (R u76 Z574 76) u92 92),Z1830,(R Z2642 u123 123),Z3760⟩,⟨(R u65 Z835 65),Z2048,Z2794,(R (R Z4097 u32 32) u96 96)⟩,⟨(R u71 Z1148 71),Z2306,(R u57 Z2927 57),(R u71 Z1148 71)⟩,⟨Z1550,Z2432,Z3320,Z1550⟩⟩,⟨⟨Z619,Z1892,(R u124 Z2675 124),Z3817⟩,⟨Z937,(R Z2141 u58 58),Z2814,Z4115⟩,⟨(R u57 (R u27 Z1232 27) 57),Z2346,(R u124 (R (R Z3104 u92 92) u122 122) 124),(R u57 (R u27 Z1232 27) 57)⟩,⟨(R u65 Z1682 65),Z2485,Z3385,(R u65 Z1682 65)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1705,(R u57 Z2496 57),Z3413⟩,⟨(R u6 Z635 6),(R u6 Z1912 6),Z2685,Z3828⟩,⟨(R u28 (R u20 Z953 20) 28),Z2158,Z2829,Z4121⟩,⟨(R u121 Z1260 121),Z2358,(R u57 Z3116 57),(R u121 Z1260 121)⟩⟩,⟨⟨(R u1 Z373 1),(R Z1745 u66 66),Z2541,Z3653⟩,⟨(R u7 Z688 7),(R u7 Z1962 7),(R Z2750 u125 125),Z3877⟩,⟨(R Z1055 u69 69),(R (R Z2217 u105 105) u123 123),Z2854,Z4141⟩,⟨Z1457,Z2383,(R (R Z3207 u122 122) u125 125),Z1457⟩⟩,⟨⟨(R u76 Z460 76),Z1786,Z2594,Z3721⟩,⟨(R (R (R Z760 u8 8) u12 12) u32 32),(R u71 Z2004 71),Z2780,Z4085⟩,⟨(R u70 Z1102 70),(R u124 Z2263 124),Z2903,Z4161⟩,⟨(R u90 Z1512 90),Z2412,Z3292,(R u90 Z1512 90)⟩⟩,⟨⟨(R (R u76 Z579 76) u92 92),Z1846,Z2648,Z3778⟩,⟨Z852,(R Z2063 u72 72),Z2802,Z4103⟩,⟨(R u71 Z1156 71),(R (R Z2328 u105 105) u125 125),(R u57 Z3010 57),(R u71 Z1156 71)⟩,⟨(R (R Z1582 u91 91) u96 96),(R Z2458 u64 64),Z3333,(R (R Z1582 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z1721,(R u57 Z2503 57),Z3472⟩,⟨(R u6 Z650 6),(R u6 Z1923 6),Z2700,Z3835⟩,⟨Z1013,(R (R Z2167 u105 105) u122 122),Z2836,Z4125⟩,⟨(R (R (R u90 Z1317 90) u92 92) u122 122),Z2362,(R u57 Z3123 57),(R (R (R u90 Z1317 90) u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z405 65),Z1754,(R Z2565 u58 58),Z3670⟩,⟨(R u7 Z706 7),(R u7 Z1971 7),Z2754,Z3882⟩,⟨(R u6 Z1069 6),Z2223,Z2858,Z4146⟩,⟨Z1466,Z2387,(R Z3233 u64 64),Z1466⟩⟩,⟨⟨(R u27 Z490 27),(R Z1797 u67 67),Z2616,Z3737⟩,⟨(R u1 Z798 1),Z2022,Z2785,(R (R Z4090 u32 32) u96 96)⟩,⟨(R u7 Z1116 7),(R u124 (R u76 Z2268 76) 124),Z2910,(R u7 Z1116 7)⟩,⟨Z1517,Z2420,(R u124 Z3302 124),Z1517⟩⟩,⟨⟨Z599,(R Z1874 u5 5),(R u20 Z2654 20),Z3787⟩,⟨(R u90 Z889 90),(R u57 Z2074 57),Z2806,Z4107⟩,⟨(R u20 Z1170 20),Z2333,(R u57 (R u27 Z3014 27) 57),(R u20 Z1170 20)⟩,⟨(R u1 Z1644 1),Z2464,Z3372,(R u1 Z1644 1)⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1730,(R u121 Z2522 121),Z3602⟩,⟨(R u70 Z664 70),(R u70 Z1940 70),Z2727,Z3854⟩,⟨Z1035,Z2179,Z2841,Z4130⟩,⟨(R (R (R u90 Z1321 90) u92 92) u122 122),Z2368,(R (R Z3180 u58 58) u64 64),(R (R (R u90 Z1321 90) u92 92) u122 122)⟩⟩,⟨⟨Z421,Z1773,Z2573,Z3707⟩,⟨(R u71 Z721 71),(R u71 Z1988 71),Z2764,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u6 Z1077 6),Z2234,(R Z2884 u64 64),Z4151⟩,⟨(R Z1477 u125 125),Z2392,Z3247,(R Z1477 u125 125)⟩⟩,⟨⟨(R u76 Z507 76),Z1811,Z2623,Z3757⟩,⟨(R u65 Z828 65),(R Z2033 u8 8),Z2791,(R (R Z4094 u32 32) u96 96)⟩,⟨(R u7 Z1129 7),Z2299,(R u57 Z2923 57),(R u7 Z1129 7)⟩,⟨Z1534,Z2425,Z3317,Z1534⟩⟩,⟨⟨Z613,Z1884,(R u20 Z2663 20),Z3803⟩,⟨(R u27 (R u20 Z907 20) 27),Z2117,Z2811,Z4112⟩,⟨(R (R (R Z1215 u72 72) u84 84) u96 96),Z2342,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),(R (R (R Z1215 u72 72) u84 84) u96 96)⟩,⟨(R u65 Z1673 65),Z2480,Z3380,(R u65 Z1673 65)⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z1741 u66 66),(R u121 Z2529 121),Z3641⟩,⟨(R u70 Z674 70),(R u70 Z1949 70),Z2739,Z3873⟩,⟨Z1045,Z2194,Z2847,Z4135⟩,⟨Z1450,Z2374,Z3198,Z1450⟩⟩,⟨⟨(R u90 Z453 90),Z1778,(R Z2588 u122 122),Z3713⟩,⟨(R u71 Z729 71),(R u71 Z1999 71),Z2768,Z4081⟩,⟨(R u70 Z1093 70),(R u124 Z2257 124),Z2890,Z4156⟩,⟨Z1481,Z2404,(R (R Z3260 u123 123) u125 125),Z1481⟩⟩,⟨⟨(R u76 Z575 76),Z1833,(R Z2644 u123 123),Z3762⟩,⟨(R u65 Z837 65),Z2051,Z2796,(R (R Z4098 u32 32) u96 96)⟩,⟨(R u71 Z1150 71),(R (R Z2323 u105 105) u125 125),(R u57 Z2928 57),(R u71 Z1150 71)⟩,⟨(R u27 Z1553 27),Z2433,Z3321,(R u27 Z1553 27)⟩⟩,⟨⟨Z622,Z1895,Z2676,Z3823⟩,⟨(R (R (R Z945 u67 67) u84 84) u91 91),(R Z2142 u58 58),Z2815,Z4116⟩,⟨(R u57 Z1235 57),Z2348,(R u57 Z3106 57),(R u57 Z1235 57)⟩,⟨(R Z1687 u105 105),Z2486,Z3386,(R Z1687 u105 105)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1707,(R u57 Z2497 57),Z3415⟩,⟨(R u6 Z638 6),(R u6 Z1915 6),(R u124 Z2687 124),Z3829⟩,⟨(R u28 (R u20 Z962 20) 28),Z2161,Z2833,Z4122⟩,⟨(R u121 Z1261 121),Z2359,(R u57 Z3117 57),(R u121 Z1261 121)⟩⟩,⟨⟨(R u1 Z376 1),Z1746,Z2547,Z3654⟩,⟨(R u7 Z691 7),(R u7 Z1965 7),(R Z2751 u125 125),Z3878⟩,⟨(R Z1056 u69 69),(R (R Z2219 u105 105) u123 123),Z2855,Z4142⟩,⟨Z1460,Z2384,(R (R Z3209 u122 122) u125 125),Z1460⟩⟩,⟨⟨(R u90 (R u76 Z463 76) 90),Z1789,Z2600,Z3722⟩,⟨(R u76 Z778 76),Z2005,Z2782,Z4086⟩,⟨(R u70 Z1103 70),(R u76 Z2264 76),Z2907,Z4163⟩,⟨(R u90 Z1513 90),Z2413,(R u124 Z3295 124),(R u90 Z1513 90)⟩⟩,⟨⟨Z580,Z1852,Z2650,Z3780⟩,⟨(R u20 Z858 20),(R u57 Z2067 57),Z2803,Z4104⟩,⟨Z1158,Z2329,(R u57 Z3011 57),Z1158⟩,⟨(R (R Z1583 u91 91) u96 96),(R Z2459 u64 64),Z3335,(R (R Z1583 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1722,(R u57 Z2506 57),Z3575⟩,⟨(R u6 Z651 6),(R u6 Z1924 6),Z2706,Z3837⟩,⟨Z1022,(R (R Z2168 u105 105) u122 122),Z2837,Z4126⟩,⟨(R (R (R u90 Z1318 90) u92 92) u122 122),Z2363,(R u57 Z3124 57),(R (R (R u90 Z1318 90) u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z408 65),Z1760,(R Z2567 u58 58),Z3689⟩,⟨(R u71 Z714 71),(R u7 Z1974 7),Z2755,Z3883⟩,⟨(R u6 Z1071 6),Z2224,Z2859,Z4147⟩,⟨Z1468,Z2388,(R Z3234 u64 64),Z1468⟩⟩,⟨⟨(R u27 Z493 27),(R Z1798 u67 67),Z2618,Z3739⟩,⟨(R u1 Z800 1),Z2023,Z2786,(R (R Z4091 u32 32) u96 96)⟩,⟨(R u7 Z1118 7),(R u124 (R u76 Z2269 76) 124),(R u57 Z2920 57),(R u7 Z1118 7)⟩,⟨(R u90 Z1525 90),Z2421,Z3304,(R u90 Z1525 90)⟩⟩,⟨⟨(R Z601 u5 5),(R Z1875 u5 5),(R u20 Z2657 20),Z3789⟩,⟨(R (R Z894 u66 66) u84 84),(R u57 Z2076 57),Z2807,Z4108⟩,⟨Z1193,Z2335,(R u57 (R u27 Z3015 27) 57),Z1193⟩,⟨(R u1 Z1647 1),Z2467,Z3373,(R u1 Z1647 1)⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1731,(R u121 Z2523 121),Z3613⟩,⟨(R u70 Z667 70),(R u70 Z1941 70),Z2729,Z3861⟩,⟨Z1037,Z2191,Z2843,Z4131⟩,⟨(R u27 Z1348 27),Z2369,(R (R Z3181 u58 58) u64 64),(R u27 Z1348 27)⟩⟩,⟨⟨(R (R (R Z442 u2 2) u12 12) u26 26),Z1774,Z2579,Z3708⟩,⟨(R u71 Z723 71),(R u71 Z1993 71),Z2765,Z4078⟩,⟨(R u70 Z1086 70),(R u124 Z2252 124),(R Z2885 u64 64),Z4152⟩,⟨(R Z1478 u125 125),Z2394,Z3257,(R Z1478 u125 125)⟩⟩,⟨⟨Z513,Z1820,Z2626,Z3758⟩,⟨(R u65 Z830 65),(R Z2034 u8 8),Z2792,(R (R Z4095 u32 32) u96 96)⟩,⟨(R u7 Z1130 7),Z2301,(R u57 Z2924 57),(R u7 Z1130 7)⟩,⟨(R u27 Z1547 27),Z2427,Z3318,(R u27 Z1547 27)⟩⟩,⟨⟨Z616,Z1886,(R u20 Z2666 20),Z3805⟩,⟨(R u27 Z913 27),(R Z2138 u58 58),Z2812,Z4113⟩,⟨Z1216,Z2343,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z1216⟩,⟨(R u65 Z1676 65),Z2482,Z3382,(R u65 Z1676 65)⟩⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z1742 u66 66),(R u121 Z2531 121),Z3644⟩,⟨(R u70 Z676 70),(R u70 Z1950 70),Z2745,Z3874⟩,⟨Z1048,Z2195,Z2849,Z4138⟩,⟨Z1451,Z2379,Z3200,Z1451⟩⟩,⟨⟨Z454,Z1780,(R Z2589 u122 122),Z3716⟩,⟨(R u71 Z730 71),(R u71 Z2000 71),Z2770,Z4082⟩,⟨(R u70 Z1095 70),(R u124 (R u76 Z2259 76) 124),Z2891,Z4157⟩,⟨Z1490,Z2409,(R Z3261 u125 125),Z1490⟩⟩,⟨⟨(R (R u76 Z576 76) u92 92),Z1837,(R Z2645 u123 123),Z3763⟩,⟨Z840,(R Z2059 u72 72),Z2797,(R (R Z4100 u32 32) u96 96)⟩,⟨(R u71 Z1152 71),(R (R Z2325 u105 105) u125 125),(R (R u57 Z2929 57) u58 58),(R u71 Z1152 71)⟩,⟨Z1575,Z2435,Z3327,Z1575⟩⟩,⟨⟨Z625,(R Z1900 u69 69),(R u124 Z2678 124),Z3824⟩,⟨(R (R (R Z948 u67 67) u84 84) u91 91),(R Z2143 u58 58),Z2817,Z4117⟩,⟨(R u121 (R u90 Z1249 90) 121),Z2353,(R u57 Z3110 57),(R u121 (R u90 Z1249 90) 121)⟩,⟨Z1693,Z2488,Z3388,Z1693⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1812694 ok1812694)
