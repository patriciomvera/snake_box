import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2223028 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 1639370194860736556) (lf 286725) (lf 286725)) (node (lf 24741763391523) (lf 3178833) (lf 24741763391523) (lf 24741763391523)) (lf 106115288703129) (lf 5436465225)) (node (node (lf 1712273) (lf 974931) (lf 1712273) (lf 1712273)) (node (lf 101716168335525) (lf 3187075) (lf 101716168335525) (lf 101716168335525)) (lf 9298023808194401632412) (lf 119311441764505)) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228259887) (lf 16912678936) (lf 4228259887) (lf 4228259887)) (lf 15235326147) (lf 140202699612319)) (node (node (lf 10537361557) (lf 3506473) (lf 10537361557) (lf 10537361557)) (node (lf 93091568025198314593337380) (lf 16644571200) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 58829979623499) (lf 108203214782563847118569510))) (node (node (node (lf 172037) (lf 139104127590605) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 3359067) (lf 99517413531813) (lf 99517413531813)) (lf 94902964506261946789871642) (lf 1744981)) (node (node (lf 1220629) (lf 8523800631) (lf 1220629) (lf 1220629)) (node (lf 58827026571307) (lf 15435874309) (lf 58827026571307) (lf 58827026571307)) (lf 69823216705567) (lf 122610379350219)) (node (node (lf 119307280507029) (lf 3195149) (lf 119307280507029) (lf 119307280507029)) (node (lf 16040583343) (lf 139649252048936) (lf 16040583343) (lf 16040583343)) (lf 117111747289283) (lf 1859683)) (node (node (lf 4228112407) (lf 3424565) (lf 4228112407) (lf 4228112407)) (node (lf 828761849185206420) (lf 126458065109076) (lf 828761849185206420) (lf 828761849185206420)) (lf 129207314768067) (lf 57731273498697))) (node (node (node (lf 79790579942186610048679940) (lf 140203907735783) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540137507) (lf 3457381) (lf 56628540137507) (lf 56628540137507)) (lf 855787295844221098) (lf 120960776315076)) (node (node (lf 99516339658901) (lf 16980484285) (lf 99516339658901) (lf 99516339658901)) (node (lf 129205167055019) (lf 15704342535) (lf 129205167055019) (lf 129205167055019)) (lf 9371810785588751548574) (lf 6241820701)) (node (node (lf 50031738724379) (lf 3162391) (lf 50031738724379) (lf 50031738724379)) (node (lf 8855301943827497320592) (lf 105565330604086) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 47834057990211) (lf 15504007331)) (node (node (lf 35736342749209) (lf 3473723) (lf 35736342749209) (lf 35736342749209)) (node (lf 105015642841239) (lf 128657491050586) (lf 105015642841239) (lf 105015642841239)) (lf 14027432139) (lf 9150666052579048063144))) (node (node (node (lf 9961593105864873607174) (lf 16175194349) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8486285992611741450374) (lf 3178861) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 106115557187757) (lf 122060287959190)) (node (node (lf 47832447049751) (lf 140203706269886) (lf 47832447049751) (lf 47832447049751)) (node (lf 7315365933) (lf 2064529) (lf 7315365933) (lf 7315365933)) (lf 12953575601) (lf 8523604059)) (node (node (lf 981871590655615122) (lf 3522845) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12148170915) (lf 119859250413626) (lf 12148170915) (lf 12148170915)) (lf 57729259987013) (lf 130307497681093)) (node (node (lf 3422871587) (lf 3227973) (lf 3422871587) (lf 3422871587)) (node (lf 35737953542169) (lf 16108044394) (lf 35737953542169) (lf 35737953542169)) (lf 5302214727) (lf 131407546245291)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507057873101) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 3375445) (lf 29140078370853) (lf 29140078370853)) (lf 136901614280857) (lf 114912791199888)) (node (node (lf 3422724115) (lf 1007667) (lf 3422724115) (lf 3422724115)) (node (lf 128104447402121) (lf 3383707) (lf 128104447402121) (lf 128104447402121)) (lf 35738356244527) (lf 119311374647448)) (node (node (lf 1253401) (lf 3326211) (lf 1253401) (lf 1253401)) (node (lf 4228243495) (lf 102265856147496) (lf 4228243495) (lf 4228243495)) (lf 1017924579749298371) (lf 1144036915530088606)) (node (node (lf 12684894365) (lf 3244331) (lf 12684894365) (lf 12684894365)) (node (lf 93091568025198314593222676) (lf 14362001480) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 12175256455500821782594) (lf 131407277777095))) (node (node (node (lf 1220741) (lf 9298240007367613317292) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 3539291) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 94905178115550791936065562) (lf 46734814781461)) (node (node (lf 29139004497941) (lf 16712016089) (lf 29139004497941) (lf 29139004497941)) (node (lf 58827026554915) (lf 2031621) (lf 58827026554915) (lf 58827026554915)) (lf 106115691405471) (lf 122060556427466)) (node (node (lf 119307280490633) (lf 3326221) (lf 119307280490633) (lf 119307280490633)) (node (lf 35737416622121) (lf 12080185396) (lf 35737416622121) (lf 35737416622121)) (lf 954875284410613892) (lf 6778806307)) (node (node (lf 10805829787) (lf 3359031) (lf 10805829787) (lf 10805829787)) (node (lf 31339772698647) (lf 16913170516) (lf 31339772698647) (lf 31339772698647)) (lf 1679437) (lf 1621353597059530792))) (node (node (node (lf 756683911430455428) (lf 140203773485287) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 88859811120685952352403462) (lf 3408231) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 855786745484361882) (lf 990910679573102740)) (node (node (lf 6641530511650192507012) (lf 69826975227999) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1053944579064430763) (lf 2031751) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1581121) (lf 121510733455517)) (node (node (lf 10404368998033204142098) (lf 3375385) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3691421747) (lf 119858981978166) (lf 3691421747) (lf 3691421747)) (lf 98531217785703672605851654) (lf 1876069)) (node (node (lf 4362346525) (lf 3277117) (lf 4362346525) (lf 4362346525)) (node (lf 855785096552530070) (lf 139652607492186) (lf 855785096552530070) (lf 855785096552530070)) (lf 14027432133) (lf 1117024664621449384))) (node (node (node (lf 1695879) (lf 16175177961) (lf 1695879) (lf 1695879)) (node (lf 26940786663461) (lf 3342701) (lf 26940786663461) (lf 26940786663461)) (lf 103916399665309) (lf 1777753)) (node (node (lf 84023517546408279781031942) (lf 17114800369) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12684992683) (lf 100065759117336) (lf 12684992683) (lf 12684992683)) (lf 12953559201) (lf 6376054815)) (node (node (lf 1286173) (lf 3424547) (lf 1286173) (lf 1286173)) (node (lf 12282388627) (lf 16107651130) (lf 12282388627) (lf 12282388627)) (lf 44535120453641) (lf 128108474179749)) (node (node (lf 87650737709102135901454371) (lf 3342663) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 11511056563710617518104) (lf 2031856) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 100949364644900102929465414) (lf 131407411962059)))) (node (node (node (node (lf 1204359) (lf 130307900350637) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 3490133) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 7084382990303170461848) (lf 6107603027)) (node (node (lf 3422773267) (lf 111830139851395718072385586) (lf 3422773267) (lf 3422773267)) (node (lf 6789194545579406164104) (lf 3506559) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356211743) (lf 52233044189259)) (node (node (lf 48932092846103) (lf 3482023) (lf 48932092846103) (lf 48932092846103)) (node (lf 11879702695) (lf 117659019165736) (lf 11879702695) (lf 11879702695)) (lf 46734412128323) (lf 6376103969)) (node (node (lf 14832607389) (lf 3522861) (lf 14832607389) (lf 14832607389)) (node (lf 103915996995733) (lf 15704342600) (lf 103915996995733) (lf 103915996995733)) (lf 120410416455883) (lf 127008828350631))) (node (node (node (lf 188423) (lf 69826438324303) (lf 188423) (lf 188423)) (node (lf 8412526040113757855876) (lf 3375457) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 105016045559963) (lf 102762974726248130400632852)) (node (node (lf 83417800140907063963435012) (lf 136904768684216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 10994736874783114616866) (lf 17046741118) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 105015911309487) (lf 122060489179290)) (node (node (lf 7969822190145161576596) (lf 3260687) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106114751783085) (lf 125356405981236) (lf 106114751783085) (lf 106114751783085)) (lf 1026937276964839556) (lf 7181459523)) (node (node (lf 10671579287) (lf 3506487) (lf 10671579287) (lf 10671579287)) (node (lf 93696104703966975552176150) (lf 126458199326806) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 7315497035) (lf 136905372803303))) (node (node (node (lf 1417361) (lf 140203773485231) (lf 1417361) (lf 1417361)) (node (lf 100617059377319) (lf 3539303) (lf 100617059377319) (lf 100617059377319)) (lf 35738222026781) (lf 103367511405016791359471638)) (node (node (lf 7822230220957885309060) (lf 14093884496544902529086) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3288703019) (lf 12885426193) (lf 3288703019) (lf 3288703019)) (lf 96716463925156082222497824) (lf 139103053717661)) (node (node (lf 102814874558611) (lf 3490073) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959873587) (lf 16107618358) (lf 3959873587) (lf 3959873587)) (lf 127008023044291) (lf 107598678076773038304280612)) (node (node (lf 725166411895472272) (lf 3440961) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1515577) (lf 16644866148) (lf 1515577) (lf 1515577)) (lf 15906480325) (lf 61030211084331))) (node (node (node (lf 927837191354318982) (lf 8892402629997261095088) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 57727649128485) (lf 3359091) (lf 57727649128485) (lf 57727649128485)) (lf 106115557138605) (lf 5973401673)) (node (node (lf 100615985504407) (lf 16980517057) (lf 100615985504407) (lf 100615985504407)) (node (lf 15906250925) (lf 116558433779736) (lf 15906250925) (lf 15906250925)) (lf 5033730115) (lf 69825364451407)) (node (node (lf 6241361947) (lf 3227941) (lf 6241361947) (lf 6241361947)) (node (lf 1482805) (lf 12885491776) (lf 1482805) (lf 1482805)) (lf 57730333810761) (lf 1044961022799544484)) (node (node (lf 15235063971) (lf 3490121) (lf 15235063971) (lf 15235063971)) (node (lf 136901614297269) (lf 17047683198) (lf 136901614297269) (lf 136901614297269)) (lf 13893198023) (lf 1071986469458690250)))) (node (node (node (node (lf 1597587) (lf 132507057823949) (lf 1597587) (lf 1597587)) (node (lf 125905424130211) (lf 3424599) (lf 125905424130211) (lf 125905424130211)) (lf 1531963) (lf 5839151171)) (node (node (lf 10403111059) (lf 7852564533) (lf 10403111059) (lf 10403111059)) (node (lf 8560118009301034123400) (lf 14228168788) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 34638576148527) (lf 104576584825608357357961290)) (node (node (lf 84628054252196339615170568) (lf 3178761) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12819226795) (lf 128654135607336) (lf 12819226795) (lf 12819226795)) (lf 55531042054213) (lf 1585318752055656480)) (node (node (lf 2214846487) (lf 3227955) (lf 2214846487) (lf 2214846487)) (node (lf 101716973625493) (lf 17046683720) (lf 101716973625493) (lf 101716973625493)) (lf 129207314784459) (lf 1044962122311188646))) (node (node (node (lf 1237127) (lf 13503516619794991923246) (lf 1237127) (lf 1237127)) (node (lf 30239724216359) (lf 3514795) (lf 30239724216359) (lf 30239724216359)) (lf 105015911276715) (lf 121510599237829)) (node (node (lf 117108257235091) (lf 8255266907) (lf 117108257235091) (lf 117108257235091)) (node (lf 129204227498147) (lf 14362001415) (lf 129204227498147) (lf 129204227498147)) (lf 140200551866527) (lf 6241869853)) (node (node (lf 1269787) (lf 3195157) (lf 1269787) (lf 1269787)) (node (lf 132504104607917) (lf 16644472884) (lf 132504104607917) (lf 132504104607917)) (lf 56629748359235) (lf 15369789635)) (node (node (lf 14966579351) (lf 3326265) (lf 14966579351) (lf 14966579351)) (node (lf 105015777091751) (lf 16913186902) (lf 105015777091751) (lf 105015777091751)) (lf 6241755205) (lf 132506789388457))) (node (node (node (lf 918828892453732484) (lf 8855513644349823500462) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 127005338427555) (lf 3391851) (lf 127005338427555) (lf 127005338427555)) (lf 35738221977629) (lf 122610110881943)) (node (node (lf 30238650343447) (lf 115457101795695841518534718) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094042157) (lf 1966225) (lf 4094042157) (lf 4094042157)) (lf 11806208975238511067168) (lf 1135028616763637916)) (node (node (lf 120407194820755) (lf 3244315) (lf 120407194820755) (lf 120407194820755)) (node (lf 3959840787) (lf 105565599039546) (lf 3959840787) (lf 3959840787)) (lf 1035945575395639430) (lf 107598678076773038304034852)) (node (node (lf 1335331) (lf 3547567) (lf 1335331) (lf 1335331)) (node (lf 35737953558569) (lf 16108011622) (lf 35737953558569) (lf 35737953558569)) (lf 5436465227) (lf 109412288176133265261609002))) (node (node (node (lf 663569) (lf 958547) (lf 663569) (lf 663569)) (node (lf 89464347826474012186542088) (lf 3506547) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 139101174472861) (lf 5973385241)) (node (node (lf 118208171532435) (lf 139654621692096) (lf 118208171532435) (lf 118208171532435)) (node (lf 8707709976289488486564) (lf 126454038577176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6644392003) (lf 122610245099727)) (node (node (lf 6241361941) (lf 3375401) (lf 6241361941) (lf 6241361941)) (node (lf 33538661834773) (lf 125357211287616) (lf 33538661834773) (lf 33538661834773)) (lf 99135754527523827993837576) (lf 61029808136231)) (node (node (lf 12013887651) (lf 3260747) (lf 12013887651) (lf 12013887651)) (lf 101717107875993) (lf 16040714439) (lf 1071985919098699946))))) (node (node (node (node (node (lf 286739) (lf 1639370194458083372) (lf 286739) (lf 286739)) (node (lf 29139809902627) (lf 3211601) (lf 29139809902627) (lf 29139809902627)) (lf 136902151184565) (lf 5436448841)) (node (node (lf 1204243) (lf 974899) (lf 1204243) (lf 1204243)) (node (lf 128104447402149) (lf 3219847) (lf 128104447402149) (lf 128104447402149)) (lf 9298023808193998979228) (lf 136903762043033)) (node (node (lf 7896026202252887867526) (lf 3227907) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7449485359) (lf 139648178307096) (lf 7449485359) (lf 7449485359)) (lf 13624729795) (lf 140202699579599)) (node (node (lf 12684861595) (lf 3522857) (lf 12684861595) (lf 12684861595)) (node (lf 93091568025198314593337364) (lf 16913006656) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 58829174300739) (lf 108203214782563297027211302))) (node (node (node (lf 303109) (lf 139104127590573) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 3391835) (lf 125905692598437) (lf 125905692598437)) (lf 94905178124558541550665770) (lf 48933972369429)) (node (node (lf 29138736029715) (lf 7986798679) (lf 29138736029715) (lf 29138736029715)) (node (lf 32438613270563) (lf 15704342533) (lf 32438613270563) (lf 32438613270563)) (lf 69823216672799) (lf 122610379350171)) (node (node (lf 101715094462601) (lf 3244301) (lf 101715094462601) (lf 101715094462601)) (node (lf 8781505959783715651750) (lf 100067638165556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125907840311491) (lf 6913040483)) (node (node (lf 6375596055) (lf 3473717) (lf 6375596055) (lf 6375596055)) (node (lf 846776247694688404) (lf 128657088397396) (lf 846776247694688404) (lf 846776247694688404)) (lf 981897982156300482) (lf 57731273498665))) (node (node (node (lf 79791760533807327459983364) (lf 132507192058063) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540203047) (lf 3506533) (lf 56628540203047) (lf 56628540203047)) (lf 855787295844221082) (lf 120960776315028)) (node (node (lf 117108525703317) (lf 16980353213) (lf 117108525703317) (lf 117108525703317)) (node (lf 129205167022243) (lf 1966087) (lf 129205167022243) (lf 129205167022243)) (lf 9371810785588751483038) (lf 12839352759550854397980)) (node (node (lf 50031738740763) (lf 3211543) (lf 50031738740763) (lf 50031738740763)) (node (lf 8855301943827497287824) (lf 12214403126) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 56630687883331) (lf 15772442819)) (node (node (lf 2214846489) (lf 3506491) (lf 2214846489) (lf 2214846489)) (node (lf 100617327796375) (lf 16107913306) (lf 100617327796375) (lf 100617327796375)) (lf 13758980293) (lf 1080992019110461608))) (node (node (node (lf 1302673) (lf 16175194345) (lf 1302673) (lf 1302673)) (node (lf 8486322024707362447494) (lf 3195245) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 106115557187741) (lf 118761685827734)) (node (node (lf 84022336846697872777953286) (lf 17114833145) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 90673421238059478307651620) (lf 17046683665) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12953575585) (lf 6376087583)) (node (node (lf 981886983952629915) (lf 3522847) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12148170899) (lf 125356808634426) (lf 12148170899) (lf 12148170899)) (lf 40136939708425) (lf 130307497681061)) (node (node (lf 6644097059) (lf 3162439) (lf 6644097059) (lf 6644097059)) (node (lf 31339638497305) (lf 16644915306) (lf 31339638497305) (lf 31339638497305)) (lf 7449731147) (lf 130307900334283)))) (node (node (node (node (lf 1204357) (lf 132507057873069) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 3391829) (lf 55528357437477) (lf 55528357437477)) (lf 136902151184553) (lf 131955422773392)) (node (node (lf 5570207763) (lf 811091) (lf 5570207763) (lf 5570207763)) (node (lf 128104984289445) (lf 3408255) (lf 128104984289445) (lf 128104984289445)) (lf 35738356244511) (lf 136354006220952)) (node (node (lf 18143619768341) (lf 3350935) (lf 18143619768341) (lf 18143619768341)) (node (lf 7449468967) (lf 105564391079976) (lf 7449468967) (lf 7449468967)) (lf 1613893) (lf 1144036915530023070)) (node (node (lf 14832378013) (lf 3260715) (lf 14832378013) (lf 14832378013)) (node (lf 101716973740197) (lf 14630469704) (lf 101716973740197) (lf 101716973740197)) (lf 12175328513094859710530) (lf 131407277777063))) (node (node (node (lf 1351813) (lf 1957999) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 3178845) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 94905178124557991190806554) (lf 51132995510293)) (node (node (lf 46731190542357) (lf 16712016057) (lf 46731190542357) (lf 46731190542357)) (node (lf 58827831894059) (lf 2031749) (lf 58827831894059) (lf 58827831894059)) (lf 140200686117051) (lf 122060556427418)) (node (node (lf 119309428007061) (lf 3162383) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737416605737) (lf 116560312827956) (lf 35737416605737) (lf 35737416605737)) (lf 1026932878448541828) (lf 7181492323)) (node (node (lf 10805829783) (lf 3408183) (lf 10805829783) (lf 10805829783)) (node (lf 34638307581975) (lf 139652204838996) (lf 34638307581975) (lf 34638307581975)) (lf 5436448843) (lf 132506789404901))) (node (node (node (lf 630813) (lf 131407411994831) (lf 630813) (lf 630813)) (node (lf 96218610196643) (lf 3424615) (lf 96218610196643) (lf 96218610196643)) (lf 1548349) (lf 1761367)) (node (node (lf 7822122132367603810436) (lf 69826975096895) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1053944578930204834) (lf 2064391) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 35738356260913) (lf 139103053766861)) (node (node (lf 10404369013426501148690) (lf 3408153) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 3959857203) (lf 125356540198966) (lf 3959857203) (lf 3959857203)) (lf 98531217821735768159698950) (lf 59930430971941)) (node (node (lf 4362346521) (lf 3350935) (lf 4362346521) (lf 4362346521)) (node (lf 828762948696850582) (lf 126459138850916) (lf 828762948696850582) (lf 828762948696850582)) (lf 14832771277) (lf 1925227))) (node (node (node (lf 1433759) (lf 16175177905) (lf 1433759) (lf 1433759)) (node (lf 26940786663433) (lf 3285391) (lf 26940786663433) (lf 26940786663433)) (lf 139100906021045) (lf 5973401685)) (node (node (lf 87421443301523) (lf 17114800321) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906218155) (lf 102264782405656) (lf 15906218155) (lf 15906218155)) (lf 7121298999747529801888) (lf 8523604047)) (node (node (lf 2214830107) (lf 3457315) (lf 2214830107) (lf 2214830107)) (node (lf 12550824099) (lf 16644522042) (lf 12550824099) (lf 12550824099)) (lf 48933703852101) (lf 130307497435301)) (node (node (lf 11208532131) (lf 3375433) (lf 11208532131) (lf 11208532131)) (node (lf 106115288719541) (lf 2064624) (lf 106115288719541) (lf 106115288719541)) (lf 14027448523) (lf 131407411962027)))) (node (node (node (node (lf 1335431) (lf 139104127639757) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 3539285) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9150449853405433594024) (lf 5704933443)) (node (node (lf 10134659219) (lf 1859763) (lf 10134659219) (lf 10134659219)) (node (lf 8560118009301034123428) (lf 3539327) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 69823350956087) (lf 51133398278219)) (node (node (lf 84626873552489231146975240) (lf 3514795) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12819243183) (lf 119858042454056) (lf 12819243183) (lf 12819243183)) (lf 55531042021443) (lf 6376005665)) (node (node (lf 8117414157133615939732) (lf 3178801) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 99517816152213) (lf 1966152) (lf 99517816152213) (lf 99517816152213)) (lf 129206509478091) (lf 131407143297191))) (node (node (node (lf 319495) (lf 69826438324271) (lf 319495) (lf 319495)) (node (lf 1368103) (lf 3408225) (lf 1368103) (lf 1368103)) (lf 103916399648939) (lf 102762974708232082422267924)) (node (node (lf 83418980732527781374738436) (lf 8523833451) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 102816082665643) (lf 12214255623) (lf 102816082665643) (lf 102816082665643)) (lf 105015911309471) (lf 1810525)) (node (node (lf 7969822186296669536392) (lf 3293455) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132503030849705) (lf 126455917625396) (lf 132503030849705) (lf 132503030849705)) (lf 1630279) (lf 7181459491)) (node (node (lf 12819095707) (lf 3522871) (lf 12819095707) (lf 12819095707)) (node (lf 93696104730989123407757334) (lf 128657222615126) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 5436448837) (lf 132506789404841))) (node (node (node (lf 1417373) (lf 140203773452463) (lf 1417373) (lf 1417373)) (node (lf 127005338443943) (lf 3211625) (lf 127005338443943) (lf 127005338443943)) (lf 33539064504365) (lf 103367511432038939215052822)) (node (node (lf 1237015) (lf 14093884496544902398014) (lf 1237015) (lf 1237015)) (node (lf 3020251173) (lf 12886089792) (lf 3020251173) (lf 3020251173)) (lf 11806208975238779568176) (lf 1135028616763703500)) (node (node (lf 120407060603027) (lf 3522841) (lf 120407060603027) (lf 120407060603027)) (node (lf 3691405347) (lf 16644489270) (lf 3691405347) (lf 3691405347)) (lf 127008023109831) (lf 107598382910851810972958756)) (node (node (lf 864779649745649808) (lf 3473729) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 35737953558581) (lf 16913301604) (lf 35737953558581) (lf 35737953558581)) (lf 15906611405) (lf 59930565173323))) (node (node (node (lf 139273) (lf 974965) (lf 139273) (lf 139273)) (node (lf 57727112224777) (lf 3391859) (lf 57727112224777) (lf 57727112224777)) (lf 106115557138589) (lf 5973401625)) (node (node (lf 118208171548823) (lf 16712081601) (lf 118208171548823) (lf 118208171548823)) (node (lf 12684992677) (lf 117657945423896) (lf 12684992677) (lf 12684992677)) (lf 6644342851) (lf 69825364451359)) (node (node (lf 2214830101) (lf 3211559) (lf 2214830101) (lf 2214830101)) (node (lf 31339638579237) (lf 116561118134336) (lf 31339638579237) (lf 31339638579237)) (lf 57729796874249) (lf 1062975421309026468)) (node (node (lf 11476983971) (lf 3162443) (lf 11476983971) (lf 11476983971)) (node (lf 106115288719529) (lf 17047715966) (lf 106115288719529) (lf 106115288719529)) (lf 14966972619) (lf 1071986469458690218)))) (node (node (node (node (lf 1597603) (lf 132507057823917) (lf 1597603) (lf 1597603)) (node (lf 99517413499043) (lf 3473751) (lf 99517413499043) (lf 99517413499043)) (lf 33539064487979) (lf 5839151123)) (node (node (lf 12013723795) (lf 7852433461) (lf 12013723795) (lf 12013723795)) (node (lf 8560118009301034107016) (lf 14362001413) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 34638576148511) (lf 104576584825608357357961242)) (node (node (lf 84628054252200188107210760) (lf 3211529) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16040452267) (lf 16107503656) (lf 16040452267) (lf 16040452267)) (lf 55531042086981) (lf 1585318752055590944)) (node (node (lf 2080595991) (lf 3277107) (lf 2080595991) (lf 2080595991)) (node (lf 103915996881045) (lf 117661971955796) (lf 103915996881045) (lf 103915996881045)) (lf 120410416439491) (lf 1071984270166769830))) (node (node (node (lf 1368199) (lf 132507192090855) (lf 1368199) (lf 1368199)) (node (lf 56628003282983) (lf 3375461) (lf 56628003282983) (lf 56628003282983)) (lf 105015911276699) (lf 121510599237781)) (node (node (lf 99516339626131) (lf 8255266875) (lf 99516339626131) (lf 99516339626131)) (node (lf 129205167038635) (lf 14362402902) (lf 129205167038635) (lf 129205167038635)) (lf 140200551833775) (lf 51133398294605)) (node (node (lf 32437673631771) (lf 3227925) (lf 32437673631771) (lf 32437673631771)) (node (lf 132504104607913) (lf 16912908340) (lf 132504104607913) (lf 132504104607913)) (lf 47834058006599) (lf 15369789603)) (node (node (lf 14966841503) (lf 3359035) (lf 14966841503) (lf 14966841503)) (node (lf 105015777091735) (lf 139652339056726) (lf 105015777091735) (lf 105015777091735)) (lf 7315497029) (lf 136904835899561))) (node (node (node (lf 385055) (lf 9372026984762365821102) (lf 385055) (lf 385055)) (node (lf 127005875298467) (lf 3441003) (lf 127005875298467) (lf 127005875298467)) (lf 11658630518499585654812) (lf 119311441649815)) (node (node (lf 47830836387863) (lf 17114718431) (lf 47830836387863) (lf 47830836387863)) (node (lf 7315267629) (lf 2031633) (lf 7315267629) (lf 7315267629)) (lf 11806208974138999439392) (lf 1135028616360984732)) (node (node (lf 120409073901723) (lf 3277083) (lf 120409073901723) (lf 120409073901723)) (node (lf 92484965266054652776169490) (lf 12482838586) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1035945575865442438) (lf 130307766132963)) (node (node (lf 2617548835) (lf 3424579) (lf 2617548835) (lf 2617548835)) (node (lf 35737953558553) (lf 16644882534) (lf 35737953558553) (lf 35737953558553)) (lf 5436465223) (lf 109412288167125515646877738))) (node (node (node (lf 1187977) (lf 958515) (lf 1187977) (lf 1187977)) (node (lf 89464347826477860678582280) (lf 3539315) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 139100905971885) (lf 48933972287513)) (node (node (lf 118209782145171) (lf 3162371) (lf 118209782145171) (lf 118209782145171)) (node (lf 1433647) (lf 128653061865496) (lf 1433647) (lf 1433647)) (lf 97322144410151951708749891) (lf 140202699612375)) (node (node (lf 6241624093) (lf 3408169) (lf 6241624093) (lf 6241624093)) (node (lf 29140480991253) (lf 126456722931776) (lf 29140480991253) (lf 29140480991253)) (lf 99135754527527676485877768) (lf 108203214782563847118798918)) (node (node (lf 15235113123) (lf 3342667) (lf 15235113123) (lf 15235113123)) (lf 136901614297257) (lf 16040845519) (lf 1941613))))) (node (node (node (node (node (lf 548883) (lf 132507057873125) (lf 548883) (lf 548883)) (node (lf 55528088969251) (lf 3293521) (lf 55528088969251) (lf 55528088969251)) (lf 101716973658265) (lf 12396576851988690042896)) (node (node (lf 1543675923) (lf 1007715) (lf 1543675923) (lf 1543675923)) (node (lf 101716705222823) (lf 3416479) (lf 101716705222823) (lf 101716705222823)) (lf 1564735) (lf 136903762026649)) (node (node (lf 7896026205551489900678) (lf 3260675) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3154468903) (lf 98967321215016) (lf 3154468903) (lf 3154468903)) (lf 15235342531) (lf 140202699579551)) (node (node (lf 14832345243) (lf 3162411) (lf 14832345243) (lf 14832345243)) (node (lf 93091568007182266614972436) (lf 139650862661696) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 58829979639883) (lf 128108608643271))) (node (node (node (lf 565253) (lf 8855504637150434525356) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 3440987) (lf 125906229469349) (lf 125906229469349)) (lf 94905178124558541550665754) (lf 51132995625029)) (node (node (lf 46730922074131) (lf 7986798647) (lf 46730922074131) (lf 46730922074131)) (node (lf 58826892337187) (lf 1966085) (lf 58826892337187) (lf 58826892337187)) (lf 106115691405495) (lf 121510733373595)) (node (node (lf 119307280507017) (lf 3260685) (lf 119307280507017) (lf 119307280507017)) (node (lf 1450033) (lf 102266661453876) (lf 1450033) (lf 1450033)) (lf 125908377182403) (lf 7181475939)) (node (node (lf 6375858207) (lf 3506485) (lf 6375858207) (lf 6375858207)) (node (lf 846777897163456660) (lf 16107864148) (lf 846777897163456660) (lf 846777897163456660)) (lf 1053955576194228418) (lf 57731273269289))) (node (node (node (lf 79791760605864921497911300) (lf 132507192058031) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88858040197222780681601030) (lf 3539301) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 855787295844155546) (lf 118761551593620)) (node (node (lf 117110136316053) (lf 139104060407996) (lf 117110136316053) (lf 117110136316053)) (node (lf 837765199746654370) (lf 1966215) (lf 837765199746654370) (lf 837765199746654370)) (lf 9371810785588483047582) (lf 121510733455565)) (node (node (lf 50031738707987) (lf 3227927) (lf 50031738707987) (lf 50031738707987)) (node (lf 8855301943827363070096) (lf 116560447045686) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 56630687948871) (lf 15772442787)) (node (node (lf 4362346527) (lf 3522875) (lf 4362346527) (lf 4362346527)) (node (lf 105015642742935) (lf 16644784218) (lf 105015642742935) (lf 105015642742935)) (lf 14832738507) (lf 1117020816129425576))) (node (node (node (lf 1302663) (lf 132507192074417) (lf 1302663) (lf 1302663)) (node (lf 8486322024707295297670) (lf 3244397) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 139101174472891) (lf 999917878962077846)) (node (node (lf 84023517438318590189256710) (lf 17114833137) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879686315) (lf 92369177608216) (lf 11879686315) (lf 11879686315)) (lf 12953559225) (lf 6376054863)) (node (node (lf 981886983818403986) (lf 3211553) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12550856883) (lf 126456320278586) (lf 12550856883) (lf 12550856883)) (lf 48933703852103) (lf 125909316706469)) (node (node (lf 3422904355) (lf 3211591) (lf 3422904355) (lf 3422904355)) (node (lf 35737953443865) (lf 16913350762) (lf 35737953443865) (lf 35737953443865)) (lf 7449731143) (lf 130307900334251)))) (node (node (node (node (lf 1335429) (lf 139104127639781) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 3424597) (lf 55528894308389) (lf 55528894308389)) (lf 136902151184537) (lf 131955422757008)) (node (node (lf 1812127763) (lf 811059) (lf 1812127763) (lf 1812127763)) (node (lf 128104447385737) (lf 3441023) (lf 128104447385737) (lf 128104447385737)) (lf 69823350956091) (lf 136354006204568)) (node (node (lf 13745439023113) (lf 3416479) (lf 13745439023113) (lf 13745439023113)) (node (lf 7449600047) (lf 11274879016) (lf 7449600047) (lf 7449600047)) (lf 46734143692867) (lf 1144036915261587614)) (node (node (lf 12684861589) (lf 3309867) (lf 12684861589) (lf 12684861589)) (node (lf 101716973740181) (lf 15301640264) (lf 101716973740181) (lf 101716973740181)) (lf 12175328519692063694914) (lf 128108608413863))) (node (node (node (lf 1613957) (lf 69826438324327) (lf 1613957) (lf 1613957)) (node (lf 8412526037914533249156) (lf 3277149) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 105016045559987) (lf 102762974726248130400632900)) (node (node (lf 46732801155093) (lf 16711884985) (lf 46732801155093) (lf 46732801155093)) (node (lf 58827831861283) (lf 2064389) (lf 58827831861283) (lf 58827831861283)) (lf 106115691372719) (lf 999920078253801626)) (node (node (lf 6789122479188201341064) (lf 3211535) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11215841098488869093392) (lf 117659824472116) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1026937276495052932) (lf 6913024067)) (node (node (lf 12819112095) (lf 3424567) (lf 12819112095) (lf 12819112095)) (node (lf 93696104730989123407855654) (lf 119861129461846) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 5167996997) (lf 136904835916005))) (node (node (node (lf 630829) (lf 131407411994799) (lf 630829) (lf 630829)) (node (lf 100616656707747) (lf 3457383) (lf 100616656707747) (lf 100616656707747)) (lf 35738222026805) (lf 103367511432038939215151174)) (node (node (lf 7822230218758660702340) (lf 69826438225983) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1053944579064422562) (lf 2064519) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 35738356228129) (lf 139103053766813)) (node (node (lf 102815008792731) (lf 3424537) (lf 102815008792731) (lf 102815008792731)) (node (lf 3557187619) (lf 126456051843126) (lf 3557187619) (lf 3557187619)) (lf 118211393151171) (lf 59930162274341)) (node (node (lf 87045020344130017658339344) (lf 3375425) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 855785096552431766) (lf 128658162139236) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906513101) (lf 61030211084387))) (node (node (node (lf 1695903) (lf 16175145169) (lf 1695903) (lf 1695903)) (node (lf 57727649128487) (lf 3309935) (lf 57727649128487) (lf 57727649128487)) (lf 139100906021037) (lf 48934106603593)) (node (node (lf 100615582834835) (lf 16980582641) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879686309) (lf 105563317338136) (lf 11879686309) (lf 11879686309)) (lf 1597507) (lf 8523603999)) (node (node (lf 1946378261) (lf 3522851) (lf 1946378261) (lf 1946378261)) (node (lf 12550824083) (lf 16912957498) (lf 12550824083) (lf 12550824083)) (lf 57729796874309) (lf 1062977070778040516)) (node (node (lf 11476967587) (lf 3424585) (lf 11476967587) (lf 11476967587)) (node (lf 101717107974313) (lf 17047617662) (lf 101717107974313) (lf 101717107974313)) (lf 14027448519) (lf 131407411765419)))) (node (node (node (node (lf 1597575) (lf 139104127639725) (lf 1597575) (lf 1597575)) (node (lf 95119098552483) (lf 3359063) (lf 95119098552483) (lf 95119098552483)) (lf 9150449853405433495704) (lf 5704933395)) (node (node (lf 10403094675) (lf 1851570) (lf 10403094675) (lf 10403094675)) (node (lf 8560081976655523119240) (lf 12885426181) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 69823350956079) (lf 51133398212635)) (node (node (lf 84628054144109948558278664) (lf 3547567) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 16040468655) (lf 125355600674856) (lf 16040468655) (lf 16040468655)) (lf 46734412161093) (lf 6241787937)) (node (node (lf 1302559) (lf 3211569) (lf 1302559) (lf 1302559)) (node (lf 103916265447589) (lf 2031688) (lf 103916265447589) (lf 103916265447589)) (lf 120410282221763) (lf 1071984270166999238))) (node (node (node (lf 581639) (lf 69826438291535) (lf 581639) (lf 581639)) (node (lf 30239321546787) (lf 3440993) (lf 30239321546787) (lf 30239321546787)) (lf 103916399648923) (lf 102762974726246480931749908)) (node (node (lf 83418980840616371454885892) (lf 8523833435) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 129204361732267) (lf 12885426183) (lf 129204361732267) (lf 129204361732267)) (lf 140200551866551) (lf 6241869909)) (node (node (lf 7969822190145161576584) (lf 3326223) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106114751766697) (lf 128654940913716) (lf 106114751766697) (lf 106114751766697)) (lf 43435608825923) (lf 15504023779)) (node (node (lf 14966579355) (lf 3178809) (lf 14966579355) (lf 14966579355)) (node (lf 93696104730988573316399126) (lf 16107880534) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6241787981) (lf 136904835915945))) (node (node (node (lf 1679517) (lf 9372026984762366017742) (lf 1679517) (lf 1679517)) (node (lf 127005875314855) (lf 3342697) (lf 127005875314855) (lf 127005875314855)) (lf 33539064504349) (lf 103367511432038389123694614)) (node (node (lf 30238247673875) (lf 14093884496544365527102) (lf 30238247673875) (lf 30238247673875)) (node (lf 7315234859) (lf 15704342545) (lf 7315234859) (lf 7315234859)) (lf 11806208975238779568160) (lf 995415378645057692)) (node (node (lf 120409073885339) (lf 3162395) (lf 120409073885339) (lf 120409073885339)) (node (lf 3691405331) (lf 16912924726) (lf 3691405331) (lf 3691405331)) (lf 963883583311200390) (lf 107598678058756990325784612)) (node (node (lf 864779649745617040) (lf 3506497) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 31339772813353) (lf 139653278580836) (lf 31339772813353) (lf 31339772813353)) (lf 8707854109071898132676) (lf 59930564976683))) (node (node (node (lf 270353) (lf 1007733) (lf 270353) (lf 270353)) (node (lf 89462576903014139050622984) (lf 3424627) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 139101174472885) (lf 48934106505241)) (node (node (lf 118209782161559) (lf 139654890193088) (lf 118209782161559) (lf 118209782161559)) (node (lf 15906218149) (lf 119856968712216) (lf 15906218149) (lf 15906218149)) (lf 5033746499) (lf 69825364418639)) (node (node (lf 6241394717) (lf 3227943) (lf 6241394717) (lf 6241394717)) (node (lf 31339638579221) (lf 117660629778496) (lf 31339638579221) (lf 31339638579221)) (lf 99135754527527676485877828) (lf 1062977070777794724)) (node (node (lf 12013854883) (lf 3195211) (lf 12013854883) (lf 12013854883)) (lf 106115288719513) (lf 16040714443) (lf 1071986469458493610)))) (node (node (node (node (lf 873787397950718084) (lf 139104396091597) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565667) (lf 3490135) (lf 125905692565667) (lf 125905692565667)) (lf 33539064422427) (lf 6107586627)) (node (node (lf 12013756563) (lf 8523800679) (lf 12013756563) (lf 12013756563)) (node (lf 1400875) (lf 14362386518) (lf 1400875) (lf 1400875)) (lf 69823216705591) (lf 104576584825608357357895706)) (node (node (lf 84628054252200188107194376) (lf 3227913) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819226791) (lf 16644374568) (lf 12819226791) (lf 12819226791)) (lf 97926090784102505085681668) (lf 1585318751787155488)) (node (node (lf 4228112411) (lf 3375413) (lf 4228112411) (lf 4228112411)) (node (lf 846777897163571364) (lf 119860995244116) (lf 846777897163571364) (lf 846777897163571364)) (lf 129206509461699) (lf 1071983720075411622))) (node (node (node (lf 1630343) (lf 132507192090831) (lf 1630343) (lf 1630343)) (node (lf 56628540153895) (lf 3391845) (lf 56628540153895) (lf 56628540153895)) (lf 105015911211163) (lf 119311307415701)) (node (node (lf 117108525670547) (lf 8255135803) (lf 117108525670547) (lf 117108525670547)) (node (lf 102816082649251) (lf 15301640199) (lf 102816082649251) (lf 102816082649251)) (lf 140200551833759) (lf 51133398294557)) (node (node (lf 50029859676187) (lf 3277077) (lf 50029859676187) (lf 50029859676187)) (node (lf 7084346957107568115856) (lf 139650057355316) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 56630151028807) (lf 15772475619)) (node (node (lf 8191210140627843104918) (lf 3391803) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 101717107859607) (lf 125358956118106) (lf 101717107859607) (lf 101717107859607)) (lf 7315628109) (lf 136905372803241))) (node (node (node (lf 647199) (lf 9372026984762097385646) (lf 647199) (lf 647199)) (node (lf 127005875364007) (lf 3457387) (lf 127005875364007) (lf 127005875364007)) (lf 11658617006051033448476) (lf 122609976533143)) (node (node (lf 47832447000599) (lf 17114718399) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094009381) (lf 2031761) (lf 4094009381) (lf 4094009381)) (lf 12953575613) (lf 1826911)) (node (node (lf 120409073868947) (lf 3391773) (lf 120409073868947) (lf 120409073868947)) (node (lf 12282405043) (lf 116560715481146) (lf 12282405043) (lf 12282405043)) (lf 44535120453701) (lf 128108474425541)) (node (node (lf 2885984291) (lf 3178821) (lf 2885984291) (lf 2885984291)) (node (lf 31339772715033) (lf 16913317990) (lf 31339772715033) (lf 31339772715033)) (lf 6376005711) (lf 109412288176132714901618730))) (node (node (node (lf 1319057) (lf 1007735) (lf 1319057) (lf 1319057)) (node (lf 89464347826477860678565896) (lf 3252619) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 139100905971869) (lf 5973286937)) (node (node (lf 118209782210711) (lf 3187075) (lf 118209782210711) (lf 118209782210711)) (node (lf 3288719403) (lf 16107372568) (lf 3288719403) (lf 3288719403)) (lf 13356277955) (lf 122610245099679)) (node (node (lf 85837127663781805736280084) (lf 3424553) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33538661720085) (lf 128655746220096) (lf 33538661720085) (lf 33538661720085)) (lf 99135754527527676485861384) (lf 108203214782563847118798886)) (node (node (lf 8338730055520019054755) (lf 3457357) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 136901614297241) (lf 8781650092566125297862) (lf 59930565189709))))) (node (node (node (node (node (lf 548899) (lf 139104396091627) (lf 548899) (lf 548899)) (node (lf 55528894275619) (lf 3342673) (lf 55528894275619) (lf 55528894275619)) (lf 136901614280873) (lf 132505178595533)) (node (node (lf 1812111379) (lf 1007699) (lf 1812111379) (lf 1812111379)) (node (lf 128105521160359) (lf 3359103) (lf 128105521160359) (lf 128105521160359)) (lf 35738356244535) (lf 136354006221012)) (node (node (lf 7896026205551422750854) (lf 3293443) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7449468971) (lf 100066832859176) (lf 7449468971) (lf 7449468971)) (lf 15235375299) (lf 1144036915530088654)) (node (node (lf 10805813397) (lf 3195179) (lf 10805813397) (lf 10805813397)) (node (lf 93091568025196665124454420) (lf 14227767368) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 58829979607107) (lf 128108608643239))) (node (node (node (lf 1122437) (lf 9298240007368015970476) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 3490139) (lf 125906229502117) (lf 125906229502117)) (lf 94905178124558541550600218) (lf 51132995624981)) (node (node (lf 46732801122323) (lf 7986667575) (lf 46732801122323) (lf 46732801122323)) (node (lf 58827831877675) (lf 1966213) (lf 58827831877675) (lf 58827831877675)) (lf 106115691405487) (lf 122610245001371)) (node (node (lf 119309428007063) (lf 3293453) (lf 119309428007063) (lf 119309428007063)) (node (lf 26941189365801) (lf 105565196386356) (lf 26941189365801) (lf 26941189365801)) (lf 125908377247941) (lf 6778806339)) (node (node (lf 86441664369572614550798358) (lf 3522869) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1499191) (lf 16644735060) (lf 1499191) (lf 1499191)) (lf 1053962173398221003) (lf 57731139051561))) (node (node (node (lf 684626317392527492) (lf 140203907735727) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88859811084653856798556166) (lf 3359079) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 846779546229620890) (lf 120960574849172)) (node (node (lf 117110136348821) (lf 2089087) (lf 117110136348821) (lf 117110136348821)) (node (lf 1053937981860438178) (lf 2031623) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 9371806279240076607646) (lf 139103053766869)) (node (node (lf 10404224882845128286226) (lf 3277079) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1466419) (lf 117659958689846) (lf 1466419) (lf 1466419)) (lf 98530627489893313900199942) (lf 8634112179769926238370)) (node (node (lf 2214830105) (lf 3178813) (lf 2214830105) (lf 2214830105)) (node (lf 855785096552530086) (lf 16913219674) (lf 855785096552530086) (lf 855785096552530086)) (lf 15906480331) (lf 1117024664621465768))) (node (node (node (lf 1433735) (lf 16175194289) (lf 1433735) (lf 1433735)) (node (lf 1384489) (lf 3309933) (lf 1384489) (lf 1384489)) (lf 103916399665325) (lf 122060220711062)) (node (node (lf 84023517546404981246148614) (lf 17114833089) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 11611234469) (lf 98966247473176) (lf 11611234469) (lf 11611234469)) (lf 12953559217) (lf 8523604055)) (node (node (lf 981886983952621714) (lf 3391779) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12282388643) (lf 128655343566906) (lf 12282388643) (lf 12282388643)) (lf 57729796874311) (lf 130307766132933)) (node (node (lf 6644129827) (lf 3227975) (lf 6644129827) (lf 6644129827)) (node (lf 11511025036863824265240) (lf 139653681234026) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 7449862223) (lf 130307900137643)))) (node (node (node (node (lf 1597573) (lf 130307900350669) (lf 1597573) (lf 1597573)) (node (lf 55528894341157) (lf 3473749) (lf 55528894341157) (lf 55528894341157)) (lf 136901614182553) (lf 5839167571)) (node (node (lf 3422740499) (lf 679987) (lf 3422740499) (lf 3422740499)) (node (lf 128104984289417) (lf 3473791) (lf 128104984289417) (lf 128104984289417)) (lf 35738356211759) (lf 1794139)) (node (node (lf 31338296188951) (lf 3449251) (lf 31338296188951) (lf 31338296188951)) (node (lf 11879702699) (lf 116559507521576) (lf 11879702699) (lf 11879702699)) (lf 55530236715075) (lf 6376104017)) (node (node (lf 14832345237) (lf 3457325) (lf 14832345237) (lf 14832345237)) (node (lf 103915996995749) (lf 15435874376) (lf 103915996995749) (lf 103915996995749)) (lf 113813212455107) (lf 131407143526599))) (node (node (node (lf 73735) (lf 61030076833871) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 3318163) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 105016045559979) (lf 102762089264516544363790356)) (node (node (lf 46732801187861) (lf 136904835801273) (lf 46732801187861) (lf 46732801187861)) (node (lf 10994520702001000833058) (lf 2064517) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 106115691372703) (lf 120960977551514)) (node (node (lf 7969714099905612644488) (lf 3244303) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 97318524526761) (lf 119858847760436) (lf 97318524526761) (lf 97318524526761)) (lf 8412670172895966150788) (lf 6913024035)) (node (node (lf 14966595743) (lf 3473719) (lf 14966595743) (lf 14966595743)) (node (lf 93696104730989123407855638) (lf 125358687682646) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 6241755211) (lf 128108608659625))) (node (node (node (lf 9887797121271134814212) (lf 140203773485263) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127004935774371) (lf 3506535) (lf 127004935774371) (lf 127004935774371)) (lf 35738222026797) (lf 103367511432038939215151126)) (node (node (lf 7822230220957683957892) (lf 14093884496544902529118) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1417261) (lf 17046757502) (lf 1417261) (lf 1417261)) (lf 35738356162593) (lf 139103053717709)) (node (node (lf 120407194837147) (lf 3473689) (lf 120407194837147) (lf 120407194837147)) (node (lf 3557187603) (lf 128655075131446) (lf 3557187603) (lf 3557187603)) (lf 127007486173379) (lf 107598678076773038304280644)) (node (node (lf 88521357631641) (lf 3408193) (lf 88521357631641) (lf 88521357631641)) (node (lf 855784546461073558) (lf 16107995236) (lf 855784546461073558) (lf 855784546461073558)) (lf 14832738501) (lf 61030211084363))) (node (node (node (lf 1695919) (lf 16175145137) (lf 1695919) (lf 1695919)) (node (lf 26940786647049) (lf 3482023) (lf 26940786647049) (lf 26940786647049)) (lf 139100906021021) (lf 48934106603545)) (node (node (lf 118207768879251) (lf 16980582593) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685025453) (lf 10201137176) (lf 12685025453) (lf 12685025453)) (lf 4765294659) (lf 69825364451415)) (node (node (lf 4093878299) (lf 3178789) (lf 4093878299) (lf 4093878299)) (node (lf 6863008549520194945170) (lf 139650460008506) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 44535120437257) (lf 1062977070778040484)) (node (node (lf 12013838499) (lf 3457353) (lf 12013838499) (lf 12013838499)) (node (lf 101717107974297) (lf 2064632) (lf 101717107974297) (lf 101717107974297)) (lf 14966989007) (lf 129207851638955)))) (node (node (node (node (lf 1335443) (lf 139104396091621) (lf 1335443) (lf 1335443)) (node (lf 99517145063587) (lf 3408215) (lf 99517145063587) (lf 99517145063587)) (lf 9150449853405299277976) (lf 6107619411)) (node (node (lf 12013707411) (lf 7852564565) (lf 12013707411) (lf 12013707411)) (node (lf 8560118005452542083208) (lf 12885991488) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 69823350956063) (lf 50033349713947)) (node (node (lf 84628054252200188107210772) (lf 3383707) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11745452199) (lf 126455112319016) (lf 11745452199) (lf 11745452199)) (lf 55530505183301) (lf 1585318752055656528)) (node (node (lf 2214846491) (lf 3309873) (lf 2214846491) (lf 2214846491)) (node (lf 103916265447573) (lf 2064456) (lf 103916265447573) (lf 103916265447573)) (lf 129206375243971) (lf 1071984270166999206))) (node (node (node (lf 1122439) (lf 69826438291503) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 3490145) (lf 56627600613411) (lf 56627600613411)) (lf 103916399583387) (lf 102762974726248130400518164)) (node (node (lf 99516071190675) (lf 8523833403) (lf 99516071190675) (lf 99516071190675)) (node (lf 102815948431523) (lf 14228185172) (lf 102815948431523) (lf 102815948431523)) (lf 140200551866543) (lf 6241869901)) (node (node (lf 7969822190145161560200) (lf 3178773) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 132503030833321) (lf 16107601972) (lf 132503030833321) (lf 132503030833321)) (lf 47833655337027) (lf 15772459235)) (node (node (lf 12819095703) (lf 3277113) (lf 12819095703) (lf 12819095703)) (node (lf 101717107957927) (lf 16644751446) (lf 101717107957927) (lf 101717107957927)) (lf 7315529805) (lf 136905372803301))) (node (node (node (lf 1679533) (lf 9372026984762366017710) (lf 1679533) (lf 1679533)) (node (lf 100617059360931) (lf 3359083) (lf 100617059360931) (lf 100617059360931)) (lf 35738221977645) (lf 122610110881991)) (node (node (lf 47830433718291) (lf 14093884494345342271550) (lf 47830433718291) (lf 47830433718291)) (node (lf 3288703013) (lf 1966097) (lf 3288703013) (lf 3288703013)) (lf 11806208975238779502624) (lf 1135028616763703452)) (node (node (lf 102815008776339) (lf 3195163) (lf 102815008776339) (lf 102815008776339)) (node (lf 3959840803) (lf 139650191573046) (lf 3959840803) (lf 3959840803)) (lf 1035941177349128326) (lf 107598678076771388835266596)) (node (node (lf 864779649611399312) (lf 3522881) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 31339772813337) (lf 128658296356966) (lf 31339772813337) (lf 31339772813337)) (lf 1695823) (lf 109412288176133265261609034))) (node (node (node (lf 401425) (lf 958563) (lf 401425) (lf 401425)) (node (lf 89464347826477860678582308) (lf 3473779) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 139101174472877) (lf 5973385289)) (node (node (lf 100615985488019) (lf 139654890127552) (lf 100615985488019) (lf 100615985488019)) (node (lf 15906349229) (lf 125354526933016) (lf 15906349229) (lf 15906349229)) (lf 6644359235) (lf 69825364418591)) (node (node (lf 4093878293) (lf 3309863) (lf 4093878293) (lf 4093878293)) (node (lf 33538661834789) (lf 119859653066816) (lf 33538661834789) (lf 33538661834789)) (lf 99135164195684672269221896) (lf 1892455)) (node (node (lf 15235080355) (lf 3244363) (lf 15235080355) (lf 15235080355)) (lf 136902151184567) (lf 14966972615) (lf 1062978719843958954)))) (node (node (node (node (lf 73733) (lf 139104396091565) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 3539287) (lf 125906229436579) (lf 125906229436579)) (lf 32439015923739) (lf 6107586579)) (node (node (lf 801725406134829203) (lf 8523800663) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 32438747504683) (lf 15301640197) (lf 32438747504683) (lf 32438747504683)) (lf 69823216705583) (lf 104576584825607806998102042)) (node (node (lf 101715094462613) (lf 3178765) (lf 101715094462613) (lf 101715094462613)) (node (lf 16040452263) (lf 16912810024) (lf 16040452263) (lf 16040452263)) (lf 97926681079912863791333380) (lf 1585317652275527712)) (node (node (lf 6375596059) (lf 3391797) (lf 6375596059) (lf 6375596059)) (node (lf 846777897163571348) (lf 125358553464916) (lf 846777897163571348) (lf 846777897163571348)) (lf 129207314800843) (lf 1908841))) (node (node (node (lf 40134926082057) (lf 132507192090799) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239724199971) (lf 3424613) (lf 30239724199971) (lf 30239724199971)) (lf 102816351084699) (lf 121510330671253)) (node (node (lf 117110136283283) (lf 16980484317) (lf 117110136283283) (lf 117110136283283)) (node (lf 129204361715875) (lf 15435874311) (lf 129204361715875) (lf 129204361715875)) (lf 9371810785588751548590) (lf 6241820749)) (node (node (lf 32437539397651) (lf 3326229) (lf 32437539397651) (lf 32437539397651)) (node (lf 8855234388183685070992) (lf 102266795671606) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 56630687899719) (lf 15504007363)) (node (node (lf 1318945) (lf 3440955) (lf 1318945) (lf 1318945)) (node (lf 105015642841255) (lf 126458467762266) (lf 105015642841255) (lf 105015642841255)) (lf 100344827939109294114947140) (lf 1117024664621465828))) (node (node (node (lf 647215) (lf 9372022478413690945710) (lf 647215) (lf 647215)) (node (lf 6715398561535624495238) (lf 3539307) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 106115557187765) (lf 122060287959238)) (node (node (lf 47832446984211) (lf 17114587327) (lf 47832446984211) (lf 47832446984211)) (node (lf 7315234853) (lf 2064401) (lf 7315234853) (lf 7315234853)) (lf 12953575609) (lf 6376087639)) (node (node (lf 837756402579759250) (lf 3440925) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12550840499) (lf 117660227125306) (lf 12550840499) (lf 12550840499)) (lf 48933166964805) (lf 128108474425509)) (node (node (lf 2886000675) (lf 3195205) (lf 2886000675) (lf 2886000675)) (node (lf 35737953542185) (lf 139653412798566) (lf 35737953542185) (lf 35737953542185)) (lf 7449747535) (lf 131407546245323))) (node (node (node (lf 1450129) (lf 974947) (lf 1450129) (lf 1450129)) (node (lf 97318121824421) (lf 3449251) (lf 97318121824421) (lf 97318121824421)) (lf 7084401006900703232156) (lf 136903762043093)) (node (node (lf 6715326495144419672198) (lf 3195139) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3288719399) (lf 16644243480) (lf 3288719399) (lf 3288719399)) (lf 13624713411) (lf 140202699612367)) (node (node (lf 10805813403) (lf 3457321) (lf 10805813403) (lf 10805813403)) (node (lf 93089501971846011145191444) (lf 16107700288) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1663051) (lf 108203214755541699262988326)) (node (node (lf 1351717) (lf 3490127) (lf 1351717) (lf 1351717)) (lf 106115288703145) (lf 1712209) (lf 59930565189677))))))
set_option maxRecDepth 524288 in
private def p2223028 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1df2486c23d11221df44868a729b4b124c6868da3875a368654689ad94fe26b26cfca8d149729fc5254d9d912e08341c08c7718cd366e54889130c59366639e87f09b2f287451c89b09b2b005c00c87469b27285c5428a72985b228c307853f0a321934616862c9a0b34146bd4d91841a0dfa6c6c8a71b19363e20481369b1b03743274d8b8a3218b26c4c82b10e1361e307862c9b0b20ac3bd4d8387f611e26c0c6c70d5135fe1fd83ca9afb112c4624d7b8c1e18c26bcc1c30e3935de12d879c9aeb096c3cc4d738b4a1ac264bc48d192d35c63a3889493af2a4c26a8915922a275a6b7c5a50d5d35b629f8d6b905a1dea6b4c1cb007e0f9408e4d6786a20eba6b2c3f106ba0e726b1c82d0ef9358628785370af1357e24383ae95b32b6456e4d5d8d82356e309861518312b8639287fd0a361d3a4d4c9a91512252256ccad911da2b826acc46b098523fe54188fe9aaf0724490c92100c1355629986509aa70d241d74d518fba1f642d885889a9f071424884d89a9b02a41c14cad815a32b26a5c44d09a9247e48f804e9a93183c6a3c0ad0c6123f6642874e91f723f447d4d458a7e1932536c5190e9e2904316483980c220e44998a2f14d9350e15382ad0d361a640a081450b0e160460c4d4198ee1d424f9ca8113e534fe27f85c30a5d34f6391872517b620ec5f14d3b813603fa23cc255053111de23c84768b9b17342e4876c9a73211412c87969a33154c68c4d378b9e14a269ac5511a661e543338845108603f40384d33803615443ca8799108a097a698c5cf0a5d34a66948bce9a5f1cd43b84d2d87c600fc08e4d2b977619fc5d54d2997261e9c58d4d279a4e2e3c3d38b169a4f1e843d18b0c9a4b1b845e24c238d9a308a691c6810cc5348624384d49a3f22d46864d1d866a0a6a68dc24d079527be53789ee9a33210c3ca4d17893a334a638cc710ef5345611983ca9a271a0c4584d118eda22fc3204d0f8dce34364508d0b8926234a684c6e719a6341e637864c943329fc50c4d05985a193250aca891429340e54388ce9a0310244584cff948e28ea67ec1bf026933ee3de88f699bb33745544cf9844a1ee43b74cf78a7e1dea67ac7371129177e2ee85de926b0d7c22f839c92170184485893499e7224c3f94cf182ba1ac2487c90f0c5d282e5058a85146533be27e855699db1e4444a4ceb913a20d44674ce987e222c2673c15d0891339640c8058930724544c1497d94fe25f2671cc751475338618e84c299bf32146334cdd954a23b45564975804a008c4ba4cc3903a330a638cc71149d336e391877a99b314fc3acc7230efd1d4e3a988770eb132ce2528cb299af09543cb4cd586ca12d42214cd38dce227c4694cd1947a25ea667c719199b233c665cc75146133264cf894a984f0c74038490f941a1c7c4878a34950f309c5434cc78a661dea662c99f139d271e1198c6c8bbf177c467445b938e116a4cfca85133d28f65428a3c9987207c02c495194722542660c82d0f0532fe4d48a89139925565408954997b06ec262463791a6179c468462f8c5e21e431b492d80c2052449689579506255a65dc36508ca110a65cc5a10d5d32de32685e5119d32d6235844299670d941e44cb1804a00846564caf8a4e0162656c60f0c6532ae1ae83f1079125fe4d18279122324444bf4ca98df2167c3584ca78a421902652c82300b1328e2a8866699431cd43d68794993f31d44ce4c9d8cfe22c264dc7ad1161326660a899c921b24345244c978dc2234a64ac6dd0cc1324e1ae83eb0791324637e8666991f20ac3cb4c8d8b421ac24d3c915134d11de23b805899170d741f683ca991318cc489c9131421321e2998662990b18cc520ca4114de283a641c3851903284463fca39134931f65428a0a98f731d44f54c79880e22c263bcc33134531d65448a8698e7224c1ce49bb8df6199a4bac7230ea90e2653e897486ff0dfc43d8388922f245c4dd4c718af227c648989f098df286453f8a8c93cf29f44f34c6d86ba0fc41e54c6b92b6262e535898a98d30d241ea823d070a1dfc4ce8a479512291a633c8970a321d52632c7230ea1318e33f866098c30d245438a8d122e243c4ce89cd135a0e0c26a810b075d317e17e82ae98bb13c42d685890a3e27cc54089dc98b71dc43b785d11036016262cc7710ede17442944c518bf2314262bc2c30ff1315612787b50f31314e41d87f894af2a2452b4c51864201c2627c7250fb931362e386ae989710d43554c4985661112623c7411129311639d88949887038406f8c3e988326bc526ca6f149930fe1208243180f301c0044c3d814218c261dc38103fe1dca61cc443186f06ec3554c3582ba1aaa619c911148130c606e83ae985f08f41d64c2d984e2852615c6690cbe2fda614c73d1129309e48b8a08984b1dcc3b687bb0451305e004820f182d308e3658058984311bc6094c1f8fe61fe417b85c700b124864968901809e240449048fb91f6002260ec7430b421fda60dc0af1833002460bc04f11f62a0448f4c15951226a2609c81510260162608c6ff0d51303e1af845f088530364498bfc9817228424e88d09813166c2844c0780c223fc541892c980b24b40304c038a0213fc3f84c01849e1e625ffc0f50cc52ff612a879897f71e441e74bf9818a19125fbcba70cd62eda5fac029012a06040af806300b1) (q (ReplayFast.packedGroup 6 0xb8a0f4c96b03d1257e4b381e892bb25a40f4493392da07a20d3c963034d05f64ae817c926325840be492992be05f2030c93300c124964988060809f24a402749239246013a484c925009d00264848008920f241c0044905920a0022481c9030011315e3a28c56988722946214d439176350a634c8a518d131861eb8c609bbf229c6ef4d9d8f4e36726d2c8a11b49374e39f8dd298ef226463b4a41912e2902710c7231c4129b63d08a6c9ba31cfc6e84d35802a34d2699c0151a6530fe0198c3e9c9f00f47274e53813a36ca700c0151c0130b644b8c2c9c9b228474c4e3f8e6e3a9a6d8c8a71ca5345e45b8d1699831cac6604d3b807a393269cc3671cb134de1fa8e3e996b0d7c65a4d318f4636c2629c7411a712b8644b8ae081cb00c407240e78062039a196c73d18a501de03b832c839b01d40e640b3804202ca05ac0210169302e45b8c0a8423008c10842138046084a074c03101d1038e01880e2848f00cc123424580660912124c0330491151e01a85468a9700d42a54549806a152228fc0250a3d31760128c5c8a3b009428e4c558e823152021c01f0085010600f80408c0b01e43024045803e0112058c021016133be1738e868c1b100c49a407f80fe3aea305c03d19dd00b60168d368c1300b4698455b807234ea040c0810c15155601e85548ab300f42ac4557807a156a296c03d0aad0126016852c806f00dc024434581021832064c0810c1100a601480c8819b00a406640cb8052032a067c029019d0cfe03f833e867b01fc19e434380fe0d0a0eac07f068901f603e81d483af01f40eb4047806e011a62fc2d118bd074603e81d098a300f462840ff807203fa080c0390201041601c8104820700e408142638076098a12fc03b04bd041e01c81068a5300b429440d1805203421a0c07f068108c6015823083a701f40e9426580760992130c03b04c114be016852e8a5700b42954531805a14c2117c02b045d08ae015822a845b00ac1164229805608a2744c0291d11388e2e18e229a7f00b469f4ebf8f7622c26aac3b3075e08cc4478d550f353af610b8221058d3aee17283409d730d947324eb783960f8426a4eb583221b6c759c05709053ac62cf86a89d5f154c3ce4ead8b3e1cf442587f09d5713f43cc4a5d94de2972754c7e70d5d268653f89a094b32a1452c4ea7901e1fc42e1876c9d4b06d42214ea39012202c02c4ea185761102495c92b00c13a7e17582c69d3b173c3b94dc18a7e370274dc30d06160eb274cc4a31d2f1bb44694927809e28bc4934e958dde185c3264e9391161d3a748c349114e03741eb83b11b2e194a47fc8ff001133ce679844093c329f44f04e8f86020bfc1d64e8d81420e0a745c88f1b19277e5018a8313bd3a2604a8181019d3a1e0f6822e9d0b07d40f984409d07224c39b873b1d030b1c2204e7f8d661c6273ecc6f1b1939ee17384409cf311141b582c69cef2294120872f0ef939d641688ce9ce70b0c2204e718a161d52737c32504660a626fec36d1bf939b64a4811a9cd716742844e698c2e2e72733c4490882060c60f4ce5903633924f1ca8113c5399612a83c69cc70d4424e84249cc3302c4688e5f891a2d0272ece5d1142229c5dd4e5d968e227c5ab4e5b97be227c5d84e5984b60f3a72bc05500a62092260c1b70376318a25fc4c100d612fa72ac6f711a535d63a08d749ca7037433a86509ca3072c08b4e4f8aaa17b42fc88709c9b12cc6284e4b8da21b3c02c4e4989ca13741e34e4780aa015c23f4e458376130a721c66b1b0d39061d0839d031a032a71fc4af01e20f2262ccc59005a1dc2536c72314d938f61ec8e3b86a238e624383ac94e729cc4484e3784321dba613c03b184d38d633b86111b1538ce3db87749c630bbc23f4e2f86960d2459f4e2d913622645cf4e2b8cfe190a63bc20d18ee36c2714c1b70ccd389e00c801b1be53896391872517ad3346668827892572a044954c7798ee0e02711c4ff0b4938863bd8cff0e9d387e014818d1985364e4488d930c993876014802d0c8d386e03080e3126229ac4a34e1986960e02520c62d14821d526fcc8a31bf1385e1a48c309c2b08cc3bf4a0d94fe2832709c365112928fe53f8a3e9c232a344a6ca7f1299382e7058a8e9c1f1fbc35849ed94fe27b2706c0bf073d26ce4ec89b29c1729343bd4d73803202646b94e0991662342703c7ef0891381604e815e9c071cd46ff4e018032154407f86669bff0d7444a4dfd8132110a6fdc1cb0e3d37e6326877b1bef293450d4df58a0a37ce1b788949be3367c4674def849e1e5a6f6c485078d37ae3d687969bd314cc3264de786be22526f2c363112931fe39a82250f5e1dc2508ca1118fe0e0a6f1c48d11a13786542829d137a108a6efc0dd07b636342498d97075d3776392875098870ebc62183ac925f24bc0304ddb8f561db26eccccb0e3128de51c8a369baf00640ae8d729bab168460e843f0d61374e2928dd18eda1e242844dcf874607fc3a84dcd839636346e5c719142a28c26e4c85d0fe1371e1af84429b8b031409b4dc387fa04d26e0c72b0ef5321e0698c869b7f0d241c04dbd82721a6a6c2c5331b0936d60508db49b7702fc1d14db981ea348a6dbc413018a10526dac50b0c8936ce6ca88949b6322641068c649b5f1fac2244dad8cf236ae0e587189b5302b41c24da7847a) (ReplayFast.packedGroup 6 0x2c0279bca93122a2a2c4de8a8d13420d2c246844d1e6d24b6183892c9f1f0e0c21284d31d6e1354043816b065202cc49d892e9f1b17cc7114f8b9f0e10927c4c83b0f293e1e4cc8a929f0b13f43334f838d6a18441a58679064e351c1018209141231f44cd896914661a6c34c87170282051427c85ab18313e0636086bf12013dfe1c2888b0c521d52641c2030412356a4b2c519141a18b2193c0ad1906351a171c4f9151627145498d430e6616042c287d311fe23ec48f8c0508a6082419382e2839b13e477e87250e5223fc004896513f6073438d85ab0bb2162a7bec6130c2a23ea7aec6bf1eb93dee3d38c669ef32de43d68b7a9a8f19e46a34f778dba034c6314f758c3e240a7b9c801009e29a27b8c2b1131624f27b7c7a71729157e2af855d0e2d36d651e899f0eaa36d41c24f6d8d023dae07a86609ed31cc430e89d89ecf08ec11b8c069ecb11341c14f638d0219027b0c91f1ebf1adc7aec6030e2d3d6e0ff87749eb31dc43b68f5785ea08a27aac5cd01913d4e07a83c884f709f413d81db04913d4611e8d629e9f0084011838493c719ac3078a8d1522283450c89e312d53d3651b87169e9726fc5128f499a86108a7a3c905128d3d1612f801b03d631627a1c66b0ce22e1a7a0cc6f119d3cfe6698eb71e7b24545494f3b8a7e37e279cc7b70edd3cde1c184251d6e13540b58087032e0524059893b12b13cd624e83ae9e671cac41689d91e632a2c4674f2f926e02ca796c5f90aa93cae6c68b509e53261447d873105613c9e29285089e4b1cd43b64f238bda0322790c751180a1ff44804f1f8942127c4904f1d91260f224b0c20b089e0cac15389609e37051460c4f199276248a78bc07900ea1c72786c9c50d363c3434c49e3946e193438b84f70bb618c431680a70aba16cc4f14f1586962762789cefb028d3c36326864f1e1a066c4ec8147069a3c46481895883330664046816b028d3c3e5d5889f173525863ff89609e1b1c8c3948f009e1722dc45e8bc893c7147c4ee89e311f61cbc2a44f09928a24ba783c36704c13c1674c8f0393b22a2a780c0350bc2152400489e89dff1afc28d862c9dfb123453a8c9f11a53bee4ab8c049df3185c3274ef79dea397a53ac44d14e93bd645b88b516c13bce45b8e5e9ddf3bbc778c6e10dce2eb2777cbbb0dbe2f2275dc3510759397e72f8eba9ddb0ad43fa4eeb8c8a13f43314ee98e061c1400a4ee79d9a14143314e678586399a772c0dd0ca53b8e0da81609dc3339402c8edf8a4e1dca76ec31b063e07f276dc2590f393b665a98b6b1d322fc276bc2c31d461fca76acea30fe13b4e03785f31da31fe453782c49d9f17dc2f985089d9b00f401c86629d9706e40824ec983961c6a6b1c72b113a358a763cebb1cbe3a6444e8b4c9d8b123424e8b409cbf234c74c8e5e9d873a645a84ec1836a057a75dcb591a1a2cfa753c7250e9d3a66450849d11a53a1e38385fb0e1601ac0dc885d0f12198a72cc5fb10ba34d6035870c9a671d14384c36111291c1e384806d0e0d348603480650e1933be43188690fe133063a18894997706e40804c7795fe19f45ca4c2d8372041a567c73f0f292b361b0889503e20e7203dc39f074a0d84115402780f6009a0f4c3510e4a08d410282ad076207a44d74ac9958a2c1c1ed8ae4958b0f941ec8ae89577030c3214ab795ea03745a44ab18e861d1400e4aaf954e1b643204aa78c8a063c3204a9d81f60f22540c4ff0a422a0253dc01706c629ea54ccbb70ce62bfa544c36f007200ec1e64a8580aa057a541c03d00761e72540c7f114de20a2535c1ed14d529fe1e8840907e22bf45a881cb1a4129f657383fd164529ee05f8a7987420e7c179822a94ef16842cc86a10a56190253ac34b14e70f7c106838094e316842844a6f8fe20bac3fc4a6d83960f9426d4a6b85ce08a2531c20b18c928e63d18c76945f225c5364a278e7e34d2511c73f1a6528863368c2c943b2274660401d954e0072502ca9d144127fe54c8a1c93972abc502430f955627fa03fcab1139501c62528cba805700ac6774037861e01fa013c027006d011e0138046808701cc021404180e60102022c0730089010e0178042808300bc0204045805e011200ac01500e1004e009807080230044038401d958a0072510cabb0039287655b801c940b2b3400e49ff959200724e5cacf0039019e033801c80cb019400e403d807a007201dc03b003901a6034801c807300e400e404f9396013a004c9cb001126e64e589b8927f272c49f4061945e0182483ca2f120d27f65178a04924b29ac492490994d62422482ca6b120927e653589f892c729f44b1490394fa240a4b8ca7d12e1251653e8944927729f449d491d94fa24724faca8314c5276e54189f4930f2a0c4c34939950624e24c2ca8113092506540894092d729fc4b544fb94fe13ea4aeca7f12b927665428a7292bf2a144af417d950a05f24e2ca85144526f654289bc92d32a244b4499b95122882171c9d905c524ce4ec8932834f27640d3493193b224c24ccc9d91389254e4ec89528bd328e42f449919472289a4c7ca39143916fe53785be92c329bc4b041e994de07a2448ca7b112125b653c889092d729d4448496994e222424b3ca77112117a64ff85e88b7f27f42df44fb93b613ea1adc99b06b5258e4cc835a85c726441714961931e))) (q (q (ReplayFast.packedGroup 6 0x2fa44788b81091a11347d48f8f084a108c2698e190706017c0a08145040609c413480b31ac63dc2822cb1d151a268445b8be911e22e0422683df1dfa38645e881ff20871eac39a88170edd409e35c9026a0832f8c3928bd0a07f2a4c48a9023207b123481dc44d1d6d40e62fb870aa06f2fbc347862100c62c7481ad0231e6f22dc1ef8f369eaf2254697876d06ce3d5a7f7c6c70d02190c05c80c30c8238747b686f901ea198c27e8fef007940ce1b390318e8a2252813c1410d35018e45b8063204d40be01f8578a05706d404f501f80e61aba80ec1b50d5d3fbe76083670d5e22543a28e229fcb1c742da87189db309743ce457584ae0f1a039c181012a00a2031c073116e0d2c20c86dd0dc22c745f78bc50d8e1aac09c857500c62aac8114add8302191a555c34b089a3adc212892d937a273a031c6e1178a1b9c5db86dd20022bfc1ea868100c6267c64a40638d8e387432086430d561aa40508181012a057c27f85c3070601b4031844b0b4a304c462419f86960e0c2128423014e067c496407380e6349481542738d6a2f12039c07304e640aa544c80d118909ce1398b1c8e233e04602427384e62e9c1f18bef1fca15d68148fbc84e72e9c34785750dce1bac37682728aeb1c4437386dd0d6622dc1a5841915562b7457f8bb701ea1aa4355866702723a2428185f1004e14b42ba8a89170211342128917139a0f7c26a4a8981ea0fd409684e3151115d656e8aab083212142468a8907ea2e02039c8b7083201cc76c8b1d0aea2e9c1f18bef16a612747f24575974e1b9c37586ed0d1e09ce45b8bef16a612741ea8c0b0aea1134811407384e640ac0398b1c9fb720343b9407380e62e9a6a6c34b08aa3532039c3e30cf202b40398fdb17de3f968118fcb86963f2a03ad01f084501ce03c807500e61c7c08e894d14693f6e05683e30dd60d2c5548ac7203a3f6c50689a11a8e3fbc1c24fdb8dd61bb424f8ac7125e2514056867907c61b9c1d38fe508aa071c7d18929134a3f6c4a881169fcb1b74376849f15522b1c3738bb7146a02b433c83e31fca252c056867907c6042481680d3023200fc5ca502d8d1a19827f2c8b7069631f44cf8fed08a60e141018fe484e72c74139902b916e409e81388d2951303d41e483cd1a720da412e8a891f861544648501f853a1fca139cba70dba22dc80f902711a22b6c139501f8cd2407c5fb4273a05626845f782731f4640961ef902284e740ac57f8bef13421b9c36e88b706964094264844d07be29d447c8e1907062f440ff881704e540ae41586e70dba22dc1a589bf20561154211842517de2bfc5db829d027203d435586b10cce22fc36585030be214b47dc85a4a05727444df86eb0dda1a3c45b834b204a11341ef84d3084a0ca45638c0512ae05247f88c811fd940a64788be8a04f1234812cbef20472fa4810c8f11701407e33080f515fd4076250849f180915ee300853b0af53cd61a88f34a0370d9c1e450198b82032280bc1cb09a940560cd808d0291404e39187a30ea94046664811ca01f004c187500196a6400457f500d937a1092805c0a312593c6678c80b2a0071a048015009810a186c3275007905a2f6a802c6010e39400e07a83c91a460f341b383690c8213f401d50018dba1b9c7b68bb69fff19fc3428af29ffb080c60c4ffb8c3602343274ff98a4a19027fbc95b02913fd605783869fe71a0c7b54ff186963e8c1c180a702913fbe1018fdc9fdb18540538630996f1bd465b4feb8dea341c6754fe59fca3eee3758fba9fcb24ac7f28c049fd31cf43ce4fe786b223ea7f2c91f0a2223fa7f1c7290e4e23fa7f0c6e71f553f7e7c08d471fbb184c30a88fe9fb702340744fd9934a254448989a313de30cc0568679007e14647848d2d0e2a15f27ebc7370edd3f563db8bea9fa724ac602892f1206247c7c085109fa307cc1624fcf933a267c63a8cd311a62ee436e86830cc2325407a8b54992b26ac54583af11a6034c64a4fcd8a521dca7e5c44d1f653f263078bba9f8f2e142438b569f8b05242124fc39f82096c33386f91f3d3f0612d85531f3d3efe33b8b949e1314643d3862d1116319a641c303061609da314c92b180a247c7c0851b0c5d144630985110c5915d61a58ac715b615d44ce8c15122e0ebc2bb808d084915d61a58fa30706029c5638adb0aee15d44d54577875e3a6c78480e48aeb26f4212892d084509ce1068a0d13da2b1c56d8bd1176e03d43338533172a09cc4b5862d0e42142c3b942738046320c31486030aee09cc2ba4fbd891a2e027ddc5df0e2d3d3e5c08a8d1342114c7d1834b1e9e2a4c48a8a8b137a12342268fa909a610942118e1907060ca40ee80a702922b1c4c5c95912b6240c4c5873105613ee639e87f2952f2a5c6618b7e98d7052463582b09f6f14643174fb58466358a794c6bf0c4e247c794896a88a7114c1048e188e63184c398896a9f6702b475b8fb1998a0e0a7d7cc131f5b1d1415c87f29f57183c3274fa9889a071426a4fa781ba2b927d2c60f12d53e8e1a584551f4302bc1c14efb9526245454589bd151a26841a5848d089a1094211838309a6021c0a482fd1df53e7e00a801100753e763ec85b10fb93e6e39b88110ee53e6601f857c9f2f1cd43d5876e9f2b15443454f218e4a20cc7904f8f869612342268f8e9f2708343a94f9181ba) (ReplayFast.packedGroup 6 0x27c44ea50c18f2a42fe3cc884504bd42f607981d2a1771c9c39488fa9fb308347ec8384a1730a5c14d8311068142de28c889b18ce0e144459050a16b19bc6ef50b3914e30c2858c137026606ac0e950aba156272a857c8070fe142b6005800d001e272c007800d001642ae476801c9a9319ac0e58d492153282c38c50a78a32083452043bf877e1e72852c77f01b63d9a851c51b0a263062850c1d30352425c355509f837e1c6284ec72b1bf1426e4258ed0a13317cc3575097835e074a84ac6e71de535164518d449bbb083c6ee50939022203c02c50918812423e062839e8ca3228c3288df79bee1dfa846c5430a8a301a845c47b08fa0162844c9b31121412e307866f2095421e0aa86ae9423183c33780ad142218ca842c44305d21122841c30503be0aba840cdc7088e0c6474f507f844a1dba83ec88d070129de53b86aea0f70fc463683c7012612cc0805079896a110283bc729069a25aa60bc207182d37b61198dec9f131cf47c450758e520d344ec507387e20f1a640c383190218c2838c1b101fd06960d28c04a0df0ebc18483b0a0db09541fd8296a0d7028c1a78382995f190c3228191195d3b464498ed0a0d3004c00a8038a0cf20ec3cb50658cc617dc30550638bf2182a830c5271bb51bc637888cea0bf184434d505d812600a282dc1dd05a60ac282cc11b12a6287a82bc63320ab244c4b6505389fa14aa824ca4b143219d48245051990218ca4b3cc3312cd32964108ca49feb0d2c22a8ff4a09f1aec316504d87be2e02825c0ad0c65412629f90478ef6222c326501b8f6222c22bac3670ae93ca67948b3b203623b459b503f8d6635f281ac3e50396136280dcf291671402e11e8eba9fe31cbc11b877c9fdf19047e7c4ff1f97170c2954faf80e6191a7d1c48d202d3ca60288bf31e523e3e4768bec923b24744914f378d8e1902794c05117e13a7639b8e9d0e6e1dcc3b788631df7300c2944e1d8a6e067a705c1c902f21c624c5c6810c85114e363864284d3170c3574203906a14f47058cea833f1864326405f87c23f2a028c05100be2c7c4768b1a80a3017c45b834b00a2262c5658adf175240945c188f7091a11341ef8fcb1602080c37086ed0dd61b9c5dc8fcf208e1a0c7d18b551df6302c64a89bd033d080e1ef848d1f962c042268aad15be2b2c45b834b1dfa234c5e98a8d15162a4c3db89a1135a26f448a84531f4638641c184250846134c1018087065209a47948ebb13c62d545dc8c9787fa344a555c60f0c99262e47788ed131622dc1a58ba517862b0c5528ad716fe325c37086110d6a12342268a8b1dfa27644de89c5179e1c842118d430d320a745f0857f101a1fda4c5c68f155638745468a8b152626f448a898a9b8703d43418dc29317268445b834b174a2b0c5528b7f091a11341ef8fa909a60e0c70c84250846114c19480870406262c7f84e1d8d1e22dc1a58ba515862b5c5bf8afd091a11341ef88d319a6234431b86dd176a3fcc3418b51192a267c4de8fa3033d2aae1f18ba516fe12347e54051916e0d2c310805115562b2c5568bc70dc23cdc5c1848d089a0f7c4698a8d15162a4c4d089bd122a38641c184530846109481e84d3040605040a283291c393cde0288aab204a017a5fac99b14612aae310805f11de23b45fa8aab151a2a2c54989a1122a3cda6f4cde90f313da635988c49e6f26f445b834b17862b0c5528b7f091a11341ef84d509a60e0c70c84250846114c0e48329010e080c70ec0b3126e261447d8f6905612aae555805e992f22dc5e18c9716fd331e24688d297eb017c47688ef15562a4c48a903d16fd2b4e3908cc6955723b482488b711a628163708bc280a3017c310868f207e01445028f3720692a5e299865f1771281656f8acb0c4222dc1a588d319a618dc36e86ed177219fc63180d3140a2c047b68b5507aa0ebc64a8fcf182a26f44e68f8f2069281645b88d30dda18dc4688adf15961a3c1a583e317d623cc5c1844d207a2aac4e889cf134226f46a683832016108a028d03f0d1e017c31088b711de23b40288fef11a10146363805f11da23bc3478621116e0d2c20c882b209628140288a8d1e6e26845698aed16821a141ea86430142030c1c18a971af901463638e1d11a6334c36e8fff0d521aac32186410b8613fc03980c301722fd40af805100da01947d78e22940b1a3c31088b7083228147f7cf3716fd281636388d319a61b747ff86a90d56190c3208073018602e427f83fd1fde057c50281b30362406a825c05f11da23bc5bf86c70d1e188445b8f371556234c09c86dd0d55411e36e86e7208d40fe81f805ea093123482250479fe62ee2822c8ef1f0540fe246901ca06f38ac03986aaa06b2e0c812c8f317d540767b88fbf97063e0e4768b7e9ee323cc7a7c8ef17d5349680e86a885c720143b6405f963a2fbc812805e839b1dcc031ca6b0fed017e02f8063174e2b6c5638aa917de2c745488a371516271454689a1141a22dc1a58fa31e9e34945e286110d6a3e0c4ec86990d361c842bf814502860b8c0e68be317a220343fb8a6b0ee6142c7df862c9e9f018c02f8b1d17de2e9c45b868f20523d3a138c3691129017e031862100be1b8458e903517dd017e0319037163a2fbc5e2903f208a2f6c81288b715b62b1c5f786211526245454589bd151a292c4d0834b08a6)) (q (ReplayFast.packedGroup 6 0x38565258e14a3fb006401451fb915a0f228fcc685203547de16d82e109b547d62de85b70e3d47ce16c8076a00b1bac80251f19236010a8f7c22b073947b6391877ca0e70d7483951eb8d6a1c627f0c66b1fc147a60f5822aa3cf226479451e587b2228424987230f4608f43be8a51149a26cc54790c9111223428f1ca8d14323eaa8f0c29b053207ac1174d1f8dc2347a8efc5030a593b9650c8a8d1a1d30c645086e70ce630c46cb8ee4a3bb0d241c151db8c2e1bbc6a24a818a4a2a028ecc85d0fe5475e46981a10c9d3c1e1e48f0707994756119915aa3a714fc30d89eaa3a331b426251cf81b61bdc32751cd87e6399265bca1518ea32da8e5c493186147262d086a897fb1ebc5fe51c798ea305446988891861471624a849713b9470e1d080931c814706282852ca37f0b6c26951bd82ba111a8ddc89307e60f228dcca030c0946de3078f3aa36b112c1bf51b38e1619828d8c1cb1bb146be0ae86aea35b367c46851ab929a028408e51a98a0214aa8d3ca3d142d46962809150a347185c781910ea3433a1412f519f813622521adc90506b5467609b81350126041a8cdc7fb10e146660628642a32f01844bb8244a32b203c29187f10bf214226a0c7a7041a350453a519388d60d7c2204fcb98063f2a8c8cb3f16de3d445b3518f8796440c1e4518d913a38228c5c019019546264968422a30f0b0c3fb517f87420e740c6917ea30b0d7c1ce918388ce11a402c518186c21cec1d0839d0ede1dc40c685d122ff0bdc02c50a5896e214447050478f6a31e230dca47142a411c3268653106a222c30c861b2149411e5238a15208d064e0aa8192a2fb417c8bdc991152119d633a8f3aa2f31cec3b951778dfa056435551758cfe19028b9c5d3032201627bac61d1ee93f8e1af908e833b271444b88b50d32417c46985e3033a021c0b6830d124a24bc602895b12063f8c0a3835713b13c4e34f8699033a05c47895171947e268483e8754a2df1ecc8b6c2530f2d45ae0dc80fea2d31c943ff82a70fb6109c4cc8a5ea2cf0d841b19146a2cb2e0c5b68e3916a9458e01280230ea5458688083531205457e05f80c702c1426684c86aaa2bb19ac44d80af22b2282c6bd49f98b1627e44ad400d8692229c44c800ca2b70d241e983aca2b307243608718a2af06dc0805093831a00a283ec87720f9422e80588a7075a0ebc11e80dd15f1402e5d88b5f114a402a277c295115e0a420cfc4ef033d002e005908aa0d3002c8344ca580163292801c00b212532be0058cae9fbf002c8014fc180163f027cfc00b1f3d3f0e0058fc29dc3002c7704ed780163b5a733c00b1ccd019e00580669a43002c6904ed580163b52032c00b00c900e6005803880d3002c034403b801600ea766c00b1d9900f6005803c9507002c5414ee780163b9a725c00b1c9533960058ce49d47002c7514e4180163902661c00b198511de00584769847002c6114c5b8016316a612c00b184901660058058983f002c60f4c138016304a610c00b1841011605681cb226a44ac08e8fdf123601128aac82b0fad454e0c88185088945462e8852aa29f22d437788cea29b171c2d251478016451a8a1d1430039452e2e185a2a19b0ba4866514985de0d028a3c67f1d9945160c1815e9e9326f44e28f48a28723b41875141859a0be289fc2e7058917760c28160834b17740d2513d873e0e8c203822aa2770fb411551378dce1c5a60bc51b0a26305a531cc6514c644da641c23b19061df289cc20b226f081460c50d38c1e18cc10691350a260e141bf888d069e434c3a8890305c2248a89ac207069a0e12899c3f3079944c606e8116a25f02b4642512d8e7a213486550b783620402642c8990f4e146464290b6a257115c107837ea253185c36f864ca24f03f4892c6fd0cc1122e0a1848b034d448e2968666a233185c88c51218bda14b285bc20d216e2234633511f8a1e1c9c3aa511d81a6345288dc233052d4466377864ea22f0b6c13e5115838a2482889c0d3222312141e4510f916a1bbc469510d8c2e1b7c3274fe1913e3f82836c7b520d9442e35485fb0fe1442642786ff11c1441e18983409967218c47043f587ea03d46595103863a0982184c309220544160f081db0701440e17f84d29fb71cdc7ed510186aa18544ec50ff83b60eb287ec71f0bba18126aac8a7135a28646aa50fb88d60e8a337c66f1b1943e622b8209070143de22b838121eb0b5c26950f3825e425c33050f18d021912877c7b30f2d247616084488083247402050ed86421312875c2c1096e1122874c2c7088d1246453834907a6124407083ae9ffb08247fe4fa1913611647d046f58dea14ec3264d4b87a6121c6a550e78356041a872c7b51161438e2898902a1c325444ea4fb78cf63eda7ecc0ad11363f6286fc11913520ec286ec23d21b714fc74850b7841a1e9c85b50d984be1e724eec831125514764ee8919008602b428e50d7810e051a251c8a1094603641d750ad8d8e191a4e4c6e1116a234c34d84850272110a007c909139100363918d928017003c006800b215a0c3a486c72b12193ea62458fa8a1ab22dc2508e968b6b16cc2da8d8682eb434c26a817502e635ea869c17b02ee35ea868c2071fb9433e41588d6a19b10cc16250cb85821fca864c4930759378e45b8de2a18f06ec0da8444a18b3df44b78210a187) (ReplayFast.packedGroup 6 0xafe15f8012a5e3096c12687c6a5df111c0d9816088c7118c2308058a5db2314975c46f25d311b402c51bf8b02248276fcca51dbd129625283c6a1eb0b848df42dd85ba43d2973c3d906a608d486452e595164b8e4de8e62a5c3058402c81b308da4b7e15b8440a2e720f441f801095b32b648b9517f95b245fa8c2cad92309460656c918080172b640054ca595b23292801cad9200532be56c8cae9f832b647e04fc395b23f0a770cad91dc13b5e56c8ed69ccf2b647334ed595b23b52009cad90025004656c8010802b2b6400a4ee995b23ba2725cad91c95339656c8ce49a772b6469d4ea395b23a8a70fcad91c3d289e56c8a2699872b64661447795b211da611cad91845316e56c8c5a808f2b640234c5195b2314202ccad900b1307e56c8c1e98272b646094c2195b2308296ec447088217760d985dca5b7184c30a8c3ea5b32f1c8878bf2a5af2b647cf8011002a004c01e879aa5ab201c3fa52d395b21b243628058a5a3185c36f8d44a59f0314966c18b0c854b2e491813b125d4b26179822e94e7220c4398a72a58f0fe47a9506b87c241aa962c7390e760c3a961c2f50745403e56c8015201d4b0647f8901069a43e295fc5d10ba6191a95ecad9044a41fc3b885d122fd4aee5f6849316fd4ae64528a47182a4a5444683b0a56f124c1d7518395b2460a95ac19109014ace17b82f507494ac656c8c130fe54abe56c80591846165435451cf95b20f2c3cc91cf0f2d4ab60c292569d4b024c07f4cd183763a92641c493093a2e0c3068b6c88b7334480941a187aa08f445287a30e4622641068755147629145238c151306269c8f6877f075a0ec4641827707020e142f281a105b2132c0bb892b08b54aae4498799159e4aa618f825ea2c322248b052a786d2005c63683f1012629e2952c6711a894a8e36286aea543124c46b4ddf9112221c3738ddea53f2fcc94ec8b5178d4a6e3fb87f106360b1294cc7f125321fd249cc93912854a663a2831905894a5e0c7839ea52b08f43d2877ea057224c0dc902aa527006c2ce82c6a5231ed43cb528f81f60f3a946c2191db94a2e00c8100a513214c47052578362495a942c1bb25094a1e3d58796a50b06cc355528382aa111a940c82d166949fe6658cd2a4fb1cac3eb527ba106261448f5279864a0a6293bc0f900c949d60db809ea03317ac80c5273893a0d441da527183760f22937c29d0fb1388628c8e20a4db09743cb526b93b22a2c46c52698bee309a933c2f30881499641691e4907331d44cd88d3119e1a6418685e3107138863d08e20a4c72c941a88b22a4c317142d2525f8cd61b7c38b4d5f87a6357a92ec3d307be2c1a92dc6b10d5206140af525980a61b6a92bc09902bd49563d08b92a0d32b640089068a4a71c8c3bd87a31635306e30982071835494669f86b10d52493e0c285cf0db5493633c81cb2152351a925c251078d492605683e11ca1491e0c68482a48b0fec22481f304c1490e307866b1b2622442a285431366310a920cad90026005400889caa39f06dc62851cb863e3e7e56c8f9e9e1b226478651619106458277ec8991df93f661f18fd8a12b132484a405186e20142799c89d1e65163e3a1858e9c2f0f6c8e54ddd87ae385a6b5c7ff1bb92a7644e8d6a90af0da454e485595b2060402c46d790aa01bc42b46d38da6015436b4f0d8c2e3c326dac8991b69458644691609dfb22dc77e51c7914e471a7ecc7a71fb144e60119138982f008c60b4d4991363522846c0352119425644f9094a32b0dc4794432791360c9a74ec8051d39014646380509e13225c7844f3391663cca7b3c0331ecd3b0e45b8ec28b1f163c8ca5169917645a2749c8971d2532de44f8cb6a397227c8e5504991464122508c89b142141ee1b2907a80bf226c02f4a818a022a02779c4191de5398645b8e60a31b227c8e74da9913636a2663c8b7198d432645090c89c2f229c70b46f5913e1bd287cc3df21f141de44c9076a0c320648304ddd9132377283ac89920e9351e44d8d46a04f22f48134f5d8cee3d722bdc6710af53c0627a8f009da717ec7694d6b8e5635aa8b7c82d231944d6422916ea21f227c8875119913e44620d2c899226901e603c81a49fdb226c7f64edb8e823b6a74cc8b71d3129d644c8a749cc722dc73151878e8a461a7f4c8491fd141e61b290789e4f1ce47934fd1862e3f428d2c5f123bd1d863b091a4a19b07e4866513f83da44fa838c09920e142de04c90b6a47f2b64008801500262a0a91ecb1d04aa2f6a91dc0b9013d309e56c8c269f3f004c7cf523997522fcc7f08bb8a46f254c5095235890a2342919c49d1d7548c600b821f1c8148be4a6897d0236447413c522d814234b26dfc3d31b7d48ae249823d22b548a61b588949aaf07146ab4d018d063402913c03f07ca09f2912c5550f31488e1af8cf4a4430d9425a83c6a43f194c90ecc6f19a5486e1ae80f507de0f2a90cc017005125fe44d803f12fe36a290bc35d1c82470c00b918ea42b00640af4ceb8dd633aa909c0c5242310141d04c018aaa3002907ce2b0126318a906c49322b5482e0fa825e991f08cc6474ed18a063b42904c1ed0455117623588c4801f003c22e520781420e92902c2c30fe5480e06283a29d2731f451e8e92a40309341e34d67890e359a180c4d509b60c0403b4e939d2618b28ffc3490761)))) (q (q (q (ReplayFast.packedGroup 6 0x22cc5c88bd7254a2ecaa1fc6af02ba50f67668d20a1b31ed486c543b8072463a542ca851a7e012428086af287310ec44a543798224902a1ad43100cd50ce5a983d3170150c62808894950b34fc9fc8a851a7e1abaa17d145118950b644b8bd0a85750ac45b88b316cd50ae5b788bb17cd504ea098bf0a853501ca0acbdb113a2fc29f9c09527e5504e44f8bb6a81f2db445d8be4a7ef026408093f3026d2c5e441889d17422c5c5e58b8f16663f6457c4a85809214c400c8a84a76b015402b848085930b24942801327ee503ca0a93b4a81f1cec3b4940ea76b4fdc164928500264e2c21888c506d61064258850b276a311ca0993d3284f1ef45f55425a7fa2d5c4528bdea847086c17c541391562b329dad3f7276a4e2a9fbc2c9250a004c18c832128261cec3f98e2327164fdc0c188c528433f545f750dd97b22c6c5c98b5115fa43745da541f8cae1552a0ec4ad11ed506e44c8754a83322845a8541791422d4aa09d413282b1d14a00541380d6006c00b938b02be504602a852aa81f0dac18e940d857a07f2a05cb1517962f345a5916f2813367c7a854079e522daaa02c8b716d9500e9e588d2a8030c8418c87f2a7ff4f845f953fd913a22845a653fb97a6225c5d453f7a7ee4fe60dd81b30d594fde00b815f0d5d4fd65b691e797a6479c59d53f38302057a9f8cb950ce22eda9f7c73b27db0d9c44a4d6d97e62f946f88bdc85930b246b6806d002e42640af81810306231432188a917dd0b2600d82c90b2214a29f5c133026a061c06753e5a7ca2eda9eccb6916fe2cdc02f8afca7732e943078bb4a75f2e8c3958ba085934ebc6b6806f00da4f6426182c9276723bc7ea42c99ada4ebc036806f27b2131c3b4873b27724ecc2fd87f105914fa623b88c4a7cf11c41f5839ca5e32d7c3078b5c85930d9c00d852925e20b229d9c06d002e1ab40af818327650b260fe805705914ee60368d6d00de4f649dc84c2a7b34ebc3b4873b1ada01b400d801727b2057c02a8fcca7cb228c5ed53e389ba23129ecc6ff0d594ee64788bee9adb0dac62293d900364ee429585c318221aa437c86dd230e426421888c50f624f0471284850f3e2fcc9f088d3151a292c5cb8bb917ca35b45ee53c1a782396c5dd53e191662f929efc401211d4f7671293dd200f401c5f153dd91a22a3451f875517a14f6e4168be2a7b3426421888c517d54f5e11e8df0a7ab101c1ce53d397a62b2c56f8bdd163e2d5459d81a1869206829e8cbf30dce2ee29e7c6e7175d4f363738bb0a7972fb43738bb4a7932ed49e3cbed17b22f849e1882d21394f165f68bd91be22f829e1cbd90a7e2e4a131c26303f9396e44e8e5a9c4b38945e6872b17954f064518e5aa77f1cec91453bd8dce2eda9ddc33505f14ee69da9098a76f231423288f8a76b10c49d9c8c517dd4ec622e8beea75f006c02453ada75a19ac3398af0a75b2e6c33c8af2a7574eac45388a517614eae5a388a316994ea662387bea74f11bc02c53a58b9214a29d1c35f00e54e8661f83aca73f0044807539d80b2166476a539b86be1fcc4048ea32507460c9415399863a13129cbc1b10132041a939c8a124e54e563648e2aa72704dc75f8026a72308341ef8278a71f0db4224538d8e6a198c33085f72381068e0e187190346046a60dcc671fda18bc60d862ca1f70d7c87d48fd912e23f29c5d0991c461aba9c4c83d107e41a29c3cd870c5a18445d65385912a0d841b1803ca707224c1d0538181f2199a9bfc7350f5e4df610c8c58a6f70d8c1b0934ea6f31a048cc53778d024dc406286430b9e392c005937584420e929b9c65f0cc2154c0799068a6e30314878536f8e6a1ebc3cb4f1b82823c6a9b6c70526d9362e44088731b154db63818f9ea6d703b420b536790fe21cc9b3536986d20d9c8a15367841a1d429b2c1b506ca112466882e9058d4d8e1b4801104ba4a3a9b0c36700c94d769ae8448a6bf1ad46a3535d862e0f3a9adc5010c814d6612883cea6af19145538028a6ab3ba49a9c25107994d4632381210c813a7e0fd8e9ea1df03c41e64841908243ba9a7c55100794d361fc8027025d4d2e2a98d3b096212cc9945349882e0f2a9a3d1cb0f312ff639a8bfca68b1d043ce8843108a004a9a1c0fd095e0f3a99bc553095e12b499b534193ce248a767c5510f39169e2848ecf0b4d4cfe07d931aa67b42a4318533b85ba0cac13e533981f6199a99bc01326594cd6426884b20d14cce421884520d14cc62d0929aa4df49bc220532f86ba0fb4732532d8aa2154c008803ca6570d741f69302a6534b5c91f87850ccd4c9e12e8fc10ccd4c9604280e8a647063c065532185320a5c1768340a63f0d741f6924aa63b149c320531b8e821cfc01c53199c82032c029822aa62f4544323433f85da0cfa98ac5ed0aa94c4e7748666a6232f7c5908b3d18fe2f52987c83f066621c2666cccd0e354c360fa81ef05294c2e1b1836100fd4c26307889f1b254c1e3fa87f103f60b124eec83313b94c16235845d073e0304661530384aa0f2a980cdd919a511ce437886905f111c6239847100b14bfe7159175031a174402c52fd8d561aa40aa859900b1310e4d6896b0e5a310a97dc4d3198a0e0297cc67f0cbd3a862368ea0a5ef22ec45c8b60a51312ec9444df1905a37c46b152f5842e0e72796c7971e5a1e62979c8ef1771) (ReplayFast.packedGroup 6 0x51e4a44876904d22fbc611846d2982005427f84850f3e1eac47294bd297d530618c831305f152fe358843d086211caa5ec6f928b143a6258836521d152ee35894b9830a1b6aa42c50109fe1fdca008c03087a1ac40dd9484a96f12dc37f8014a87350e435854b585761fdaa59c5fd002952c63dc852aa95f1b9c5d954ad8df241a2a52c4c528f306eca3c541d912a0db41b58ecca7670dac116538991261d14a0e5299a0d24e242cf87f4a1b70d7c94c44ada8020aec3f987f70b3e2172216c1b720d10f0621c842d05f10b2613485cf07821d743b484ad28020b249d99490964b2cfc5848b6f164a2d6c5b28b5f15d608f4373867121b50b2600d82c91da606ec00a54a18d421fc42fd885ca92b521c0165481a80a2fca9d9c7b71f9a37ce3638bea89c30e741d283630195131e44a8d3306c60192164c0190b420b22256c3c10ed21d7413485cf2902525427e85252942138425681bb0e1a01bc9d984c2895b1edc0dd84850df20054a528c231be6131c3418dff095a52ae9ec8ba49ca32dbc5d58e511679529e44094a9113a2e8457c94a7166552a65d58b3d170a493458154a58f761eb436d818f03225294a1a54a7a49a3de2a52cdff074a100c25f44e1a9420f04a4a801b290206ec13487690b9e52945f78c230e1a01bc26182cd08ee138417c54a587825254a4081bb04d21da437c801506320c4c5f78c2311860be2a51c1bb0df2309c00a83210f39524613494872921528646f9480898f12fc263847709c20c6417c549f9752183c5dc549d86c20d8c766548184d25204a4a549b96ba2eac0288b2aa9330c4c1485497831e06441d15495878209a4a4886c71faa521aa49c3ed289552460168268a7cf0d749f3548f83fa019aa46c3ef0739522e1f7944aa90b17ec00a5483836e06cc0328369013d507604f8064878309a47e586c7290a520c0dd948907821c34037902509850f06a449483037609a4a428fcb25a61b1c31c863f0b9e414c37c8c270cc641a419083c1283a12fc82991a90a561e7444a801900361f0c1b7840b044211c41d243c184d2173c8298fcb0c725224331948511e646a444a83c1097d52261348fcb290f1b1c5f7548591be520e134947f2903006427f82c8a8ff09a4a3ec5cf0a5551ee1b3836900d10b2616486b0a8f301b40d98e230d613f2e1348eb18b9e14c26f9c663112a0f0447784be894f002c6f942c9830a06cc0af42698592129c75882690eba5004a3c8fcb0a4a4a14a3d9471139551ee355843b19e951e6544846d08de10bc02c85c30fed3f2ea3c81bb1d62129c134875d280251447e554799d62129c16491c928ef30d44e55299a3060e8a134ceb125322314236846f086209a402c52999d624a64a3b84a7250a3f3c7e5cfcb0bf64902a3bceb1094e0c847e78fcaa5334a1475884a70592472461a86ab00ce01a421888c524813f2e3fa843d0d5d3ac625382c91f961d74a0094770a4a4a142938eb125323f2ca3b852505924a14253875d28023ac4769801113953ac6a0086ab1d62057c0c188c5139551de2538fcb0eba5004164947703763b4c00a8eeca5334fa494c5477894e3f2c3ae82c923923bb2758ceb100213bb6a288eed0a514a6646f84c29f9751dc2539285288a4a6400c80110bf63f2a94cc2c9094e4a147e786af02be015402991a925353f2e7e592990a5551de25383211f9612aa94cc05725313bb602b929a89570c847769298894f12ac25388c508624e2aa3acd9f22dd51ce61a90170d5151c600885f3235d4f8e8d7830e895712ac9f184a69b770d8c6dd4c7197e22f8c5ca8bdb163a2edc57f872b105a14fc01f8c70a8bf2e4458c8bd71766517c57d546f91a651b65468a4b28d72f945aa8bdd1ea22c7aa34cba911362ceaa33c6670cbe1a0c838519196ca46445845421a82e2fc2253d421094d51961a285fca8c3216c91f54518b8613fc294500b968e402c58844aba8a2129c3ae84ab097e130c0378e2328c22314357818304e2057aa31cb6b16720d2c2125461a8a212ac26184a717de1edca304655976a4f0c32a5461a83a12faa2fc53f205d51761ae91c3079551665f88be3172a2edc5ed916f0a7e367c54e44ab91be12aaa28c06d1c464fe2a1bc34b089a1092a1aca8516da2ea459d8e5191363ca2542cbf3113a2f72255c4a70eba0b2444a86ab0d52027480b44a785924a14728938b02ba10c421d88c5202e1aa454284a709565144a18d4311a412a165428e5105924e2c0ae90170d5210c4462843b250a5164a1b94350989516e41688d8a86f12dca1b5459896a2fbc44a8501228e348280bce2309fe01a2728ca85250a121472888c52716112c09c93f303061374229815f24ae22a404e8fcf0d521b7446f942b098612fc037831d0e1a1a041e583d117e2515c4698a93122a2e0480b8afea8af220c5b58b8115fe5156212892d1f4539467288beaa8970d741d05281a5022cca728d44b1ca1514e5e988991675514637c9240a89723cc5f754498df200540088ecc9ca3512447b8a85250a5124261945100de12fc242870d289623d471587bd0f620284305866301a603d45f28b8317e62f7458f8b01172e45bc1f2867d1c223942a28c06f1c461aa2a27c4fd0aa951365f2882d17b9512e45488f4a893237ca225447880a0e7aa22cfcf0d51510e3078df8a88331d450a88d3110e)) (q (ReplayFast.packedGroup 6 0x5494024526597622c445ba8bb324ca2d1aa92c28b29eb0d7ca8b425799560fc4a7a8256a81b5034009551396a62e042499458aa23461c03495098fe253b442e53b1a7620a2e584828b2a225422a85d4f5020134d60378d34a9e30b143fa54e9a99e190a939c06524813de6761918e9613544c14587490eba1edc3d687bb004e542ca7886c7118a149c44a88ef115222ac00583470c86546c0c68097221601648509143005253a409a83671f5a1aac0699425166e2fb441586dd1ef22c245b28b59167e08f495084931b42456a7bcce61151a26b45a892731abe3de411e8d5f1615548ea378e61151a2f645258be12a432a74a8fd3c3176954765828da71645546ea67938b1c46546603693f29b9353b48858dc8aa2f1d7444a5515a8d62fcaa89d51311c60a2aa89c28b2a12542ca8847e98fd22252a88cfcf0a56173ca6788a90c85543e05f89caaa1b0d741f8944b112a07c453c50dd97262ed459b867121b9542e7ea828aaa1353c40244f439e862e2433b8b9aa9e31d7401694510ed23f3402a947b112952561d1839d0812032aa3dc6af1a4a3812145d495051549fe9f88bb724fe44da776cb9517e24fc45db94db19a631bc6a24e3d847a38f2145c28b0eba50c45f788c51dda53c43d587af11f24fa423a852716d62fc45d38b3911363ca4a0b9413112a34fca3d54f1a8623bb4a15828b17de2314225941516d62f8c5ed8bf1105a53c4293938b001611dc09c8b3917020d2ca8454f18eba51443578d2529e154262468f8b1bc53bb61458eed295b1eac5f45369a6d22252776c28b28622fbc462875d295a1ee4776852708ee23e2a83ccc716fd52b6a0a88c508961da43ae87c711e2218c67787f30b86514414e82e900163b840c186ab0dba2dac5f88b39170222dc246834b29b2331aa35d46b1b3e52b2a82cb5b091a2dc2a3fc8d328fe20b4a7c55038cc253f62fb852ca8f71d74134947b01f64fb401c547ba9fa3f0ca30947b079d54065b48051166d53fe04c8038a9fb34e412e806706d20f3a7e3cfc716dd53ee5f88fbd96d63ef4a2c54f996ca12345bd54f5837253d2a7bc49316b153d60d886ac9f933f245d5417f82fe3812885c59f22150cc619882f8857f0afca4754e9a9d24fcaa77c35d07da0e72776d4510a523bb43f887f729da015400b94ef00da2172a79c1831c09523e3f991cb291e2172a78c1831c0a2252214c887084a10a4243861916e9511635586af0dfe388aa18cbef275323945f4449b9762363457c4499882604b2214c4250852121c24c849b055a2a5455a8c06a0172d7c5a38b75090e402a91fcba117364a945c351cd96fe121c5a846098c122d127e5c35116a53b6e91f8edb15050a2e5f7943105163f3c6924d998486037c846428b9b320a2c3df4ec3812600e2304c48716e50a2e304828a8597105453c428b9b321efc5f79431288a1b746cc8269051623149c5844b030604e447c8e050f9247345f88b5316d64b94761428b97de50c4a228d9904d21bfc37d8e230d5e533c02488c508a6239c0c1868b11b638147e5852b0f924ea444a825300ae391c165840506460a2c9c154ef82be0afc2fd86aca9db1fc418d87f6a9d72d4474c8b68995b2ee45d48b3b195a2c02a74c06b10ba5332a73c06b10b94d860ac80649a7f0da49b046099d5a1cf43048fcf0a5652243f892a300aa21340da8fca8c131cf475686090a5e34fc02b87f71a4a0afc94d54e584420e72a71d4331671531ea22938b2992190aa62c5f51c45366613494c717de50c44728d9929621ecc02a85c32912505435794cf1a4a231447886dd02723b0404c8e050896391c8b994c50fea0a745f88b6b29c33b1477988b71f0e109a6cccd99298d537e5e88899167153765ac8493167d536e9de8bf0a9b33e1c21154d78cc6024c76654d58e8a0afc3f954d38e8a0ae43fb54cd829e0564a668058a6d70f3c1e3936b00715346331889501f61d1401c54cf8d5253243574d999f9e1f1441d8d98a99b3eb4032526397722f746a28b969c5f38bc931425787920f1c01c825720d1532e79e8fa2a99306d49f954c797de50c4a2286dd059250ac1348fcf0a561abc02a88c511e204e476092570896391c04a809d298a50845f88e5f151626f45b58e6316a55316a6287c507da524c14183cca98b22543c383cea97f367c46c54bd95fe19e45d354b796da12745aa50e7826e29ec8738132a95b2db45ee8be516aa20b46054b6396c612345bc54899f9e14ac2e786a8a90b2db42468b82a8ff2d9c2468b7ca873083459d54318d8e18227e5c01102bd0ce63a381fb002607dc423886f06450b264728bee84d31e7c13485cf05925224a3f84ff0a025214a3c83390ed214943d687bb1c2650e47e580532862131447786daa8df2f644168be0a8630c4ca5e4fcba84a1214611805927fe05543588bf30dba51ba19cc2691f961b1c5f582c9291251fc28082691f96384c969863f290a51e400d87bd11d252dc262846106724ecc1168403073d0ce61348fcb25a60b24a44947f0a02384ca42947909fe13f447494b7098a0ce431c94ad003600641e09431297d52de3de8313112a4ecc1e05439a96e50e2a61c4b309624902a3fc2690b9e0b24a3f875d0ed23f34363889506da0dac4e554ada5f252b433154bd878222529d9c35f276552463db852aa9132fa4a4882c9290a) (ReplayFast.packedGroup 6 0x4ec6a4382568a5f095c134828b0b9e5494297951706da4ec2a92c6a325a64f8ca929084a7c70dac15b844884af095c00c84ff0a02549c9f186a8aa5b057c9f9914500a644f2a94cf4316da2e5c5ee8bb916aa2ea429f86e706a24c22a47d48f1675549e46286af1a4a225421a91448cab4ee432a54358f5a1eeca1a55218df21bf400a54c78bf6216aa47cb9717522c7c5e98fd916014f8e9f18beaa88b4f049eb4f939f263a9c59a4f939d4e3e4c58c433188c60cc402c53e3a7c623b412b84ff0a020964a4793e30f7a1ec43db801b003223cca6393fb0a62015402b93b528f63b041159445292a52c2a63d3e311524f8c12b84ff0a020964a4787b7298d542ea2994b196da2a14794540f97e6503c72d94b0a91f4f8c476948ea9632f945cb8bdd1772521441694bf1b81523e12b93e308321ec43de87b70a02142c44a947f9c2651de1af93d2a85f1c945f24fb5949a3ed29f1c25709fe00649f18bef0d5e3494a175443a8fe233aa1fc53f0cda510a9f1c25709fe1abc5f78501118a10d444a52e9918a148497452dfa3061102230c4610661442e49a88d286630acc1984d6daa4e2d4a56acb791a1a2d2a432ca350e311f063078d44857f0acc56a82f884c72df46868b4e84b3349488594ed0029095e3e0828b04b20afc12b86a90d5651cca9b8c4b1c4610dc62382f300de52243ae87bb04c5095e15f844b04b21f04145825704d21b747c691af0d5e349421a843710ca23bc47188a9115623b444a943d188e07dc36b83c71ada1be40098323064a4b7c8ecd1d917c14b7e5f6942528de233c5498915166e2d4449a8b7f07a6134a6b6c79f284a2f845ec8d6d23b322cc5f64d6d97da51bc4678a8d14965482432c86517d521be9ff8d6c90cb096414582570f820afc7c686af02aa524402b88f30905098e7098262857f09641458269118a0afca39953706d64b7a15fc2bf06d611043f4c1fb11290afe7c6884684b31f04145826910de219461a86a90d564bf4a978c4b02b60bcc12c87e911c109662e194910b3e0a2c4e5874504b20afa432c86f0f820a2c13493e310ca11bc236805911c622a42e1943e90cb09a414593e323b221bc432826905164f8c4238fcf04d20a2c9f187c10eba1eb4885919719e9476643787c105161edc7e786af086e218c3fa486f851609a473988c510de51da852c85d0f5a3f3a432c8651395403e21f87f690df09a41458e7310de211a742c7f7087e2252437c6a708860db44e54847a35e272a3e0c8472a160a2c13487c127c63a1480791d910dd3a16134828b108e1f049f190a51d0a54ea9f1d1870d4e0ce28ecd3e31c0f224c3538e06a01f211c14582691ce6403a852d4b10b864f8a739c36b1ce5403e3e0828b04d24292437cedd0b863b743538339201e3b7435383392216465c22482bb058201640c6830f10de51c28cbc36d0866019c8ec500f90ca0c3a742c7690eba1f04423828b04d2403c852836b05863a140fe50a5a7c61a9ca928442a01f1d743e08847051609a476e86a7067254a276ec6af086e1fda19cc36b067121be0dc809e90cb1c041b6815d21d651c23e0c8472a160a2c1348c350d521aac97e952f0b86167c15d87c12962465c15d815b186a312c1798865291e1d144e5486582b6429480747c190de211c14592fd05761aac0ad86a90b3e542c13487c11dba110467993b310ca0be276ecc3518960bcc18787451cce3b740095439947a404a437c28b108e4bf415d8c3504d221bc8cbd3b1088121be423828b0d52167c355815b25fa0aec3ae87f323961da461a8c4b28720c3a423d5392a16211ca0a952d03b20a2c134879f2a621b747c686af1a4a2fbca9e8267118a23c421b886310de550400985d70df22fc45638adb17c62e045ed94591166125424b8493232e37c2aa0c24b064554c6145952d06d609a4a98553f8c1e3cca9ebd46f119d211ea9693d7051609a4a22815b2a7254f47e78c110026211c15e824b06660c8aa9ed3d72a77542c3e25539a7ae542c3df5531aa6254de35486ab0b8654d60aa8058aa672d3c2498b7caa630adc220846d17dd54b614594731f1a4f8aa85c28b04d2542c756912d2a5a0dac161801302b61122a97c28b25fa11b4462552daa160a2c39e830f2a570db444a552999ea54961b6830eaa170a2c9c5815d281a0c3aa7ac5f70bf61e72a06c741245109663a0940d04b2004a9ebc28b0eba4f5c9c55439856e07f29ebc15d27ad502e1b58aa2a7af22549d8c36b061d474e1a48b509cf71eb40244ad585060c8a560d439163d2a8e033806900ca518249ad2bb16a118365bd849316990ce6161844884af0a2c134835f2a4a095c2e7863f25a6460c73d90da84af5494145835f08ba4ec4a7a82570c7a22bc7e783a1112a46bc0f889ca84af0a2ca92845d06be190c05f95292a4a190c05f919905164ec4a7a835f04d23f3c295948925460ce412b860d1a41095e37c852d04ae41c4331460da762142c145952508ba53d48cc82690c86522436e8fcf0672461c49a87bd27fe02fc3cf93c12a1632ac5f98de703e21834a05926515462c7c5ee93d716a92a8e5c88afb0cfa2b545608b9117ae2a8c57d8b1923a6517aa05cb4b16f2124ca0549358f86101c10b893511ed0ce66928643017e11741af86ff112a272c22e918706722faaa94cc471395549e2498b80aa4b))) (q (q (ReplayFast.packedGroup 6 0xe8439c873b1ef12b4e6ff8ad31e0d553e06083a4aa9b19a47b58c76aa97550c9698faeaa2b031ca8a554986ba37fc39c873b0ebe3de49c155478ece09a2aa2c9dd123d35b66b68bf0aa874b4c355553d8b4a46baa38d471186954ee5cb853f1771465e21d859b0d612c2612b8bef16121cdc3b995312a7254bc8cb8c23151211bc02c8599235e54428cbc73705e612b48cb8a88aa731cdc3dc88632a6f29ac3f94b0996122fa2a57c4b30962004a584cbf1295e1d7c39d873911262fbc47887b90f3e4b140ae8b0908ba43ec65a86c71d8602dc242868d271a5162584cbe311662e0458e8bdb282a2ce4826944116a62c2436e8df104664dac24284b30962516437c80109613057461a8b09184651642429084a95f2fc45f782570ee654c447887b90f3e2f6c5f18b1d17022ce482694411c262d4aa20c23d1ea20d2462090c8a79b31d4a2093cd22de52ba8dec36d237954c622e8227184554be2d085090fe217e4a845523863e2172a8ad2d30c8d37061af815d1b8230d2a85c6ab0d5205542ca8058a9f7057461a908508861ac496981912977171436d4a1194d6284411450cb907e432a933d267045152e68d28666a24700548349122a967167c41e87f09e7719b479d54a789620042a48c6410c8e0314345547f844e436a584ce130e721cec5848f07a6723c1a92cd08525a546764168df8a283166c00a4f8580ae4962741c7390e76019c7414f078f8e199a6e0c6b10b8a460c678cdc7088e0c641634cb3a58a2252584d1a519e200f256ac6b102ba0adc159803d0a9a0cd2508c2f308891f1e39c873b00710cc65ed8a9d17c5095e134833104ae173c37d86c70a5f1ec45f54335802a056c358433184ae2fbc36385cf0a6252b4134428ba79e2b52134ccb304ae173c29883350f8e238c12b87c719660cc4584828b09fa0cd436684ff0d62495c33385cf0a5e23bc3dd801902be01ac1a1801b00da308c3b4875d04d2142ca8482cd05f2112c00593c1166e3944a379517094e3c1c1a38dc107a20ff4508889b0dce2e6a508cf2929362d7c5088aea8f8f095c2e7828b19660cc458484ff29750cd65f793a917d232cc12b8bef06622c243e385cf0eba1da400d84ff18460064366828b0d62057c036806b066a3a743cf94fa8f8f095c1988b0909fe2fbc366828b0d62495c7c2433591e211dc3e39509066a450288acec51f8d12660138498866332cc14582570b9e0cc488a945111c652ea88ad11517d13f365ed88a516a50cc688a87690eba32cc14582570b9e0cc43dd8fcd004e514400c84fd1c261ac40c2815b28da52e447781d3115222aca33919d21b951de4598be0a1bb4f2c86e546da3060d7ca4a4331a22a1da43ae8cb30516095c2e78bef18461b3447c833128a214a41a294b509fa1b5c35885fd02b6005288ac7b70ed232cc14582570b9e514429484fd0d6206140ad805917de11b44368863222a11ca9d8cb0f047a2d12659c28b04ae09a436393b119662faa9fac36b06da00729d8c2571be64ec414582570b9e1edc82992f927821ef48d48fcf0d8e4b4c31f86c904d2142c3cf86b128da51dc92b8bf328d632ac9fa54778832384c9e992dfa1b60d7c17392dea8db4ec43db8fcf04ae173c8d48ceea78b1c8c67b5197a96a0aec352859f27c642148cb8444a22b0acca59509d807a00e43324d8f8d624f8c842836d202d1bee3d685308a5f1edc298428ba13a0a2c37e86f90df614bc6c782570d461a8436e85cf0d6609a43cf85310a521d243ae87ad0f76545c00a9509004e445461186cd11de312484b93c51bfe370ca53945f9ca250d65d28b37113654029e2d42b2323509458d8bd916a208f49e251158f761eb43cf9115286a37fca8a5115a7fe2fcc3cf8365284a51b49eb509d84ae1b1c88a4e2d88c61112145c52f0516238c88a4dc19e861e7c5da8be117b24ee49e1909c8517095c2e791150d8e0a2c2984c2d9ca2540432ace2d1656225c598428b84ae4454611828b0a02006c00c8d350d8e1b346c7852f0dba173c285879f0ed21eb43dd93c12942009c5f6946f185a50ac16688cf151a27b450c8a4b11de425c1a182f90016033c8c88dc107fa04b406986549b832dfc3cf8bed28de3d0c9e094ab28be53e4a82848d1b822d7a8c8d3c12a464642616c257222a1b1c6c7852f0f5a1b74611828b0f76009c00c86cd0d4609a48428cb506ca033c61688a9115604cc86e540f915613aa145c2570d4609a414551159b1e2faa145c28b27c642141b68d209b1f14bc12b85cf0a161edc3de87b1292246a42988027003218e4364863f0d8e23a488a86fd1dd62254a07950b2a1a23cc07f90971b1d503e20c947ea22b095c29787b70b9e14c436392d30f7a46a43d886a30dba09a4285879f222a51dc479940ea8ef106470994772109445612b852f0f6e173c8d486a119dd31c618d83170f3914be5f482572762173c298952f059209a412b86a317de308c2978c712a423124a1582fb059e4ec436e86b30f3e1eac478941515522b1c56d8be3174e2fc45ed8b951702510c395867704062a4451b8f5d22b2445438c4c4988da3122638c2c904ae2fbc3668c23276254bc29786a30b9e09a42988bf70032142c3cf87b90f5623c4343909729f6009ca09846d210a371c1b280cf082604dc638552f8a5e140412b86a119de2fa2a92d42d174d) (ReplayFast.packedGroup 6 0x29645708c671d4e0cc40ed87fb0ffe14e433b880104222daa400cadb158e2aa420c845d1672356c360891f130a27cc10a43058f3e2b4c3e28bef01162e545e88ba70a3254945f188b317b62b6c5638aa91c4a099ca0a830516d619dc56a8a8d151628fc5258ae118ce3a9c1988d6303b61ffc29c821190020844862896f1fce276256acb6b105a378c81043058f3e2b4c3e28bef01160df45ca8bd1174e1464a928be311662f6c4168adb158e2aa47129415083219dc18281731be22a345458a3f141a29645708c671d4e076c3fd87ff08ba2ce43548d5b0afe1b0493d87dc860b2e9c5ca867706fa2f4428c952517c622cc5ed882d15b62b1c5548e2504ce5054a6d86eb0dda1aac35481550afe4694661845d16722b548b793dd151a2a2c1078a4b14b2306c6b187dd1f020c146024ad5890a35741b292c70d1a197a1becba72a4a2f8c5ca8bd117b62b6c5638aa904ce50543598c23059e19dc60d84851b0a0df45b58ad50d461be437e8c49273d36169de8a21176d306e28c88b31c4a45bc9ee8a8d151628fc5068a4b15c218b46b18c1b03b6431256ac6cb25d6308c2428ad51abb23c46b64ad586ca4b1c84284410d1a1a9456a865e90030d2c1038c1b1aba276210ad0831aa105ce4598e7481172fbc3e28ad3282a1e7c3e5880704ae022c5ed8bd1172a1c8c10a8ff716d622dc0b98e93151a2a2c5488a931342292c4de8a37122a533459c8899069620045d388f1118a2e04723864708961234a1b88630142063409c838300b2361481e94331f5a0c3c57f8ec306d248ea400c899147e146463388010e9d53364038257299a5582400c2df158e2aa41a5820712d63df45308f5d10013a4e7fb8e9282e71b1c0b98ba69fef201c12b8fc51fee533643695489fef201c7e292ec842b1f145ca8ad317a22f6c0458bef100e50543cf9583174e08545b588b702e63a4c54589bd0d561aa409c85992ac22ce44788b81091a50da749cb6b198e40820b9c51915b62aa43e586b318461b3451082cf176e19dc7fb8a8d15162a445068e93146e18bc7ae871902e63dca7fbc8b7198e55fc5c04215842a554a7e2cc230d421a8c23948cda35e27fa239c46d057652d4449844681174ef45698bd117b62fbc36e95832a4a201c3e294150116472435586a90b32469443194cd29aa0c3c04c866681172e5436e9583174e146456d8ac71552099c3cf868f0d66308c16786eb0dda19dc10a8b6b08e6022c1bec48d2041022e45b872311a22a345458a3f141a292c4de87550c5e18b48f6808b111e184c7fb81db120a0df4057895b1f8911ce36e8c23042a2dac45b9583174e2e5433b86ed0dd60b3c36586b30e46146456d8ac71552201c3e582670f3e20ac46688371f5a24944858061180a256c49e8a69131a265c03b88f1170211cc4df89c3147e283451b87550e9e18bc316880101163f7402591f5040e55de0e580b088e708545b582cf172a560c5d38519158e2aa43e5879f0d1e11cc59c834b089a434421189cf0562000c226943709ae07240a450d1947a2764868875488e708545b5868f0016088447894ef08e62e045a9829d056a0d4421584230272114465486b102924e7c2d0808300c9085619b88072aee11b410a5583900e095c36386ab0d5223148e486470b32218c42a94cd08da4fcaac0c2df1ee548061b39200aaff202c46788d31d3220ac2428b531f5a0fcc42b830f0e86168476a557d84a23e7aabdc37b0c65306e28c8a3d18fa306a6adc62f0c5a02bc6ad5573901655ca10ac2bb237a0854187557988ce08841af839c9fef223c30a90c503b607748f688cd106e10ac211892502de3fdaa6ac74529665354009520783fe481a998c01b0e864cc2a6ac83f29a936163a185a10a12361476a4215842a0ae417c54fb907e004a8c3c599230d49d61b694fb24ea0042abbc7430b4252cc8658334aaeb0554358528386be4a0c02c557388ce0cdc15d822105f11f1656987c4aae30f947d151b5919e327c8da55639406558aab7c15d06da53ec65484492adb1bf416080109ccf1d141b58e66aad70db4a7d4d79809e24045038d78aad320d42a2877a9af330143028d78aacf3cf46635565896612c49cf5563980a18140e2871aaabb4b4c97e54238572508a9d3d55d1d424e9aab0c00b1189557e5008604aabb110c22081552aad556e069811694e31d0c5385559847620dc8f6555785760162aaac03500661dfaaa9cc2325f955262cc85d4a4130b9c904553988b213528dac6c70c8e231405091b495a72b4c5f8543d817e191aa14d429044e308c544542985e6203439b821f0016166494d4cb396d2302c5a84ad395a62fa2584ca5d151d2b4e5f79547102e2c24a148ad30e6e1dcc113821f18464a6c544859900152b4ea148bef102e2c2447887b9282a1e7c5548ac715b62f6c5b58b1d172a2e045f18fbd091a20b48b78a8d15222a4c4be89ad149628dc48a8e3d0662358c7f88b530a7208cc1ae943d2a922b4c90d8cb307a21b7457f8083007e3e8c0e58903267611447f28922a87b50f49f8542997de205c58488f10f72551ca0a879f2a7250aca148bdb16d62e0459c8be31f7a123444d882d11a22e9c54986c70c821a0448a903d15fd54e640b87372a721dcaaa6c6b1030a400aa1ec6691bfe55349c687390e7603eca1e555181da00e27bcc35d0ee6)) (q (ReplayFast.packedGroup 6 0x498e5ab8b43168e572c5a54b158f4a2c5254bd3d124c513860458a9709c21b1c45486430d5619040c082571826546aae7cb5f17362dd402f8af289c3022c54b88e3152e022c27095cf05914f1e07d918e85931edc3dd93c128be1edcaa3879f278e203416455d996d222dcaec475faa8e1d7a9eccba5126a4f62afbcb3d17322c847ec8b02abe72da45f68bd9174a2f3c45b8723112e57caafaca871f6d57be79e903c89c3138404595ef0f7a2e945e78b3717b21c8c44b8b6917da22dc1a5808b2b9e57ce5c9867717da2ed49e593c3261157c682a862cabab2cf45cc8b211f92429a270d5d501162a5c4768b6917b22e945e795ef112e1c8c27095f1172557560458a9711da57545ec44e18116101c54b95e52b8e1b2c3668c230d06002c27055f191da2fb445b8ba5284a56245da8a170cda4f2c3e055d5abde57540458407152e23b45e7872301162a5c4768ba5112e2e4c1ae879f27722ed43368cdf00161b2c3548599278d57ae17a92b32bd60e72af7c08b152e23b43e155ed947e31923afc7bb07e21d7c6ff55eb812e032aaf4c207032d4b8e09c92e29933326453a55e7941a18baaf2c6ab0d524694a3355e3a3921aa444a91a50e8a199c99c8038abc30c7413254e780da539aaefcb6d17522fccaeecb0117062cecaedd48500bd54be2e988289fcf1cec3844f7986c22b3444a81f71fcd1d7e3af875b1ef1502629f860f047a0c3a659cbe116362d44a048cb2a78f3d0c5da93b927964f1a918c36124610b2639b87732a5e089c10f929b0b3e0b246f280668593217416455d99e862da45da93b917262d4424e8d08abaf1cdc6ff55cd87e25732aeac08b2b9f22a4ae355299d8629e254bca9717d536c60ff80a128952a5e5ee808b11d22fcc54b808b11d21ef43db8b6d172e54a46d88bb90a7e2f4c3918b1f113a479cae095cf16a9574e34195c6aa53022c3db93fb17a61c8c5b68a9711d2501444e87bd23ce574cae095292b8e22bc24055d391e6022a873c0c508121a148734db18cfe571a187cdb101ba0f741878a1ea40f146466f834712d228ec5048c67240e18ca66fc519073e0e7405081ff19bd57460f5803a9a13227429f8d08ab9f345c6cf9294890334ccae095cf234a1ac435481851f0a3a8c240822b18e64a6aae3d5c70cc157061f895c0ab9f34cc928866728ce29c495686ab1d8616647c286db032201eaae0cd3306ba543444a918f0e863b0a54bcbdd011623cc45495c10f6e38943cf8b6d17e62f945428b97289a2e0c6f18a8d14962a7467b8a96ab9b3fcc90b55cb8dce2882ae4c01901fd571e32f91a525594a069408b3cab8b2e444168b98ab872e8c4168baaab8323a404555bf87aa2ce2956c6a9255a1ac2045c08b17d1224648a8890ab7b4d8435555bb890e017aadcd3e51f4a2edaadbc823043a1dcaadacb73164e36a457655b38bea1692ad8cbd92b5f2dfc5a88e3d163556b65eb8b7d169e38f458c55ab994a23143b982f308fd56a61129492ab4f090486255a59cae2312ad1c4bb11c1166e03680190b36057c35850b395121aac635c2f30306016217ec4872165065e26984d505fa065c63555a196621c8c599559f9846230cacec22129dd566e5bf844d166d56662fc85f50a1201a242cc06d00d621626b9c0991ae61ac42e286aaaa9b47247c2954cab2f0b9c60e554d8b424724aa6933085931cdc164558b835a06dc09a5589a77256245a84fcd97b63f34ac55595897255ac03254b38e6e52caac9c183090156462e286b0ab1f2c1411e8b3285931fcc89f877281170b24045558d9d4652caac5ce3d16a50df645d837cab130d444ec52598d464962ac3c0190b4943fe87f90c4ab0b12dc7338066ab072f743e08ba884b31d0c2d08258aaff2f4c6338ba89c1f057470791bcaa2b014ca8a5525871a3302a89c405026e0a341d24ad381de00e2045cad301161efaa6ac9d722dd53364478fa0a9771c8c6328c170e9d4f763079020a77b190c3208073271549ee15d91bca4770c5c0f98264a04322dc78a8f309fef05740344f15916e3c527f3c2f305de0a427dec59925d53eb640a8037065e4ac43fb85f510b93aa60aa8ea92505138611084e09eff2314a2380c118253a4e1ae8f6b24363d4c37c86fd184d39d611080589b0b4acc96941fd858607f26aec18703120e7a045c08b17e1306e299875895ab20248c3496f90d22312400c6b1031e52ea3e2c36b088d0ea618c844286fb0d2c4b44331814235ea187c9b307650c16159844084d3183c5a24211853a1f720edca3d133e3dfc4ec4115802e032a045cad3282a1e7c3e28bef011638945ed8b9517c620b445981db0d8e23c45c082110dba05cc6f88a8d15222a4c4a68a4b146e24541988cf7176e0c145b5811510d209a208ac2330dba190432386690cb21a040508aff039640f438e8b390ad2322c08e811507522d4a182c6c710d2095c462845d0c82191c23786810052092e6ca952a84232fbc0ed88f10d8e022c3e28ad30f3e1aac3548fcf234a21a4323818104223ef492b866684231b1c3558647012a231432086a908ba056c23692eb086201cca8585910d024d44095830f273e544c12583cc83b7022c5f188b317b620b43e28b9515a62f4456d8ac7155238945f78267282a1e7c3479525174e14641be83050dba05cc6f88203151a2a2c51f8a0d1496) (ReplayFast.packedGroup 6 0x42d414f88ef2c223caa86ac68911613cae5c890b517d9394685a8b6917224f0414f88ef285642d488a8bed280621665468a19275a4ee45da8afd27963caa0afcc7302be216435586a928d657941f8835d2a1a512c44a82171633141c3a3485982be31cc42c83f106ba1aac354889528d6141c3a381f10741216614f8b9127823894477942b216a2164a378b691cc22a3454589ad16322f365e788972b11126e24d8b4c96332e6c5b98af105fa2d1242ccbd517762eac5b78b03170a3f245ab889706a2422417e415f98e60a7c47790b510b21aac3548e531632014c92b815f0cce01b48ef485997220a7c47786551c4a31cca1590b5278230b45f6946f10b20fec35586a91ca62c64029925702be06cc1e483472c222d945af92f12c292c6672888c5030611fa42ccbed1c5e2f3442c911516323982728c5c7104931ce14f88ef216a2e4427086b31846230c45f8e5121aa102468995dd044e31cc3b755dd881257745f655f3912e35eaaeed46f27822da45ec8ba5179e4ee45da8b7f17c24f2c44b866b1bc63ccc5468a0d2c014356728829f117e308c36584e121aa089cb0e50d59ca20a7c46186b311de42d45c895dd21aa2da45f6942528564454a378e61152228dc54689ad151638945528ad717b22e945e78b7f15fa2f845a888970cf2072c1a883db0e62440438c83ad09461bac61f55dd8d6623bc5f68b6928de4eb49e08b7f15fa4f2c8d88de29ca30a7c45f8c230d9642d45c884e12c1657cc7288ff32c3e4f04a2f4e51abe60a7c45f8c230d6623bc85a8b9109c257740ff82231e2a2eac5b78b03167a2e14728834b07c2220419355f3ac162e4485a96231fe62cdc5b4834b2be5588e5c8829f11de42d4b10cbed1e2b58445b44b199e2a2c62b08cb7f091a52aab05c29f184622fc36588ef216a2e4427094252c165844a2f961f844658763b787750e7214a2b08d425185a103c6898bed16d251bca1286551c4a50ac730958915155776aee876eac172e4485a829f11de4f62afbcb03167a017c5c255dd8eea1ce40164cb397da2f64a378cb2ab9f2f3c59b8afd17263f6458d554dabee2f5285ac8ed053d2f365ae8b5f25e22d645b78aeb167e1b9c85a4b9191c60a7a58cd5cf165926ee5e68b911b3a2c62470c95502911e066208780853f0a7cb0888ad2b8d209e0e594d4853f409414f44c797261e9458d429f898e5774b08829f09c222c4341804711ee582c5b68b8317e62a14a268de3151a26b4413835d11c1209e5ee961716aa38f458f44c7abba584414f84e111621a0c47588e9104e1cdcaeb84c72a9a22542ad938513755776812961109c222c43418ba92c1e2fccaee8b6cac370894a775181843e4602b0cc5cf0ed958465f588f32c2158565b386e71e65581eb039614a8132dec5b98b7516822bb45b894091615585e112840723020a6c14b833304c9585639b88050eda1dbca288062ac274a5c1ed8ae6ac232f745d48bb90cd6183cb078bf3280a52146848b9691c331ac470560f91d22faab06c94701c5582e39b88050eda1dbca288227043e4a6ab04c0b7073d581e39b88050eda1dbca28822304324a6aad6c9ad12d61cacad65605843e31627d2d4511c0b53b489f87f691c33e94355485997362dcc5d58b2b15e2123481e8f3d19a5209e7f384e110b25814635889306c6381402a8053030a209c47086a8ac0b1aac3588f850b8a1b6c95a8827031e0e7c449836311c3405c3b6485980da216447081b328f21aac3588f850b8a209c2d296038e721db29eecaed090e2ba2263c7372a9a131a17ec35107b60bf2897c3e3225d446e0ff911aa52f0f4c1eb8aec853f0a7c5f54fa58d623e142e292b5252e1b6a14fc8e9053d3c567d28a8c89032fcc5dc93d127b90a7e5f58bdd150a3c5414f88f309024fec5b68ba917a62fcc5c194852c062ceca58805f081e2c02b01c72316da0fc42038b55163e1e8c71e823d135e2934355877f0a66519a78ac29f11e64f045ee93fb16da2ea45e98bf317724f445c18723280a183c6638a8d151625ac78a835116760fc45aa55ff86a227644d58e16853f57fc14f88f309c22db45d48bf31706521459d805f1a262c02affcbdd27820a7c47993fb16da2ea45e98bf317724f445c18b3b0e4657f63079593998e4ed678a8a8a853f2f7447984812b260a7a671cce318cd31aea35839f07424ed463555a785e60162ac9c4e111621a0cac995e4853f23cc9fd868f27822db45568acb15be2ea45e98bf317724f445c194850e465014335860f198e2a345458a91141a28644b589bd146e3bfc91c864d06a20d5c1ac915901a6150c2a28b55195631b44828903063a256c49184c3202a113c0ca8427053e24baac9c35d0d562254a359383073e54341109592a8d702540c080ca89032a1424050d587e257fa240cbdd2bfa571c5b695fd0d0623ccaef8bf317a650144798f85256a57f445686832bfe2ea41b886690d664fec3918aad15962b7c5c18b9716022d5428c87a106a20f6caf8848104ce3b1451f89ad0e9e319c86482df2b4d3b160e58ec513a228d45468fa309b23eec38f90d51cc2113c22883030c062482240c8ad11e61204a355601868e223c61ecc3d073d57fe1ae839f031e032c00c933901f6215c2968c6d063a01b426155fd8d662f4c5d495fb97724f44afcca21172d572e39185192be1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58a40f3815f2c224874b0f96252c264f0436e8bcd05922e44a158bed2b5e3684885562983ce584490e961f2c4a584c5e69627880e057c69a82c9044a4604132829322920d041ce82f1112641fa5e6c1e702be584490e961f0dba4f045f688b722162f3454556258c1e445459e88b71a122ca2b09d6132c3f238cb0f56239b1a365c17e561fa43a2faab0ed5d72b81585649b80b0a43b057c47488ed1a6a391459d96131956034c5dc8bf3290a48e445b921cac2744545dc8bf3172e183c45b8d08ac232ea4ae3c8ed1749564e11990728e5b4c7cae041e783ce56143965569982a2854248915b0c9a4236120908ca6a70fe49a9472d83ce2dac347837128621cb2979cc6f0f813c464028be489ef1c8c5e941e7aad21b7434792f3110a21fc445888d2b262afc5d08aa117622d9433595c711de2dec22688e317be53e4663915d151a2a2c50c89bd1fc21934212842309ee3fec80a81e71e21571e5ee9593ab8e23bcae387230e562fac478837117a61edcac956079b2e3772ae3d5c72ba7574c5b455c7a6120dc443b887f2b8e3ca4395872311ee2f3c3dd8fa517c157f66848b96ab8f4c24395872310fe21dc47683711e521ef45e99593ac0e2f92984c8e32c1d4bceab492f3261223bc5ee530997622e84307889b16ca1b745bd930917be4f04ac9530991c62f72979d5692b8e4bcc98488ef16d94c26afe88eb11de226c36e8f43261157f6afe8ba4ac17394c8a255fd91e22db41b888f128d21b74afe88e91e862ee4984c34b261157f64788ba8a6132fcc45b93090a7e2e5aaeecb031b1a2d5a4ffc011002a27faae3d5c72782228cafe55c7ab8e2da4ab495c7174a1b74aee8bb51136183caff8becac030b247d255ffa76a541aafec8e31771578e4718b82abbb571caecc8e317d527fe00989feab8f571cae9c8ed16d9571eab495c70dba23a4476889b17062ee4afe8bf2ab8f23b45d455b7946e39fa4b8c01900360dba109c89b123e248c47d8971014e0e0c1c383df042555a60af95852ad1562644d80af0d8218c2ac2d02917dd55a60af837117de2fa4347815f16d623943964ec589923b12022c89b00890676308819ca1a7226c8694a638f46298aa79c8b72ad1500e46394029f67226c7d94165802e05927f5c8b51fd515164518544a78f005c9e3540b86da502aa24c6fd28914d960dd93649be322cc6f84473902a11ca9e2c7a12789528e44e94f2a7431544a5153898e864e22825c89b20954dde2029376a5ff2b6497f528f86d24a3a921c8a3075e038406f93a09d8b22dc762404587c201120cec0210339434e65890d29af33c5c6bc5163914e490a621c8a7188520e645a88389e4320c479049e39136278a30dc8a30c35298e8b18a629e9722e47a54481913612026adc89b1ab510a64478428992b228464a54bb913252ea0edc89903b5129e97584a6a8af21f4a2b5569914e57fa754cea900b15566463910aa4eb057493a53cd9cb64f32a01d3c128053ece1f08fb2a88b21ecb00430f914e0c3a684c6711a114b864639444995b51a46564165a5c205928d1c361188d25fe1f1897e88b71e8c22d4feb913e468a2a2c5451fd5080e44e82029ca322dc72853c786d24f1aa20c3df2881431601190c4a817224ca0550a58bea4292678c35f19e14fde0d893f6a65341a4994536580d64d92982c35f260937c644e8df09c43225c71052b9847a4ae28b0c87b22c14576360915ca2e322648b84d4191323502840c35f21011cbe44e872e9e57227c795551b913e55a29e2c8a32789369e4528da6a9e71e8caac4eff912e3bfa96fc05725bd52ce31f951aa9471cfca51512f8cf644ba9bfc01b26fd33de4518cf6a69b4d340985295914a4a52924c67924914aae00d92aaa4bf1ad492f4ddf8ce6377a6afc3491abd425620c90949f8709747e14ff591363fd2749c3ef1d2505ce44e81728f8319b43e0541f90a2561271ec8a51c794bfe17b92fea6bf18449af4d778e8235da946c73b25194b4633892d09e6b228479a4fc184ba3f0276bc7451dad445620c9114a7cb1324b0952938e7656da8a5c5f7283d43fe0379292a0c31cd48304435886a53ca0bfc1a902fd396e4638e5aa16b13fc8a54ad985ee2b627ebc80d1fad1ba63748f87838a1c62397c495106e235a396cbf727ca2aa45638bdb174e2edc59c8b8117e2536c307889b0696113445b848d198e2a345458a91143225ac4de8a371fc21cb4397946322b240547fd8f109e571b9c0b944e180ee135a14fc8052965057e14f815f09c242d47c395891722574c79595c70d0619a41b888ef16d22e945e790ff15f9574e1ae95c12b3e578a87fc897172614645bf848d17b24954391889d116e2b5c5618aa52bca2d443598c2306a20f6c76295f1059e28fc4d68c671c7a43faac4c29f216a3e1c47795c70d063c547955505aa0a2dc4594805f15dd477e5b88b29207a2bba7c3c29f11de42d47958f4316d22f6445b8f869f4b1cdc406876d1f4a1dba639c44d1b7d2e4639b880d28521dba0afc15f2ba6057c14f88ef216a2e442708c7307fa22c43348bed17b250ac7c3cb6927722ed45bf8b93091a3422728c48d1bc63e1ca1b4c73a16a2f6485a8b912bb22fb20afcc73053e23bc5c890b502be394435586a92bca52e404c87c71bfe5882728d0b509c2394497891df16d14bc61f890d4a3bf) (ReplayFast.packedGroup 6 0x529411291a7231d529640788190f6e0fc48c0948b1c6602dc2e78d2128e552860f38041186e2faa423c5230b9e211a911c0412446079a407c409283d163e39b880f0b3253b4a848dc92942163c358815d2a2150ee3dd84072579507e1af9183230a0e7c11380c100b14f8639b83f104e2330447b87b7100a460483f943a986f0d7c23588e3274e4f8461b88bf0d961b346119531292a46140ae91bd115632d415994a50ee930de235845d194a20844118155250632d484082bd186e13129f0d3a708d60d7c1f8875f23020e74a988ca502aa42029d3c737101a54c477dc77304ae1dba020c0411df62ee297ec2af1f3912b661182bb296a12b4960c6a508893bee0208a9791da2ed2020d21d03ce010454b92c12c1e079c0208a97258220ac5f58bf30f6e513471f8b0f100a3bea960c82b11da238c5f6946f0e6e20343f887f328a20aec1618c24952f2a5c7df504ba10a0b1a54bc041152e2a340f393091146412c8f888a327a22fcc5aa88cf27c20d9467a504b914623b45f693cb1e56235c8258be0a5433e3c5f9524586ca0f1a91cc6e7254147c65f993d12541469e07687c6a1a72c7c3d28b96961f1edc1714a97a612584450c860f152e23b49e5941e952f19ac50c860f152d16d658783df168a4ec41a490c8808316d459b85b5179e01042da8b7e94731b040e3c1c70e3101062da80411769246e0e2871c8e030d946bf4041a5fa48e438085b50caa079c5ec93cb0e46010458d820d0f46246c3e091a718cd246e1ef93cb22ba19ac56b8aa517da2f649e0891b13a228d45468f2b17c2412ca0188d7111228e487a8f730b6e16f489b4a398f4608341ef866b0c1e34c451c8a3b1486291422b8a151226260c4d3864d1dfe36a43bc890123e24e42825c485126a0d9475093a71982308c4098599230e46bc00e491b8f4608341ef866b0e462b5c5618aa50c1e28fc506897d134226b450c8a4b28363bfc8698fe12a36144c05380ad01a649149608afd16a2246c1fe836500860f2c1199390808316d491c92fd279645743358bd90e462b5c552860f2782195413394fb146a4f0c92a8b930c9a14647ae8a17143628f463e89ef0e9e319c825857905be0102a7dc60f1432507e9528b92a5fb16d45d252458692124c1e99242a473238c3805109941a25344d08044a1d714645c947018b6a2faa37fc6ff21d6490425c8700a1d744241b6815d21d51c060ad833900d61c04aca91638b420cd2884c8510582507c3a18c118b421fe237fc6ff2212167c4278c110d623e14a97843d0fe9315e7c2952e8b6b23b459d85b500de01b4474865503ce2fcc5ee8ba917a6458c9f0859f107a315cafd86b328e21abc03481550e8656328b1cb8317522ee49e8915d0c1e2f74391866b15be2b2c5568bf30bae01bc03693c103ce1a3c8b183652bf61acc35f9471106a51345f288cf1e662a34545834d069e286452c9600906b167c41e8cc118ae01a22dacb3b03ce23a441a8d350e1a06d40dc81bb1b321b749e0865517722fcc5ee8ba917062ab45658adf17a61c8c8b18b5511124f842da83390d6634942d08d21211b0db46689085248e027a6ccc365079249141e74cad87920f3c1fd8260906b2cec47493c10caa079c5dc8bf317ba2ea45c18bd327a232b444493e1106a2d541b295fb19821acc61a89cb295e399ca7d8338906b19ac3078adf15962ab424985b50d6630d48e489cb03b21cbc54688d710563b5c02992fc8e5f0f4c4d68a190922456c1d78d990c9916d61e984930cd6183c510908d146a2a3438b86e90e5e235c41a892b140218142da8a09182a55a40029242a11b183c50689ad14323fb4248915b0c9a090c8464cad97522e0c5dc93d122ba2f743918bf32782079c8b183652bf61acc61a8cad151a3cac5f2961f1982272a656c6b3186a2ea435f83650e462ee4335860f15be2b2c5568a0d1342286483b896b247219341a780d30a8623ec48f82cf2a16272ca5783c907a20ff4895862b195953ee0ad94faac3f234c46784851056399ab00c64d0a86240c4fb89230b121ffc3eb55758b3e55d4ac6516397722f745d48b8316aa2ab45658adf27a2124c1e9834922c556b6035815b0d561ac42e28eb51f0a1b6c223818f24ea56b42d2801b058d56b62d082c300c9310e45b8bf283cf079cac28c429e0b22dc1a88f049887079c5b58c43176e2e045f88bdb174e183c45b95a1891a3bb29d7c22523022d8a898c80d28522e44aa387729887079ca184bcd81da1f1c44a4b6385360a5c18882649353072c1ed82fd135244c2171c73705c5079e7b881e724390b2639490bb1206247c4ac844f202a398a0f3d5d3179a1cac391888d111621fc43b888502be1b740f38c432c3e34d472295a117d62d8c1648b91275e2ecc5f39443151a28647f080d31956589cad64b63975e2f545b18d091719568659d95a12c022cd2b0fcc432bb13c464718b3a98871c8c390815f0dba23a469a8e452c2623b45d48bd30f6e2ee462183f106ba41cc8c092bd04c1310e5c1887710fe1c8c5e987b70e5622344458721110a3c4483f91150cd62ab456f8acb17e62d5458f8cc70a8a0f646218a8cac2723b459d4bcd979a48765ec88ed17b92f36ae981e72c2248745e68bb5243a587c0af8d351c8a2cdc5bf8bed195622dc2468cd301a62a3450c8fe0979b079cb08921d176a)) (q (ReplayFast.packedGroup 6 0x3b340ae8ca9010247048f186630cbe46f40dc82c120d147463a287431126438c8e8815d195202048f191bd1c1e110c01580370dfa4e6414851e391864bac4609548a3a33b3401d806722e722a49905161a1c622541b58ea9115222b40238b63005608bc0298815296a3eb4958859f2a460a62871c3651c260fec66087451f8a215c0ae80fb096632a4815cc2707953f1601c803b07953af65f586831d52225466087451d9a03bc0ae8663195214b2754c36b06da3b342d08ea9182622fc8434ea984b23f146ea458f8d063fcc07a8e130df2470433144ad91ee163c39b880d25d612b44624dc1a58252d26d1c5230ed92c666d188d0960f41546a34ad59d7a482254bc7230f42337a075ca871af500d601a88f301d5258e8f1817281d73d3c01ac03501d62ee215ec22527a903ae01a8a96808328344b5862d06aa0d4c871403581d623b45d480eb11d22b5415e80eb11da00d4020835b97e651349114041808203ac4768035057a4fec0f3841917ba0e9c3478e2506e219ac4b1835a95ab03ac47688e9175203ac4768bdd008203ac476803515aa0af49fd81e708321a3c7128bd3160e19ac9ff93ab0c1e2e0c5568bf327a22b2c5f28b551a1e51342a28f33151a2a2c5068a1914b23bfc32687d70a8616248b089f6960f4eac3358bd312c619ac9ff860f17062ab45f993d115be2b2c5f28d0f1e661ffc3fe8a8d15162a4450c8a370c9a45642a1916112452b5607588ed17ba1a3c0f3841900820af401a80eb11da4fec1d388e90f7a31e433489631c4a0dc41add3ff2782183c5568bf327a22b2c5f2944d1e663cac5468a8b143229647f0864d0fb2023c2a181e506b5258e5e98e2506e24ffc9e0860f17062ab45f993d115be2f94a268545119e3ccc3ff87fd151a2a2c5488a1914b228dc7f0864d22b2023c2a18923123e258c4f981e51aa103aeaec80ea8dff10dc3578b19112917961aa890281d723dc07581e700820d7c23586ff0bca2fb237fc0170d9a308c10d94948bcb0af4075804103ce11ac3738035174a19ac00b93c106be117472b949503da464c2428dc1151a28642f240eb81d623da234c39b088d03ae9e08035057a079c020835f08d611a46ca86ff01d60554a4a92090456464c17a848508ba1acc5d2866b15aa2f3c44b8b0714f202846bd8a0918ea2fb46e0c6e709352c1e5e793c1174a183c2048bd924c62fb4a04946f23ca51dc6848b0c95ab0af401a86ff03ce01041af84691b2a11ac0758155292a48248c98ba504560bd422e86a30d66056c3a385050a0e1b5c1f8918f0962034c83485fd0bfe4f0433593cb1f56286451a87168dff00d415e84690e8e079c020846b27820d7c9ea82211846542c36e8d351d7a3d0c5f6919328de121446b8a8d14322e942f2c60f2786193224dd46f11ad03ae1af8cf1088e015c029920928d900d60f380410dfe03ac474803481d70d7c3a282c323a24e6c41e801302b6111c56a9182806b010437f88ed03ce0d7c2348ea90e5a34d437f81e700820d7c15e88ed08d21794ae08ea927f600d439686dd28e21acc6e040358e5a1b740ae93c106be06540758cd1037640ac9d691831c0e02842d491af0d662ea401a860f1a0a35ec29f8a09142a126a396c15d1c1e2c1c35845e580821bfc47681e706be55cc754815d0bca34d416086b10b324a0a2f2c1e700820d7c15e86ff11da11a43968ea90bca1314a38956b0d661b746e0cba917ba57e45e945e583ce01041af86ff11da3aa40ae84070f7a22c40758688806b4f0430791f11a0a35ec01a85e5141231f450a8a332bba3c5c24d88371256280430291368e5b1d0c47681e706be37048b984b10e5945ce9399173080e1d0c1af801128e2167c93d93d527062b6476187f5085e32aa93dd273002205742cf86b10bde45cc3de84070e860d7c93d91bd073e1f94761887104fe31b293dd273002205742cf86b10bde51c48b987bd06be0e6c56c809f253221c4217827f20e549ce25980f7195534163078d04a4472f745c18bd317e62c7c8f28b54a3e335ec5048c75234d03ae05b80eb013d474641f82c12735469e5c191f116a93aa66608dc1906a019c93946ff857a079c6e088e30dfd37060f3804108d21d0c3a2884711ed3136904822b05e646f2423c35f08d6211c93d8ea10076019c032803923a12c1e2cc9182919b20a4a978c4c908f308c22e88131d510af615e88e9294111a60f38de700810af60f38041186e0d7c91194a10f6e469c4668b07057a1cec423815d08d2421440d82271f0a119c94294c128e1211e39d8739139511a61af8dc102ba3b2c6788397013d0af61af91b7108e006c10f8c5b00aa525c23481552506371c15e84c500da16949fc4847a36e211c86a51b780a6089c62d50d5a30601640aa8cf0960f2334a5087b721a9211e40c8846919b010491194a1234e1edc0f38c3727fe1024407918110322c1c5d08b7317562e8c5a28d0f151a292c4668775044a4ec45c3853f143923362e185230b9e2332583c1e7008230dc5f994a103ce010440788190f6e10248c09223234e30dc9ff835f108e1c844588669294a1b9c5838bdd0dce53ec5be8b0b236e2dc2a7dc60f092657f2583cb4f169a2c1c5a191b7905a1e948db54a58f6e0894b0b81292421211e3b685c3108d469e3db81e707e222c434487b707e24604709873906be) (ReplayFast.packedGroup 6 0x1984931907101fe1ac4355806d24c10756066807d095a1b5c01a84a713fe2fb4a37803512fe12c437c86dd1c260d9471287c3238222c4331828f07e20ef458b8be11166233c5458a5917ae231423681d5064607ec37f4bd78ff6230493749ff9c26197c2828ecd03f619841b287c323c622c446183bb0881129e01a8e13095a0fec458879f0b1e25fc2538bec92ff1be437e80132891163e1b284b12495129e32f85330a0a3b34900848517c22f64197d475153903365d284ad00fa00d40669161065d0f061e983d916090cbea128bcf1c4a34a43e18bed116251bc1e8840916fe2d44249832f0dba131c54689ad14962f64a8e877b190e0afa197c4930cbe198429980d3065e0afcac783b2865f51bc4d789ad149a2a3492981939c122f5a066c4ad00fa00d42078d130f3e163ca128bed019a0d7c2358acd288e4f5476680c103fe088461192af08ba1b743fd84c7151a28fc5e78bd9112e3192066c4ad00fa00d42078d1317da2dfc2c794250dae03340c9801b0a0a3b9c32f80d30dba131c54689ad16a2124c253428f98461a8c46182b3088d064e4498bed16fe509436b874703e207ec0c986dd0df21bf4263801323822a3433189ad01a60f041478c230d46230c45f94c121090a3e5bf86af1d1205540e98137051e0cbcaa045b596a2129e15f8b3687831b742638a8d135a1a9c224832f96a22cdc24282bf87a6354a0c9c65f0cc2478c29680f3118601bc2628440819b51bc01a840f1a26163c712889506d63b3406686dd0dfa54842638a8b14b20afc3fd8e57117e064c5f080cf214215fc45987d9026e1abc14e828f051210ec19142bf881e4a0c3668c230d46033c0e98c49065e0f041468136832751bc2638a8b14b22f8445987d6819b0dac766865f0cc2478c281854d01e641a43658c23094e22fc358832f08760afa03ec4ad006a30dc03e88930e721cec86f8ecd229a064c0ae8ba116e62cac5d58ba32b86033444e88b30dba1be437e88cf13fe2a3454989ad122a25fc6b985b492ff057406686f90dfa27fc5958af112fe2d146648493235e3adc2d2844b1042231286fc07d0e761ce44498c37095a00d4341801d21be1b2c3668c23005a4bac65291bd11520b9c3ba50df82ba30d48d786f90cb2169404f805501a1332e111877492ff05741fd80fb10ae027c25884b301a21b34a38475b8e3a332c0b9419380fa1cec39c8893186e12b401a8ecd02ba033436e86f90dfa00440c98d73284a453420888b119924e343cf875b01a62314225897f167a2f7c5c28b5716422e6458183d3069208f433b803f015a437a4bfc4c7151a2a4c4a689ad122a25fc9cc8493159213541d781cb06922b9a8a6c7390e763b34077938c9ae705748b080fb0962027c221818d01a1064e01a84ad00fa1ce439d8ecd02ba033437c86fd00221b744498c370f763afc1e883fb081e33248d7914d0325332661188c3056646f20c9d42502ba46bc4628e23089611bc3ba80d103fe027c0698193167a2e145ab8b03113636fc413ccc92491064e2638a8d129a064c4bf834916662c9c59a8ae70926209a4bfcb2316824924574419392fe064a263c49b098e18324bfc9a1135a4adcada44c7893605cca99419396462d3c5a68ae902e6327c6d440cd8cbe19846b985f10d6101f65d28035112a0db41b583471c2630dc256819324f61a0c06693930dfa01f49fa952124e61b74a1292831152308c351876f189207fc242925d167a2f7c5ab8b2117322c0c263897ea4bb49749cdc4c717b14e4eaf286cb11523d6480b85290d6213f4a33527b832600d47099425112a0db41b58347186e12b4766927b0dba1be4a9093ab0d9a308c3518ca518924e4c2428313078210440ff88b10f3e497459e8bdf16ae2c845cc8b0312ff08f44bf525d89362a344d0939b16462d04574925d1b514e4e01a84ad032630dc709889506d60db493d86dd0df24e4c9d5c89506da0dac7668e13186e4a0c65281550d5e388c7ac879f17da2d449cdd39917b22cdc58d944117c14e665bd8b0b16fa08f46f853938326009c01a889506da0dac7668c371c2649eca9086dd068e12b436586cd1846129c35180cf212e0acc2229393025e12141e880d3284a4e6424d8beca7332a344d683af16a14a0ea9388c50b2a4baa93dcecd0cbe198493184fd0a0603cc7ac86a90d621b3474481d311564e4a0c9c035112a0db47098c370f7649ec34180cd25064b04af286fd00fa4e0c652846f03254e0e3b688c50a464baa960c6cd1846329494cc2230edd4a0e02387bb06da0dac01d8067115a4c8293dc7bb112a0db41b58e131d7e3b3420780cd24c61bf403e80ff0cc613f43b69273994a230445f8192a4c7197c3308503119b41c435844ad806a12b41af8d3319ea22546608847139655bc0ae872d19521bf4a61801121da0b048de918308ce166446687f4895b12b45d251f185e608c28f1c65f234a1aa28e8c31505313fce1b680fb096212cc7cf83ca9d7b03d468d4e0f8d063fcc7a984b1289112b625680351d7a383c5f5516186ca3fcc07a83fd1ea61be4a57918e9c1f45844498ab102ba474465484472ada383a8b0d161112a0d1cae751618d063aa444a8cc10e8a3b34077815d23a21984654956d23793af601a8ebd22c22faa8e8c8c325d616648d75161806a12b48b087450e86011c02491d1115a))) (q (q (ReplayFast.packedGroup 6 0xb746ca83450dfe199c06988ed15a2338c546894d17522e0c580924916751bfe1fd858f0dfd338e01a8e1300fa1ef41fd88b121c60b746ca834511da2b4433380d317522e0c9ff889d289a2c0459d8bd3172e2f9446892490f4212144a78fb524892b461fd83651d7a383a16ec07d11da0b745f94a9584c61834469456196022cec0e580ad023912b65468b5509262ea44d689a116022cec920834922b60ccc6d4823303fe0a5216ec07d11da2f7401a807d0f7a25d447682dd284a011cb0b8b870ebe4ffc2b084ad151a2a2c5488a3715a21b7454a4b8799c62e1c33c8aee99c719dc33e8af0952b26b454a4ad1915a2332256c07d006a1d7c25648cd8cbe19848d288cc8ebf1cdc587880528a2432c74286b10d5e5484016456180fa23b401a82dd0f7a25d402396170ebe12b46d0807d11da00d416e875f27fe3afc33487bd12ea011cb0b9425095a2a345458a91152628345258a37122a1584af286dd152b3c5c5cb8be5170651a45aa8ba927ca3374249872b22022c0459d81cb0692456c8028731094630fa2b0d3ff284a513475a86b3008e338c37686eb1aa62dcc54a8ad116822dc45768b7d164e351c39580ad25b61df43c185610c5d354e5aa880127ca124c26c832505320a6c11981eb163209941a38317063a1102671cf170e321c5c4008b73152a2d045b88aed16fa2c9c3008d4703861cac05692db0c5e15743c1480183962c02131c17304c512b603e88ed10021b74a12807d11da00d4af28f851d6a338c242956b1d0612b444a866729720dac01e86b109fa0554672876c99c74ffca2688d0900305cc5f2475f8f7a25d40238737161e201467a945121960dac3f8826510ce0a6216ec36507f6384c2c787390e763f140ae80fb10ae027c2598ff328e21be4400407d97da0b743af942500fa057c36e94eb151a26b4664d5b116d130de1d78f3529ed188e311838292eb103c68942dd91ee1d7ca12807d02be1b7461b82dd0cd23324671942b17da2d447638a8d15162a444ba8bd899c701f40af86dd0ebe30dc16e8cc9008e4f64699840711522d8c0ff8bed284a2f3c5d28b6917b22e4c779872324aa338a664c04727b2129e3dd8407275d0b7661b875f006a01f40af86fd0dba0b7466484a70a66198c07f855b1b65332675f840727b12d6ea828b5a85bb01f46648c3702be1d7ca1286dd27b231e45f68ba517b21e7c3e58b69179e2dfc8e68ad7154a2d445c98afd1de6225c39181cb07b619dc28c8a8d15222a4c51f8a37122a319c3a78a391fca0b747b94cc98f763e9261bc07d02be099c3af94250dba00d4341840f1a263afc3cf8cc917da2d445ec8c3706e22e94a379425098e2a345258e771c4a555451f8a8b28562da45e78b9317c20d4444b851918ce276475387ff21893326a128bed16fe2f645d287cb0f3e2da45e78ad7154a2e4c7798723112e19dc28c8a8d152228fc51b8c670e9e3d748ac9580986f2dfc32a8ba517b238bc5b48bcf239a566c56b8ac3154a2d445c98b37116e3bcc39183d30a32080c5468a8b152643444d6891522b63ea41848c048ebf23dc01a807d02be1bf437c875f0d061964b10897f986e31b23afc97f004e01f401a8cc92c420fc43af87c311611d7e1f8875f1161332674980f507fa4f1c9f5497f806a01f40af86fd0df225fc34186592c42325e6458c37984e32aa4ffcf9f264125fe1fd807d13fe50ac01a815f0dfa1b744bf8ebf116209447128bed0f3e51bc5ec889d27ae2a34525877b0a66198c07d80f52c42567c1ae945d112a085c3a3952d0a0e1aba4ffc07d006a27fc61b95c10f86325c643cf1516de2eac59e834b2a9930de01a807d02be1bf437c83fb186e1964abe83cb079a224c1b3836909860c641908c1100cd30de1fd803500fa057c37c897f04a230dcb108d3306ba322c66080fb1f8930de07a93530cc60c6419091a523821fe24ffc15f0df2575c39b880d1f4a2254a84954706ce1a843b98c2505e62a2203ec07d11ed13be5f28b3b17ba2c7ca208b54895b41c43e380ff112a01ac0db8e7883f71ac493086aa819b19e4884407d895a01f412580cd17da51bc5ec81fb16a213bc5e78b7f23ca2c6a277cb5117b2227433484ef0dba131c5468a8b152225d651f8a4b146e25d20fdc4ad00fa00d412580cd17da2f6434186690dae0d9470981fb1a522e944ff86dd0df219645f08df104660f3ca5784b12a421d1a4ffcd29006a384c1b2946f17b222741258e25179e2dfc4ff80d30cce14cc8e085050ef601a452681f7151e0f3c5f08bd7890a45ba4ffc03517262bf458d81cb07ca00fc08d894b147a319c0ff820d2b9a2cda4bad46f1c4a2f3c5bf92550ef6555473b8be1174a22cc78b889722024954570889712ea45645c9851918ce14e43a782df183113be01a86830496579436586cd184627fc97580cb0a6613ba4ffcb51179e2dfc5ec925517c2124c19744ef8d06011ca33866701fe01ac0db844527c64b7c015803704ca13ba0fdce1307f6163c1a281fb0dff1be437e86591f3e1c021a2c65b23821414380824d00d107ee1fd858f1c261a0c023866701fa41a40ea850700d209348b941d58d5217f43658344819b12b403e8035019a07540fd86dd0dfa03fc3318533094f50945f684c7151a292ca378e25094e2f3a022c6790089129e5ec92550ef50a3e3bd8bd883f7) (ReplayFast.packedGroup 6 0x1ac9cb81d3115204bc86550d59846370428486a51892434642d90d8a143312c6e08b4318462254a058f171e2a4ecc70986cb25d6434495583350a6642841598311117e0be2818cbd50e4a5752625cc4b1e2a3c5c0138c351686384c44a86ab20620d1c1af88a902aa4e5c45580cf0266432eae78ba49b831b2c9758c230d9a304c15d8dc09a0f1b9c6835031912a1aa435590312815312e44a9553189620544624eb987f63ae278acb431e2a1cf47d98dd70d9630d27d9c7410e7e007278acb430f6a3c5c7d986cd0d9614c4709889506d60db478a8dd52196434661185030d4a1e54624885aa1972d0c3da83350a12094c29990a18f2e20ac5bf8e5d1e862d445da93b927962fb4683cd07247137566098dd49f671ed461a8fb30d521aac818c50302b63f663cc91cb0f293ece3da855518aa3c5278bcb430e6a1eb478b8e13277e22541b68cff269e1e643ca8ad12556094c2fa85a110b53c5e47b8b430f5a1cd478b8fb51fe601bc39a8fb31fb21aa27f9c5f50be21e527ecc6cb25d6384c8d04fb58f2e17e43cc4fb38e6a4dfc9608c350d561aa40aa859f202e3a0a7cfd40b11293c5e5a187ad1e2e3e7c5a187ad0e6a1b2c6118e13112a383c294944f25553e7e39a8c350d560554652876f0eda4e0ca2795d10f313c5e5a187ad0e6a4dfc9608c351e2a542c41193829e2b155401d8798801b14fc006458f87f6163a781d46b088d3af639587d89a4f0d24781466f8c1e19ba673c067171b0db46734b159a4e2c545c64e9386be371c220815502ba4824a4a4b15962a2f2a744c2f5045d3a1606e8aec9747006c7ac4b358e6e0aec80187f6937722244598ba313762cd2741ce0f0eda171c02c426984d22d1a73cc0570b8e3092720d46f11a11cb65f98bdd17ca1cac3964e0f8ee20bd43b64db39b32056cab5833900c93666035806d22c536562078ebe96872d0c47495d9168535ce39c8dfe9aa702b41c341db83b6292267fc03d0072199a64bcb3b16aa0d2459d8b5516022e3e1eb8da896873dc401a486f950a21ba404cc751cbe2fca125d4372bd2108a0afc0f507fa40ac7a9407d8666094414c40358496057c36e807d11da202401a8b42961b2c345f94b4397ba2fcca029425161b397c54689ad08d32db45c18b1f1c7a2d5201ac809284a01f423488ed06e200d4125815f0dba099c3de8561080e011c9d793fb17e6501472f8b0d151a389451f8a4b172e2ea45ee8b6d17062b2ca268b5517a623f441a8f050f42113c73b90c4961b2ea402393af280a509472f8b97151a28fc6998b6303fe20d65ee8bd30e4620d2404c07d08d223b401a824b02be1bf437c86dd07e22024586942b168638945c7921703fe25fc32c88b10f3e325c5ee8bf3113a510a64bca8d147e55fc5cb4b8f8d063a4a5a1c35d07e21edc8c088b10cb2463a586c03500fa092c0af86f90dfa20241ae88ed27c25702404c7bd18f2196464b45618f7a25d2234c24b00fa00d42b08655101252c43de8468901323b403e475f91260f3a2b0c035049601f43db88ed28d252c4234c9752bbd0ea61d48446868b2f7459d8b83163e48ac5aa424b80fa23b45f9807d11da158401a824b068a11a41af88950e421cb2277c4ef17191cb65ee8b83163e2e5ca268be516aa1e946d3849328e9158601a824b068a11a41af807d11da1d7c37f8cc10e5a1be437e92231396490441582c1237a460c40485990fe913be5c795c5161a47945a1446986be22548b083f1278e485c0f88fc50e725434904946b08d10d1603e88ed17e601f4476824b068a13bc67f834500fa23b47098ba91706092c1b293ff006a2a1459d8b1f172e51343038b01170e0f7c01f87390e7615844e5894902ba03ec6b98c75246a366267fc24b00fa23b41a2803522c213be5ee8b83163e2e5c3d284ee868b092c03e80350ebe23b41a2860699c70d247ec460797522c04a478b3b17a62c7c5cb888f225d0d1603e88ed006a1d7c125841922c20d12256c0ef0cc50d165d48bd3172e14649e942dd81fa41a2125c07d11da2fcc03e87bd11da0b7401a8345095a0d7c20389750c0e092c7208221042e435402a80cb073e112c47e4ad1a8ce1ac247ecbdd16022e0c5aa8be503960f6c47e4607808e0d7c44a8d331982181a41ac7a118cd1cb61af8cc11a662254396883500ce01948914607939655bc0ae872d19521bf4613924106660a62256c345284a0b7403e87bd11da00d4303897517ba12b45d448fd89265352256d425008e4ffc03e87bd006a23f43598be52bca20b45808b3b17061b7437c86fd119e0f8425648fda7fe50945808b3b17a62e0c5aa8b97289a02b424995f511a1181e4768bdd11da2ea401a87bd12ea23b43e58ad10dba1be437e8b87008e4fec5568b0116762f4c5c18b55172e2b7c30380ad07c21c8c24983490f42146435f86c1095a3ecc6868457110e3dcc47e4ad1970e1f2c9fd80352bca1acc30346ff86d640c2303caad16022cec5e98b8316aa2e5c56f80ad06921c8c28c81cb09261e847db890f1f66283c301845708b230cc7b9874e868b0b7403e88ed006a2b4402383fb0b1e0d943de8e1321c622c43908d95068a1bfc33380fd2246338c8e181ff0442085c86a85910c0e17f4433829904662f745d48bd3172e2f943d08c6719fe358a671c07d11da2f7401a8e1300fa1ef41fd88b121c6)) (q (ReplayFast.packedGroup 6 0x103c5f68ce7137655645468655157a2cda673c88328322eac59e8b99164236745ea4abd9342474c1c1431b968635bc39a873d0e821cfc4498721019e0c6c03786f90bf601a43cd815d28e23fdc35984c504aa313447b88c321410c6e18d8c27157a1e6a18dc31b25ae1e6c0338b8d862e2e3218dd4c70636339a6e0c06b00ca0db47fb4d6f9ade23cc3534c5398a6004a6b7cf4f0d4d2c267e490ca8d4f033c5a186a70f6223b465c8b0900360dac629801302b606ec66883391bce3ad46258d6e96132d0c06786a70f6232e447686dd1bce370441d8f89066a1e5c299939d046605546fe86fd209630242d08d251e863ad4668836517e63974754888716123c5e5c1849316a93aa678b8a8d135a28647544f1796aa34345c14ea99bba2d1c134864c9bfb2e7c78b92d69b832d0c35387b11bce23b40678dc100d6056c8258c091bfa140c6928f851d6a0b1c8634dfd9686033c3538dc10dfa4d9472e88ed0f62379c3ca8799105608cc5f991a7151a26b45aa8ddd967648345c14dc18f6232e45cf8dc1181200446fe8b8c9b831ec465c8019211932e62fb85fb0f291a9e5a1940d168623dca958ddd019e1b746f38e130d4e01ac37e815b0376019472e8cb910b6434486c879f0f6a1eb429985031e8634943598ea9175640c45f34cb99b8232e2868c8f71c26033c6ee86a70dfa39745a186dd1e2a14cc5f68ea9a8ee3d0caac8a8d143231265da93b90c991a9e5a188952a56033c84686a70e1a22a475446a79686033ca95908d15465184386934f274231c43538c49088a308c86892ea8d4f2d0ca9586a30d4e4a0c28486fb8ba21bea868c5950d5d4236386934f1fb1412e0dc81bb21193fde82584489e2f213416087f9171a168401e4eb3862a0c443cb4dfd862e0c6c3cb4ddd819e2d0c03794f50bee17ec3ca87b5112a384c9054dd797762cf45ab8ddd1605375659b8ba52772202e5e78afd163644bc5c943358576202c3f9428b8aaa1e52067cb43066a23b406787410e7a2a7c0ae8c3505161ac47c2806f0b224342145c15d1bae30d2067cb43066a1ec4067828b18a637540368fb504b623cc2624dd596860cd43d8828b06d623b46ea80ce989701547594b09977239749e88b5516762e0c3268d9722b50a2e5a183350f620a2c4218ff30f2a1ac42a78ff685170cd447680cf16861ec45cf84a9036e12cc0ad8b0927fe12146f38c4b28f21ac4355834706da1acc03285030f2a32444158e5d175237f45f9946911a22ee41458a8d0c1e50bc4b54dfd8f6221843b64b0991da2d0c3d8957516862e7c2548b08866b2d0c19a806f1bfa1cfc3a0873d00d2057461a86b10b8a3c5c7c290d18db60b1c0c891bc9e2f0cd46fe8b430e821cfc034815d0d6217c42fa8735186a171435988930e4201bc03680cf18464bac8de82e711de131499c90a10f6a1e1c45592a7079603b47a18f17174a2cdc0568afca1431e6c1e283b904aa027c1ce88b1014219a478bd3b91e2d3e7e44f8bb49e2f34a432a8ba50c62283c6198b93166e2f3c633820d163537f69148dfc9d270adc2234dfd819e0cd4a958895232e01a26ebd5911bad37565cf84a91897379cad64335866a2faa584c15b16112e7e7ec8c2718a21e5a584cb431bce1aac3588eb50b8a168436d8c09031e0db41d49274866b2d0c62580cf1686503419a4abd8642216a2e5c8b30fae2c247044335aa560cd444a8e1308761aac35886cd0b962a8c28190d106420c743ce45cb887223bc6ea92b100ca43b219acc09112a2e7c21d86cd0d6237542818f14819f2d0c06787b111da55ac2e58abd1a32503447983348b97033c476956b16861ec454f85cb10861e542a7922900d133fe7a18cfe9b1f2f4c3198519172d33fe72e93d117722e0c5aa8ee50c992a7e39f8a838e82272a2e5c8f316861ec419a801b06d6314c009815b089207cc912433591da55ac5a187b1150630245cf8a9f0a060cd4358884502aa1e5c36d83110ba6172c4384c09807600f43cc4b9f8d521aac0ad8fd90a0600f2541d56b1d2620ec7518a8302aa323254fc8ed1f0a2d0c3d887990f2a21148e582c702b6379c75a844483ab153c60440cf9e9e2d0c78b80cf173e0754ab58c5724a22af454f8ead19fd2a7e5a180cf03aa55ac55e8f1724a22e7c62b8a9f19ff48a47c28aa3269e14242e286db22a631c41634a9faad636cc8968015002633fa0eacb43019e2e7c78b86cb25d62a7c2a986671bfa2af40ea4a9f8d962a7c39e8dd715792a7e61186cb1b82384c44a8dd706d6502c54f934f1b1e435478a4b9f986a1aac54f8abd8e7e1d0467f4a9f912a384c1b58531a69e519a067cb43019e14c4449873f0e8201a40ae956b186a4214611428b973e2ebc9e78a9f157a2cc44f1828a8a63033c78b8f9f17d607565a190a100de01b43658531112a0dac1b6940b2b32153c8a081d4a1433ab46e08c569f3f033c7cf806f00da45043544f9f819e2d0c8508f9ea1972eac5cc8b3d16422c0c8978bd4937722144dd50a1986a212c8e48e6700d13a4eab58db3225a0054009803d1d253c563cc8795063e216a067c0cf11ed3b6e3da82530f313a4e9a38eda819f2d0c0678c4b8e7a312c3658dd71f65312e5a18c351f65033e6258dc116862254a05836b068e1b343658dd71e2e3c549758e93019e384c01385312142435428183350d62) (ReplayFast.packedGroup 6 0x28845ec8ad58e7a1ed45c64a1b97260ff430b864b116243943cf88e327822f649e18bed29d61c8c45a8a1b1a12293424295930efd082e1fe86170dbe192c3e594f718fa4e1c458879f17d6238c1058b1b21ca2e4c33893c88417192ca7b8c7d270e0d741fe8a3d11621e7c5f588e317da227c39294c304161d443a988970a162e9484880c511861922105c64b29ee31f49c3835d07fa2fac4718bed113e23bc3a489c511721f2c56a81ff04160e748e285a9001553dea7b9505abb22fb2a7dd0e504aa4c0c3da8125264153de5458a171172185c36f889f11a612146558b9301a619c432754eb86ba0ff45c992d10ce22f6488680d32605481e44b920695ab1ae430b86df15a9530e1f8835d0e921f2c5f587fd0ffe185c36f864b117231f44e2938711de238c8e286b915ab409c34d8b69027211ac1d4844715aa0e728e2cbed16fe1b7c45c8aa515862b5c133891f2972286454688d3238a233aa5cc3f106ba009c5c98671221a034c6558135294f562c19e53878d1e19a43428b93174a146444b86b5270d36c66d88632a94b3fcc2d245498372523a002c90b13d2183c7d5864d1c3600142a454a1912614228cdd1ed18ca20ac8cd548fa2c61c32a3bc6110c1e2eb2985cbc3221a2ed295cc47126ea0162244c329091240d2590c1ff1c0a1c843aa407f818e014c5cc94771606523c5c2930b2942529c5ab83db294a0e8c15e821f164200fc32186b31c964b4c0c2867d03962a9c29287650ed21dac03f809f11ee034c08d8949129a28d438c871f0dba3bbc2ff865f01f214cc95c8bdf26664cb47598870a94b0154a5254a7818e0fc4674944b073e1da40c88648a94b002c5f954a1a616031c02a8bf3001622b41cf530b818e014c98585250c8e392c5f9548f91e62fb2a3bd0cb004e4b3e06384090d0a4b3c09b508d8d523494846546d8c222f226ebcbab177634ac8ba88b11936551a4b9cb5716de2cf4325844d090e375a372c94d022d18661af839f230a031c17a80588a8321844624247848e25cc4bb88ff00c2186437285410c99375e59e8dd7160626b44e88eb6a8c31cdc4068fa528c217e43c4885d234a53b2a30c7370fe21fcc28191a528a21ebc3b9938514d5512639b90030ee6089c10f929b0b8a0162a17c6c70dc22d82998d5972661502e8b186f90cae3c52a04c3db15fd4fe6113876ea7eb1ebc83f53e38446316a10ac98913ee08529f0c50b0f3e1dd29e7c73527094ece22582ad08454ec600a8d20a75f525ca4a53ab82b607ea40dc81b10e1469e4de91a6a7431cd43d58794a7333e14a9793308c1318249cc41f383e6097a9cccb73165640ec57853938e8229e29c1c2250ee94d4e17382c6a4530d74914534784aa4dba914c0f124514ce63a0824f1f694c665d392cd972a14645e852878e6a4a1a961c22107454ade62d822300b1108622784d305a21082957c44f120122ee45d87251b25496e281925aa55b1eb439a8fd8a50700c470d4d6f8e7a1ed46b74c49901a3f5c3b387728abf2e4c2af8c48a4f706cc937d26f0d6113de5ee84f70ef549d604b9142a4e7088c149526f8be2140c0fd5179843e45e2931c73511294986ab0800b258516e62dc85b30e2d49765f2872517a5494e72388c4a4971cfc3a0806699b32e5c5dc8cd917a53e6e1138f9aa4731cdc70752359f5e1aaa915c88f084948a61f783c8a44b0cdc110829aa34f469c59d52238e7608743b75145994a016446282f30edd3b0619b829b05ea21c2729ce53228a569476051e396da2e0c81d8b3a82b305640fd4c01a3a6300403251d38e7e1d0403251d1a6124ea23b3c76704ad469e5b694371705468639f81d50029465e472930917dd45ce1b59142a2db1cd429293bf112a0db46045163a61250c28b0d2ad0b4a07ec02a9256a29b094c3cd514183921352891c35f21b6119c1738446a213140c56750e38e7e225286fc367188d436612a9320a1ab42dc1e750d187be2b92865c6851b29428605086b30c85412e0e98187259940c600c801b06de33024ffc9ff239647426c2c0b90c892fe63429199018a10246c2868508122fe412b88b09f673f3c3fa8fcf0ec21fe2754c4072af137f63b082569bab32e47f986b09adf21348b64d218aaa3f62673cc591eb208a402b8528971b09541fd91cf1cc92af67f985031fb11bee5a186fb04ad26ee98c8a788cab2da475d8b508bdf034447495d901a10cf66ae81d281a32d0c0678d6f0e7e1d0439e80d102b606ec6e040d181a223cc32a80d111da2d0c3d88d6f0e7a1d0439f8893019e0cf437c8a9f002212c49b1433d8e1a34d469085f70bde17ec0ae94710f363fdc7c28255067a43a456c88708cab034447980d111da2d0c3d88d6f0e7a1d0439f8893019e2a7c0ae831b00de211469a83a90caa26ec3cd8c27171926ee32e8657013e0e5c458465598963ad4a9e40d19e9e2d0c6b780cf01a21e1c7d9865513761be4a53928e9377034432a8d6f11262d0c39a8fb30f6a1e1c95388ab079603b46ea4655968603446b78fb302ba1cf43a08893019e0c6c69a83a917d611ac32a478f935a0afa32acb431ade1cd47d987850f6a22a433180ef166e2e948e995ce863713147fb40d1968635bc39a873d0e821cfc4498721019e1b7418d878f0bee00f496b870d02ba197432b83a9013e22c422580a1072e06341e880d102be)))) (q (q (q (ReplayFast.packedGroup 6 0x1e3c546432f97e62c045aa8b3b17062db461b903c850319fc14086430c8a173c295801909fa3bac07f81b90cbd0a0633f82810dba4be4631809326ae00a427e9410850301cc33f88b1081603e4140899d134a31d451b832f17e50a0607c867f1162102c5c180f90cfe22c41e8840b01420eaca298bf3167601cc0238b0116aa072c1a48493070a13640ff8325052a08cc86489b1135a28dc546828087572fcc4ea8a37139a31d4039832f97060a0633f8b0116aa2e5c33e81cb1a1a1c6494f93ff0d6629dc81b40f98cfe23b447188ef032622c44ba8c7907a20fec07c832f05021b3c36388c31eee224c39e873f0e8246a432280a11d86535c63185530dba1c2c6688e2f17da50ac7558b59197e183426383ab151a26847d68ae715ee2bb457588991ec93eb65b48bcf166e566c8e24f778cfe22547bb8cb90e1606e433185510a56191404b93569eef19fc97c8c630aa2026c29593569d573bd45a88c37939a31d44e889ad1142397c7bb8c3685030cbc0c9897511c619fc45883fb01f2011c63c88ef11da45d47158fcf203e0a0459f84fd0aa614ac02a80570052483c04b870b00d60d04676829496b338bc65f8a8d152626b448a84c7114243241d6849d16b118365f68cbf151a2a4c4d689150c1a22842634cbfa832556259fc6630cbe06e4a98428185022cfc29591a91d552cfe02a80570052005c117432f832625d4471867f11620fec07c804718f223bc4768fad0e6a149c2928b3f1c560cbc63186630bee32fc111821900b202f47664cbf8a4a1cd47eb876f1f1a3294411901f017a498c3858ecd261a01ac1a04b3f9c9622fc94c432f9d863a9410c9339049e01ac7eb885b26dd03e633f819311620fec1e88c7912ea23bc47188ed065e3eb4292906501f238ac18dd53d1d4903e683880d31c96230c45f822324461dbc7eb8ecd112603e459f83a906352cfea12942b167e2e145818b3d16ae2dbc0e58d4b197e357a59fd46f167e2a3454989ad122a18327d6c19322ea392c45f8cca9ef33ec46a5432f832625d433f8c7911620fec1974ee3a5d645cc221460d9c5e183259fce6129ba2342306cc37098f2c8c5748b41207a2cfa197c67f2a5a5504832419391de238c476867f0f7622ac3da8f7926ee064c07a8f6d1b7241942fb8aa71e6e425c3858dc309820a241e641938f3e23bc471867f065e392c8ba8e2b20ca030c05c80d300b217442908ecd098e064c5f644c78dfe494a0c9d4251c4a16d4a3789af135a293454684c70dba4be4299877b0c1a064a197c8e3284a23bc33f832f0cc6197c06980ef01e61b747718bed098e2a344d685b5926a16d45bf4ee380a6304c77182571e6d3b8e0298c131dc61c2c2f984731f590cbe02b88e30f3e23bc33f8533234a414c6c291751e6e22fc19794d31d262fb2a69d4d3296a14147664e93a84a3894a37828f1d2650be45988b517813a4e49a88d09beb0dac749432f80ae414c8ba88bf0cfe3cdc8d2853311c650943cf88ef17da3bd47d6946f1bea006c29685f718c6034c1978e25285d0cbe5ac8b7d065e2deaa17d42f151a26b4525877b0c1a2ccc15f8b4ca85f233c6f1942e9beb37d47664fada062534c7664f798f6a22ac3dd879f11de238c476867f29f245d4a968f371c96230c45f8ea904425394a778893284a3de463186630dba3a1c29991a50fe23894a158bed28de554a7bcd4f922ea392c3da867f2a5a22ac46194e511260884a7780471ef23aa479b8aa70f761e7c47788e311da156c03581b904ca4be414885331f5a3894ab4432fa22a0cbaab4d42b284a2fb4a379553285e39845468a4b0ef61b845df55539d8e0a3e5468a4b051d53e63da88ab0f764194aa094f906ba554c72588c329c9554e33f88e311de1eec45587b520ca03ec07e95530cbe0d7471580c72ad2002cab5d4e500b155a61ae85d10a42095c22e8fc50e1648040378e44aaa7414c27e860b007a1b3c2e8806f2402117426154f98f6a41943dd954101f653e497c905300aa1b3c0148e2aa9f319fc3dd8fcf203e1ed4832954101fa22ac47788e311da1b74743870b00de554c32186cf117e14ac8d48c031c2650ac5f68b7f15fa51bca7c889d28862a4c48a8b69207a2cdaaaac8990705554e07d804700520154029852b23520d0400d822f05220f0c44a54f9a9f22ccc5b288d52a9b3cf481d501f88a61b1c80f50658cfe419463155418cfe54c4a9ec06d0372182c97c55319d4a03fc32180190d9e14aaa96c64526ae024c00c952798c653f4331552381ba229c339910c9b0b1a146c25521a5422fc2a8ec8ed17e5138e6e184e31ea5546e1138058aa23588c5ab550b83d63cb2a7bc8a90ed945ce1b69172a9d707fc1bf453d8a7214f460341c78d72071a139c273174d4d565e386b51751237e46f935496632cc45de861129871ad492654b9933e276483a837f069e529e47d8459123d47be39989d8a38b2dfc1e9834911320e0c4cf89cf1d6e2dfa724c6b50dbe2f645108b928417082c5f54a1b86ba0ff484880c50d0a484c4588283051a0f1c72494a7026d082e1058be106ba0ff436f87491436471447188ef17da2dfc45a889f23de2a3450c94b8a3df234c66388cf090a2da44158e671d4211ac8f751c584162f841ae86df0d0a2e4c5d286b5144230a45ec4a1b84162f841ae86df1726286c3428ba50d6a) (ReplayFast.packedGroup 6 0xcb41f8871123f2011c3d88ce90cfe23b4474866906ba1acc479932f171a0954981807d090a06dc98d80d309864ccca38879b1dde14cc621cbf317724b6444f8c6f0ca51c4619683f111da23a41ae87b119d21acc03f93550e22310c5c693030766026498d4c4399d254340908ce90d062ee49aa85ef16da310c9fd866906ba0fc41e58cab04b6121453c80a117522fcca4f880919a62a1c3194711865a0fc447693550bde23a41ae87b119d21acc03f88f318d60ecc6ec87110cb21bf47e183ca9bb31acc19683f106ba23b49aa85ef11e631ac3554cbb94f2024c4dd471186ba0fc469a8e4520e632ac12d9529003232ea1d9d3030d561abc32c85f30a9100f67c4855100790cb61d9840711da1ec463c87110cfe2d549aa85ef16da0d444748c4311e6203c4ba8047244a1acc56f8aad15962c045c18ba917e60f6c0e586bf0d82228470b8d0d11a2393436e882b1c9e08cc7e883ad135a37645f2803d0b420cb2727c8ed0f620a64948879b06662a7c2a991772651385e5c18a8d152626b448a91651cde13626ecc9d1151a3e8c468844f2a891c461d988ed0f6231e4474807f11e639746ec868527f64d542f78b6d18862d545f9949f19fe4f4429987109bb323b45aa87b111e60ecc47488ed18f219a45dc8b01170630c65f993d11bbe320c68649659a1e368417e43b391d21acc4b288ed0f6223cc618901b07a210245808b1f17062d541d98a2322ce38ac05f8c471d99363e63a8d1e87672fcc45081cb09264f445dc91c70ce603746ef8cd3139a252454684d9023626b413583b299072a344d68a191a152b1639f8ac4986323cc4b288ed0cd21a1433f8c311905342e7458e1699072c0458f8b8316aa2fcc9e88bb9172e320c0e583db007e03748e38e6c9863259433f8e5d0d0a19a43d888f311da01fc685801b0e7e430411585330a9e015c17a80c91eca20ac5808b8316aa2fcc5dc83db1a0e124c4478c309a171acc68587410456015c295950f0c8d342e79691e903d60bb417a8e4f21812b1627e90c092cb23a40dfc8ed025b1ec40968d0111e606fc387d3550afb2c045c18b5517522fcc5e381cb0cf21b846ec8d1e837f1ec4479807f025a340451185ef037e00f42be8b0115be2ab45658b1f17062d545d48bf316da2b1445086791d8a2e5a2bed3ff27f626b44f68adf155a2b2c5808b1f17062d545d48bf317a62db492e867907b64b9c450835112d641fc2518fdd047230145cb88090c0200fc3d3857c807b1ec47c4873d1a66379401e41bf8f6223cc2f7812d1a022db40df894d13da1ec4479807f27f604b46808b01163e2e0c5aa8ba917e62f4c33c8ac5039622845cb8809007e1e9c2bc857d023a14cc38786270e233e2492e8f04837f310c40789d1151a2d545d48bf316022c7c5c1848915962ab456f901f1142393422786370e2104b673485ef00fe23b494f935511e64fec55b8eef170604b45d78b9b17762d1c6868f4317122594546412d91e639a42f78eef11da342c5c1929f1cba2fcc5aa8d0f16022a4451b8a8d143228349aa807f27f62adc2048f43004e193c38c80d3037e04b40508d8f1751342e73485ef11da4a7c9aa88f3156e3bbc5c18109275a39740e58719146231d47bb8bbb1a162d1a7bbc109275a37345aa4e699eee39a27d8cbaf112e2e6a7c8c6b51b993dde476949e9cd301fc3d888f311da2fcc5dc8f431cba50149fd880f0dce334c5468a190c9a14cc7c48b5524ba3c145b64dd38dce334c6378aaa98ff111c22081b321d92ade55b94771735203e7e3911529b920265cb851917a5073e5a4849316ed01fe03f821f0f62460439a8c5b06c2006c4569497039e0c3e0638642839f1cd462c40cfa7a2397a03fc7350f623ec403f80cf19d20fc41ae8b8d061e3284943855109fa153c12e8689004e1db49d881cf19c90c3e7d888611ba5033e7d8880f0aa23ec440784fd18fe1cd43d8876d10c24a1c12f823311da23a4299807f0e9223cc1b887771012406c1e884091a6a0c3c0678fc8861f3d0c72e830e901f1cd43d893a11eee40da404c7b11f6201fc34488ad1e8623a472e88ed00321cd44798c7f161e1db481b802727fe339440c88610182203c943825f00d634d4083812d037e496c9aa8eef0e3220245184ab7a8ee39a203fc8e911da3ec439a87b1236e23cc830852500b22c3c3b68aa7018e545403f93ff10c219a433f88ad0d0a191c7778ca10d662b642998619073e0d7472e8e5f151a2a4450c8a37162619343298617156d2c4e5798dab16e90c3e5f98bb91f222d245ce8b1316ee2e2c57a947709260c3a7c8c6ef0c2e193450f89b317062d542498f9107653f2685f8b9926222d5c5dd8fc916063f1c18750bf97722d545cb8b01163e2ea4a42860f061d41fe88a8ebaa06f1cd485f93a08a5314a43b6502b922a407e5808b1f170655c45b64fdfa742210c9564fb18f621cd46f28c089f5b48dc08e4dd390761cd43d8876d298a2114421907f236e13f429180150f32009c02c825f19d20fc41ae8d5d1f5a374c51380fd037632aa7d6c0f11f59073e07881cf1f5b03040964f798c7a520a6e9cdd30d113dde430907e9ecb1e5c4388eb304bd3bae3de8c789d57501437f93fe94ef0ff47b68fdf01ea36e41b385f7098240aa3c7c349089a3de2306d085248e110a0d4c1890352074a1d5cd0d0926)) (q (ReplayFast.packedGroup 6 0x366c4768fe30bde2f0c5da820b179d36ce5ce8bbd175a19acaf94d9b9a020cf4146802699f723bc5bf4c6ba5de464a144cd01067a486c144802698371b8466345b98b7218b20e6c80d0e6e0732587c7af0e6a1e6254fc2f1068127b66528823101a11bc740434598262312193c6b50c220c9a00ec011273d005644f91190dde3d02009c20d1b690046009801500220d1400e49cb81ba377c7728fe091fb18446cd8d1e86b71ec47c4434591da4902197c05305764ac216bd33518210a064f68a190af638746034263880e00f2096c2630e1e2d0c06895df208e098c38780d12bbe2d0c09688f684c7098c16b88f70f62406c7bb8a9f0c85098e1318eeb11ed098e1408a8317062c040e58b5507b62fcc24988a115be2ab459d832f0692106447b87b7116210441338fc717ba0d144d68ddd057e090412180d318c61b741ad8be5289a4ffc47e82630e56325422b84591526296448a84d900ee264c4ca898525fa24021add065161d0d165ee8b3b16022d5424989d1151a3adc68f916f08962f1c5f2835b06890a0614088cd881e1cb667d88b088d34194322435b89821bf46d94345868a0d6c92082c1237a4d5c07f906486b717dc466428195062fac3de8280868b197c33186fd0df241c4834855b07510b5e5ee8a830cfe2c045aa8b8317e6228458f823d05ae2cec208834517d622c44d7879f0f6e24445cb8bd3007e4e4216bcbdd16aa2c7c11e8a830cfe2e0c58081cb07b60b5c1ad872d0e6e33d48b38c6b0a4a2a9a1adcbdd0cfe2f4c1ad846906be1bfc6608fc9139602fc586c6450b9e38aa16bcbf30926228444493ff280a3aac1d6835f135a33d466089d11396135422582d688d32c7c3d18b55047a2fcc4508b0d08d21b744d792f9149a306a7e4c67f23061bfc16b89ca9eef2a0c33f88b11f8e3ddc2088a230c8a01fca3e4fc78f620f4447984071f6e19fc7bb88e90c8a0cbc8b682809f6f23cc7b24f778f622a7c20388f31eee0f44474832f0cfe2254a0e809726ae1494140432f97e62d5459d8349280a0cba7bbca9f080e23cc39a8f6511d20a027b2c8e915052a7e54f80bf1e992a7e54f8f4d071a22527a6c8f308212a0e5dc8b010ce62a0a5ccc35d25792e2e07980ef18a600e25adc65d03723f62594cb9916522dc43108aef16b603445c586111d9b1ad4370924c815702ac3184ec584b632ea0cec8b5033a233a0dfc03d07e206fa618c67f08124b3c0628c31026604dc47790bc867b10241ae8dc31ea606b419e4e9f8f6a0d74995933f171939be39a8ca11cdb4aa43cc4e699126460c86d8855088e0ea43f28e9e981303cc99942dd97fa154412a87af0e6a3ed49a3928f18120d9c69c928d05b9393e2e783a3292e18fc36a4e4d87f63afa417c585105e1f5a70bc5250c8e2b643b94ae3a2c62b8a6f3ce2b0c8a149c36c4c6b9bca3f9c6f38ecd0a4a51247fc4c4d9e9a2a42618c685259e2fe49b891990b9e1b6216bc35f002e02fc16b86450c8644f42e78a7b80a61b62196d52315ed0b5e6268dba807b23a44768c31188623a44768bf31cd200f43d888f3007623b453d807f27f6393c80d8c311a02011c5d486dd0dda1bac5c18bd316022e5c404925d17ca52145b681cb05ae385c1968e4d142631ac8154e4d96da52145808b8315962b7ca0286691b163edc3168de31cde223c5458c05137a0aac2114c6b9412284c63a89151816135c7368b54865b31ac5b68b9715962b7ca02866908960cb460282ab073e02843178a0914ae313c2bf86b09c2f1ec447988e911da29ec7278b8303962db4a42834706ba06fc5aa88a118160f6c70b432d96da2e0c22784511602072c5568adf0cd22404301871f121e28d47268e6e85af2e0c58081cb16da52145cb8acb155a2b7c37586ed0cd2232441989dd180a264c737890f0c5e180c5078a131866254c48a832d04ce0b5c26b8e8b88a24aba16bc07705b60b5c3ab4e6f92ae2e0c58081cb16da52145658aad15be501434786690142029405581491cde18b4af88a13068e0d4448a8c6b073e0e845aa844b05e64ad41d9901e9cdf276c44786131fba0ab421589c3146e1c7c30189010b12113c8b4403d8f6200f2736c25524f139a647488ed27a230c2727cc3114f623b447485ef18872fcc3708bc6986323b453d8ba9186201fc4768a7b0f62406c474803b11e6310a726ca0d1b15310e9fd866917062fcc5e98bb91a022c045cb880903961c6451a8a31141a31d46c5862d198e18445b685ef178d30c603f88ed14f64fec3d8901b0cd223a401d88f30c962e0c5d48bf317a6527c5cb8809113e390c5048a0f18fa31d450a899b186628cc6638aab0e2e2db429985670bde3e2494f8bc724ba2f9446786990f9e1d3a53dca7b203619fc8fc866911da23a44798c3094f729ec8fc8047203619fc3d8866911da23a41ae932f171a095498184850e7a1cfc14c80d3216e219c3cd8533229649bc7778c429bb3227c90f4d69890a371a53dd01b0cfe47e43d8866911da23a403f88f314f61cfc44a835d18632ee4541cb01170630c45aa4a7b94f62a0c53d91a318110a2e88487111fe60a2a388c74123a6492c03492d6865b2c0458f8b831ad22e5a01dc32d07e201fc3888dd914f600ec8e98dfe80770cb41f8807f0e22376453d87b119d219fc8fc835d020225fc1e5884304b600ec2a78ace9bb3) (ReplayFast.packedGroup 6 0x154469f449b8e0a1c0c00e4033914644a2018c031006647fc559430d919e0c34469430f8c221bbc79d42bd8dde467205dc4bd003900de235835f006e005c00c82bd017602fc1cf913d115a015c141c52b0c8903ae03784c481770af424d8485208a0c3c3bb84ef006e005c47688e311de157c1af846b175a0284a3580930752211c44a80eb017613140368cd123824e0205dc46b0abe238c476803709de0c3c15e9045093612145d680a10126005ca3588470176304c22e86b306be1ddc1f88c6d2b820e741418c790cd22fb4502864891af225c54b46498c322a345488a0d146e1c645d281cb0c5e2bdc28c8aee8c33227430c88d281d70d7c3bb864901d60fc463695c1073a0a0c3448c78857b13bc46b8bd5156e157c9d688e3061e1ddc777846b06be0af44768cf527364f225eac46b06be235c2778037002e225467a8847013202541cf8bcb915a4e32423c35f08d6111c678805317a90c3e27788ed11c623bc2af835f08d6225418788d70e6a33d45bd8af917be2e845df946f039619e435a86e1116a1c645198a31138a31d482f887d027235a2187c30f06be00dc44a84ef002e238c2af846b208a211c5d680a128d602ec2238bd519e2304c39e845d15f22f7c5d08bcb177e1acc0e586790c22225c370933c97ab015c17586d508b92eb62778037002e0d7c235913d00ae014c36a9260908f126c01b84ef11c623bc1af846b017e36ec33f80f90982543490484c5088e01bc04c91b2861f23b41878bb48c932eec5d688b51dde4eb455b8b9b1f621ad45898a351462283463a863111a6028472e83f1073d0c3e01b88ef061e235c324884716f5235e01b835f08d602fc6dd839f044e22b472586428c9311ac1af855f006e0c3c00b8649073a0e7c113946b19ea33c2324c46b06be157c4718037061e0af400c801707e222ac32493cf1cdd211e39a8de4861f238c2778eef006e23b42af835f08d6411424d8485061e2f245818bd50c2e072c339884717561ad444b8dcd0e322d5c51a83f1141a30f2423c673017e0e7c1f888ad16ae190c3598dcc89df00dc00c801711c623bc06888d7186a46bca1e88471f19126e01b801706be11ac65a809525be44f2187ceef06be13bc18783f1073e126c83d430fa75a0c3c57a8b9d13962d22277c35f017e0e7c1f888ad0c861acc5e18afd16a219cc30b8dcc89374eb41af830f15ea2e745df89cb16920fc41e2932b073a0e7c9048f02861f443c5488a37174a1ad438c80cb83962bf201bc8ed0abe0d7c23584ef08ba00dc187849b073e032ca358e57088e1f9444a485d8e0e51923b1ca0d1af503ae7778ab7275a03ac5ab8bab17923e4458140eb974a1d8c5a48b4b0d6a443c44b80ea8ec7272c57e464995f219245ef449b861e00dc2f784ef08ba23b447188ef06be11ac20383f10936525402a80531cd22252324cbb11742272c5a64619916a2f0a24dc35f08d60bd4904822b2326111c63f88d5003607c40d980551cae13143fc806f0b450c3e18784ef08ba208c406846b006e157ca358cf100361cec918821f11563162187c35f09de117487d8763112900de277845d08d600dc6528821018e186487d88ad0ed6192201bc85d09de117424d803708ba23b41878825162b1744320430f861e304a01bc8ed11de00dc2af835f08d622b4454839d0c32011c0f6920910260b1c18b829889372174277845d11da238c477855f06be11ac8c98447090a06cc58a839f0c32457c40985c70ba21aa48ba8f370dba34d438688a9098a531c2fb8acd112a3f1483d8acf0e4208cc9e08bed28de126c5468a4b17b22f3c92a877c962b0d7c22388ad10ab190432185d110a92176277845d06be11ac02b805305d6208c30c88d5115a3cdc8d4889489df23b447188ef0abe0d7c23588bf11ae4b7442e8e4b0da23aa415d82e7056e0e7472790ab07e222ac6358775112a334482285050e7e4be45ec8bed179e2c5474992650a7e13ba42ed3af03da0b9c8558d9b10ba36ce39c88949b3742ac0658059073e44f42e788ab2c05235e36380d090bb014c0c7913c8abf0d7c2358409073e02dc1ce8fe30bde030446a81ed21560b9c02c88ef11c6157c2ee88d71dde3974635806b058e304c2cb87430fe220ac42e88cf10fa22d40e7485d951a28341af846b08120e7c0608fe30bde02dc46a839d03da0b9c47788e30abe31ac03582c7182642ac3a1805908ba173c03688ed0b2e1fc442e8d9b11521db435988d7014236cc9c38bce9b37439464d920898d70d7c0b083a9098a371a46bc35f08120e7c05b80c11fc617bc34188d700d20194385909c91af0d7c44a8ee70e8603cc0b08cf091ab0d7c2358c6a8bbb238c7c7455f91da238c5f6835f08d610241cf80c1073a3f8c2f780b71cb60b9c02c81ed1f8a238c4778d9b1dde157c6ee92090b1e0b1c3a18c131efe165c3f8882b0bba371c242887d91ae21f446a45dd8bba48a40b04e5b86be11ac8c98447096605826eec35f08d610241cf80b701823f8c2f7839d283e0af410f8227194a3f1422e87390a4617143b687ad1cb6463c07881611b8e43a424290cf0fe1157e204846b1fc617bc477835f073a0e7c05b8d9b156e238c77788ed018202845468a91141a286451b8ddd283e087c6528f431f8a117439c85230d661db43d68e5b247e157c3174ddd88d623bc1af8409073a))) (q (q (ReplayFast.packedGroup 6 0x2aa456d887b10f221d4045875d19de2f141398e4f17c61b84225846b02e62dac545848d1e9142ae40b8f971c661dd47ed877317b61e7c04587b917c64b145e28b1d172a23945f886e1105a3b046f88bb7046608f45a9921b01f61a349c650a98182426a84ec0b721370fbc1cf4e4f9c9e2312844c1411e36013c2c38a691006372283dc82327f141a62998bfca0cf58445d350378bf6523a815c6e10eb5407e09483a4a037546c1ce4fe98dce034c6ec4f398e6e201479c4fd98dbe588a7e2c7370fee381453592eb00622a227d8d2eb15113e3e3848de500c93d1e39e87ad1f4a3f5c406803725d61db446294510062018a788c7b512e93c3e0ff922e9d8321dc4398cf71b3e453a757c7ad1d0537364c889c29b9321cc43b85ca9b4b0db40324d2f84aa1ecc7329303036e473c999931b0e821e6c07d80ed262a011c760822f052d32c61fc90ee9883006c3a08f2c984b1d943234bdf8e6e1db43b78e0514d62eee85a85f50fe52e8e39b86ff19ea3d641b6852500c92e768b68f58816b046c08e808501692df67da87991e5a513c5d1478b8036005cae8878b0edd20f641e883f00392d3644b912b070a06941bf834f08b2428a5a4c3df041a1e8c3918897147a267c698941b22560e142dd85131112223c44194b881d701b40754b4586be111a597cc411b4d2afe1a890891d752ae63f985f50fed2ad64258eae9543349c686491d8962247254dc6850812031409949ff8aa632e497c49f98df21bf432b89ff229a00724f0c06d00de130a4e5cdc90b8645147e74887981a4c0a369ce3514122dfc5b48c75198d16b627c8f11167913e67a788c7166e00dc47b40318bde1b4c01b88ed00622cda0f1c7211c2500c60f185ef0da6238c4768f8f006e1acc0188bed140a16b430884f88b5b2ddc57a8fb10cf2072c44388810e3228d4518894d18ea49242d688d301a60d941fd91108b5b34345a4403183c600c42f786d311c623b47c786b3081e1a0c75f90e50a7628145f6453b8bde2fb45e188b50a762f6444e861927ae442c242961f06ca34ba29dc89b151a2834279cb931c6a2f3a0f1c5ef2b8e1b4a018c5ef0da6230c47188ed1f1e00dc3598eef156e00c49d694a909e614ec5b98b9d17363c3c5788dcd0396078c5a2453b9dde13e65bf924d15f913ce9d68ab716562b9c5978b27165a272c0e5889f1646078e38c8365146628c44e28c75139100c62f786d311da00dc59b840f0bde1b4c47681e3006243943348ba50bde1b4c4718eef11da3e3c359841916a22ed45528b7f15862f0c7868bec8063078c01885ef0da6238c4768f8f0d6610645d287cb156e3bbc7a18b7f176a13cc7e28b5089e72a8455f8bbf169a3c345ef4491888e11040d984c483c700c42f786d311c623b47c783650b1e078c7a18bb517862fb45c98bd91e5631bc8ed40318bde1b4c4768f8f00620d942c78ba503c617bc36988ed17862ed45f08e4919ea2f3a0f1c40f29f500c62f786d311da2e942f786d311da2d442f786d311da2f0c2f78f8f0da623b4471810900622a2c5bf8d1f17d900c61a4889b0bde1b4c4718e5d156e3bbc7c786b3138a00c454d8ab916ea2eec1e988b50756276482f86991b4a02340cd80e509f2078c7a34031938a31f41a484190bde1acc7c786d311c62adc44d8e5d1dde230c45f80370cd632c47218fed2b12142c0188ab5170a2df445a89d920be1a6439081390afe16b43f894b50f8a20ac612801516f2038428c89e0806310642f786b30da623b44718ab71cba3bbc01888b517d900c61e98c7d0cd656247f6889b1c8632c44e2834913b2417c34c84f30b5a3f2451a89ad14321244018864d028e278429d89f89f931ba438b81470bb227e2786c3491136229c45a8d1f11fa45741d58a8d1516278c28980df143214647864fc7951a347a5a4cb4916462ba4598c61124992ca65988fc716512cc657b8b3116f13f1e59b851915fa2dfc05681cb215218ba7e2c34911362fb47998be093c3271444d89d920be13cc0a3895913c2240c83a851e9f632cbc5bb924d15e93e46395834911722c1a7c7c5ef11de1b4a7bfc6c916853dde05e8064971f0d245c74d5da39230d40324d2f90ae1f1e6608064824346041ae944b1a5e463c09080931d86470c3e385250ee134be39a8d2f0ede17448bf41d19aba07423e2c2c30f893cee990806b13fd2d6e3318b5b0cbd3c663b7876d044e149c02c4f03803a097ca7a4ee785ea08aa772ccb91fb1192639e88490c923fa276ac4a908813aae9a78ea98f2a566478a4e93a69e1e746ee8c269d032fc45db8015178939f63cb8fb510b539a607d931b1129396e47888ef17d138a677a88ce9bbb06ec7144aa38e7a007455e909a8677224c1b08363154501a6871806480cf1ecc19d829280cb01940348067003936ee3d98be89b372fc457f8bc516a62dac5db86ef0c2e39f474c4d1d808e34720a7c14f0d5d35ee12a87b319e135a644b95ca90872114421801c9a7f1bbc5e34ca99952167c37c86a9030a212c39e8ead14de5634609952e99e31cf48334b8995e62c445c48b9b225e2eba668c73d1da931ae0928046987b533c9d186ae97ab0fbc7a94bad902e33e2559c1eb04bd2a5e8878c6f22311c161038899000606941c081771e311c0e1f695791c961172324cfd10ff112f69a382dd04aa2ff462881b70796) (ReplayFast.packedGroup 6 0x182607c87350c1254ac595937f00c92cae30488e3006e03e43dd80310e6a25d4476801b0aa22b3c70987991db62cac39a8f47101a148c2e68e790ba92cae898885b00da3802304c73511de1eec4ba80f911da18243cc8ca11db62ff462a80471f4a219489886671c4e467c032460991da03e43dd89750e6a154462c81ff044a44f42a98deb008e3cec1e883fb0c1238bc0f38b2b2b6a2d746d48b3696bb2ba45738c7315d52cae4768b690c1220ac471899f139e267463a880f2bee302c07b460983ce2dcc5958b5d089a18246628e18a27b03e439a87bb0aa23164112937f00ca25d412a88ef11c623b4a9593d8a2634db4a63512b86ba0d8c9a78e32a25316148df511591320d2c4b64df78a7e37dc6a25111893a2afa877c487157d438e578861115e92cfe32f8663167e06e47528644a19f38945e089d8a02719dc47e4563913226bc5268911135628f4391823d252a08349c8856320252d7e4078b5f15e62cb45ba8b472a9a3432860cb6f160654445c248fd8d6a23f285eca75198a40f285cc6b52be12e265c48b2ca157027c03244c7806a1abc35585f30b4a1cfc71340f7898e2d5a01cc0f700712f0697b8b67117a2f02844d46d1755407e24e945a9fcf101c1cf4c0d8f6a30327a4ce8b18093aae0d2912b294e0dfa74ed07322ae31b2736cbed16d22f0c5da86ef198d38ce73687949bd31dbc3ba8739005a23126edc48d18363cf481a4da7a96a0cbc2fa90b4854721ec4398875084a108c7fd814912b2256c48182a3121131366268cc69a2b03741ee8d8d1b2e3cd24afc2331bd1219639a8407044a4fd414d82f1044a42e2423c55127091f068bd869a8ca3006c39d96048afb45ec34c45319c0a3fcc85a438f8e6a08949fa8ca51182553a0f3d06703ce2fac44b8bcf11362cdc5f4838f0afa14c45e1457d8dba00dc8b18b4327961cd43d688950e1241ec5c8836318463aaca2886a88a631b842be438f83ce2fac5f488ef071e419c44b81e7179e226c59b8be917d62bf433c85310f5a2d0c5e186b5006e2da443986508a63419c0f3838f15fa19e45f5889b166e2fa401b8b690a622d0c5e186b510e623bc328c44f0afb238c5f64531a0ce225c0f38bcf17d6226c59b8be9006e3e941c78afd0cf22da443987350afa48c447788b10d12238c5f6844f0d661ad45e1940b1bfe1aac6f285308afb419c44b81e7179e1cd45f4838f15fa19e45f5889b166e00dc5b4887908060fc42038b7f16a2588c5da8fe71bca4d3c737444f96fe46c4663438f83ce419c5f5889b166e2fa401b8b69112e2f3c43c887311de238c5bf8bed198e2a344d68a19071e34045da866b0c9e193406983958a6634045da84092302238c477803727861cd464d8ca10f3241ec18f83411f4a3c5403684c3195639bc9fa82250536230480f438f8f5a1eec5ec8b9319921f041448bb483cf079c833889727f623b45e841e783ce419ca348bef00fe2f745a187b7172e23cc474935517e619dc621838f06ba0e54a1d822529de56a439b80a1031a2f9467281731c662a3428595e6872b0fc48c0835d19d22e0c5ee8b1f0f4a04840ff918f01a60e545dc86831602072c01f83e5245e21921cac87910ee21d429f8d090ca21214a42823324890e3e5f98b8328d22fbc43c887516aa15f42498d011a122ee20f3c1e720ce226c4768b3883cf23b440b838f03ce2f6c139c7351bb5079e68a821f044a2c741c7827317c623c45c0822703fe205c4398777108e4b144728bf1089e20b461188c508ba0e545b581e71bc64f1c54689ad1f99211e3bb8d15043e089458e838f04e623c40ff88170eda022c472844f9702113c5f8427391e22e0443c887310ea1cdc17188e50f56022c6778bf117b62f14139857f1b4e1b8434c89c51516331c7098b6a871f34543b4884717b60e3c41d8e9c871f205c478822711ca2fc41128b1d17022f8c7018b531ada257c61188c5071e498a4afc3d920ce2b1c5548adb10f621e44398875178a09cc3708d1f151a2a2c4d689c525ce43241d7869920be08e40cd808d0b0e1614603484791e234544728765044a2c746ff8da6889f419c5f1882d158e2aa456d889710f621e443b8875178a09cc3708173151626f44e2869920be16042c385850272211c5b5848d1a8605140a184231ece113c4af90889d3b205c71f8c03005a55826d3c77717e22e0443d887310ea2d4c6b6823d07b2432458c89ad105a2a345f18d1f178a4e9c8984d1591e2205c83388771f2e42ac28588ed17b623945f88d1516a635b47a488c50d663a745f1882d22de2a345068a4b1b4e1dbc44992c50746028405b94bd0c5d369e3cf87b91b4e2c727a4c8f120ce205c85588e511da34546b68bf11f2e2f6c225846b0016230c5b585a90a46170c85e8f49217f0d841b18064a17b2b1c5548adb112e21ec43a8fd717c620b48b78a8b137a10942118139055a0a9c35790891789345640b90ab11da23945f88f9717b623c45c0887910ea0d745ca94511a2a3d243d2876f163a1cec39c92c529de56a42358ec3016e2dac346848d271a3bb268ac35d102e42ac47688e517e23e5c5ed88f1170221dc43994511e921dbc7eb8739258a2f8c016882d118a11742258b6b091a378ca2c8a8d152603ec52589150efa34541e883ef1f462bfa7a4c817215623b44728bf11f2e2f6c4788b81158e)) (q (ReplayFast.packedGroup 6 0xa3c46280d111de0bc4723428b851e23b40148b430f5a1ed48b188ef051655842ca806505e30cec623428f91da00a45a191630b8e02f43da87ad104a395c17b88ab2bd623bc145c8ed0052458c0688c86817b02f48848711294906862a88ace817b17d442d95b300d6492c55e402991da458c59486c703420a3c79b9175215a1a1445494cf0afe13bc46287fb0052329441180c7017a552c36e8d35298e0a2c5f6946f25c22a2c52c8be124fa2f62014c6c703420a3c85694cf09de23142e38f370d0a23b41788073085200a2178c8ed051e3cdc3428047034222a436384ef118a42b4a6785c7104a0bd445682f1053634a48b1943d22fe2b346b2870d196513be1478f370d0a011c36381a1215a533c45688a922ea23bc476916311820db43ba84ef287a55841c88595112a01940fb8c47052e3a746948cb289df1b1ca6780730052391c214d0992b0d0db60c682f3073611fa147d045034223bc36388ed22c652cc9c584531c5604e434288a9115a42dc023836d0a4e0a3c9e084ef1182002c0c18b3708fe451417982ef2446224c14d918f085113be8b186c727160a3c9e08525008e04e4a5988c50ec232943b5889502a60e948a18b3727de07d414b842997da2c94a378e5086db0684363938b11da3f3c69286a91ca61b1c0d094b308a63f3c3548e2b1a4a523c2fb85fb11de458c4f085d70dba4e2c34290b7115a22a409c90450c4223b45948cb9159e224c3b0871107922314041844b06da2f9c5b38bb315f625945a7436da2c6203c3348b2906da2b8c5b78d2b21822c0c5ab842907b603746aa89be86db32fc54589bd16d2398c5a8428f8d8e149429387351e5a451444a81f502a6450a0d0c8ed11de2dfc5ae84ef0d8e23b48b18b2917da2c1c5e7872503422d9433f88a906da2ed49e58029113e42b49c58fcf02b61aa469a948f298e17dc5958bd928de4f0c9709255051d06864768b07179e458c5f684ef166e1b1c59486850c82114c05c8b6101f22c6c0d0806528e6140427e86dd1c26198c5a880d30755068634286410a162b5c5618419281a29dc5ec81a116a12d864768b07179e458c5f68b29176a4f2c5b0940d25c22f64a378a8d14964f145c94b61a2c623b45f68bb5113e4f2c36386850c824e2c0ad8453018602e428584ef166e2c1c5e7889915ae2a944778b2900ca51cc276850125d2523c70987fb0bae55645a88935151a0f4c1a48a3f135a3a9c921879f19722f62583c6c716c21a14320845301862c1a5b0c4ef11da2cdc8b18b2915fa2d9433f836d16c12d9636393bc96c32fb433f8bb527964efc03287391c262d4406e83aa86db1b1c00b836c805300a484995a4965750345678064875722841d54b29a2c64ffc47691d8960f149c65292ec8e1b019439f9163215a3aa42818c3c86db458c0ae836d186a426469a870d250a3fda582c6b50dc22ca2427cb011752213c5cb4aeb90a22bb48688ae690a321441f183e11615214659383e51609213e59d8b1f225e2f4a304c1e717562e8444e949a8aeb2e0c5808b5516762ea4add8b6c864f213c428801c83f350bc5e186e1232103fe13288ed0e6e203403187ad01fe2d0c0fc88e311520c9c4068737234a073483187f0864f197c33181b91d0e1c2c2f987f083f303fc031873711da00dc47188a928c233d46ff865f0cc60d8c8b540ff80c61eb440688ed0cfe33d447180ff22ea54b45538037289103fe3d687370a4a419404d914706ce07e407f87f70fe601ac8524063901a09947eb832700c619fc4588cf5071607bc93a917308a62f7a031c737101a1db47eb8fa528a200dc03143278e6e20343b68fd70a4a148c27f8fa5006e3f12132c0f911da2e9407c88ed0c122d0c5e187bb12ea23b457e88ef11da182413287390f7625d4023832716e62cda193c7bb094e101c5cc426591da1824193826517b10c9e19387bb01f21cdc7eb95d12a563e92132caeb0aea0c9c30487bb01f216b4af088c711de1eec4ba86090aea2efc19380f916860994032806f00d60c5c296870b28ce4e3c6394aeb8c1215d45df80f916861eec4ba88e303ce50945ab8bab17922c0c8448be7167a1ad47c8457591da1824471857517b222745f64891814256a22bac327049a01941b48cf511c603e4476860916862fb4a1783fb064e09340328857090a0da467a8e4d0cd203e44768609168623bc3dd897528de23445488f83146e2f0c57e8ba50dc2072c8f5432791de1eec193897511da0fec023829926420c4c2ba928f00c90c9e476832716a116b639d937c864f1eec4ba88ef0c122efc70085ad165638bc07c88ed1686079c0238fa517820c9c0ff8c59052a1c841928b77166e2f040f38b0721c62bac57c93dd089a229444884d2960f072c0568b070f1e2d82583c1cb1782184435a935f160e284c45289151a962d925bbcaed164e2ddc5bd935f0c22229482a4e01a7ca4a5c59343279c5e2f0c57e8327166d31ce47688c727b12efe3dd8975008e129a595c0f92b8d16b607c88ed0c1223bc3dd897516561cdc5d280f911da2d0c01b8b5d0b5a2efc5e188ed26be2bf25dfc8e301f22d0c5048c75177e2bd45818af918ab1b840b94bbf9426254c5048c7511c603e45a18b7316ee2efc5e4924922de034c38081ce96e723b430886b50bba1b849268b7e96bb23b45f04b2b81f21eeca95937d00c9) (ReplayFast.packedGroup 6 0xa4594925123420194240872111263c4472e83b302721ac4355926f0b221e6c36d8233031e033c04f8a8d01a626b44b583b504d112068b18d191baa04e41d9438fa2c62d0c034836f1cba1ed406881e70052024c1318bf3071e1b745aa925d16da527c78240cf97e6397406743b397e6397440791a71516033a1c7c06d019610a47138c0081330a3c0348b4322c60344014882b0126098c4228843067602641b7c68301e6449204cce5d01310cee20787b522c609540788cb1110e391493d428f80524092034c09311e601a2145c7b507f6437c0238289a0da11e4176822e82b3458c5f9406980d200a48b180d12bbd032e00c806d02b1026692e8ba916da120459d409380522faa034c029168600b61318bea805300a40498c2300d20a2423d802d0442101c9ea83a506c64c8a016c029005a0a2403488ed1686458c0688099051e0a2c06588a90cc2197c838926e851f0fc41ae90df137622543c392a6813301a4014828901324bc4016802911da458c06880990517458c1474099851200a45a18099112607ee1b0912a81330a2c06580291686311c04c806f0aa6097c56885f50f35026647680291686225421480830e7e1c8414580cb005a0a248b188ef00d20344594916103f6026404a88ad27250a2e0658029005a0a2447780691686458c06883f106ba543486f89bb10ae51ac00c89e103f5032e0148093005a0a2447780690d6623b45a1916316521b7437e86f9003a032c1f8825d254e0d7486f89ba81972fb465f8a91146e2e1c38c80cb16fd00b604986cb0d9a308c47680291686458c06887ad0e6a208c3b69223112a0a2c65c8f1509fa00b2145d163051613f42cd8f1485175294032809d0d610a26477806922c623b401480d12c4101a6477836f0126308c0148b43051211ec03488932c1210a2034c09318460a2423d88ed00522d0c1b78acd22c622546f2833b05163ac40348683269e197c35094a080d323b40148b430126308c144828b08f601a48b180d1051d0a2e3d6907a80d30d746b2909d043601a2144c0930d9a308c47680291686458c068828b05120e3c3d6873510461db401684fd1e2a32e42cd438f97c22fb40f38f9f16fe2da45e793cb27722cdc663872527690a2e04988ed00522d0c8b180d105163c443da838f051f2fb48b1828e871f1cd4960436fa2c600a406888ed081e0ff4204828ba8be50645f6417f88521e1425640bd97da2d441d58b368127024c0148b4322c6034414590df017a05fc0138271112a1ed412a8065181a3ed4281908c817b0a2c04980291686458c068817f112a0d7405e417f87fa458c449842901da0f241e59285063a23bc26140bd851600a45a190df22c60344138817f11de02f43548cb9211902f6476870d017905fe14580291686437c1388065112a024c14483fd22c6034437d81d511524fac2a486ab02fe4fda144c3fd168623bc3418f1101ea2ffc1448d13004e4fac3c282708517024c0148b4322c603441458f1106de1eb439a92631a0225c462c81ef19cd0dbe8b1802901a2024c14588ef101e23b45a18f110d06079c5948d2916ba2dfc5618ad7174a2fb45b48b93179e2d4458d838f0a3219dc39288a107b2325451e8c7d137a27648808ae10eaa184c89c84510d8210940b6862e8517458c476802901a22da4476802906de458c1458bec871f2d441a88b6886df024c0148b43076623bc207916301a20e3c39a84ef112a0dbc04e86af0e1a131a1d9d1631cba23b40148b4301a2079c2ee828f0f5a1cd45b48f290ca238cc6f293cf0a06153c846428f96d20a2e5e78e5d03ce2f845a893cb27721c94782409391da00a45a185f1051e411c20387b5012623bc8b180d1051616b400c833b0766203c6f280470d123e0c4fc86ab0cce04e404a87911fce0a64225832517da2da457e8b510396398c49684d6851f024c01488ed16860a2c47785ad0be2458c00c833b07663794041801701a22ca414788ad14f2533ca3586ab0dba17cc2d285c7118a112c5f68b69197e3e0c5498ac9122a3e8c57e428fa2c600a4068872111da2ca404cc80f03ce2fb46948b6916fe2b0c56b8ba517c22bf45c98bcf16a22c6c564828f170e22841a88c950cc228f44ec86dd15c2319c309844f0d8244e2049c02911da2d0c14588ef0b5a17c48b1801906760ecc6f280d11652034c04c80930d561b747658659208e2da49c983d117da32fc54689ad1e6a2d421d9c01722c603441f88711197602643da83b318f11c468b18cab18da4a1467045f18b5a23bc14588ed00522d0c8b180d10be2349435489650e221be49b1848529551c46344871112e70fec872496591da00a48b180d127b117c64779163005203442d6828b003223b45a1870d2b6616942f985f10d56026433387110f6a1e6c12a93d890b725cc5c24711985a2c24440889f17111c362e392528b5b23bc14580291686458c068873504e2379444a809d0d5e1aac2638f8d00aa3aba147c1e717da2da45da8afd16a24ee4a79428b80522d0c145828f0b5a006c21487ad112a07bc62c45ad8f5a10a40328d250d523b9465c8551291d13be3d6801b0b590a3e476828b051e395c46281830d5d10a639f874100c90bc602a8e572ac10a3e14580291686458c068947b00d200a45a1828b22c60344a3d8c46851723b48b1802916860a2c05e859500ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23bc5bf867711fa2f0c384889500521bec6f2949d269e29c2077cf4f16fe03bc59b868319362f3c44c8bed0092057c78888b12a0250340bf952b283a4d3c32f86630dba06e40698f03017a01bc6388b2905ae1c2a077cb3717da0124341840f05ba224c39e87350e8210a45e780ef11321984331855317d600a4a80870b00d606d40dd8ff685bb103c0af8683166e2fb402488ab05ba2f0c1fb950111322fac5e784af80c600a21fbc6a7067f27fca0e855116b50b7659b8b7f17da012416e8bcf1132540444a941d0aa24aaa16ecbed116a1a3c5a88b3707a60d240e882dd13fe2fac03186e11a3e02f454680d3135a1984864870b046601ac73e42dd97da0124a0e943483a3006c2a88e6e80932fa45f6889d113e22845ec8bb516a201240afc3fd0d063dac5ff855305ba06ec0e8889302bd0b7642b865c83a31a0c5ff85531ed606ec0af8c5106ce0da4749404983a22fb44508b51113e2ed444e8bd917d2012416e83f70e6a1eb419f84af09665882257cb9f1f6a32e4284433fa66e12bc2a542dd809207445d28b9315fa19ec5f688a116a2227c5da889d17b22fa4440887f10e60fc41ae8e9f05ba0cfc39a8bcf1a52137466f433f97da22845a8804905ba12bc44f8bb5113a2f6499b8be903a22e945c98afd0cf60cfc3d6854b8f323b94284c3c5264d0cfe5f48bed113e2ed444e8bd911422d4474f835d07e207445d28b93110221fc4398bcf1a52337c23a8bea85bb2bf45c98bed113a2f644508b51113e2ed45f48e9f163600fc1f8804903a22e9433d8b7f07ca0b740e5806f00d60974190897f28ba034c07d81ff023610a44a58deb147a0cfa16ecbed113a2f644508b51113e2ed45f4835d00920b7426180fd18da33b46ee433f972621fc5e78d2918cd0b765f4803717d501265f688a116a2227c5da889d17b22fa402483f106ba215c443404997da227c5da8be9009207445d28b9315fa19ec4508b51113a2f644408873166e0fdc05686510e6a32843d68b1b1aea1e6401f83e31eb2097428586331426254c08c80d30cce531c0318bea80932fb44508b51113a2f645f4833f009233a43c6907280932bf40248bed113a2f645f483f70f5a0b721fbcbe917da2cdc0e88ba511422d4444e8bd911020a2c40542dd91422d4444f8bb5113a2f6439a82dd1ead0cfe5f6889d17b2227c5da855103a22e944508b5117d2220432d8d3919564d3c59b8857251e1944457879119ce202a024cbed113a2f6444f8bb50aa207444508b5117d2142c0248e7b0e6a0b7462c81ff067e196c69c8cab19cd0cfe0e88ba5172619ec5f688a116a222745ec8be9110622044398c9b19d20f4459b80ad20a236a20e8cbed113e2ed444e8bd917d2074497c88a116a20fdc36d90df269d07465f6889d17b20fdc36d842917d21eb45e787b516361e7c44f8bb50cfe22845a88b9315ae2a9436e871100da01bc2eb85fb29ea154c2f986f91aee08cc3318db91786019406983c5077a0f0c57e867d09da1424290803f0a1624b459b8a7903a202840638059059e152c08c83e516fe11c49f3833f281d152e33e894f129a27bc51a8579038e3d7c9a0854a925b220c43f820d07c636d44bd82788e232fb41fb86db17d222745ec889f176a19fc4508b510e22197433180fd17da22845a8889f176a22745ec83f70db62fa43da87ad0e2219746dc8afd0cfe2f3c58d879f110621fc439801d04ba41cc59b820d26ae0f8c2858755148a269c1c0892d06ca2da45f588ef2b3524b65f6889d17b20fdc36d88878852225232ed34f0cba34e2388c4290376007419090df1d251b6e5f4889d17b21eb45e787b516361e7c44f8bb50cfe22845a8888310fe03ec1b48c630cc617dc3c692a7251e0f2c59b933703760f441fe820d1b6a2dfc00e8afd139e221a1fbcbed113e2ed45f4867f11422d4444e8bd9110621fc67488b1166e0f441fd83f707fa2c6c5bf8afd0db603ec63186630bee1c4439a8791179e34a4947820d1b6a06ec4e7801d110f12c481e8b688e232fb44508b5104e21b6a386c1bb173d1b6e5f6889d17b210a44508b51113e2ed45f4867f13fe2d6c9f6934e8ca319445d286db1786184435a8bed116a1a0c6ca8bcf03ce13cc50489131e222f64391889d12d244541a3834916d22d449638bff1ed612cc81c46db8d0636545a1836f012632a46b7801c8ca33d3c5d28afd0cf20dc45f696210bde2fac5e18265160913be07c84ee8be322c43db809282b300a40ac45c7818a42c22d6c1c90e39166e8898cd28a9319fc77543b582e60ed454e44ef8cfe22c4263c40b11ed0ed636e853325f109a6014802d04d10a3e4498e0d085109a61478069013e09a4023867f0f6a00a48b183b518820a2454144ad8e7e1aa4692914b0903210c3cd42898f6a0fec14443b584d201a404f82550cfe00a41d9d16315050e3e7008ae916460f845a0433b964e124c59e40cb81961ac480b935684d301a487283fb081600a404f80cfa2c604b204fc6850133103c8724069851e01a42078b430f6a458c0688099019e027c19d8cd70986224c73240cf8f6a01bc12992910f361cfc7888554813f0e3c1478b430f6a458c06881e700522ca400e809304c638bc04f86dd19721be43908e5d17e6397c546949f12d5027e8b180d116861ed4034828f071e007404982631c5e4ce4407809903ce) (q (ReplayFast.packedGroup 6 0x2d02284cbb90dbe2f1a27ccde50f8d13c63778b4709262dd2138c27120660192263c4c721c910a6406880517d50e5642b920100c9054e0a9806486c70e542f7900302aa20441b14395901a2fba1b1d2d30d5e1684146ccf504db0dac6d24257918a1dd422594ea826f063c72586c7017e0b9c46a40ef8c9603b68b193ca81a31cf45378648817b224c1e581f7231d00ce7a780bd174a2e4c0768683176a079c0688b4317861ad45ec853f0cd200cc50b8c7d1c86145428686df14322a3451a89c5114634145bf95050dbe1ad44518611116a417c34c915902e6541c0438fc881db034405e8b4317862e940f38b9317d606acaec8bed01da2d441fe86b50dc223bc0778e4d179e39243698bb50a7613e2077cbeb01da2d441fe88ef2bb22fb406880bd16862f0c3708ba50d6a2e4c33b81ab03ce2f640138193176a14fc8ed8d051432028451a909f026d03b6aec8bed03562fac06880bd16862f0c5d281e717262f641d388ef16fe24d407786771a3e23f45da8a8d0a3203b44d68bcf166e2efc2af8cc883572fac4718048832703d41fe8027278e0cf49f540ed86922fb40248bc30ca21b8458d861907aa03b2077c6ef25e6443a05ec68504da02f45e182dd01de095c0498c1317d503be5f58685017a2f0c16e916304da034422980290d8e304c05c8ab1139502f605e81ab166e064c5a88f4f16fe0f4c1a48b9301a22f6407792d1176a25d458d828d17d503be50c8a8d1a3e541205ed5051e9e09b40d5819301a222d45bf8b510926231c59b83d306922f6445280bd176a185c377910f01de2a2c58d87bb179e1c8c44c89d8817b22d4463906501a61b8405e42dd81861b24321426d97d623bc3428beb1e6e2f0c0d58b3703262d441368b1b07aa0d24068828d97b22d4445288e317da22d437080ee84db06ac59b868521962f3c44c80d117b21c8c0c98b5106922fac07c8f37176a2f0c47788e317da24d47f541ab8d0a03143228193020e03142048685233231e42e781ab074a230c5f541ab84420a349678058820f03142048685004e4b3c6e28a9b035609b4618810721ce0d8c293908f2b4e0e82136ca9b08121a146e281ab1b0a4dc4083419384da0ff434280d105ba2ed407a8f6b17fe2a9c2fb852d032623ac46f9097004e370a0c9c26d0d0a0b745da8aa71ed60ff44588f4f212e23dc6e18193004d0b767a795d901a209b46c2868507fa22c43cf8b7f17da2f643258b9311ee4f2c3388f371786185c45a8d09279212345588e1316d109b61368bea85930314a45426d81a21a141fe88b10592551c5e1875d17b209b45da88a3172623bc4718b7f25a228645468e131cd90b26068826d176a1a141fe88b10f3e2e4c5ec8bcf0f862fac39188ef11c6286c9e58bed166e22641648bc305ba230412b42c98ce22f644518617116a34246fb95ff090a08cc9228b6884db03d4832400d8c2e0032105c3490e460f543d18012826b1a6c34c816d09e23062077cbed17b22d4449a910b01db368461740d181de2ed40688671172503465f580d10416027c342862101de57649e58135141231d45f6804911de2dfc1368cc7179e03b45b440d181de57649e5813518fa28cc504899b142a31d45f68049176a042456b8ac3174a4ee47f08beb11de2dfc5c98cc70dea2da40688bc3116a1ad468f905f061a1ba47fd8e1a826b04d4aec80ef27960b244548429179e2fac1058ba5166e57645f6804901de2ed4477855f16fe2da47d288b7091a331c0148dd3151a2f0c1ca8a1901a64462214c2c9115203bc09a820b27722e940f395d927962e4c5f68049176a04245618aa50a324e1c6c3863317861b045f580d111de00a45b48b7f0e7a22dc2468cc71ba62a342998a190f2a1e647f09009109602c48e58937032a250485d8f0501c50b26077813504164ee45d281e7166e2e4c2048c9b21ca2f3c01385190c662fac05088ef2162014c03dc47d00f5082e59b840901de2ed4342809f17f2326c0138bc3179e082c87341359e9e57640778135179e09b41648bed176a2f0c3778ba5179e1cd45bf8ac3154a1ad421484191e1a384c5a8442997861ad45f68bb50dde22d40248ac3154a2da4736834b13c50b263d695d901a223dc7d2802884db1cd43d68b7f06e257645f680ef0d0a027c64d83d107fa2d441a4826d19360f443d68bb5059208cc86489ad151a343c5d18b2885931cd43d68b7c84db57645f6804901de2ed45b49501116e21e49e58d0f151a26b450c895f1c7104d61b895d917da012444c82c9174a1a1404f950101db09b45a883fd06ca009c09a80ed2636384a09ac3c9026a04ccac580c303a509b607795d9174a2fac9e58b7f013e2c6c1ef820d0d0a22645f68049176a04245618aa506924aec136844b08b20b745e188b51a3e3fac1d58a8d0e4e1ca406f89a111f63cbc1c242dd8d0a00a4363845301860d12136c34907be083444c8dbf25f6268c4ce8c3318ea305468f8d0d22b62f0c442826d1ce23cda164d0eb01de2ed4307862111322dfc1b895d917da01240848ad715862a94316863302f2029c9e58eff0d6a2f0c0688b69116e0d2cacd848d198e374c5468a8b172614dc50c907712d626f47f08905084a066c164960c85af2f84014872521722f0a077d5d917da057c5a88683172603bc68090470f5a05fc0138bcf1862079c5d28beb0a32) (ReplayFast.packedGroup 6 0x20c456b854b17d600a45e1946f0f6a2c6c5c9803f07ca19f40e5897b01b601844bb80d701a60e9c37088c700922a9413e87ad179e1ddc3cf8b2904f63574140820520ee09e44e38b369abb28d45468d5c92f7416488c4785aa0a51bc46387b5009209f40d587ad179e19fc5958b3711325404709940d0e7e1e1407d866284fb09f45f042d78f0a507213ed50517d600a45e18611174a185c4478881111651bc5c987ad179e1ed43cf8b2910662b0c5528ad70a962c6c5da803f0cfe0b5c59b820d07c636d44bd8a33151609f467d8d5d8dc219f419586f1038e3d8216bd50517d600a45e1946f0f5a18445d28617176a1b842a58b930cfa1ed458d8ad71586187430f8881111621e45e7879f006e574c4778b7f089e306c35986b90d6e2a348ba9139147e39c20d5d505174a06ac16b8beb1aba2cdc01b95d306a22234a3787ad179e2e4c28c81e70f6a1e7c594854b16362d4433d83f1240e112c23a8b7f07ca35d44e78fa29aeb28f463e8db10ea90b5ea828ba503ce51bc3d68bcf17d62ca42a58b930cf6146416b4d5daa0a51bc3da87ad174a355e019880a9aa7152c5e18d53176913ce35a84f29aab152c5e18bb5166e354e5a896072a4530f6342904b017204ba5f6cb9317b22f0c5f68bb49803245c51d45c788121a1496785c697db185c46a4b2b965654323f1c7e31be6352a3f1cdf3206600cc3f18cc10e8647242d0947b1da6349461e9395291d1f8e05f889517da1f8ca67931697db40cc5e78bed11322fac59b80651aa642b25f6cd53017e40cc8b18bed006645d432394cf00ca3b0c2cf8c01246a523c1fd92709aa709c481991631f9e14aca448ad100ae396469a94f09a970d946608e13206635740ae83690d5e426400e92851c0d07463d681d09a571eb47924cff8e7a225485f81fb0b42154437d94a099db20ec3f94b4796822d1a61ccc3907521aac35785f3003930e60ad8c388de31bcc49589dd0de1338665f8227195e19141cf8525217d32fe1d08cbf0749337e7ac87710eda07ac4308dea99a309b49314cbf9126385c85f4cb1996232ae725847b195532c66588ca51977031c23e86470ed614944ef4cb1997632c43208abd29ee2e0255ec73b157932ee3238cb18a4e5582655c6d11c9632941138cab0746224c85f85250ee532ae72582270da2329431f8caa984b0d7c6128e4b0d8e22fc1138e4f074632ae3b99293157930961af845d194a208406390db184a2252511d2630f56288c1364c8998e62ce2643c8a11e51320e1368c7e98e7584c59b4c719786152c9af8b3698b3025c44a48478f0a211a141cea52b920a0a628c18d088930de1758444885b0c842164c3591da2f4a618c7230a32322488a4c2f9e8a2df2616c8ed16a9306611e90ee981f0a742234c0d8f6a335a600c8c7009254025f3c73d1c252f7e34a842497ab2b4c8794bc9892e3a5a5e0c5cf23510c2e3bf830b0ef52efe1f7908e976719fc1fe83f12a592eae33f88b119d20ff4a964ba182ba42aa5cfc07709b12e660ad8c0e9717227c74a4b898f6609543cd43bf91260efa3afc25d0ebe3b625c2c6fd0df200725bbc3f100792dce6d08d1696cf0d4c8f74b658aa2154c5c546f78dee475a5b0d355144106c65b081b1002d2d86a7f81b100312d7e10d83a296bb1c5c38c85b71aad2d668e783c696af1ebc0454b4faba62daa379c6f3092e234a5a3ce9f05152d061fd84bc84e31cf41384b3d813e041a0e9c3f106ba027c34280c52122009c09992cf1b8a03c427481d296330fc41ae825b16312cae1ae90df164b225439f806496330f1c6368b09836e0402583cfc1079d2c16699806496071a148fe4ae980c62df2571c1eb0451246e376891a83271a0c0c94891912218c2570d52d0a4a2b4607d90649593228c0b98a8d1432292c329911d14392b165cc95a923022af639c80648dbf1b7c6e592d0956319c46848ded12fd2a8e1fd872c9543377c68786730dce320a54dc6851161179e05f8cf48607179c181892a93bf42fc1d1451f8a3e277c3024a95814242aa53bc4971ca928e68b1942a94372ce45a983ab170127e639f87411d85272e0dc9334937715742b2862c93531e1c44a497f8e4623524b8cfad0c6104d601081348e5f22943974965871e2d62020c8970081258e1d38c368327057c0c9495f918e2d7a496c8c719fd24764508aa091bf02fc9b5466b8cd6374a46ac8a31bed22be00d8aa2910f1b9c6ec42bd8e560af2442d3fd1529215e4508b18909322744b1482f817e53422b1c7a70ac52046459901e8b6b01242da478f87a61e3a400c3a720fd1f1e00d8ac48f1b228478240d1909203423aec72b105d1ca64528c2e8e4f458c9504711912e38d2384c89b1aa51b6e0ab8dc08cf319e451c46d38ce626a2353c35d2151197641d8cd08cb7227c8a741bf84c606fa01ad16300690da61b2891c82c30d745ea40bf86ce0582032c0bf00c905460a8806482af055c03240fb81f6019205cc0b900c902de05b806482bb0574032409d813a019204bc09700c9026e04d8064812b0254032416186d20192041c08300c9006600c816082cf00640b34017802e058230cc01702cd040600b81008af31ad47c3455faa0e2da22a5c03315f914ee78b8bf286770cec59145379dd2197a296c8011705040e8cf81028a2b030c342812e87bb2b245768b0b07ba))) (q (q (ReplayFast.packedGroup 6 0x149c292800b13bd3a1e55e86469b87054402c4adf9166234a56dced1017d2b5e56b8ada894b0d94252411381a6044a56bcadf11da2b5a5ddc6851eda370c0d7904a82430fc40908ce8972314943714ae9900a33b2426cfd720f620343b68e050b86514472595608bcf4e9ca1445318bce1cf4406876d1fae00dc5c885308bcf20347eb873d177629ac3f98c1d109a2ba42f38ab295d31cf457449cb8e7a15443ce865f1396198a73ecbc317162ed273dcbf3289a13da73cd0fd0e3139c63dd8ac49cdb06fc47b4e598b4234944574dd18b4209b21f9c50310c213f46e84067a84250541f9825500cd395607d90aa9ca71c8c5d74c07958e2aa46034e4f9eee191a386ccb90e193926292885a8f032294394823d0f0138e62058ebe9c6b22c432183d11d1933b639e8cec9c5f0d7490d91031ea5389e8b1951c9c374b4c92c908520e2318a70bc15d088d38368b195209c0f4b4c36493e29c0309b42234df7a8e63e343574df38f56022a6f6c2070ea93796692948f0d511b8e65580c50c8d15e637185789877224c1a38c3a9bbf166440986cb1db9053e0c8818d029e16848554ddd817219126ebc6c7118934d6179818d00b103de39b8efb266203dc8b1889503de025c22988f690b702fc44a40f78cfe1cdc34280472ba63bec70285990b3e4cc4310916311ee22b445486c7285242cc44a9145118a1b7469a8347017e07bc86680530fe608a44158f3b046603dc42d8dd681ef0e3c407887d116e2a4c42b891501ed37660a98f77271642b26eac15d0d5e3ef461c483f907e1fcc15a939c839f233c0e788d09ba7528c41b84952359372e94f85ef290113c657e8b7f16a20bf45da41cf89e2073a5ddc7371fae2034535876d17761fda6e2cb1b15fa2d4468a8bb49b83392c23683650576330470984470e8a02543224db18e7a37fa6d2c5250519367632186410186304c9744d85818a33826bfc0a1035e04ba6aec87f1b39046e0e583e50235355e64d807f1e990a0e33f92f90cc606e41414d3f8172190a67dc1b3002d2f063f987f70bea168a5b4cd3f17712c1e2208a7f896612c400e4a6d9e021a624e9c0db01ae301a18ac65108f20c5486c49c783de311a4c0caab142e31f46c3497b975e2264596478592e6303412a86510d12224c0928d7e8de30ff454d4651a0da303412a83fb08f2224c1e382ed220d15a63b881eb1eb1159e2068a9a89df224c3a0873f00ca4e4a227c26d11290a0633f8e2b1782191213dd20b112904360869504841326444d8420181a606ae09c90aa821b152c5f5810d16a206ac5da8aa119f506ae1008beb00522f0c46380490a961b841048ba50d6a06ac3288b3711de00dc22795d283572fac0d5946f00522f0c1048ba50d6a1844370882b0342080413d8b69006e09b459b92631aad09ee2a588c7009223bc227420997d600a45e188c703561b84100810d16a22f8441888330092152c0198ad7154a2b0c5948c9d09de23bc1e8841116fe556401b8a8d15222a4c5c995d3135a28dc48a8f5f06a229fc2518f48840325ec2a5410d97d600a45e188c70092152ca3781ab10562ca44778b7f03961b841008b37054a2da40868209090a12c425988d3003a2a441408a3711621c641dc86730f36154c5da4209821a2fac2a588c7009200a45e181ab28de23bc5bf878504022cdc1528b690dc2072c4158b2904f62ed43398719146a28cc50c89c5041109ee1b281a10cfe311c07d86db160e198a104c365118e01245da930b0c2e2e2c069869b0a6634e409c875f1fed04362a588c700922fac0148bc328de23bc5bf878504022cdc1528b6907c21b840e583a717c220c44198ad7154a2b0c3bb8b290d661ae435b85690de21bcc4698a01123e0184242845712ee3ae458d832b041229b44e889d512fa268450c8a3706fe02847158bb50ce62e2c88c871d021a18142b3827a8ad3152c2b4897b8cfa2e4a2b4d46f050225cc58d8a8d1432253451f8beb0f0a00a45e186b70d721acc1008b370a9623bc5bf81cb0ad22ed4715922d172515a65f5802917862f8441888330a962b5c5528ac328de20ac30b8b8b231a14cc4958ca1123e2f3c6948d6a85032a4451b8a8d1432231c1008b3717d600a45e1946f0f0a1b842a588ef16fe072c5f0883300922b5c5528ac310562ca4334867f0e3a2ed49858b930c2e2e2c8c680d70a66159c2b48ca1050241dc5e742a5abde306a100cbeb00522f0c463946f03561e1437088ef16fe2f8441888330092152c56b8aa515862ca401b8ce92ba619a433f848d1836113c5da8b93151a2a4c35c86b70c2e2a5c50c827d01a6035c70e892b180a4cac63688ff123e2c6c1198733054a0d5c10089328f0b06ac5f588ef16fe00a45e188c70092152c5d28785006e33a4ae986690d6a1b842274785966e2fac0148bc3174a1844766854a84fb227c53b8c6f2319081639f874100c906ae5f58cfb2a0a51bc3da8b1b0a960f945c9803f118e0124264827d03562fac0148bc316521b8433e81cb040a55645a88a8d15222a844a68a37176a047438c867f21410816a828be10a96231c0e5946f172619f45f5802917861b843da8b1b07ca00fc0248ad7154a2b0c418883304fa06ac3108b290f0a2ed44bd80db125624dc1028981122225f44a88a3713a635740e38f5f14da02d422b891e840b54145f088331586) (ReplayFast.packedGroup 6 0x53c355948702b6053c35586c72a86458c1369085095206b425981b70dfe42ac31d80b90259053e0d6826d037606e492c814f1a4906b6136806d275606ec0ad84490fd21b6a065c1ad01960d8c364414f82b6110c84285990672053c02c43638b220d8c60e825905764b4a2c8c5250e72006c0d680cb02b601ac7fb835f0b221734aa145919c1e2d5c2c845cd803601ac96982c71a4a191c863859525d606342318482835b056c03593bf035a4b4caa18d250376173432386c90b2a168402c82c7031a431a364d3bf051a1b6a2e6c525051a4e2a0d6c15b035a1494136828d28f242120d6d3bf02b606b4842889306be383c3dd859194221dcc17b8c36835b056c0dd86ab0b9a1b1c7ea40cb82b606ecaa180cb1906173404581bb02b6550c0658c830b9a2d5c32284b309521aac2c881b7035a1b2424c868a9907056c0dd9543036e1d9ca3c852506c609b491190aa8d933244931855104d9032e0ad84b3095206ec35595430b2218ec31f85cd01962d5c01384132b15032e0ad86ab0c761b2490c91fd051a032a2e6c06d1c1e48e439c93aa8b231b148918227230a36dc31f8abd16ae1dc2171c89d07960f241198f74843b2fc459c8b5315fe51bc24e8e9483e3112c20c846b25d611b423285cd03e2230c4608b39170208a45ab82190b22079c1718fca8433230446192eb1bbe1db46fb852302b907c65b5846b1672173410c8b1d043a17340f88e1294470574357459183fe458c5f8872111261cdc39a873903e22f8c5ed941502ba22cc41686af0d5615fc2c886dd119e2a3454589a114b236fc3ee8b53053a559422442e39be611945c088c111864bac0ff916317e2149c83090ad0eda0b8c5ed94150e7207c45f1882d02ba02e445986ab15fe1b741f091b4843b099c5b58371043a079c51192eb08da23042e6852704523f2c0f88df30ed9288e5d38fc8843b2d4c1a4837104ce3e445b5821d0b9a288c77d8ba7902e2fa2511d16317e2224c39b87350e721cec5f18bdb02ba22cc416823d0886121442b45cd9186230477d87370e6a1ce439d808b02ba37dc3ba421d96a60d241b882671f22458ca108b6b17e207fc10e8a2308964bac2368465070208a45c08d6d17d226740f8918725f637cc63a8be3064a17346c48e0894470dc45b58267043a29ac5a9834922c650843a48bf11552375c4628ba70d66320c5ed8be919da23c45118be31ada2edc7de88b313c7278c4694c8386e22dac133821d14d6458ca108b5317e208f45f488f1170235b490689ad151a45bc5f187370fe63074641421d94d6208441188c104520dac10e9535088d3f2e8b181e717de1b1c9db4fc983ce375c5f74fc5817e086c11083ef2aa2463a7ded16329b53d868138f609f5b1a7c34e8f170d72248a7cfcbb715522bfc54c89d31d013e4658e95bf16a523860e481c511c2247a7c3caa116f1082e10589aa9f0724144ad4f8188b245027bec8ed17b21c8c61a4e539ca62ec27bac48515853dce47d891e986b30d45e74f679256247a603d44d0f012b0ea5f91ec8bcb2b0c2f24ad795ae301a4e9cac315ae274a5aecac315ae2d727b0cad7158644a2181cad715860c0a09acac315ae04d2745cad71d151c1656b870485472b0c56b82a29d572b5c5618eaa9eaf2b5c5618ffc96932b0c56b8b488a7b2b0c56b853c969b2b5c5618b4c833b2b0c56b819c800b2b0c56b80049e9f2b0c56b90a2848f2b0c56b82469e9b2b0c56b8fd29e972b5c941472f95ae1cba109cac315ae084a7a4cad71ee503365618ad70199010656180409e8f2b5c56194ba808b2b0c56b80449e8b2b0c8624f2f95862b5cab14d79958635e26adcad71586356a78dcac315ae3c6a792cac3217527765618ad713b93c8656b8ac325953c7e56b92da90732b0c56b8838801f2b5c0074f1395862b5c7894f1795863dd230dcad71586186a786cac315ae44e260bcac315ae305a03ccac300f1298e56b8ac314c53c165618fdc9e072b0c7be4f0195ae3e02774cad715863c82314cad7158618a2772cad715863c7a2bbcac315ae15da483cac3120d00265618008920b2b0c48248ff958623fa76ecad715863d2a481cac3120523ee56188fa980b2b0c56b8c04925f2b0c56b892e92572b5c561892a92172b0c56b890a924b2b0c56b892480c32b0c56b806092132b5c484492795ae249a027cad7009d248e56b892292032b5c480491f95ae247a4f1cac313c53b6e56b8f669a872b0c56b8d42987f2b5c61f4ed197062ee45508b0095cf2a845734ecd905621f26cfcd9f2789341629f866d1a093b2e3d28cf68f032c7c5aa8bdd172e54ec3d2878098d308346344bf78cd22fdc8cc8a989d632f4c5d4925d10121d52757c1eb00360f2c1e381b713c215549a2461983661862584c3cb16120f1a520cbc717a62e5c5808ba90c22202433d8a409d53152c7ec8bb4985b30b45a84acb9f962daa563c1b10cc505be211842b02de40522bec57d119d2b0e5658ac711da2b0a752c73b0e7237722f2c3530bc93a761ae8255265e0fb499591cf13f20e7a161c2c30576055c0a6859700b13a5e035806d160e12425e1cbc311da2f1274ac3d710ad3a4e38785ef0ae924b6a4f892c9d1300ac74487f29d1b3d0c9aa81e7177214245aa8ba9114e20244c0492189364dca017c36515a9007e56b801f005e24824efccab0c8e)) (q (ReplayFast.packedGroup 6 0x2a2266fc02d00fa0edc66592a103ce03e4865904519be2b9a672d16d0ed9337e0f3802d11da03e4477893495cf2c8c5738b2c926b24d46a946658cca574a665c8e30059326e72586391995199659b91cd1aa50ede01688ef03ce00b43cf88ed00fa21cc43a866527362cdc39a8531021a00a45bf83b7193a238c5be92a11dde15a44678a93122a45b457ed5d3207a2bf21dbc73503ce104464d867f16fa0edc44a4c9b8e6a079c688852526d11996016831591da00ca03ec02d00fa537c151cc3511da226459b407d805a0c5403e827da7522fc203ec02d062a2f4403e8f6f163901f601683150cca01f464d844b08d6002c5b585a919be2bfc5c0848d176e2aa443d887910e621d47de8a990396334c13e8a8d15162a4450c89bd146e1934212871909ea1a540b882a299bf079c0628b81091a1b3c5db887b10f221cc43a8bf70c8e3ef42908cd3217e2a345459213143226f410b864f040308042124c9b805a0c543328b8100fa2f443cf81e71936337c0628405288e0e945ca8893217e08843d08e4b17b652442a084fd0f29337e5db879f15fe2e543d08bdb1d3a2a845a94cbf86ba0fb4a728e4b1189326e18a8be88ccb00b418a902880fb00b418a8bd117d223945f88b950f4e1e8458e807d17b50bfe1ed848d10f621cc0e58c1b151a2a4c4d6891509b213547478e8b180901f601681e726ee011c57f8b9511ca2aa41b8879f0afe21ec439887511e2320c63b8b81039601f45a98d6d07b634345468a91152626b451b891509460eb438c90051fca136426a82ff02f63014745866480fb4cbc9958e9d01fa0fb403e8d5899071b743708d8117890c560f388ed062a03e46944c7996361e8c5ec43158f3e23bc0f388ed186a31e434292551a52011c20388e32542152c5bf8bb517b22a8418a8b5098f300dcae9879f11da21e447188b118f233a49508409176a152c07786731b8931062a88f268f1721e44398875146a28cc50c89c50c9e080434d4239818a10141128cbe846b21ec43983ad075e08d411c80df01c22b5a098c527026105660e58ec90e3216ac2ec867d12023cba067cd1f1b424322016cbef005a2f743c590d317ba05640f390cb1c9a033a3c5cbef005a2f740ac81e70cd219fc3428b972a761e9458f8beb11e63d944798bb910f221d41fd88e917e64f44684948506ca33d45648be482b32f4c3d08b96805b2fbc0ac945317a62e5c3d3802d163d05665f7879f03ce0564865878b12e6033e71c80ce981b23a4096478b83ce432c33f859b97d61556023873511e623a45418d8310ce30320f5c24f188105666418b3b0e6a1e7c0f38c9b0cfe2df42b48beb0a4a18f40ac8ca103d621843c541eb9fbe39bca4180bf007247ea0accb1f03ce2e5c3428b01007e19fc5dc866910f221cc43a85330aaa01bc0ac825f017e23cc5c188ad11d22fcc9e8864d143e28644a98a8d0b36046a0acc2331772096c0f58b551e723a4437381590a11326e6418b3b0e6a1e7c0f3887319362fac47988e920c22e0c5f980271922149462c89c727421e5c1198f231976337c02c825b16aa104490682dd135a3f1c5e34cdf97e62e0c59d81e710ea190c1148ee125a606140c58c43077a2d5420883ab01a614521dec0bf077a42aa65dc05310360bb462d49c783ce324429290610e6a218442288431f2e271c796885b1565271e0f38e2b138e08a493b805318c61bf436c4c5983ce32442928b9711d223cc58f8b3b0e6a32ec7cb8c591086337c5be84c1138e33860f38ec30172025c1e78d5699bf20ac0508bf303ce21cc43a81eb0f263b0c05c8663160214b49e8867d1a5a38444674c599f2e1cd43cb81eb18b132ee39a81e719ca21840618f770f2e096c6ab4c918e6a337a641c07f17d530de43d887710e63a6c121877c927724ec4914b99818a0fbc3408ce0958b1ee425dc3ed158902ee25d80ba96af149c2928059010605a47b946c983ce32ac3644a1186da1dca466cd19108649b400e486d8e6e1fc22f1c87910ee178c2f08df88d93329465d81e68d8b149c41085d48ccb0b6400745ed83ce031432383a3288e454417a801b0455173621186951a8516462468f8a89d7079cab0852703ce32ac32380c7157a3c643b98227043e016403285d51e4e21b42f68080895305746fb433990563ee4172c10d17d106b639c873b016d053e1b282e5003904c640c87748197458c035815b029e006c0d6833901960d7c7fb81bb036e12cc355954324de1b1c36291230c7603143328a8281970ce40a7801b02b6032c36380291a4a1aac6fb859517d21734975881f1189032e19c81ad029e006c065815b00d6458c5f78363095206ec0d781b926ca3fdc1a384eb026237dc320413195060f4c31f812f0262103c01344eb829e006c19c815b00d612a48b18bef06c64d940d68685150512a6035815b06722fbc1b19163035a032c0a7806d0d62388c2838e13112a0d1c1e9ce5d2542514c5f293d116762a0c29d8b8316aa2f4c56f83d30d0a2a3432289a101420e144668ac086c72e1493792f88673053c6cc85a10e86349496982bb296a0bdc86342e589663fda0d6c15b035a0ce435541ad835a12a45cc814f0036056c0d783391a4a37dc2ca86470c8217342318e2d00a60b948fe812b09d50ce6363902517dd06b6254814f02b6168469292a325a60aec716414f82b6) (ReplayFast.packedGroup 6 0xfbcaa8930309dd04165c08bb70e7a2f8c3a081e70e7e0194449857f09d621e443a8b53020a3ef40938b6b08d63f8c87d944707a22c7411592091dce4b7c2238e17118a121409c8208824f079c7de8b53176e1cf45f187410e7e0194449857f09d621e443a8487024e04e417a828f0746511c1e88b1d1dce23146eb82098d662f142c385850d36082411a42f596a6121c5db887b10ea112c21289bd1516425413e4127890e079c7de8bb70e7a2f8c3a0873f00ca224c2bf84eb155221ec43c887310ea42ac06981270896002c36792a317ee2f143278a17143226f45ef8edc824f034c39e8be30e82079c39f806511262f44554887910e621d414783a3288e0f440938b1d0456359c321845303d20b3c4d586b3178a27142c385811e361a6a082cb810e7a1d040f3873f00ca224c17e90ab020a06dc36d82f516d50bf65c0874103ce1cfc03282f516d611ac0a890fb051e10541108e4b00b24afc46242f595fe2d4c5db887905fa26c44c78fbd15323632100c2f10e82079c39f8065112615fc5f784eb10f621cc43a902917020bd432386430d022bfc295876103960154462845d08962dac1c58b53090e0f6c26a89d1139e26b44de82011acd0e2e39f8741112603ec855838b02c6458c7e184ad11f10bd60f387410e7e019444986cf0d8e1b44725800b051e0e8c173822105ea105407d90ab0716058c8c98b0720f20ee42a9848111f10e2e3a0873f01f6224c0d981b5079e1e4433342f583ce46a487842f197de15fc0f3889506be42fc20083a507160e4c17a8bb703f608847258e5b05e10bd65f78e5b0c962fbc44a835d08023ef41d2839307162d4c85f84ed06be2dac2bf81e710f221cc5c0848705e21b1c7258bc505ce0bd411087f7163a4aac5f183d927e214cc2c2864d1b2e08d2178c00b09d6079c323956109fa4acc3ca80590a820bc432488f8880342fc2bf81e70d9e14843238641294203147ca43a5912a42fc5f783a50f2e1e6441585330aa22edc1ae8b5327e2408c43c88731a0e09f21d2cbef001622541ae90bf0afe13ac0f38665074a10045db81a10aa207eca508405167e18e42a08be8880322545f7823310f21a445c0840107fe1732348c3d106ba2d4c1af8b6b10e638ec4d68a8d212a458c5f84665912a0d745a9835f16d642fc2bf8bef09d6079c05080c515fe1a445db86650da62e02348c1e70aa2528431e8b3e8ccb079c0638059112a0e340628bef10f234742e6caff06ba2d4c1af8b6b163a07ec54c8bb71f7a239c68a8bf080fb0f645ca8bb710e621d47de927f1a1e176454689ad143201f21dbc1e71c96230c5af41c396a62fc443c887310ea231422e84751cbe2e046b68a8d07b226b450c86f500fb387411a402d805a01f41db8ba7038513765f186d109da161c6ec8bc483870edc5f483b700fa1a4439b8be309ba2dac0f3802d03861b1c5e286650b9a2ce2348c3b709ba2dac0f3802d03861b1c5e28665167201f43cf857f0ede38145f18be90b9b23c44728b8117e211342e644dd83ce1e7c03e802d0386392c1db86d10cca15fc59a8be31aa6079c3cf8e4b24461b1c5e2887910ea1ce439a8bdb09ba1dd45ca863917d223c44728bf10dc231545468a19254a2edc9c680d301f6286a26ec73517b6088c58e87a5172908763c58daa83870edc3328b3900fa00b43cf857f03ce070c462844b25d611940f885270d8a2e045e2876d0eea17fc39c873b03fe191c32080a1017219a457f83e103960dfc4d28a370e3a1a4438f41c380fa00b43cf857f03861cdc7028fd683870edc5b58665167201f4016857f03ce21cc5f188c512be1cd45ed81c3178a458c35794cf17e204e4323882d0a4e394423b8b8083870edc03e895f0e6a2f6c39c873b0106079c0168be3118a2dac3328aa90f3e15fc43d88750b0e161441186470eea190405c8ec31a6a0db4179866915fe1b1447388f109ba08a42ff8bf1237640ac5a9821d038630fa411c3b700fa079c0168be3118a112c293847710462e024afc1e7005a0edc5f188c5089601f43cf876d0a4e451423b818327162f141db8b81005a208e2e6827c8d930a9c1568b568b9b0edc5b58665155221ec43c887310ea123460d86e1151626f44e285cd28c5199603e802d0afe13ae27581e6876f01f4016857f03ce0edc275ccab0d9213aa1dbc02d00fa0edc47781e7219603e4476887310ea411466592a11046574c57a880d021a00a46f18eef152624548ef86650cd23934338895e8ccb079c016879f19964a8441195d300fa0edc47790cb10e641144768af5101a04346f18a93122a477c5468a1901f200a4777804710f219944f683fb17b2337e39a8d831d66436257ac8232ba6079c016807d076e23bc66592a1208a432c07c88ed0afe21cc21a8eef198e2a345498a19122a477c33281e710f2393433489ed17b21cd47248d2a93db35145da482383ce00b43cf807d076e23bc66592a1208a432c02380f911da15fc4398875086a3bbc6ab810d19be233c2c783fb06ca393454690d92642268450c8b37049a2f6444a87391046326c46292eb0a4e191c050825707c22bbc7ff92d115e9208e1b28ca5104623044f6815121d1337e016857f00fa10d466f4305a9820c126a9cd5303cd3566292826c9aaf079c39b880d1aa71db4692c525089d10d60f386c7005234943578cf5086a)))) (q (q (q (ReplayFast.packedGroup 6 0x2e0217ac1e70d8e53a2097c64b01362bfc2bf810b09d600f40f380d301ba2d4c1ae89a926560f3c1e583eb170204bc17a821d0366059c9f98452843b079c44a87410e7e01948554167836618640b1816700aa087217ac09b06ba15fc08584eb007a11ac5a284b3059a2fa40f3915f12de1b3c36883b700320872166c1e70d8e3cdc7098c290e821cfc254412f813615fc08584eb007a079c9048319025e11ac87d81f51c9608064b78be883eb079c15b80650e7e384a097c35d185222543a082cc82172fbc04dc03d0f622fac01e87b5004e079c04d88ef0b8e1eb4277810b165615fc1c5803711c61ec4196410b83ce2cac44a937b167d026e455803d8216080404d803d11622fac204840319d2303201ec10b0402026c01e81e70d0a19fc20183f1076500f6085809b040200f45f5409b8402514c39a810b005a15fc0f3812f178e458c44a8361254219fc64e8c4113fe0e94a748b5b07a2216c7aa92d30a66383c285863f013637ac41581f51c0e271a0fad5d303ce131c47b8b1f0ace2e5c5808b550cfa40bc63d8c0a8137514c1d295d303ce310439a8873046607d43c9809b197629bc631810d0dba0bd454689ad24662d521b0c20128a61cd444a810b06c20ee41c68bea8773079c39a85690a4a09ec42d920a86c30804a29873502160d841c68b7c86c308045f5427b80de01ac690412f8402042c2bf836114320ee45f5868f28a61cd40f3802704f619fc64e9263188227fc1d288e911e62d6c42d8411097e2d94631870b00d606bc905812f0a2a33840f78c5a84f7514c0f3868f0e6a21e44398b7d0ad22e5c5dc85090ce219342998ca1063e392413d44ada8a631644e343b98402514c08581e721962fac479855528a6079c33f8b4118190e360f39453219615521b0c20128a6042c2bf81e706c20e341d283b92196166a1dcc20128a6079c39a916d0ad10e36100810b151a2facae988f310e62e0c60d8e2686c30804085836107722c7c54694530e6a37ac4158beb0d1e21cc420838c87730804a29810b0e6a37ac4158a8d0d1e15fc4398875074a0ee45f588f310824a8470981ce87731cd45be83a58e6a079c33f8c4128390e3695086e11c510d86100945302161cd46f5882b151a0d8495086e105e90d86133820128a6042c39a8deb0afe214c5be81e70cfe32749318c41124223ac05f841085eb21cc43a88cf2541080608581e704020bd41b0838d07260a3e4bd828f11c623bc950820911323e1c57b439381f232744778410823f079c34291750c86231408f86630aa202e42958c4706d6391a1c6c31502150d8608581e706c2102454d43618726080408583a5112a07ec085820107260e9444a90bf05ea0d8471984fd006e574c47781e711da21cc1c68647018e0e441a288e3021a4a8417e8e60871b042c1008393074a22540f383b9071a18ec45843b983ce15fc085838b04020e4c1d28895217e0bd41b08e3309fa00dcae988ed10f2191433488e325423bbc6e243a583ce1d0439f84ef00ca0e94367852b115a19121d2c1e7115a190a1c5c03703ce1b1c01486a907161cf46998ed28727042c01b88ed0afe079c07c81eb07260e9436380930d521cf476943a5821623b40f388ef006e0bd447180f906590e4e08588e303ce03e4477803705ea23b42bf832d07171b1c6f2432da542574c4398eef1dee0bf654689ad09e10bd6100810b11da079c37888ef05ea00dc595932f2656011c47189e1085a194217ac10b04020a8a178cb37113230d2147cb4b11322c8a11acbbd065a2d2a104cae7164d08060f38735040214949b48527021622541048685046a2aec8a2423583ce432c01386850ace149439a86d11c9618fc45f9223013638cc61e90f300da513a104c10b11de079c39a82010a4a4da42bf84eb0216082407c8411193908262bf81e70e6a08042929369021645b47968233086a13ac476887511c64a847778964840315fc08584350e6a079c476887310ea1db47078ca5101a392c0869175112a2a9c10486691e4e14cc47192a11dde233c5468a191cf9042e0f3820117de537c39a810b1c1e392c3b68ca50afe22543238aa70412030c620868a82170804a6f873517de079c293852526d2042c31f9145031a04ce5d388c4821704cc10094df03ce1cd45f788950c86042c0f7904317d1042e5a9958517020804a6f81e722da2dac2438b39089a1cd444a94330a4e2fbc8a280530a4a2aa42bf887b10ee21cc43a809d0d5e2f140858fd70ede2f8c26e87fb0b021b2421189bf138226b452e8e3b191e1f62085cb532b0a2e045b5848704022ce4226943329be079c293873517de45140298525155215fc43d887310ea07fc3b5929b17c613742c086c9084626fc4de89a1135a273c1bf82bf1c761354085823315fe1a0479641338402537c0f38b950a4a142cac28b810e6a2ce45f7802d0da2392c31c8ca5112a45b49b4876f24462dac5a982230136121c58e84131c66009c099853315fe31dc81d90c3205d08260f3876d1c1e1dc46528e4b03de393a100cbef20520804178874103ce1cfc03288930afe2fbc2758b81020a049c11a8209043b2bfc5db81e700ca002c1d1822b1dce49846eb86b3178a3ef454c821c8413079c3678208846b079c2bf8bef09d60bc409382010e821cfc03294930442392c104c68b0c85049e39f87411126) (ReplayFast.packedGroup 6 0x11dc27284e70a4e0a6432086470252011a093c82b105a21b45f1412380fa2f143708b9501162ce4a6f8bef007a2f6c016857f03ce21dc43988751d82233c5db8a8d1522292c51b877b0efa14cc1198123024e149c36286410bfe19a4340871d03962bfa093c1e710e64bac02c8b6b031a0a94657868115fd048e0f382f305de49cc14a80470246348a085cbf10116537c5f7807d178a00f45ed802d03ce2e5408586d11c96329411186e117d21ee419b8c5b19363f5c5f1882d1be23b041198bb705260a549c68123008d042e04594df02662fba045c07d178a079c5f78be911ca2fc437088f11702022c43d887310ea042c225846b118623045b58127091a331c9bb8a8b15222bfc63b89bd146e072c21286950e31042e5f781e717d223c4472808b007a2f6c43c8875021603149bb94471dda0d746b6410b805a01f45e28bef17d223945f886e110ee00f45ed8875172a080c4788b8101162bfc63b810b038e2d4c0e18fc6838f079c1f6959d073e392c0638cc31189070e52589ad1702072c5f886e1155200b443d8b531ada347c1ed8c3715222a4c2518a37122a30147f281c709aa136416c890082172e040e58bc50dc22aa443d887306be0d745b58ef716a62a3454883db135a28dc2518fe505fd03460628e4b118605fa045cbef2052034458e810b286223e40f38bef0116231466180c702cf1d84323408b97e22e044498bef00fa2f1401e8aa90afe079c43d887910e621d4225846b16d612346418c1b151a2a2c4d689bd138a3f34212842302721a546a18be320661d0c47c80651caa022a085cbef2752079c5f786cf00161acc5c080d111262c7403e8bc5007a2f6c2bf8bf11906042c0b38aff039631dc38c416783ce21ec5df908f16a60f44097c23d019d042e43c8873021503466ff80d0821728cc51889c518ea27246638b6a81172e045f8807d178a2edc377808b17a22fbc01e8bdb005a21cc43a8bf70bc6374c0858237024e230440385ed17c6161c4168f9e824f2fbc5f8803d17b621e443a845d2b422daa085c07d178a1bbc0458bd1007a2f6c016887912fe2e52068cb1d17de408c01e8bdb17de2d4c11e807d178a21ec1ec80cf04f902d602b8a7a811715fc2758bee80fb2fbc0f3857f0d8e01f4a6f808b08ba421c6618be88117079c03e94df0afe1b1c35486dd0d5e04e48b18bf110f621cc43a8b6b01162314225847517021644663408b8116201c5f4408b83ce01f4a6f88c10ff61b1c2bf94cf0c8e142c3548b6b17a21b748b18bf1007a2f6c016887910ea2f8c6f8882d02e608cc5468a8b147e29643a98ebd03fe0a741d1835d16a62fa424e88f10a8221ac77684bf06462e1203ec57f03ce1b1c357803d01162f6c27580b50c8e149c03e8b6b174e079c59c81390d8e458c5f888731f924fa40c18b81228a394439b93da80fb1b1c843807c816b1b1c35794cf030201f60f88ca51bad00f605a803d00fa52b4a6f40b580fa00f43d687b105e1026e90c809680fb00f404d88a9013600f42bf81e701a2211c03e90bf29422fbc31c85210016080203ec1e701a2468c04d8b95007a01f457f8aa90cd20dc4016862124c622545f7873f0f0e08148148b810396059c097894d12fa049c07d810b26560f3c1e58a9115262c7424283d1146e245401f811d1c163f9499d893b0169059e0f3857f190609f2097ca8d03ce225410292632346042c093cdbb0595042e44a873d17c61e1c39f926317de468c43980fb26560f3c3e4848511ca2b7c5f84105842e524a068c07d0d16026a03ec09b03ce1a145f78e5b007a026c33481e70d0a1a047de857f09d601f408587b3018a23e4082889506be42fc200864709fa002cab080d102fe2092082c57f09d6079c04d86810d0a049c082410b972a2edc0f38b1d0f922394478896f10d2070c23d846b07de0d741648eaf045501f62bf84eb03ce031435986cf1c96002c0bf8b1d0f9223944788bf1170201f45a9810186ba2efa03ec49300f9026e01e857f03ce21ec04d810b09d604040628453178a04bc5a991990c8a1b3c725800b20a6059c449817f163a1f2447288f110c62fc45c0879d07b208cc067417f880a4dd20b3c10b03ce04048cc86cf001600f404d857f09d604bc9ef889502fe0412097c1e7024e37fa080c09b007a04045db88470cc604bc1ae8e68825f00f404d8101176e079c423857f021613ac59f41018136192c54c812f0c96042c04d803d10ea04041af846b02ce26a41668bc503ea25bc17a8bf11d022a5c17284850e7a39cc27c42f5896a435466a41f588d60d7c32581e710f221cc43a86b30d9e392c7de910d142e271434d8139088e07d4891416782160404235835f0c96026c57f81e710f221d45a981670d661b3c3638e4b178a3ef4a918a17138a1a6c09c8df5164a448a0b3c09b02160404235820100790406325809b15fe15fc085887916d60bd40808b5302ce2e047de962282cf239c6cd4101813615fc08582f5178a04bc3258aff007a079c439835d1352040435986cf1c96002c7de910d143228d4ace8167078e0fac6d58b8082030cb4997932b036e0402196c35d007a26a40b383cf03ce22544fc86428203079c080928b043b019432141678136042c2bf84eb05ea0d7401e81e71352059c10e83bb09de225210ec35d0439059e1ae90b726560f3c1e5816707d6)) (q (ReplayFast.packedGroup 6 0x1a14092878511ba0f321dbc02d1b910ce662b8f851fa20ce21d9c6e70e4d042e01f84890636042a1d2c6c7068a05548438dd118710e367858ef516dd0e2ea1094150aa22ffa1c4c54d1cd50d861738e4a86771b44661432f8da237740b2c6cf1c961b1c97581651be90cb61fc955107950c8e2468fea8637251449742ed852e0bb414c431191422f2479e8d4e85ff19dc853403da2ea00f471542ef881e2a6a166cc751a1d09163418e4d004e2eec0c9421994d6499a0fac2250f76101c14b829b062221948a48d6516c507ae39c827d01f62f2a093cbc3178d03dea50826c80df01bc035948e8137063c23e839e810324bc1c4824480c720340318cab2ac22a24293906108ea34ac47c40638102018c4778bf1178a1b8404d4081901a1cd43638c491d5a179c03188f127d20204293954880c7203439a81f50f5a34ac47681271fe614c403190b503d6375c10c80f683eb2fbc406873511f21eac821883b15d21fc453582e72032392c98781f5227d0af639a950b0edd07d60f388c525d641849db409b8e6a1a3c01681e710f621e443a809b15fe07d45b58bef101a0af45a9849d1d322a3454589a1137a271434c86b31512112c211829d0fe61fdc2fa90b50dc61db43b9864716721ebc0ff80a11f220dfa15ece03057907d65f78735118e00b40f3887910e621d40fa86b31c961a6419789c510563cc204dc8c70d1e2fbc406873503ce026c0fa86d11c962cd46d394ad1d0507d640681e7276e2a2483092ea81372fbc08481f5057a31dc04d42bd901a1cd401681e710f221cc43a93ef26d214943b687730f5e08a4535805305e61fcc1a2882b0d6615f204dcb6b118e1a3c0848bef03ea2ce44068735005a079c43d887910e621d45a98d9b07ae127474c9263151a2a2c81889ad137a2714919869904661acc55a8a890896108c14e87f7178242d402a809b0c8d07d640681e709d632acab08597217e498a0acc4772775046629f82bc8217072c1f2811b264a0472077c0ef17d902d636e86ad1ddd01f63388aee807b0c6c832402d805a079c01e807d021602d40fa82cd28a62f745aa83f106ba2c045cb867d02b20bfc4798549112a23a45c18b1f2b82543405e92a1007e0f945f280a101a60bbc08c42ff972e2c0433e945317ba21e443b8875177223a495093d111aa08cc83982f5890a3422177c94f1292293417742cd83ea042c1668b5485df31d41da42cda7de0b3216cc36716110b3605a810b00fa00f4016857f03ce0a8c166916310f221dc9508b0117ba2e5c5dc944d27a219d2166c1e70e6e10a442d87f11e4e17e42ab42a38cfe022c726827d0e7214946ff952c84fb02fc07d918e8477173c11bd0530505080671591750142556c83241f582b201f447980b5021601f40fa83a71ec907d603e81e70cfe0e9c05a810b181907c64798b8282b3042c5f540b580fa02d44748032816b00f403e810b005a02d40f386851b2a048c0ac83fd081a2c7c084857f25422fac3db81f117062f745aa944117ca1cdc79c8429174638120f8d2a107a221ec43a8b3314fa0cec11e885710564a04214886c82b301f408580b503ce3f5454d41238d0a10246c240b583ce1a14a298409018a2a6c09186430c8a173c05a847102b24ae205ad45303ce031409186850c8619142e791a9112a0d7c2048a9b17f202d436c92b502b3062ca894123a8a6079c089cbeb11e6009c2e3410b80fa044c477810b11da00f4016887710e60bc45bf8bd9006e574c47192a1091a048c0f88b1b02b226bc526877f047a57045a841f191da079c43c887501f22ed46848b9282b321ccae08cc8824701f40f3811311da042c17888e3254200f45ec812311de2dfc01b95d3091a152c43985330ef2071c58d83e502b2331c54689ad2b8219520acc6dd25f24f2a091c07d03ce044c476810b05e2238c95080372ba600f45ec88ef16fe152c55287cb005a21e443b88731bc62a345458a911526292c4e28a370efa1dec11985e109ea071c58d812304761f8c6368bc301a628140e5848b02b1071e47680f92a3d056660289db0b1a162c813804d0b5e0562099c9f3123d044e03e88e30225048e43b887317b22d4458d8b2f2b5d044e03e88ed0216079c091813311de00dcae980f9254200a4086803d005a21cc43a8bd9186a152c5f08b7f178632cc5028b1b0396376c1f28df11bc60fc41ae950d04d62a3417180a1129a044a099c07d02160a8a091c07d00523bbc476803d038d042e03e810b11da048c01e857f086a04cc03e803d1dde071e01688790387152c5c9867d279104ce477843503ce13ac4768737101a54243f885f91e4e216c49a8b36824f1cdca7687f71fae355c89f412380fa23b40f3803d0afe13ac09180330cfe54b41c9951720ca54f42ad412383ce4fbc33f88ef01f2009c5dd8ae08217238c03e408b811614945d9408b97664fbc568407da862079c01e8bdb172a2fc4016807d178a15fc04594df02162c7409181271d822edc59c8bef10f621dc439887517d21b8447888cf17024134546812f14962d4c3bd877d0a6608cc9f78f271b7203ec05f93488247022ca6f8ba717dd042e04594df17de2e9c0858bef118615fc01e8bdb0116537c5f881270216048c3dc8be8824721cc0168877007a2f6c03e8bc50dc221d44678a8d14961df411981e70116537c5f781231702) (ReplayFast.packedGroup 6 0x2ddc59d803517a623cc5c190bd16da099c56094530a5a2ab45cb820b01ae078c14f8889111e0d341778a3b18ea285465b830d1c3a274a177c03b160200fc5f581d116aa2ddc59d803517a6583c5f988f3170642f45b6826715822144a29852d155a447c3aa89030a2e2f9c5f28d6b124602a48088eaa853f07445aa8beb16ee2cec01a8bd300762c04b078bf311e62e0c85e8b6d03c62ee4296945304ce2b049e88b970416036c556829f007e19cc5218a4512a227c451b8983134e34b42bd8fe51c16489c87c89010652301214fc03b16022ee45f581d116aa23cc5c1960f17e614b401a8b7728a6099c4288bd315822cec85e8b6d27a22e5c10580db0ce6227c55687550a162f9c5948be51ad60a7c69680a10152191c77486b3199d0a7e4a5894f1292267c4888c750702489c2658cd2841700fc339960f17e6227c01a8bd30236252c4a4894d147a285451a8e130ca61c74390855d0ea907461d3902502272fac01d960f181a19fc541408ba346019203fcb731e6900ee01d942705dd00ee01d83fd00fe044c09083650116384c05e80f517722f7437886852c1e2fcc5cb953b1bfa4f443388ac917ca33048198ddc824300d4a29960f2961022e03f803b07fa1bc4342808b1ed62ffc07a8f530bee0f2c083c1bb184d022eb07929f024e2f743cf803517a62fcc5dc8b690c2e2ac45cb407fa04a00ec378960f0f6223da01dd0250076041c5c18b1f16aa2f7411e960f17e6228401a8bd3167648342b18b96807714bc5aa8b1f0d0a00d45e9960f17e6159c54d8b830a760f442048b3b15820d2401d8bb900fe2f745cb87a701164a7c64a899f1b6a29d4390833f16d9022e01a8bd300fe2f741a4960f17e6022c64a8b29280a1cf41fb408b970600d45e9960f133e36d453a872107ee2db203fc34900fd00ee5aa8a9b08122cec1a480350d0a0f44b0785670a762c7c5e9803b17ba01fe105872880772a6c20486852c1e2fcc5aa88a1006a514c2b383d117d63ca45b68b1f170614ec59d834900762f1c16e864b27a2503403f8b2907a60eac3e380d304da02e45d0407f99e23a8c896825e807704bc7f580cf17ba49741198cf0806b409401a8bb9172e583c5f993d10ce201fc5808a8300762f74a9d808b06ca33d45f2944d15923cac1fd8a8d163e1e94824408b806a00ec5ee953b0116583c812807f15062c045dc8b970ce23f549e88b8317e6227cae99481290a331c4438a9301a624548f184bb07e20d748c0918e8077409403f852d2c1e00d45418b0117722e5c33893d117062fcc44f87351c26574ca428cc715222a4c51b89150e32478c01d8bea8117583c812803500fe2a0c5808fd527a22e0c5dc8ba90d1233a459d8d4903a24d5203fc03517722e5c338960f204a3f545f9889f00fe2d5437888f703ce2ea40908735037e022c6488f2916fa142c5b6825b0bde339c093935509fa361c6508a09105631d432d4121ac1e372c01a949f1752079c5dc8b970ce240949e88b8317e6227c5ee8b432b0634242a2812726aa285c50c848d092e125468289c5146a301434d89571c16435a045c735171a335c5fe83f3017d01feb0790251faa00d49e88b8317e62ee444f8b97074e124c03f8b3b01162c7c17781e7293e372c686892d1a122474546853317ba1c844d691d50f3101feb079025006a2ee45cb8bf3024623dca4f8dcb00fe34245ee408ba04a2e0c1ec8267074e3f5401a960f17e62cec1a4808b17ba1cd45be88f7192208cc3e380cf04f62f1c6178ab30d0a0b7462d408b96760d248128b8307b2099cb078bf309260e9c01a877717d61e04603882b0e6e10a4a9b8f38806b2fac4798beb006a01fc0458b0116761cd43db812103a219fc6069127119907465c1960f17e6128c5d44121ac1e2fac5c1808b160200d403f8b3b024e310c0908ba926aa2cc2090cbeb006a022c3db87351a3219fc6068b5b0aa2216a045cbeb006a01fc59d84a9004e1edc5cb960f17e61a0c0af8d1311e62d541e88c9117060d24285808b024e4a7c6218d1f019e0eac546823301a62684943884310c212b47cb901303fe2ea41c28d7f18c5022e0af81d10d0623cc3db87351a3201fc013836f16b6314c5b28c3d19cd00d62548b1f17d61edc5cb960f17e62f743d2808b0d06340468988f316760f441fe8b8316aa0d24a20812f17ca2f1c39b8805053e00d416e836f107e0072045cbeb11e62c045f587b7170614b42638121006a022c64e412197d61edc5cb867d09522c7c5ee87a52c1e2a145f98127024219fc5d58ce920ca2cec06982a508e22db44a789491746293463a83b517c904865f587b72c1e310c09384a9163e0f945cb803f0cfa2ea49aa86111b5a493451a8b3b06ba04841f88f0e89532fac3db8b972c1e15844798b01170619f425484c707f632740f38ba91686049c9aa8c430c2236b49268a351676283444844c7ac1e303433f8b430e1d12a6b078beb11e6158403f8b41181a19fc74943d796022d5459d83d7134226b464b911b1d75128e2f795db2ba5122ead4918e88ef168c3fa4475949213da0f9c31703e511c601f811a87c72c7c59d8ac107c609e2229c73909fe1db221ac8192c31103ea0687350f5a2e72206cb430e7a17bc2018c8d239210a43d6924f0ed9100e9cc91c88803029c0578f7287731ed447483fb251209544b990d9008e))) (q (q (ReplayFast.packedGroup 6 0x2db41b2803524ba583c0348127172e00ec6e58ba917a62fcc5ee944d0f420c3c5dc82010d0603d47b586dd05c508065cb803517a62f743d0960f17e65134542812d167602641fd803b175201a409386111012079c58080470cf602b43198beb1412283c3de8a47186647b488d8834825b026406d8b6d07f600d492e8be500762ea4b078069024e18444048b9703ce2f4c5f981d1150a2f74a2687a1061e2ee40968b010cf635d45248a8b23da08cc08ccbd72489036e01a925d00d2026401d8ba9172e2f4cb078bf302322ee45b480db02262f74a2687a1287d036e5cb803b175204645dc866d2c1e2fcc44f8069006a497409386111012372c0f38b3b0696036a08cc119163e106401d8ba92c1e01a4093861101322e5c0f3803517a62fcc1008b3b069608bc0af868317fe2a145ee944d219e14cc3d08474845f026401a803b175220245cb960f16022d1c33d80ad150a035a100c09902322c7c034803524ba00ec5cb8bd31d3e2f743d0812d0402046e0ff811a84030d74a498d65031a04540f8d18b1ae104b62b08bea823302645cb803b006a2f4c13387a7004e04b40ff8ac106ba0fc408c8bb903a2485c271819282332f9401d8ba92c1e01a4093861101322e5c5f9866d0232044c5ee412d806a2f4c5cb87a700d200ec09381e71d62290c4898ba926aa1c4208dd355148101a601d8b432c1e00d404c8069023617bcae98bf30c0e057c5dc889f23cd01a62f78b4300d209c412a87b51af62b5439e8d6f080622bc47b81b90e1a44ca08dc09900762d0c089cb7717d5026601d960f01322d0c08d8b55007602642f795d3006a044cb078bf31142479a04cc099025a583c34193d10076527c5dc803517a62e5c0898b1f0f4e2fcc5aa88a11b962ea49aa8e8d144214cc5ee8beb037e1ec459d8ac11f120d240f8412d806a2f4c5cb803b17522d540898b1f1602338c59d960f025a046c5a1412d80760802089c03b2c1e044c096803b02260264344822f008e00d4b0780690bde32a46b7801d170a09a4736857484d300ec01a80690e7a2254b078bf30bde52dcae987b516aa22845d488f30816103485f83d7151a302c4159291049e0ce4ade422f822600ec5a18201ac1e04b6812870e822702645cb803b175200d45e9960f0d062ee49e8811317ba2d0c5b0411381321a0c01d8669006a2ea44048beb0f6a00eca4f960f17e62d544508dcb037e2cec1a4811311e63e24299892c8227583c01d8dcb1752079c01a826924ba036e9aa95f08133036c089812d01322c7a096d60f17e62d5401a803b175220245cb81e7025a17bc093902520262e0a0f8c1e724ba259c758412d825a099cb078bf316aa228401d81e7232a574a0e8c03b2c1e046a096cb3b2c1e044c01d811b837e2faa089cb9700762ea433b8b5502262c7c08d8b3b1dd62faa08dc03b1752583c5a181270c2200d45e98bdd17e622845cb8dcb06924d546b4411380762ea4b078b43024e184401a8bd317ba1c8c06d8bf316aa22844048dcb03ce099c11e811316764f4c1ea91108227583c01d8b43024e00d45d4880903ce2fcc20488b10f8623cc47e8b8281b7583c08940d7ac1e00ec6e58ba903ce00d45e98bdd16861c8c093861120ad00ee06d803b0cfe583c06b811397d623cc09640db81ae2fac01d8fb681af583c5f98beb0226036c01d8b0101ae19f45cb40db9652501494e83651a96032c6608f7f25a620f48198ea3057605743fa83690b3e007206bc11317ba2fac01d8b01006a2f4cb0780d7177219fc4798b830a5a2a8c58f87a307ca2e5c06d803f0466046c5278a5112a2260c08e83e304f202841f881ff2895046e01d8b010cfe583c5f588f315462c7c5cb803f1706044c5ee803517a61e8c5428bf30eb247b4299944d0cc6034c238894f122257041f140db81ae2ee433f960f17d623cc5518b1f170600ec5808b97007e036c36e92f918c6034c08d894f13de29342998b9702262f7401a8bd3163e1e8c33f960f150a00ec580902f1cf6142cb0e952c81b700ec5808beb01ae2ee433f88f31706583c5518b1f07ca14b40898bdd150a2fcc0e8817311a6036c5f241d1951a2a444a68a371cfe080206dcbeb0cfe23cc089803b2c1e2fcc242948520e60d9437f952d19822b4206bcbeb03e2044c5ee803517a62e5c3d0960f17e61b9c39182030c9654ec01d8047150a2fac5808aad0992072c06b8b1f0f7a07441198cd901b656dc52741d187f6192c16c82ed052e08bc6369073090a3fa206dc11317ba00d45e98b970f42583c5f986e70c961c8c542886f19b223545268617151e2f1c6698d4b2909035e0e587a10dce0f9401f861b146225e44a489eb1fca11c408e8d6101ae036c7058edb1e1a09e2089c03517a6044c58f81d10f4e2e5a105c9dd123d078e36d801c82272fac01d803511e6098c145811283a32fac01d8b01006a2f4cb078bf3155a099c0e88b5511e62ddc5c1852d1676514c4288ac1217a2db4105867f03c62e5c33e82ef223e1d5428585170c8a2a9c05091fd243234b4041894b133e3aaa177c03b16022fac0e88b55041619fc3d88267172e19f401f8b77167600d45e9960f17e623cc5c190bd16da0d942968a43148a25444c184711a5a0f8c06980a104661984140870d079d0a7e2ef892b2abd082e01d8b0117d62ee4339960f17e6227c9e881d116aa) (ReplayFast.packedGroup 6 0x23b44628e5704e114ee1b281f7112914e601a88ed18f230d2297c36519821bfc07d451590f200b434c44718ce219f457942ff8bfa00720f5c67d08e103be09388b5002a2ed2017c035005e17bc55b88ef006e23b40938ba516fe152c59b80ed298500c617f910e805f00c401784f11c264efc0f54031806200bc4778193006e23b42f78127165203bc47192a1162e1b849eb8125951a28346388ba481df23b42f780ee8063384c0178365185214c4456803081df238c9508515174900c637f874304f900be2f783fb0b1e00d4476803711de00c401788e30a5e03bc454812504ca25d4023852d068a23140298a9f23c114b6236914923c1049601a802f11c617bc29780ef1152584495088ef006e23b42c783fb06ca1a242968365024a4c841e28ea106822f348f040ef806a00bc47196110bde14bc950803711da0fec1b28ebf11621e7c2988f430a5a034c47681270a7212141e382331efa03bc5da4539952e2ed2296c127116a0fec1e484850a5a500a298ce130dfe1d0c07d9503105d00be1fd85ef024e0d94017822f12e6095475c93030cd2488424280d325422a5c28a8b9a8a5f23b45d292a1024e1b84476810d006e22d490e889d119e14b65468a0d18e1145601a84f111da00dc09386110a2a08bc0af880b166d145601a88ed021a18840f38127176a196c284ca8d09ef283427944f186ca498a275c1c5092e1352138c8ed021a2ca40148365118a1fec138829d0fb22f82138c2710881139e44a850109cb1904581864689c700a44718eef278223b4594952127ae2a2c4e287070dae0d9435988c30d9e059444a87470a0a141c27183a928ca053a271c12702721a6c30b8bb489bb14cc9e192f91769134655e84a88997161c2c08f72898f0cdc17c44bb84da0cba0bccfe50e32247c0bc8459070512b622592eb09b616a40e4891e8953191c4ef85270ed65582252c9012371128e3a29204891f0d947098c290e821cfc36d80fb264e0f3a1dec0f506ca3dac333855126963d4c1e78d3902560ef40ab8fc0852f022414b448b86ba002c353956a88eb0fbc1ae800b0d4e406a22fc25b14f2328c05b44299956149c74341ad8e761cd40d6955107de122a206c06f2b450bbe1778588880722fc201440b918a100e67982bb1c950ffe1a7890287fb117c1af83a3073e0ffc11543f78aa612021fac3eb06ba0f1a0b2c6d102c90fce1f78cb528d643ea1f1ca590fb90f5e19081bb0bf60072161c2c105760b0c00e859321fe370a1eacca704390f4e4c9807683fb0dac0fe42598d8e09641368dd4876b277c31e8abd0ee50ebe6168b52874b356461d430b8e461d64185808084b31b1c1d288c104b10dde7fc86430c8202e406185270e7645121b9c5270dc50dbe64c8fcc86cf00d45f742438486123c1d6435b8c061c4c74584d4867f0d2483742578c8e028412b433d818206b462d43398b021aec34c430f869e051a17fcc6f171507060e0849729a90bbe48189f685db1d0439f80b727250a5e04283ae851314643d38ea684f33a243f88a9f053509c667d8446846b08d45d742698a9636b45bf422f82be2d1a100c7a705fd074663a887c833b021c0b68146825b255c602412198ea266c4e4411b8c422e1c31081e7006a23b43088b931d5209945e7851911fa177208cc8a51ad1044e5c38aef15e22bdc87186b51ad1036e0c381d681af161c2c082a71ee5026644f8a17143231f45468d870c62144c0ce4069951627145468a0d0d7a18c40b6869a806b00d45f5403b913e18446c38a0918ea28544cd86f3061a446434d808d1e9500d604c80db06ba046401380d700d22e5c01d8ba9006a2f4cb0781bf17ba23cc9aa833d188628845dc40db81b6026408d8beb1af6044c5ee411b813204b41b280d717d6046c0af8120825b026406b83fd0232009c5f5811b0d0603d47a98bff1ed60f2cac592688237036c034803500762ea44048b9703ce2f4cb078bf317722da444f866d26aa28844c08bdd0a660d6a08cc09901b62b545ee8beb0227035c0348b9700762ea401a8bd32c1e4d546218a210ac22ee206bc0db00762ea4b078069024e184404c803510122e5c6e581e717a62fcc5568b01008e19ec0898b3b109e44bc05686331412283c5098a471866245408c8a8517ba035c41a87230f4230c41a3834d069e07fc107837706e62db408d82330eb21df45f58539106e23cc47f853d170626540e0849700ee134208dc3fb078e0a442528485064a134c5c1411995aa0d9c14441138132044c04c83f106ba2e5c01d8ba9160219ecb078069024e184401a880903ce2f4c5f98a8517ba1c8c3d08d75142e28cc52491db17720464a2e91c304661d645f585330cce4d5436e871911e614b208cc069172e00ec5ee803517a61e84391811a81b700ec5d4960f00d2049c3088099006a20245cb81e717a62fcc5f2925d01b62db41b2812d163e1e9c0e88bdd04022c04427867b07e235d446b92171516119c8f48118840300ec5d4803524ba583c034812717a62e5c0968b1f0f4e07445ee8bf3289a0c3c5dc809901b62db41fa819283a304b401d8ba900d2049c3088099006a0744427820102be2ee2100cb9700762ea4336803517a604b458f87a724ba01a4093861116764d54853412d8132036c5b68365006a0fec096820112e64c0c6238c6b0511080604c83fb01b6)) (q (ReplayFast.packedGroup 6 0x6643f38f27057652842908059058202d40088f71087e10cc1af889301de399c065802f11da238c201870703ae040c02381bd030e190c45688a904f24aac86e41d78d0a367205ac0b5005609b40cc82bb03ae13f4151864683af06643f3802b04da03bc73380cb2942148401a88ed11c6217205ac1990fce3dc4015843f086609b41af889301de399c065812705820aec01780a1006a23b44718403101a304c4098341016a1c1c9508e5d1d12030c1479465116a30b429984fd0a9e011c320923b2ab219a44568a8d0522286429c8b8b165a2ec45d78b111ca631a201ec641155e174c2e287f0805703bc733819901960b040178cc1112a33d439e87ef04e2110c16c823100560874320864323521724761803d0ab2075c62588eb09d21c1c17541d781de399c44a873d005e0b646608231033200ac01e85590c863b0c7bb8cf50c8246a42e482710fde032c16088e311de1c1c0eb82eb8bfa06f4008402b81de399c66082d9046209c42218199005e225439e923b19ea0b0433f8047006a23b401b88e311de452401588ad0522437216cc19905760a8a138c199057609c4151ce4b006909c644a8199086e1f9412cc8c50069032e16082bb01965574969801d0be64264511843f198106660778e67033209644498c1104d90966660815d089106660778e670332096466080950891096612c819901de224c1af826d0ff213fc320868523fa01cc6284259833203bc8a9827104b20a2e609803484b3399c67987f323064bac23188930e860254306419984b20664138c5d30b8a1fd20ccc0ef04b2454c0cc42598c8e36947d9419980b2066422792b1066a2a0436c8646833303bc02c88931d4200d2077c02f01de10ec21e81b319821bfc0ae809502a233d47b8819904b200d44718c130d9e03ac23b42599f66191a077c6ff01de00bc7b8825919821d0c21c828b098206643fc85030b3a4be4138870a851706c40778485005e00d44768d5484e312e425b801084b33dc40d880ef090a09b422782590fde111c13880350896113c39e828d024e00bc61688ed11c64bac46192a10b8608c445a94030c8e0e3c1478a8d014208244d091dc84e309b422782590fde111c01a92eb1186170c8ba4259a6120964227826d1ee200bc075803508e6392c138801d036e4e247bb8c13068a10bc3fa427186320ea461087f484b3113c39e8f71005e066425c94e703fb23b401a41c38cfe2c320d8c0370069066619390ec81df1bfc12c8034805f00bc07781991a961b1c01a419981de0646014803482d7064424140efa612049c0178365254222d401a88ed006e06c444a80ef17ce1cfc0868199176a05ac11881fd002a034c138807303862314223844305d643a20e1c1c3006a00dc01780ef045a05ac0d88365112a1cfc09388ed17ce043495088b511de06645da823103fa0054069827101422bac32d8a8d1342112c5e78b371b222c6a138c02f06ca2254321864721561d8445688c508620f22118c6851a7d08b604f828a82d700d4476802f01de2f9c0868199176a392c16786b32542049c20c81fd02d50666017836503622254077873f17ce19fc0cc41fd806a23b401780ef17ce152c1b281b1112a1cfc3348673176a066607d8c630cc64d9481c416b8dc2185c45a865b1522264434c869b146e005466e87190e2e05ac0cc85ab02cf255448f40ef838606c401a88ef11da049c95088b5005e0d940fe86690cfe1a14777822d01de1acc4618e4b05763a8422384850272500c5458a91138a28dc34d8617162503be017803506ca06c40e181fd0cfe08b4660889501de0d144628f7702cd03be01781fd0cfe00d40d881c306ca08b46608559115222b434280470e0e19a447692a125d608c48c780d3216e00e476180ef06d20074323882b0b2617242fe423191de00dc476858f0a5908b60178365112a00dc476874709c6139c23795a483fb070c01a802f06ca06c444a81fd01f208b43a384e326b508b601781fd006a03e49e081b103860d9444a8127254222d466082310c8602e411642318d9e46a46e0422d805e0d9466083fb11621e7c2c780f9112a1c84477803711da190c3208f771d860d14656870108961214217823328063ecc546882b14961df459b8b7b17623cfc57c41fd806a06c40e1802f11de00dc4768127254222d41b2822d0f861bc45758231198207f42988e4b0c8602840398f771d860da41a28cad08961214a018a8d13422cdc5e78d9116162c4479f8ae4846300bc1b28895006e1d1c280952d09c619020fec46d102a0aec17c83050685070e01a88ed06ca00bc0d88cf5021a225439a872111de049c95088b503fa3bbc38393c103864b841fd858f21961eec546804714964c841198bd909ba1e0a0fec2450545070e01a8365112a1cd44768cf5024e3bbc5da8617038506c61b28c450361070e01a88ed2736070a0d8d40d0a7600bc01a88ed036203e41fd803305b106c695081270dc2487401a88ef11da2dfc29d80352542049c45a88ed113a15340fe81b10a9107f65458a59005e0d940b28037118a09c440a8745046207f20d8c36508de10c40d883ce8a9b587c9eb45498a7600d401b85490e8a1f148f881fc8a9300d401b88ed024e4a8445a836527ae2a2c5498a59122a09c422585490892121459b8eb70a9515261b287e884e33894017836502ca) (ReplayFast.packedGroup 6 0x3cd46b395e32a41062e0fd9262830f03e433f872c82d71ed402383b911b619420a8c0111cb105361538212824b321c950412383fa0f44575824503261f0c54d410386ba0fc40fe939b0022574c58d8b7f005e152c5c981cb0cfa00fc98492a1009222dc2468fa3089635940ff922f151a587472040cb8022574c45b8351139a258c63a8b431a3e049a018c53f006100de00895d3185a0d448458f351f4e402a017c54b07ca2c6a008c011203900ae0f6935280231c9c0158011005e30b4249803511da00dc0148d54805707f40658011020600d4014802b0a7200bc98481f92541040e0819611006a23b40158bd9006a032c471802f185a229401a88ef002223b401b85ef024e18440158b292542079c7128b7f09262cdc6938e408197047c06581fd0bde049c0f3802b00222ca40178c2d021a4e6c01a803719122f641a488a5174a2f8458d86111219047e132803481ab0c5401a40cb8196006c39c852501aa048c8658f590f6e00ca06ac67f019614943228aa7036247f2065c0cb04da3112065c67f01aa3b0c32180cb0da200d2065c0d51d86070c02c947f01aa3b0c0e18059019619fc3228ad304da00bca8b867f0726379a081c0f90069032e06a8ad31d86011c33f86430c8a070c065826d0056004401795470be2386c1b188952246578426f83130eca0a5420840d58cfe00aca9340cb8cfe00ac9df809529fe11a2015c0d50ff6032c39a802b1a4a34aa077c27b04bd032e0d8803511da23bc065802b01aa00d408187fb118a1b3c36888ef01de00bc33f940d023e191409288ab0476009c85841258cfe1914140852b09fa38ca08fc02b281a19fc08180d50ff623143678011005206c4017863f023e09b419781250725047e39f85510b4e197a081c02b006a4bac367811f1152040c8ba81c3281a1484092c2d729ad040e081803511da06c447780ca823f004406a8103006a1fec01592eb0d9e00bc61688e32542228459488ed021a00a409381b111de1b844678a8d13422cdc225811f019700cc065411f985a0d2433f8c9d0726047c71a410381aa1fec0d880ef00561cd43d68d2b0ede149c2928d3505e608a423192eb057a05ac71540d581aa00ac0d880ef081d03560fe80d5024e00440c840d5a61200d40178c2d25422284008810d036203bc5948d2911de1b844678a8d152628fc4d6891517c22a942a582f116fe4aec59b8bcf16362e4c7c98d6b0b6a4b9c1ed8f810a1e145c49180d5120503be0d88f7101dd03de33f81c3046e1912077c0350056027c017838f0f6a00445948c2d11da00a407c810d11c64a8472e81cf151a26b4104834901ee08cc065873526de2c3c7da8047289e3cec4568d10819700bc61688e325420044476810d0052397459481cf151a08241a48a19024e0a3c11a8bb50c2e548c4b5872515f500ae01580348023004401a403d92720392008c011005723bc471803711da17bc017812725421b8409388b5185a22840929558802300ac07786ff0022032c136844f02a205743f58441007a040c367803482074bac36c403d80561bfc00880cb02ae0c9c9508095051a00f40178c2d0462191c2958057020600dc1fe8ed082071bfc0658231002202542278643008e00f40158157064e03bc13687eb088200bc39e883d051a4b2445688a916c64372065c01101de33043a1843f02061fdc27f80cb22a62b72065c011198210fc3a181030fee13fc2cb857f0dfe032c1af813909ca049c01e802b105600bc35986d911c64a8472e8eef116a1a748bd88ce82070044660843f01de040c8a9828a820733041af80110206191c32081811605040e66085210a4a0a2c01587df00220d7c01e802f185a014c843814d064e20f441488ef25763552008c02b01de09c4660835f00221f8422282f715b2308408185210a4a218441441038c8e19040c68b02802303bc0158271198200440c3818b0c8e040c01a418b8a42066402c418781de00ac138801119820d7c8fe8685030e00d2065c0cb1839061e6ce81039186392c15d8444802300440c6818f04b103de86483b11d0a2dd2008c0ef005609c400884ff0fda454c3234011a61200f401780ef005609c43a181870d0a040c37f87f70196330421994ed0e0e096431c818b01ee06f42fc8010830f014c1518642807b00ac077802f0dfe00f40c381d702a209c20ebc67f154e01543a1852509fe13f414194ed0cc6197c16e853701e617ec3854187807a1bfc01580ef030e01640e181d7043a09c61368daf089d08760c380590a420a8c8ba41d7812a33043a18597201d0666449826d09fe52d20c3c0ef0cfe00f40c3846d0069061e15d8441088a224c13694b5183a140c563403d8cfe00ac07787e125fe1114145805322a62152015c02f03320aec015889304da00f433f80b5030e0164553852509fa0a0c06182a31315061e2e98b14816b1fc46018597154e016201ec199005610cc077803d081600d201ec199005610fc219826d112603bc73380cb058200bc05a8011043a13f401e88e30806304c383864703ae061c08181bc807b00ac136821d09fa066416080b500223dc421f889301de399c065802f007a191c32086850206036c138403d805609b410e84fd03320b0405a8011087e224c0778e6701960aec01785d3007a0164342818b020609c60de91630e0d087601a802b04da))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59c0a340f981c6150c482894681ef15fc34e40ed80222f6a06ec01116a650245c0400d80222edc5ca8b39001a2f4206ac34f0995032e3f982c30fe1024e45a869e80f700445548b6b17c605140a084ca80a7119c1598b448093004437088b51702042444988d310fa220ca0a873d0e821cfc17280fb17124d2c5b5903d089a2744a2b89a102722a541c1403786ca07dca5783ce806b1e844bf40119ee20042014c05d029100467df8727005207f45da80530022574c0fe844d00fa152a019ca190e5e091a014c037185a00a400895d30066079c01a88a500924c247944049823e4c2401980350eee07f403d4035a43a00cc0f38035261200dc616802900220494ae94035806600a400881fd26123c44b1040339f7e07f4984803301f223da019c011006e30b401a877726124a8401481fd07822cdc065803315f900d690e80490cfe00dc01487ad0e6a27fc5ad8551006a03e41c98d1106ee009c31f8e4b0da222fc9118bd480930124029c02918e5012601b8c2d03fa0044ae980330a962f3c07b81cb113202843c74037806e1884049805303262e1c06a802902462d0c09386b50c22079c0fe80110092574a029c035012609941fd80d503fa238c02940d5812600dc117815f03fa00a400895d301aa2cdc1a595ce81ab024c0af8029045e2bac01b8621170e00d40f381fd0022574c3d684af024e184435a80498a962cdcacd80ad0696320201bc0d5012607f401480112ba62dfc5ec854b166e2e9401b867f16364c24950804917d60a9485e8127179e12bc3b38f3681ab4c2406a83fb012607f40c38ba481ab024c01480d50eee004401393092542182433f8bbb2a5a419406981fd00520044ae98b7f0a962cdc58d903d21c207aa06ac1fd1725024e0fe802901262cda04fc53f0c2e364a049c1fd00520044ae98b7f0a96566c5da950500fb22dc2468f3e806f027c02383fb03fa00a43da8cdf045900be78d8198805307f40198029005e101c01b81fd00fa4c24029c18700f500de0fe8037005e4c249e0801116524a840299443151a28640498127172611c45da91db17b101f60148407008e1eec8c081f480a706447784029806a238c0088029006e00bc476939b196500a6476802f17b200dc014812711c64a84370802f11da0044ae9889d2a0e2a4c48a8102806f0044ae9807d185a0d4401780531686049c45e80d5170e037435a8611006e042c08683db01d900de06a804700a600bc5a1807d006a0044ae98127117a03fc25388e31dde00da076c02f00a62d0c09380dd0c221ad406a8b8700fa0044ae98c2d06a222f4076810d96f62dc408c8b7881db00bc06a80531686049c03e80dd006a079c076410b824e2be4452811281db30b400895d30c2223b445e811b243a22947be8c1916350376029961080fb07f401780532bae4c2403dcb43024e4a84370801103ce2e945ec889d0a12157a029c0d5005e00d4476805301f203fc69987c32b8203dc64e952500c9014e017803500a6035447688e300f6004495093c1080e39c41ae8cc100fa157c5468a19080e39c447192a111da152c0e38bb50fc619cc73e407d8dba3bc4a448b05215901ee00895d3254222dc017880f05fa500a029c0112ba600d447192a1116e23b406a802f2c3a03b401bd2a10022203c1ee80371b423b1a017c011006a23b406e807d1056043439e81a30f6a00bc3d68409031e057c4718151185a203c9508127071a22843708ef7151626f408592b100a6030403d410b8022574c6168351053a07cc90484231d9e112c85f839c805f00d406e807d034623b408680ff02161ed401741a3905623b4086873d03423e3a03ec0dd006a01f413287ad03171cd40c541999f5a1adc34e407d81ba00d4476803300fa042e33f80f923462cac07b8b3f0aa2019203ec03511da00cc06e80470a962dfc00895d3174a00bc20387b5168e238c616880f25420d441ed811b116e215c0938233005235bc990402f806a23b45e780dd17262e9428c81e716fe01f4694802f1636054409386b5021613ca0a8ccff0051042e2a5803f0cfa2a945bf80112ba6283c5098c7d13de254c48a8a331f32068c24482690c023014085848706b5037601a88ed176a01f601a864b00fa0c540a887ad0d1203720a8c07d11da054409381e707662e9435a826909ee28d206ec8ed1162238c06e416b91260bb20a8c15102d600d20a8c0350766458c950889f0022574c7798a8d1432283403e819900521cf43258f4322c64a8444f81bf03ce468c44a90bf0362070c6b781510d66308c4618ba5066205fa0e1c64b1e8638cc2998aab174906c601485a10e7a1bec53881d50f1237945378c22833301f48b181bf2542227c1d9864b0022574c0cc816b10b23bca0ccc07d1cd905ae6d8802881bb4a8400895d307a20fc4616807f01ba152a03ec1fd00fa458c950889f0022063c1d9864b2ba606446d882fd1de501f60fe807d185a00440c7864b2ba600d447192a105fa345a03ec07d0e7a063c325835d163213e203ec18f00fa227c4539521185a380c0c7864b16ee05ac595418f83a62cf203ec18f0ce601f20c7c18f01a606c499581988363063c09386170c960044ae98c2d01ba2bb40fe8ea8831f049c8868a19151a063c131810d0cb61c9a0c7c18f03330d749318b2a831f049c8868a1f13660044ae98c2d07ba) (ReplayFast.packedGroup 6 0x112c17b84d4883b03ec0b486b916ba19a40e382fd0172009c87941eb8f9e548441988310dc206444598cdd090a125c11889dd06ca247c35c869d138a28cc5ae86690216071c0eccbff01ea2fec709416d830e1f3c8b1952110660044418882b06ce419c0178b4f0dc2064445981190ffe1ff466e813903d6121424b8231196a27744978c8905ee264c48f86b9039211640b681d90d32289451489a1122a364418041d986ca337430b8f171c2605140ec82cb1fed07ae09c95210dc206448338cdd0ff610744698a8d15162a44549894d1342271451b891503d611743598e4b16ba0e4c06281c683d71b840c88cdd19120bdc7c0841f124e24040e58eb7132e301426c844b033601dc46281eb0d663cba17bcc8907a2084c0e982f70325107e37080011f0224044918c051e2e107c275441d8272548437081911102220c0fe821d06ca384c39f874101f642ac05082050172322409181c707c210744cf89c52aaa107e81f8698883b072c1f0894b139e045c08e8f810336007a017d1632a421b840c8818711661ffc3fe8cdd091a00bc5458c1b10fa2204441883110661f443e7850900f7108c2158e8b0a0500be8b195210322123420c86e106ce061c45987ff0ffa1c9466e87fb137a27140a0802f0faa143c20e869b00f6108c225852a883b1acc34a88c50896109a017d1632a42064424686e119ba061c3fe87ff028221f45468a59138a26f445987250fba00bc15686b90332107c20e84fb02a105064e289bd0dc222cc41888330fa21f3c0a086b9120230140a18093111e10aa295c02d2a421b840c388b3032212344de850f0f1a0ebc43e8a91146e271420c869b00f6108c2268c890202147e0918515838e36aa287c88f0d2e10aa017c7dd0d320ab430e802e828322cc41888330f9e1a740a181411ecd14264e18991204e024c480850382863012280c4d7055601da27fc9c5137a409c0a0922a89f71ff43ff892312021c9421184250faa0aac15681431e363c5c602850f0a6a13ea27cc553097113de1a5848d116613dc5458c1b10fa22043e887cf0846373434c44f7869626f44e28423286e350c156861d1e3513ce33b815080f72d3c1ab807a89df22e44e284ef0b0e1a62277c9c513b2417c1ab8f1a814b02941d841f187da0d7446294ef073e026c10b82211c9607c2274c6b311865112273cd8709cb282c6d6416b8e821cfc1ae83ef2aa24c0c0b544e3839239e226fc223098d0f661d783d9032505ae39a816a89bb1d0412d8b5887ef1ecc12a83f6863b486c18e8160807722d401d40998dde026205ac743016900061a680008983015c93040cb8946032a19cc8b9067106b639c81ac851f0a3c0fe44b98d1e1c2a25bc68f0da9005e347801680331a3c00c44af8d1e168a0b1c68f02c512a63478706824f1abc09344a78d52049a24cc6ab024d122e9b0812682bb0574093415382a6049a244c6a1024d120e366812688ef1a9409344738d46049a0aac155024d056e0ad812688e31b1c093446d8b2a049a234c6cb024d119e37e812688c7167c093443b8df2049a21cc5a1024d10de2cc812688671cfc00d85511c6500ee377803a885f225c6ba40998c2e0262000c0010e09105e44d8c80857b006c15e4415913e1bda012c0251699104e51c9442882308b4a7040698c2201a2097c3d9025d103e4518d04881322746e94407913e19aa201c6710dbd10061168e5e87fb1ee495b43fb995612a21f8c5b30a3d0ce630883388513225c1444243914a090a0acc05702b100860108400865b02fc19643dd87de38ba1edced51d2d0f5e45a86f2878311ac61243b9913e29da1d9c8a51021008e0118f56802b22d400a43b1804a3d3a1c9c05722450e3e1168e60871b0fbc24541ada17e06b21c4c7430711018e03181e687171cdc42643778e7e3b3a1b7c8a124190dae450923286c70d94583435b8e6a13ba1a1c31f22610d0645c875c86631ad438842fd87f20bf2197c8750a2905961b58164864f465ca9043198e6a4fd218ac4fd27490c1642182f685fb03d417e4107a58e041c17542fd84aa4c0c1e68893017e154476783d70ccd0be6358812685ef1ecc12a8b8926de335c28288931a5d0bc62fc91cb10be0c841e742eda242199a175c0f505bb0fe41e542cb91261d0412e873f05950b6639c873b01f50b5e45b88d2859703ec1e742c3818e4c5a151c44d29b100460089006852b00441b7428f80220e2a146c01129c50a2e0088f9085070044a6f428180223ef213dc011190509e600882ca80cf0044033427180222b2a134c011205909960088ad684c700448204259802230aa123c0112631091600892cc847700447e64237802256e211ac011093108c60088d6c845f0044a48422d8022505a10ec0112841084e008943284130044a0a41fd8022504a0fdc01128c507e6008945683ef0044a1641f58022237a0f9c011280d075e00893b683ab004491e41d3802241320e7c0112001071e0088c768387004469e41bf80221a1a0d8c0110829068e00884168327004458e419180222e020c7c01111f1061e0088be282cf0044209415f802223d20a8c0111729051e008868a828b00445db412580221a32091c01115fd047e00887be823700445e8411980222fa2089cbc9061a24aa086c30d1e95042e00893f082073be430b808f1ff625b44c8869a81ff)) (q (ReplayFast.packedGroup 6 0x4fcc92b8e63084a07ec0d983af068e0e5c1e441b9aa4206445a7848d08e22314225818711661d24175818d06c20c3c32081b9093204e49f992570366022c0a28cd315162a4c4de891503f6031420e408b8d02199c0398551011506e65a7844b0322548436e85f30372210ca47801d0d02196432b8123040a100406e94ca840b1d7c12e8ed917120efc1e58205034506e60c680a12a4206445a7848d08961d2423381b9037605140fe8cd3151a2a4c4d08915083a0314094812b050638c479480ff0f6611e220ec44b0322048c03e8fa319120f4406e839107910d8625394c9024d0c3e7c68e232a321262175d52103222d3c2468471118a112c0c386470c863f3c2538127027206d40c1884324ae485417581fd043a1a0432b812303f22e24182c3e503250bae2388127027209ec5a7848d11660bac56f83af15162a4c9b489bd122a07ec995816b06b60c0609183d11f450bae238812704f604e49728ade83c711c4462844b2a421d240c3845d25d611bc02d81230126051414081fd02a203ac0cc86470c863f3c29084a7024e425c8a5815b02ba210c6bb9397046a1ecc127848083335484050814f1c2608c407f8c9f15bd053e3a0873f017103fe64483af051a0d24aaa40eb830e03b40088d9f1e55024e23881912a4222cc392874919ba1a044c5864102a23f3c29084a704f602e421d8467003a0bec04980ed0c1605cc3d08db91526080c118828d122a069c26a40938e82507202dcc89032254840848093090a125c24a823100ba2a344d080eb03fa016c104405d88e2061c07880d501da01740b940f186ca061c0a28f2b01fe03b2075c36519120f843a4828308e22684525906b01d6051407880ff9c261d0439f815d1fee01bc24c40f181da00449e2815081d733740a880d501da00443d091ed19b6441429e40d59c26123c3a082cb0e7e10ec0ae814e812732241f081cb021211c40c3952111663cfc75b94d5028a27444e680ed134231d402d88d300bb1b7413d84990b863eba02dc21d03b229cc03683f7032500be0c8836720ce061c8b1952102321ffc3fe87fb0dc200bc5a7809300ba125443e8a91152628dc48a80d501fe03ac0cc82fb003a54843708191092a21f454589c520ce03541978a93122a296454689a1169e061c45987250246016c0f5845d08d60d7c9018e4b05ce0f6a02dc12305f600741978b4f0322419c0c38cdd06ca29fc16380f11912016c1e881d31ea60f340c98145049a185c6de814e81d754843708191092a21f454589c5065e2a4c48a8a91146e29645468a4b13422d3c83388b30e4a337403681e3024603ac1b282c71912016c1e881d303260c14076806182a24f143d0814523da08cc175405b93421c940008f811212248c4ad8f1700c2016a163c36508d62efa075c12320ce548407581eb08ba11ac1af920306c2464a0f5c3af0dc2064466e8c89051a24740008f811e2e248a0f1c1910333042428a416d838e1c6207fd521092a07f4104821d03b201b42a983f71b72064c091832920690356a9086e1092a21f45498915151629644e28a8d169e061c459874919ba1acc35c88c508ba2424491844b19120a0c4ad8eb7024603540fe8209043a0764340855317fd035635c872500b61a4c83b806181aa25aa02dc05b0fba0aa478b8199061e25aa02ec0930e920d9c833802f169e458ca9086e10322061c45987ff0ffa1c9466e87fb00c2175c2c281d9119e2a3454589a114b21f7402e86b30d72231422e8909124e112c6448283127a26341578003069a07741c0838707c202ca02ec18711661b844678a8b138a161402e8cdd0d321a740b6861f039203fa0ecc1fd041208747098a7f0e7e1d0416581e282db061c37088b3199a18040a840618126419c0178b4f22c65484370819106ce061c3ff87fd19ba1fec03080ed041205cc5488a93146e24540738b5d11661b840b98cdd034e33345468a4b02da05420d3c1c9038a3d9a0b6c7a10aca336a073c19119ba1acc35c88c508ba249c480844b1912265c6028497038a13ac26b81d300ed01861b3802f169e458ca9086e10322061c45981190ffe1ff43928cdd0ff6039c0b681c900c2121424b823112160d9450381a716ba28cc51889c518ea233c44081fd0d3604e47098449210a1d0416582c6834f19a40ec81a7038d0766a90814503fa19c43028ccc834f0d940ec413d83260c041e88e6480c306440e495210dc2337443e8a8d15162a445498a3f138a28dc48a832f16ba1c6c334813d00c2242c4cb8a070c0a15ac2b881c70eaa07fc0f58c8908b20834270413daa421b840ca813d034e1a6c0698617028a198427c866282db1fec07386e1032233744938901132e30140ca8497038a210c43e8a8d15162a445498a3f138a28dc48a832f16ba3cbc38d867d0ad615c4091875503fe05b40f5c46b06be480a0b6c19119120bdc1068b9e81cf1b840c88cdd0d661ae4462845d1202112c6028195092e0714421887d05ee275a049c36720ce00bc5a791632a421b840c88187116604643ff87fd19ba1fec4158831002220cc3e7816d03d6039c049869d11021acc35c88d3118a11744808a9308960bdc602891509d5039e370819119ba1fec51489c5122a28cc545910f1a3e05141d78e130e7e1d040418151083a24244808947180a07140d380e70cfa2d7435988c508ba) (ReplayFast.packedGroup 6 0x199c06981411056210c46880f3151a03744d68d668283154427683af0e9207dc3928acf06ee1ecc119825f03260f6455f82fb03d21854132413b875e468c0c8848d03ee188466e88950e7e029c13486670cc202dc1238669215604e4245932d05f6301449581a71d163c044c98e632be226fc4de8f05135a273c97384e0814f225439f91a315a653fc4fc849904f2120c234800b25860162014c35d0839000e3fd81870ffa1ffc3a483670232458c017813d083207dc392813b000600a464480a711e20504997932b0f6609544f080fd085a314c1bb80fa82830644310952103360d7420c81f7116633743fd819305c62e1c09183e5028222548d1873f01f609a41fa825d079606ac35988c508960e5c7d190ab139e04e480641ab916636b451a8a33146228344de8c7505ae21f444087d10c6210ac05081aa82831ad46d68a33146205040e843f588ce10ec00e438784ba0f14722826885c70d741f78161063a486c07a8e4508bd066e1ae8485091a4cbc0b0819107d6324c76283f4814f1884a9088b3028a3d0c0fe860f12da263c7d580d3014e12142468c930321029e459896b151a0b5a014c0030e9207dc310952111661ffc3fe872519ba029c014883110660b8c0a28f4303fa183c4b59115137e244c4c795891f5624047728c05033610aa171c3e905c622cc4ce8917070e108a171c8f108f100a605380032a4222cc3ff87fd0e4a337420883e90902127c44086150c260b8c46c8207151a2a2c4d089bd14b23fd4215804f121227ec4ad80291aa1127e3a481f72a4222cc392926b03a228ec504899d00cf11e424f806705fa064c250cf7b02a1127e3a481f70c42048c5c380ad048a18ca240c7250c221ad4100812326be074450444118e9207dc310952111661c9466e81451e8607f430788bb12d644549358a5b1226313cac485e11dc9029ea9080a707d3123412d40a7855a1f44001952111661ffc3fe872505c6029c1c3c44d04b723c40c840a783fa0dc41d384190e9207dca9088b30e4a337412d813903f626fc51f89a108f213240338ff51c321c241c38909014e26dc1d883e902a21e9c3aa425b83fa1d240fb9521082211e40338e190e120e1c1e881230142008407a84ed017e0f2c12d90aa88f3064402f8a75085f048c17e8192882307444ce420185fa064c100815080cf07fc106806703250ece057874903ee28344d086350e9a3fd2171c74903ee188466e926b11b2183c7818a8d028a247c50689a10d823fd43a6820d1ab6064c17e8b868007548410e800285470ebc24e841903220a8c2004003875e1d240fb88b30ffe1ff439287fb05c60ab43c68003093a337430888f11d3206445458a91137a28dc211842b0896231435988e109e61c62171c3af093a0b8c41888330fa21e3466e86150c263c0c481891f11e23c840c8845108210b8e4598cdd24d623647818a9111e2247c51b819109e6456209dc7fb030e1ff43ff874906ce04648b1802f027a07dca9088b30e4a3374076820900220b8c1d783b3093a2a345458a9324d6292c4de891502760dc4478819123ca11e42178f051e06265448f845103921404211442f855a10ba23cc74b1cee3d1209dc3af11661d240fb872507662a2c88089bd151a292c4d0849d24d62a4c3ff87fd19ba322423c8f03123e11547fa8e6308461d2c09d82ab19b614f40a844798e4a0ab4103842f848224ca171c74906ce061c39287ff22c6548401781f70ff61ff408c813d002203b417188f1191233740c39521041200442178419116606442099021091a11347288a8b1522185430988e1137a28dc211815105560ab433b900512063c82171c74903ee54844598cdd06ba3ccc0b986150c262a345458a91143226f451b88f103220b8c24681231b5a19e4359891f118a4ecc47d442f9166184435a896b24d6289424f84a11ec21a6209ec187027a23c4182d52100220d2c6448357083209c41ac8883111e0d1c0c88de3151a2a445498a0d1432292c51b8915060a1b7414086ed0dd62254217820502c2199c4f091c0885f1d240fb862102462e1c21780ab8d8202aa217c0ed0e9207dc66e891f07623d3447d8633294613b40508193020a1d1a182d5210322188400880ed0e9207dc0c388b319ba22541718123170e36b433c86b3123e0ec446288fb0c66112c27680a11f461d1c082830485c754841f7820505c6107e3d08150877f188466e81451e86101c8ac85431ee5081606980f5040904f61a58c8906ae1064138835911060d1c31095210e4a23c40c883bf15162a445498a37122a107409e816b112904f6a908191091a0d2c6448357083209c41ac888f068e188466e8b87024645646d681cb124e0ec4359871d132e23142ff844b1f46135c1e883e5064a10bc0c9813d0f3e4cac4f0842d10e1107636e8281112a468c1c8c73f07210efe24688b3198e378c5e486370dba0a04419826509da22548d1839182d603ec13442059fc20512017c11906ce23c401741b3933210aa017c74906ce419c0c3916302321ffc3fe87fb005e11c446281e3037206cc3238fcf094e049c0da960a836754840c88b4f091a061c076916f1526245454589bd0022112c4598361061e19040d984990dba08143408659024605447d1903d0f420f4406e8c8907220b8a102d521028a03ac0a841b3831a2d3c22588b30272))) (q (q (ReplayFast.packedGroup 6 0x45e1a3839f01421acc441888f03ee1b844698a8d00e32834035c2450c69010e035802b07b500961a38b4f2a421d240c38485046201c40128c8908ba11ac1f79193196a06141ce839f241200ac0f6838d00d6025400c8468804b064424b8495090a1884441888f068e22cc3928cdd069a0d3c0968f430cee03d49638f53079e064c1e88233041a010c41886eb119e2a345458a0d1342296408b874903ee1b0405780250c69010e10681090e9207dc66e892b04ca301448c85131e02010c100845b01d904b624b8495025a069c4958925180a247c4ad8f012b1202bc22c8c7d141a24a4519814b0dc24562096c8b310621bac4678a8d1516283452c9589022f249c48f898d11f60abc2c18c4e80e3064424b8495090a1884441888f068e2d3c3a481f7116633740918b8700c23224056834d069e007c78086c1180a0ec441886eb1a0618ca00fc497092a493400f86e10dd604b40a5401f815a0f840e58497092a49346a389710dd6284c00f8459126101862359193196a51ac1cf83a307da4822003c74906ce000c5a7802f0c42061c8b19521116604643ff87fd0e4a33743fd807101da082400880070c2a183c0a28061090a23c40c882310926125424b8365027a048c5c38117191211ac8c981f12412076e1f99216822f072c12c83e1015a252c545811719d60c6c074413d81ea4b1c0b08f53079e064c64483d104661e8c10681db23d901861b3811911e2082c1d7802f000e184c30a81870e4a1d248b1952103ee000c03880ed0412004409988b30ffe33748b78a8d151628344d08a4b14b201840c987a31fe247b466d8903131227dc8418c4f0bc23542030c19100062d3c1b291632a4201c4008820901da018401780710e920d9c0018b4f0c42061c3ff87fd19ba1fec0918b87027a322423581f0841700bc00391632a4201c4008820901da000c0c388b302320d9c3ff87fd04161bac46c8a8b14b2096ca9086eb0c261854008820901da061c4598cdd04823c0c481891f13121b048418c4f0bb223c40c881c91999082e30986150e4a1d240fb813311661ffc66e820b0dda23645458a5904be0904481821484bf22cc376825b883e2b0a105c74903ee04cc66e8f1f28ea183c30988b30ffa1c9450e8d630f421d2c2a389e513d2276c782890b0b120aa4627893314bd001e8b1952100e20824076874906ce000c01781f7030e22cc08c87ff0e4a25ac546916f2a42061c07682090022082c37586ed0dce1c94459874903ee2764524896b14b604cc478819109261254602892f130e279c12d82af03be001c50e8d630f42151a12dcc0513b622cc3928c4f1aa2001c27a8a9d143a1e8c040420b8e9207dc79941338dc21844799407186ce000c017818722c604cc27986b50c2254843708b4f0e9207dc45987ff0e4a33740e88a0918fa31d44cd896914661a6482f821d0f9e161409c8071032221f424a8b5c83a30cc40a841338e9200bc0fb8621030e458ca9088b302320d9c3ff87fd0e4a3374099814505023d0c0fe860f12d628d454688f103220ee48ac820b119d04ce1b38003169e00bc310916302321fec0298133090a0354478823080a711741af91a3112a120c234873f00b205741c98053016e27e41fa826882670464017836700062d3c8b19521030e1ffc3fe87250ff6322409989d1146a2a344788191036607443598213024635f475b425998fa267c09e423f86ca44d4258825d03460f1a109c21d077a07a61fa84b101a9074644081ab024636b436e8d47246e019a0d9c191191222cc66e88d10c6e066c4158833034e247c17b953883572204100821c833722cc5e489dd11a104ce27987ff0ffa337450689a10266048c12d813d815a1d240fb83e11f4236a40d2891f0e9a3c0c3194133947e13cca9088b30e4a33740a881330d82247c478813d05fa064c1068f7a827f0ef41fa84b1108a0b2c936413d93421d240fb821d042625ac31381a51e0504ce3a48621048e054408489ad141a28fc32588b319ba3fb46c58d5b0c5e081c0578f091212249c0c98947132e0bf41d7813300ee23c40c88213057e0c4407241338e4a0aa4103823f12b9019e310812304d2034c92440038e9200bc0fb818722c65484459811906ce1ffc3fe872519ba1fec09e80030dba0a0437086ed0dd604cc644819b07d204fc51f8a0d134206ac0e88c05055606cc4b58067043906ce39286150c2607a4027890913f6256c6a881490366297a0f4c6130c2a1c9422a8ff50846081c4e0800914ba27ec6a841d193423c0448083b31fea081c78241ab93421d240fb88b30e4a20cc464896b0e6218540d5413f9912061c4598cdd137e296c09f842303a21154105413f99121064310818719ba0aac1568c051e0a3c0448080af08aa07ec09c813f09320be4132846909da1694ad9855311e2096417b841683373224a9086eb0dda1d240fb81870e4a082400888f10335074621587dd027215fc17c41ab99ba30141328901040e3fd20cdc8b30322378c246844d151a2a2c4b58731137a18540cd84228267548437586ed0dc204f43a481f7030e22cc3928cdd11e20644246813b01da0824008916f151a2a2c4b58731137a296430a813303370aac15682648267108c6a88451026504eea908191091a0a0437086eb0dda1b7431088b30e4a1d248d18029043a0ebc09d90bf0aa2) (ReplayFast.packedGroup 6 0xf3c1fc8261063e103205dc3470d0236e45cc8f6d01ea17dc644849b01760d2c1e78b4f062e0d9c83c8e1325d6149c75241ed82fa000c08d80f120ce0d1c0f6868101ea4e3444a41ed828a04240be83a701e2419ca9081cf111e000c08d818702a20d9c0cd80ed09e206fe5a7834b1912067e1b9847483373cac63792a482fb03c4833800302360ebc13883491912045e1e0836681e313cc0358191111a0d1c44480030236061c66e87fb01e2458ca908367022e1acc2de86b50d82231493180ed0022013c0be8485091a08c49638b4f01ea384c9f783cf0e72098418b815d089105f616a844b032245bc5458a93137a296448a87dd21ea15fc1e881270272109c5a7846b08623d4c146411780060d9c8b1952101e201ac0c883470236061c3fd817d022e0b3c16d82df05aa04640cd819f141231d48b7926301d9067e08c888f10f61fec316850b04e621ec447862d0a1618c405083470ff603b48b78a93122a43d41e88375191245e4a2283a108d608941ee8270833754840c8888f111a0d1c43d8889030e12141188495092e3d4c96380f502c20f440c983cf191208cc571834d069e410c0768011033628244bc862d27c209da0cdcc75148e295c6758a1d0fba13d4132417d80d60644441888f111a0d1c43d88890006046c0c385a90b6216ec3168a0918ea295c93180ed002245bc6f187dd090a2d3c0bbc29d25d6110208bd5210212064408b80711106223c43d8cdd1006013c5308a6714d229944fa81c9033627f44dc8a8d15222a4c5068a37122a18c431691591cf205dc37686eb0a1a135426b8c050bca0ca41f34071aa42220c4478cdd06960d3c0c78071009e2a345069588822f54840c88cdd090a12341188495092e0584644834f069a223c44688891006013c5309589130a23ec4ee892b14120abc2c18a570fb903c6706810901e2322400183670502051403581911106222408d87fb022e2a346878cc7119e0ebc5a78119002206b423a845d0f5610d208bc3670502051408481911106223c43d88890ff62864327808f02fa117408b86b3226e28c4166814a82fb023c069887b028a04f4140862102120644441811b169e09c41a8848d198e0fbc0d6814b1526456448a83670322046c66e8119009e2eb416d82e1037e009c67e84d6822f286432685db141a1174359862d1376067c1f840f180060d9c140814500d60644441888f068e21ec444811b0ff60dc41a58349169e0ebc08b8a0114c204644729521027a200c078817d151a2a4c5068a19122a19342ed86050aba26ec319871506ea47da0bec119028a334c4678485105600449a387ab1f2e0af410c40f186920d3c1a58b4f075e2394a90814b05020514444925f0e2e246c359817d14322a34669848501e105f61a7834d0692220c4478cdd0c9e038c4a188ff1c3a05420a5c145111e222451a8a31143231d465b8415021904f62db85bd0b7644dc5058e42822f0d24140806b032205148ae834f069a0d9c441888f1112000c0c38cdd11f6045c22b82db023204f44729520827b04f44e6814b092e071426b414b9282038c4ee8f411fc104f663a8cb70225045e0a2887b19ba458ca90804f0b6e16f42888a0b226d013e0278a6910050436441888f11120514140810d0c9d0456462836681371e7c3d581ec80d7396c1b3402f9c0635cc13e402580e6191c292815d0e76384a007c883111e222437087c1119d001e6d9815c80070d9c08c88f1000e220c4478003169e00bc0c391632a4222cc08c83670ffe1ff43928cdd0ff60644012800f06920d341a783af00e22a345458a93141a28645258a59122a01ac1bc837b06ea02bc056802109d6134c26a8909124e247c1d8812313ba251c4c6917101c6317c3cf8fe10fba05142c3858309ea04fc0d380ed06122872035c74903ee01ac36083b109e618ca035c74903ee01aa038c371032222cc66e916f1c122f2431b88d30336005c0768833034e1b8448f89571e0206cc0578459029605f44e7400f8ff6061c3fe87ff0e920d9c8b1802f0006001c01281910c42220c4478347169e07dca9088b319121174359809b001e43eca4b80a100e22e1c8c581150c623b0c5048c7519a6234c0a286dd04d101c687d80a10ff61174359888f0c4222cc1f783af00e22a348b78cd31a3e03b4029814480e31d240fb8070802f22cc70488330279003e1e886b3169e322423581910c420d1c3a481f7030e5484459872519ba0e640218215030a005c08b83ed07de08ac0918b8700c2015c0e583bb096e11cc0ae88950e7e1414076866722de53540a28a8d001e05dc3b14117802e061409c86b3032254841d7811700b211a4370917d1a3d045e0c8952125be088426282fb022d005e0c280170436082e2348058822f0ebc1aa8353032606140ff88830e92188466e822b00ae12dc105815c8137000c5a7874906ce1fec22e846b030e1ff43ff9163005e001c0128621068e54841ce839f0136010c10a946b022e083402c84690032005c05b4215968a0ea4015420d875e0d541a98347073e0e740ff819111065484459872519ba0884173821b0326124405b82fb041713b447f813d151a28fc25041ed9ea203b209ecbc90c6e301208bc347013611ac1ce86b311061884459811708d201641738b4508e604b4a228a0918ea45bc469841d01d904b63348f6b1e85)) (q (ReplayFast.packedGroup 6 0x7c0c387fb0e6a009c0c787ab19c9009e02e87350ff600cc36786d102321eac1fe876d004e149431f863921624da40b3403383222d3c02e8c89089a123439a88b3118e33743fd88c5031e391c82187ab03fe34d43b69145131614940c48145050207f4085936919a60ebc1468a8d15162a4c1d580e101be26844d689bd122a034c6df915b084608d443c8309055a099c019407182a233740a2810b1c3a3d7c78d405d8e6a08e4062837317221b8c65589df131611d410f876901de3cb2012c3670006046c463801f030e1fec084805d19120f046558b4f038e063c01280ed20c25582012c11b004a064424681cb116653548b78451152203c451b91f480bb01c40c881cb02120d9c0c388b3118e007c001811b19ba1fec1b883e1012e2d3c05191f7022e3adc242823100ba0d942788a8d15162a4c0768011134229643958177009e02a44988383027200b4108844882ef16a40bb8f9c822f0d9c04b8b4f030e000c08d8071023206440e588b319ba1fec10c81150b6e076c725847111021b8466680110e6a1eac8b68e0e8147025c5a781870006046c1b3811906e206440e5810919ba1fec4e889cd13aa268463a8a3700ba028c10c81c723e901764638187090a08c427880ed18aa11c402e92ec81470f840e594d501da498c39a87ab1aa60e9204bc1870006046c1b3811903220f840e588b3003e1fec81e848d089a01f44e789cd29aa05144de8c7501da108c39a90610f561f443b68d1910fa14942d2827a80e3231c0c781910006007c0c388b3022e32241f085bd03960d9c310811b19ba1fec10c8097009e0b7c16a91f700e227444e789cd014626844e28a5918ea0e0483e887310f200b45e487dd106620c44ee8a2b0d861b8460d8f1311a5025e0c88c8907c21acc0e58109030e22cc463816902e223140bd92eb0a4e418432380ed00e647f482e9219012e5354242823108923fdc18b935903e905ee6448b4f207a12344e789bd03f5045e2de83670322231c08d83c1169e12340c7802501e205c40bd945481e3337407882e1009d03c60c8848d02363374012804f1f460b548c440bba2de05cc24981ce804b04240c880dd07ca2b140c9401f8006061c03580bb0246458ca9081bf0326007c01281c70322046c078848d022d03c60c8811b01e2045e08b8b4e81e3072c08d8cdd083209c40788a91152628dc48a91f500f103c68b78e0301d901e61f281cb23ee1354228804e804b000c08d801f037e064c8b1952100d6064405d81230396220c447888d10f622240c38cdd0ff632247948349069a0d3c5a783af03b601e435981c7038203b408a80f10dba1b840128498822b112c08a41c199120d241d78883037e21ec8b18f29169e000c278811a81e30f94416817329aa07045468a8b152612544a689a114b224548fb84db01e202a4491891f1206261449582af0b061f72078c11d04de0dfa03cc1871112223c03581910176048c0e591632a42007c44181bf10f63ca45a781db19120d241d7834f069a064c001811b19ba03c427880ed0432071c03c421988ae1164027407987ca072ca6a81c1092a086451889cd0e3247dc03c89f51005086663a8a47053e1e9429e8a9c81e33ca45a781a3024606440e5952109e20044666828101e2384a0edc7fb0b5216dc2de85b106ce4bac46284710dc21c6c5fa8698803f02ec091806b032206fc0c983e522c6072c441887b0006061c8338b8703b6322479480ad00e2007c2db85bd0b76243a038c2df05c247dc662837e803f54840c8834f111e21ec66e804f0d82007c03841dba2c601ac0c780030236076c1a39262841b139431641db81762e1c833812300d606440df819307ca458ca9081cb111e21ec001818719ba03b40ed94d522de0b845468a91141a28dc8fa80ab009d076e8b195210022000c08d81db044e01ac0c887fb090a12345a7836708ba32d43598139030a003c10541db8006046c05d8b87024601ac0c881bf03260f948b1952103960d1c0c387fb1f2e03b40a8803f03b6075c1b341dba9aa45bc2258a8d23560e8a0ebd52103221214246823103b62d3a0dfd163017601ac001811b0ff60d9c0df813182622d3c138834b1912089465594ef076a4c740054131aa42064409181cb0782063c64487b906920ebc0eb90430ede04c40a880ed25d6231435984711936100c0a282d92719075e0918c8907c21ee40e581870446392c462844b25d6149c830825701da2674a6a8c75090a315402e41bf80060d9c8b1952100d6064405d81230396223c1a3811b19ba1fec8338b87037e32241a5834907c202b45a783af03ae07fc111820d118a112c975837f0b5226944cf8913139e56248fb804e841b1acc92686e10906082a0ebcc8920ce048c0c881d725d6063c3dc8de883af54840eb924d0dba1b842348e13188a126439c815c83af1acc35a81d70f721dd43b785230b861cec0fbc15d024d06fe05d8b8720ce000c1b391632a4201ac0c881230396220c447887b0236061c66e87fb063208940768011037e2d3c138848d1bc656a4a778a8d15260284225800b141a245426b85a90c620b6c0f6c6c1009d06fea90845d08d643ec35994ef014208c43188a8722dd05f61e0846b073e0e74a35821481e30b6405e40bb8006046c078906702fa07b405d8367068e06fc25a88950e6a1ce439d95510792) (ReplayFast.packedGroup 6 0x1f1c3b6402589e6419a011c35f08d6117410a8435030a12da010c0030236498c003401f8232000c08d88c700962d3c0038735003e384c10e401f800e000c08d87ab0e6a061c00f80250056064c0258b4f0152419c0108611089e10cc51384671199008608d87ab0e6a064c05480210dba289c2274021832602a483381e7116601b45048a3112f2267403c8a8d15161cc44b589c50e661f4c01085bd0d82013a010c11b0f560dc40c9873520ce079c6a38699024604fc279828b0866054408b95890c5a3fb431887170ade008c010856d222d01e60f3806d133a282408d87ab03261cd483388b3119e20ac0d08151022e19dc03c40a9918e419c0f38145050207f47a1860f027a01b4504899d00f35624027ccdd06ce013c47890f9032101b64598c7512d21f34467404b8056000c08d8007004a419c0f388c7003e337402881fd043a02a402585bd03d9012e001811b000e01e4463802b004a079c028804b0006046c0038735003e1fec057876d00da498a057c8c703ce01440fe811b043a02a444081930e6a419c66e88cd09e603f42338a2704d202fc69b819103a6113420b80af009e045e08d87fb0b5214a2025c1870006046c00f802503ce001c01588c700a207f410e80a920ce1b840258339138a28cc7ae815081530dc439a82cf05b60b7c17083670232410c3d588cd04522b8c07e81ef09ba34e49a183d1090a4bec0c8404b800e000c08d804b00f31eac08c404b99ba061c370804b0322231c015802503ce0144001811b000e1fec1b387350eda498c478806d843a07f405f84fd03423c543cc834300da0f0c993404b889a13da015c119012e00aa01cccdd028a0a044f1402b800e000c08d87af0e6a00ac433879704fe410c1b3402b83221fec001811b004a001c025831919121ebc39a906703ce061c463801f00f220ac421815f208600cc3b681ff005602a412a8bfd09fa02fc01c832d079e048c2428d3b00be2d3a054c11b0f5e1cd43fd876d0a16064418c8c891166231c66e821d075e08c41468e0910ae2a341198a0d13420e04225844d04322d3c2de84911c8609b40a28551161d01e63d7873510e21db418a93a080971ebc39a884504a60ccc3cd8871062a1db2003c02520ce079c00f80030236061c3fd80ed002201e4054804b000e028c1b380f18e5622cc463818f0f7200cc03b86dd07ea05cc1998a8b14b203bc078848308d2230c02c82230566131a078c8c5024e4bac2bf84530b821f741368871053a0c8422440ef88e6057446287391b464baa03bc7b9006601ac0aa815d0e72114c3b683fd0b9e129a035c7b909320be4241846908a61694ad980590bd60cdc40d40078ff6000c08d801f004a01e4054804b030e03b4395801120ce079c45980a306ce1194462848308d20164111846102b20fd414e82b7000e121421e916f05f22a2c2bf83e2800f01ac4498007088501ae44a8773087e514417c404b8006007c012807901520044463820901da419c0f3818700ee01ac5a783af04ce1cac45988c7023633743fd819106ce0e3c5468a8b15261cc44b589bd14b22454025844b089a0b8422888c51912120c234818f044a0164263804f053a3e72025c49d1166012a03bcb4f0006046c00f802500f202a4133818701da1cac00888c70412419c0f388b319ba01ac0c88de3091a2a345458a930e6225ac4de89150096112c226961b1911012e30a8423084a0aac16a82ad1e06240c4c98a6112b201dc40184d7009607140a440a9830e03b483381e7026501e600880ed004a419c0f381871166007c001811b00f22d3c03580a3011a04cc1b28e13277e1ce416c827d02ba02a424c80e188760fd453f935c81534efc709873902ba0d9416c90ab01760e5c0548eb4811b064c46383af046208f404640bb86ca384c9df800707520fd478391a505f102a623492ea81470514140953e812f23c41b340798326061c07680111166007c03c83af093a08f4035808d875e06441ec885680f3061c00f802503ce419c46382090022000c08d808d0322378c7948079152201742db85bd146e0fbc0918b871bf5023646382091e520fac02e40798326231c104811b19ba3ca402e83eb07de06440918de3091a2a4c48a807880bb03b41ae872b11660234546817300ba0a02046c35d046e0176622802e804b00941b340338e7638da013c7390a4a1db2012ce5b0006061c463801f004a009c07682090022064405d8a93122a2a4451b8a8b14b227144de8a8d149628644d6872b02460d9c08d87fb00660e9c0e7805d169e0d940a8808d118a4bac2938f63028a14fc7658a1d03264d4411982dc811b054423892d1028a1a0470980f5271901761b381911166046c3fd848d00ba1acc6558e4b08e23224197844d00a2108c111829d0232230c263405d832212341b3811b116633743fd88c50896109421182ab05aa054402e866902163fe44c580bf188a02e202ec05d0b6e1804027817116b901762d68c4d0b7a013a019c191023622cc4638cdd075e08c40198b4f1c7a064c11c8c89051a39448ad82bf1f02113412190f51f52023412084d308461f54027807702a216dc4c9853d12561bac2f44033918e08c41d7872b06ce064408d88b319ba1fec1e08c89051a063c7c090f50e52013c0c985a91f3a4bac14e88c509be392a013c02502460d9c001811b118e)))) (q (q (q (ReplayFast.packedGroup 6 0x4744a90406f820a061c45983af0322124c087826300de1acc2388e4b1a3e1b8454589c5065e022c0a28aa10c2e3fac091869b04e2031409c8392811701bc23886e10d660ebc0c88d1f151627141978a8d147e043c00381870236022c9b893770a16064c75387a702a1022e1d7819100de11c468f8a91146e1b84359851e80df06441d7806f028a2a84091810f011621a443081450236054407580c50c8e454427e8ace8117061c4598191075e01bc0a28d0f151626f45468a19135a0a04249822d118e043c08d8cdd002a1174ab088c504e22d3c2d4844b219205440858e63084603ac70e81df054e3c6c0dc406f80de0644087801526f20ebc249822d030e044456f8d1f22de09ec24c80ed20e219847e7808b0c8d01be1d78191092608b40c386dd15be231c087811b002a04440a284a900de2a8409180c50c8e05447e780eb024e06d400e811f10d21d8465c411f88ba0baa088ca93122a2a3451f8007030e046c9bc81230396135422588c512de150466182c3018e0684323815101da004428587a1076e3a9a087ccab07f613441e080c7194a5584462852714210416463818e80af205c655956107f61344462805500ae0e6c7704031907a4b5200cc48d152d00561158191026e0d741e8801501a60064164810105e600c4023d1e9079500c600c80c50456040416482f31c96262c0a2847d00160b1c0848191026e0054069835d074e0dc4133821707ce191c4da85211282020c85580e3032a058c8b1825280330644115835d07a2048c1f2819304ae00640058059018e0e7a00cc3d10456048c1ae8031073e11ac5a79163003100c602a80310246011c6618065a2c6063a023c22b03220f9465f8192806308ac0c8812307ca064c12b8e4b026e0054069835d07a2011c018863d1a360f52023c46b06da0f44115819102460f940c98137002a034c995825706ba387c06983c9220e011c08f829a806308ac0c8812307ca064c12b8e4b07a211ac09b801501a64cac076810f02220d7401883cb04a209340328cc10a0a141c0c383610baa17fc8159521262608ba018cdff045500660c883e5032608ac09b811b2a421234018814500320412018d52102a208ac0c88137002a034c1f28193265603b4088803104a504de0cf812307ca064cad482252c362af40638edf001500568b1811b032208ac1ae83d1002a051400c8895020a064c1ad80bd07ca03d4091410588e208ac1ae83d126ee011c09b846b0016060432381051f9e148407d84a7079609441fa418186ba0db41b0818108da019209bc22b06ba0f441cf88c5018e010e661818e803308ac0a8819106ba0f4409b80c7018a048c02383e50326095c72581b708d61c0c566839d068a076c84080430031095e23d959c836f0644a908b4f091a08ac09b80c502460f940c980c706ba0f440db839d068a076c0ff8187000e1b8412c80fd03aa0f1c4f084c3085a0c4c1bb8299041203b420980110f3e2a341db95ec83ab08cc12b81d484b30d7499583cb01da08cc12bc7a11be106de0c8822b026e031409183e5032654841ae83d100160db40db86e10302019412b932b079603b411987a11be233040c34257832654841ae80fd04ae0f1c98f823303aa00743d08df10712061a12bc3c52932130a0c0c24d030248020dbc35d0c7a14841ea8395049a06061e58291036e0c4c261413786ba0f44a25839f05e611ac005847d1c96262c3218647024614841f28193020a0e5407d8f7902c642aa00ad521032208ac1e8864b04a6042c325835d002a2a5c242848d169e11ac1638dc723260e7c1ce90b70302482409b932b068a0042129c64b03220f4412980c502460f940c980c508e2051c1178fcf06c2049cabc885508b9094e238864b2a42054408d822b06ba0f441cf84c10c8e11ac0058fcf0ba2049c25381b5031e40dc037930705d603aa115c3d101ba08ac062823926ee094c085817f1c96191c7e78191075e05145a78259090e458ca908257152e4e5c093425981a6095c706417f88f605fa12bc3d101ba094c5a788b7118e0f4406e825304724ddc062822b0322046c1d78281028a05446868a8b137a2d3c12b908f02fe224c85f8e4b0c8e23140c7886910c213f4403879501d5095e225800b1cc61b3c09c86470a4242fc1d082172155094e2358fe284730f640c8422b81ba32c411c83d881670a5c059422980b2392c321818d1189087e66e892f04ca3b6c4f38ff10f061e942a340d791721f2c0038cdd0fae035c3ec40a9891a22cc46c80a915160a9c52c8ebc84333f3c32342158d86242451642118f724e0a0fac72103861fca0f6c7db0fb220c42c441dba17e4bd403241cf82aa070476b815c838310e43a187f0837f1d046f740978232025c146418991261d0c0ae8446830b4b8c093415f8e7a212c0af417782ee1fc20bdc7f1066a05de21b805882e31c8c076416787ea129a0afc4630fe1056639a8d18827f10dc253413d82aa049a099d2eb0885045e30884a6815f057424c40a98c2222cc24688d91516271419c84ee813f0fbca0f409b8e6a1eac46640798f72026c0c9406d82361ee4019876f11261ce4855404f9b5a0642015c28102a20514085809e804336e4a7e8f6c8007000c193401f997621c413f8ae2800f3834001c0210006001c00f8c89023600ac3fd835d217e0464025c7350f56) (ReplayFast.packedGroup 6 0xac3708263030e001c08d8015191205440c8800d0506071c09183e1039604640398e13007e2a345488a93147e253451b89151ebe1c6438e90050d66015c08e80a10c8e142c3b08757022a083c75b849501cd00fe70983650dc2061c00388b518aa03b439f8741006203ec9b284b900860fdc01f40738322072c1f086e119ba22d410e83af0462347c1a483ab01b231845468a911526115c4d089ad146e2454802817909b23a3c495403f824632240c881a303260f2c3d3803f26ce08cc52289832721010e46988cf090a0b941e483f7034500c6709848f0e7e12c425980fb265a199a015d521001a0054238801908ce0fd4018843b0dba0a0c66e819102a2322408d81d9000e061c131802b151a2a4451f894d146e010c0e380730245010e00a8c8908e2262c7b180c30a16010c3ab844b25d6083c2d4809280e718841f081cb0e3a015c08e80a11c16191c01a850b041e1d5a02bc5730ade3a9a015c1871166233c4698011090a00ac118403188e20b040c78031100e10dc97640358e323f9410a402b8596384a00cc0c70932129c34080c4801b548400c800d031e07f400a8283116a00ac40381911912051408d8b4f05020d2c226848d198e3fac5458de103e900ae00c800d002a041200cc02b00325482015c471001a063c0fe80150506201c4628e4701ee11fc71882e905e60344323864106c2051c21c8129025602e43a28c1f10c60a6c0f9401988e200340c781fd002a28e402b814703220544644814502362d3c140844d091a331c0758a8b037226f466181fb018604e403f400d831e003400c95211c960aec19d8471002a0a0c45a819102a232240a2811b050207d430b891d075e0d946148ea105ea03b200cd521001a059436786d108e21acc08581fd002a0a0c45a819102a232240a2811b04c60a0430b80eb123a0ebc1b28e130e7e46a404180190c8a051c0849551215604e434d8a25138a28644b58a3315161bd4374810c80330404091801903961214980401980e647f4771400d831e042c0fe80150506006440388c508964bac237809503220544a908c89028a046c14088b50c2e043c05086470a163f3c32e80ed25a2342400687230a8a00d40158a17092e12540f0808106f650e2087c1450c2e22d41408015191205440c8810b01fe0e9c1b28c2901da4b4468487230a8a00d40158a17092e12540f08081133e074c6c840ff832203fc1d78d8f1339025621b812700b7073c0ad883c8033063c00a828303220544a908c89028a046c0c38263050203ac45980190952185c48e83af06ca384c39f874100b6190c32381471f9e46a43b095510b922314855843102ae210c088405b9c261d0439f8365030e22cc08089f91eee02540918cc3022a3cfc24283cf04ba3fda00cd521028a054408d80eb0502098c0c380151912063c00381fd0506043c6618043022a4bac2d4805b03c6048c10781990c86191c2858fcf00de4ba43ab84a70352056c0ae914b147640dc6bb801882230d9470987410db655441e7825d0f220bfa00ccc75272e08d408893cd00322212088c7b3049e1e6a087c15500de191c32080c3028d041614181912a4232240a28b4f04c60d2c1914101829e384a07bc18d0306191c7e7812681a33f3c8d487f6818f3fbc25340c580e60862045c18d030601fe037864680af015c321406f824e3e3424c404380862312032c04308b9015e1b0830f0c81011e1d1821b0746088413c4019916654ca00ac0150322019400c8057089611ac46180471182458c5a79521091a22dc037814519a62a4c48a8fa302460b240628b4f116e334c5468a3f02a2046c6d8864701da142c7e787a11a1221e4590406faa420d749bc8cc11b622c14323812304123f3c7d1827b2acd015e03280190322005408c81510202048c4728807038e548446281cb0d6611c472588b50dc256746d887190326082451a8a31007e253463a811d1836234c0508b4f090a4b7a00cc119003206440328e4b08f6040409181cb2b3a064c6558263023611c4359800706ba005447295210dc2048c0a881c7007e1e9c38c8a35146628fc4a689c5023a0cbc0508dce808f002c23588210a4e10a400dca110c8d0066032801b0592031416383ef0202067c4c582f3001605140a8810b0232046c5a7806506ba0644472881d2a4203ac175801901a64cac023401b8232061c47295211166064409181cb19ba00540a881c70036112c235800b169e16a440e848d1f4653544e789cd13aa03b44de8c75146e4184802811b03721b8427f8c1b10fa220c0fc88330846050c49582a7123d006e02b806506ba231440f8cc3018e0b0c1d1839f003644ea032c06500de1f2c08783af032200544728807043a5484118808b018a01fc35984711c961b4446180d1116a347c37082cf03262a345458a91135a28644de89c5146e4b9c07b8271169e08ec39e883b25621fc414e842b1f9e4dc403840f786be0aec1c98c7f027203dc96a407f818a0ebc22e88c5131609c45a7844b028a0a0445b909500fe2a345458a911526037c4d68a19137a28dc48a83ad1cc6108c26a84d303be07241688071032d022e47282312a4201bc40383af0322005409181cb01161acc2388d1f0dc22a4451b816c81170ebc22e9561118a09c45a7844b116e3e8c4e789cd137a31d42128d1f027210dc093406f80de)) (q (ReplayFast.packedGroup 6 0x1cac24688b3000e3374054926b11b21af41ab83591516296406b402d947a31f44ec957b0ead009e4cf862313b100863fd8cc30e9e05a41d8401f88d6586a00dc4d923e61352006c001090a08c41af800c8033464c99780612412523200ac6110a36413a009cc1302ed00360b0806080034744a90801519120644000801f101a1cdc0c7800d169e0d2c22688b7091a004c37080190412306c54589bd08460a743fb87f31572218c013876d0a4e12ba00cc737101a5484644819100c620ec82187ab05ee1fc40ff9019007d004e00a8c89032200345a7844d0696000400f818f0e6e2034a90847100262a2410480ed1c8e006c29280190042216c0c980ed0322123445b823b011a26ac41589bd00e9008639b880d0f720ff47eb803302a6381424c9019261e0fd200cd521169e123445b8c89089a1cdc4068151028a042c29f807d19a634244438123151a2a2c43c80d3134226f479481fb0f720ff409c8fd70066030c0ff90ab1c3202fc04b400d8002007c0c78737101a548400a8c8903220064076800d1c260ebc1a4812f03261ee47eb876d0446149c7258fb0803f548400a8c890322001c0c388b300422d3c1a5848d003e082407680111bc61cac1db8e510b962a344b581390afe1a5c2388126803f00845a79521002a32240c880010e6a00b401b801f07a2025c1ef84bd0325007e3708735091a32240c38007007a046483090430f5607fc68c80c9007e0edc415801f250d00fe246844d06960e0497d899d064a31d47668870807b205c08c40378002004c0c7402daa4206440108b4f091a0054644844d0696061c459800103fa05141408cd300fa2a345458a91024628644de8a3703f6108c09c82a7055a01c4238806f0c8e030cad54021aa42061c459800702a2005464481910002063c40b8019041203b4008872b006e00f462a8a8d1516292c52c87d70afe00fc3dc802d004e025c1f08021024500fe076872b002a32240c8800103261e94a20877b075e14cc1b28db91e4e31140d1827c805b5484000818f00320044003818701da1cac4598151102e00f462a8a8b14b21f5c0168a91146e1b8401b8209002a32240c887b9004e00cc041803f0042048c0e3813103961c643498f32807f00b4a908c551526245454689ad1342064466e8231075e456c7c08349048243dc265403d800203b40088037030e0054644819108e203c4462819325d611bc3d285272882191c7b183af20ba068c05e8e12806f061c39588b3000e05141408f2b03362a345458617149629642388cf71d961f5c3cf81930afe009c01981f680630d341ff401980021eac40b802719a1004e3d58817004e410c830873508e223148a282f30116060c1148ced107612648a58fd10f3500068b18000801b11c40c78807118a02549754001aa42004c0068015050600640c881511912046c5a7800107a2025c1ef83e10326048c17e868117fe03d47b5820901da14cc2fb84b918361e8439181bb151a38541e64001802a32245a7834b032211340a8864b0c4200f40008669038e2ffc07a8f6b0bee12e40d781bb269a02841c1899d18ea306c104828f1a7202e2000c621002a192c01e8b4f19120644000820900622a3454989a1122a29d481e842e806b0bf40914031802a06445a786210c9600f4000820910fe1b842468c8910fa20ac0188007030e00fc6a081d50f3e064c1bb8cd7037e1e6c17e80bf01f6154c09183cf009206ec25c4031969e00d401b873d0326097485e80311b72048a01fc87f0dc206445a7848d0696113466e8007030e35040c982fd024607e40e5903d028627444ea89dd147e268451b8d6b02f100061d386e1091a32241a588b50c423bf41528c1b1e52048c5468a9115261a045ff82fd1342292c51b89150a6603b487b8f5f1f521e84391820300020c2a01ec6e103222d3c2468c89089a22d410e8401075e03fc1528a8d15162a4c1d589ad09fe245404280b31f5200f201ac255006d00c68198adb11290066009800d002a0a0c310847100321b7401881c7024633740c88c8902362d3c1f081cb089a40f44e889d5134228dc6a68e19041e00d201bc73d06ee4da2018c47113163d8c7e783608027004ca90402b9c261d0401840138056003400a8283006e046c01f80131c262f9c3a180208027003400a8283005600dc08d803f0d02042464481510322063c4038097075e08c468f8349019e2a2c11980430b524bac11488c5057607d406884bb1396004c3d080ec8027004c6da819303fe131a021c097032232241d78d1f152624547c08349151a268487b8cdd116a18840f5891f0e42070c7928335094602d4041403f8dc2005464481510322063c40388b50c96071c09183e100e6072c1b28e1317ce14bc39087430e8a082407680830f42080c01f8a8d15222a4c51f8a4b146e24547af87190e3a1acc2ff81151d6e136c2428495064a0f3c1e480e70466068c143820f233500fe1b283a703961b8440388b5002a0c3446988cf07ae24bc242882b128a102c1e783c901d24bac46181a3050e0a1443885ff0b921c743238a3501421b9201bc02b001a0054141862102a2046c003818704c600fc08486810086384c7b68bff01ea17dc28284b9006e29fc36d40439912064445a8097075e08c468f8349151a2a3c54989a1122a43dc0f585170b02180c35b85be807f) (ReplayFast.packedGroup 6 0x3b4104811b04c6061c0c780010006419c0c881e7002e192c0108c8900520e9c0158123005a1b7421d81731e662a341a38a3f020e34c40c9402d81ea199c2998e2102a100ae4598cdd015a011c0158173151a2a2c506894d134200b45a48034808f02b44ec8969129628ec504899d1a6218cc01ac519008900ae37686eb0dba0f840e588b3069a00d424a916f0b965354546857f08b2283401584a6806b0d341a7892f04ca251428980e9005a252c9244029aa4222cc1d78d270079008600081e72a42419c0c78003030e098c08d8005041203b40088017116600a40068a8d151628344b58a590fae15fc010812307de0c742748166804354840c388b3031e00040018263000a004410481e720ce046c0768017001a2a2c52c87d70afe2a344b58ebd03ca0a745068eff147e00a40c88cdd039602ac01584a70dba10ec3ad85d9006a2d3c1ac82a7060a12943d08020806b11ac1b1402b8d66120c234862d0c62016416780a4801b54840c88de31c1200345a74029aa4222cc08d8191031e00040f383af007a47945468a8b032625ac52c834704e23af42358089053a111c0aa946b00ca011c1054017916633740a28281014621247958545011e2a345458a0d1432296477f8aab1d7a1f5c2a181e505dd0016000906709e6098c0c3818f0002000c833819103ce0014440860f028a00a400b8035169e07a40154035991254842468f2900be00d200bcc8920ce223c44095210236064466e81e70462025c00b8adf151a2a445498a3f141a268451b8915009243dc0a882451eba1d5c48f82071e05005e1d7823120ce183c0a28615111e220408d95210322079c36e86eb0dda014c0848245002e081c3ab8a3b18ea30542bb803c802f185430786131102337478282651286005c0728a8d135a0cfa029d06700ce09a44a480d3182a0afa014c00120ce0014307814511021ddc08d8263030e063c00195210322079c029802923462d3c118807300322a345488a93147e25344d68a37122a01f40a8824505123a9c3ab81930f3e07fc20280750e7e15440d0913510860fd4079866680fb0ebc44788810322337409180dd0396013c1d68fa309b21c747f286270c4a3a2c08e8ea714a609ac02b87a880e70ebc118800120ce183c0a291a3111e2204a9088b30236064466e818f03ce1b7403989ab151600f400b882b1e0a0ab497381930f66068485f80a704d2101405b824500ea511c0ff844b0eae300421140738dba0004833860f028a468c08d818f03ce28f452c807302a209141448ea70eae064c3cf81ff080a01d42a881a11812199a03ad0bf016e0e82039d5210dda1bac36e82310002419c307814523462204459811b0322063c13480d3014e41c485f82f9028215fc8aa40058236098c0c3818f0002000c83395210322001411681fd00523224039894b139e01d417e821302a2064c6a08b4e80eb32240c8812300ce40f421d83f5169e29fc165823e80e7046c83381e7147a31f40548123015a091c31940298236419c039807d06ba468c44a843b08ce1cfc0b58c2701f6048c645819302a2091409282890f4e198c521853313e240ba002c0290236098c0c3818f0002000c83395210322079c0028075191202cc0428a8b198e2b7c5a7848501a90216459811b20ce079c123802c80eb063c0008003030e098c01480052a4222cc08d9067032233740f3801900a6468c5468a8b151e2a445498b4f147e28344b58a59146e245477f834704e2456444a807300fa02a439f83f5070e048c07d82fb0796322c1e881931f462584144841b1af220c43ec40058eee5484459811b0002419c0c8818f03ce05140498c890166247405a8a17151610547f08aab119e331c56f830d0a6620ac4188b4f090a249417b8b8906ca01d44a381930212038c0028085190902d60a2819122ba22cc48e8cdd147a31f44cf8a5913b241d40168eff069e144c28c8c17076200c4004890711f623fc3a889f714aa25dc3d481ed03a60cac1508eab049218ac056851d029609d47978cb712f1024e0a295211166046c00090670322079c00c8a8d147e28644b58fe101a602d49958092816b0004833818f075e09c433781230112024a014c11b030e063c000800320ce54840c886dd050200a411688cb00e600ac6448b4f00be11e409189a3186602a2014c2810dba046c13181870002419ca908191031e079c0148c89016600ac5a7848d06fa267423c40b399125484459819104620ebc04b834913b225a44e78a8b1412267487b8eff036500a614086dd2a42061c459811b04c60004833819119ba063c0f3802900e6014c545823104e22d3c00b896912d628244df8eff02763a2c153842281530bf4049c1510512064a00cc8b31a1a0ebc6638adf169e121400c4029850254840c388b303ce00a4029821d04e22762045c31d07e902261af846b080a511c982839d018211a473a40838e2e02242c28605016224fc5034081938a18c40ce905e80ff23ecb0a863280fb0d74039889505960fd203acfe11556034c29983c91712068a00cc36508d60062039d1a306ba0e4444a4053a346014c2358cc302aa4202038c469027d018e83386b503ce3d0c0a2860f249a02640028519007501865468a0d03a10126a669588808720343f987f114d651447ed403d843a08c47044037841e3d22003c611030e))) (q (q (ReplayFast.packedGroup 6 0x9cc011850b169e18b42468a0918ea245c4cd8c1b10fa0ce46a18883106620c403d40178c221ad4a9086e1030e22cc0c88cdd043a08c41d78adf11fa2a345458a910a1628344e28a5916ce28dc139863120be0ce434c857901da004404381350b0a161c39587d911fe0a84602400d830e5484459818f0002000c833819119ba00143a481e7001a005c5a7848d003232241a5844d003e08240768f2922de028c5468a8b152201044d08731137a28dc36e8151084645647ae82ad0299007ea90802b03fa05147949069080d0066a908b4f091a061c459906719ba079c0148e03041203b4008872b22de2a345458a911526296451b89150fb20ab4153801922b2007c4478f0300ba247c1f786bf1b5a048a00fc019141a380c076848d20ce079c4b583590836007c1df802d07ea4fbc18e8301005d007e35f85b880331b740168280802f00340c395211166063c000800320ce3374002874903ce005c64484f1041203b400880350e56051414080a31e56183c5468a8b033615145068a1914b219343eb854318ba00c472189f70d7e162200bc00d06ca061c0c780010006419ca908191000a205c3a481e7003e1174359848308d2027c02c812302fa089c27890fb07e6075c10480ed002200d40508a7f0e56172c0a28281081e175c62e84e6801b061ca9088b30322063c00288170e9200040f3821d04620ebc01e8a8d151626844d689bd001a2d3c13880171912025c794844d286e357c1c083830272034c0ff80a100d9005e10e81872a4222cc0009067007a2a340f3800d04e21cc45a78005031e0ebc52580791526245450c89ad141a2a2c118819119ba205c1b88017032608e411d92e71ace09cc023850b028a0a040ba8d0b0c1e037c03f4017830e22cc1338319044a33e407680110e42224c4ec8021067a4842006c005031e061c1d79521007a2a345258079135a26845068a8b04620874459800120ce064440b81e70096322404b836f06920afc0698017032608f40769043008a07fc4ec8dbf171e0e143078115024602840a28483001a425c11a40178692061c45988170e9200cc00b802501de00e400c8f68809700140c78187075e548401e8a8d149601e45488a370002419c0c8881706be117402586b3024605f46d681b10dba005a01ec3af030e54844598191000a063c01e8d0f1a1a00440a286dd0019015e4e288b90c221a64029858700622562029c61118fa0202025c81708ba120c2348059044e0cf487d400d902e1eac139926302b2388c00640478f56062a022c88b102e410c13981ff0a1641f481f862c8053205cb0d95a90422230c0144041831e001440b87b90082224c05f876d0a46114c1fe8483094d01060c78005102e01ac3dc802b006a4fbc44a873905b23c1c176815309160bc443883371c62016423488c4806b4fbc1b28e130e720b640ae803501c202ba01ac8c3017500b66ff82d9035a09a2015d263013602fc23380fd194500a61878360804b205c03b87b900660fd40778019118a0ea4241846911260ff200cc44b118636fc0378f5a802f205c03b400da08607bc39a8817094e0be42418469013a0ff402540058002419c279800120ce001435a86112a421b840c3811b04c6063c001819103ce003400c801703fa006c644924d0356048a00dd5210dc2000400d812302d60bf470982e28037419c35a86110322079c123820c80331ad430886e1030e22cc66e80ed002231547998a2f001e2a345458a9100d202445068a59146e3bfc31683411d7a15e438b8513094a07941508264802f00040f39067023600341d386b50c22548437088b3032233743bb8017191249340918201028a0264555810300322a345458a0d20ee27141988a6c80331b844598bc9119e0c344188062802f000483386b50c22548437088b3023606440f3837100322a345458a9100d228344b589c5146e3bfc19886310d32013c041400d8d6a1844a9086e11166064466e821d04620ebc56f878d151a2a2c5488a0d0082271451b863112b2417c2bc819c800b00040129521000a004407682090236098c0c3818f0002000c833819103ce005c44786130c1e1854051801b074e00346448029024600b436e8173151a2a4451f8a3722b2107c7a3402999ba072c1f080ad005600a40b9875b151a2a2c51f8a0d129a26845a4811d00ae0112014c6eb0dda00a2015c3e1039622cc24a840922de53545468459147e03343d08f46805302b41f0892504ca251c0d280e9104d00360c780010006061c131811b000a082407695210022005c00d906703ce223c051800d063a0fd4016400daa42061c459818f0002000c131800500220824076906703ce005c44780a3001a2a2c52c87d70afe3af45488a37151a292c51f83710236006c30a86130322048c0e5802922b2013c7f28a630c4a1d5c0ee82d31e8900a630a860f0c260044076811b04c61b7437586ed022e230c45f81f10326528c10f401b8002419c30a860f111e5484459819119ba063c0f38231075e00f404691e5151a2a2c5488a93147e26b452c8a37122a3af401081090052322404b82bf22b6090c1208f051286265407281c5003500a630a8cdd06e202245a782a7055a3d147828c650eae280c3d0851b0c4a138c1d84021875e223c0c88cdd024603740e588570486006c1208f051329005ea9080050022) (ReplayFast.packedGroup 6 0x30cc51983d7061a3eec38c8f5f1072069c39187a1041e319a007cc7d0c2218b428990751f06014a006c365019604ca005c7371c7e1ee402140098002419c279800706ba000c67a8005000e046c0048209003607f2004c0050002419c3089521116a1ad4370819106e2000c3e581e700122d3c60d8c4d151a2a2c5488069141a271451b86310c5a3bfc82f8699009e144c04385d90b1602c449f89fa8013001400090670c221ad4a9086e1000e0d740f3846b024228245188631009e028484d8122800f000c0038737000a063c403800103ce0644a909067075e1b8435a8d1f116a184454589c50d3215fc677876d0a16404c0a84007800a00040c8952120ce046c1d780611a3d0016001818f000a001c67a80170e6e201c05f81c1087238144318fd6800f000c002818f0002079c10e800d000e3224a908b4f00a21ee47d240078e6e201c1c58cef086e5144ab08f9b0021001600187cb031e00040f38cdd03225484833811b000a005c5a7848d000e3224005800903a6064c6bd820901da0b5c3918a8d152228fc51b8151048a19dc7ae87a122b21d5401b874e8013005c5a7844d0696548424688b70f96002410480ed05ae1c8c5468a8b1526009c50689a112d626f448a804921ee0e0430a824a801300240a8400baa4206440c78003000a005c5a7848d0002419c0038c8900be048c1a588b70236079c36e82810dd61bb407a812d0cce0544122800b03a6064c6bd820901da469439187a1094e0be435981391ad23944a1b86130c2a20dc4df8265147e37b2005c151002e2d3c226834b2a42123445b8009041203b48d287a1094e0be435981391ad23944a1b86130c2a20dc4df8265040e45c2004c017169e0d2c6bd801d1aba064a003c18f0006001400b8b4f074e046ca908191100e00041ae8db1041203b4391800707a2002c00780550b5211a421b800900e2049c44a83f524ae12ac78e4009891a0b5c5488a37151a03b445b906719ba079c7a18145046e183c2038d090a8a0d641ab85430012281c302891b0e3a072c009400b86ba0a04014800b2ac2225469984830e860164ace827c800f046c0c78003000a36c40768723041254840c88017169e12341d388070002001c16b8a93122a003c23488c508963e8c27581230042022c009c2d7151a286407688b720ce33740f38f43028a08dc30784070c9e0d641ab80f8801f54840c78003000a36c41048017169e064424682d7152228dc5468a1906ba00048338807001655843598483009e0164091959d040a0fbc05e839d1f8a10e470240079b620d7440386dd050200a40059561112a34cc241874301f60164330959d07ba0492002c11b0002419ca908191031e000c40387cb03ce087411883af000a322404b8349000e00345a788b7089a0b5c1518a8d15162a4c14e89a1137a24540fa8dbf1f4243dc73191012bd100360c78003100e0064001818f100e016c97587c5001a003c65e82c103125002007d2eb088a0aec00888c4800f0ebc0028c890692025c118821d02360004833952103223374001818f03ce1b7437586ed0052001c0768723001a2d3c45b8295089a008c4df89d1151a108c2698de3060e0b4418183d2801b201c02d92eb00260be415d84391c01001e10e818f0006201c00081e710761cf400687f30fe22d3c80c8f290f6644d40df8871066e0b12002c3af04620874a90818f0006201c0028007169e22dc00783d1047203740128469086e2314225802911a6061454540298dba01c2012c807001655842418059066e05fc1109423073a131c05b8893247610e46778292801f000483384f32a42063c0018007169e22dc08d800501da1c8c13883af046208740009067032233743e581e7001e234c3c68a8d15162a4454986130c2a26b44de8a37122a200479a824322b209044818959131205bc80a84210561003ea90818f0006001c5a788b702360014076872304e20dc41d78231043a0004833819119ba201c3e581e70dba1bac37680712ac21acc2418059059e008c4df89d1146a2a340078025106e378a012c8b70e4624ac602893712ae261c48f851b2be2185478f814906d610ac4d5905b147a31f43ab86292aee47d2011c9ad12d63c7c400402188d2201c0389560803b35ec6d88f28802f201c02d8017003311a404a401786d20d949758443088e12cc15d801d00b2118c241813c802701c424c801189060162007c1c908a21352006c003031e201c41d873d0fe210dc0e0805b225a128c0bd826d25d6110c65e8483015d001e403805b08d611745a2848308d2555a002c18f0006201c41d873d02be42bc0e087f3086e42fc00595610906122423b801302f60ae417382b5097e0e8c00e80b71d86036c0de40038002419c2798187031e000400190672a42064466e8005102e079c00686e10d6a184400b800f1912006410480ed002231540038f3315162a4402b801f946e15e200cc00120ce003435a86112a421b840c8818f000a000c0f38817002e003c644924d02460e9c0c388b320861eac13981ff0a1618b45048c7d133628cc34c87170b0a17fc01d814505fa064c0e9803f09e22d3a007d0670c221ad4a9086e1030e22cc0f3835d0032082407680110e5631540038f33001e2a2c5a7813914b211ac60787d88033419c30886b50dc2061c4598cdd102e079c82187ab0e6a)) (q (ReplayFast.packedGroup 3 0x240c8906709e6419c35a9521116a1b840f3800f023600340058209208635ec5358ae8801722d43708c1b00162d3a006c7370c22201c5468a8b141a271431686990a1615fc3b687b90399002e39b8807119e234c415848500160032007cc892a421b8430886b5249a048c007887f041206ac0fe400f8c22548445a8c8919ba1f2c008800f169e3ca460d834b1af62a2c0b889d8801f1ad445a86e108320d940098a8b1522007c007401388321ad430888b50dc20f5c18688d3001e273c5198fbb0e321c5c08984cf053e013400a8a0902421334256400f98fa3fb400740118d6a184445a86e1066228245078c7d18ea) (ReplayFast.packedGroup 0 0xd9c72d91630002063c0018005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223028 : (runProg 6 (evenMask 217) (s2223028,get4 s2223028 0) p2223028).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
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
  intro h48 h56 h60 h62 h100 h105 h122 h123 h125 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2223028 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z2777 u56 56) u62 62),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z846,Z3689,Z846,Z846⟩,Z1413,(R u48 Z2016 48)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u57 Z2921 57),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z979,Z3866,Z979,Z979⟩,Z1531,Z2253⟩,⟨⟨Z522,Z3320,Z522,Z522⟩,⟨(R u7 Z1118 7),(R Z4030 u62 62),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1676 65),Z2424⟩,⟨⟨(R u70 Z664 70),Z3514,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1291,(R Z4099 u60 60),Z1291,Z1291⟩,Z1860,Z2619⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2796,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z3733,Z882,Z882⟩,Z1449,Z2117⟩,⟨⟨Z421,(R u57 Z3012 57),Z421,Z421⟩,⟨Z1008,Z3927,Z1008,Z1008⟩,Z1550,Z2304⟩,⟨⟨Z557,Z3373,Z557,Z557⟩,⟨(R u71 Z1156 71),Z4047,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1724,Z2488⟩,⟨⟨(R u7 Z703 7),Z3566,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R Z1319 u122 122),Z4117,(R Z1319 u122 122),(R Z1319 u122 122)⟩,Z1895,Z2650⟩⟩,⟨⟨⟨Z162,Z2837,Z162,Z162⟩,⟨Z913,Z3780,Z913,Z913⟩,(R Z1476 u125 125),(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z459,(R u128 Z3199 128),Z459,Z459⟩,⟨Z1045,Z3969,Z1045,Z1045⟩,Z1583,(R u48 Z2342 48)⟩,⟨⟨Z590,Z3422,Z590,Z590⟩,⟨Z1213,Z4064,Z1213,Z1213⟩,Z1757,(R u121 Z2529 121)⟩,⟨⟨Z745,Z3594,Z745,Z745⟩,⟨Z1360,Z4135,Z1360,Z1360⟩,(R u70 Z1935 70),Z2695⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u128 Z2887 128),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z947,Z3810,Z947,Z947⟩,Z1509,(R (R Z2219 u105 105) u123 123)⟩,⟨⟨Z493,(R (R Z3263 u123 123) u125 125),Z493,Z493⟩,⟨(R u6 Z1077 6),(R Z4012 u62 62),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u128 Z1622 128),(R u48 Z2385 48)⟩,⟨⟨(R Z628 u69 69),Z3458,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u121 Z1251 121),Z4081,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1802,Z2573⟩,⟨⟨(R u1 Z806 1),Z3635,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1387,(R Z4158 u56 56),Z1387,Z1387⟩,(R u7 Z1971 7),Z2730⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2782,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z856,Z3707,Z856,Z856⟩,Z1417,(R (R Z2059 u100 100) u112 112)⟩,⟨⟨(R u1 Z376 1),(R u57 Z2925 57),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z987,Z3881,Z987,Z987⟩,Z1536,(R (R Z2271 u100 100) u112 112)⟩,⟨⟨Z527,Z3327,Z527,Z527⟩,⟨(R u7 Z1127 7),Z4034,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R Z1687 u105 105),(R Z2431 u112 112)⟩,⟨⟨(R u70 Z673 70),Z3521,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1295,(R Z4103 u100 100),Z1295,Z1295⟩,(R Z1874 u5 5),Z2626⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2805,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z3741,Z892,Z892⟩,Z1453,Z2126⟩,⟨⟨Z433,(R u128 Z3095 128),Z433,Z433⟩,⟨Z1017,(R Z3933 u60 60),Z1017,Z1017⟩,Z1563,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z568,Z3380,Z568,Z568⟩,⟨Z1168,(R Z4051 u100 100),Z1168,Z1168⟩,(R Z1741 u100 100),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z714 71),Z3572,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1330,(R Z4121 u62 62),Z1330,Z1330⟩,Z1905,(R (R Z2672 u56 56) u60 60)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z2843,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z924,Z3786,Z924,Z924⟩,(R Z1480 u125 125),(R Z2169 u122 122)⟩,⟨⟨Z468,Z3228,Z468,Z468⟩,⟨(R Z1054 u69 69),(R Z3974 u60 60),(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1587,Z2362⟩,⟨⟨(R Z602 u5 5),Z3432,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1220 57),Z4068,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1769,Z2541⟩,⟨⟨(R u48 Z755 48),Z3602,(R u48 Z755 48),(R u48 Z755 48)⟩,⟨(R Z1371 u123 123),Z4139,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u70 Z1944 70),(R Z2699 u100 100)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u128 Z2896 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z952,Z3817,Z952,Z952⟩,Z1513,Z2223⟩,⟨⟨Z500,(R u128 Z3295 128),Z500,Z500⟩,⟨(R u70 Z1091 70),Z4017,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u128 Z1629 128),(R u48 Z2389 48)⟩,⟨⟨Z633,Z3481,Z633,Z633⟩,⟨(R u121 Z1258 121),(R Z4086 u56 56),(R u121 Z1258 121),(R u121 Z1258 121)⟩,Z1806,Z2583⟩,⟨⟨Z814,Z3651,Z814,Z814⟩,⟨(R Z1400 u60 60),(R (R Z4162 u56 56) u60 60),(R Z1400 u60 60),(R Z1400 u60 60)⟩,Z1979,Z2738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2786,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z866,Z3713,Z866,Z866⟩,Z1422,(R u57 Z2070 57)⟩,⟨⟨(R u1 Z385 1),(R u57 Z2929 57),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z998,Z3885,Z998,Z998⟩,Z1540,Z2278⟩,⟨⟨Z537,Z3335,Z537,Z537⟩,⟨(R u71 Z1142 71),Z4038,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1698,(R u48 Z2439 48)⟩,⟨⟨(R u70 Z679 70),Z3534,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1301,(R Z4108 u100 100),Z1301,Z1301⟩,Z1880,Z2636⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2820,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z3758,Z897,Z897⟩,Z1457,Z2140⟩,⟨⟨Z442,(R (R Z3102 u122 122) u123 123),Z442,Z442⟩,⟨(R Z1027 u5 5),Z3938,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1571,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z576,Z3386,Z576,Z576⟩,⟨Z1191,Z4056,Z1191,Z1191⟩,(R Z1745 u100 100),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z723 71),Z3578,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1346,Z4126,Z1346,Z1346⟩,(R u6 Z1915 6),Z2678⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2847,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z929,Z3792,Z929,Z929⟩,Z1484,Z2194⟩,⟨⟨Z473,(R Z3233 u64 64),Z473,Z473⟩,⟨(R u6 Z1060 6),Z3989,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1608,Z2374⟩,⟨⟨Z612,Z3437,Z612,Z612⟩,⟨(R u57 Z1229 57),(R Z4073 u56 56),(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1786,Z2563⟩,⟨⟨(R Z787 u112 112),Z3616,(R Z787 u112 112),(R Z787 u112 112)⟩,⟨Z1375,(R Z4150 u60 60),Z1375,Z1375⟩,(R u70 Z1950 70),Z2704⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z2908,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z964,Z3833,Z964,Z964⟩,Z1518,(R u48 Z2228 48)⟩,⟨⟨Z506,(R u128 Z3305 128),Z506,Z506⟩,⟨(R u70 Z1099 70),Z4021,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u1 Z1647 1),Z2396⟩,⟨⟨(R u6 Z642 6),Z3491,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1269,(R Z4090 u100 100),Z1269,Z1269⟩,Z1816,(R Z2591 u122 122)⟩,⟨⟨(R u65 Z828 65),Z3658,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1405,(R Z4166 u60 60),Z1405,Z1405⟩,(R u71 Z1997 71),(R Z2747 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2791,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z875,Z3719,Z875,Z875⟩,Z1428,(R u57 Z2078 57)⟩,⟨⟨(R u65 Z405 65),(R u57 Z2955 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1002,Z3918,Z1002,Z1002⟩,Z1545,Z2297⟩,⟨⟨Z551,Z3351,Z551,Z551⟩,⟨(R u71 Z1150 71),Z4043,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1707,(R (R u48 Z2458 48) u64 64)⟩,⟨⟨(R u7 Z691 7),Z3557,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1309,(R Z4112 u100 100),Z1309,Z1309⟩,Z1886,(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2829 u56 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z903,Z3763,Z903,Z903⟩,Z1465,Z2154⟩,⟨⟨Z451,(R u57 Z3122 57),Z451,Z451⟩,⟨Z1037,Z3959,Z1037,Z1037⟩,Z1576,(R u48 Z2333 48)⟩,⟨⟨Z580,Z3413,Z580,Z580⟩,⟨Z1204,(R Z4060 u60 60),Z1204,Z1204⟩,Z1749,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z730 71),Z3587,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1353,(R Z4130 u62 62),Z1353,Z1353⟩,(R u6 Z1923 6),Z2686⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2855,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z937,Z3803,Z937,Z937⟩,Z1493,Z2203⟩,⟨⟨Z480,Z3237,Z480,Z480⟩,⟨(R u6 Z1071 6),(R Z4008 u56 56),(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1612 u64 64),(R Z2379 u112 112)⟩,⟨⟨Z619,Z3445,Z619,Z619⟩,⟨(R u57 Z1235 57),Z4077,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R Z1796 u100 100),Z2567⟩,⟨⟨Z792,Z3620,Z792,Z792⟩,⟨Z1380,(R Z4154 u56 56),Z1380,Z1380⟩,(R u7 Z1962 7),Z2722⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R u57 Z2917 57),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z975,Z3840,Z975,Z975⟩,Z1523,(R u48 Z2236 48)⟩,⟨⟨Z513,(R u128 (R Z3315 u112 112) 128),Z513,Z513⟩,⟨Z1105,Z4026,Z1105,Z1105⟩,(R u1 Z1659 1),Z2419⟩,⟨⟨(R u6 Z651 6),Z3508,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1275,Z4095,Z1275,Z1275⟩,Z1823,Z2613⟩,⟨⟨(R u65 Z835 65),Z3666,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1409,(R u71 Z2003 71),(R Z2752 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z2779 u56 56) u62 62),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z847,Z3690,Z847,Z847⟩,Z1414,(R u48 Z2022 48)⟩,⟨⟨Z368,(R u57 Z2922 57),Z368,Z368⟩,⟨Z981,Z3868,Z981,Z981⟩,Z1533,Z2259⟩,⟨⟨Z524,Z3321,Z524,Z524⟩,⟨(R u7 Z1120 7),Z4031,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1679 65),Z2425⟩,⟨⟨(R u70 Z667 70),Z3515,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1292,(R Z4100 u62 62),Z1292,Z1292⟩,Z1864,Z2620⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2797,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z3735,Z884,Z884⟩,Z1450,Z2121⟩,⟨⟨Z424,(R u57 Z3013 57),Z424,Z424⟩,⟨Z1009,Z3929,Z1009,Z1009⟩,Z1553,Z2306⟩,⟨⟨Z561,Z3375,Z561,Z561⟩,⟨Z1158,Z4048,Z1158,Z1158⟩,Z1725,(R u57 Z2490 57)⟩,⟨⟨(R u7 Z704 7),Z3568,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R Z1320 u122 122),Z4118,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R Z1900 u69 69),Z2651⟩⟩,⟨⟨⟨Z163,Z2838,Z163,Z163⟩,⟨Z916,Z3782,Z916,Z916⟩,(R Z1477 u125 125),(R (R Z2166 u105 105) u122 122)⟩,⟨⟨Z460,(R u128 Z3200 128),Z460,Z460⟩,⟨Z1048,(R Z3971 u56 56),Z1048,Z1048⟩,Z1584,(R Z2354 u62 62)⟩,⟨⟨Z596,Z3424,Z596,Z596⟩,⟨Z1214,(R Z4065 u100 100),Z1214,Z1214⟩,Z1760,(R u121 Z2531 121)⟩,⟨⟨(R u48 Z746 48),Z3595,(R u48 Z746 48),(R u48 Z746 48)⟩,⟨Z1362,(R Z4136 u56 56),Z1362,Z1362⟩,(R u70 Z1938 70),(R Z2696 u100 100)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u128 Z2890 128),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z949,Z3811,Z949,Z949⟩,Z1510,(R (R Z2220 u105 105) u123 123)⟩,⟨⟨Z495,(R u128 Z3291 128),Z495,Z495⟩,⟨Z1079,Z4013,Z1079,Z1079⟩,(R u128 Z1623 128),(R u48 Z2386 48)⟩,⟨⟨(R Z630 u69 69),Z3467,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u121 Z1252 121),Z4083,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1803,Z2574⟩,⟨⟨(R u1 Z808 1),Z3642,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1389,(R Z4159 u60 60),Z1389,Z1389⟩,(R u7 Z1974 7),Z2732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2783,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z858,Z3708,Z858,Z858⟩,Z1419,(R (R Z2062 u100 100) u112 112)⟩,⟨⟨(R u1 Z377 1),(R u57 Z2926 57),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z990,Z3882,Z990,Z990⟩,Z1537,(R (R Z2274 u100 100) u112 112)⟩,⟨⟨Z528,Z3328,Z528,Z528⟩,⟨(R u7 Z1129 7),Z4035,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1693,(R Z2432 u112 112)⟩,⟨⟨(R u70 Z674 70),Z3522,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1297,(R Z4104 u100 100),Z1297,Z1297⟩,(R Z1875 u5 5),Z2627⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2806,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,Z3742,Z894,Z894⟩,Z1454,Z2135⟩,⟨⟨Z434,(R u128 Z3096 128),Z434,Z434⟩,⟨Z1019,(R Z3934 u60 60),Z1019,Z1019⟩,Z1564,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z569,Z3382,Z569,Z569⟩,⟨Z1174,Z4052,Z1174,Z1174⟩,(R Z1742 u100 100),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z717 71),Z3574,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1339,Z4122,Z1339,Z1339⟩,(R u6 Z1909 6),Z2674⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2844,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z925,Z3787,Z925,Z925⟩,Z1481,Z2170⟩,⟨⟨Z469,Z3230,Z469,Z469⟩,⟨(R Z1055 u69 69),(R Z3975 u62 62),(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1589,Z2363⟩,⟨⟨(R Z606 u5 5),Z3433,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R u57 Z1223 57),Z4070,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1772,Z2554⟩,⟨⟨(R u48 Z758 48),Z3613,(R u48 Z758 48),(R u48 Z758 48)⟩,⟨(R Z1372 u123 123),Z4147,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u70 Z1946 70),Z2700⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u128 Z2900 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z957,Z3823,Z957,Z957⟩,Z1514,(R u48 Z2224 48)⟩,⟨⟨Z501,(R u128 Z3297 128),Z501,Z501⟩,⟨(R u70 Z1093 70),Z4018,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1634,(R u48 Z2390 48)⟩,⟨⟨(R u6 Z635 6),Z3483,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u121 Z1260 121),(R Z4087 u60 60),(R u121 Z1260 121),(R u121 Z1260 121)⟩,Z1810,Z2586⟩,⟨⟨(R u65 Z821 65),Z3652,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1402,(R (R Z4163 u56 56) u62 62),Z1402,Z1402⟩,(R u71 Z1988 71),Z2739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2787,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z868,Z3715,Z868,Z868⟩,Z1423,(R u57 Z2072 57)⟩,⟨⟨(R u65 Z396 65),(R u121 Z2943 121),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z999,Z3886,Z999,Z999⟩,Z1541,Z2281⟩,⟨⟨Z548,Z3337,Z548,Z548⟩,⟨(R u71 Z1144 71),Z4039,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1701,(R u48 Z2444 48)⟩,⟨⟨Z682,Z3545,Z682,Z682⟩,⟨Z1303,(R (R Z4109 u56 56) u100 100),Z1303,Z1303⟩,Z1881,Z2639⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2821,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z898,Z3759,Z898,Z898⟩,Z1459,Z2141⟩,⟨⟨Z443,(R u57 Z3116 57),Z443,Z443⟩,⟨Z1032,Z3949,Z1032,Z1032⟩,Z1572,Z2329⟩,⟨⟨Z577,Z3388,Z577,Z577⟩,⟨Z1196,Z4057,Z1196,Z1196⟩,Z1746,(R u57 Z2506 57)⟩,⟨⟨(R u71 Z726 71),Z3579,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1347,Z4127,Z1347,Z1347⟩,(R u6 Z1918 6),Z2680⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2850,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z931,Z3794,Z931,Z931⟩,Z1486,Z2195⟩,⟨⟨Z474,(R Z3234 u64 64),Z474,Z474⟩,⟨(R u6 Z1063 6),Z3990,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1609 u64 64),(R Z2376 u112 112)⟩,⟨⟨Z613,Z3439,Z613,Z613⟩,⟨(R u57 Z1231 57),(R Z4074 u60 60),(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1789,Z2564⟩,⟨⟨(R Z789 u112 112),Z3617,(R Z789 u112 112),(R Z789 u112 112)⟩,⟨Z1376,(R Z4151 u62 62),Z1376,Z1376⟩,(R u70 Z1951 70),Z2706⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R u57 Z2914 57),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z967,Z3835,Z967,Z967⟩,Z1519,(R u48 Z2230 48)⟩,⟨⟨Z507,(R u128 Z3308 128),Z507,Z507⟩,⟨(R u70 Z1100 70),Z4022,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u1 Z1650 1),Z2398⟩,⟨⟨(R u6 Z644 6),Z3500,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1271,Z4091,Z1271,Z1271⟩,Z1818,(R Z2592 u122 122)⟩,⟨⟨(R u65 Z830 65),Z3661,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1406,(R Z4167 u62 62),Z1406,Z1406⟩,(R u71 Z1999 71),(R Z2748 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2792,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z876,Z3721,Z876,Z876⟩,Z1433,(R u57 Z2080 57)⟩,⟨⟨(R u65 Z408 65),(R u57 Z2956 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1003,Z3919,Z1003,Z1003⟩,Z1546,Z2299⟩,⟨⟨Z552,Z3352,Z552,Z552⟩,⟨(R u71 Z1152 71),(R Z4044 u56 56),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1710,(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u7 Z697 7),Z3559,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1312,Z4113,Z1312,Z1312⟩,Z1889,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2833,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z905,Z3775,Z905,Z905⟩,Z1466,Z2156⟩,⟨⟨Z453,(R u57 Z3123 57),Z453,Z453⟩,⟨Z1039,Z3960,Z1039,Z1039⟩,Z1578,Z2334⟩,⟨⟨Z583,Z3415,Z583,Z583⟩,⟨Z1207,(R Z4061 u62 62),Z1207,Z1207⟩,Z1751,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z732 71),Z3589,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1354,Z4131,Z1354,Z1354⟩,(R u6 Z1924 6),Z2688⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2856,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z939,Z3805,Z939,Z939⟩,(R Z1505 u62 62),Z2205⟩,⟨⟨Z481,(R u128 Z3245 128),Z481,Z481⟩,⟨(R u6 Z1073 6),(R Z4009 u60 60),(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1613 u64 64),(R Z2381 u112 112)⟩,⟨⟨Z622,Z3446,Z622,Z622⟩,⟨Z1237,(R Z4078 u100 100),Z1237,Z1237⟩,(R Z1797 u100 100),Z2568⟩,⟨⟨(R u1 Z795 1),Z3625,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1381,(R Z4155 u60 60),Z1381,Z1381⟩,(R u7 Z1965 7),Z2725⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R u57 Z2918 57),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z976,Z3841,Z976,Z976⟩,Z1525,Z2238⟩,⟨⟨Z516,Z3317,Z516,Z516⟩,⟨Z1110,Z4027,Z1110,Z1110⟩,Z1661,Z2420⟩,⟨⟨(R u6 Z653 6),Z3509,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1277,Z4096,Z1277,Z1277⟩,Z1824,Z2615⟩,⟨⟨(R u65 Z837 65),Z3670,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1410,(R u71 Z2004 71),Z2753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2780,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z849,Z3694,Z849,Z849⟩,Z1415,(R Z2034 u56 56)⟩,⟨⟨(R u1 Z370 1),(R u57 Z2923 57),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z982,Z3875,Z982,Z982⟩,Z1534,Z2265⟩,⟨⟨Z525,Z3323,Z525,Z525⟩,⟨(R u7 Z1122 7),Z4032,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1682 65),Z2427⟩,⟨⟨(R u70 Z668 70),Z3517,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1293,Z4101,Z1293,Z1293⟩,Z1866,Z2623⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2802,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z3737,Z886,Z886⟩,Z1451,Z2122⟩,⟨⟨Z425,(R u57 Z3014 57),Z425,Z425⟩,⟨Z1011,(R Z3931 u56 56),Z1011,Z1011⟩,Z1561,Z2311⟩,⟨⟨Z562,Z3376,Z562,Z562⟩,⟨Z1163,Z4049,Z1163,Z1163⟩,Z1727,(R u57 Z2493 57)⟩,⟨⟨(R u7 Z706 7),Z3569,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1321 u122 122),(R Z4119 u56 56),(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R Z1901 u69 69),Z2657⟩⟩,⟨⟨⟨Z164,Z2839,Z164,Z164⟩,⟨Z919,Z3783,Z919,Z919⟩,(R Z1478 u125 125),(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z463,(R (R Z3209 u122 122) u125 125),Z463,Z463⟩,⟨(R Z1051 u69 69),(R Z3972 u56 56),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1585,Z2360⟩,⟨⟨Z599,Z3425,Z599,Z599⟩,⟨Z1215,Z4066,Z1215,Z1215⟩,Z1763,(R u121 Z2532 121)⟩,⟨⟨(R u48 Z749 48),Z3596,(R u48 Z749 48),(R u48 Z749 48)⟩,⟨Z1365,(R Z4137 u60 60),Z1365,Z1365⟩,(R u70 Z1940 70),(R Z2697 u100 100)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2892,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z950,Z3813,Z950,Z950⟩,Z1511,(R Z2221 u123 123)⟩,⟨⟨Z496,(R u128 Z3292 128),Z496,Z496⟩,⟨(R u70 Z1086 70),Z4015,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u128 Z1626 128),(R u48 Z2387 48)⟩,⟨⟨(R Z631 u69 69),Z3470,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u121 Z1255 121),Z4084,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1804,Z2577⟩,⟨⟨(R u1 Z809 1),Z3644,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1392,(R Z4160 u62 62),Z1392,Z1392⟩,(R u7 Z1977 7),Z2733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2784,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z860,Z3710,Z860,Z860⟩,Z1420,(R (R Z2063 u100 100) u112 112)⟩,⟨⟨(R u1 Z379 1),(R u57 Z2927 57),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z993,Z3883,Z993,Z993⟩,Z1538,(R (R Z2275 u100 100) u112 112)⟩,⟨⟨Z529,Z3331,Z529,Z529⟩,⟨(R u7 Z1130 7),(R Z4036 u100 100),(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1695,(R Z2433 u112 112)⟩,⟨⟨(R u70 Z676 70),Z3524,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1298,(R Z4106 u100 100),Z1298,Z1298⟩,(R Z1878 u5 5),Z2630⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2817,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z895,Z3746,Z895,Z895⟩,Z1455,Z2138⟩,⟨⟨Z437,(R u128 Z3097 128),Z437,Z437⟩,⟨Z1022,(R Z3935 u62 62),Z1022,Z1022⟩,Z1565,(R Z2326 u125 125)⟩,⟨⟨Z574,Z3384,Z574,Z574⟩,⟨(R Z1186 u56 56),Z4053,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R Z1743 u100 100),(R u57 Z2502 57)⟩,⟨⟨(R u71 Z720 71),Z3575,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1344,Z4123,Z1344,Z1344⟩,(R u6 Z1912 6),Z2675⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2845,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z926,Z3789,Z926,Z926⟩,Z1482,Z2191⟩,⟨⟨Z471,Z3231,Z471,Z471⟩,⟨(R Z1056 u69 69),(R Z3976 u62 62),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1593,Z2365⟩,⟨⟨Z609,Z3434,Z609,Z609⟩,⟨(R u57 Z1225 57),Z4071,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1783,Z2560⟩,⟨⟨Z760,Z3614,Z760,Z760⟩,⟨(R Z1373 u123 123),Z4148,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1947 70),Z2701⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u128 Z2902 128),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z958,Z3824,Z958,Z958⟩,Z1516,Z2225⟩,⟨⟨Z503,(R u128 Z3301 128),Z503,Z503⟩,⟨(R u70 Z1095 70),Z4019,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1640,(R u48 Z2392 48)⟩,⟨⟨(R u6 Z638 6),Z3486,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u121 Z1261 121),(R Z4088 u62 62),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1811,(R Z2588 u122 122)⟩,⟨⟨(R u65 Z824 65),Z3654,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1403,(R Z4164 u56 56),Z1403,Z1403⟩,(R u71 Z1991 71),Z2742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2788,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z872,Z3716,Z872,Z872⟩,Z1426,(R u57 Z2074 57)⟩,⟨⟨(R u65 Z399 65),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1000,Z3913,Z1000,Z1000⟩,Z1543,Z2285⟩,⟨⟨Z549,Z3339,Z549,Z549⟩,⟨(R u71 Z1146 71),Z4041,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1704,(R u48 Z2450 48)⟩,⟨⟨Z686,Z3546,Z686,Z686⟩,⟨Z1306,(R (R Z4110 u60 60) u100 100),Z1306,Z1306⟩,Z1883,(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2823,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z900,Z3760,Z900,Z900⟩,Z1460,Z2142⟩,⟨⟨Z446,(R u57 Z3117 57),Z446,Z446⟩,⟨Z1034,Z3953,Z1034,Z1034⟩,Z1573,(R u48 Z2330 48)⟩,⟨⟨Z578,Z3390,Z578,Z578⟩,⟨Z1200,Z4058,Z1200,Z1200⟩,Z1747,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z727 71),Z3581,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1348,(R Z4128 u56 56),Z1348,Z1348⟩,(R u6 Z1920 6),Z2682⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2853,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z933,Z3800,Z933,Z933⟩,Z1487,Z2196⟩,⟨⟨Z477,(R Z3235 u64 64),Z477,Z477⟩,⟨(R u6 Z1067 6),Z4005,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1610 u64 64),(R Z2377 u112 112)⟩,⟨⟨Z616,Z3441,Z616,Z616⟩,⟨(R u57 Z1232 57),(R Z4075 u62 62),(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1794 u100 100),Z2565⟩,⟨⟨(R Z790 u112 112),Z3618,(R Z790 u112 112),(R Z790 u112 112)⟩,⟨Z1377,Z4152,Z1377,Z1377⟩,Z1952,Z2710⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R u57 Z2915 57),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z972,Z3837,Z972,Z972⟩,Z1520,Z2232⟩,⟨⟨Z510,(R u128 (R Z3313 u112 112) 128),Z510,Z510⟩,⟨(R u70 Z1102 70),Z4023,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u1 Z1653 1),Z2399⟩,⟨⟨(R u6 Z648 6),Z3501,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1272,Z4092,Z1272,Z1272⟩,Z1820,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z832 65),Z3663,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1407,(R u71 Z2000 71),(R Z2750 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2793,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z878,Z3722,Z878,Z878⟩,Z1436,(R u57 Z2081 57)⟩,⟨⟨(R u65 Z411 65),(R u57 Z3010 57),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1004,Z3920,Z1004,Z1004⟩,Z1547,Z2300⟩,⟨⟨Z553,Z3353,Z553,Z553⟩,⟨(R u71 Z1153 71),(R Z4045 u60 60),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1715,(R (R u48 Z2460 48) u64 64)⟩,⟨⟨(R u7 Z700 7),Z3563,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨(R Z1317 u122 122),Z4114,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1890,(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2835,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,Z3776,Z907,Z907⟩,Z1468,Z2158⟩,⟨⟨Z454,(R u57 Z3124 57),Z454,Z454⟩,⟨Z1041,Z3965,Z1041,Z1041⟩,Z1579,Z2336⟩,⟨⟨Z584,Z3417,Z584,Z584⟩,⟨Z1210,Z4062,Z1210,Z1210⟩,Z1752,(R u121 Z2525 121)⟩,⟨⟨Z735,Z3591,Z735,Z735⟩,⟨Z1356,Z4133,Z1356,Z1356⟩,(R u6 Z1925 6),Z2691⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2857,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z942,Z3806,Z942,Z942⟩,(R Z1506 u62 62),Z2214⟩,⟨⟨Z484,(R u128 Z3246 128),Z484,Z484⟩,⟨(R u6 Z1074 6),(R Z4010 u60 60),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u128 Z1617 128),Z2382⟩,⟨⟨Z625,Z3452,Z625,Z625⟩,⟨(R u121 Z1246 121),Z4079,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1800,Z2570⟩,⟨⟨(R u1 Z798 1),Z3632,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1383,(R Z4156 u62 62),Z1383,Z1383⟩,(R u7 Z1967 7),Z2726⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R u57 Z2919 57),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z977,Z3854,Z977,Z977⟩,Z1526,(R u48 Z2241 48)⟩,⟨⟨Z519,Z3318,Z519,Z519⟩,⟨(R u7 Z1113 7),(R Z4028 u56 56),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u65 Z1670 65),Z2421⟩,⟨⟨Z656,Z3510,Z656,Z656⟩,⟨Z1286,Z4097,Z1286,Z1286⟩,Z1825,Z2616⟩,⟨⟨Z840,Z3675,Z840,Z840⟩,Z1411,Z2005,Z2759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2781,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z854,Z3696,Z854,Z854⟩,Z1416,Z2040⟩,⟨⟨(R u1 Z373 1),(R u57 Z2924 57),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z986,Z3880,Z986,Z986⟩,Z1535,(R (R Z2270 u100 100) u112 112)⟩,⟨⟨Z526,Z3325,Z526,Z526⟩,⟨(R u7 Z1126 7),Z4033,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1685 65),(R Z2429 u112 112)⟩,⟨⟨(R u70 Z670 70),Z3519,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1294,(R Z4102 u100 100),Z1294,Z1294⟩,Z1869,Z2624⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2803,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z3739,Z889,Z889⟩,Z1452,Z2124⟩,⟨⟨Z431,(R u57 Z3015 57),Z431,Z431⟩,⟨Z1013,(R Z3932 u56 56),Z1013,Z1013⟩,Z1562,Z2317⟩,⟨⟨Z563,Z3378,Z563,Z563⟩,⟨Z1164,Z4050,Z1164,Z1164⟩,Z1736,(R u57 Z2496 57)⟩,⟨⟨Z709,Z3570,Z709,Z709⟩,⟨Z1322,(R Z4120 u60 60),Z1322,Z1322⟩,(R Z1902 u69 69),Z2663⟩⟩,⟨⟨⟨(R Z189 u100 100),Z2841,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z921,Z3784,Z921,Z921⟩,(R Z1479 u125 125),(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z466,Z3211,Z466,Z466⟩,⟨(R Z1053 u69 69),(R Z3973 u60 60),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1586,Z2361⟩,⟨⟨(R Z601 u5 5),Z3427,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1216,Z4067,Z1216,Z1216⟩,Z1768,Z2537⟩,⟨⟨(R u48 Z752 48),Z3598,(R u48 Z752 48),(R u48 Z752 48)⟩,⟨(R Z1370 u123 123),(R Z4138 u62 62),(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u70 Z1941 70),(R Z2698 u100 100)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u128 Z2894 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z951,Z3816,Z951,Z951⟩,Z1512,(R (R Z2222 u105 105) u123 123)⟩,⟨⟨Z498,(R u128 Z3294 128),Z498,Z498⟩,⟨(R u70 Z1089 70),Z4016,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u128 Z1628 128),(R u48 Z2388 48)⟩,⟨⟨(R Z632 u69 69),Z3479,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R u121 Z1257 121),Z4085,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1805,Z2579⟩,⟨⟨(R u1 Z811 1),Z3645,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨(R Z1399 u60 60),Z4161,(R Z1399 u60 60),(R Z1399 u60 60)⟩,(R u7 Z1978 7),Z2736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2785,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z863,Z3712,Z863,Z863⟩,Z1421,(R u57 Z2067 57)⟩,⟨⟨(R u1 Z382 1),(R u57 Z2928 57),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z996,Z3884,Z996,Z996⟩,Z1539,Z2276⟩,⟨⟨Z533,Z3333,Z533,Z533⟩,⟨(R u71 Z1139 71),Z4037,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1696,(R u48 Z2437 48)⟩,⟨⟨(R u70 Z677 70),Z3531,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1300,(R Z4107 u100 100),Z1300,Z1300⟩,Z1879,Z2632⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2818,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z3756,Z896,Z896⟩,Z1456,Z2139⟩,⟨⟨Z440,Z3098,Z440,Z440⟩,⟨(R Z1025 u5 5),(R Z3936 u62 62),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1566,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z575,Z3385,Z575,Z575⟩,⟨Z1190,Z4054,Z1190,Z1190⟩,Z1744,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z721 71),Z3577,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1345,Z4125,Z1345,Z1345⟩,(R u6 Z1914 6),Z2677⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2846,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z928,Z3791,Z928,Z928⟩,Z1483,Z2193⟩,⟨⟨Z472,(R Z3232 u64 64),Z472,Z472⟩,⟨Z1057,Z3978,Z1057,Z1057⟩,Z1595,Z2372⟩,⟨⟨Z610,Z3436,Z610,Z610⟩,⟨(R u57 Z1226 57),Z4072,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1784,Z2562⟩,⟨⟨Z766,Z3615,Z766,Z766⟩,⟨(R Z1374 u123 123),(R Z4149 u56 56),(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u70 Z1949 70),Z2703⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u128 Z2903 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z963,Z3830,Z963,Z963⟩,Z1517,Z2227⟩,⟨⟨Z504,(R u128 Z3303 128),Z504,Z504⟩,⟨(R u70 Z1097 70),(R Z4020 u100 100),(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u1 Z1644 1),Z2394⟩,⟨⟨(R u6 Z641 6),Z3488,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1263,Z4089,Z1263,Z1263⟩,Z1812,(R Z2589 u122 122)⟩,⟨⟨(R u65 Z826 65),Z3656,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1404,(R (R Z4165 u60 60) u62 62),Z1404,Z1404⟩,(R u71 Z1993 71),Z2745⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2790,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,Z3718,Z873,Z873⟩,Z1427,(R u57 Z2076 57)⟩,⟨⟨(R u65 Z402 65),(R u57 Z2954 57),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1001,Z3914,Z1001,Z1001⟩,Z1544,Z2294⟩,⟨⟨Z550,Z3341,Z550,Z550⟩,⟨(R u71 Z1148 71),Z4042,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1705,(R (R u48 Z2456 48) u64 64)⟩,⟨⟨(R u7 Z688 7),Z3550,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1307,(R (R Z4111 u62 62) u100 100),Z1307,Z1307⟩,Z1884,(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2824,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z3762,Z902,Z902⟩,Z1462,Z2143⟩,⟨⟨Z450,(R u57 Z3118 57),Z450,Z450⟩,⟨Z1035,Z3958,Z1035,Z1035⟩,Z1575,(R u48 Z2331 48)⟩,⟨⟨Z579,Z3412,Z579,Z579⟩,⟨Z1202,(R Z4059 u56 56),Z1202,Z1202⟩,Z1748,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z729 71),Z3585,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1350,(R Z4129 u60 60),Z1350,Z1350⟩,(R u6 Z1921 6),Z2684⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2854,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z935,Z3801,Z935,Z935⟩,Z1492,Z2201⟩,⟨⟨Z478,(R Z3236 u64 64),Z478,Z478⟩,⟨(R u6 Z1069 6),(R Z4007 u56 56),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1611 u64 64),(R Z2378 u112 112)⟩,⟨⟨Z618,Z3443,Z618,Z618⟩,⟨(R u57 Z1234 57),Z4076,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R Z1795 u100 100),Z2566⟩,⟨⟨(R Z791 u112 112),Z3619,(R Z791 u112 112),(R Z791 u112 112)⟩,⟨Z1378,Z4153,Z1378,Z1378⟩,Z1958,Z2721⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R u57 Z2916 57),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z973,Z3839,Z973,Z973⟩,Z1522,(R u48 Z2234 48)⟩,⟨⟨Z512,(R u128 (R Z3314 u112 112) 128),Z512,Z512⟩,⟨(R u70 Z1103 70),Z4025,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1656 1),Z2401⟩,⟨⟨(R u6 Z650 6),Z3505,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1274,Z4093,Z1274,Z1274⟩,Z1821,Z2594⟩,⟨⟨(R u65 Z834 65),Z3665,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1408,(R u71 Z2002 71),(R Z2751 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2794,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z3724,Z880,Z880⟩,Z1445,(R u57 Z2083 57)⟩,⟨⟨(R Z417 u105 105),(R u57 Z3011 57),(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1006,Z3925,Z1006,Z1006⟩,Z1549,Z2302⟩,⟨⟨Z556,Z3372,Z556,Z556⟩,⟨(R u71 Z1155 71),(R Z4046 u62 62),(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1716,(R (R u48 Z2461 48) u64 64)⟩,⟨⟨(R u7 Z701 7),Z3564,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R Z1318 u122 122),Z4116,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1892,Z2647⟩⟩,⟨⟨⟨Z161,Z2836,Z161,Z161⟩,⟨Z909,Z3778,Z909,Z909⟩,Z1471,Z2161⟩,⟨⟨Z457,(R u128 Z3198 128),Z457,Z457⟩,⟨Z1043,Z3967,Z1043,Z1043⟩,Z1582,(R u48 Z2340 48)⟩,⟨⟨Z586,Z3420,Z586,Z586⟩,⟨Z1212,Z4063,Z1212,Z1212⟩,Z1754,(R u121 Z2528 121)⟩,⟨⟨Z739,Z3593,Z739,Z739⟩,⟨Z1359,Z4134,Z1359,Z1359⟩,Z1926,(R Z2694 u100 100)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2858,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z945,Z3809,Z945,Z945⟩,Z1508,(R (R Z2217 u105 105) u123 123)⟩,⟨⟨Z490,(R u128 Z3247 128),Z490,Z490⟩,⟨(R u6 Z1076 6),(R Z4011 u62 62),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u128 Z1620 128),(R u48 Z2383 48)⟩,⟨⟨(R Z627 u69 69),Z3454,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1249 121),Z4080,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1801,Z2571⟩,⟨⟨(R u1 Z804 1),Z3633,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1386,Z4157,Z1386,Z1386⟩,(R u7 Z1968 7),Z2729⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R u57 Z2920 57),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z978,Z3861,Z978,Z978⟩,Z1528,Z2252⟩,⟨⟨Z521,Z3319,Z521,Z521⟩,⟨(R u7 Z1116 7),(R Z4029 u60 60),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u65 Z1673 65),Z2422⟩,⟨⟨(R u70 Z661 70),Z3512,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1290,(R Z4098 u56 56),Z1290,Z1290⟩,Z1852,Z2618⟩,⟨⟨Z845,Z3686,Z845,Z845⟩,Z1412,Z2011,Z2760⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223028 ok2223028)
