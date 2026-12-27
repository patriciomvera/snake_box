import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3506545) (lf 548883) (lf 548883)) (lf 101716705222793) (lf 128107668971721) (lf 136905372803301)) (node (node (lf 1187857) (lf 14228185172) (lf 1187857) (lf 1187857)) (lf 106114751783081) (lf 123709085556937) (lf 131407411994799)) (node (node (lf 7969714099905612644488) (lf 16912678936) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015911211163) (lf 53332555767885) (lf 140754468831420)) (node (node (lf 123708011454623) (lf 125358553464916) (lf 123708011454623) (lf 123708011454623)) (lf 9445602264933595545776) (lf 9445746397716005191840) (lf 3522869))) (node (node (node (lf 565253) (lf 1187973) (lf 565253) (lf 565253)) (lf 129205167022243) (lf 129207314768067) (lf 131407546245323)) (node (node (lf 46732801122323) (lf 16644104312) (lf 46732801122323) (lf 46732801122323)) (lf 11363464596172608667668) (lf 119311307415701) (lf 132507192107241)) (node (node (lf 981871590655615122) (lf 105565196386356) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021045) (lf 139103322218653) (lf 1157563659344281792)) (node (node (lf 93469629776035) (lf 15436824678) (lf 93469629776035) (lf 93469629776035)) (lf 112713432342723) (lf 127558718357668) (lf 3178821))) (node (node (node (lf 79791760533807327459983364) (lf 14362386518) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906218149) (lf 14832738501) (lf 132507057873069)) (node (node (lf 7822230220957683957892) (lf 14228267092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8120639541) (lf 14967038103) (lf 9445818464107210014928)) (node (node (lf 14832345237) (lf 1786042) (lf 14832345237) (lf 14832345237)) (lf 4362592287) (lf 123710025195735) (lf 3211529)) (node (node (lf 6641602578041397330052) (lf 15705358438) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 47833655337027) (lf 15503777959) (lf 3408215))) (node (node (node (lf 1679533) (lf 2064517) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 16040714439) (lf 9298240007368015970476)) (node (node (lf 18143619751945) (lf 16644186232) (lf 18143619751945) (lf 18143619751945)) (lf 106115288703145) (lf 123709622395033) (lf 17249018089)) (node (node (lf 12819095703) (lf 131954281152576) (lf 12819095703) (lf 12819095703)) (lf 11806208974138999439392) (lf 141302345490653) (lf 3490073)) (node (lf 127005338427555) (lf 8486466154191170060422) (lf 66527500738633) (lf 3457381)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (lf 8560081976655523119240) (lf 8560262138234951729288) (lf 136904835899561)) (node (node (lf 663569) (lf 1785991) (lf 663569) (lf 663569)) (lf 132503030833321) (lf 8265082710607389065360) (lf 1080995317645164718)) (node (node (lf 7969822190145161560200) (lf 109962437656616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366643761306) (lf 123709890977997) (lf 210014103650366)) (node (node (lf 123708011454617) (lf 136353669906516) (lf 123708011454617) (lf 123708011454617)) (lf 9445602263833815416992) (lf 1876069) (lf 3473719))) (node (node (node (lf 1613957) (lf 11275378728) (lf 1613957) (lf 1613957)) (lf 4094042157) (lf 6241787981) (lf 130857723322570)) (node (node (lf 99516071190675) (lf 10201735192) (lf 99516071190675) (lf 99516071190675)) (lf 103366442524820) (lf 120960776315028) (lf 141303419363561)) (node (node (lf 6241394717) (lf 14631206964) (lf 6241394717) (lf 6241394717)) (lf 106115557138589) (lf 8265136760400524181660) (lf 3162371)) (node (node (lf 55528894308389) (lf 2064602) (lf 55528894308389) (lf 55528894308389)) (lf 125907840311491) (lf 61029808136231) (lf 3408201))) (node (node (node (lf 7379382255801213173892) (lf 15033475168) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228259887) (lf 5436465223) (lf 139104127639757)) (node (node (lf 5838675991) (lf 1786001) (lf 5838675991) (lf 5838675991)) (lf 3825541145) (lf 136903762043093) (lf 9445818464106941382832)) (node (node (lf 6375612447) (lf 1917114) (lf 6375612447) (lf 6375612447)) (lf 105565935583406) (lf 122610245099679) (lf 3244301)) (node (node (lf 8412526040113757855876) (lf 16108044400) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 47834057990211) (lf 66527500755045) (lf 3539287))) (node (node (node (lf 647185) (lf 10201653272) (lf 647185) (lf 647185)) (lf 8781505959783715651750) (lf 53331750412361) (lf 7584211047)) (node (node (lf 10330428900450345582600) (lf 98966247473176) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 136901614280873) (lf 8265118743802991411352) (lf 16712016057)) (node (node (lf 1318945) (lf 117661166649416) (lf 1318945) (lf 1318945)) (lf 106115691389105) (lf 123710025179297) (lf 3211553)) (node (lf 1384489) (lf 40136939708425) (lf 66528037642281) (lf 3408231)))) (node (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (lf 102816082665643) (lf 120410416455883) (lf 132506789159081)) (node (node (lf 1712273) (lf 15301927012) (lf 1712273) (lf 1712273)) (lf 8855234388183685070992) (lf 8855446076609772716176) (lf 62129856716849)) (node (node (lf 102814874558611) (lf 123156577386536) (lf 102814874558611) (lf 102814874558611)) (lf 35738221977629) (lf 139103053766869) (lf 141304224686305)) (node (node (lf 8265006124671624741008) (lf 125358687682646) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 13624729795) (lf 13134568226422339960868) (lf 3277117))) (node (node (node (lf 581639) (lf 1523845) (lf 581639) (lf 581639)) (lf 11879686315) (lf 7315628109) (lf 130857655943338)) (node (node (lf 117110136283283) (lf 12080783412) (lf 117110136283283) (lf 117110136283283)) (lf 170428463513638) (lf 1761367) (lf 132507057856721)) (node (node (lf 10805813403) (lf 15704948788) (lf 10805813403) (lf 10805813403)) (lf 139100905971885) (lf 1826911) (lf 3227907)) (node (node (lf 125905424130211) (lf 131956428636256) (lf 125905424130211) (lf 125905424130211)) (lf 125908377215173) (lf 13208364209916567142438) (lf 3342673))) (node (node (node (lf 630801) (lf 15436128358) (lf 630801) (lf 630801)) (lf 7449468967) (lf 14027448523) (lf 132507057823917)) (node (node (lf 87421443301523) (lf 15302008932) (lf 87421443301523) (lf 87421443301523)) (lf 35737953542169) (lf 119311441666201) (lf 1892567)) (node (node (lf 6375858207) (lf 109964048269376) (lf 6375858207) (lf 6375858207)) (lf 1581121) (lf 1843297) (lf 3162383)) (node (node (lf 6912548903) (lf 16913399920) (lf 6912548903) (lf 6912548903)) (lf 113812943986883) (lf 62129454243913) (lf 3408225))) (node (node (node (lf 1695889) (lf 12080701492) (lf 1695889) (lf 1695889)) (lf 62126769446959) (lf 62128917192781) (lf 7449927759)) (node (node (lf 119307817394327) (lf 117657945423896) (lf 119307817394327) (lf 119307817394327)) (lf 136902151184537) (lf 122610245001371) (lf 141303956054201)) (node (node (lf 35736342732825) (lf 126457259802696) (lf 35736342732825) (lf 35736342732825)) (lf 141300197744817) (lf 123709890961617) (lf 3457321)) (node (lf 89464347826477860678582280) (lf 12101532530700077006856) (lf 136904835916005) (lf 3539303)))) (node (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (lf 129205167038635) (lf 129207314784459) (lf 8855486620552901755048)) (node (node (lf 10403111059) (lf 1917063) (lf 10403111059) (lf 10403111059)) (lf 1387141674337476644) (lf 186923151433748) (lf 13577312605488510992432)) (node (node (lf 120407194820755) (lf 131952670539816) (lf 120407194820755) (lf 120407194820755)) (lf 106115557187741) (lf 123709890928845) (lf 141303956250817)) (node (node (lf 1306066984232058915) (lf 136353804124246) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 55530505183301) (lf 130307497435301) (lf 3473729))) (node (node (node (lf 1630343) (lf 13422862408) (lf 1630343) (lf 1630343)) (lf 11879686309) (lf 15906480331) (lf 1639371844329504812)) (node (node (lf 117110136348821) (lf 12886089792) (lf 117110136348821) (lf 117110136348821)) (lf 1515577) (lf 1540282755446259734) (lf 141303419314385)) (node (node (lf 10805813397) (lf 12886425664) (lf 10805813397) (lf 10805813397)) (lf 1564735) (lf 6510338127) (lf 3514795)) (node (node (lf 99517413531813) (lf 15705342052) (lf 99517413531813) (lf 99517413531813)) (lf 8412670170696942895236) (lf 15638257831) (lf 3473749))) (node (node (node (lf 1679505) (lf 16107217008) (lf 1679505) (lf 1679505)) (lf 12819243183) (lf 13893198023) (lf 139104127590573)) (node (node (lf 963853893275631750) (lf 1917073) (lf 963853893275631750) (lf 963853893275631750)) (lf 35737953443865) (lf 136903762026697) (lf 8121024568)) (node (node (lf 14966595743) (lf 123158187999296) (lf 14966595743) (lf 14966595743)) (lf 35738221944865) (lf 1585320401457348688) (lf 3522835)) (node (lf 6912598055) (lf 127007486189767) (lf 57731273269289) (lf 3514795))) (node (node (node (lf 1433759) (lf 12886007872) (lf 1433759) (lf 1433759)) (lf 62126769446953) (lf 114912858317001) (lf 132507192090799)) (node (node (lf 119307280490633) (lf 126454038577176) (lf 119307280490633) (lf 119307280490633)) (lf 1116998273120665752) (lf 999920078253801626) (lf 141304224653501)) (node (node (lf 87045020344130017658339344) (lf 16913072200) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 141300197728433) (lf 123709622460577) (lf 3391797)) (node (lf 128104447402149) (lf 119311039013061) (lf 132506789404873) (lf 3408241))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289417) (lf 8560262142083443769540) (lf 132506789388489)) (node (node (lf 139273) (lf 14362001415) (lf 139273) (lf 139273)) (lf 132503030849705) (lf 132505178579145) (lf 1080995317913796814)) (node (node (lf 7969822190145161576596) (lf 98967321215016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 104466222637226) (lf 53332555767837) (lf 140754468700348)) (node (node (lf 106113677893785) (lf 126458065109076) (lf 106113677893785) (lf 106113677893785)) (lf 9445602264933595545760) (lf 9445746397716005126304) (lf 3359031))) (node (node (node (lf 1122437) (lf 10200743941) (lf 1122437) (lf 1122437)) (lf 837765199746654370) (lf 981897982156300482) (lf 131407546245291)) (node (node (lf 46732801155093) (lf 2064391) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447573) (lf 121510330671253) (lf 141303419363565)) (node (node (lf 1286173) (lf 109963242962996) (lf 1286173) (lf 1286173)) (lf 139100906021037) (lf 139103053717709) (lf 1157563659344150720)) (node (node (lf 1351717) (lf 1917146) (lf 1351717) (lf 1351717)) (lf 117111478853827) (lf 129757741613220) (lf 3342661))) (node (node (node (lf 79791760605864921497911300) (lf 1785861) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906349229) (lf 15906480325) (lf 139104127639781)) (node (node (lf 7822230220957885309060) (lf 14362001425) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4362543145) (lf 14430036119) (lf 9445818464107210014896)) (node (node (lf 14832607389) (lf 15033909344) (lf 14832607389) (lf 14832607389)) (lf 516143) (lf 123710025195727) (lf 3227913)) (node (node (lf 8412490009117514285188) (lf 131956831289446) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 56629748359235) (lf 1071984270166769830) (lf 3424599))) (node (node (node (lf 918828892453732484) (lf 1187847) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226791) (lf 16040845519) (lf 9298226494919463764140)) (node (node (lf 10330428900450345598996) (lf 2064401) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 106115288703129) (lf 136904298930329) (lf 17249018073)) (node (node (lf 14966579351) (lf 136352327729216) (lf 14966579351) (lf 14966579351)) (lf 106115691421881) (lf 123710025212065) (lf 3522841)) (node (lf 783718705347707014) (lf 8486466157489772093574) (lf 66527500738601) (lf 3506533)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (lf 8560118005452542083208) (lf 8560262142083443769480) (lf 128108474212521)) (node (node (lf 1187977) (lf 15033171975) (lf 1187977) (lf 1187977)) (lf 132504104607917) (lf 8855378520966094717072) (lf 1076488969238724782)) (node (node (lf 155033153011739) (lf 116559507521576) (lf 155033153011739) (lf 155033153011739)) (lf 104466155389082) (lf 139103322218715) (lf 141304224751857)) (node (node (lf 7084274890716363292816) (lf 16913170516) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4765294659) (lf 1603340847951945796) (lf 3506487))) (node (node (node (lf 73735) (lf 12080021509) (lf 73735) (lf 73735)) (lf 7315267629) (lf 7315529805) (lf 130857723322538)) (node (node (lf 117108257235091) (lf 11274616849) (lf 117108257235091) (lf 117108257235091)) (lf 101167217803412) (lf 118761551593620) (lf 132507192074449)) (node (node (lf 4093878293) (lf 123157382692916) (lf 4093878293) (lf 4093878293)) (lf 139101174472885) (lf 9298167940976811344028) (lf 3187075)) (node (node (lf 55528894341157) (lf 125359358771296) (lf 55528894341157) (lf 55528894341157)) (lf 125908377182403) (lf 1612349146718330950) (lf 3424585))) (node (node (node (lf 7379454313395251101828) (lf 15301640197) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449485359) (lf 6375989319) (lf 139104127639725)) (node (node (lf 47830836371475) (lf 15033171985) (lf 47830836371475) (lf 47830836371475)) (lf 8120639529) (lf 119311441764505) (lf 9445818463007429755056)) (node (node (lf 4228112411) (lf 16107651184) (lf 4228112411) (lf 4228112411)) (lf 105565935583390) (lf 1008928926708908190) (lf 3260685)) (node (node (lf 1368103) (lf 16644915320) (lf 1368103) (lf 1368103)) (lf 56630687883331) (lf 57731273498697) (lf 3342685))) (node (node (node (lf 9961593105864873607174) (lf 11274616839) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1450033) (lf 62128917192783) (lf 62129856897071)) (node (node (lf 88520954929301) (lf 12483493912) (lf 88520954929301) (lf 88520954929301)) (lf 136901614280857) (lf 122610379350219) (lf 16711884985)) (node (node (lf 35736342749209) (lf 14631370824) (lf 35736342749209) (lf 35736342749209)) (lf 106115691389089) (lf 141302345490641) (lf 3522851)) (node (lf 26940786663433) (lf 12101532530700077023300) (lf 62129453998121) (lf 3424615)))) (node (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (lf 129204361732267) (lf 129206509478091) (lf 136904835670185)) (node (node (lf 1234000593027235859) (lf 15435874311) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 8855301943827497320592) (lf 1744981) (lf 62129722499121)) (node (node (lf 120407060603027) (lf 125355600674856) (lf 120407060603027) (lf 120407060603027)) (lf 1423172670715166748) (lf 121510733455517) (lf 141304224686273)) (node (node (lf 8265006124671490523280) (lf 126458199326806) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 111063963566275) (lf 130307766132933) (lf 3309885))) (node (node (node (lf 1122439) (lf 12885426181) (lf 1122439) (lf 1122439)) (lf 11611234469) (lf 14027432139) (lf 1941613)) (node (node (lf 99516339658901) (lf 1523729) (lf 99516339658901) (lf 99516339658901)) (lf 170428463513622) (lf 188022797295686) (lf 132507057856689)) (node (node (lf 10537361557) (lf 131953475846196) (lf 10537361557) (lf 10537361557)) (lf 139100905971869) (lf 53332690001999) (lf 3326211)) (node (node (lf 99517413499043) (lf 136354475212896) (lf 99517413499043) (lf 99517413499043)) (lf 125908377247941) (lf 1612349146650951718) (lf 3375445))) (node (node (node (lf 9887797121271134814212) (lf 1916933) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449600047) (lf 14027448519) (lf 139104396091597)) (node (node (lf 118207768879251) (lf 15435874321) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023605) (lf 123709622493385) (lf 16644882646)) (node (node (lf 10805829787) (lf 116561118134336) (lf 10805829787) (lf 10805829787)) (lf 35738356260913) (lf 53332690051153) (lf 3211535)) (node (node (lf 3154436131) (lf 16913465464) (lf 3154436131) (lf 3154436131)) (lf 118210990497987) (lf 62129454243881) (lf 3440993))) (node (node (node (lf 1302663) (lf 1523719) (lf 1302663) (lf 1302663)) (lf 35737416605737) (lf 62128917192777) (lf 7449927727)) (node (node (lf 101715094462601) (lf 14630977560) (lf 101715094462601) (lf 101715094462601)) (lf 136901614182553) (lf 122060556427466) (lf 136904835801273)) (node (node (lf 53328528777241) (lf 15705112648) (lf 53328528777241) (lf 53328528777241)) (lf 141300197744801) (lf 141302345474265) (lf 3522857)) (node (lf 89464347826477860678565896) (lf 114912455614661) (lf 128108608659657) (lf 3342701)))) (node (node (node (node (lf 73733) (lf 1089543) (lf 73733) (lf 73733)) (lf 102816082649251) (lf 120410416439491) (lf 9150634525732254580904)) (node (node (lf 84672462880915) (lf 16107044871) (lf 84672462880915) (lf 84672462880915)) (lf 1387141674337476628) (lf 186922681532436) (lf 13577312605488510795824)) (node (node (lf 120409073901723) (lf 136350717116456) (lf 120409073901723) (lf 120409073901723)) (lf 139101174472891) (lf 139103322218709) (lf 141303956119745)) (node (node (lf 11208532131) (lf 16913186902) (lf 11208532131) (lf 11208532131)) (lf 55531042054213) (lf 129757943210180) (lf 3506497))) (node (node (node (lf 1122313) (lf 14227767301) (lf 1122313) (lf 1122313)) (lf 12685025453) (lf 14027432133) (lf 132507057873125)) (node (node (lf 6641530511650192507012) (lf 13422362641) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4362543157) (lf 14967054551) (lf 141303419314353)) (node (node (lf 12684894365) (lf 13423296584) (lf 12684894365) (lf 12684894365)) (lf 4362592287) (lf 6510338079) (lf 3547567)) (node (node (lf 125905692598437) (lf 131956697071716) (lf 125905692598437) (lf 125905692598437)) (lf 8412670172895966150788) (lf 128108608413863) (lf 3490133))) (node (node (node (lf 1286277) (lf 16643981317) (lf 1286277) (lf 1286277)) (lf 16040468655) (lf 14966972619) (lf 9298240007368016167116)) (node (node (lf 963857191877664902) (lf 16107044881) (lf 963857191877664902) (lf 963857191877664902)) (lf 66524816023593) (lf 119311307448473) (lf 991288)) (node (node (lf 10671579287) (lf 125357211287616) (lf 10671579287) (lf 10671579287)) (lf 11806208975238779568176) (lf 1585320401457348640) (lf 3375385)) (node (lf 96218610196643) (lf 127008023060679) (lf 66528037642341) (lf 3375461))) (node (node (node (lf 1695903) (lf 13422362631) (lf 1695903) (lf 1695903)) (lf 91880723694654925561987088) (lf 123709085573321) (lf 132507192058063)) (node (node (lf 119309428007061) (lf 15704719384) (lf 119309428007061) (lf 119309428007061)) (lf 105016045559979) (lf 120960977551514) (lf 141304224522429)) (node (node (lf 123705863954589) (lf 117661971955796) (lf 123705863954589) (lf 123705863954589)) (lf 141300197728417) (lf 141302345375905) (lf 3424565)) (node (lf 101716705222823) (lf 128107132035269) (lf 132506789404841) (lf 3441009))))) (node (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (lf 6789194545579406164104) (lf 7969930299079227113608) (lf 132506789388457)) (node (node (lf 270353) (lf 14362402902) (lf 270353) (lf 270353)) (lf 132504104607919) (lf 132506252353741) (lf 1080995317913796782)) (node (node (lf 7969822186296669536392) (lf 12483625000) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 104466222637210) (lf 1567305453124812828) (lf 139104060407996)) (node (node (lf 123705863938201) (lf 15705210964) (lf 123705863938201) (lf 123705863938201)) (lf 9445602264933595480224) (lf 9445746397715736690848) (lf 3408183))) (node (node (node (lf 1220741) (lf 10201636888) (lf 1220741) (lf 1220741)) (lf 1053937981860438178) (lf 1053955576194228418) (lf 130307900137643)) (node (node (lf 46732801187861) (lf 2064519) (lf 46732801187861) (lf 46732801187861)) (lf 103915996881045) (lf 120960776315076) (lf 132507192107217)) (node (node (lf 2214830101) (lf 116560312827956) (lf 2214830101) (lf 2214830101)) (lf 139100906021021) (lf 139103053717661) (lf 1157563658807279808)) (node (node (lf 55528894275619) (lf 16107913328) (lf 55528894275619) (lf 55528894275619)) (lf 125907571876035) (lf 1892455) (lf 3227975))) (node (node (node (lf 110512261243017) (lf 1785989) (lf 110512261243017) (lf 110512261243017)) (lf 8707709976289488486564) (lf 15906611405) (lf 130307900350669)) (node (node (lf 1237015) (lf 14362484822) (lf 1237015) (lf 1237015)) (lf 4362543129) (lf 999917878962077846) (lf 8892402629997261095088)) (node (node (lf 8117414157133615939732) (lf 15302344804) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691405487) (lf 123710025195679) (lf 3178765)) (node (node (lf 8412526037914533249156) (lf 136354877866086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 47834058006599) (lf 1908841) (lf 3473751))) (node (node (node (lf 253969) (lf 1187975) (lf 253969) (lf 253969)) (lf 16040452263) (lf 8781650092566125297862) (lf 9298240007367613317292)) (node (node (lf 10330428896601853558792) (lf 2064529) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136902151184565) (lf 136903761928345) (lf 17249018041)) (node (node (lf 14966841503) (lf 16913006656) (lf 14966841503) (lf 14966841503)) (lf 106115691421873) (lf 123710025179345) (lf 3162395)) (node (lf 1035923583082487942) (lf 8486466157489704943750) (lf 57731139051561) (lf 3539301)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (lf 8560118009301034123400) (lf 8560262142083443753096) (lf 136905372803273)) (node (node (lf 1319057) (lf 15033491552) (lf 1319057) (lf 1319057)) (lf 132504104607913) (lf 8855446076609906966672) (lf 1974385)) (node (node (lf 102815008792731) (lf 117659019165736) (lf 102815008792731) (lf 102815008792731)) (lf 1548349) (lf 123709890977949) (lf 141304224751841)) (node (node (lf 8264866511433774596240) (lf 14631485526) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 13356277955) (lf 1603340847951945764) (lf 3522871))) (node (node (node (lf 188423) (lf 12080685108) (lf 188423) (lf 188423)) (lf 7315234853) (lf 6241755205) (lf 1071986469458493610)) (node (node (lf 99516339626131) (lf 11275477032) (lf 99516339626131) (lf 99516339626131)) (lf 103366241058964) (lf 120960574849172) (lf 132507192074417)) (node (node (lf 6241361941) (lf 125356405981236) (lf 6241361941) (lf 6241361941)) (lf 139101174472877) (lf 9298154428528259072156) (lf 3195139)) (node (node (lf 95119098552483) (lf 126458870415456) (lf 95119098552483) (lf 95119098552483)) (lf 117111747322053) (lf 1612349146718330918) (lf 3457353))) (node (node (node (lf 237585) (lf 15301910628) (lf 237585) (lf 237585)) (lf 4228243499) (lf 7449731143) (lf 139104396091621)) (node (node (lf 5838659603) (lf 15033573472) (lf 5838659603) (lf 5838659603)) (lf 8120639513) (lf 136904298930391) (lf 2040039)) (node (node (lf 4228112407) (lf 16644522104) (lf 4228112407) (lf 4228112407)) (lf 105565935485086) (lf 1008928926440472734) (lf 3293453)) (node (node (lf 56627600613411) (lf 2064618) (lf 56627600613411) (lf 56627600613411)) (lf 56630687948871) (lf 57731273498665) (lf 3318163))) (node (node (node (lf 1302673) (lf 11275395112) (lf 1302673) (lf 1302673)) (lf 35737416622121) (lf 53331750395977) (lf 7584211023)) (node (node (lf 84122774184073) (lf 105563317338136) (lf 84122774184073) (lf 84122774184073)) (lf 106115288604825) (lf 122610379350171) (lf 141303956185305)) (node (node (lf 53328528793625) (lf 123158724870216) (lf 53328528793625) (lf 53328528793625)) (lf 141300197744825) (lf 123710025113761) (lf 3375401)) (node (lf 89464347826477860678582308) (lf 12101532526851584983048) (lf 66527500509225) (lf 3457383)))) (node (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (lf 102815948431523) (lf 120410282221763) (lf 9150666052579048063176)) (node (node (lf 10134659219) (lf 15436144742) (lf 10134659219) (lf 10134659219)) (lf 8855301943827497287824) (lf 51132995510293) (lf 62129454063665)) (node (node (lf 120409073885339) (lf 126455112319016) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187765) (lf 139103053766861) (lf 141304224555201)) (node (node (lf 1335331) (lf 15705227350) (lf 1335331) (lf 1335331)) (lf 1613893) (lf 130307766132901) (lf 3350935))) (node (node (node (lf 1237127) (lf 12885991488) (lf 1237127) (lf 1237127)) (lf 12684992683) (lf 13758980293) (lf 62129722662989)) (node (node (lf 117108525703317) (lf 1523857) (lf 117108525703317) (lf 117108525703317)) (lf 170428060712982) (lf 188022797295638) (lf 141303419347153)) (node (node (lf 12684861595) (lf 136351522422836) (lf 12684861595) (lf 12684861595)) (lf 7084401006900703232156) (lf 6510338135) (lf 3416479)) (node (node (lf 125905692565667) (lf 16913268832) (lf 125905692565667) (lf 125905692565667)) (lf 7822338331541218279556) (lf 16040927463) (lf 3391829))) (node (node (node (lf 1286289) (lf 1917061) (lf 1286289) (lf 1286289)) (lf 11879702699) (lf 14966989007) (lf 139104396091565)) (node (node (lf 118208171548823) (lf 15436226662) (lf 118208171548823) (lf 118208171548823)) (lf 66524279119913) (lf 136904298930389) (lf 2039929)) (node (node (lf 10805829783) (lf 117660629778496) (lf 10805829783) (lf 10805829783)) (lf 35738356260897) (lf 53332689952801) (lf 3391763)) (node (lf 56628003266595) (lf 127007083520195) (lf 66527500755017) (lf 3473761))) (node (node (node (lf 1433735) (lf 1523847) (lf 1433735) (lf 1433735)) (lf 62125695672361) (lf 101553310987325458780586000) (lf 132507192090855)) (node (node (lf 101715631349909) (lf 123155503644696) (lf 101715631349909) (lf 101715631349909)) (lf 864792845361676440) (lf 999920078253801626) (lf 1153058409375531192)) (node (node (lf 53330676293661) (lf 131954818023496) (lf 53330676293661) (lf 53330676293661)) (lf 141300197728441) (lf 141302345474257) (lf 3211569)) (node (lf 97318121824421) (lf 128106595147973) (lf 128108608659625) (lf 3285391)))) (node (node (node (node (lf 172037) (lf 1187845) (lf 172037) (lf 172037)) (lf 129204361715875) (lf 129206509461699) (lf 9150666052579047833768)) (node (node (lf 1220629) (lf 16107233392) (lf 1220629) (lf 1220629)) (lf 1387139475112755220) (lf 1531274456545656852) (lf 13577312605488242360368)) (node (node (lf 120409073868947) (lf 16912810024) (lf 120409073868947) (lf 120409073868947)) (lf 103916399665325) (lf 123709890928797) (lf 141303419248833)) (node (node (lf 11476967587) (lf 15034171488) (lf 11476967587) (lf 11476967587)) (lf 55531042086981) (lf 129757943210148) (lf 3522881))) (node (node (node (lf 40134926082057) (lf 14228168788) (lf 40134926082057) (lf 40134926082057)) (lf 15906250925) (lf 14832771277) (lf 139104396091627)) (node (node (lf 7822122132367603810436) (lf 13422960712) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3825639465) (lf 14564384919) (lf 132506789224625)) (node (node (lf 14832378013) (lf 14228602964) (lf 14832378013) (lf 14832378013)) (lf 532543) (lf 6376054863) (lf 3383707)) (node (node (lf 125906229469349) (lf 136354743648356) (lf 125906229469349) (lf 125906229469349)) (lf 8412670172896167501956) (lf 16040911015) (lf 3539285))) (node (node (node (lf 1417373) (lf 16644087928) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 16040714443) (lf 9298240007368016167084)) (node (node (lf 963857191810515078) (lf 16107315312) (lf 963857191810515078) (lf 963857191810515078)) (lf 66524816023577) (lf 136903762026649) (lf 8121024568)) (node (node (lf 12819095707) (lf 126456722931776) (lf 12819095707) (lf 12819095707)) (lf 11806208975238779568160) (lf 1585320401457250336) (lf 3408153)) (node (lf 127004935774371) (lf 118211393151171) (lf 62129454227529) (lf 3391845))) (node (node (node (lf 1695919) (lf 13422878792) (lf 1695919) (lf 1695919)) (lf 97318524526761) (lf 132505178595529) (lf 132507192058031)) (node (node (lf 101715631349897) (lf 131951596797976) (lf 101715631349897) (lf 101715631349897)) (lf 105016045559963) (lf 122060489179290) (lf 139104127525053)) (node (node (lf 106113677910169) (lf 14631469140) (lf 106113677910169) (lf 106113677910169)) (lf 141300197630113) (lf 9445746397716005191888) (lf 3473717)) (node (lf 101716705222821) (lf 128107668906181) (lf 136904835915977) (lf 3457393))))) (node (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (lf 8560118009301034123428) (lf 8560226109437932765320) (lf 136904835899593)) (node (node (lf 401425) (lf 1785863) (lf 401425) (lf 401425)) (lf 106114751766697) (lf 132506252353737) (lf 1080995317913600174)) (node (node (lf 7969822190145161576584) (lf 105564391079976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855787295844155546) (lf 123709890978005) (lf 1153060608667254972)) (node (node (lf 123708011454621) (lf 131955623329876) (lf 123708011454621) (lf 123708011454621)) (lf 9445602264933327044768) (lf 9445746396616225063072) (lf 3424567))) (node (node (node (lf 1351813) (lf 11274616837) (lf 1351813) (lf 1351813)) (lf 3288703013) (lf 5436448837) (lf 131407411765419)) (node (node (lf 86321931657363) (lf 10200743953) (lf 86321931657363) (lf 86321931657363)) (lf 103366442524836) (lf 990910679573102740) (lf 132507192107185)) (node (node (lf 4093911069) (lf 117659824472116) (lf 4093911069) (lf 4093911069)) (lf 106115557138605) (lf 9298167940976811344076) (lf 1157561459784024256)) (node (node (lf 29140078370853) (lf 16644784248) (lf 29140078370853) (lf 29140078370853)) (lf 117111747289283) (lf 57731273252903) (lf 3375433))) (node (node (node (lf 6198790635083801870468) (lf 15033171973) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3288719399) (lf 8707854109071898132676) (lf 130307900350637)) (node (node (lf 47830836387863) (lf 1785873) (lf 47830836387863) (lf 47830836387863)) (lf 8120705081) (lf 123709622509781) (lf 9445818464107209818288)) (node (node (lf 4228128799) (lf 15436562534) (lf 4228128799) (lf 4228128799)) (lf 106115691405471) (lf 122610245099727) (lf 3195149)) (node (node (lf 8412526040113556504708) (lf 16913317990) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 56630687899719) (lf 62129454243941) (lf 3490135))) (node (node (node (lf 385041) (lf 10200743943) (lf 385041) (lf 385041)) (lf 16040583343) (lf 1712209) (lf 1957999)) (node (node (lf 10330428900450345598984) (lf 92369177608216) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 101716973658265) (lf 9150593986187843240136) (lf 16712016089)) (node (node (lf 8191210140627843104918) (lf 116561655005256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 141300197744829) (lf 141302345490649) (lf 3277083)) (node (lf 1035923583015338118) (lf 1646665) (lf 66528037642313) (lf 3359079)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (lf 8560118009301034107016) (lf 113813212455107) (lf 136905372803241)) (node (node (lf 1450129) (lf 15301640199) (lf 1450129) (lf 1450129)) (lf 7084346957107568115856) (lf 8855446076609906933904) (lf 62129856946257)) (node (node (lf 120407194837147) (lf 14631108648) (lf 120407194837147) (lf 120407194837147)) (lf 35738221977645) (lf 121510733455565) (lf 141304224751809)) (node (node (lf 8265006124671624773776) (lf 123159664394326) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 13624713411) (lf 1603338648727093284) (lf 3178813))) (node (node (node (lf 319495) (lf 1523717) (lf 319495) (lf 319495)) (lf 7315365933) (lf 7315497029) (lf 129758144315562)) (node (node (lf 117108525670547) (lf 12080021521) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163456660) (lf 990910679573102740) (lf 141303419347177)) (node (node (lf 6241624093) (lf 126455917625396) (lf 6241624093) (lf 6241624093)) (lf 139101174472861) (lf 9298167940976408625308) (lf 3219847)) (node (node (lf 99517145063587) (lf 15705309280) (lf 99517145063587) (lf 99517145063587)) (lf 125907840344261) (lf 1612345848116068390) (lf 3178833))) (node (node (node (lf 368657) (lf 15435874309) (lf 368657) (lf 368657)) (lf 4228243495) (lf 7449862223) (lf 132507057823949)) (node (node (lf 5838725143) (lf 15301640209) (lf 5838725143) (lf 5838725143)) (lf 35737953542185) (lf 123709622509721) (lf 2040023)) (node (node (lf 6375596055) (lf 2064570) (lf 6375596055) (lf 6375596055)) (lf 105015844126878) (lf 1004422578034032798) (lf 3326221)) (node (node (lf 56628003282983) (lf 136355548954736) (lf 56628003282983) (lf 56628003282983)) (lf 98531217785703672605851654) (lf 66528037642343) (lf 3375457))) (node (node (node (lf 1433745) (lf 12080021511) (lf 1433745) (lf 1433745)) (lf 62125695688745) (lf 62127843418185) (lf 7584210991)) (node (node (lf 119307280507029) (lf 116558433779736) (lf 119307280507029) (lf 119307280507029)) (lf 136902151184553) (lf 121510733373595) (lf 141303956185273)) (node (node (lf 53330676293663) (lf 125357748158536) (lf 53330676293663) (lf 53330676293663)) (lf 106115691323553) (lf 141302345490593) (lf 3424553)) (node (lf 89464347826474012186542088) (lf 12101532530700077023240) (lf 132506789404901) (lf 3506535)))) (node (node (node (node (lf 873787397950718084) (lf 3506559) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204227498147) (lf 129206375243971) (lf 9150666052579048063144)) (node (node (lf 10403094675) (lf 1916935) (lf 10403094675) (lf 10403094675)) (lf 1482805) (lf 186923151433796) (lf 13577312605488510992464)) (node (node (lf 102815008776339) (lf 15704850472) (lf 102815008776339) (lf 102815008776339)) (lf 106115557187757) (lf 139103053766813) (lf 141303956250849)) (node (node (lf 2617548835) (lf 131955757547606) (lf 2617548835) (lf 2617548835)) (lf 55531042021443) (lf 128108474179749) (lf 3440961))) (node (node (node (lf 1368199) (lf 13422362629) (lf 1368199) (lf 1368199)) (lf 15906218155) (lf 14832738507) (lf 62129722662957)) (node (node (lf 117110136316053) (lf 12885426193) (lf 117110136316053) (lf 117110136316053)) (lf 1396149973103722518) (lf 188022327394326) (lf 132507057660081)) (node (node (lf 14832345243) (lf 16912908340) (lf 14832345243) (lf 14832345243)) (lf 9298023808193998979228) (lf 53332690001951) (lf 3482023)) (node (node (lf 125906229436579) (lf 126459138850916) (lf 125906229436579) (lf 125906229436579)) (lf 8412634141899923931268) (lf 131407277777063) (lf 3424597))) (node (node (node (lf 1417361) (lf 16107044869) (lf 1417361) (lf 1417361)) (lf 11879702695) (lf 16040730831) (lf 139104127590605)) (node (node (lf 711652314142883974) (lf 1916945) (lf 711652314142883974) (lf 711652314142883974)) (lf 66524279119897) (lf 123709622493337) (lf 991336)) (node (node (lf 12819112095) (lf 14631305280) (lf 12819112095) (lf 12819112095)) (lf 35738356162593) (lf 53332555735073) (lf 3424531)) (node (lf 6912532515) (lf 118211393167559) (lf 66527500754985) (lf 3490145))) (node (node (node (lf 1695879) (lf 12885426183) (lf 1695879) (lf 1695879)) (lf 62126769446957) (lf 101553901283135817486237712) (lf 132507192090831)) (node (node (lf 101715094446217) (lf 125354526933016) (lf 101715094446217) (lf 101715094446217)) (lf 1116998273120764072) (lf 122060556427418) (lf 141304224653533)) (node (node (lf 53330676293657) (lf 136352864600136) (lf 53330676293657) (lf 53330676293657)) (lf 106115557105825) (lf 123709890896033) (lf 3375413)) (node (lf 101716168335525) (lf 114912455614601) (lf 136905372803303) (lf 3375473)))) (node (node (node (node (lf 303109) (lf 1089553) (lf 303109) (lf 303109)) (lf 129205167055019) (lf 129207314800843) (lf 9150666052578913616040)) (node (node (lf 29138736029715) (lf 16643981319) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136010772) (lf 121510599237829) (lf 13577312604388730732592)) (node (node (lf 837756402579759250) (lf 12483723316) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399665309) (lf 139103322218701) (lf 1157563659344281824)) (node (node (lf 11476983971) (lf 15302606948) (lf 11476983971) (lf 11476983971)) (lf 97926681079912863791333380) (lf 1062977070777794724) (lf 3547567))) (node (node (node (lf 79790579942186610048679940) (lf 14362001413) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12684992677) (lf 15906513101) (lf 132507057873101)) (node (node (lf 7822230218758660702340) (lf 14227767313) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 3825639449) (lf 122609976533143) (lf 141303419117745)) (node (node (lf 12684861589) (lf 14362820694) (lf 12684861589) (lf 12684861589)) (lf 4362592303) (lf 6376054815) (lf 3178761)) (node (node (lf 125906229502117) (lf 16913301604) (lf 125906229502117) (lf 125906229502117)) (lf 1630279) (lf 131407143297191) (lf 3359063))) (node (node (node (lf 1679517) (lf 2064389) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 14966972615) (lf 8855504637150434525356)) (node (node (lf 18143619768341) (lf 16643981329) (lf 18143619768341) (lf 18143619768341)) (lf 66524279021593) (lf 136904298930377) (lf 8121024568)) (node (node (lf 14966579355) (lf 15705047104) (lf 14966579355) (lf 14966579355)) (lf 11806208975238511067168) (lf 1585320401323032608) (lf 3424537)) (node (lf 127005338443943) (lf 8486430125394151096454) (lf 62129454227497) (lf 3424613))) (node (node (node (lf 927837191354318982) (lf 14227767303) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751783085) (lf 132506252353743) (lf 131407411994831)) (node (node (lf 6789122479188201341064) (lf 136349643374616) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 103916399583387) (lf 1810525) (lf 140754468831452)) (node (node (lf 123705863954585) (lf 123159530176596) (lf 123705863954585) (lf 123705863954585)) (lf 7121298999747529801888) (lf 8302034753247350751392) (lf 3506485)) (node (lf 128104984289445) (lf 128106595131529) (lf 128108608430249) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16b2589c4730ab12c4636788e0961f20143c34b0d90261fae40287ea961718f4345452d95fe016402a852f0a8214b2584c30511692c1e4f088b8960b0b0436d4b038f8e1f643c54a0b878e0e6c2598a0b092d2c0657388d095ff01c4036854d0a9e142c4724afd814612643df87b295f32be414d4afb84f21a6257ccaad0eed2bde2f086d695eb14d42ac416d82da1572579c50b0e052bc616e86da95df109427e4aed811e022c2e285e3041e22b23cec6cf11891cee39d879c8f7f1cf43df8aeb819212d2574c08f011a01bc036834f070d1a7e239869e95cf172436b4ae586720e1418d88b495c7171436b4ae18bc61b5a56fc6cd11a92b763c1880f0eb52b6e15c86da95b312dc1f480e48ea71d4c0354ad7819212da56ac2e9041d2b4e051849a95a31b5c4704acf8dba23823a2c74500a52b360d48a30959713944548ac981461262563c5e10736162a395ca510b151ca63958728958b0f1c2594ac3880e22f2560c38f086a0eea530c713157e29543298a60957f1c0c380852515112a2e2428a8a94ab0cbc52a4abd887e10ec2cd4abb943e108a55cc44107692ade22083ba94fb298c32b865914f92a9e2e28027005220e42f28aa58b422132542ca630caa194c53eca0500c629ae197870294c71bfc380832d140b145c5024a5f85da06240834a4f89c21612514c32b055119f633e8a28946b04f42228a7c904f0b4c36d47e18d96096c36047ad83b6082a3bec7ff0f591ce6125835e8e6f08fc031401d94c6208c40e801910b6007439b882f10be210c4298a6b10560aec419831b0e061c0428b89ee8e6f007415c885b14c6208c40e8019149e20cc15d82c31056209c417885f1086214c19082a9054e02cc0dc89ef00c61454382401d90b6298c411801f003a28d436786cd107e213c417885f10a629ac415829d0eee1df43bf873d0e6e1ce43f387e10f762a1452f86f50b8a2a9c5528857106e19a454f4a5f85e20bcc4198a5f104d29ae40e801905d60c84521c7030e020aa40a089ee946b216c53188230042007c00e8a4f1066290c42386cf0d9a1b8c372883f109e0cf429a885f0e16215c3348709101a1cf43bb87b3053a20ac51a8a6a954b17143038aa494bf074419e8a5e950b13745424ab5890e19d4360469b8c661a6a559c80f0fb52ac651e84b2955f20143e14aad901e1efa51ac81d003202dc51a82a9155708fc1554aa9946e1f6a553c5c50c022a96546884a9547148c3824aa18caa0cc43804a9f878e16aa16bc2d70db52a7618a82a694c7298c42d8a9b859a1b6a531c0c914c51a46384835f0d2215723dac7b510161f4254cc3210e092a5e08e830a952b0c6c3814a938c9e018a3b9c73b0ee51dbe402876e952329445184a8f8a721c22546c021003e163a545c64f0d952a263298a7c950f19a42d54a8594e220ea541ca470f9d2a06131807e94ff0efc2d5478f8f1e0c4a3bcc80b0ef11f7640587dc94fb195403147618fb21d8253dc3ad09491d96403876494f305941a64a7786561c0a53ac321060929ce15285a294e3008400e849a94df1fb42d64a6d8766018a535c49b10751dc639b877094d3151c20f84fc94cf0e9c2524a658cb2018a531c6cf107d298629186fe94bf007c00e829d056227cc3bb4a5d85c20a9a52dc42109f9296628384f68f031cec3c04a57851a083252ac32d00c5294e39c87ba94a3126c3dcc7e10ffe1ee2527c70f10bd29363ec877e94971ea4524c80b0f69284e509877c948f203c4064a45837a0a9a521c70d10bd29061d8840c947f190c380444f879a12cc22785aa947b1f0c40288128f4b200c3d24a3b86560e2251cc777146f203c3f34a35895212ac1548143146711040314a318736163a50fc437143d28be2d0859d088619440314a2d8b42167422183b4944f11845134a2b844218c2514c67b00fd289e133807e944b10e411b8062944710e427d4a2189e6287e21c86fe93f727ec4d74a1d819e03345034a1b8f121fb63ff87ec940f075c0ec872d8e5a000a4fec30109f927ee4da8a0713fa087c1108219119a223442489fb133a108420f8419002e01fc031811d0a2e28661828a1782ca13da50ac11d09ed284e39b87e0942303241594a0f83a20ac2505ca0b0f7d281e4fe821f043223344468849140e26d44ce811b022a01fc4f780630c52145423184f2941b11143144a0793fa08644ce88cd109213ec4da8a070a2e018a39ac7350ef20a6a505c73d0f6528262d1859b0c1207024fac003035627d2503c51509f5281628a806294070c944f749fd93fa233442489b514060c244fdc9b5064a27ea501c62f13de0c9418449fd919a21244fe813513f626d44f7862e940318ac31882430872018a4fec8cd1092267408a830313fa18ac4f789b493ff098c0d049fd82ba2334446884904ce01fc22e862f136a267408a89ee93f7233442489b5133a0c8c20c80628ea71d4c3a3c0530e5f1cbc3a347298e52000a4fcc4210c5d27de16986d893eb014c39488070e8927ce407878293e308dc18149ef8c96192403149ed862a0c124f5c3d11013106c1c9472d80d61cb4404875293d31d4c03549e7871e18a24f2c5cf0db1278e2ed86d893c30b1c36d49df8b9e1b5a4eec92f0b9e24ca4edc9830b9e261a4ecc2c1058e24824ebc9d5137a27142e389ce93ab27544db85cf137527562e485db1385) (q (ReplayFast.packedGroup 6 0x2e1c4c48b75130e176c5d547cd970e262456d8b75130617245d541fb96ce088414382810f9a0c145d885c30c8a07ec031813107052ed61c082ef15b626225d9c6db13112eae4c08b6b160a24925bec20d008a2df21fbc28d08fa0dfc5d581df0b860fdc1064bb18606167411081f50b861f361ec83d50f992ebe3228629086a166a5d6c13706092eae03f815306092ea60af8304946b1c0451a8702974f18fc3208062974b27bc380475184320c0a035c75100d51cbe1c082ed0e5d2e0611b822484a7094c12882b096ef0bb41708b768f9b01fc5c083048e9b014c3e6874c9703045c00b4b7596ea230441e82ef170e2e044c547ff8af21b2a3fec6c3087e1b223eac7fd0ffe1f525d1c159070d2e8606482bf056a2c0c25c4b8186361c043818381070608f4222813d00c51dd60c383848e5f2e041c2427b84f6014c3978774973f0c6c4c54b9d861a0c0a5cdcb8107052e6618d8700972f184c5cac4e50de92e4e04b813301812e460ce81c6971f011407f4b8d833e0c0a5c5c04509ca041a51eca3d15d52e261198302970f1c3c4c54b8583ae16b25c1c3af0b3d2e065bc830496ff08841814b7d860a2de41bf4b7b85821b625b9c3bf16e52dbe243818716dd2de60a98131031906060c0811b02cd2dde49282d711dd2dd636b898896e7119c2024b71883a0e4a5b7c65d0d952db64928b6b837a2a725b4c3af0b352d9e1858303026a2802549c2b90582249418a837e8cbb1944549465b8cb6018432e4b658cd216b25b1c05f00ba197a595c5110e060d2e27b84f3048604d450f806286930d2c03c8348964b1f0c2d84b1b8a4a148c0314b118a3e14840314b0b8a66157422484b29613017c030833496030aac153813f017928b651680290b412bfe21f848895a306c42ce4a81806e2a02565c025005212aa561c1a915861e0a403c13509f51d4640387509587284c14c4aa9871e1092525c5ab1552162a51dc025027e2a2250dc025005212b239ec0df11c2234439e88d5143617142ed88dd164a19d446c4a1b81be2b4239ec0df16022382267c4970f72163a06fcb0b11ba1b3446a8a1b11a2171c06f84cf1192239428888c10a162334037807109fe1a2429a866914162d6445e83bf0e7a236250dc0df1616133c46488e50a16233436688d509620244045886500e213fc58888bd078e28ec29a8afe8f87286c15847b78b8e0e6c1f58a4b092d037e27f84cf0d9a2394464850b119a14444608b0b11b22374037882100e20164344853515961bec37b86ed1612204c4068ac3100a203c1ca89e7076a1edc3e187cf093a139425a855b01be22a2584c6cd11aa2c2c46e86691192239428588cd099e14d458484ef0c512b2e36688d51616237433488c911ca142c46684cf0a6a13fc28888c1163622e459b8b2b159622c258dc4cf11ca232428888c109fe142c4668b0b163622c45b18acb90262034402880f0f6e1f3c5658a3b11792d8e26786cd11aa2394464850b119a2c2c29a88dd16c319a45934b1b899e1b3446a88e5119214444608b0b0a16233429a88dd0cd213fc58d8b27867a1c2258dc08d0116204c4068805101e1edc3e187cf093212d42ad8b1b013a037c06280ff11512c2e46488e50a22230459f88d10e16133c28588cd0d9a235427f8b0b0a6a183450588bc964718345aa4b1f8b8e162a588c607081a102c1d283e4958702440458813101a201440787c30f9e12cc58983bf1585290626c8a40960f20143db4a3b91ba14d458947df900a1f7a267c8c5099e2c423afc8050ebd1eae40287aa899f231451d86db160e0f6c048808d00aa016459182cd0a5e22a42678584960f2c7c46e8b270e3a2c1a593c05500b22c9c2974a3b918a2c7c46e86db011e023415c82c7058222e4458871314751e363cf878c96bf0bb41bf4b5d8e2a2c1c4704b5b878e2d6625985ab16af1fb43e24b558122022c4328071081610341d183e496a7024404786670d8e2d4631e88d896170244047806f00e22c9458586ca95cb023c0468ae4969f23745a6c5db0dad29063038091011629025a5c7ff0ff92d261e38b4788e60faa5a2c6e10e012d0e366868896830f1c5898aff95fe12ca59fc64d0122023c3858b3d8c021b2a59dc2d50dbd29360de85f50b411eee3dd8a4d05352ce606482c515d60cf458182b2966f023c04682e514752a0e541855a966b157c3ebc7d90fad2bbe009811d15dd2cce0bb8aeb15fe156a598c9e111c12bfe55687ce87b70f6c57f4b2f8b8a1b621edc3db16212cb6344862887b70f6c593c6db1647023404582b905820b3445888a909962ace05b81088f0706a42c6452d95661e0a1edc52d15fe2c8c46e8b2707b52cae047808d15ca1c22593cb271653171436b8b10964f18f4048808f01162c9433a86cb11aa1c2c38988e111721b5c36d8ae70bae0ae416988d1115a22c40de820e96131c2419c8b08964b024404786c90dee1b121edcb110dae171459288d10bc217241ed88bc964b0244047807100de193436286d10d152c8e57f8b1f16211f9e2f886888e7b024404580591042101420583950b8a2c5c30387e711a20eec39e89e70fb62c86319858a963f2c7445e89df07b72c7c1ed88d4963f024404586d70db61714166840b09a222a258ec5e70dad2c6e17582e5115222e40bb855a9633028c14e4b178b8a184c4568b1583a2) (ReplayFast.packedGroup 6 0x2324007800b001a1d8a001c02100061e8a5ebc6ff0e060cbc4f74bd5943e0e4c22184410dfd2f4e280839d092d29be0e88a6e97a32f4416d82d312052f4648382d512412f3e16582c112052f364ce853513192f2e22a845f08152f261108b6688d711c42358752978f0fe41fe86c4978b02e419482a89787032425c4bc1859a0b2c4734bbf84c209940d04bbd84422e9c3154bbb974e18a25dcc07d08b618c443c8222976f178c36f4bb588be116c1c94bb382c6036a5d8c15f023d2eae038806d0a992e7e2318689173701e42a64b97804e00941554b9180ee01cc2a64b6d8d521abc3144b03896a2c0c15a4ac382c60372543c5df0bd226f2024c08b0091229605a84a8914312ac0a084a4911b0f6c287888c913b0e3c1d388989113004444448998c5221e433248958b4621d60ce8874912317a436c488d89d6144c43c8062911302c4442c2ab055208fc0e148818842106427583b7094921f6210839290f318a411b863090eb08cc0e0487193ce0ecc211862890db173456148698b8e2a1a00bc859002d2196420887490c320f44384845906a21b2414c86110d12086424886490172174405480590aa2012401c83910051fd641687f48fb320943ec47c790a21f1a3cfc84d0f3d1e5641487948ed720c43b54763908a1d8a3acc8210eb100ce011803280ff009c5c8404b84aa2db2024c0230095011e01180468087008c024401b8106006a01fc083007d00ae0418042803700ac00d403f805600fa021c02b0085003e007807e801b003403f400b801601fa00bc89d002d21d6442801690e3220400b486d90f2005a434c8a5002d219644680169017228400b48059132005a401c87d002d1fd643880168fb321a400b47c7912a005a3cfc891002d1e5643680168ed721d400b47639112005a3acc865002d01d603a801680e701cc00b40398072005a01bc037002d00ce019801680ef01dc00b4035806a005a029c79500a5000e3ca80028e671fd4399473190061cc23a1c8030e851d3e402874e8127202c04941998f3e06623a5c79f0e951d5e3cf87628eab1f643e341998ed60662049c75501251d3e3ab80928e971d6404940538e9e014a3a4c74900a51cce3a5805280071ccc00147318e62000a5c5c44500c528760168a1c940f00bc5034a35811a28d2542c71315092c8e26c8b2296cb0bcc5cb47838b8e2d9223ac2f317150f3e2e6878282f302140bc439f80620f3a010c021073d010604484748037006c020403f803600fa23bc08908ed010e00d8042972308cc5c84b998e1e2e625c9c2e515392db60478b6c96d70b845b54b378e1e2cda57fc09115fd2ae60148ab8956f00a455b448f8122123a1f2c03907c90f8601c83e087c700e41f143df80720f7a1dcc0290771012e019804a89230244248448981221222246c0910919122e048848a8177009405d40bf804a02fa05ec0250179030601280c08523023c148428f811e0a3a14ac08f0529062e046818a832302340c840478066011a0c9c08d032501260198048831b02340c64a278072289a06bc03501ad036e01a80da81b300d406c41e5806e07920f1c03703c5037601a80dc876b00a41da40c3804a030a149c08f0525072601381c8831f02340c741e7806e079a1ddc02907750ede01483b6877b00a41de41c7804e071a0e1c0270385071601381c48383009c0e04b79811a2de25c3c02517252aa621a8aa8958300a45604b7d835e06e41124b6d84620a4a56dc17705a20d72407c1430a5e018419b41fb83f6262456d880f051a230441e898b0f0f1c4c3c34a43808a041a407c1fb1312261c5a68b6c901b107c31741fb918220f417781fb051a1c644c58787863628d41c441fb83f625fc38d898b12fa19f618d8af283f7262c4c38b8703f60ce436689830cd21b3c4bd85350e12203440787cf102620143c382ef118220f418d8a430e06249427f8b1312ce2e5c33e4a4386362dac52187010e062a745b184450372018a5bac18307112dbe23184550d912a4e36184570d951f3620f867f0c5119f647783f7857e28420fdc1fb12ce0fdc4c18a9316e90fde5ba85c5118220f42e885d50b96261c4c48981051a0bbc38c838106320c5c031865d157a1b2a0fdc3f70d9a07ec18a8b7d124907ee3e6898916de2b6c4c488c111020fdc0fd867d051a0dfc0be88ef059a2eca5b7c7cd13122dd44c385db16d9276e08a84f68f9b1b341fb472f808a04221fbcb9f0f9a260c5ba85c5118220f41fb898913b617241468981070a2dbc39743f785de0e041468b9a83f72dd41fb81fb12ce2eac4c18a938d9a26242f08a9297572dd42e288c1107a17442ea85cb130e26244c0828d0d860bbc32e831907012df64c482c1176507ee5cf83f716ea171444088c1107a2df41468281050e261c5cd830506061b344c485db130207ec11281dd0362170c2d083d9075e01fc086806297372dd42e288c113b626241778b970dea137c5cd4b7d976a0fde5be898907ee0a344c38b750bb62a4e4c08a9317652df636683f7051a2dd44ed8b8713112dde31284fa87ef2dd45c3898907ee259c2f08b6d93021b6c549c2b905822db21fbcb8713120fdc1bd8a9317651dee402877a87ef2e1c4c487cd17561c745ba85c51102230441e8b7706060c141bf8b7d07ee04c40ef81dd0d8a2e9c5c04bab97560ae45c38bb29757))) (q (ReplayFast.packedGroup 6 0x140a882d7101505460028007001220a40048007000a330421388490012001c0028add019220c441a81770576207c00c80a301c61d743ad8a490ef227cc5568ac905360acc12784b5096e1404281830f02a1109e41888350576002400380050d9e21040648ad90e1a31b4051842715f21eec14d87770a6213fc3bf88030ec2137c07181690b01109e56c842710a12b660048007000a20a23bbc0a3192e0a6c3bb877f155a1d8456c47bb81461eec56448518012001c002830d10521c3438148318012001c0028831194a2174414831b0e1e2144579876290a320c40028007001220a418d8ca510ba1c3c381802717261fd4014802510a233143ec84ab109213fc0048007000a20f465a8cc090a32124604831b0e1e1c0c27f8007000a00240138b930fea331c41284dd09ca20f44288838998f00240038005196a2b764308aa70ec503960728add05692e861e38ba0996b14d457e4cb18e32183437a45e5835217945184ca5906200940138b05105a0c541564c278052009c6134aa78052009465a479186261ccc3c8472d8052008c2e28cb1154d0f061e0872c90a314d40148009000e001401387030e0213fc42886cd0b4232943e348518a6a214442a4cc5804a008c00282f10d9e0424082817d01b9330e3ca8c0783a2301a660c6cf10c931b60048007000a218426a8c6c997f1b6c405436385560d8c1564cbd8f1a0ad265dc36b0b0132e608d84f6954b1f1c36e8029004e17142e48aa48853202c21486da951f0c6c181442985720b045cb882c884f002400380050a161d8a097c66d151d04a62138429092d0496097835d0252049424c412f825e04ac24c4cb7843e18aa65ac511095932ce19e82b09963121c2064caf82ca057c18343df80f60f7a656c5830dda15fa57cc0a315f22baa655c109020a05540c74ca98c7a18a2229c40908a61032653c17715921ed42ad48518012001c0028a0b0736214424b85f71492005c3e88b12994b282c4264ca388b613ea5c5c2a9054e1c0438180b304822e2a5abc6470c8a018a56bc0b705510ade02f805d0cc507c625b8b570b5d039e0e880c9078e176401e8ad70f8a1f243b887570f1a07c40738357056d3286306840c993f0f2c1e6872c993b0cc4199806294671c0437f8331066628ca39bc7010dfe16740a1873699370c8c1928b1b00c6110c37f4c99900e144438186ff06460c942218062992f028c3dd849a992b121c2054c93871a0f92648c4870b0d1cd639a8784991f0c141858235066d323618282350615322e182830904be2e02644c1bd0b39321e3ee87f8910331bc2838c3709ee220427d4c8582b2062a641c9fb12853206466800d001620824fac1a513e90546018815098ff1b3c46f41518e8e0542225c15b01ad0546225815113d1093e159824f0569027e04f829a94db12a4255814314d931f63058045081131ee006800f006931e614586c698ef176c4894c758eae1f22639c243066931c61fa838d076d31be28384a898d31fac54f4bd797ae148463440878112021c34e4a658cae2992128c2510352233a633c1390b0d0f6e1ed8c6698db0094014883d0a3612ba1edc08d01220f6c2c34c6b8a3612a2634cbd7174a0cb45884c67811a02442c24c658a361c0a631c031005a12da630c50b0a82160262fc0530f6116461ce86350b21317616a82cf12c50b6616c817706bd316e31b8698839b07342d64c59871e315e21a83b698ab30dc25647438e861d22623cc4707d5314e238842f0d2d31461e084b2989f05d4096855a989b14442544c4b886a13ea624c59d0b46181c1da446b811211aa623caad0f4d114e229848c987b30f42794c458c76166a621c5a3188321d43174c3f88e62c4c094855c987b057c27d4c3b8aba10a42ad4c3985aa224261bc133012e02ea61ac6430e0930ce50989e89863190c2d14c2f85be1b6a458c8b10016003c00687f4985b1b3c5e64c2b827a0422614c6db134d309e2e285a0984b17342c74769801a1e52234c00d101505e63b489e902f211a42ae4c238db6227a610c3b10949307e1d584a4983b028414f4c1b8d9e220a60cc0a10931305e4998669125d303627f8c0c982b1c0c38086591409304e29a84b49823284c5644c0f833e088a128c083010e07ca125c24b04a207b224ec06b13d21d14509839d093930361868702981719a44ae4855909a190c42a4c098d9e2102603c6cd10a1301610b862a9807029414d4c01801e002c01b4bd98c8e168a595c63508e21a5a2c8c1a90b210d2e381834b0dfd286e5eb85150a2e2f62403c5110e061bfc1218a1b1656201c321865700c604d409f84fb095a2ec622d8aa8900f144438186ff0486286c5958807027e018c50f84fb012e2ec2403c2430a22286c25484ad09b2110c1db8063071e201a509c5030a021d1a3f9ca13053911b6280846c8c7318e402987f297ff234c449875297fb2f3c36c446d88da15625fdc5a10b3609040e04bf9957a12225fbc1a705312aee3218abb16361bfa5fac9c908e625ca55dc6590e0208fc11a85a30c5618bc1d5845d15752fce16586da97e31b5c4d34bef8dae272a5f6c6d7139d2fae4b98b1d13912fa60d185a097cf190c37f87010b3611040a1852897cb0bc437a4be38d9a26825f0c6010b392f7e2f486d697bb0224042855c97b72f5c292852317b327bc52a87008f47) (q (ReplayFast.packedGroup 6 0x4fc05d4b1187fa2ae23a9c2770ea528ce1c584b2800b00145194b01800a326256ec00519352b2e0028c9c957f001463d4a65800a299255dc00516ad2a9e0028ba4954b00145ed4737800a1cda536c00514d90d2e002834a953b001460a4a1b800a286a531c00514c52a260028c00950b001455d4a7d800a2ef2530c005179101d6002807494ab00145c84a51800a2eea446c005111901ce0028072806b001401a4077800a01da01bc005006d00e60028038946b001451a4787800a1e1a517c00516351976002865c944b00145884a09800a2d9a502c005174d280e0028b009403001455f49f5800a2a224f7c00514c122460028a7c90bb001452a4859800a2a12428c005140921360028a24909300145174841800a2822031c00500c520f60028a00907300144f74835800a280a418c0a302ee016c0748c110e8200aa416c443076d209621a8422904308ec149481f8bd2176c3ca81bd0f3d1dde3bb876a8f3308cc11147778eee1e64387880b06562a7440f8705000a1d643b18a0503722fcc3ca481f85b220123bbc7990e1e202c3bb801705720b8444887948f3300143bb832b00ea1e6440f82e1052208f4380481f8f320cac53b80050eb20a9c154823902822c6c5c580bc8f330cac381800506561e643ac881f174a1ddc3808a65088a197c12082a68f3300141958759103e1ddc00b82b905ca202c3808a650f31207e3bb80170656207c1c482e505c2202c5ef8794903f0cac09e87028bcb17943cf477786561c4c3bb86550e011dde389832b0eee1c0a40dc13907091dde002877705c21d64389832b0e022a24326814103860ab23cdc13702411dde389832b0eee0a3414587010c9a070c1534777800a1c4c1958a35071117965a6801685b300143ac89ef06660b6440586430c7a005c2f288450eee1e664f1879e8eef0ae416e82a901661f623adc2c713c51ce60a0872d85520ab417481c285b300143ac89ef066618f400b86490c96190c319807300ea17941a68845067a0b64154813314ea1daa16cc0050666005c3cf8039006601dc17582e90fb21e540e182790bbe0ab405c814107761c0c38686f11042123420282d910061e645a5869e8bcb0ccc2f2880b05ca1c3c352c7030d27050415445e5969a1e7a139c00504e512de29f83410e1110a61ce839713e90f060c585828497073c12585ac8293031c25a814901c509ce38a8bd684db06a414e42538192038a092c0a30249093e30786f4832f1a0465b41518d4a160a092c39b14a2179202dc30f03560a82013c50b0dfd00960bb80e2803313cc004c4630c51001e0cb8298800b00240038005003210a2011c69306c1006600c8023105a009401386eb055500a619082ac80330064418833d1069006600c8023105a0ae45cb4019804620b44188835004a00240038005004e04943c28789161e1f7452487ed0f2e054442e82ab055a0ba4175830d0f2a1f641ae835b04da09e4139816b02ee05c442c884900b61cb436687c700522134552881f103600642d785ad089a27a43a3839d0b1610c424b40298052009c30085a0824b00240038005024a202c0a8c023105a00940048007000a009c1558151104a0b9c3ca86d90bc6309c426415190622bc441a41258562016e011882d004a00240038005004e0aac1748cc2804720c441a833d024a016c01188190e76300a011c12502a22094011802515962104418883505760cf402d82b3018a04040b4833b096e21444248535103e206c0048007003200143848253180620a43b187970f362a9c3bd8aaf0fae20f4413885d1616156c17989e90f2a2fdc509405b824a3024565884110a2212429a8831106a0cf40a8882500b60094011878b161e1d543cb84b5018a2b7408041259596210442888490a6a20c441a833d02a2209415d881f103600940118019049e209c42e84dd09ca20f441c83c10f0a1e2c5878a490ef21d543eb87971026049425a877708da089c38480c5019e1d1c07f89e902d21ce21e0c85102a220944188835049e302419e82bb00b6009401182b3018a03fc0b4818f02a60f0440c873b0eb50f06418885100b6093c0128151104a008c5658841106a0aec19e82b3018a03fc0c7815302d20334158833b1092209c42e84e51072302429a881f103600240038019000a1c243b58253060a1d6c18687970ef62abc14c87770966065c1e04add82d22b740c74c0998da055c0a88825004600940b08c0898db20c44288acb02a2209402d8025004600140c780dd1813040407f824f8dd6093a603c4730d39300e4288151104a20c441a82bb00b6009401182b3018a300c0804bf7861e2fda113c30f0532089c1ad474b81421d2a601c169031e055c56ec1530eb720c441a82bb0012001c002835d061a1d6a56cc4cb09552b2e0028007001220c441a82bb159512fe25f84048e871d0c01f4acb8d9e32fa552cacb10c121464188835000a0024003885110ca0aec36786d1154a202a42ac267069921460048007000a20a40048007000a1d8c1278831106a0cf40048007000a054441284b109c612dc17987950576214460382b090a31c3428586ff10a21e143bc82990352215219dc2bb0676033c15947bb8622300a3bbc53d078a12ca127c009000e0014127475b860a1daa25bc025004600140828109084f055406e424f960a202a0a8c009000e) (ReplayFast.packedGroup 6 0x7440f6876d13e632ca046c8e5011a238445c80df0e1e2a5445a408d80e201bc0368a7f01170244470808d15da023415c8055117a015c468808f011606f4305820e8123024456a88ad05860236464808d012322e459b88e4811b1b6c47086cf0db62384366805711a2015445e80df07d6204c2178aaf07b62334048808b118a023420588e509ca2cfc454826f11b910be02a88bd00ae23442e28607159d0fae46486cf118a0f6c46686cd11ca235429a833d16a61c22137c0c902ee14d43488c1280ab0154472405985760a6202ac05711a2016459f88e100aa1b5a040c33d03a22e2a02ac05711a2016459f88e100aa22e45a7806f00da01c42e285ed115a322466a405980b2051c02a83db11ca334437f87270d9a237446a86690ba202041ed8055028e239402c8cd10dfe1c9c4668473072a1e740f5c3c707d630443d3405991b201bc0388081028e01641f383b513ce1a241ed86cd0da2238446284e7096101560a381eb00ae2344048808f00aa180438c86ca80ab236404081eb04de01641f383b500e201bc217868901be015c46883db00e21b3c315887117560152217c6cd03d509be0a381eb15ca07ac040806f00e209bc46c8b4313cd09be02b88d10122023c59e41eb99ae23820bcc87506050206040805711a2166c0a3cc3311b1020602b88d10b8a2ca44628ae311c2180430485f111ba22b446a83c707b6233423988630102207429a866918221f3c3fb87a7187e157434e869707de0fac137827904ea10bc01e81eb0e8e16c40bc87ed028e20543844cbd8b6a18aa619c05711a2190c4724b55802202ea5a7c05711a219344724b178cd630ca576c2cb11592b5602b88d10c12023c0458ad495d302dc17382aa95ab06f456a4a5d837a297253fcb05116128e665e87f08f871c645f247a3833a070a3c6ca7f08091d6e110862a8dd70b9c26d80b70e5d02361df806f00da01c446283e509660e44666405580aa13da02bc07100de01b437588b1011a238416b88a90dae1bac04688e10eb622e42c480570b8a178c45682ed19ba2bb2375c6eb11c91cf61718ad68dd70234470875b1172162439e8cd3169d02363668a39117a1f0c460875b11720f6c46688d5162e1b3c4628535078e1e8c26e88a9011e0234037806d00e21bac1c3838915d22f0c19c83150f9222c43c683f68f4728e42c487c311821b3c1ed807100da153406f806f00b212941db838f0f452c5e3ad88b915cb1c3c4724a398f8623043ad88b90d9a235451c88dd0cd223943878ae50d9e235426c83db119a23145aa8535162e2c8e586870894731b3c59147c395be1d6c45c806f00da01c467588e5166e22c43e188dd0b8e331415c82ef05e222b445481d1035228e2662c75b11722394387808f011a3312676c6330dfd1f0e3ad88b911ca1c3c5728ceb011e02343e18cc587120c6c57447c385720bbc4568cc50b9a1f0c2d64a39963228e42d64ceb96a62392674cca11926102a66fc7410035337666e81c6976f07240d0475b8eb622b41618cdf19ca2edc46a4ce78c6e1d12672c2c30b9a338e0e885ad0fe21e346594b538cd223743858b52976f2edc36688e099bf337c46a86cd0eb622b41618bb711c1338631e870499bf23943ad88ad058619a446e8b530e16232266ec08f0116083c0cd820c8eb3083c106819b038d015603680550eb20044110811e8eb301bc02b8759023a088a3adcb310eb6237406f88d911ca1c2c66dc63d0dfd1d6e19e83db119a0244047808b19b61d6c47086cf0d9a231446a85350b8e1c2440987eb153e21a43c188bd077e072c309840b0dd6083266dc66911aa1b343ad88e08d230cf43e48aaf0e761f4c409869099b3079c10243db87b6239244ec3ab1139335e047808b00de01b403886d70db617142f085ed05722344456820f037a2d7616088b096a3023404580550212041c04a80c08ea709c43a9453f8dca0aa2063c0c70a7e12d21edc3db0e1a2d72266c42109e50f6e1ed8cd7099a238466c82cd1152138445e8b1d16a2237266cc4cd11931b6c47047bf84f20d82266c3db09aa230426688c509c622a426f88bd19ae18cc048808d1192160c2988cd911a20e6c46c863d11ba17742c587bf0fb5336632188d899af232437f4cd5904e22c2464c50b1191334e3898a76845708ac1ad4cd18a222322667c1cd0e5103ee08e8308818703ec0614c5f98be11da666c5310f45332e18682a09993047427d4c8788e60e6c34b8c870b15331e3ee87c0998b023c04581cb03a222b4177860f0419330e1a1866f0e1112c625886db011a022c03682b9059a22a4660c1070212025406e47a389e61e8a65fc0b7095132d62058c930819329632283a90c5211841c94ca3865e20e264ec3210605315e4f38c56993708843174c6d85560a9c09f8c6c99330a9c64bc31d063e018a63dc2ab054e16742d0813f088631b6121806293ff188412089ff1411309e10f830304ce18aa60ac3050616050c11a8062982328dc2d54c0985d20bac0234c03863204540a244e989d2011c2034c01888a050c0314bdb9792148451289f517af0c8c3804bc98e061bfc19289f4977b20e41998702977712b42cc82ac974f1f7c2c74ba5816202e40904b97994613da3dac0a516ae1ed424c4b9191520034007800b0fb12e2e15d82b096cf11c42808af496af05d4281855a9637)))) (q (q (ReplayFast.packedGroup 6 0x4fc18444c1940e0ac216bc1150d9e13dc2a484c10976002c23482d70e0a16c216bc00b00661a8c09d813f1162040416b8b9099f3018c20c8a5099ef18ac31f8a0511ab1a8c46a4cf582c2056c1854cf384c60d3204cc15b013203720f7c1a9059e07ba678c28d0bf60832677cb97155213ea675c511153a1bfc3218a65026a04fc674cb9709f62aa42564c5794a2281462b44338742101c21983928d77018c63d86ba99bb06bc45c4a4f890e293a516c5f5036228b266bc1b9055d335605b8ad899a72b0420345618ace15842524cd1850208123d2c7a50e91333612c86c6998b118c0b282670019329636486c1047a0a3a651c00b0071327e007800b001a2192015c06b0e7e00aa149c20d041608e41494c9980c60ecc252429184720a4264bc4d70a3212a2643c3d7098923962a288e48f232bf40648b1907b6140c280802503561e425d6c4450e1e2eb41c2813d13e2018a5d6c445047a2eb40314c8585de0e041c18287027a018a35dc0b305511abe35d86af048931ee194832700c531b605a806298bf13dc27981150832018a62dc8790121313e1918750988f0b3416388ec987f161c642857c98671c0437f8523159529de19582a70e0229dc12084450cbd30863878aa4982b06bc1534c0f8e061bfc3298aca9813011c202421d843a0032600c30902ba04825ffc319062e018a5fbc32517b70c8c0314b538e222d4a117c3c712d508ae117822a979326fc2f1891c80ab01546514bbd80aa30025dcc05518112eae02a8c149753015464c44e980aa13a25a9c05517b52d4602a8bc8969f015463d427380aa09ca002c05500092c0602a8b0095bb015456e4acb80aa2b2a532c05514c92aee02a8aba954f01545534aa580aa2a9239bc0550e6d29b602a8a6c869701541a54a9d80aa2a72403c055100d298e02a8a62950b01545424a7d80aa29f2530c05514c1294602a8a50801b0154006400b80aa002a007c055001d1e1e02a8786945f0154517465d80aa1972512c0551449282602a8a08940b01545024a3b80aa28ea500c055140127d602a89f493df01544f7489180aa224242ec05510b9216602a885890a30154428484d80aa2132424c0551091011e02a8046808701540214a2780aa289a031c05500c520f602a883c9073015441c483580aa20d23cdc309060605743cd4b4780aa01b4005800f001a00e42e14b3f80aa144c2878062967b04ec56b4b37847e071a04fc2d1013d2cc602a8acb0e020904156446980aa003c2344b2984de1d1a591c055037a32242d0844318d91e3e19e89608ed316042c2843d09151a8e02a8c96889b15646278c5e86a7015441c862a82a31a8c0a842b580aa003c3b4429993c22572125c09501ad07b60b28ba882570af40e885cd0352163c3ed87e5146e27cc3b987810b5a16bc15882b5049607b414c829d089a05341148353025601ac3c74af9802600441dd8061038d146602a85190a3a018a576c53115d92bc63848b0d0b592bb63348b230f052b5628784fa959f14d459c46a580aa2a045448ad50c8618f437e88390c9604dc0a08acf0d4a0c2415682b90442070c39682e105ce2bb44d389e313492bb64de895b15e223da16cc0550016003c16c4ae593ae1b5a56fc62f0c5209841114ad58e020c84567ca811512250255fc27718b52a2602a85150a2e2b2c5534a8180aa2ef437f46a580aa0c843528aa6943701543878a1a94230bbc366892f0d9e249c54089230c26284437a48a180aa0ec4610859b0b422284222824100c52a061278933078e19a42e885ab00aa24dc53f892b04e624c253fc7ef0eaa290629a8ac494231c3c49b49ff83a217642d7424f85de1c6412749e5802a107411248e580aa1064031850d021e13da470c1b1177d21160ad884491bb059446cc15d09ed235608a830891a3184427348cd82c2026a464cce900aa080402348c585e61cba460c0d100e522f63618231051d22e60ee820a916b01542108419022a047403189ff00e922b602a860d090e137c658857d05e20bbc0238ca1081622a61c68ab690e30e6c1e385cb1495218e02e852e908b026408f481d8bba0e6c5a347cf8b96171c4ba479d80aa002c55f479988a213f427981370eff10f4297445188a210cc2464735958213f42798137088214ba012c0a305a200920c8c18f032204e402281048d2304fc19b46858b8e0f1c1cd8473188e2b12341c735142116c602a800d001e002c414459187ca14ae204840b08760eea293c045041d139e022820c898f0994036c05500d912c602a813300c5112e341807d0d0910be293805f0a5510a62ee8c86803f007c21440e78586039a207c031193d0fae2078ca487b70afc57c4351909e2ffa137c2cf17ed051e2ef859081c7118c5dc40df898e31aa048c25d181d023e0ce8798811b0264225408b80aa0034005800f0f8d01c602a800d0016003c422406f80aa2a02036c00d1511015e609899a80ab02341a8808b00aa22f402b88d100da181c30586030be623845e888dd13ca2352036c06d16620232036c05711a201b40d181470b3901b61ed88cd011a015c46888e500e201bc036808b1162015445e8a4111820aec04788a9014605dc58c877f0ec2038c064879c811f015c4688055117a290404584e516a20bcc4568adf00ae234459f88dd011a09e4038806f00da022c45882bb0ba6) (q (ReplayFast.packedGroup 6 0x127c3918ccd0da60d9e1a6816102ca131216bc0bb093e038c22085c5156e2ae42cb83f507f617cc305860306ce143403182d70b6f043c10c862b0c5e107c34442d795da142c3518ba91a720ab41b5872105ae0be21b3c3670b6d27f603b86888b6f2bb40878b110b6e107c4fe862e8b6f043c36984c502c21e721b3c44111b22ea4297800506da1c9a1b1c85106462a7216bc0f50b09038e05d844106ce165c4a4810f01c6127c2db85f10c12181c62480490a0e128c1a4834f02c2055c36783630202250c482891f1276251c49f88eb03a214d45d040e3802a0b5c0718165001d16de4a4810f0b6e351a588c4eb0c52118c344449f893e2c426a3c94906ce043c05d85c51a8e14446884d4795722c441fa85f3069e058426286d285af004c21082d691231c3c4484d418a1a018a69cc6d30a8214bc46cc14111b10dae1b5836d0b09312e0d0807491b3050c15646ad88c6003a1b3c949017634e41b345b782ca0d3a1b3cc4b129202ec1b386ad09460e8c2db8b3f1a8201ec03c8d4711b230126a4c2350c5d203610b880d001916de30685b69a8f05846a345e58bca202a6a3c15d1a87026c0394c4b929202ec6258d3982ca13ac69c834e9897252405d844118e2312c1fe84c502c23502625c441077a3164289849f189533361338ccc98f331ec1544367888231641b383b698cf1c6463c4c4b898a211427e47e780f6057455484fc8d5b2b0455b836780260b5e27e813702ba047a05dc5c501760d9c6a18c4b0b2e043c3f383ab11ba0ec41d986ad1a6201dc69a86010be2122c344862b0432018c37082d70dce153463384a88d5b043c50a8c5f09ee01dc10c82fd0c56091435688d98b6a1a223f3c3671896043c6a180bb0b8a23640b28d310fce181c1d28d328fcf23640b283671896043c05d85c5176e18a4231800f0fce34d246cc3671896043c2cb8d43017617142668a1509e6236403b8419189234fa69ec6a30559312e6a18c4b1a9223746a18d4b1a7a34c41b380bb1a8e0e8c4144d4798b2351a6a5c8dd1a860d9c05d84cd142a317c279821918b218ac03a80770b8a351469f4d499a860d9c5608d478c5e0c0427d4d458c1a17f43444d4391ba0d9c6a0c10f069d1f9e30087e69a7f1b5c2344d3d821e0d9a69dc2cd11ed34e6133862898971c1417e8323064a312c0314d37801e34d60058d338dae202a698c00b08b6332265dc36d19752ede21a838f07690d9e5db83669a5f2aa41c7807686cf253c38286ff06ce0d22525c3c71495278e4f1894a9a5b0b9c1544d2b87f610ec24441c5838a0912694c00b002d349e4ec82bb12c5346604b8d1881af0fec21d83bc817702ec46e800d021e035a692c5971a4534764ec86da81af035c5dbccef05fa1c144e640d781762374006825f00de035c2cb81a081af043c03c80d700222edc1fe84a91a3233ba5dbc0bb1552005468e83b681af02ec00a80d7176e165c691800d0236059427a8aa9083208841da862b0be6180c3444d2384c6348610d81a0976f035c05d801507762b041dc8061193613cc0b2800d00de086c6908613139a2a645db4d219936347e2e28bee81af02ec68f859701ae2aa4087800d02ca043c46c800c821f099c12f862a81af035c08781651a41043e27a810f1a430034037825f0341347e00a83bb1582347602f80d781ae346e0b2815d09e9035e00880d69a3304cc08f40bb80f602ec03e834e9a030414083813901812fb642e870481af047c27d40bb80fa02ec5cb830101ae165c30285ef17d9035e5cb82fd0e0a02ec00a80d70c1a0edc21a8d1481af171406b845b19362fba2dbc5f90da5035e05d85b7002a1714279841108b2107c1db83fd0bf21844369807b0022131425480d7016e2bb65fe89ca8b6f02ec00a85b70c1a18041dc45b7817634042f785b715d92f465e886de95db02ec68080150c060ed421a85ef0c0a165c03e8aed09f1345e49b882712c916de2a386d2817701f42db8b9706021b3405d85970c122fb205dcb9705fa1c1405d845b1a2b326c4e64c1585d230522ddc2e9054d02ee2db85bb0d9a2e5c17e8705022a0c0400a8011072a13cc20883b700c61b3c1fe83ff0c2612a405d81b31a1f26fc45188e3138e247409589369a0b266c29a89b486d334144c84295932e14d44d840bb80fa01ec122829506d20dbc5c98cc1017516ee2db807d002a16ec30385970be218241da84351a1d344e4e183c712e9343e27d8aed86022fb22ddc5b7002a0eec56083b900c210ec1fa85fd0c2616ec19c84fb0602343c0e48a9913a226fc4e3891d03a22bb2687c07d17db07940d045b780f62fb42cb85b7172e0ec41d9830105fa04540d080630b7233cc12282870c3916de5f685970b6e151c22d86d309f616e418081a08b6f2fb468785b70be61b4a688c6d713a516ee64d844b08c916de6878597002a0ed42dd8435193613e422583010b6e0682687c59700fa005427984f70da2104418083b50342182c0f24d0d933214d44d94d0b850e09125f6cb9705fa1c142e28bed13a634265a689be9a0300541dd8ac1077201846804d078e0a1bfc18d87269a0b14d44d54d01993613cc27d8547060234043694d03854e0ab417380bc9a0317fc67f81c91532273267fc5b9034133f65fb87048b77165c00a83b5086a10ec27c846506020f842dd81a099f70c940314a07822a) (ReplayFast.packedGroup 6 0x35e4046870505ee1d4462f47d98d1235142f88c5885ef02346bc8b7f05ee1f366648828832f347c6bc8ab7011a17140cb87cd011a35e468f81970fb217143fa8cc91a651fd60468d7905ee065a3eccc9b09e22f7a3e6c269086a187e13484f117be0c2c10c821f00c604fc0e28d4d1a6117e66bd82f789e20c12134c4fb05fe18ba0cbcd1f032e35e404684f309ee317c21a841f043209a41b383030432046c50a823f189509a655b8d1f1af2317c10c84f7023613cc20f808d0b8a0c0c50a8317047e09a45308bbf001909a65e8880a83ff076c13441c997a2272a0e2c80b16f61fd20cbcd79011a07243e68197038a0bdc0ff8221001a16e608d830a85ef17e42fd8d3883ff07240e281ff0bfe31646b441ff839207146bc8ab7011a171430f83fd05ee16d40ff862b086a2b04278821900c612a409f830485ef285440587f5002e30e43ca41c5839235e404681c50b6a29820e2c1c91af2065c2f985f5009217bc3e68ab7038a30d437f8d0706360c34191832505ee317c03185310ace15bc2a08545076634c44588c9f198221841ed87d8838b07246bc81970bea1f3455b808d0b8a07140ff843509e20c14185823500c604fc2d881631a8507fe6648bfc838b07246bc81c518bd07266bc8ab70b8a34540ff85f90bf631641db8cef199201840e48d33139a1c1417f8cfe83ff34546bc808d1a7a33bc08d811d100a16e42ff8cbd03fe341c4e641ff83ba150c00681e1043607fc6c345b999de045430f83ad00c60854181823f0b72359a69ecd151af22adc2e283bb07722b0403085ff199230f427981c9100a07842a18d071a21078669081e1001934566bc8ab70b2e17d469e8cef0766046c08e811500c616e46b38d149ae30c8c3824d67842a068268ac0771a2934f62f985f5009235e42f78597156e0ed45db805f199213ec27980c10a621b442dc8d6b0dfe1c1468385670e2a15bc18682ff05ee04240d087d910c21fd41ed88649a2b17142dc8d2117fb2ff440541f983f209a25a2cb4512392f7e110830a956f35e40468ab717be11042518b3f17131a8c5c48d3c97bf360c3738ab7095202c46b38d791b06362454c808d17be32f43678a551b0635e455b8a991b1202342548bdf18b234525efc0b101722f7a6b3cab71b06135463780b1017202346b38d791b122a645ef8c59076e32f461e843b0a8620a4006821b06060c546b84d898b2e0ecc3748ba89a5f08546994bdf875a1a8c0318303042a20a255bcd79011a34bc2208ab715721a8c3038603060a04745ef4d2f9af202346978cc9153234544144d878b6a09a26c2c11b0a8a13d26c1cd79153235aa690cd210019360664d80771af535fe2a18d7d939a35ee3148d570d112f7e2cb860b075e1a8c69e8303060a12c410a880b0f2a2f7c00b4d2f886a2b04351859706060c1469e811d0962086410a8d2e9af334ac675894f0fce35ba5cdc07d173535de6a384a89aeb271c4df89d1123a25946b9c66919c935c63708c3e99d734ac4a78d710dc233aa6b8c94f1a56181c55c8d6f8dc21bfa68ccb1512052aa66a38cef155201ec68c4b2d9aae00645964d6d855a0a9c17580bc9ad72b8c4e94b49938e266c4e889b5169225e26b4c5b50c511af635e83869acf135c65f4019883e00626b2c27f0489087610e8c4a8013107c0044c0b981625826b1cb9f09e5358620f854309e5312e31584c718961a226afc99515d623ea3dfc95d0f7e245240dc13f103535765ee88ca96f30e041c282ed16f1356e0ec8d59819a103a5f6c6ff17da1c9a04ac0950069355e31482610c5d35560d682049aa7262c49b8ad31201046608c80729aa306e41534d4f8a8a150c0064d4d82c6026a6a5c5490da5351e279888909f534e662c861b0cea18a269ac99b138e2b144bc488982be3462213c1091112109c0824d2b8b8a349636b894c997b31641db8ba1888213ca5a2c1a9126d1f9e2888ab68e47141c55b40e3939219a44e040bb85ca0aa2046c0e30e460c0404680bb0fce20344e64aed8a861192406c32316891f9e42889cc8e47023407180bb08821ab439187e70b2e17c462485b7167d1f9e39180bb0882023435680e307760edc59f85fd0b6d1c8e05d8441011a1f9c2cb872318911f9e05d84410e460eea356c6010c1a0eda046c0e3011a347c180c38f0c5e043c4f3830109fa0594356473d801e16d423247238a222732390c2c1125918764ad882712590ec610c862e85af1194007408d81c602ec22082d70a222cfc0468367076217d41efc5b713990ec605d82d7088202341b38b3f01c617141db85ff0b6e2fba1b3c6050c220eda046c0bb05ae2cfc25180e30882171404683df068a0d1c1b38597076234f430e8aed0f9a203469a43df811a02ec16b8b3f0a0e038c22083670762187436881c507be127e1a681650fcd0f7e03e80791a4a1534577807486cf02ec07182d7167e14440468617139a071610c8cbc811b02ec16b8b3f0946038c22085c5011a165c69e81c5062e0a2c122821915d9071605d82d70a2202342f783b10a0e127c39181c50da60d9c1ef834c838b01f46958ccc811b02ec16b8b3f0946127c07184410b8a31c41db85f90e420d141a383170516071404686d2838b2bb410c880d0389023659f83171a7a1cf4119830909da02342624721817611041db85f907f631c416b85110a0e))) (q (q (ReplayFast.packedGroup 6 0x25924f8c31713e127ae21c844509e51b7659f84f68c3f34c450a45f9801a08922dac0d70b6a347c2d185ef06c617e444a860510a230d41928063083233246c04605847e16dc36e8c348bf3181435488750c550d8e1b186fe8bdf2a640df88508b6b035c2e285ef139a187c57185b5001235ec20c84f113d617e4351830493d7043c0b284688c3f326c11088630832107c31581b500c61a2408a810f17bd16d644a85b5101517e60048d7b084213ac20c861f0bf116d608e873d142a13f42db810f0832107c03185b50015225621083930c5211846bd4863993608840d0841f0c560994344480d967e12b23ecc3d307251da627b84f3022a1054031473d823a2854646830509fa2cfc20d8143086e14ba370c9eb00ed1aee06b85a28bfb0c5c5c68d668803160c20085808bdf273424883fb0bde17f46a584688bfb17bc4e6860501ae17142fe85a3036e352c24883fb1a6d1ae617186ba8bfb12441fd889513f218bc27885fd02ca0c2a2fec00d001622c459d87948bdf273424883fb0c0a035c5718469023617bc2d181bf036e13dc27e88e5167e10642108bab0a5e202c2dac1610b6917be1fd849108d2046c27b84fd0832168c43a85ef00c6050c18445ef847e0c22234c00b08d116d60a0809a89db106c62f44918cf232da20dc5091a810fee20f86770c510eee28384a485ef08fc59f42d78836003a0fcc06110c50716182830904be08920cbc23f066d035e04686cd01ad047e007811b09f9035e04680d7032e35ac28888510b8a047c56086b8823f065c6b58851064614442858517011a13b422085ef0be62a742488bb7076a1c9c27e838d17fa046c39e40d79af2347c2da89e6811b1da404684ed038a065c22082f7077617f456084fd0a2e004c3708197011a1da44068850811b071417b8ac1032e11041dd84ed0ed213f428b80130b8a023408f807b07f6071417b8ac1032e11041dd8769011a21444a489f9046a27da046c1c505ee2b040cb8441077613b43b484fd10a2035c638808d06460ec408d82d70c2e112c232800f04fa07e216bc1c505ee2b040cb8441077613b43b484fd0236214419180d718e2023416b87008257227c46f89c5123604ac4de42d78d520b5a3b4c769038a065c22082f71ad617f41dd8013158213b439a84fd0a1a1b823b4c1c5032e110417b8ac109da1cd42868ab68b2f06e468142f7832e110427681c505ee33ac1c785970bfa004c27e81370dc3047c03d8d7b12911abe37386e10ed1165e17b8d2a87f735ec5f742d785ae0c0a17bc1c509da065c22082f70c0e2edc27e813700c60ec44e683230dc22a721fac6a31ad90bde3578597038a13b40cb8441011a35ac42885170a160c8c54e87270fb22e6c1fa83fb0dba112c5bc83a50b8a2bbc17b4b9b976e0ed424883b1071a112c27e84650236003a5bccb9b08c90bde69f811b05ee01ca35cc3b117dd1abe2cb81c509da065c2208603176e0ed41c684fd026e046c0318b7906462a7435c86a905ae1aba5bcc1c5032e11043018bb709da13f409b8ab780c60ec44e641c988fe2bb20e2c4ed032e07142888513039235e4009838f09fa047c03d8d7c8393065c288808d156d07160cb8511139a0714300860d18b2065c2888b3f0762253a0e2c1970a2202340e481c50c2a0e8c6bc8ab797b6273236ecb9b07610b5e10882d686cf00e401a84c48393065c2888b3f094617145bc81c917de27e411a82330db907265bc8197088202342e28d79156e0d9c0e48bdb967e08645ed4b79832e07142838b3f09da02342e28d2f071e0e8c27e861b17de0a2c4fc8b6d046a2de2697c197167e110404685c51af22ffc1828303023a34ba0e2c1970a2202341d58d79156e07144e68bdb967e18bc5cdc4ef191907161d58b3f0882171410a8bab023a07122fec6010c1a0ef2276cd330d9e13b22f8cbff060d13b66a68d33032e13b4220808d17b621442858511173617c41de85fd1622350a531c70f14c517c60cb8bdb0a162e6c6a68d330be22c444a4819717b634e44284bdb9a9a34cc0cb84411aca2f6c5cd8d69077a17f458889cc9ad334cc3668bdb032e2cfc6a68b9f139a065c27589e70c5a08646bc4bdb9aca065c275872317b633fa6b2cd4d1a66065c27585f11aca2e7c31489cc9acb34cc2f88d4d032e13ac6bf4d4d832e34cc30084410c1a0ef428884ed011a2eac4a74d4589da2eaa6a1cc8d129134f64a5894d163a24ea69cc4ed011a3232699cd2b032e13b4220808d175527de5b687008dbb27dc36e82ae93ef274c49b89f712c90bde10a830a832f0bdc6b781969a2b02f44424cff8a8615140074cbd862a0b9461c4c4b84760c0a61cc30304aa0e025fec59707521f665ff87d900c52f6e6ab89cc874f1c141d38bda97a32ffc18146dd85721b744e948fb862e1f661088d648ea30cf44b141f9842207e412246ad858e0b2c4834197832e0e3c0f089cc87fb084418142f7832e0e3c68f81e1987a00646ab800e832f065c6b781e1139908764ca83db11f507860cb8d7905ee0ff450a84f309ee317c08d82ff047e10d4356841f1af21d440f0821c8ea310d4356841f00ea1f6431543fd832e35bc17b8d7904d21d440468d79156e10d42788ac118b22ffc1fe84a90feb04fc6474751811a35e40cb8ab70c0e09a45db843509e20c2c5ff82190dce323c09f8a6c85ef) (ReplayFast.packedGroup 6 0x26f200fcae3003e272a095c50b069502365248ac8803f2b8c0958d6b003e023441c864b048e01544a685171ade317a123c727129a048e41c8517018f20d4381408d811a031c6b5812b1b2a1d9c42e40c7803e04ac5718d6b0e4e365c6cf894c811b2b8c06b812b1ad616d430b808d0fb22532046c01f02562b8c6b5872708aa253200fcae3138a04ac4e7866905b224d400f8d6b0b6a185442286331072192c59080c709a631bc1dd8c37015e0ffc1d18a59101602342988709129a0ce45ef40c7933220e409186330aa223fc46f889f10b617144c480c704e6258a063c0a30e560e743348c030f821fa43fc80c70f061a6412382770e8a35e40354c0385a2028c52487791592016c2824b218a8234bc4a648459ad6142c571812b0b6a185406b8b211b321c123b3c41916591cce228848d08ae18a225fc21901f5115628a8bf70e01007e571801f1395067e12e819f03cd007e57189c50256273c33482d9126a237c44f885b0b6a185c30a8d6b1a3e31844d985c5097e34344cc88450c6620e409185170306115426d898916b20f2c1e6894d18060274395801f0f821fa425a8093943a1e0a00fc39d0fba16340d5801f0e66033404987671826042c557814b1b47204c38444559a3e35ac57189c5097e211441c81830a2e192c31989990b6a04ac30b861518c234344e7866905da01142e28109020e027405a898916b2253439583bf18be0e5420284551b07058c2a648458b6a04ac30b86151ad6318406b894d1a0e1f6618d8851050e22546c144bf8b6a04ac30b86151ad6347c63082ed008a134425f85b5025618542688ae30c2e35ac68f82ed008a035c42287d90a2a214442e82871b06253225fc6491072145c0c18109020e02d409984be908b1c1418d885d065e106427d8d47108a041225fca69091a13ec27b8ac1097d36563828d6a98c30bb4022850b0e2a0624270840118c215146604d1f9b2a347a046c5c5011936864d78985132a14d457a84b716ae1c246cdc33f08d536566b585b5025618545718d951b361c9c4a688351b3f2fdc6cec5150dfd366e6cd88351299366e28580d7164236665fb894c9b2b04ac5718d6b1b2a1c9c6cb88390a2e1c0a6cbc7011ad536566b5850b1b2a20e43258d971299023640988150fbe1fac5a5808c9b2f045462f85430a8a11a410f83089b2b35ac28587049aa314d4593478d816a31ba046c69708ce1714334808d0f192dce334858d0fb61f7451b87f90b562dcc34b4cfb90721c1213ec64b009609f41a9862f08ba1a2216ccd6b0b6a04ac30b8ae305b233ec4e582e10656354415342d995c6272c571812b1ad616d430a8a890e4e365416c894c9aa30b840d78a2906561c1432488390c962ddc0568d4708421dda5bbc11516ee113267dc2e10656354442842d98a16017c6a1805d19f6113462f825f0442150c2a282d8882b104420a83e49b2b142c41c80d70e0a142c5408acb0df22c862408b2095132a245404d938372018a668cd5100c51f2e0ed8cd08a0b014c3e58504840b01fc1024d918a1212042be4a3b94761bfa6c7c4db197d363631f8d329b17070c0ce861a9b131c445794d8784320c226a5c50b0dfe1ac63588d4b13e935be08a84fb08b635bc1824ce984be0c12232c411088e1a842324c098a22280466d86ff13ea28ec09a8ce88ad315a40c48c0899c304d427b4c81801e32021f7cbff068a0e12095cd1f1ad62b8c0958ce1129904ae0958ae31ad625341f78d2e99c318f406b8d8719c2017c0308b210d5633e26c3c85109d60ec21f7c2890c7a31741918d828113144425240838112020c46183c707dd34fe2428d3e84df19041374d83843203ec40581ad835a085c1224d7f85da06241c44d69884221e26a5c13b0b0534ce20c8c9a9a5710640a08062919b1cf4466800a98bb10841fd8491023d235634980628d53045427e461b889a1064317444d91aa018a14ec4851a6509be18e8289043206e4122412b9ad604ac31e8d1e82572b8c4e58d6b01ae2b8c2da861b1a9604ac2888705095a04fc0318323129904ae6b5885915c625345718d6b0b6a186c06b8d4b0d5224d46bf83e70d1a34ac4d9891b18ba26f40d489631312271446f885b0ea204ac0e88ce517160e7433887850f161de43eb829d04de125422646a99596350c38088510d52086460289f91ad135fe42c85311a56343406b87d9129a34bc191821901f6202c5bf8c050612046c42a4d7d99362dfc20c8bfe82db014c3a387b102d935e633883cd0b5505b64f4847702d935be1a2834708d135a607d880a9acb2cfc62f47d988421f626a6cbff1a6d33865fb8ce0856b002c15a4d4b8c7a10642418515088d33ee69b8c4f19f5350e56587049a831a8c69bc3050606045469b4d3f8c7e035c6994d39839e19cc2d64d378432018a699c63f083214242234d31806200bc2d74d2f90a2317a695c50b0e22336a590c419088d0eee26983ba811b17141ca8b2101191e8e11987a299d7284c0ba855e8543029418882a082a7054c098c1310315239e1e9803885bb0b6c16e88e6996f02c42564c7198e232da2dac5b51a5532de0df8851186931c611f8643036e2b2c20c8ade97fb21443824bef8a8a13da2dacd6b0b6a190c68f4bdb81660aba5cdc2c112452de61608924901b02e44064b3b8596241255bc625061127de4e889c716c2)) (q (ReplayFast.packedGroup 6 0x2ddc03148cd823a23322b9c05d09d90e362b9838c8ad315b42b44107820e26aa590c34518711bf637e8bac916b189445a48ad8e3222b2560c06116611ed628187b4950b0d1465e4a2d8b9a34e2510c061171127f600a8a2c93cb2a145f3478d89ae1e32412c5a501c51db614b8d268ce701f44f2466b871e209229bc243177907563a3874513d20754394452785da149a1ffcc53004108d6321859c83d714dc0b7855a83ab19ac0ea85ac826b0cfc3398708825718ec1fd403b929e04ac3678235129e252401d813507fe252c4a389450f9e07aa1ffc6430b3628842ce403b929208d44a7813500762a2456083ff05d6116442886fb0dee0aa415380a9046606cc4fc862b00ea27f21ffc94f1292286c11a894b128e250c49f893911d619a429a8a3d164d00ee4a78949143608d409a83ff0c86166c2ce83af03461ccc590827d09ca252c43a862b0c5e199c22e8c93081600ec4a1893f1272241429a8279164e291c4a3891f059e174c3b681f29643190c2cd859d03460e5450d893d128624fc49c88eb123e14d405182d115a6329c3de84ff0f02332c61a43ff929e252450d8235026a2c8413e8945128e24e41ff89049643253c4a48a1b1a512b063218c710b3909f613e86430b3616741d781bb10a22c8213ec2f309ca01145b28a1b08b2145428b88510df61bdc13e81ad0e662d142068ac10c5d116627284f308a211626a9c92b11d2352e0648c129a5f10e432f48f7837e16723f3c8f911ee171c42285ac846b253c09a870b12923384079c63d0e161c0466d8851046a27e42858d2f0d9e08ec54983e50d8619e411f87e71a962d9427281e50dea102407980f70c5e0684277809b0065352e3858cdb0a161b3c42c8d289a5f145428b885113ea1c0411d86cb15261222694c943127e24e468fcacf11d5338663c864d0e6d176667085d90ba22462670c9750ba62422620cc11037a083c105828103cd30460db8b4e8f4f19a42e887a6885b354c21685048d07028c15f8682918b139446243f98e32093c14683f90d952a762718a9c97cb138c17586f48263160c09884f4955318ec2cd859d176e310254ec2f30de9293e27b84fd08362edc328859a830b1c5c26f84870dea16142be88c9030a106c424865d04721b2a510cbb713d7355c047862e8e471c5c26f86f50e4623224d5c71b09c62f921c6c575071a10324b6c4f309ee2b0404c84df008a11d42bd840c88b32b04201839108b20f92391c717090e293c2be80fd19420e36205838d0e45232638b84870b0a15f409e841b031601ec03c88c9108f1b2c36486410d151ffe146820d041e066c59b81c7071209043ff4579851a0834107819b03ce099413186c90af20e1a358c23f00c504ce04b81330179186630c86b10a5d186622286188d63050c09e83888d2728142978619887a1b2a27cc3290d2510066828d34826b007c4a78135100e144437684a909ee129409980d710722aa209ac01f129e04d4200870d0a162bcc37f8ce114c910064a7801f026a1b3c44886010c12181c2e2894b128e19a449f89051276250c49c83c708e609e460887f70d390d2e54e8c79159504d600f894f13d60d2c386850b15e61bfc35882430c322c2419a865f026a04ec27c8583083e1004245461995e6142c510885c8697007c367834a87ff35cc4a5434b803e17141a586130c1e251c4a581eb12890d2e4a7801f069618341ff89471292286c4d543ff8c32270a1a5c34b128d07ae33483ff108e24ec1cd847303d624fa423c847119625b435e898e87ff259c4bd897f14fe0ffa30cc01f069618344a5434b929e007c30c870b0696352c6c4434b803e253c30c870b0696251427f8d1e899f0e6c2674d1f927e24f449d8d1f128527ae4a7801f0b8a27ac6cb8d290c2634bc6b789469a5334a44a34d97803e365c4a749eb8e1a142c57986ff13d62b2a6b7c669127e24ec6b789429b2f33644a5412b8e1a04aa6cac66912a225544ac8d6f94fe2a7a694cd29129129de66c870f05ca29da694c01f129e336450d894b135725144828d73127124464d589111ae6256266cc70b154221446074c6190be238c4e889bf12f2266c35e8b738cd227425a4c66913752d1603f8213009633623b3c76712012c5e2228664949726fc5a28b72946f141c3dbc4d509491ea60068d288f4f1fac54f897a8d7b0e6c54f8a4b0fd218dc31a8c608a6726d44cd89d111c6228c42f897907360f1c239868516921edc29985370f521e9c3ee8a371462162c54f822d162d18560058614884f02dc17584dd084d041e38b860d0c1e0124178818909c6041c2c28cc102c21af26b5c18909c6041c660816107052a461cd82a9054e02740d18a909a8f066c01b4d2f8d9e007a68fc53514153186524849718c2126a686c6430dfd31e632b8d9c98c304b42824c03857a24d25ebc1bb048929ce5398704964330d427b823f026a018a571c41b09e52b2620d88e509e5296620f8878941b107c44c484587962872406c15702c2041a405c2e118f11fe620c8a0c8fb30a1c1bf476793162b2449b472b90a219545eb4617940a0fea041c8d3010622ea30ac00d001e1e7a2dac947127e2b1449d43ff930625ec54f896684a705dc12943bb85da0e1a0f0c42103c10b6602e880c81a7034c01a42478a221c0c37f83211596110c21c8d470959007e2da801f15c6) (ReplayFast.packedGroup 6 0x760a7800100ae04d400e884f112626b429a87b5004a245413c85df00b602843e987fb03d62d9c34f866f0cda07e2050c39b03522e9a02dc9150bbe09e40d482cf0a6a1ed44698893109e02843cb87d316ce07ac337866d03f216343ed87e30fca2ab452987610ee61e040f9816f0036028c0a4805b093905be48a82cf11a6224c427873f0e8201ac3a3816f061e1efa0fcc6370d1e0d440b7855c83d7204c3fd85df04f214d425b87090d3a2bec19f863708d502862ef827903520b3c3ef876f0ef6051c13681f30146006c5948740804b26b429a87b51126213c0f4802508e6177405087d30ff6204c5b3855d02de05b4337866d06a209dc31b869e82db1c241ab869c81430e6c3ef8b070f562abc569849b07e23144050803f0e7e1ca40d28a30804b26b429a8971138209f411688f8803b1b5401d89fb026a171c0a781eb003a05b429a86690f6a00943e98d5d032905b653887b9151900962e387df0ede2a3401288ab059e0942012cb0f0b8e14d433481f916b100760a781350b8e07ac00e80250fa614d433487b50d0a357441b8194804b171c3ef87ab155e1fac5468083089e304c43488450f0500760a781350b8e07ac00080570daa05b43e9822b04fa14d433487b51aba065400e8025104500ae16885c70d2e1a642a98271005508b60648025804a31d425a422b8ff6171c0f58825010e14d43da8853032905b61f385c70fbe2abc546816d04fa14d46098669155e171c3f5844f03d216ac1158bdd0faa021a115c7eb03e21f9a0b6c8250a6a235c55784b50fd6171c2d583cb0b5a113c3ef8a8d143904d60a7800113860a5409a8919035217340b68ac5198e28c20b6c2cf13620a543da88db10ae270c0b687970fa6204c3c78709045a08ac31c842b08622bd2116c5cd03520b3c1e7886d0fb61f8c3f2830f155a294c3b9878109662f4c58c85a90e8e337c0f7416d8b9a06a446d88570fbe2c3c3f5858f1af20e5c04641358002053c4d882950f6a270c46d885703d21a443cb87d31026272409a8d130f9e25d4259839b08da1f043e287dd14921df42c58a3115a60fb41168742826b000414a89c3026a226c42b89b100ae0f9c3c787090ce209f447e817715b630ec187816c84fb184c0ac827c8d23236c42b8477961e2abc22ac4b303f30f34074414f800225ec4c1897f1302261c33485350b8e254c45f883b164e204c58787eb10d235e4074c3cb011b0cf415d84c0805705dc051808d0ab61d7401280e9029e00aa0f8cb070ebe1dec3ff41eb806200b401781f083b3115437f4057926e00044da899b138e262c4b2885f1146238c5b989bf13a234142e387b516b206541e683cb155e1fac049805683af108408f41958b8e2d641e687d30ff6204c5b38135096e01ac55f874482c707e458b40018daa00ec000870b0e562d42000c93702c61b5401d89c7131626fc4e6841f000213fc27d81150c2d000668288e31146217c4b289b513361a340004163926e1b5401d81950a9a057c0b181650a621a344cd89b5138e262c4b2885f1146238c4df89cd00022f7c27f8c3d084229540f68c8d0d22026a0cac9370daa00ec4cd89b5138e262c4b289bf1a0a273447188a310be1a3419e800109fe28542668829032a04a440987090cce29f402e8c5e82530aec5878aaf06762e2c1598d5b0965000615d833d1416075c3e988130ab207ac09a87090ce201ac3d7847702521ecc4f98d89000213020ebcb07161e2abc60c833b171612cc0ec81d68d53107c3548616901f01e408d84f709fa10dc40781f90a5e0c240a088cd1b32109400a82249b33108411080729b2b137c30386f49773247c4a7850b0e1a2a044a44a778e2e137c24386f5177232d2459c2e90c122c8a01dc03b129920be3058b2284af083c105825703cd00ee6ca803b123e253c2dac891143629da01dc9471b2a247c49f8943127222cc417803b0a6236644a58669067a1c244098aaf0fd6304c57585b5096623ac1e683cb02b2287448285d30b59366666c894e9b2f18cc3614d9581e625326c4c9f3155a0cec5c584b303af075c2074d0d8a161c346864d7385de184c37a47e18312138c66041fd89be1c5c30686f5090e1f84365859d001a08e40fe81c09adf18f44a442f585ea1bd2648c4df1921356626f8487049e34e60238cb49a5326ac0c482f109c62ef4307804919811c76177871d049d1f8638b860d090e1f8265ec28319792e8e38c82ef051a2dbc2a6816517452bfe3648aff0d8503ce4a380f31a4f253c50d8948977b0bc42728cb0927b002c007893c81e72ef429880f3127e252c49c8669116620bc19e82bb164e204c5878aaf06760ac415984b303b2075c6ac415989ca01143098bcb0a9a058c0ac847499db002c007800d100530361ed8c0d15f924f6006886081e72ef4298893f129e24f43858ce1128a03cc2da893b0f820e6c2e58a0b0fba162c27f8cec81e7338430680f312913386385860119c1332e21f848c997b183c3614c39850e06ec2934c0f875e018a5f3c50d157522a620588a908192ef601d894c975b0294281849897132f4c5bb87471426029424c4b778c6e06ac2c646fd8dfa2e62550c5cb153d2096346882490631c445508a25181d130615980cf019a13023ffc2d1106105b65ee816c8f230afc3c846bd8bba1af238ec71d0ffd2d162e38d949663))))) (q (q (q (ReplayFast.packedGroup 6 0xea422087cc80af000436a803b0042015a041c6450832355c6bd8b2d16220fac27e811d1b01015e39289c712ca2dcc682802b10262abc57584011202181c1758b94804b1914226402186960c8400e80210dee145428b88510bde35b45d4811d01f61bbc53a8211093e167a010c3211532299432b8659022a113453a8c8b0436285c1a6401d8c8617bc001c5a301ae1672000c0031336000c00086d5007633844ca8643003a0d8c37d885104320ec42db84ef060d00763218c3503c200945fb40078ba2301a001c001003a000c497895d0daa00ec00389c70cce338407186430c5218ac20c82190041001e4d689c719c2270c29a87b511a6224c4278d51067a0aec4098815102e2064583877b161e2abc5a587d70e760cec5c582b309662d9c11380cd0e92001c0e982710e62015c1c58496800f234c42787490966224c1a8846b07922c2c2ac873100ae0d64003405789fe0d6c1af830d0aae1a6c38240038daa00ec000800300ae259436a803b0002000c02b866716e6341430089cd175e024c31d812b092216744f3862b0b620ed443a880f02b22ce448040578cce3384071864300ae18a43158bb704320884420400380021b5401d800312ca256467089610a6a257c02b89510ba22d6a02bc6430c0e08d42cd83af0c0a00865fb8bfc8007008400188131aa100ae6828b268007000436a803b161e2abc3f580030106015c48385d30056258202bc5c512b229044ac8951010a139417981590a6a304c25980c5077e257c02b8475025633844078190810b25646a588ec8107256445b8833124214d46098ac509660efc0418907039a0af406781d1019a0ac41a1840e8107254430380c5019223b402b802b99c22592001caaf000200ac3468003125614d46098ac50966031449183bf0c0e02142e980831205021634687eb1a322abc4958535158a248c30384b3077e304c062808380ae354a001c6d50076000c4fd405785e60114272847518fa102c0c883af00f61232001c00305762abc58785351966169c25940038006008636a89fb0075000e00e80030041006e39f87450036069c0f94021960e29c43f58b0f05762e1401081d119650086455808480071fac54f8001003a00ac0508aaf18c62c1c5388bad0fd61eac587858906762e1402b84ff0a02000c24d809d0042020c042c535067a04a2010c2f3008a056427284f701320412001c7eb170a016424a802100061e84066874f0eca042a02bc7eb170a0aec3048aaf18c62c1c5388b0f0b12125c60c839500b2027c001808518a6015c3fb8355148e04bc26040a18ebe028405182d104a502865838a71155e2c3c453853508a9027e39487a100060ffc2388b35100101661e585aa80af1dec5f4805880570004015893319c224da015c01d155e2c3c583800114e2015c5578b0f0055024e3008c4480b70454185405799c2236c14a84548057238c6828454803b00044c1801d0056204c33489531aa225fa015c001130600743348001003a254c4c5802b12fe260c2e9890b1aa2206439d88170fae1e9c4b385350d1a249443f883b00ae23bc13e898480af0b440bb855d0d2a0d841af830f06220d046cd402b92a61fac5878983124a22fc41d8d7901d216aa011cc7917ed00764c38ce113150006000801d115e21bc415892f124e24944958921125a24cc2e38c170a6a2d6401187d316ae0652011c3cb079a20ac4578022803b000400e89b712b60da45a4802b10262c9a015c991119e212c23b89b6803b053c000801d12ba25544ac883310ee22dc4b08c0b0b8e14d401589070352015c3e987fb10262d9c38480930c6e027c0528503175a156c3de812700b5027e0d4853516b20f2c1e687470e9a1d143c98313013e27a451681cf049a1fa43f881990ef23074394409f829a052c60987c50f921fb43a58cce8127171c1e786970d321f6c3f1824904ea2ab45298c13175a053423540578b8e14d45ac83cb079a1f7c5838aaf0fd62ddc0a38b89175a304c51681cd0e9227a40658730805700744aa895d000225842e3814f12b2302c29a8b5907960f345a288b71066015c0f4802b0fa61fec4098b670e12257c13e88ed0146027c04986990c6e1d343c9831307b5024e124809304f5027e28181730ab5024e2e381ab16ee08a43f2805b8f020a7a015c8b71066008e55787eb0126304a00ec14f0002015c00e883f1186220c4c9898f132e171c334802308e610a431986350c6e016c3ef8acd0055016e3e987fb0d3a09c401f853b0a7227a46758752807f204c3fd87d302da1572015c39b08e6171c3ef8b070ef61eac518881d07e206941e1849709fe140c50987050e8a1d041868729013e00fa011c001003a265c4c98669029e015c0118ce51219009620c8d3300b5008e4c78969004a204c05085390a6207a43fd87d30f2e265c4c986691106230c09a81750a060c442af8467029223c4168802300550526309804509ca22a422c4135931e14e429d89971326171c3348b2b1106230c41f87530d3a1a642a985550c6e3684235827d067e23c4168835e8143265c5b0899280b733244324025932e264c2e388c3107e1f7c3b7877b16ee009448682cf035209e40a381f305421d1c3a08b19003500964c989970fd61e0c0e5896903d2184c012804505e60564105820d08b208e44284025931e230c41f81f111e1) (q (ReplayFast.packedGroup 6 0x17ac4b8412792be26e407189c119ca245a091c243066d032e22183bc80af08fc613403b8246076200dcb2d015a13ea000c01b0002266c50d899480431e8c181401b8002006c42c89c70002006c42c898b00ae000417286d500760c54154801b0e322a145c9802110b2032c097830902662ef4093412f96fa1e8a065c2e5062a21640658127937e042c4bc40cb85ca0c541548b93177a04cc18480cb0f45042e2e58a9080af000400d885900ae271a065c8590e320a3430782ef174618643548c5f09ee018402e8641062e046c24886cb071201b424488d10319015e00d800110b2262c36a803b13f6006c010800110b21c6449b89bf10be34140658bbd12f210041cd85cb0f82343c5ad87dd051a183c3338d970b15006e00d80010b6a271c000801b0b6a00844c582e50daa00ec18a82a9172626fc68289d116e6171c299810b00ae1e8c48e830303a20ce4578410b826624044f68aeb06722abc6d140cb91c6032c48040fb8dfa2a5200dc01b01f626bc00086d500761c3c54a8a6310a208f407d870f152a042c37e833905e214d409a8813155e357a085c70f152a13fc18d838107120ce40b48535150604d207dc0011436006e010898b136a271c49b89bf10be341447188a313a22dcc34289790196240400d80571239032e57587c10f921de43ab879080af05643cc81488043000436a803b112200845c9831505ca06dc0df80fb0c021c6454280cb038a015c08e864f157a166c36083a900ee1a2a065c1bf036e04ac049863b019620a409385b081f7000444886d5007600845c981bf05ca0c5415489cd062a020c69b806309620d1c1a281410b6203a620f84fa8043000401088910daa00ec4e68601112204ac049863b092216740748aa910ea02841d28bff01f616c441483471af903a638c8601051a0fe45fc86ca8043000444889cd000222444c58001112200844e340cf81063532056c115157500860008891136a2dcc4e888a311c6341442f89370036008448e401b857a07442e98b030b5a2d6c5ac80c9019e1fa43f787f10fda0f3452487d70ee620545d68b67198601ac00d82750e89008600088911a0a1b5401d860900422aec3228319022a34dc18483390c4a1c2427d881309fe050409e8b07155e1d9c4628400804316740dd808317fe018c69b8c27022a0d1c2d8841f001213f2000c021132a008400086d5007602b44cd40cb87520c046a040ad99b20074065801d19b204ba010c0010042336405689cc804302b44e680e90daa00ec00083210042004428b8851036635b2010c02101d2000436a803b064230540a68535015a26e400a8011153218cc5b18d6d034606cc0ce844d1a5e3274221843f0672346c1a6813500fa204c1f287df155e042c2c685c50806139427440e9815a03a44e641358a6a04d2085c4b30b1a344c2e385dd12e103a636a803b00020c8405680e9023a03ec0e28c8b0466033438040e98daa00ec0008321015a00840748985021604546b687a303863274120833915321c0427f814d0dca221404e8535028d05364d689111361051e24c87b3148e04d6071870882170714184806100ba1e8c1fa40e98daa00ec19085bb0372214402b81c51532110c21c811b09e6042c52a40ad8daa00ec00080e9015a047e110814b19ee19dc006811b0612363435140ad800203a466c80210daa00ec0a58173023e04740b6813500f605340a780ad02de1b940a386e9097e0c14147869311b905be0a5816d00f604740a6814f015a02745d48061083233e4664866709fe05bc4c189531302339448541738daa00ec00080e902963364174826f023e04740b6807b029a049c0a785bb1752027409f863f083233e4134866709fe262c0b7c4990f66291c015416d823a0d34005861f060a14dc1fd4127823a01ec0a6814f054a03ec0f68126829f047404d8bb31199053605480d10135047e36a803b000203a40a58cd9023e20a20a5c679043e33da08fc421000203a466c86d50076052c03d8c3d023e14c40f686a30ff21104333887d077e12cc5578813005700ac4b2414b801e0d3430b805f1a81051e08e86a30546106404d8bb309f904d63d181c3047e03ea052c321014a12fc627807500e60d32074c0210daa00ec00080e90442051c43181a1026a07941318265141104d636a803b0b760c7418f8537026a20f20a3c6d50076000401080e9025e08840d781b31b16113458b8439145604d65cf8c5e825f08840088321193a30541848115107235b42db8d8a81d31b5401d8001019604bc09a82a7055a0bac0998309060a086410f834d01d201ec03988dd0d1202b43fc8062826b1a8c18e841901d220a408e812909fa00246bd412f8daa00ec09781c30f46090411f85b7060504be36a803b05d206e40748829023a04a430d8127001215346bd81ed08321a8a094c665162e288a093c11d18be1cf427e82fb08322352074c42101d2199458b8443099a30f4085cbb50a9903a62108b2d112a355c588873481970c8454480cb019b1b9415340cb8196070c12085b7189d032e0dc80a590a22a643248b308143193c5b4409f80be0174330408580ba06fc42440578d46018c08a81c48043015c36a803b000200844e640578daa00ec000802100ae180409580930c7612442ce81b7037e02146a086a300c60c041a681ed00e602b446640858832) (ReplayFast.packedGroup 6 0x5d407381eb03b61aac08f834d0e7a05a4284850d0d4600841fa411f8d42035c355807b03860f8c3458157023e34fc43e8cad0d4601cc25f841a83b700040c68101021607ac5a9817501ce076c242847f043a0d34005800f001a3504402421d8d46046c0c883090a1a106c3d1821915de35b20edcb530e2e0874114834d0e7a076c0b486c70a12143420d822b84820fd2114c71700f608a40ab8cad0b0a1424286841b09c61bcc57783f503663452114c11b03b60c14646830b0d8e0c7c20d884d1b09087608f8d3f04121a8c6a086c718ba0d3414784bf00e505a60b484e30af908465c0884d002a00340e4c3e1039108262b98a0482eb150c2a285b081cf042c080818d00022d4c38b81eb01ce0d3403d811b04121a2c0ba811f07722374039829d08361a8c25f4209994a12143518309117a08dc10e40e78002063438b81eb17ca042c0808b530e7a076c10481c301ce11fc549867702d20adc20d80bd144108263fe86c30d46350433182b7048235b2101c98b137e25e449b891d024a24020f9cb91056a1854676893d024a22c20f5c10b031a00045a981010291076e0f5828e838701ec0bb868a821706340008b530e2e183c54e80430216150c2a285b10506070c17486f5041a159413286c8838706340008b530e2e183c54e810b0a8615142d88283008604040e1833910aa33cc12f8cbd0ffa08241208063022a07ca0e1cb530e2e0a0c30781c3197a1ff41018c8f0616087c15b410b8002063438b860f153a010c5a9810b00f20a0c10882e9041a083c67981db03721cf403a841b0ed108460c6810b050601e400087170c1e2a74021810116a6084442a8cf3197a1ff41048241043b106c62f86628423063408580010e2e183c54e804316a60a0c30781c3197a1ff40fc8203822a018c09183fc83f32eac27b41c380f201f413084c706160c0c1048115032d042e000818d0e2e183c54e8b530202070c17486f504060d3439e8a03037206bc20d87690f3e218440187c703f2042a101c07b023613dc20d85710512211a0e1c001031a1c5c3078a9d16a6070c1a685b108fe05a4286841b05122a4c11b81ff82460c0a0e1c18d000201ec0e1868b0236183c5a987170322143420d82890d8608dc0918308838700040c681c30672046c38b860f153a2d4c564821903e70c2418681cb9336262c49b86831201070e08d87170c1e2a745a9817b8e7a03640b3817b191d04c612c86c8820306340008b53020215142a185b1139a18ec2484101831a18040008717039604c403e847f069a070c08081690a1a106c32e8a9303d708c462541c388fe180438b8a9d02d2143420d865d05122a4a0b4c58302a613da098c001031a072c0988b5303d604040f980e702d21424286841b15de070a0b4c717142a07e40b481b7037e1da403a41f98d460c7c24283c081cf01c464f8ced01162e4407382b483e704043008b530e2e16c417a8a4f022a1974424859b032e21d45db830309e615c46664101809218045a9871709c62f94527811501322e1c32e88490202166c0cb8875176e0c0c2798855069a09642bb86c883d700043008717153a010c2d88283151607ac28689da83d70a0c300865d00c632f40dd84c7041104c638b80930c762edc62e8ab9076a12142be84e30261072e30080010236293a0cac00f03d5063600086d5031a03ce0798bb8831b00040ca85430a8a072c38d818d0ac61424285841b0b62069613f83ee831b00040e5871b0aa22a540c6800103961c6c54a81a5139907c62a2854319fe07ae005800d100907a64d582f10312138c66086090091076617887e0834b00040e5871b01062ffc0d28b9305ca2dac54281bf05220aa403181d782720e220d2c1cb032a020c5ff80010a8a150c00d8d4d176e13c41a28309001a08640d241d38e360bc46b541cb800215440e5850b031a00040e5850b0836065428684eb139a073e10c8abb0c5d072e0e789cd032a14c40e781cb0002150c1f185450e1a1c0c37f830d064a0c845fb843919922b0c06081d309c62f5427d82fd05fe112c402800d024e0bcc0ff86f5040604120e9c985043a24c20e7c1cb000215440c681cd8e1a00ea0e5c0010046065429889f710262abc69a40238e1a008c3814195800205bc0ca89cc83430bc40c484e302050656000816f032a15440c641958002068438d8083035613341da80ad083e122c2c1857d030e1b9c0ca8062815b133450a8d81015a13d20d5c0830a1a106c55d82190b6e0ec427785f0834300040b78551031a00040b781a1035627320e1c1bf07e906ae00081ab069a043c32384ec8357020c000873d1a6e35040d3882917be045455d81971891069e21084cd083614dc1d841a58c4a21020d0c00102de154403d811b09ee13f4284841b17562edc0ab86af032a06360c6898a833316dc10c8537061106562d082410b35064608d8bee831b271c4df87cf18c2271a0bbc17502361cf45ef807282eb01e403d81d682e7323420d8bee82df1c342858af303b22a541928bf7087e287c2c1857d1b0a138c0c540c3823a002c04d814f027e030a0b6c1e7041903ee38780fa80031b3c00041699ada056608a814f99d20c22040c9c7126e2594040891c829b1b2c360825b051d05264c589bf12f20e6c68741478816102421d848c826b24e44828ce5128904be2ec89c3122a))) (q (q (ReplayFast.packedGroup 6 0x2e1c0d0899b07b6240202dc0010042006c26f871b1b22353201ec047138e27446878395149500ee000801b0e36008426f8d730c0e26ac02380cf0046150c2a28cb5090215b45ff83850606095411885f88047137c38d86071ae636445ff81f901b20c0c08a83a510ea018c4f88c488037000401084df00361c5c30684870dea00ec0118a7717ca150c464403b80b615140ab85848047008c000802109be006c30687170dea2d4c243803b0e46150c2a28cb5007a183410085b10d921b2c13081008077183438b81850a8615140fe86510cba106c08a8c9102760c12011c0010042006c3068717090e00ec01187230a8a016e42a81310699008e30681850a8a008a01dc0010042137c00d860d0e2e1bd45a984870126008c3918543196a00ec01ec2f501fa32442848d448077183410085b10cf21b22011c12b0c7607f200dc0010036008c01d89cd0e1a142c1908702807700040e6803b007a016c351866500ba12fc115405b8a1210646c28855069a097c318403b810600f4323841b089a087c3128d850699008e01d801b0046047c1908d748047006c0008023139a020c6a0403b8036000401084df0c260ba437a88b30e1a00ec4e6803d00b6099c12c826304be081c31881b90832199202dc34d0a8a046c65c8199159100f608785b7069a106c2a28c5e8077006c000802109be184c17486f50e1a273430984df05d21bd4386899b1a82024c030850918be3584298809f13ee28f4480401b8002006c01d89cd0e1a142c38186ff17ee0bf4511403b8002008400d803d00760734040403d80360ce401080010aa200f402d4081938e2744040891d16e61e242e98a6e80b7266c42f88e312ca24dc48080bf07ee0c441878785149210b43b3403b89be0114179880d069a01f404f401b8002008400d803d139a0004010801b007a016c10f8b9d017d006e02d807900fa006c0108001007635d404fc4df0c26011454e82f3196a15ec660403b80360004010870d00762d94093405b8002008402d803d09be027c22580a30b62150c23d873d015a20a406183050606054c10a841b0afd030e18680bf92ca0cf40e540ad88f60f4416b8aec814700f405f409f8002008402d803d012616c42a1841f0e7a027c4148b7f17be039c64d409f8002150c26681a70a1234da02dc01b0042000402d8d750002184c0228a9d05e60e34149896d1a9e079a02dc70d02de00ec0f8403d89be1c342858703064a2fdc2408c3e8037000401084df0c0e008c01e801b008e0bd404f807d196a15d42b58a1500b5027e00d803d0002008c0108607013e079406185b10a861cf4051409f8002008c056401b8002008c010809f139a087c072801b152e01d200dc421074a22545f3801a81cb2384530409f8042000401e80230c0e02b406185b10a861cf4072810b0362027c08385a1171a0ebc6b3806282172b440724107813e048a072c6e1074a01da061c023017f151408d817a815b024c2d885430159024e2a28176807b000401180210c0e00f404980bf00fa030c02d8013023a053c646830b066e017c20d842502d1016e072821b06060c2c02d811502461672061c07d043e042c13280c3152e0392061c0c316fd03965fd83a500e9030e02d8d20817f181c011809303ca16c42a1873d017e028a011c50b004502fe68680830b6234dc2a1841f1ac2069c29b873d1b0102b620f80ad0a1a073c20d40a3817e030c06c83a5075e1664051807681b305e42d040c382f2167205fc0bf0b42166c04f8196817f0e941d7807700b61674051cd670cc1016e43a805b032d024e08d8172807b181c00084df008a2a74179870d007a01e4660856f0e7a0374680403d8526079c0d88b8d1042083a010c0010daa03cc000818d004200f45c9831505ca0aa404980a3008604cc18487a30c1e052a051c9ab03a6183c02440938e2e0b940518347062a2e4c0f481b7037e04cc20d81c509f62edc04940a3862a27b41c18189026500f6010818d00022d4c05f8347068a052400087170c0207a4021814b007a150c051845d020e2a4c328865d0836061c0a8403d807a24f2051c47f0a861b24145836f0836160a01ecb91193e33b404588b1056a032405182bf007a074407240bf831a00045a9802101b201e469480bf0186080a0b4c2ff09f502fe14280010e2e180405f8a8b04c22f4206cc18d00022d4c01080d902d20526061814882d3000438b86011356010c0a58aa90d16150c22e810715162a4c5ff87750cb9041e1458ae281b306340008b53004202fc061804902ea072408381690e7a03640c081f303b20adc1088bd100c214240e141d988fe1c5c63380d708361da42c183e1030e11940314107820e15140ec41c99a7e35320bac001017e030c5a98717135605a439e817501b206040f9847f0d921b04145841b0cc6070e3b48411039105d60b4817703e611fc10486c082d3150c2a281f281871c5c307871d153a010a05fc0010e2e18044d58043029602fc2428bff018605e45f040c3890a2ffc328865d0d6e106c0c381151036051205fc6c90d820a2c327865d08362ffc0c38115028a160c2c3838317de02fc12585430185052e38b82ef0af2093a010c001031a07ac0108b530296273208fc3050606045408e87a31ad9042e10f8a0882030adc0ff40e7822a048a010c10b020206340008b530e2e) (ReplayFast.packedGroup 6 0x1bc07a817d01e2052401c83d50722003c1408cb504ae08340dc84c704ba018c21f862d1399056e000801f09e61dfc65a4149898a0f4c1b340f580de0344643814900de011417680d1020a02dc06a8a5f01ea000400f815b050e018c23c8411174210320adc14901a2011452f82ed020a02dc000801f015203541068527033600dc0dc83d10866018a0a4c0d5008a17fc1ec840b08f2018c08fc1b9050e149a07ac07d01a206040be82ed008a03d43098b6502de0df460a816c81eb034402282ed020a02a407780f5029203aa07ac2ed008a0a3423e820d0a4e102c0cd83d1006d03ae4eb8bf080df01140378bcb0b8a17fc309801f17e101be068818102fa011417681050152297c2a680f111ce011417680d1030205f40788a5f0a9a035403780ea81e306bc3e5800c81d7011417680d1020a02a405b86d101d6182c30886130bc903ae620852a80df153400a86d10d9e152c00f82570866364a01dc0f101a201141768105015202dc06a80eb0eee06040be83d1001e0a041e983d501ea01bc01d86d281eb03440c0804505da041405480b701aa03ac3bb817d07a2003c14083d307aa0cac07a870f0da503c602282ed01a2041405480b701aa03ac3bb832b14be03c42cb806281e30e8420484050c2211e4665843d0e09035617680b303061cba068c0d101aa184c00f80ef8b8a2fc2075c1af0656340a06ac0d101de0bb402280eb00f603540be8c410dd603c400a859081e303bc17680eb02fa1cbc05980d501a2011403d8cb502b6058412b81b9054a018c21e843f060a1c144a740eb806a034407782ed008a02dc05480b301d6047c04a80f108120f4c06e411f802a06bc60887ad001a03741eb852a81e302541d08c7b00c60a1c08f40d181de0bb402285ff03be03443ce83d901e202a436880dc81a317fc176804519ba03bc068816102fa01cc39783d50166102c204843b18f61f6403141df83be0a04106417b87b211e420340ef82f617fc077803482f7011417680ef047213940fa81e7055e0cac0bd42398c1631020fac28d0c22149c0f3c1bd01de13941768a2902f6184401a411f82da01f403c8281041a01bc1bf40f185da0114397840b0812060c21d8c7b19ae018a01ac2ed0552011401a820d06f22d941468a2916460246688811f13a500d617682ab035e0aa418a880b145201140fa8091118a1cbc270823903be16f42e08433006a08b41a7806d070e11e438f840708862f1a048c2ed055607d40d782a9101601140c4817d06f62d94078810509a20244369417b95ca274a048c2ed10160aac0fa82a906f60ca45918b65064e0c5404885bd107a1ff40bd40f1808a03c40f381df0b8201b423c840a83cf079c03e82650ffa051c26183e50026037211cc2ed008a231407f872f097a1b4a01ac2ed008a00d46a38b8f06ee0832116c0d102fa2e3a115c5f30b3508a622b84630b09087616c80b900be2c0456586f10551086e30384d91141042605c82eb09ba2cf408442158e1a1c0437f851f159508461548ba90172090403142099576168c0df81b715be10dc0314207827e2992076c0ed098905ee4e589c902f61b5a101c2e7105d08062fa814883ff0b1447f41fd801e1ea20fcc90705be23b20fbc9e112c107ce0be83ba83e323646b641eb8ff214ba0f4c52703b7066c0f341d9858224ca0e9c2330449072e2f385e9121106360e589cf031a26ea0e5ca8718ee246a0e4c123139e049e4dd85e112e9048e093812312ed070e4bb839b1379049e2ed8126835727844b241a78dae0a642e481a593c2256a0d0c45119a5066632186bb046904ee381813b0dfd03d61c280f5070106362f18918830f1db44ec8934830b0b0416688e883030bb4521417b8bb626e20bccb05126505de3fa830482eb0f541c941739266176c496416f86ea0dec6604169813e35920acc1bf17b1055e288864b1ae1054e14481b9041d05460da859c829729940318705047e16720a4c2e7164504ee5b18c7282672b743814131988e1b6a093c5e712dd048e2ee89bc823f27442ed89be82170a1c1bf81f70489041e2c980d6820334244e840fb82fa2d7a079c3d50805039e660818f027204f425440e5815612aa06ccb010111033e28882470e062c0458d84ac81870f1c0e882c9019228e44ff40bf887a1232056ca1f1991028e3668020813f0864320862a812716fc3624081829e233203fc2670d0d016e3878a94807b14d45588d508077184c17984e680471c5c3078a9c80431b3c00dc0010daa03cc000802109be006c01d8cb1177a183424382e51ab2150c456836b004500ee000801b0e36008426f8d7300762e4c18a82e5150a0a446ca838905521e8c0c48133061100ee000801b0e3619f401084df1ae600ec1a3834500b616c42a1847b0afa16141b5841b03121bd42e2803d0c660f7a02dc345068e1c6c26f88911b2a016c2a185b080b70d141a3836b197611ec0d581948077000400d871b0042137c6b980fb0076016c32d807f0a8615142d880810106035c3748b2117fe14242238587082a15a2041c71b09be35cc4d58d38810312042b68bff034a0564031407f8036000438d802109be03ec01d805b0cb6112c39e8d9117fe07e4181811b022a01fc03185fd11f620a405685b080b7006c00080fb126e262c049805b0a62150c2d8821f152e0374181830b061a)) (q (ReplayFast.packedGroup 6 0x8441cd84970f66292455687d1043a2b144d0421d9626265a108c99113762d044db420b8c12080604589a283fb1b3c0fd81f5000e028c217800b09fe07f44798201124e329c4aa4201981a2ccc49041fd9256263c57e88f483f7028c4be41f5814630b2003c0a3085e002c27f81fb05de0c6c5cc870f088a32143668529067204f41c4826b051a2684494899d185a26943348029102a2d2c003896b0d9e2d944c681f395fa23ca0f8c513004107a618289f1026e018a0e2c4d5038a12a460f81e7815e01ca0f1c4cd142a01ca0edc221061107361ea83a30805071628c8c98833716742cd81bf0766018a0b6c0b90a3a12a2093c347001901d603a86db169a0b3447e40759a761b6a039c07300e9048e36b8123024d01de1708bc518f6334203ac07700ea0032021c60f09ba010c0b6820c83170054030844315bd03360cd81e2817b02dc26b8c6a814b2cfc6c7408b8c8601c637f859b08821cda025c7030a422a9a008c07d0699002e045807100221c3400580bc8053012c38440118052004c008808b0e1e028c0d08a15199232dc0528bb08053022c386800b005201c405180bd8d9e26344ce8acf11e5012e33489a4805302f454c808b0642012c53286570172084401486f10b3212ba025c0cd017a2a640e2804b01162a64385818b0cbe110c252418b831620e20e3c0b91071012e045870b0e1e012c00583210de21bb426c82a70422010c0ce87a30c92089412e820c838b022c05e8a9906423274184815d0dca0aa41088ba508861b8c0444195894a12a422184b0819b02f454c808b064201843728210817b022c00583210dee06843cd80bd145e08cc06640bd83e2067411980bd028214fa05ec0bd00c60aa439684410dde166a045c3210e06065404581a18a22028a0cac3210e021c0c22280170022065455380631916025c560419580ba1ce2045c3210e021c0c22280170f3608dc517806303e205040ce872c80170c841758ad7054e0aa405180b30152022c119806300161c04222870280170c8417582a901662b5c05180a901160a9c0ce82330e1e065403c82251072002c031807b0e16105c5a18628832b04840a7834d0609002e03b807500e6002a045c321011501c6387807112ad062e05c84a88117300464e40718e1e01c42888a9903160874045418b8a222a643878c4d0172022e41c895e80e3028c4ab401786421c043818a3f14ca196409b88d9036e0712007c64318850036005801708d1002e0388c81001e003400588290ec606540e6876a80e31b3c2a8854d0d9a003c006800b10521d8c0ca876b004214440ab8c5e8067137c019406d8a36336a019c60d1929005e36d801713c201c200bc6d70b8a0ae4007800d001600cc03680170116277c2eb81fd14ae1e5200bc5c50572003c006800b006601b4165879519e2082c00b881f16b905ee02e821906a505be1e38a7f10d1039e26e804516ca0bcc073807b00f232d435f88d102db076c10740f581ea266a0adccb500f62f2c2be8585027a062a0a4c537028605220a9c5370286168c0a4c441071e3524031411f88862172083c107146d042e26a8c6e81eb2404567896481e30c24181815d10a903be19e895681d7150c23d857c81cb2fdc182409389ba039203fc63519cd00ee29b8c32807330e46074037808a0bb40ef803909b6138401b4039881620341ea8ca2806f024c02282ed03be00d401b803b00da05f401c82870a4e08fc1c44039806a00dc02282ed03be00ec0368347044600e42e085bd034218c44a4403b841a082c14381c6806f30e402282ed03be00dc5a3834701d500de61c804501aa024c01c82ed03be01fc0778407075e018c01b820d06ca03ac51f83470b6100de036803b006d03be17680450b7e289c1068347050e03ae02280d505da077c1a7817d02c203fc03980a700c60ebc1158abb1291024e01c804505da077c01a837106e60834293806d101a058427284e109b603fc38f8093038e034401d8d4701ab0f541d2840681a3018c5328b68812701740dd80c115f217042034039808a0bb40ef828d19e2149c036817d00720904119823f02160e241a38713129d00e60228035051a0bb4678852703ba00e40be8063038e00ec6a383d5074a101c04981f30712058409f80fe81271ad4115403b85da029c116403980be018424181c7075e19740498406806b0bb402280d101aa03ac2ff81df19ba03bc0318035051a33c4293803900da05f407f80a900760f546a34039890605ec33d84430d8900d607585ff007202a401a403981aa03bc03180eb05da01142ff8cdd0072139407a8a4d01e20f542f240f5875e0e842f240f181d60bb402285ff19ba00e42728a4d0bca00e402280eb0bfe136c2708a4d034205d2077c0eb0bfe047a075c03909a2139436940d581a20bb40598183171d01be176804503d2083201dc2ed008a054c03182ed008a0a3424188d1080e0e8401b403981a20bb4022810514be03540c080b7015205f403780f501e2052401c80ef0076000400f80ea81df00e407a80d1030205f402282ed020a02dc2ff820103be003c295403b807603ae65a8409028e10ec0a980628077182c308861301d500e6068804505da0414054806f030205f407a80f1029200ec05b80d514be00e41ea839102b605b430980ee82db03440c0804505da041405480d50076) (ReplayFast.packedGroup 6 0x6dc0e240498d9a08ec113890503e6251c09a821b1276012406188ea83e7251c1138905047a252c48f819903f9030e06181f2833319a42e98198847313743e142278d9e24fc11380271285089e11c8939044e347a0fec239127100ee092803b150104d611e894b129e25044a386690476201c3868943016224e44a3813503fa1b3c4758acf127d047e386851b09aa1294381811f0dfd08f6000894e847700844a04239929e02c44a04227928207f6010809d1a4e253c06bc4dd01ba0bcc01f80e30a2202246268d771072016c19a80d7047608d4107804518b1027604e802083330b3c67140af879a2d62013c94f129209cc05789410a16009c3828227123e07f44a28c71033107f64a0850b015e07f411e894c844f0a5c5848238804f02bc0138940815f190c4a280af129a089c31e89e2815f20e4386804b027e02bc4a04247827e20e211ec6d70b8a176c2e485e11296251c49d87110c7a2ad211cc94f1282142c0fe894d1a86247c38a8827127108b62888bec844f0b1c1398938840311bc1f841f38d9e24fa0f7c849065208220eacd3103a9039e5de80e682471b54091411d8b8e2dda058ca1b007d01ce0588072822304440394117822e01ca053c0a700e502ae0558072815302a403940c1823a01ca04bc09700e5004e00980c08243004c09041e3812623f20e2c51d0389063e32180811351055620d82008227044c03941058d5a1b6a057c10b014502060128643129d00963238abb022a009408280a3167e02043c6810b038a02bc58d81da826f24dc4e9876d0db504260a7800c81eb2f7c6628a2a8103020455d81150c8e03d2082c0250c8603344e940f5967e13ec5cb862506160c24503816514da12ec2a640cd960a24da040cabb022a02040ed814309ed020655d811514b6191c32181e301ea01cc29b81410101009655d81150c8e009431284fd0c8e00943118abb022a1914351814f03da0034534810501d2117c5b584f911b2033417285950b861b4a012c0250c35041600486450022350207ac1e3083e13f409b811d00c60fac03940f3874a03ca049c6cd031e137404989a501ba03d406b803f1072274207ac9d109ba269406e809301ea1b3401f851103e5037605a85130951024e26e89d101122692024c0b705d6012408480930d9e109c1d98ad70d620aaa049c10505d6137455981550126335406e41a998b22274416862881eb274436680f5031f00844d2416f824a0c8c41a8a2f0dfd04963818525154d03d627289a50112038c1d68bf71295038e26e803f0a22313405a8cfa819f02dc65540ad8c1e0bbc1278719051a1364021807d15fd027617484dd016e32fc69682f7055501c607a89b480b704fc11f82a5066900fe4d189cd1292000405181a100b601c438689fb12be027426484d90d9a27244ca89c112e62fd407185350ba231a401f409d934627344a481a100b6257c00580710e1a27ec0518001094a31341ca8cef013a045408e811b186e063c05680cf0d9e1b344e489b9132a27040b7897301ba11d2067c931139226e448b81a90bbe163c16787f2815b0ecc5328cfc80e3068405180d90e0613745fb80ad019d005e086830a800308b4000860d12d607bc00b822d13de25f200bc001047208b4385801705e208f4113401780e20004307860d002e124c1168124802f000411c870b002d091628f885c847b194c359885d146a0e2211cc22d000218344b581ef845a07bc005894083df08b400085f70c1e1714038899f121e26844ab892903a20b0c0f78cb2802f0b9419580170e0107be3c487ed0ee21e143ee81d113fe06a40f783e9184908b600085f70e163024010414d9402146c51d8c6a824b267c4b5890f125223cc092897c80030004385814d16a235ba04dc09b00e50536000865510a218f44d140018e161bfc380800100c2147c28a8523087a0534005870b0dfe14544a0414d8e160534113cb99128105360a1814d000e0cd2000c70b0dfe1c045fb80010a162502000c9410d9a1c2c604800080e31934300870b00e1028630180a083d3111429b81e883130624270858684130b9c5ed41538e1a2a72007c00f02a502ce0598c2a83af05942a64017865627d435981d70551001600b8643150228fc00281430411089638087030cb22892111c65911ed0876231854c842318ec5f041538c8628fc37f814300c608fc0a98c48801f192437f8a1f0882003a105c6770cf20032100c8e5187907f638686fe802301ec00841fb857a08020aec63d0cf2188c33b8621001a05740fd81fc84030f3c2968a0e83fb0c244a741fb8a6e346c4d441f58c561174317410589ba0bac05b810483e720e4596843502963162003c6cf014610bc0058007125102fe184830302ba0d32014c0bf1969001e051897d014613fc00381f3085e1c2c4ce8bcd1086231c4ab89a5131a0aec3da833d03ea29243bc84970052204c40b8819161e2abc3eb873b096628cc5898b670ab2089c224808d0f4a0e7a014c33d005107d6408802980522f8a0f9c0a3133a07ec00381f50d9e07f427f80a3085e002c10081f3124e329c47841f3814610bc00581f3159e23a20f9c0a309fe07ca100c95512422bf447641fd83f6028c27f842f03ea07f4367860f16ca1b344b5898d1342282c100899e83fb07ec0fa80a3085e13fc36681fd16ca1b3c4ce896b0416)))) (q (q (ReplayFast.packedGroup 6 0x3ac03181c10092359408a81d717bd02260158081000608cc0da823f13f20954024402b821a00fc079864100560ec4024402b821a00fc0a8820b0cce022436786cd0c4e012412f89c7133626fc4bc802b161a2a82079c10d007e054410586cf0d9a006c59f8c3d0832189c0798063140e01220a8c03f021a0124088c6cf0d9a006c0b4809f111a33e408a84fb049a04fc079410d8112273404486cd136a1b3c4cd89790036044408684dd12022b3c4b28119929e045e36786cd0036045c030841915aa317c5968237173e117c2218a2b095a202404b41178d9e1b346a68345068e0034506841f1ac5044629a86cf0d9a006c27f850f022201244fb8d4d0672094438441119026205c55787d71626270c12581e2821b022436786cd003612940d48c591ac5022636786cd0036000401f851104ae1b8c0448c59165a13ec325819481f30c940d08258815b055c03140178c5e18c4502815d002e082a021c0ad049e0bbc146867909b2010a079c4ad0952136462c40eb82b606ec0d88d8309e2018c0f3809a81c71b3c36680fd0c560354105811902a2055205fc6cd017e082a051c023177a028a05fc4e30e2e1b3c000817f017e16044d480d58a0e006a05fc545135102860af821c81071a944d140318db60b2c01a8031123a1b5c01a89130bb6246442c890e806300d401882e3054e0aa40db81bf01521ae405089190dae277c2e28915157a035407c80f2806300d418a8904805b020c44f802d1536219a016c03110d6020c44f802d11362c7443d86d70db6176c44780bf01c621da05fc2b90106227c169882f10dd00b6018886b0106227c01688930bf602fc43d86db0dae0ae42f0888f01d621dc1698b2310dd03ae01688930bf6020c44f82c110de06f40f740e3806221ac041889f058221cc5b5886e817f00c44358083113e1b6c05f8877006a0b0443740bf810602fa018c0310b8a020c44f85ed10f6178c44785e911361b6c041889f05be0b5416d886710de21dc042c0a1010a1ae2018c031010700b4366889280631b5c44f402d805a227c36b8031010621bc016889f0b8a173c2ea85d70b92226c43d886b111e06f41708a4518f6193c5c14031805a00c443b80bf858e227a041c02d113e0b04018cc23005b306c443802d113e1b5c016889f15ce223c44b808101c6175c4358c89160a21ba016c5a5005a228c010c02109aa1c3405f402f8e2e0084283810b09aa121c64880eb0272020c61f402d805a1f143f6802f11360004451402f805e00c433485b2805b222c29a802d006212e2071c02f006217142d787ef0eaa318a06bc113013502de1108219022e043420b8062813b269400089a680cf05f44608180809f0de4106820f03ba2cda026c8e3016e019c46f804d1156013c46380b1007e144412b8111114e027407184dd01ae2fdc37c8c4d027634cc05541118222230c03388df118e013c01f82570e1a232c0588acf116d013e03388df016e013a088c06718fd02de0338262811f08f425683b315960ab2043c31b152a07a438040698222018a033c6db00ce0b1c45b406780d20134455806711b62d3446781bd05721b5c2e28b4e80cf019c034c2c1115d019e02688ab059a229c01a88bb00d231ec36b85e100ce233c0de820880d3013445580351176017c36b8067809a22ac2e285e1119e19746444065816e2ba40dc8c9680a30a1c6aa404d809a023a027c021118d01360328067009e01a4026805104460d44471800111b619a42e980870ff61fac58a426587461292111c6cd011f2fcc46f401d846a007411186430b3627ac0478435176e28bc6a1401d803a31c2131c6cd11bd012e386804a823304645f7426193aa1b5a12fc3470b7104a60408d870251097621081e10762106a12dc0630a3229ea12cc115049907162cd859d076606c40dd81c500c5095e0b7880680df1c5455240298c260114037807d005109560608308803f17ec00f4175884205d444a4253868a355c20c8d4c82b7056c0014237987a153427940c7818e1bfa0c8c507032108c600a80fc845308fc09f806282b706c40dd806302261b72047c2350c8627ac2cd866b075e0e9403e808f01f902961758021014a02dc5558ad6827712a425280b510720e9a099cc270d11048641e81da81fb18ac317845d084503665df8688817f036401040798cb6199402e8241046e090c1568049060603c405f83091a4621e403c8097116a048207bc51f0a1226a2051c0f70002028a07bc13309be183438b86f5090e03f425580f7194103f638b860d0d9e1b3409984df0dea121c1d183ad027600cc07b80fd0216325c2c2815b00fa01e42a7415b994a08a421188470d161a9c118862e8277324c03e8461194904ce24387170c1a137c02386cd0d9e056a051c0a31351047e28d870d023e1edc099813a842b146c38687b718ca08542218aca84a32dcc4e3424d849a053c27b84fb08b60032126c11b1431092e1e38bc28493092411eca2f066208f2124c24914ca02e41998bba8493092c1248a72849712b4124c3b31a8508f651781bf055a28bc0df852514ca128c2d1400f800a003a11dc71709aa1bd2067c2e7019d089e1a3811b060907f62a48547001907ce5e486d680db1c44036419b923e01245bd894c826b01244a682c7127201244a682c1059a2cec48f803511d5030e2ce819b037e) (q (ReplayFast.packedGroup 6 0x118c00640698c52087c10c80b7001a104c3398068811b0d14093406b80d60232042ca67007d01ae00089a700d6243c0428ae1133d0216042806b8002024c4d3806b133e0b1c166809712ae23cc4b581bd0002269c36b8b1d0b8a07bc4d2406b812600044d3806b0bc225ac04bc001134e0b1c1668957006a23ca038c03509b601c46c740938002269c1608928810b00044d3890f185e23cc04682db05aa255c49486d70b8a17a42f689a5010a25aa046c0011851022617680a701fd021e0d885f51171020e25284a9075a079c031407f811e12842d1407997821b6a03bc4a9094a02d41d9814a80df274c54d890080cf0ae459182dd03f1014600089c4809f0bb45ba40418272064a00dc04100361ec2025cc21009e0c6c02889a700961b5a028c51104b233ea027cc211a4a012e61089ef0b8a013c0e44033954a308426580230066019c51785230a221bec69e8219076205ec07e841d0da204ca019caa50996008c0378c210066341c18d8a2f0a4614440398219009602ac069830306e60db4081404b89960e8c1e9805115b21ccc02580ed080900ce6108033129a04d436c4067954a008c0378c211a0e00cc0cd405187ba2dc2019cc210b8a013c0c681c905da00d426d8032809f01bc6108643046a166c1d983ab10ba08b407e8c35046628ba019c0450b8a01bc5528c2113ae077c0278033081a073420583ad07b20034033817d03ba0144636872e806700cc1f983d908a6332c551403388a2051c22b803318b6170a039c523145e144410b823080e3011417380b3019d01ae0008bf080a72174685404b995e152a01fc073095100ce33f863080471bdc4528838801f00044e9400b93960b044984007818213ea001cbcf1806246a000c00313520004367800300462f34366803f1906250400589a1131a24a44d280071842012a003c001000626944a0800b12521b3c4c686cd1342008c641803f179a012c3878033152a2e6400780070c66267c0fd890e809719a4421895701de0aec593803d10260f2c1e68b0f00a5003e4f28609001d00ce3878339010e0122011c02300d609cc01f402380e2000c4be80790046000c36786d512ae2634077806b0e1a027401989290332243c5b288f30d060c34025803e8067000c035870d0105008e011800300e200cc4ab897d000623cc19e800300ee1a0c4d4830d0096268a03bc0031252012400589a880671b3c001898c80471b3c001898d000601c44be800312d601dc03c8023012619a4001855100fe210c019899e80ff000c3048153135101e60018be280ef000c36786cd00ee024c09789a112ae0cf44c6890f0cd20744161822f164901c6001807100ef00044d44071800626a403884d518d61c3410a851b0dfe1c0c123811e80e313540358c6b0e1a146c11282070dfd01ae00189a8809b013403f4053809a1302023c04d03a9010e026808c805b00b402687528067013435e402f809a1412015c02d009a27a2010c04d005a01aa00dc04d00a5005e0268746800700fc001801700561b3436780d51ac2006c26a8a3702160084017816d0066078459680730832018c0d980d9180900ce22180630486090415382e500f100be001801700561b3436780d51ac2006c51b810b004201240c8800d043e281c017844300c6090c0948d37116a099c44c402f8d9a1b3c06a8d6100360644006821f0056042c01081e1165a043c61382530c5610640bb822901b2025a001c01700561b3436780d51ac2006c51b810b0102041c1d981c50006030c43a82290c561a24613804880571b3c366801b09aa28dc06a802b0102041c60f83b304220714061887501c500ae36786cd0036135401580230c1e08ec01782e9110100ae36786cd0036135451b802b01ba028c05f8c5680571b3c366801b146e03546b08c9309aa011c019888118b205b461e80298416294200bc6cf0d9a006c01584d9002e00a401f80bb0086029403840438a22350c0e38c4c802f1b3c366801b0056136405d803f00ee005c01486cf0056010c4da872512ca266c5b28acf1201010e36686cf003600ac01480170c26039c038401780521b3c366801b0056086c02185111aea1b3c366801b00862cfc01f8511009208640f88029140a027c00b849113f2082c07884ef03ca33d40cb8d67013602ac038404380521b3c366801b0056136405d803f0436010c6ba807780921b3c366801b01f202b2021c6cf0d9a006c01584d9095200a401f821b00020124088820b023623740bb40298d9e1b3400d802b09b202ec01f821b016201dc0248bff005212a408b824d186e183411c4029807e1b3c366801b0056136405d80770162086c014804917fe089c69b8345001a107c19c8b3f076224dc31989c7137e07ec48e402980ee02c436786cd003600ac26c80bb007e010c508899b136a14d40448b3f050e00a4480804917fe089c69b8339068a0fdc0068b0f14b2204c3338708811302c436686cf003600ac10d803f0086046203bc6cf0d9a006c01584d9017601dc04440bb8a1e29ea044c02b007e012436786cd003613641728cb10162086c18a8b93022e02ec3d18b3f09460c2412081b302ea0302015c03f00561b3c366801b0102000c0448b3f03c2006411b841900c603ac05c81b701ae044c6c186dc81d71b3c366801b005602040448b3f003208dc20c81e10006) (ReplayFast.packedGroup 6 0x206059807b10ba000c085804f0066031403180f10e0901ee01c80e70166042c0018033009e012c04d804880a7067c102404b8e2a0264122818909022172019c03900f600cc04080b3009e1c54081403380f600e4027810b01661544025802900a61c1442e805f0066033c314806b0142002a029c07b0072012c07480288097012c03d8053000202cc01c80f101ce018c027809f009202de10c83b1011a03bc2f84053809601ec02780030166000424985510136027c247870510ba0cb4067844715be032c4fe83b8809701ec01c803d00ae013c059805101861c54024804b016e026c2e88039009e000c05984ff00be03c40738063043202fc02980bb0346133a025c0b300960002061c03900f602cc061831b0091030e027870100f502fe143831704322f5a05acd57001a038c00540a781aa03e406c409f8cfe044a02ac0550c51026638a8d7f0e0e0a1c51240878c52027c02ac0cf00c50026075820b001100e6160805503b224dc58e80bf0dae042c00180450582013c05982b90b8a02d406180d10da203140438115030608ac1d28039014e0264078814481a30764160810b000602cc2f380c3017e03140684055809e02cc00387130205013e02780030166042c02a811b01760ae4146811f022d013e059800302160154027800e82430f1425c404f851a27d4389804e823f011430887590482083a085c18502150156059811f000e017c024883900aa060c07880ed03b6051405380d300d5047e160811b01861b5a08dc18f0001013e197804e81b3036406a80dd00150466067800a822f2bdc05f4115865e0342089c0d50c510226076806a807301141d280890071042e08580248223035c00540c1818203d207bc12d005d036607b80d900c5043606b8a9882170afc00f408983060222083c0f101ce018a051c309029e028a081c7010dfe039c42e41018016222403540ff89b629ea07ec1cb123217b44ba4091858e0b0c04840cd8d3210ac34e407189ae0332004c75b00110196032807081f301740e7406b89f601aa07ac4f700d50306060806a81e713ac03540f18a2e01aa077c4ef00d503b608a806a81d7046c03540e98a2201aa073c51500d5038e2a2806a81bb150c03540db8a8201aa06cc50d00d5035e285806a81ab107c03540d3884201aa067c41900d500de2ff8036819b1c440a6408f89a6096a030c23d011d014e03080528073182c01c40cb886a062a062c60b1871030e0b98024817f2e6c01e40bb8e42006205bcb79005102d64ee8024801713cc03540018002002a059c001030d000e0008002816300040e440ad8002070a052c0010ea10276000876c81370004683409380020be2048c0011235020600089b280fb000442d406f8002258a034c0010e4d017e00089ca80af00044e7403d800225da01ac001133100a60008988804b000449a401f800223fa00cc0011379005600089d68027000462381ff12c500462408406800f273400389a8801301a43154007929e001c08d800901820884008863114121d6c45a841f011a0d32008c007129e0024060811b022a005400980250021004e003894f0236082c01a40119a660064031800d00ae2efa004c001129e001c03e89d3022a00540f08a050201001e004894f000e004c182830903b60864126801102ca058427e8d2b0135004e00089d30356001c4a78bff083228ac0094007929e001c20c841f0c4e0c2c184808d0d46000409b400789fa253c00f846301ea001c20d80930616087c0fe8d8300de026a00fc2190612090c31740098842002427d4015929e0454277801f002a030200fc00109de253c08d89d3044228ac317820b01020402008c009129e004406084ef145500464a780090052017c0a18141029e34dc0ed80d7003e00440064029929e00a41108120805300044e98013035500264a784210012045400ac11b005200044a7800900fa0242004c09d1336108400a894f0026296c4b2800902ca15144da83050a6e052431483930cce0efc01e400994b600544a780a51ad2223420d80090a99029610e841b19fe097410c824304ce0c1a04ec421002a253c04e801314b615240fe821f1aae18c429b8855060d0276210894f022a046c03e8029006901f608d8115084200940e78d5700c60fac006403580020242009c013003f00044a789d3006a02341a38a69003e036c4e886db05822c7449b803112f100d6000894f00fa274a009c94f006a02740098001006a253c4e9809b0012023403ec9ed0199002652d801f0a86002404081628027253c0a0806f14b6004c4f6808d0126150c0f5406f8002274c36d807b015201ba03dc00113a60b0449b40358002253c4e984fb083209345ff86a31a2d007e00089a9139a274c33b812b03e600044e689a913a6253c03e80a5083e13f42a189b500f6266c09589bf01d2185c1fd87f9111a050c319898b1a6e007c53c80c501b6304c36d87c105821f7449b8ac7006a25e200fc001135227340748617027a05040a183fb003e01f420f84fd129e04ac4e98d37013629e45da828d01962dbc36d836d059a2e3c48040a583fa1aa2051c19d03a502762878b3f17fe361a024c0491299020e5178082811f12b404783b30b32350a039c64300e606dc6a183b31861025e02f84d7016a129c09d83b681070994041403f84ca00fa049c26702ca))) (q (q (ReplayFast.packedGroup 5 0x17c0bc8b4d0c39004602f8261021a017c0168105064204c42ff82e71a5a01141538cdd0146090405484b107aa0e84008402d805a014c01e804b005a003c024403d8016012c014803d006a0064056805700fa154401f80510cd22a8443887e90c6e18d4524849701ee126a01fc02d004e00ee06b803b02f600fc01b80e301ba0c9407681088097012c4a88b1d12c100ee340867f0076038c006404b83ee00b409186430095014e00f802680972c7436b86db0b8a03f41698c891245006e00d869c807f035c01d817b006500ee340867f001a03ac07a403790720152019c0d70222033c0698bf700c6030407681da803f190c05380d7003e02d40678bf6801f036c06b800f01ea033c0768bf719f500b65f5805e803f035c382400f81b60442005c00f0016007a007c0e9001e00b431e870517ee008e067800900d5003e005800f003f3474024400f801e01a4005816f1a3a017a007c02d00a6003c00f84d70a36008c024402d80a6017a011c16f01fe008c67e400f801e01c400f400f803e00b402f804909ae146c019816f09ae146c09d809719f620e45fb80cf001e326c055402d803e135c28d802d0016000459780768067129403b83b30b2633f2016c00b000200ea00fc01f001604c4269851b00be31ac0248c37005a04fc1918b55010500b667d81db00ba020a00fc01f00da2d4c4a4401f8016014c052803f0016009400f803d0a3600d41fb80c90f0a1e243c58b0f0ef21df43aa8797006e017c0168c3500660122016c00b004a015c01e806f00fa0004058801900960c341ae829b005a03841cc82008097146c67d812500960122029c00b009f000436d404b811203b462c856101e900ce28d8bf70066287c56e8c5500d500fe28d80df01b630dc07a402d86b60d740b5802c807702c436f400b8016012c36d400b80a602f402f80530a36002c269803f00760cc4199808e807733ec05c82ad055206bc049400b80be00ec029851b009e002c05c8cfb06422b2c06781008017146c63584ad0ace3164005405380a6017c034803a80a7017c31e80e915320122027c23d00be30d4321806100e60c84565805b00fe0212025c2b90026013c02480130072019412482c70095013e1908ad68097256c57b895080730244356806e806f14f4090402d82e200b2019c00f186e01ac07a84350ac1003e25484ad0ace10d4005400381a618a2000c039009200e400080b300060a3415c8787001d000601c800f009e02cc03d885d0e0a02cc001807b01e2018c143808110ba042c02780330096011401c82b9000206b401b804900a602660fa80b6806f01142ff81df013e1ccc006803701f5) (ReplayFast.packedGroup 4 0x18f40098011001e18f4004800d01ca043c53c400d8c7a00245fb8d870019004e0738022801b005407a800381e2018a000cd1d034e003c008863d000219d404f8ca9000618ac0678acb1a8603c407980ef006e021c10b823304260d24156800d0152025402081668023017c4f0895e801f004c024800f000201a4008801917ee005c07880890c421c1a00cc0e7018d005e5fb800f000201a4553401581ce0462009c00f000201a401e8005011602cc597401182f600dc078832501da022455b8706801f017c01e89e112c22c7436b86db12a217142f480b300ce080c48340018002003c5a98048801f013c4188001801e00b400880010026080c01c40118db60124007801f00bd003e0138011001e009c01e807d00de00d401f8033004a005c4098b0f0fd6006400a805100b235e402140198076004200bc025001600a400c805700de0044016803b002a027401d8051002e14f4057401780fa00ec02883e70aa2005c3c287e900b2010a00bc4b70fba29243bc811d0f76005c138801b0ff61fac02c8021073a18d42c54021805e3064023401b819a006a00bc02b0042005c026839d163d00ce0198010807f00f402b80110cd200ec02840338642035c0868cfb0c9603b4019814f03da037400640118022252201ec1f70dae176c0d240118022)) (q (ReplayFast.packedGroup 2 0xc4004800301fa1b5a005c0790012000c0274009809e01d4000803102450016002800101e2039c41c806304320262002c00106361c1467d808901aa18940468a8e800700041958a5c80030024024800b001e004400080091a3a18f4002801d0c062db40678bb71a860564001400180020124004c00f0022) (ReplayFast.packedGroup 1 0x3800300021c4c081865513ea041c53540038006017c00180050091000e0058001009e))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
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
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h58 h61 h63 h64 h123 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u91 := (R u27 Z1322 27)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u62 := (R u63 (R u61 (R u57 Z3106 57) 61) 63)
  have u53 := (R u63 (R u61 (R u57 Z3116 57) 61) 63)
  have u45 := (R u63 (R u61 (R u57 Z3117 57) 61) 63)
  have u29 := (R u63 (R u61 (R u57 Z3118 57) 61) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3831,(R u1 Z16 1),(R u1 Z16 1)⟩,Z994,Z1842,Z2684⟩,⟨⟨Z315,Z3958,Z315,Z315⟩,Z1194,Z2048,Z2845⟩,⟨⟨Z575,(R Z4030 u62 62),Z575,Z575⟩,Z1468,Z2340,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z775,Z4116,Z775,Z775⟩,Z1635,Z2484,Z3570⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3902,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1048,Z1895,Z2729⟩,⟨⟨Z431,Z3974,Z431,Z431⟩,(R Z1295 u58 58),Z2158,Z2886⟩,⟨⟨(R Z628 u69 69),Z4050,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1514,Z2371,(R Z3312 u127 127)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z4134 u45 45),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1720,(R (R Z2591 u113 113) u122 122),Z3632⟩⟩,⟨⟨⟨Z163,Z3920,Z163,Z163⟩,(R u70 Z1102 70),(R u70 Z1949 70),Z2783⟩,⟨⟨Z472,Z3994,Z472,Z472⟩,(R u27 Z1379 27),(R u123 Z2215 123),Z2906⟩,⟨⟨(R u70 Z677 70),(R (R Z4081 u29 29) u45 45),(R u70 Z677 70),(R u70 Z677 70)⟩,(R u63 Z1544 63),Z2409,Z3352⟩,⟨⟨Z892,(R Z4153 u53 53),Z892,Z892⟩,Z1748,(R u123 Z2640 123),Z3718⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3936 u62 62),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),(R u71 Z2003 71),Z2803⟩,⟨⟨Z538,Z4010,Z538,Z538⟩,Z1412,Z2267,(R u123 Z3083 123)⟩,⟨⟨(R u71 Z729 71),Z4098,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1613 u64 64),Z2464,Z3437⟩,⟨Z937,Z1796,Z2661,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1000,Z1849,Z2688⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3962 u45 45),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1202,Z2059,(R Z2857 u127 127)⟩,⟨⟨Z579,Z4036,Z579,Z579⟩,(R (R Z1479 u89 89) u125 125),Z2357,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z784,Z4120,Z784,Z784⟩,Z1639,Z2541,Z3577⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3906,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1071 6),(R u6 Z1920 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z450,Z3980,Z450,Z450⟩,(R (R Z1318 u89 89) u122 122),(R (R Z2166 u105 105) u122 122),Z2890⟩,⟨⟨(R u6 Z648 6),(R Z4054 u45 45),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1519,Z2377,Z3317⟩,⟨⟨Z860,(R (R Z4138 u45 45) u62 62),Z860,Z860⟩,Z1725,Z2613,Z3653⟩⟩,⟨⟨⟨Z189,Z3924,Z189,Z189⟩,(R u7 Z1118 7),(R u7 Z1965 7),Z2787⟩,⟨⟨(R u27 Z484 27),(R Z3998 u45 45),(R u27 Z484 27),(R u27 Z484 27)⟩,(R u27 Z1383 27),Z2252,Z2910⟩,⟨⟨(R u7 Z695 7),(R (R Z4085 u29 29) u53 53),(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1582 u91 91) u127 127),Z2421,Z3375⟩,⟨⟨Z897,(R Z4158 u53 53),Z897,Z897⟩,Z1757,Z2649,Z3724⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3944,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1158,Z2016,(R u63 Z2811 63)⟩,⟨⟨(R Z553 u44 44),Z4016,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1416,Z2271,(R u123 Z3087 123)⟩,⟨⟨Z739,Z4103,Z739,Z739⟩,Z1618,Z2468,Z3470⟩,⟨Z951,Z1803,Z2665,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1032,Z1880,Z2692⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3966,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1212,Z2063,Z2869⟩,⟨⟨Z612,Z4040,Z612,Z612⟩,Z1493,Z2361,Z3304⟩,⟨⟨Z790,Z4125,Z790,Z790⟩,(R u65 Z1679 65),(R Z2567 u58 58),Z3602⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3912 u29 29),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1086 70),(R u6 Z1925 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z457,Z3984,Z457,Z457⟩,(R (R u27 (R Z1344 u25 25) 27) u59 59),Z2170,Z2897⟩,⟨⟨(R u70 Z661 70),(R Z4058 u53 53),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1525,Z2382,Z3321⟩,⟨⟨Z875,Z4143,Z875,Z875⟩,Z1733,(R Z2619 u59 59),Z3696⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3928,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1129 7),(R u71 Z1988 71),Z2792⟩,⟨⟨Z501,Z4002,Z501,Z501⟩,Z1387,Z2258,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨(R u7 Z706 7),Z4090,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1587,Z2435,Z3382⟩,⟨⟨(R u27 Z907 27),(R Z4163 u62 62),(R u27 Z907 27),(R u27 Z907 27)⟩,Z1773,Z2653,Z3759⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3948,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1172,Z2025,(R u63 Z2823 63)⟩,⟨⟨Z560,Z4022,Z560,Z560⟩,Z1420,Z2317,Z3097⟩,⟨⟨Z751,Z4107,Z751,Z751⟩,Z1622,Z2472,Z3512⟩,⟨Z976,(R Z1825 u44 44),Z2675,Z3792⟩⟩⟩,⟨⟨⟨⟨Z35,Z3886,Z35,Z35⟩,Z1039,Z1886,Z2696⟩,⟨⟨(R u65 Z405 65),(R Z3970 u53 53),(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1291 u25 25) u58 58),(R (R (R Z2140 u41 41) u44 44) u58 58),(R Z2881 u64 64)⟩,⟨⟨Z619,Z4044,Z619,Z619⟩,Z1510,Z2366,Z3308⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4129,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1705,Z2586,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3916,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1095 70),(R u70 Z1941 70),(R (R Z2777 u53 53) u62 62)⟩,⟨⟨Z466,Z3990,Z466,Z466⟩,Z1375,(R (R Z2195 u44 44) u59 59),Z2902⟩,⟨⟨(R u70 Z670 70),(R Z4077 u29 29),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1534,(R u63 Z2390 63),Z3337⟩,⟨⟨Z882,(R Z4148 u53 53),Z882,Z882⟩,Z1743,(R u123 Z2629 123),Z3712⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3932,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1144 71),(R u71 Z1997 71),Z2797⟩,⟨⟨(R Z524 u91 91),(R Z4006 u53 53),(R Z524 u91 91),(R Z524 u91 91)⟩,Z1392,Z2263,(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z721 71),Z4094,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1601,(R (R Z2456 u44 44) u64 64),Z3410⟩,⟨(R u27 Z916 27),Z1778,Z2657,Z3763⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3954,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1181,Z2038,Z2836⟩,⟨⟨Z568,Z4026,Z568,Z568⟩,(R Z1426 u91 91),(R Z2326 u125 125),Z3199⟩,⟨⟨Z760,(R Z4111 u62 62),Z760,Z760⟩,Z1628,Z2479,Z3564⟩,⟨Z981,Z1836,Z2679,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3854,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z996,Z1846,Z2685⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3959,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1196,Z2049,(R Z2853 u127 127)⟩,⟨⟨Z576,Z4032,Z576,Z576⟩,(R (R Z1476 u89 89) u125 125),Z2342,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z777,Z4117,Z777,Z777⟩,Z1636,Z2485,Z3572⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3903,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1051 u69 69),(R Z1900 u69 69),Z2730⟩,⟨⟨Z437,(R Z3975 u62 62),Z437,Z437⟩,Z1307,Z2161,Z2887⟩,⟨⟨Z633,Z4051,Z633,Z633⟩,Z1516,Z2372,(R Z3313 u127 127)⟩,⟨⟨Z845,(R (R Z4135 u45 45) u53 53),Z845,Z845⟩,Z1721,(R (R Z2592 u113 113) u122 122),Z3641⟩⟩,⟨⟨⟨Z164,(R Z3921 u45 45),Z164,Z164⟩,(R u70 Z1103 70),(R u70 Z1950 70),Z2784⟩,⟨⟨Z473,Z3995,Z473,Z473⟩,(R u27 Z1380 27),(R u123 Z2216 123),Z2907⟩,⟨⟨(R u70 Z679 70),(R Z4082 u29 29),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u63 (R u27 Z1552 27) 63),Z2410,Z3353⟩,⟨⟨Z894,Z4154,Z894,Z894⟩,Z1749,(R Z2643 u113 113),Z3719⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3940,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1153 71),(R u71 Z2004 71),Z2804⟩,⟨⟨(R Z550 u44 44),(R Z4011 u62 62),(R Z550 u44 44),(R Z550 u44 44)⟩,Z1413,Z2268,(R u123 Z3084 123)⟩,⟨⟨(R u71 Z730 71),Z4099,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1614,Z2465,Z3439⟩,⟨(R Z945 u91 91),Z1797,Z2662,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1001,Z1850,Z2689⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3963,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1204,Z2060,(R Z2858 u127 127)⟩,⟨⟨(R (R (R Z604 u5 5) u29 29) u45 45),Z4037,(R (R (R Z604 u5 5) u29 29) u45 45),(R (R (R Z604 u5 5) u29 29) u45 45)⟩,(R (R Z1480 u89 89) u125 125),Z2358,Z3301⟩,⟨⟨Z786,(R Z4121 u62 62),Z786,Z786⟩,(R u1 Z1644 1),(R (R Z2562 u49 49) u58 58),Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3907,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1073 6),(R u6 Z1921 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z451,Z3981,Z451,Z451⟩,(R (R Z1319 u89 89) u122 122),(R (R Z2167 u105 105) u122 122),Z2891⟩,⟨⟨(R u6 Z650 6),Z4055,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1520,Z2378,Z3318⟩,⟨⟨Z863,Z4140,Z863,Z863⟩,Z1727,(R (R Z2615 u49 49) u59 59),Z3654⟩⟩,⟨⟨⟨Z190,Z3925,Z190,Z190⟩,(R u7 Z1120 7),(R u7 Z1976 7),Z2788⟩,⟨⟨Z487,Z3999,Z487,Z487⟩,(R u27 Z1384 27),Z2253,Z2911⟩,⟨⟨(R u7 Z700 7),(R Z4086 u29 29),(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1583 u91 91) u127 127),(R Z2432 u127 127),Z3376⟩,⟨⟨Z898,(R Z4159 u53 53),Z898,Z898⟩,Z1760,Z2650,Z3749⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3945,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1163,Z2019,Z2813⟩,⟨⟨Z554,(R Z4018 u29 29),Z554,Z554⟩,Z1417,Z2304,(R u123 Z3088 123)⟩,⟨⟨Z745,(R Z4104 u45 45),Z745,Z745⟩,Z1619,Z2469,Z3486⟩,⟨Z957,(R Z1820 u44 44),Z2666,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1034,Z1881,Z2693⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3967,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1213,Z2117,Z2875⟩,⟨⟨Z613,Z4041,Z613,Z613⟩,(R (R Z1505 u29 29) u62 62),Z2362,Z3305⟩,⟨⟨Z791,Z4126,Z791,Z791⟩,(R (R Z1687 u105 105) u113 113),Z2579,Z3603⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3913,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1089 70),(R u70 Z1935 70),Z2753⟩,⟨⟨Z459,(R Z3987 u29 29),Z459,Z459⟩,(R (R u27 (R Z1345 u25 25) 27) u59 59),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2898⟩,⟨⟨(R u70 Z664 70),Z4059,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1526,Z2387,Z3327⟩,⟨⟨Z876,Z4144,Z876,Z876⟩,Z1736,(R (R Z2620 u49 49) u59 59),Z3707⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3929 u53 53),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1130 7),(R u71 Z1991 71),Z2793⟩,⟨⟨Z504,Z4003,Z504,Z504⟩,Z1388,Z2260,(R (R u123 (R Z3050 u91 91) 123) u127 127)⟩,⟨⟨(R u71 Z714 71),Z4091,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1589,Z2437,Z3384⟩,⟨⟨(R u27 Z909 27),(R Z4165 u62 62),(R u27 Z909 27),(R u27 Z909 27)⟩,Z1774,Z2654,Z3760⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3951 u29 29),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1174,Z2028,(R u63 Z2824 63)⟩,⟨⟨Z561,(R Z4023 u45 45),Z561,Z561⟩,Z1421,(R (R Z2323 u105 105) u125 125),Z3098⟩,⟨⟨Z752,(R Z4108 u53 53),Z752,Z752⟩,Z1623,Z2473,Z3515⟩,⟨Z977,Z1826,Z2676,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3897,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1041,Z1889,Z2697⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3971,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1292 u25 25) u58 58),(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z2883 u64 64)⟩,⟨⟨Z622,Z4045,Z622,Z622⟩,Z1511,Z2367,Z3309⟩,⟨⟨(R u65 Z821 65),(R Z4130 u62 62),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1707,(R (R Z2588 u113 113) u122 122),Z3618⟩⟩,⟨⟨⟨Z141,Z3917,Z141,Z141⟩,(R u70 Z1097 70),(R u70 Z1944 70),Z2780⟩,⟨⟨Z468,Z3991,Z468,Z468⟩,(R u27 Z1376 27),(R u123 Z2202 123),Z2903⟩,⟨⟨(R u70 Z673 70),(R Z4078 u29 29),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u27 Z1540 27),(R u63 Z2392 63),Z3339⟩,⟨⟨Z884,Z4149,Z884,Z884⟩,Z1744,Z2630,Z3713⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3933,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1146 71),(R u71 Z1999 71),Z2800⟩,⟨⟨(R Z525 u91 91),Z4007,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1393,Z2264,(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z723 71),Z4095,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1609 u64 64),(R (R Z2458 u44 44) u64 64),Z3432⟩,⟨Z925,Z1780,Z2658,Z3775⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3955,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1184,Z2042,Z2838⟩,⟨⟨Z569,(R Z4027 u53 53),Z569,Z569⟩,Z1456,(R (R Z2327 u105 105) u125 125),Z3200⟩,⟨⟨Z769,Z4113,Z769,Z769⟩,Z1629,Z2481,Z3566⟩,⟨Z982,Z1837,Z2680,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,Z998,Z1847,Z2686⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3960,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1198,Z2051,(R Z2854 u127 127)⟩,⟨⟨Z577,(R Z4034 u29 29),Z577,Z577⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2353 u45 45) u62 62),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z778,(R Z4118 u53 53),Z778,Z778⟩,Z1637,Z2486,Z3574⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3904,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1053 u69 69),(R Z1901 u69 69),Z2736⟩,⟨⟨Z440,(R Z3976 u62 62),Z440,Z440⟩,Z1312,(R (R Z2164 u105 105) u122 122),Z2888⟩,⟨⟨(R u6 Z644 6),Z4052,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1517,Z2374,(R Z3314 u127 127)⟩,⟨⟨Z854,(R Z4136 u45 45),Z854,Z854⟩,Z1722,Z2594,Z3645⟩⟩,⟨⟨⟨Z187,(R Z3922 u45 45),Z187,Z187⟩,Z1105,(R u70 Z1951 70),Z2785⟩,⟨⟨Z474,Z3996,Z474,Z474⟩,(R u27 Z1381 27),(R Z2218 u105 105),Z2908⟩,⟨⟨Z682,(R Z4083 u29 29),Z682,Z682⟩,Z1562,Z2412,Z3372⟩,⟨⟨Z895,Z4155,Z895,Z895⟩,Z1751,Z2647,Z3721⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3942,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1155 71),Z2005,Z2805⟩,⟨⟨(R Z551 u44 44),(R Z4012 u62 62),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1414,Z2269,(R u123 Z3085 123)⟩,⟨⟨(R u71 Z732 71),(R Z4100 u62 62),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1615,Z2466,Z3441⟩,⟨(R Z949 u91 91),Z1798,Z2663,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1002,Z1851,Z2690⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3964,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1207,Z2061,Z2859⟩,⟨⟨Z609,Z4038,Z609,Z609⟩,Z1481,Z2359,Z3302⟩,⟨⟨Z787,(R Z4123 u45 45),Z787,Z787⟩,(R u65 Z1670 65),(R (R Z2563 u49 49) u58 58),Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3908,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1076 6),(R u6 Z1923 6),(R Z2750 u125 125)⟩,⟨⟨Z453,Z3982,Z453,Z453⟩,(R (R Z1320 u89 89) u122 122),(R (R Z2168 u105 105) u122 122),Z2892⟩,⟨⟨(R u6 Z651 6),Z4056,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1522,Z2380,Z3319⟩,⟨⟨Z872,Z4141,Z872,Z872⟩,Z1730,(R (R Z2616 u49 49) u59 59),Z3656⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3926,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1124 7),(R u7 Z1977 7),Z2790⟩,⟨⟨(R u27 Z490 27),Z4000,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u27 Z1385 27),Z2255,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u7 Z703 7),(R Z4087 u29 29),(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1585 u91 91) u127 127),(R Z2433 u127 127),Z3378⟩,⟨⟨Z902,(R (R Z4160 u53 53) u62 62),Z902,Z902⟩,Z1763,Z2651,Z3756⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3946,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1168,Z2022,(R u63 Z2814 63)⟩,⟨⟨Z555,Z4019,Z555,Z555⟩,Z1418,Z2306,Z3095⟩,⟨⟨Z746,Z4105,Z746,Z746⟩,Z1620,Z2470,Z3508⟩,⟨Z973,(R Z1823 u44 44),Z2667,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1035,Z1883,Z2694⟩,⟨⟨(R u65 Z396 65),Z3968,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1214,Z2135,Z2878⟩,⟨⟨Z616,Z4042,Z616,Z616⟩,Z1508,Z2363,Z3306⟩,⟨⟨Z792,(R Z4127 u53 53),Z792,Z792⟩,Z1693,Z2580,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3914,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1091 70),(R u70 Z1938 70),Z2765⟩,⟨⟨Z460,(R Z3988 u29 29),Z460,Z460⟩,(R (R u27 (R Z1346 u25 25) 27) u59 59),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2899⟩,⟨⟨(R u70 Z667 70),Z4060,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1528,(R u63 Z2388 63),Z3331⟩,⟨⟨Z878,(R Z4145 u62 62),Z878,Z878⟩,Z1741,(R u123 Z2625 123),Z3708⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3930 u53 53),(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1139 71),(R u71 Z1993 71),Z2794⟩,⟨⟨Z507,Z4004,Z507,Z507⟩,Z1390,Z2261,Z3052⟩,⟨⟨(R u71 Z717 71),Z4092,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1590,Z2444,Z3403⟩,⟨Z911,Z1775,Z2655,Z3761⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3952 u29 29),(R u71 Z309 71),(R u71 Z309 71)⟩,Z1176,Z2033,Z2833⟩,⟨⟨Z565,Z4024,Z565,Z565⟩,(R Z1422 u91 91),(R Z2324 u105 105),(R Z3104 u122 122)⟩,⟨⟨Z755,Z4109,Z755,Z755⟩,Z1626,Z2475,Z3546⟩,⟨Z978,Z1828,Z2677,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3900,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1043,Z1890,Z2698⟩,⟨⟨Z421,Z3972,Z421,Z421⟩,(R (R Z1293 u25 25) u58 58),(R (R Z2143 u44 44) u58 58),(R Z2884 u64 64)⟩,⟨⟨Z625,(R Z4046 u62 62),Z625,Z625⟩,Z1512,Z2368,Z3310⟩,⟨⟨(R u65 Z824 65),(R Z4132 u45 45),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1710,(R (R Z2589 u113 113) u122 122),Z3619⟩⟩,⟨⟨⟨Z161,Z3918,Z161,Z161⟩,(R u70 Z1099 70),(R u70 Z1946 70),Z2781⟩,⟨⟨Z469,Z3992,Z469,Z469⟩,(R u27 Z1377 27),(R u123 Z2206 123),Z2904⟩,⟨⟨(R u70 Z674 70),(R Z4079 u29 29),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u63 (R u27 Z1541 27) 63),(R u63 Z2399 63),Z3341⟩,⟨⟨Z886,Z4150,Z886,Z886⟩,Z1745,(R u123 Z2638 123),Z3715⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3934,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),(R u71 Z2000 71),Z2801⟩,⟨⟨(R Z526 u91 91),Z4008,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1394,Z2265,(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨(R u71 Z726 71),Z4096,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1610 u64 64),(R (R Z2460 u44 44) u64 64),Z3433⟩,⟨Z928,Z1783,Z2659,Z3776⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3956,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1190,Z2043,Z2839⟩,⟨⟨Z570,Z4028,Z570,Z570⟩,Z1457,(R (R Z2328 u105 105) u125 125),Z3204⟩,⟨⟨Z771,(R Z4114 u45 45),Z771,Z771⟩,Z1633,Z2482,Z3568⟩,⟨Z988,Z1839,Z2681,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,Z999,Z1848,Z2687⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3961 u45 45),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1200,Z2054,(R Z2856 u127 127)⟩,⟨⟨Z578,Z4035,Z578,Z578⟩,(R Z1478 u125 125),Z2356,(R Z3210 u122 122)⟩,⟨⟨Z781,Z4119,Z781,Z781⟩,Z1638,Z2487,Z3575⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3905,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1069 6),(R u6 Z1918 6),Z2742⟩,⟨⟨Z448,Z3979,Z448,Z448⟩,(R (R Z1317 u89 89) u122 122),(R Z2165 u105 105),Z2889⟩,⟨⟨(R u6 Z647 6),Z4053,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1518,Z2376,(R Z3315 u127 127)⟩,⟨⟨Z856,(R Z4137 u45 45),Z856,Z856⟩,Z1724,Z2604,Z3652⟩⟩,⟨⟨⟨Z188,Z3923,Z188,Z188⟩,(R u7 Z1116 7),Z1952,Z2786⟩,⟨⟨Z481,(R Z3997 u45 45),Z481,Z481⟩,(R u27 Z1382 27),Z2250,Z2909⟩,⟨⟨(R u7 Z694 7),(R Z4084 u29 29),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1563,Z2419,Z3373⟩,⟨⟨Z896,(R Z4156 u62 62),Z896,Z896⟩,Z1754,Z2648,Z3722⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3943,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1156 71),Z2011,Z2806⟩,⟨⟨(R Z552 u44 44),Z4015,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1415,Z2270,(R u123 Z3086 123)⟩,⟨⟨Z735,Z4102,Z735,Z735⟩,Z1617,Z2467,Z3446⟩,⟨(R Z950 u91 91),Z1799,Z2664,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1003,Z1879,Z2691⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3965,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1210,Z2062,Z2862⟩,⟨⟨Z610,(R Z4039 u45 45),Z610,Z610⟩,Z1492,Z2360,Z3303⟩,⟨⟨Z789,Z4124,Z789,Z789⟩,(R u65 Z1673 65),(R (R Z2565 u49 49) u58 58),Z3598⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3911 u29 29),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1077 6),(R u6 Z1924 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z454,Z3983,Z454,Z454⟩,(R Z1321 u122 122),(R Z2169 u122 122),Z2896⟩,⟨⟨(R u6 Z653 6),Z4057,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1523,Z2381,Z3320⟩,⟨⟨Z873,(R Z4142 u53 53),Z873,Z873⟩,Z1731,(R (R Z2618 u49 49) u59 59),Z3689⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3927,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1127 7),(R u7 Z1978 7),Z2791⟩,⟨⟨(R u27 Z493 27),Z4001,(R u27 Z493 27),(R u27 Z493 27)⟩,Z1386,Z2256,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨(R u7 Z704 7),(R (R Z4088 u29 29) u62 62),(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1586 u91 91) u127 127),(R Z2434 u127 127),Z3380⟩,⟨⟨Z905,Z4162,Z905,Z905⟩,Z1769,Z2652,Z3758⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3947,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1170,Z2023,(R u63 Z2815 63)⟩,⟨⟨Z557,Z4021,Z557,Z557⟩,Z1419,Z2311,Z3096⟩,⟨⟨Z749,Z4106,Z749,Z749⟩,Z1621,Z2471,Z3510⟩,⟨Z975,(R Z1824 u44 44),Z2674,Z3791⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3885,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1037,Z1884,Z2695⟩,⟨⟨(R u65 Z399 65),(R Z3969 u53 53),(R u65 Z399 65),(R u65 Z399 65)⟩,Z1269,(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z2880 u64 64)⟩,⟨⟨Z618,(R Z4043 u53 53),Z618,Z618⟩,Z1509,Z2365,Z3307⟩,⟨⟨(R u1 Z795 1),Z4128,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1701,Z2583,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3915,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1093 70),(R u70 Z1940 70),Z2766⟩,⟨⟨Z463,Z3989,Z463,Z463⟩,(R (R u27 Z1347 27) u59 59),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2901⟩,⟨⟨(R u70 Z668 70),(R Z4061 u62 62),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1533,Z2389,Z3335⟩,⟨⟨Z880,Z4147,Z880,Z880⟩,Z1742,Z2627,Z3710⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3931,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1142 71),(R u71 Z1994 71),Z2796⟩,⟨⟨(R Z521 u91 91),(R Z4005 u53 53),(R Z521 u91 91),(R Z521 u91 91)⟩,Z1391,Z2262,(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z720 71),(R Z4093 u45 45),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1595,Z2450,Z3405⟩,⟨(R u27 Z913 27),Z1777,Z2656,Z3762⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3953,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1178,Z2034,Z2835⟩,⟨⟨Z567,Z4025,Z567,Z567⟩,(R Z1423 u91 91),(R (R Z2325 u105 105) u125 125),Z3198⟩,⟨⟨Z758,Z4110,Z758,Z758⟩,Z1627,Z2476,Z3563⟩,⟨Z979,Z1832,Z2678,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3901,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1045,Z1892,Z2699⟩,⟨⟨Z424,Z3973,Z424,Z424⟩,(R (R Z1294 u25 25) u58 58),Z2154,(R Z2885 u64 64)⟩,⟨⟨(R Z627 u69 69),(R Z4049 u29 29),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1513,Z2369,(R Z3311 u127 127)⟩,⟨⟨(R u65 Z830 65),(R Z4133 u45 45),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1716,(R Z2590 u113 113),Z3620⟩⟩,⟨⟨⟨Z162,Z3919,Z162,Z162⟩,(R u70 Z1100 70),(R u70 Z1947 70),Z2782⟩,⟨⟨Z471,Z3993,Z471,Z471⟩,(R u27 Z1378 27),Z2214,Z2905⟩,⟨⟨(R u70 Z676 70),(R Z4080 u29 29),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u63 Z1543 63),(R u63 Z2401 63),Z3351⟩,⟨⟨Z889,(R Z4151 u62 62),Z889,Z889⟩,Z1746,Z2639,Z3716⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3935 u62 62),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),(R u71 Z2002 71),Z2802⟩,⟨⟨Z528,Z4009,Z528,Z528⟩,Z1395,Z2266,(R (R (R (R Z3077 u44 44) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z727 71),(R Z4097 u53 53),(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1612 u64 64),(R (R Z2461 u44 44) u64 64),Z3434⟩,⟨Z931,Z1795,Z2660,Z3778⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3957,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1191,Z2045,Z2844⟩,⟨⟨Z574,Z4029,Z574,Z574⟩,Z1462,Z2329,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z772,Z4115,Z772,Z772⟩,Z1634,Z2483,Z3569⟩,⟨Z990,Z1841,Z2683,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
