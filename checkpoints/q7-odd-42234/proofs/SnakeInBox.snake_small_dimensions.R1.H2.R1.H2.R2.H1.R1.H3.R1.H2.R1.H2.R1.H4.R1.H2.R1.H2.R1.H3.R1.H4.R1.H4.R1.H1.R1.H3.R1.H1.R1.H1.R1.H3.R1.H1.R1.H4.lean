import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2458786 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1876149) (lf 155655) (lf 155655)) (node (lf 55528894308389) (lf 12483338298) (lf 55528894308389) (lf 55528894308389)) (lf 17114325175) (lf 12765570287955624935450)) (node (node (lf 647215) (lf 3227913) (lf 647215) (lf 647215)) (node (lf 10994520702001000833058) (lf 12483436602) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8412670172895966150788) (lf 140202699579551)) (node (node (lf 47832447049751) (lf 3359031) (lf 47832447049751) (lf 47832447049751)) (node (lf 8855234388183685070992) (lf 128654940913716) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 129207314784459) (lf 1908841)) (node (node (lf 2214830101) (lf 3408225) (lf 2214830101) (lf 2214830101)) (node (lf 101717107875993) (lf 16107913306) (lf 101717107875993) (lf 101717107875993)) (lf 8855446076609906933904) (lf 139104127639781))) (node (node (node (lf 873787397950718084) (lf 208915598639164) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 1966213) (lf 1368103) (lf 1368103)) (lf 1548473) (lf 53332555816989)) (node (node (lf 1187977) (lf 3195157) (lf 1187977) (lf 1187977)) (node (lf 1053944579064422562) (lf 1966097) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 118211393167559) (lf 8302034753247350751392)) (node (node (lf 7896026205551489900678) (lf 3309887) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 33538930286629) (lf 138550679928886) (lf 33538930286629) (lf 33538930286629)) (lf 7315628109) (lf 128108608659625)) (node (node (lf 1302559) (lf 3178857) (lf 1302559) (lf 1302559)) (node (lf 34638576115739) (lf 139653278580836) (lf 34638576115739) (lf 34638576115739)) (lf 1531270608053633044) (lf 69826438324271))) (node (node (node (lf 1630343) (lf 17114833137) (lf 1630343) (lf 1630343)) (node (lf 100617059360931) (lf 13422362631) (lf 100617059360931) (lf 100617059360931)) (lf 6644392003) (lf 139103053766869)) (node (node (lf 10403094675) (lf 3522845) (lf 10403094675) (lf 10403094675)) (node (lf 15906218149) (lf 123155503644696) (lf 15906218149) (lf 15906218149)) (lf 12101424440460528091144) (lf 59930430971941)) (node (node (lf 119307280490633) (lf 3195211) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772698647) (lf 119860189937736) (lf 31339772698647) (lf 31339772698647)) (lf 7449747535) (lf 9150666052578913616040)) (node (node (lf 12819095707) (lf 3424627) (lf 12819095707) (lf 12819095707)) (lf 68723570860085) (lf 1540278906820018198) (lf 140203773485263))) (node (node (node (lf 1286289) (lf 1144052860462170336) (lf 1286289) (lf 1286289)) (node (lf 92919941079177) (lf 1966215) (lf 92919941079177) (lf 92919941079177)) (lf 97926090784102505085681668) (lf 69825364451359)) (node (node (lf 117108257235091) (lf 3424553) (lf 117108257235091) (lf 117108257235091)) (node (lf 11745452199) (lf 125355600674856) (lf 11745452199) (lf 11745452199)) (lf 8560226109437932765320) (lf 57731273482311)) (node (node (lf 102814874558611) (lf 3473749) (lf 102814874558611) (lf 102814874558611)) (node (lf 66524279136309) (lf 136353669906516) (lf 66524279136309) (lf 66524279136309)) (lf 16040845519) (lf 130857723322570)) (node (node (lf 2617548835) (lf 3383707) (lf 2617548835) (lf 2617548835)) (lf 9298010295745849426076) (lf 136903762043081) (lf 16175177937)))) (node (node (node (node (lf 548883) (lf 991336) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 14228168788) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309471) (lf 122610379350171)) (node (node (lf 1695889) (lf 3244301) (lf 1695889) (lf 1695889)) (node (lf 129204361732267) (lf 14228267092) (lf 129204361732267) (lf 129204361732267)) (lf 56629748359235) (lf 9371954918371161129118)) (node (node (lf 87421443301523) (lf 3178809) (lf 87421443301523) (lf 87421443301523)) (node (lf 3557187603) (lf 139650057355316) (lf 3557187603) (lf 3557187603)) (lf 129207314768067) (lf 66527500755017)) (node (node (lf 6241361941) (lf 3375461) (lf 6241361941) (lf 6241361941)) (node (lf 12416622745) (lf 125359358771296) (lf 12416622745) (lf 12416622745)) (lf 5704933395) (lf 139104127639725))) (node (node (node (lf 565253) (lf 16980484317) (lf 565253) (lf 565253)) (node (lf 30239724199971) (lf 16912523388) (lf 30239724199971) (lf 30239724199971)) (lf 1515681) (lf 53332555767885)) (node (node (lf 1204243) (lf 3211543) (lf 1204243) (lf 1204243)) (node (lf 7315234859) (lf 16912449553) (lf 7315234859) (lf 7315234859)) (lf 127007486173379) (lf 6778806307)) (node (node (lf 31337759301653) (lf 3178821) (lf 31337759301653) (lf 31337759301653)) (node (lf 11363464596172608782356) (lf 117660227125306) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832738507) (lf 136904835915977)) (node (node (lf 6375612447) (lf 3391851) (lf 6375612447) (lf 6375612447)) (node (lf 11584825526706189451290) (lf 138553901154406) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 121510599237781) (lf 132507192090855))) (node (node (node (lf 79791760533807327459983364) (lf 2089209) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6715398561535624495238) (lf 14362001415) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13624729795) (lf 9298154428528259072156)) (node (node (lf 29138736029715) (lf 3293473) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719399) (lf 16107372568) (lf 3288719399) (lf 3288719399)) (lf 119310502125765) (lf 13134568224772871192612)) (node (node (lf 7969822190145161576596) (lf 3490125) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11437233557518980268054) (lf 128656283091016) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 6375989319) (lf 61030211084331)) (node (node (lf 14966841503) (lf 3252619) (lf 14966841503) (lf 14966841503)) (lf 68723570810909) (lf 122610110881943) (lf 9372026984762366017742))) (node (node (node (lf 1679493) (lf 3219847) (lf 1679493) (lf 1679493)) (node (lf 128104447385737) (lf 16912539772) (lf 128104447385737) (lf 128104447385737)) (lf 117111478853827) (lf 123710025195735)) (node (node (lf 117108525703317) (lf 3195179) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452263) (lf 136350717116456) (lf 16040452263) (lf 16040452263)) (lf 1663051) (lf 13208364209916567371814)) (node (node (lf 120407194820755) (lf 3408215) (lf 120407194820755) (lf 120407194820755)) (node (lf 31339638497305) (lf 123159664394326) (lf 31339638497305) (lf 31339638497305)) (lf 53331750395977) (lf 130857655943338)) (node (node (lf 6644129827) (lf 3506559) (lf 6644129827) (lf 6644129827)) (lf 69823216705591) (lf 123709622493337) (lf 811091)))) (node (node (node (node (lf 1335429) (lf 8121024568) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 15033171973) (lf 99517413531813) (lf 99517413531813)) (lf 140200551833775) (lf 999920078253801626)) (node (node (lf 1433759) (lf 3162383) (lf 1433759) (lf 1433759)) (node (lf 102816082649251) (lf 15033171985) (lf 102816082649251) (lf 102816082649251)) (lf 56630151012419) (lf 53332690051105)) (node (node (lf 118208171548823) (lf 3359035) (lf 118208171548823) (lf 118208171548823)) (node (lf 3959840803) (lf 117659958689846) (lf 3959840803) (lf 3959840803)) (lf 1679437) (lf 66527500738601)) (node (node (lf 10537361557) (lf 3506533) (lf 10537361557) (lf 10537361557)) (node (lf 16711622825) (lf 136354475212896) (lf 16711622825) (lf 16711622825)) (lf 6107586627) (lf 9298240007368016167116))) (node (node (node (lf 1613957) (lf 210015244632126) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952419553286) (lf 10200743943) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 4765294659) (lf 68725987057693)) (node (node (lf 5570207763) (lf 3408153) (lf 5570207763) (lf 5570207763)) (node (lf 7315365933) (lf 92369177608216) (lf 7315365933) (lf 7315365933)) (lf 8486430125394151096454) (lf 7181459523)) (node (node (lf 10330428896601853558792) (lf 3162439) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12685090997) (lf 126456320278586) (lf 12685090997) (lf 12685090997)) (lf 15906513101) (lf 132506789388489)) (node (node (lf 4228112407) (lf 3309933) (lf 4228112407) (lf 4228112407)) (node (lf 104466222637226) (lf 138554169589866) (lf 104466222637226) (lf 104466222637226)) (lf 121510330671253) (lf 140203907735783))) (node (node (node (lf 7379382255801213173892) (lf 2072825) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1384489) (lf 15033171975) (lf 1384489) (lf 1384489)) (lf 55530236715075) (lf 69825498701915)) (node (node (lf 29139004497941) (lf 3506467) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468971) (lf 98967321215016) (lf 7449468971) (lf 7449468971)) (lf 114912455614601) (lf 128108474179749)) (node (node (lf 1269787) (lf 3342673) (lf 1269787) (lf 1269787)) (node (lf 104465954168998) (lf 139651399532616) (lf 104465954168998) (lf 104465954168998)) (lf 14027448519) (lf 61030076801067)) (node (node (lf 53328528793625) (lf 3375485) (lf 53328528793625) (lf 53328528793625)) (lf 12685107357) (lf 122060287959190) (lf 9372026984762097385646))) (node (node (node (lf 918828892453732484) (lf 3326211) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8560118005452542083208) (lf 10201735192) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 125908377182403) (lf 123710025162959)) (node (node (lf 7822230220957683957892) (lf 3211569) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318524526761) (lf 102266661453876) (lf 97318524526761) (lf 97318524526761)) (lf 12175256455500821782594) (lf 128108608413863)) (node (node (lf 981871590655615122) (lf 3359067) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11511308765289750265880) (lf 16107880534) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 123709085573321) (lf 68726792478797)) (node (node (lf 11476983971) (lf 10200743941) (lf 11476983971) (lf 11476983971)) (lf 69823216672799) (lf 136903761928345) (lf 2072825)))) (node (node (node (node (lf 1597575) (lf 2072701) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 15435874309) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1564857) (lf 1810525)) (node (node (lf 139273) (lf 3293455) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 15435874321) (lf 837765199746654370) (lf 837765199746654370)) (lf 98531217785703672605851654) (lf 12986944728738600452128)) (node (node (lf 118209782145171) (lf 3277117) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339638579221) (lf 126456051843126) (lf 31339638579221) (lf 31339638579221)) (lf 5436448837) (lf 13282196222757233557544)) (node (node (lf 12684861589) (lf 3424615) (lf 12684861589) (lf 12684861589)) (node (lf 34638710399027) (lf 128658162139236) (lf 34638710399027) (lf 34638710399027)) (lf 51132995624981) (lf 1957999))) (node (node (node (lf 581639) (lf 17114718431) (lf 581639) (lf 581639)) (node (lf 127004935774371) (lf 12080021511) (lf 127004935774371) (lf 127004935774371)) (lf 5033746499) (lf 123709890978005)) (node (node (lf 3422773267) (lf 3195163) (lf 3422773267) (lf 3422773267)) (node (lf 15906218155) (lf 109961363914776) (lf 15906218155) (lf 15906218155)) (lf 57729259987013) (lf 57731139264549)) (node (node (lf 119307280507029) (lf 3424585) (lf 119307280507029) (lf 119307280507029)) (node (lf 1499191) (lf 138550948364346) (lf 1499191) (lf 1499191)) (lf 8707854109071898132676) (lf 132506789159081)) (node (node (lf 10805829783) (lf 3309935) (lf 10805829783) (lf 10805829783)) (node (lf 104466155389082) (lf 17047617662) (lf 104466155389082) (lf 104466155389082)) (lf 52232641470535) (lf 140203907735727))) (node (node (node (lf 630801) (lf 16712081633) (lf 630801) (lf 630801)) (node (lf 89464347826477860678582280) (lf 15435874311) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 46734412161093) (lf 69825498701903)) (node (node (lf 83417800140907063963435012) (lf 3211559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702699) (lf 116559507521576) (lf 11879702699) (lf 11879702699)) (lf 128107668906181) (lf 15369543845)) (node (node (lf 10404224882845128286226) (lf 3342675) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 104465886920854) (lf 125358553464916) (lf 104465886920854) (lf 104465886920854)) (lf 14966972619) (lf 13355938164155175485482)) (node (node (lf 10805813401) (lf 3473789) (lf 10805813401) (lf 10805813401)) (lf 139100906021037) (lf 123709622509781) (lf 16175194345))) (node (node (node (lf 253959) (lf 3482023) (lf 253959) (lf 253959)) (node (lf 58827831877675) (lf 12080783412) (lf 58827831877675) (lf 58827831877675)) (lf 125908377247941) (lf 122610245099679)) (node (node (lf 47830433718291) (lf 3424565) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879686313) (lf 119858847760436) (lf 11879686313) (lf 11879686313)) (lf 120410416455883) (lf 1071984270166769830)) (node (node (lf 2214830107) (lf 3277149) (lf 2214830107) (lf 2214830107)) (node (lf 101717107974297) (lf 123159932829786) (lf 101717107974297) (lf 101717107974297)) (lf 132506252353741) (lf 13429720636300764741676)) (node (node (lf 55528088969251) (lf 12080021509) (lf 55528088969251) (lf 55528088969251)) (lf 12819325087) (lf 1794139) (lf 2072805))))) (node (node (node (node (node (lf 286727) (lf 1745077) (lf 286727) (lf 286727)) (node (lf 55528894341157) (lf 13422362629) (lf 55528894341157) (lf 55528894341157)) (lf 17114325167) (lf 12765561280206010400794)) (node (node (lf 9961593105864873607174) (lf 3326217) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 10994736874783114616866) (lf 13422362641) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 8412670172896167501956) (lf 9371954918371161194702)) (node (node (lf 84022336846697872777953286) (lf 3408183) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691421747) (lf 16107601972) (lf 3691421747) (lf 3691421747)) (lf 120410416439491) (lf 66527500755045)) (node (node (lf 4093911069) (lf 3440993) (lf 4093911069) (lf 4093911069)) (node (lf 136901614297257) (lf 136354072559706) (lf 136901614297257) (lf 136901614297257)) (lf 5839167571) (lf 130307900350669))) (node (node (node (lf 73733) (lf 1711436585126035516) (lf 73733) (lf 73733)) (node (lf 56627600613411) (lf 16643981317) (lf 56627600613411) (lf 56627600613411)) (lf 12685025441) (lf 68725718605909)) (node (node (lf 1319057) (lf 3227925) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 1966225) (lf 1417261) (lf 1417261)) (lf 127007486189767) (lf 6913040483)) (node (node (lf 7896026205551422750854) (lf 3350935) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 33538930286613) (lf 139650191573046) (lf 33538930286613) (lf 33538930286613)) (lf 100344827939109294114947140) (lf 136905372803303)) (node (node (lf 2214846491) (lf 3228009) (lf 2214846491) (lf 2214846491)) (node (lf 11584834534455804051498) (lf 128658296356966) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 12544200348022960848916) (lf 69826438291535))) (node (node (node (lf 1122313) (lf 2089213) (lf 1122313) (lf 1122313)) (node (lf 127005338427555) (lf 13422878792) (lf 127005338427555) (lf 127005338427555)) (lf 97322144410151951708749891) (lf 121510733455517)) (node (node (lf 10403111059) (lf 3178785) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 125354526933016) (lf 15906349229) (lf 15906349229)) (lf 12101532526851584983048) (lf 13134568226422340206660)) (node (node (lf 119309428007061) (lf 3244363) (lf 119309428007061) (lf 119309428007061)) (node (lf 34638307680279) (lf 123158724870216) (lf 34638307680279) (lf 34638307680279)) (lf 5302214727) (lf 1925227)) (node (node (lf 14966579355) (lf 3473779) (lf 14966579355) (lf 14966579355)) (lf 68723570860077) (lf 1540282755446259734) (lf 140203773485231))) (node (node (node (lf 1417361) (lf 3162371) (lf 1417361) (lf 1417361)) (node (lf 128104447402149) (lf 16643981319) (lf 128104447402149) (lf 128104447402149)) (lf 97926681079912863791333380) (lf 69825364418639)) (node (node (lf 99516339626131) (lf 3457321) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819226795) (lf 126455112319016) (lf 12819226795) (lf 12819226795)) (lf 8560262138234951729288) (lf 61029942616135)) (node (node (lf 120407060603027) (lf 3490133) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339772715033) (lf 138552693194836) (lf 31339772715033) (lf 31339772715033)) (lf 8781650092566125297862) (lf 130857723322538)) (node (node (lf 2885984291) (lf 3408255) (lf 2885984291) (lf 2885984291)) (lf 1564735) (lf 119311441666201) (lf 16175177905)))) (node (node (node (node (lf 548899) (lf 8121024568) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 14362001413) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866551) (lf 121510733373595)) (node (node (lf 1302663) (lf 3260685) (lf 1302663) (lf 1302663)) (node (lf 102815948431523) (lf 14362001425) (lf 102815948431523) (lf 102815948431523)) (lf 47834058006599) (lf 9371954918370892693662)) (node (node (lf 100615582834835) (lf 3211577) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959873587) (lf 102266795671606) (lf 3959873587) (lf 3959873587)) (lf 981897982156300482) (lf 66527500754985)) (node (node (lf 6241624093) (lf 3391845) (lf 6241624093) (lf 6241624093)) (node (lf 16711622837) (lf 126458870415456) (lf 16711622837) (lf 16711622837)) (lf 6107619411) (lf 139104396091621))) (node (node (node (lf 1122437) (lf 2089087) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 17046741118) (lf 56628540137507) (lf 56628540137507)) (lf 1450145) (lf 68725987057749)) (node (node (lf 1543675923) (lf 3227927) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 16912621692) (lf 7315267629) (lf 7315267629)) (lf 127008023044291) (lf 7181492323)) (node (node (lf 31338296188951) (lf 3195205) (lf 31338296188951) (lf 31338296188951)) (node (lf 11363446580124630417428) (lf 119859250413626) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15906480331) (lf 136904835915945)) (node (node (lf 2080595991) (lf 3441003) (lf 2080595991) (lf 2080595991)) (node (lf 11584834533905444192282) (lf 139653412798566) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14564368581) (lf 140203907735787))) (node (node (node (lf 79791760605864921497911300) (lf 17114734817) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486285992611741450374) (lf 14362402902) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 111063963566275) (lf 9298167940976408625308)) (node (node (lf 46730922074131) (lf 3359011) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228259887) (lf 136349643374616) (lf 4228259887) (lf 4228259887)) (lf 128106595147973) (lf 13134568226422339960868)) (node (node (lf 7969822186296669536392) (lf 3178833) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11437260579116744491030) (lf 16107765832) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 7449731143) (lf 59930565173323)) (node (node (lf 8191210140627843104918) (lf 3449251) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11658617006051033448476) (lf 119311441649815) (lf 9372026984762366017710))) (node (node (node (lf 1417373) (lf 3227907) (lf 1417373) (lf 1417373)) (node (lf 6789194545579406164104) (lf 17046683655) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 125907571876035) (lf 123710025195727)) (node (node (lf 117110136316053) (lf 3244331) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040583343) (lf 138549740404776) (lf 16040583343) (lf 16040583343)) (lf 58829040083011) (lf 13208337187768711561254)) (node (node (lf 120409073901723) (lf 3424599) (lf 120409073901723) (lf 120409073901723)) (node (lf 66524279119913) (lf 125358687682646) (lf 66524279119913) (lf 66524279119913)) (lf 12396576851988690042896) (lf 1941613)) (node (node (lf 87650737709102135901454371) (lf 57349) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823216705583) (lf 119311307448473) (lf 811059)))) (node (node (node (node (lf 1597573) (lf 2040041) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 15033475168) (lf 125905692598437) (lf 125905692598437)) (lf 140200551833759) (lf 122060556427418)) (node (node (lf 1695903) (lf 3211535) (lf 1695903) (lf 1695903)) (node (lf 129204361715875) (lf 15033573472) (lf 129204361715875) (lf 129204361715875)) (lf 56630687883331) (lf 53332555735073)) (node (node (lf 118209782161559) (lf 3391803) (lf 118209782161559) (lf 118209782161559)) (node (lf 3959840787) (lf 119858981978166) (lf 3959840787) (lf 3959840787)) (lf 5436448843) (lf 57731139051561)) (node (node (lf 12684861595) (lf 3539301) (lf 12684861595) (lf 12684861595)) (node (lf 16711622809) (lf 138553498501216) (lf 16711622809) (lf 16711622809)) (lf 6107586579) (lf 9298240007368016167084))) (node (node (node (lf 73735) (lf 210015244501054) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 10201653272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5033730115) (lf 68725718556749)) (node (node (lf 1812127763) (lf 3424537) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 98966247473176) (lf 11879686315) (lf 11879686315)) (lf 8486466157489704943750) (lf 7181459491)) (node (node (lf 10330428900450345598984) (lf 3211591) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103915996881045) (lf 128655343566906) (lf 103915996881045) (lf 103915996881045)) (lf 14832738501) (lf 132506789388457)) (node (node (lf 6375596055) (lf 3342701) (lf 6375596055) (lf 6375596055)) (node (lf 104466222637210) (lf 139653681234026) (lf 104466222637210) (lf 104466222637210)) (lf 14295802005) (lf 132507192058063))) (node (node (node (lf 7379454313395251101828) (lf 16980517089) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 89462576903014139050622984) (lf 15033491552) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 46734412128323) (lf 53332690001999)) (node (node (lf 46731190542357) (lf 3178789) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243495) (lf 100066832859176) (lf 4228243495) (lf 4228243495)) (lf 128107668906183) (lf 15906676933)) (node (node (lf 50029859676187) (lf 3162451) (lf 50029859676187) (lf 50029859676187)) (node (lf 104465954168982) (lf 117661971955796) (lf 104465954168982) (lf 104465954168982)) (lf 14966989007) (lf 13355938164705535475786)) (node (node (lf 53328528777241) (lf 3391869) (lf 53328528777241) (lf 53328528777241)) (lf 16980091067) (lf 118761685827734) (lf 9372022478413690945710))) (node (node (node (lf 253969) (lf 3350935) (lf 253969) (lf 253969)) (node (lf 8560118009301034123400) (lf 11274616849) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 117111747322053) (lf 123710025162911)) (node (node (lf 7822230220957885309060) (lf 3309873) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702697) (lf 109963242962996) (lf 11879702697) (lf 11879702697)) (lf 12175328513094859710530) (lf 131407143297191)) (node (node (lf 981886983952629915) (lf 3391835) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11511308765289616048152) (lf 136353804124246) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 132505178595529) (lf 68726792478765)) (node (node (lf 93469629776035) (lf 10201636888) (lf 93469629776035) (lf 93469629776035)) (lf 11732412989545260630046) (lf 9150593986187843240136) (lf 2040037)))) (node (node (node (node (lf 1335443) (lf 68726792364093) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 15436128358) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1564849) (lf 53332555817045)) (node (node (lf 270353) (lf 3326223) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 15436226662) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 113812943986883) (lf 1585320401457250336)) (node (node (lf 118209782210711) (lf 3309885) (lf 118209782210711) (lf 118209782210711)) (node (lf 33538661834789) (lf 128655075131446) (lf 33538661834789) (lf 33538661834789)) (lf 7315529805) (lf 132506789404901)) (node (node (lf 14832345237) (lf 3457383) (lf 14832345237) (lf 14832345237)) (node (lf 33539064487979) (lf 16107995236) (lf 33539064487979) (lf 33539064487979)) (lf 46734814781461) (lf 69826438324327))) (node (node (node (lf 1122439) (lf 17114718399) (lf 1122439) (lf 1122439)) (node (lf 100617059377319) (lf 12080701492) (lf 100617059377319) (lf 100617059377319)) (lf 5570617411) (lf 123709890977997)) (node (node (lf 5570256915) (lf 3244315) (lf 5570256915) (lf 5570256915)) (node (lf 11879686309) (lf 116558433779736) (lf 11879686309) (lf 11879686309)) (lf 57729796874311) (lf 59930162520133)) (node (node (lf 119307817394327) (lf 3457353) (lf 119307817394327) (lf 119307817394327)) (node (lf 31339772796951) (lf 139650460008506) (lf 31339772796951) (lf 31339772796951)) (lf 1695823) (lf 136904835670185)) (node (node (lf 12819112095) (lf 3482023) (lf 12819112095) (lf 12819112095)) (node (lf 1548349) (lf 138555109113976) (lf 1548349) (lf 1548349)) (lf 47834326425623) (lf 140203773485287))) (node (node (node (lf 368669) (lf 2040049) (lf 368669) (lf 368669)) (node (lf 89464347826477860678565896) (lf 15436144742) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 55530505183301) (lf 69825498701855)) (node (node (lf 83418980732527781374738436) (lf 3227943) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11879702695) (lf 117659019165736) (lf 11879702695) (lf 11879702695)) (lf 128106595131529) (lf 1062977070777794724)) (node (node (lf 10404368998033204142098) (lf 3375445) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1515577) (lf 126458065109076) (lf 1515577) (lf 1515577)) (lf 16040714443) (lf 131407546245323)) (node (node (lf 15100813465) (lf 3506557) (lf 15100813465) (lf 15100813465)) (lf 12685058221) (lf 119311441764553) (lf 16175194321))) (node (node (node (lf 647175) (lf 3514795) (lf 647175) (lf 647175)) (node (lf 58827026554915) (lf 12214255633) (lf 58827026554915) (lf 58827026554915)) (lf 7822338331541218279556) (lf 140202699612367)) (node (node (lf 47830836387863) (lf 3473717) (lf 47830836387863) (lf 47830836387863)) (node (lf 132503030833321) (lf 123157382692916) (lf 132503030833321) (lf 132503030833321)) (lf 129206509478091) (lf 127558852591782)) (node (node (lf 1946378261) (lf 3318163) (lf 1946378261) (lf 1946378261)) (node (lf 12416639145) (lf 125358956118106) (lf 12416639145) (lf 12416639145)) (lf 132506252353737) (lf 132507057873125)) (node (node (lf 55528894275619) (lf 12080685108) (lf 55528894275619) (lf 55528894275619)) (lf 17114325179) (lf 51133398278171) (lf 2072789))))) (node (node (node (node (node (lf 548871) (lf 1135043460841767092) (lf 548871) (lf 548871)) (node (lf 88253503491431971867082756) (lf 13422862408) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 17114325151) (lf 12765570287405265141786)) (node (node (lf 1302673) (lf 3178765) (lf 1302673) (lf 1302673)) (node (lf 10994736881380318609451) (lf 13422960712) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 1630279) (lf 8265145767599913156766)) (node (node (lf 84023517438318590189256710) (lf 3424567) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959857203) (lf 136351522422836) (lf 3959857203) (lf 3959857203)) (lf 129206509461699) (lf 57731273498697)) (node (node (lf 6241394717) (lf 3490145) (lf 6241394717) (lf 6241394717)) (node (lf 136901614297241) (lf 138553095848026) (lf 136901614297241) (lf 136901614297241)) (lf 6107603027) (lf 130307900350637))) (node (node (node (lf 172037) (lf 1711436585126035516) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 16644087928) (lf 56628003282983) (lf 56628003282983)) (lf 1548465) (lf 51133398294557)) (node (node (lf 1450129) (lf 3277077) (lf 1450129) (lf 1450129)) (node (lf 3020251173) (lf 16643981329) (lf 3020251173) (lf 3020251173)) (lf 127008023060679) (lf 7181475939)) (node (node (lf 1253401) (lf 3547567) (lf 1253401) (lf 1253401)) (node (lf 31339638464533) (lf 109963645616186) (lf 31339638464533) (lf 31339638464533)) (lf 14027432139) (lf 132506789404873)) (node (node (lf 2214846487) (lf 3260777) (lf 2214846487) (lf 2214846487)) (node (lf 11584834534455804051482) (lf 16108011622) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1531274456545656852) (lf 69826438291503))) (node (node (node (lf 40134926082057) (lf 17114800369) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875298467) (lf 14227767303) (lf 127005875298467) (lf 127005875298467)) (lf 13356277955) (lf 139103053766861)) (node (node (lf 84672462880915) (lf 3211553) (lf 84672462880915) (lf 84672462880915)) (node (lf 8707709976289488486564) (lf 126454038577176) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 12101532530700077006856) (lf 13134568226422340206628)) (node (node (lf 6789122479188201341064) (lf 3293515) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437260579666835947558) (lf 125357748158536) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6375989323) (lf 61030211084387)) (node (node (lf 12819095703) (lf 3506547) (lf 12819095703) (lf 12819095703)) (lf 68723570860061) (lf 12617996332616565440534) (lf 140203773452495))) (node (node (node (lf 1679505) (lf 3187075) (lf 1679505) (lf 1679505)) (node (lf 128105521160359) (lf 16644104312) (lf 128105521160359) (lf 128105521160359)) (lf 97926681115943859833552900) (lf 69825364418591)) (node (node (lf 117108525670547) (lf 3522857) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040452267) (lf 128654135607336) (lf 16040452267) (lf 16040452267)) (lf 8560262142083443769480) (lf 61029942616103)) (node (node (lf 120409073885339) (lf 3539285) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279136297) (lf 139652204838996) (lf 66524279136297) (lf 66524279136297)) (lf 1712209) (lf 1071986469458493610)) (node (node (lf 6644080675) (lf 3441023) (lf 6644080675) (lf 6644080675)) (lf 34638576148527) (lf 136903762043033) (lf 16175145137)))) (node (node (node (node (lf 9518817198302440767492) (lf 991288) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 14362386518) (lf 125905424130211) (lf 125905424130211)) (lf 140200551866543) (lf 122610245001371)) (node (node (lf 1433735) (lf 3293453) (lf 1433735) (lf 1433735)) (node (lf 129204227498147) (lf 14362484822) (lf 129204227498147) (lf 129204227498147)) (lf 56630151028807) (lf 9371950412022486253726)) (node (node (lf 118207768879251) (lf 3227961) (lf 118207768879251) (lf 118207768879251)) (node (lf 3691405347) (lf 109963377180726) (lf 3691405347) (lf 3691405347)) (lf 1053955576194228418) (lf 57731273269289)) (node (node (lf 85837127663781805736280084) (lf 3424613) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 101716973658265) (lf 128657893703776) (lf 101716973658265) (lf 101716973658265)) (lf 5839151171) (lf 132507057823949))) (node (node (node (lf 1220741) (lf 69826438225983) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 139271) (lf 56628540203047) (lf 56628540203047)) (lf 855787295642878112) (lf 53332555767837)) (node (node (lf 1812111379) (lf 3277079) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 17046683665) (lf 4094009381) (lf 4094009381)) (lf 127008023109831) (lf 6913024067)) (node (node (lf 31338296188949) (lf 3227973) (lf 31338296188949) (lf 31338296188949)) (node (lf 11363464594523139899412) (lf 123157785346106) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027432133) (lf 128108608430249)) (node (node (lf 4228112411) (lf 3457387) (lf 4228112411) (lf 4228112411)) (node (lf 103916399583387) (lf 16108044394) (lf 103916399583387) (lf 103916399583387)) (lf 14564368533) (lf 132507192090831))) (node (node (node (lf 110512261243017) (lf 2089201) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707362447494) (lf 14630469639) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1613893) (lf 1826911)) (node (node (lf 29139004465171) (lf 3391779) (lf 29139004465171) (lf 29139004465171)) (node (lf 3154468903) (lf 138548666662936) (lf 3154468903) (lf 3154468903)) (lf 110514274869385) (lf 15906709733)) (node (node (lf 7969822190145161576584) (lf 3211601) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717107859607) (lf 136352864600136) (lf 101717107859607) (lf 101717107859607)) (lf 7449862223) (lf 59930565173291)) (node (node (lf 1318945) (lf 3187075) (lf 1318945) (lf 1318945)) (lf 12685107381) (lf 122609976533143) (lf 8855513644349823500462))) (node (node (node (lf 1679517) (lf 3260675) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034123428) (lf 17046757502) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 117111747289283) (lf 140202833862875)) (node (node (lf 6641530511650192507012) (lf 3260715) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8781505959783715651750) (lf 139649252048936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 58829979623499) (lf 13208364209366475784230)) (node (node (lf 120409073868947) (lf 3473751) (lf 120409073868947) (lf 120409073868947)) (node (lf 66524279119897) (lf 126458199326806) (lf 66524279119897) (lf 66524279119897)) (lf 114912858317001) (lf 68726792478821)) (node (node (lf 11208532131) (lf 139269) (lf 11208532131) (lf 11208532131)) (lf 69823216705567) (lf 123709622395033) (lf 679987)))) (node (node (node (node (lf 1204359) (lf 2040025) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 15301640197) (lf 125906229469349) (lf 125906229469349)) (lf 9371806279240076607646) (lf 120960977551514)) (node (node (lf 1695919) (lf 3244303) (lf 1695919) (lf 1695919)) (node (lf 129205167055019) (lf 15301640209) (lf 129205167055019) (lf 129205167055019)) (lf 56630687948871) (lf 1585320401457348688)) (node (node (lf 100615985488019) (lf 3440955) (lf 100615985488019) (lf 100615985488019)) (node (lf 1482805) (lf 123157516910646) (lf 1482805) (lf 1482805)) (lf 5167996997) (lf 66527500509225)) (node (node (lf 14832345243) (lf 3359079) (lf 14832345243) (lf 14832345243)) (node (lf 136901614182553) (lf 139653010145376) (lf 136901614182553) (lf 136901614182553)) (lf 102157552558725185994768402) (lf 9298226494919463764140))) (node (node (node (lf 188423) (lf 1720444884026638398) (lf 188423) (lf 188423)) (node (lf 96218610196643) (lf 11274616839) (lf 96218610196643) (lf 96218610196643)) (lf 5570601027) (lf 68725718556701)) (node (node (lf 3422740499) (lf 3490073) (lf 3422740499) (lf 3422740499)) (node (lf 11611234469) (lf 100065759117336) (lf 11611234469) (lf 11611234469)) (lf 1646665) (lf 1876069)) (node (node (lf 10330428900450345582600) (lf 3227975) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12148056213) (lf 16107651130) (lf 12148056213) (lf 12148056213)) (lf 15906480325) (lf 128108474212521)) (node (node (lf 6375858207) (lf 3162479) (lf 6375858207) (lf 6375858207)) (node (lf 855787295844155546) (lf 16644964472) (lf 855787295844155546) (lf 855787295844155546)) (lf 990910679573102740) (lf 132507192058031))) (node (node (node (lf 237585) (lf 2072817) (lf 237585) (lf 237585)) (node (lf 89464347826477860678582308) (lf 15301640199) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 55530505150531) (lf 69825498701911)) (node (node (lf 46732801155093) (lf 3195173) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449468967) (lf 102265856147496) (lf 7449468967) (lf 7449468967)) (lf 119311039013061) (lf 15906676901)) (node (node (lf 50031738724379) (lf 3227987) (lf 50031738724379) (lf 50031738724379)) (node (lf 101167352037526) (lf 119860995244116) (lf 101167352037526) (lf 101167352037526)) (lf 16040730831) (lf 13355938164705535475754)) (node (node (lf 10625473221738958618640) (lf 3416479) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 103916399665325) (lf 999917878962077846) (lf 132507192107241))) (node (node (node (lf 385041) (lf 3416479) (lf 385041) (lf 385041)) (node (lf 8560118009301034107016) (lf 11275477032) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 125907840344261) (lf 122610245099727)) (node (node (lf 1237015) (lf 3375413) (lf 1237015) (lf 1237015)) (node (lf 132503030849705) (lf 116560312827956) (lf 132503030849705) (lf 132503030849705)) (lf 12175328519692063703115) (lf 130857454854342)) (node (node (lf 981886983818403986) (lf 3440987) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416639157) (lf 138552827412566) (lf 12416639157) (lf 12416639157)) (lf 123709085556937) (lf 68726792429645)) (node (node (lf 1351717) (lf 11274616837) (lf 1351717) (lf 1351717)) (lf 12819325111) (lf 9150593986187843240088) (lf 2040021)))) (node (node (node (node (lf 1597587) (lf 208915598770268) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 15704342533) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1564833) (lf 53332555817037)) (node (node (lf 401425) (lf 3522835) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 15704342545) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 118210990497987) (lf 1585320401323032608)) (node (node (lf 6715326495144419672198) (lf 3162431) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33538661834773) (lf 16107618358) (lf 33538661834773) (lf 33538661834773)) (lf 6241755205) (lf 136904835916005)) (node (node (lf 14832607389) (lf 3506535) (lf 14832607389) (lf 14832607389)) (node (lf 33539064487963) (lf 136354743648356) (lf 33539064487963) (lf 33539064487963)) (lf 1531274456545771588) (lf 61030076833839))) (node (node (node (lf 1237127) (lf 17114587327) (lf 1237127) (lf 1237127)) (node (lf 127005338443943) (lf 12214255623) (lf 127005338443943) (lf 127005338443943)) (lf 6644359235) (lf 123709890977949)) (node (node (lf 82814444134824463330082835) (lf 3277083) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 15906250925) (lf 117657945423896) (lf 15906250925) (lf 15906250925)) (lf 57729796874309) (lf 59930162520101)) (node (node (lf 88520954912905) (lf 3490121) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638441930791) (lf 116561655005256) (lf 34638441930791) (lf 34638441930791)) (lf 5436465223) (lf 9150666052579048063144)) (node (node (lf 14966595743) (lf 3359091) (lf 14966595743) (lf 14966595743)) (node (lf 33539064504365) (lf 139654620758136) (lf 33539064504365) (lf 33539064504365)) (lf 1540282755446358086) (lf 131407411994831))) (node (node (node (lf 630813) (lf 2040033) (lf 630813) (lf 630813)) (node (lf 97318121824421) (lf 15704342535) (lf 97318121824421) (lf 97318121824421)) (lf 55531042054213) (lf 69825364451415)) (node (node (lf 86321931657363) (lf 3375401) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819243183) (lf 119858042454056) (lf 12819243183) (lf 12819243183)) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 102815008792731) (lf 3391829) (lf 102815008792731) (lf 102815008792731)) (node (lf 31339772813353) (lf 128657088397396) (lf 31339772813353) (lf 31339772813353)) (lf 14966972615) (lf 130307900137643)) (node (node (lf 8264866511433774596240) (lf 3539325) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12685058205) (lf 119311441764505) (lf 16175194289))) (node (node (node (lf 385055) (lf 3547567) (lf 385055) (lf 385055)) (node (lf 58827831894059) (lf 12215001142) (lf 58827831894059) (lf 58827831894059)) (lf 8412634141899923931268) (lf 140202699612319)) (node (node (lf 47832447000599) (lf 3506485) (lf 47832447000599) (lf 47832447000599)) (node (lf 16174686381) (lf 125356405981236) (lf 16174686381) (lf 16174686381)) (lf 120410282221763) (lf 1071984270166769830)) (node (node (lf 4093878299) (lf 3342687) (lf 4093878299) (lf 4093878299)) (node (lf 12416639129) (lf 126458467762266) (lf 12416639129) (lf 12416639129)) (lf 8265082710607389065360) (lf 132507057873101)) (node (node (lf 29140078370853) (lf 12214255621) (lf 29140078370853) (lf 29140078370853)) (lf 12819292335) (lf 12765570287955625001034) (lf 2072757))))) (node (node (node (node (node (lf 286739) (lf 2039929) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 14227767301) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 105015911309487) (lf 122610379350219)) (node (node (lf 1433745) (lf 3195149) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 14227767313) (lf 102816082665643) (lf 102816082665643)) (lf 47833655337027) (lf 9371954918371161194654)) (node (node (lf 84023517546408279781031942) (lf 3522871) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187619) (lf 138550545711156) (lf 3557187619) (lf 3557187619)) (lf 129207314800843) (lf 57731273498665)) (node (node (lf 4093878293) (lf 3514795) (lf 4093878293) (lf 4093878293)) (node (lf 12416622761) (lf 139652607492186) (lf 12416622761) (lf 12416622761)) (lf 5704933443) (lf 139104127639757))) (node (node (node (lf 303109) (lf 2072797) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 16912449541) (lf 56628540153895) (lf 56628540153895)) (lf 1548449) (lf 68725718605853)) (node (node (lf 1712273) (lf 3162391) (lf 1712273) (lf 1712273)) (node (lf 4094009387) (lf 16644186232) (lf 4094009387) (lf 4094009387)) (lf 118211393151171) (lf 6778806339)) (node (node (lf 18143619768341) (lf 3391811) (lf 18143619768341) (lf 18143619768341)) (node (lf 11363464596172608782372) (lf 116560715481146) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 13758980293) (lf 132506789404841)) (node (node (lf 4228128799) (lf 3359083) (lf 4228128799) (lf 4228128799)) (node (lf 11584834534455803985946) (lf 136354877866086) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 14832836821) (lf 13503516619794991923246))) (node (node (node (lf 79790579942186610048679940) (lf 17114800353) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875364007) (lf 14228185172) (lf 127005875364007) (lf 127005875364007)) (lf 13624713411) (lf 139103053766813)) (node (node (lf 1220629) (lf 3277089) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 128653061865496) (lf 1433647) (lf 1433647)) (lf 114912455614661) (lf 13134550210374361710628)) (node (node (lf 7969714099905612644488) (lf 3342667) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11437260579666835947542) (lf 126457259802696) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 7449731147) (lf 61030211084363)) (node (node (lf 14966579351) (lf 3539315) (lf 14966579351) (lf 14966579351)) (lf 68723570810925) (lf 122610110881991) (lf 140203773452463))) (node (node (node (lf 1286277) (lf 3195139) (lf 1286277) (lf 1286277)) (node (lf 128104447402121) (lf 16912449543) (lf 128104447402121) (lf 128104447402121)) (lf 112713432342723) (lf 105784551419033653416149022)) (node (node (lf 99516339658901) (lf 3162411) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819226791) (lf 16107503656) (lf 12819226791) (lf 12819226791)) (lf 8560262142083443753096) (lf 13208364209916567371846)) (node (node (lf 102815008776339) (lf 3359063) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279136281) (lf 119861129461846) (lf 66524279136281) (lf 66524279136281)) (lf 53331750412361) (lf 129758144315562)) (node (node (lf 2886000675) (lf 3473791) (lf 2886000675) (lf 2886000675)) (lf 34638576148511) (lf 123709622493385) (lf 8892402629997261095088)))) (node (node (node (node (lf 1204357) (lf 8121024568) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 14630821978) (lf 125905692565667) (lf 125905692565667)) (lf 140200551866527) (lf 122060556427466)) (node (node (lf 1695879) (lf 3326221) (lf 1695879) (lf 1695879)) (node (lf 129205167038635) (lf 14630469649) (lf 129205167038635) (lf 129205167038635)) (lf 56630687899719) (lf 1843297)) (node (node (lf 100615985504407) (lf 3277113) (lf 100615985504407) (lf 100615985504407)) (node (lf 3691405331) (lf 116560447045686) (lf 3691405331) (lf 3691405331)) (lf 1053962173398221003) (lf 66527500738633)) (node (node (lf 10805813403) (lf 3457381) (lf 10805813403) (lf 10805813403)) (node (lf 12416524441) (lf 16107962464) (lf 12416524441) (lf 12416524441)) (lf 5839151123) (lf 132507057823917))) (node (node (node (lf 1351813) (lf 210015244632158) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 1187847) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1597507) (lf 68725987057741)) (node (node (lf 3422724115) (lf 3293463) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 17046839422) (lf 7315234853) (lf 7315234853)) (lf 7896134315035445444742) (lf 6913024035)) (node (node (lf 10330320810210796666888) (lf 3342661) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 11363464596172608667668) (lf 125356808634426) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832771277) (lf 136905372803301)) (node (node (lf 6375596059) (lf 3195245) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 136355146301546) (lf 105015911211163) (lf 105015911211163)) (lf 14832804037) (lf 132507192090799))) (node (node (node (lf 6198790635083801870468) (lf 2089185) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707295297670) (lf 14630838362) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 46734143692867) (lf 53332690034775)) (node (node (lf 46732801122323) (lf 3424547) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243499) (lf 139648178307096) (lf 4228243499) (lf 4228243499)) (lf 119311039013063) (lf 15638241477)) (node (node (lf 7969822190145161560200) (lf 3244369) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 105015642742935) (lf 138551887888456) (lf 105015642742935) (lf 105015642742935)) (lf 14027448523) (lf 61030076801099)) (node (node (lf 53328528793629) (lf 3219847) (lf 53328528793629) (lf 53328528793629)) (lf 12685107373) (lf 122060287959238) (lf 9372026984762365821102))) (node (node (node (lf 1679533) (lf 3293443) (lf 1679533) (lf 1679533)) (node (lf 8560081976655523119240) (lf 10200743953) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 125907840311491) (lf 123710025195679)) (node (node (lf 7822122132367603810436) (lf 3309867) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1369121227842879504) (lf 100067638165556) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 58829979607107) (lf 131407277777063)) (node (node (lf 837756402579759250) (lf 3490135) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279021593) (lf 128657222615126) (lf 66524279021593) (lf 66524279021593)) (lf 132505178595533) (lf 59930565189677)) (node (node (lf 11476967587) (lf 1187845) (lf 11476967587) (lf 11476967587)) (lf 69823216672815) (lf 136904298930329) (lf 203416228479026)))) (node (node (node (node (lf 1335431) (lf 16712016089) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 15301910628) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1564861) (lf 122060489179290)) (node (node (lf 927837191354318982) (lf 3260687) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167022243) (lf 15302008932) (lf 129205167022243) (lf 129205167022243)) (lf 98530627489893313900199942) (lf 1585320401457348640)) (node (node (lf 118208171532435) (lf 3522875) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538930286643) (lf 125356540198966) (lf 33538930286643) (lf 33538930286643)) (lf 7315497035) (lf 13282128667113555558440)) (node (node (lf 14832378013) (lf 3408231) (lf 14832378013) (lf 14832378013)) (node (lf 1531963) (lf 126459138850916) (lf 1531963) (lf 1531963)) (lf 1744981) (lf 9298240007367613317292))) (node (node (node (lf 319495) (lf 1720444884026638398) (lf 319495) (lf 319495)) (node (lf 100616656707747) (lf 11275395112) (lf 100616656707747) (lf 100616656707747)) (lf 6644342851) (lf 105180088500219139439820828)) (node (node (lf 5570224147) (lf 3162395) (lf 5570224147) (lf 5570224147)) (node (lf 12684992683) (lf 102264782405656) (lf 12684992683) (lf 12684992683)) (lf 44535120453701) (lf 59930430972003)) (node (node (lf 88520954929301) (lf 3342663) (lf 88520954929301) (lf 88520954929301)) (node (lf 846777897163456660) (lf 136351925076026) (lf 846777897163456660) (lf 846777897163456660)) (lf 15906611405) (lf 136905372803273)) (node (node (lf 10805829787) (lf 3285391) (lf 10805829787) (lf 10805829787)) (node (lf 103366643761306) (lf 16913399932) (lf 103366643761306) (lf 103366643761306)) (lf 1761367) (lf 140203907735759))) (node (node (node (lf 368657) (lf 2072801) (lf 368657) (lf 368657)) (node (lf 89464347826474012186542088) (lf 15301927012) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 55531042021443) (lf 53332690001951)) (node (node (lf 46732801187861) (lf 3227941) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449600047) (lf 109962437656616) (lf 7449600047) (lf 7449600047)) (lf 128107132035269) (lf 130307497435301)) (node (node (lf 50031738707987) (lf 3277139) (lf 50031738707987) (lf 50031738707987)) (node (lf 855785096552431766) (lf 123159530176596) (lf 855785096552431766) (lf 855785096552431766)) (lf 13893198023) (lf 13355929156955920744490)) (node (node (lf 10805829785) (lf 3441021) (lf 10805829785) (lf 10805829785)) (lf 103916399665309) (lf 122060220711062) (lf 16175194349))) (node (node (node (lf 647185) (lf 3449251) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 12080021521) (lf 1400875) (lf 1400875)) (lf 125908377215173) (lf 140202699612375)) (node (node (lf 30238247673875) (lf 3391797) (lf 30238247673875) (lf 30238247673875)) (node (lf 16174686383) (lf 117659824472116) (lf 16174686383) (lf 16174686383)) (lf 113813212455107) (lf 130857454854310)) (node (node (lf 1286173) (lf 3490139) (lf 1286173) (lf 1286173)) (node (lf 101717107974313) (lf 139652339056726) (lf 101717107974313) (lf 101717107974313)) (lf 132505178579145) (lf 68726792429613)) (node (node (lf 29139809902627) (lf 11275378728) (lf 29139809902627) (lf 29139809902627)) (lf 12819325103) (lf 9150593986187708924056) (lf 2039989)))) (node (node (node (node (lf 1597603) (lf 208915598770236) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 1966085) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12685090977) (lf 68725987057755)) (node (node (lf 663569) (lf 3178773) (lf 663569) (lf 663569)) (node (lf 1053944578930204834) (lf 15704662122) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 127007083520195) (lf 15101321437)) (node (node (lf 7895918115861830975622) (lf 3277119) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 29140480991253) (lf 136351656640566) (lf 29140480991253) (lf 29140480991253)) (lf 7315497029) (lf 128108608659657)) (node (node (lf 8117414157133615939732) (lf 3539303) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 34638576115755) (lf 138553766936676) (lf 34638576115755) (lf 34638576115755)) (lf 1531274456545771540) (lf 69826438324303))) (node (node (node (lf 1368199) (lf 140203706269886) (lf 1368199) (lf 1368199)) (node (lf 127005875314855) (lf 12214919222) (lf 127005875314855) (lf 127005875314855)) (lf 5570650179) (lf 121510733455565)) (node (node (lf 10134659219) (lf 3490077) (lf 10134659219) (lf 10134659219)) (node (lf 12684992677) (lf 119856968712216) (lf 12684992677) (lf 12684992677)) (lf 44535120437257) (lf 59930430971973)) (node (node (lf 119307817394325) (lf 3162443) (lf 119307817394325) (lf 119307817394325)) (node (lf 34638441930775) (lf 117661166649416) (lf 34638441930775) (lf 34638441930775)) (lf 6376005711) (lf 9150634525732254580904)) (node (node (lf 10671579287) (lf 3391859) (lf 10671579287) (lf 10671579287)) (node (lf 33539064504349) (lf 139654889193596) (lf 33539064504349) (lf 33539064504349)) (lf 1540282755446358038) (lf 131407411994799))) (node (node (node (lf 9887797121271134814212) (lf 1974497) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 101716168335525) (lf 1966087) (lf 101716168335525) (lf 101716168335525)) (lf 55531042086981) (lf 69825364451407)) (node (node (lf 99516071190675) (lf 3408169) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040468655) (lf 123156577386536) (lf 16040468655) (lf 16040468655)) (lf 7969930299079227113608) (lf 61029942616163)) (node (node (lf 120407194837147) (lf 3424597) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772813337) (lf 16107864148) (lf 31339772813337) (lf 31339772813337)) (lf 16040714439) (lf 131407411765419)) (node (node (lf 1335331) (lf 3359103) (lf 1335331) (lf 1335331)) (lf 16980091061) (lf 123709622509721) (lf 16175177961))) (node (node (node (lf 647199) (lf 3383707) (lf 647199) (lf 647199)) (node (lf 58827831861283) (lf 12482723857) (lf 58827831861283) (lf 58827831861283)) (lf 8412670170696942895236) (lf 140202699579599)) (node (node (lf 47832446984211) (lf 3522869) (lf 47832446984211) (lf 47832446984211)) (node (lf 16174686377) (lf 126455917625396) (lf 16174686377) (lf 16174686377)) (lf 129206375243971) (lf 130857387475110)) (node (node (lf 6241361947) (lf 3375457) (lf 6241361947) (lf 6241361947)) (node (lf 16711622839) (lf 128657491050586) (lf 16711622839) (lf 16711622839)) (lf 8855446076609906966672) (lf 132507057873069)) (node (node (lf 55528357437477) (lf 12214902838) (lf 55528357437477) (lf 55528357437477)) (lf 12819292319) (lf 12765570287955625000986) (lf 1876181))))))
set_option maxRecDepth 524288 in
private def p2458786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35326acc11319bd343e1008c1c80cb01946878d589aaf08043634d0f9aae02940508809101a1c041ad87f9152e1c3c3818711150a2a6c53a84a504e635b46874d6f8ed61b0a6b6c0a701422024406870106ce13942f18a709ad7029c05084a50e5217842724d6981aa0caa6b3c2270dd121d611387ef0dd221d44df4d65868a358e4f28905939624126b0c9e51333272c4cc4d5f82260df40a64649814602841ad836d14e2044c0a640659ab20194030864b0cd219226aec96913aa26fa6adc583091e11742de8bf30b393566044808500ca018434f868b1086192a65bccb71a89355e3f88aa69aab200454b4d5389ce2a124b3c0fd0b7d21fe4ad80fd10fe259c2df4d499a920ca26a8c7990fcd353e2c1859c9a9b1e643734d4b814a02841c18cf69a9332d447a4d478c82183a6a2c5830b3d350e12286fe9a83091437d4d3f8a1a185a69ec0a501421c04388827514e934ee3cd86e69a7319544174d379932208a69ac85b154534ce411887790ee2632698c0a501420e0c13a4d2f8e062022696c79b0dd134ae22d86c29a5316344314d278eda207a692c5870b122402691c30b0fdd34864178d1f8f321bd2433c9cf10cd2f965f280829a3b1d643aa851709e1238e06a88e29a371cb437a4885910a017a68cc35b101d345e42a8aa29a2b0294051835b06c210b41fa8a7c9a270d844064d11909a2a8a687c23f14f934362c18d0b81aa167a684c70f1011219642f8aa290c721944314d07891e16f2682c35b1019340e1b5880e9a0303541944cff81061e9c44c897b137124fe4e6893e99fb111c293848099f71a8c3528ba70f522eba4efc82113a221fc4ef8bd899f30dec67bc23f04e533d63da8cf384861bda678c37b06a1332e2568cca99df12ac67786f50bae1ed43d9811b012d33be00f84ab0dea1bec3da824899db14cc2404ce999d22e6a675c369008a04d2674cb4b0e262b9a673c6511705191e2e884cf0bad1916323864499cb0e3c0ed814c99c7128c37a4ce18e2a203a66fc5dd0ba530463da8c1099bb1c9437b4cdb847a09cc16f86f699b3082c66bc23504e1335638a880899a712842e94cd1846e0d5249dc9bb1275333e3848808999b12842ea4ccb8f661bd2664c3e91921331e50e876d1429331611086f6998731d45054cc1903a32fe61f89d0997b324465dcc2b0b7932e64e5896a996f2fcc2de4cb593c2259a656c9951311247e04183f3112e26dc48f4c3d891e1b9a616cc2d144630f4643c36d101930f66168a23195a27f407a89f906ea0d54643836f187a27d2659c8a7139a230a2a0c53f0a8132c6014802518e132be1c382ff085932b66168a2312fb0d9c406489b92fa21ce0418873113532ae1e083a49953162c32785fe92bb25744ea8980994f1e8c4174ca582da0ee2472c78d00e121f643e88e491c3272c4704ca3987e2622650cc9b1041327e25285d2993b10046314c9b90ee23e264cc87712bd325e35186ea992b0fd41a94c93847e1bda648c6551065323e25286f4987b08fc50c8c3d101132364178c8b987e25fa458c027004a008c09a832f11ee22c24b1c2e7012d21ee4b1882110f6276a5f6cbed13bd322632c869b0a8315044174c87985a31ba47bc9d511ed321633485d0931727544c54c838f12237245ac9871169320617283b898ff1e6c37648b7939a22da63ec8330a9a20c263dc08302b6224c45cc9cf117131e62de854b105d31de43f89df106531d6014802511c7160c2d0487990f2238a639c6750a0e185a638c62b0b4931be4068a2293a727544e94c6d987e23d2635c23f06a930960148025184931a61fd8bda90eb21d44cb4c678ca220ca632c64d0ba1318e1ba835298c31c2c4074c5f8cf2175a62ec703101d30f63818c3c98b71e6437b4c5984420f8c62bc37b06ad31561c1835498a718e430948ff90fa23fa628c2ff04e5313e43d8962989b16844c7c98f13762582625c32b1893258c4c388fc988f27544ae4c4597f223ea621c387188308541364c3f93c2277a61ec801142930ee33b85d69873187c4104c3787fe0d6246dc9c911b530d61d1891190fe2442619cc2d144530c60138025065530be2528c22985b216c50f493d90f624f2615c96b13962792614c4a50df524d64e48934984f1aac3f74c258b0a1682611c5db0ba523b64db88ec98430c141e08326932b27844ca4c1f88ba1b1a60ec6a30d89306e219851509e2118c60cc93f139a24a2604c55f1811305e3e3855f012d305614b8768982708e439586fa98231ecc04b4c0f8f521da2606c6a50eda1d4a605c9d1134f27844d34c0985d6025a603c52b0c2930162ad860e98070a1c1da4c01820203fc5ff499b9376266a5ffc22b045a2f465e8800c97fb06741d94bfb82da184a5fcc879131d2fde07e834697eb11742ce4bf397da259a5f8c5370ec12fbe2478b4297db21fc4ad46458c8a01c25f5c40d07712fa63b18769058614ac0384be785ce07ca5f2c89310d3017c434888690c7218c0064be38a121d9a5f0c0d71203003402f8863139a22123c4c9e112011e1e3c4878700e12f7e2838bdd8cf6183a5edc3cd07652f661f4883097af12942e74bd589362f4e281844a97a3020c43389cf11252f3e449808290ef21dc4eb4bcd888e1d825e5c38102992f2611c86fa978f044c2e94bc5894a2f0e11f86fa97832ed45cd87031749) (ReplayFast.packedGroup 6 0x110e493844283d723440f5489d919a07aa44cc8cf03d5225e46581ea831b23040c6488f917e063205ec89d0179020e44c80829117225c041405f911e017a444c88900bd21c6445805e801b21c4006486f90de0032436c86d001921ae435800c995b1a8c6564cef803233ba5ffc03717fd380e4068b909b2b00646ca4c7f8d5631fa6e3c0411b8d37ee1ca8dfa9b7f0df46df4d0f8e0e343a60bc041182d041601a810485df027417741d58136075206dc02501b508160138204840f009c1034107806a041a081c035020508be01b822e846300dc1184233806e08ca24bc039092d126601c849888c700a42314c1b8052306a230c02908c1119601484648093008c02440478046011a2b5c09f0ad5012e011804a81b3009406c4d4b856a380a676c72b1a9500c60188cec8b03029c2c044b3808212ca257c041095d12c602084b088ff00c423f40538076014a2bec0a70af915fe053857e81db00b407640ef805a03ba078c02d01e10c060528300809f00ec0274051807601420eec0a303b930260208c08823b00f408e411f807a047a090c03d0241093601f824c849300fc1244123807a048a23dc03108f503ce01680f2843f00bc10f424f807e093a125c03f04951206018848088fb00c423e44838062120a10ec02f043908660178218843700bc10d4217805e085a6f2c0a31bc938160168e049b63149c6d84cfd806233f26f0c04d0299309e283860e982312b437f49bf93aa26fc61347938f2630445ac47938f2637545b083f51c7930463c98b5f1bc21c9c5448a4707f230446ea8b6107ee025c37a84a31a122cf2714c5070f7a1d826f0c79307ea2c3c6ea8b611bc237545b08def9a5e2d6a6ebc5070ac52fde1af8bf69377322c34d49ad937626b23c9c793084a37546eb8b0f1c522d823c9cdd516c22d7c42f8d051512291c71f879318220bfc21681d71bdd38561f788309c2301340a74de196b2384444947939bc21e4a6fbc93f09e11e4e6fb8dd7161e37545b08793167a1c3c71d4e1186c238423c9cdd7161e37545b08e15084e1e4c44948f9939623e270ace151c7d39062c58cba9c2b37dc3808a471512282437b823d1c2938fe6ea8b611bae2c3c6fb8b5b0e0638ee71d8b58935327544d44e398aa21bd2714c4270f262032449c80d16c1221e716879f0106224c4e788871c7238a271ecb0f1c7720046898af49c731dcc3b8805e9c6f11ac2254e158dee1bd46fe84a3093e385271ac1c3076538ce2c58b529c631df43bf80709c5f0a3c1d848919122020a716c6311c570f244104e29903e20741e483c70c5e017a713c2d705aa0d12712c3f11c47196c4194e2181a20f241944e1f87de2f9270ec1890651385604b8e150765223602f897b1119386e32e8e198b1616f270bc7e90d8538560b380209c27187c5aa4e1190022bd2707c9d312d1219e433800c9c1b19342eb492d939224b2705c295076138261dd83b09c0f2534495c9cf12553816060819101e1380e0f7821c9c0301340a24dff839a10b26fec1f1076137ee02685f1029937e630f881c9bef37544048b609beb08ac35786e89be71e6c4174df1852e0ec26f7c3b31bca10b26f6c49d0ba537ae1b3880a9bd319342e74de78cee20fa6f2c1b7031e07726ebcdd71bc737545b04de185fe2d7a6efc505089537764268b5e9bb7162c5aa4dd9990e2aea6ebc37b06a208fc5ad8237047632545238a89141220243808b5f0e061c245ac8b3d10022bd46438abb021601346df8021012e126c235857309c123961dc83b103262fa23c9c35b06c22bd41e6842c8f1f1e3c47247918f2201bc3c94931939a24c26eac85b16bd374e11f83509ba308fc6784dcf86160fa41d24dcd848a0d626cec9d7130618c46ce88209b970fc433288329b93157c3f34dc7881230226e2c2e50535370e329869b0a7a16f26e0c421082e0d426dfc3ff1b7b043c1a94dbb937e1fba4b1c03f12c52fd62c28bf49b730c141818b0a9b6708046d98d0e9b6f299404b4db5838a175a6aec6a30d4a2e8a691cd231aba259a448c9cd112136ce62283269b63111c2864cad8dce32b43614daf8fde35742de4dad87f620fa4dac9cd136936a62428da8915b020c0818897136e22b26d5c305064d263e2ce898f0d8d36a607a85c09b4f102c1ac4da58eda20724afc9cb12bd368e43b86c4931b272c4c648b3939622ca6cccd9913cd355e35187071aad24e64e589389b43176c5eb4d9f8ffe2a5a6cec1830d2d366e355879b1acd241e49289069b33266c3734d97803a030c69f4d95803a12ac08e85d69b270e3c2164d91891e16f43738d8f933625b26c6cd61105d362e40e89d712d7272c4b585bc953f029c052876b0eda1f9c3d48a9e9b1308e437b4d8787c60d426c2c6a50d8930061a38c010689225644a80829b0712ec34a4d8187c610b24c2c987130935fe00e816d1a7d302e605875480cb0194551468d8d1a1a5a6bec3c11041019642680648d1b32d44bf46498e022022032c64900ca0224042868b0c721a32324c0650c921fd45534d7b8e02202a324c0650c9229f440680a301420d6c1b0836714f229c42ee80eb029d35e665f88209aef20746a9ccbf105d19266bb8aa700ca169c3ff85af10062a5c53c86491016029c05087010e1e354a6bbc7f500c935d634b8d73904235c64e989809adb0e140a64d4d890a)) (q (ReplayFast.packedGroup 6 0x203446988b91dee39640ad8ee900b6035c35a832d1dff078c1034ed38bf218ac6be89d711f2257c18283c119623b4c1b58a63154a2f3c45c8ef702b6035c196859f1dfb07dc3494ef78b12033c2cf4ed38c5635f44eb895f1962276c4c289d1187e23e418283c1101a36ac7698e990652298c55281f7019e3bda63cc66318f132ee3318cbb194d3bee74e8ada9dcb0f8c7724ef98c5635f44ed898513a230fc4eb88f912be0fac1f68305078236ac7698e9918620ca40fb80cf101a298c5528ef788a63b7e32c8ede88a722442298bce9deb1c946474453910a114c4334ef38d521a9c4334ef18caa3b52675c79b17191a4e2c3858910cd131647e88b5189e23ec49d8bf901aa011422e8e7519d61a4c2624eef83e20a6273bc3ed1ced3bb648189e3068e20cc632c0f518c93bae2c18b769dd32b841b68ab10c9a195456d81130ba2178c6848ad6993f178c64f4ee7848a12b47684ee58caa3a745b94ee380ba15aa770c1510c2539d622e87130b3a1fa460f4437886e255a229c58708a61672713c3471c4e39d40824edf8a821a5276ec45d0b493b6e73f8e6f0d2d3b662c386b111a13b5e14687629dab160c2df4ed3860a0efc06b83289da3006400a803e9d9f0ca40bd83a49d9b22e44748283075202b40ad4ecb8ef62eda764c2010d9531ee1688c7a9d8f15646d84ec5929615aa761c4a50e4a3b063d486f49d7f11342d04ebd8c5a18a44344e99860a3a622cdc32b0fd2166c3634d2583ee07f46924c4b81aa312c6854ebb8b0e16244314eb98c523a8275bc59310d53ad61b58eb38e22202a758ca9914b22f92757c71516893ab625b86949d571774754c1130ba13a9e3588ea58b22255a751c22504462f42750c5690d293a7e1be8e9d82260d4a74dc80917693a661de81fd064d3a5e49f88849cfb160c4f289e912be32e473e88d09d2b261434a4e93985620ba748c3e9068d3a3e355879b12ae3a364f1882e9d17259c58e4e898aa215f2743c3ed07d62f92742c0f506a53a0e0ab89009d03219c4548102937326e43d34e7f813e026c34d4e7d930a16f421e86948933118c006892e887b10f429e859f0b3a033c25b8519093139ee18289569cf31ec45db449988c624a449888630d5e126273bc3eb115939d645588949ce728fc738c95713c532ce0d2815502ae075465981029cdf0754736c871118d39ae314845f0b3939a657c864f15ed397e3538e5e9ccf230c0ea4e6592be25d2731cb2f1cc31c444044e5f8d522f4272ec58b0b7d396e4068e599cb20d941b58aee9cb32b441b08ad29caf0dac4064e559caa395c5bc865d16d1395e328865516cd39565ca8b770c9e2e1a729c30b068939465c8861f1705393e33f8681003139362a9855d09c9392e14b88e489ab135426c87e69c9303f42e14e479c8e2b4c1b78ab49c8f0d9c1b28ab09c8b2c6c3b68b169c8706f40ee4e3f85ca0ba40f94e3d84861bfa71dc2971c621d8a6ddce310ec136ce04a85590ed2272c14c4d4b8e4a1bd2696c55d0ab2112a536c041007a174a090c1c7024129a62a9858094cb15742594a618d5634b2529ca5314b72ecc3b68ba094af070c0b74a539766291c5d04a4f9aba292e3b686c2948f1a943614a43975a1db45cd4a3f87d220ca343c0910d151a0e34380930d0528ee047808b0d1528de3ec87df0ec1273e0e3811e80a30284028406580ca18fc4e74a3382320d4a514c44708da2782507c6f70dfe134c3a04a0d80da05ba504c041007e1bfa2ddc5bb069127863b089cb0f2d27260f789c893ab080461049cf8c0e190c4e58070939b142422549cb8ec20ae43b449c9856a085a0ffc1ff1839271e3838db28043288401049c5941a271a4e1ca09138927064ff89c2937b28a44e049b7942626f24d7ca25136d269651589ae934728144d2498793f6268a4bdc9f3130d25de50d897a92e7285c4bb492393ee25ca04bca0f124500ee015803a80a700bc6a540518056014a027c02b009d012e01580508067026401940478132011a024c099009500ce0198048808f00cc023404b8066012a00cc019012d005e00b8096802b005404b402194c200824e3ca4b004127165238020938728fc01049c194d200824deca53004126de5328020935f29b401049a5948600824d1ca3b0041261e519802092f7296c010497794ae00824b9ca370041248e5278020811b0234010408b81160082020c041004100fe01f8020807700ec010408f811e008201ec03d0041017e491805e801b248c00648839246220a041c97b010521be4bd886e928b25ec4a248c992f62322457c97b115d222e4db888a90e326dc438486d936e21b24b8c9b7134922fe4e488be90d72724435496f9392268a486c9c91219235e4e488d69157272445548a39392228a440c9c9110125664e789ae9283273c4a048e9939e23a246ac9cf11a922864e788a091972734465491d939a2472473c9cd11cd229e4e688a691a3272c4684899939622624abc9d51b75110e4ea8442913b275444e495593aa25ca489c9d51225233e4f088ce912f278444b492593c225c20c6c925031902f649280bc922f249448b4523930e148a447c987111d254e4c389769293261c4b747ef938e1fba493c9c50fdd23464e087ee919f26f43f748cd93861fba2cac9570b29232e4a98594918325642ca48bf92aa1652291c9490a45) (q (ReplayFast.packedGroup 6 0x2bf20abc9d713a224942ff85fd02ae0e842a38e5f11a13cbe1b7880c9e3f14942be4f1b94f2005400c8017130d399e46381a503a9384e3158e1288830fac1f6830516c22e0c7288a63154a16143288d7d13ae27444ed88d1124a30fc4c285fd0bfe20bc2a3874f08820554439888b128e231c27981d50a261a624b5c9e5091e25aa0c0ce7f1dbe1a5c44881811ccd3c6630f86511afa32fc4194ce78c5635f44e88c3f101a339c4194ef989e6251c02f8a2d00193b3e3f98a5491273be444940b3835602cc0ad4ea18ace122c2604c359172056a618c63710e225e24d8c36d13622022505c017124526c61548a0b01b60cb40f189b09417001c056832d13631b0410348ed9cb20db47988ab0917f288c552888911461ffc5ce8201065a02b406d48b5954e3aac74e86790cea0ff46db48b1802e26ba348c7f503472c7c78f8aca82670c141e08ea0820f17e418283c1020e04cc4eb89d111f2244461f8c311b563a6419483a507463244418883303ee02b4168865b02b622ec45e88a311da036c141875111a222fc0028c7b190e2a92099c5f9060a0f046be881f0c5e30d445a81a31362288c68989fc820f17e418283c106721a444eb89d1116623e44888c3f186236ac74c8329074a0e8c6488831106607dc05682d10cb6056c45d88bd114622ac47680db020e0a0c3a888d1117e001463d809b013204ca348c5f9060a0f046be881f0c5e30d445a8691034720cc4f289e313d222cc47c8913130a30c419483a510d221c40568f19129a229403f81ab0346036c34d8133008a15aa348cd7d0782193432a8691136222c45058eab13e126c678d89b09d4338b44eb89d111f224447674e77950e281c2fc8305078239dc41989e513c623e448289d312260d1c6be83a5035618bc78c4e77948a2a1c50385f9060a19544d88c7b16a6274c55d85e51dd9370e7168c9b1c4131ee32c865b060a0f044d889d713a223e44888c3f06520e941d18831019231ea4d8c6590cb60c141e08d7d103e18bc61a8869111a2f3c4d88dc3106227944f188f912263c641d24dc3860a0f043d082d107461de448a88f913a930d61828c349913276c4c28696914f18bc75041039b8632242a581d50b8616f4461858f114e040a6e1c3eb07d20fb44458873118e25440ea869b0ad612ec2e185bd016e39da454cad915a62ac47988a3513ea29cc18283c11afa38b440f862f1e6e20bc4f289e911f232e44c28e9d15b622a44508869055e3cba454c8a9118a2f3c0ea8dc29e6f38b45698ab11e6228d44fa8a731d3a2b6c78488690eee3cd63ff8ae09e1322a47848bcf1972152c799c5c30b7a02dc0814f318c9a19547558ada9e5f0cb406d80ab0b1e16fa796c8691e2e2f3a6e1c69b1b8614f42c781030b853cae3cd8ba69e470dac5b0836915960d6c74e8f2316e6080419680c70b6a11341a986c901ea1fa42df4f2186b60dac1b48b611e3a32e447c83e9163e2b2c78f83eb07da0f8c18283c11afa38b440f862f1e4a25fc61f8f21105d3ca60fe832c9e4f159c34d4f2586d60da45658aa514c6288c1ad8e9d16e63c8c1008777065a21a443888c5179e22940ea80db0b1e370a791c36b1e293c861e0881f1afa18bc7168b611e3a32e447c83e9163e2b2c78f8aa514c6288c1f583ed07c60c1474e8b731e2a08043bb832d10d221c45e788a50a96036c05585c29e3b0fa458f8acb1e3e2a945318a2307d60fb41e089d71b3a3c246be881f0c5e3c744344f1f8c9a19547558b729d9b1fd454344eb87d60fb418283c10cb220b444a8bcf10d621a476684eb0ee21ac43a94f178cb23b7c2a0862f1cde1a6a785c74d050531be5878abb1e022d4a47dc7f5148908ce11988fb13ad23f623b86da846722d411988fb91f2275478b48d996c2036c56580b1015617742df8b72916b2a945438eb30ffe2a52119c30511b208cc0128023185a30c4098c8fd116a04c2119cf1b0bf231bc47d887911ea279448a83c1103e35f431786191c5a0fac1f6880d16c23c2c4178887175e08cc78ec7771e2508ce4f2882f0f3224543b583eb07d20fb42fc830510e222f43b182770752056c11980bb119d3c2e1f583ed060a0f043268659179e21a41548ee1075131be4f289151afa18bc71683eb07da0c141e08dab1d323c640fb8869111a0ea45e788ef0cb20a0c443882e91b331bc46c8acb15763acc3ff8ac298df3c6c6378f0a9e3720345314f0b9afa18bc1e0881f1c5a17e47854f0d83ee2402785c655122a0fac1f683051e163c244348e99055223d41d48cb502b623c62c780b30b7d236646c8b5316e63acc3ff8b6a91b30fa41f188d91e1a3a7c51e48d99d3e27f2119c869111a21c446c88f1179e26c445e8ca702b60bbc3bc800704021adc11982549e330c1474c832910e202b4788c8bd02b53c361f48f1107da0fac71683c1103e35f43178f0d1e1221a43bb8f17901a3c565b08f138ffe2e72788cb1f161e3acc3ff8b169e1f001c00585949e1327944c188c51e122f3a786c64d1d56224a785c9e5130622f445b888b11861964784c54103aa1a6a783c1a70d2d3c1618289d713a223e44688911074a0e8c0f487510506016c0fe815b019e0cb261ace99055230d447a4e0386d6380a781c0d706593c062f28ea89dd3196432d862b1afa275c47c895f0bf20c141e08ed314e628d45748891179e) (ReplayFast.packedGroup 6 0x2332164c25b04ae0b241774c6f80be25423eec7dd10b631ba736c48f0dce1fa42de4c6f98de2c0a72fc6311b870f14410446588ca24b44444d71930636744538884824f32e44af8ed5024e351253ccd7110391f766e1881918de2c2457d88610fba193432a8af7160a3d0453c8e5a8fbb1f745828ad11066278c4f489d3130a3d0438a8af3160a29dc4fc8afb15a21c2c57f8e990f6a1ecc72f8f1b15ea0684315880d104220741b783c3078a39b274ccad1160a1c2c57f8701101a39641b78ab30dee352c12384a31b7e3c6a3eecb0515f60fa457787dd0c9a195457b8a791e8139de1e1881e94f329e456887010e2a1c2c5798aff094a33bc6a085d70232261a3eecb0515a2335457987dd1e8137fe3b9881e8fbb0f8c5828afb15a239dc3cc87dd105e397c4f189e915ea274c4c2862b101a208434b835b077637fa73bc3e915de2b44582870b15fe1c041f189fb0dee352c1228247093e128c5048f1b022a34141a94e0387fe3cda6e1cc6f191332245834d998d5e088c3744d01888e149c23e4c8990aa2c0a637c10315da395c5ebc441177923566b8869c890f32246be444190b62ee21dec9850d310966440888883d316142ce4181890e339a099c2cb04b1040e081885b02662e3a09ac1e91e1504ce081813310b62b9a099c8d5020611040c0885b1e320f041828135077a193432d86590caa04cc3158d7d13ae27444e98905187e20c46378bd714de2a2c74c85e506ba3bb2637c035006e28c4524834b1e0228f25ebc30513a224441d182d1074a275c47c8bd70106222c5e788ef117a3c142c4869302b607dc7814133826a0ef432a864d1e322d54637835d026639da1dec83313c6274c701413587820c146808833026a18ac1de8c7b993635f209ac369026a0c146e18f19140e291463d4d01860a0f044f288f916be0ef61b48d008303216c0c083bd1b313a665378a7b1e022a2a6ccc3e90c9a1954476cb1d15923c045b843bd87820c141b48135077a291431580d51afa13ae64d8328826b2a1c31580d502690ef618283691b8619441e08d991afa275c4ec89d111f226b44888bd718420ca474c84ea83033b4c52f8e0313b626144e88c3f13ae23e41f583ed11da0ef46cc818091db380c4ed898511da274461f83050782275c47c8d9916be3ba406b832d04023b92774c305078223e45eb83eb07da3c5c7aa869691db2a1c31588ec9dcb1fcc5cd4ed387820c141b48e0313ae23e419480d516bd380e6be8d998c562d7a6b6c7a3091a36646534ce78b1a16f25ebc025004e0cb24d8ceab151513ae06481f709d523b604f809b0d3123666be8d710d292356081885102ad22fe2c185bc916b044c2f28d6c915317845eb48a1924a25fa449c651170111063fa8102877b0c141de8f288467155c286415790b62eda083cf570c1d040e7a3810315d22e44083835b06d20d7458f815716c208cc5c184411e3108ce5c8862b1afa276c4c289d1187e24444eb88f912be0f041828233106620c41d283a318fa196c1688ed284672b2c5528a6314462e4418283ed07d63b940c08edf065a167c77e8f3a82af040c5748f47020e0d7458f836915960d6c5528a6314462e440d182331706394478c8d7d07c60fb41f589d11d3a30fc5b9882f0b16055c789423382062ba47a3810717220da42cb83c1060a08cc4f289e311f2274c4898d7d1c5a18bc4498f3f117e0e92449c1031e8e2ba4083823313c6274c5c885971e4108ce0818ae91e8e041c1ae8b9106d2068c1e082331afa275c4ed88f9130a20cc1f583ed14c60c140c0832d04023c4a119c1031e8e2ba4083835d163e0da4565835b0c3222d45b98b910c6218bc0d1883307d60fb41f1882f0b2e2a945318a2307820c147908f1d1e12276c4c688f919722284434898503fa3c9419688d91e45041e5c88ae907820c14083889316c2339c3158d7d13a2244461f83a5074620c44548832820f2e4457481071ca235f44eb88f913aa3c4a081c1031c062b7a081cf4707820c14406836b06da29cc51a8ab102062b643158d7d13ae27444ed88f9122230fc4c282330ca22b747a48831074a0e8c454c2d11dd1040e4068f470b2e0dac4fa8a7306c20db41ad83c1060a040c4f289e311f2274c4898d7d1c5a207c31788a91e7e0e941d188891146235c4d848a98b2e0f8c1f683eb1151040e1b588ed06da28d453983611cb20d6c1e081031afa275c4e889db11f224444c2823390660fac1f683051dbe1a54404869703023cec448832d11aa230c4a581d500b601740bc856b07521c3c77f410390660fac1f683e3105e165c5588a3514e618bc3188e9d15b622a44eb89db197226140818808820f165c11981330b2e08cc0834f5b8c423d6a7afcbaf0d4a2e727aec55d0d113d6e0aa85fe9eb301142614f57838618527aac1d51116231a7a9c2470dfd3d4612083509e9f064406080ec877f0c141df4e1d8e3e323a1dfc3bf1c393d261f48f4915a53d3620e8e9c826b027c04d80990d3a04d445989829e8f3d1c7a5caeb10aa2b9a7a4c65515b60f8c74f4f479cae3d165dd885517693d0e566885515913d064048b049e7f0f0c40f82a907453cf63d18df49e770fb41f58bce9cdb1a5c34a81d50a3639b279cc77703fd3a461858e909e6f0ff478d4f3190660fac1f68821103a1a5476f83c30a362f9272fc7110ffe)))) (q (q (ReplayFast.packedGroup 6 0x1fb42dd4fbb86aa3eec1a95011852e1d9a807c3d507ae01c25f3c75b05822f9c472500d87a205940cf500b92a627a2804c67902d2184a803c537033a01c275bc5911d6d40164aa85fd1e3a20cc2a381ad015a05ec16b888b112a2f3c45e886b1de605641888956a0071c9c800c23d0ded34ae3ba8d2a923b0f041e383f3123a22127ffc8a70d2a1a5c2b3818317c93ff624f86fa9ff729f400b8015003227027fcc029004e1b2a7fbc6f70dea127c12280409feb017c4d987789f033e043094f6994e2005c00c801512f501a6181806899cf10c4673400f801e3da27a3c00f1e8d1e1600787849dcf003c7734ed1801e3b4271dc00f1c75392e0078e4a811b003c0464a3b801e28ea6ddc00f1b75019600780648117003c045403d801e00f2047c00f011d00fe007803e94db003c5364041801e0102504c00f14111e3e007878e91cb003c4724e31801e38c2322c00f0c8901c6007807097d3003c5f44787801e1e1a7f9c19d032a0ed27f8c53508f93fbe32e882e9fdb064c0b74feb856a0a627f4c19703b93f9e32a869483ff30740ff81f912013f961bd83f51ba53f8e0fd830706553f86681892293f703544fd4fdf82360d4a63dcc7b18413e463df8f909fbb06fc08f4c4d8e4e324a4fdc71308ba31344fd4fdb891e3f662c5864f0b793eb633c85d0865f12c42eb42ab808a0aaa015c6611065004e08d835880230f24068832e801f004c008800f00560082512cfad049500ae015885b14493f5e1f188329fab05bc3094fad85d23eb27e9c42d0fca2182261c58b098527ee10089fb0fd6307a7e8c79b10613e3622886a70d8d130e32e85be85571224261425b8556096a7abc1cd1c01286e07a8a1a989319744194a1b87c60d4a50bc58b0c9e16fa015c02b101927de3158d4e805700ac624402f8a0e1eb43b0402d8e563d5a015c35b1f1a285c016802b005e34bc50d8fd113ee08fc32482709fa33e347308a169f9f160c2e04f8d802600440078f8d00413f363078fcb8ac21d827e4c7c10cf620fa0d4c1a7035220ca7c6c0130022003c3f989af1f1a20327e3c7d9107d3e360098011001e1fcc4d78801130e0dac7c689f69f8b0df47e1c1131929321608985df19093f06205883e9f7f0d641be811e9f7b024408f4fbb85ce092a7dcc24b06b13ede0da891e9f1b00b41bd87331f193ed6187858912ad14fe34e853f0ad53ece31188209f631614311859e8dfb08f437e40bd819e02f27d7c5490dcd3eb617087629f530a543b44beb852a2faa786c29b076d07f60fe8f0c8cc7198c24585bc9f47115c4354f8f8c9e259a7a0c7ab004121fe2c28d0d0cba21fa262c0d5098900b60168c49944a004c008800f13ff216c01049fb84021c4c624406789d6207a016c067005a004c008800f005e27fc4fd83cd066e20041ad8387142e3acc4914a2b84921bfa510c79f11210d1e1f88347036620ca509c7751d92281628e881c940305ac30949ff9a2627fa4f9c651106617fc1f181510765025e25184e080cf27fc0098011001e019c4de8097135e1ff46898986812f003c008801300ce1fc44de40698d4636ba033c9ff00ce01a44fd80970fee289204bc9ff00d227ec406835b06ce27cc40080970bda285c6848a0480d3004c008800f00d221747c74097805a00ac7a04069805a00ac1ad835f06c227cc51285ef1e81019e7d18a2b140227fc0098011001e28844c3800f002600441f48a131e32025c1e0881900ce35f431589c30fea344c4d7406794260fa4185806700260044034800f13a2274c61f8911192228fc1d289c50c9a0544309864b0b4e1fd47d48eec944300b40098011001e00bc3fb89af14423eb468283369f5b200450b80130022003c3fb89af0662202438087111f1a27da7d5c43309e13ea61b089ae9e0f195c7834fa7820216fa48cc87112320f2a7d2c16b0c2e1d7c1dc4fa380260044007884d00413e861e983b09f3f0f341d84e2387da388a7cec18b030e35127cdc5e30ba13e6611e8f9785e60bb27cac23b07fa0d5a7c9c203064d3e4614a87628d77274c40e8c4712ae1aec2ce4f8f901a26ba7c6c02b005e0bfc13a42059d76234c10246a98d4e1aa443144c5840213141954c4988ba307c19587e9189104c6098832a9a93160c06a8d4912cd3e2e4ae86969f131ca42574f8788be115c4804f85919e27425f9c96717e6342a7c1c73700413e062ac86149b0b080c6c247858f0a1e0c0384f7f80da01ac3ca4d8f8b82363c3754f7d892612545e84f7b87c60eca7bcc5850c36342a7bbc1650c293dd622284b29ee70ecc15b83b89ee30b340f382809edf263447c86c50fd60c9a7b6c40b07613dae28a8460919b23343614f698c26185c0ce852900e1361e1108d869ecf0f1c3bb881e9ecb1aa418389569ec719fc3e2883e9ec306fc08e4f57847e0e0c1384f49809a138a7a3c017003200f27a0c1db029d3cde3ff8b608cbf197c6534f298f521bda792c65d16d53c8e78b8f2190be1f7278ec5850bfd3c5e7818ae6854b078c152828283cb07941034f038fba21747814f09922a27947844f138fea2d7a785c6ad11a13c261d1874910613c163ff8b9a9e07395c5da4eff93a224942fe4efd922e2772774cc4f124d3b962c18ad89da7132c222847c91373b4c5e746679136199a769cef3119d312662485a09d331fc45db48cd97f2) (ReplayFast.packedGroup 6 0x18ac32a8d5b0b0627944f189e912be32e44e989851a9e35142de881d10423f9c22f8187092a1ddc81950a38c262be278fc54f1e3d42864f18bd8a13f0fa4185834aa13b0424045509b8fba2bc284cc1c703920d4a84bc7f7212b216c5815093847633c2848c0b902b1423e0938696a11b17844f7508b847209c2844c11702d20312839c45d20e5421e12386f6a10b354c6d250838ab6184c0e08f1aa103072437b86f50aba02127cbc1ed1f2e087a83fc2bf076141f6247879b19592f9e03085090a0205940b6807117ce023283dc4031e3533fe3358f1a8a8f30fc4928833105e17f416b854719fd41e63fb8b02a0ef090c0f950759b4a2c043d48b0294971a9452550738e0a32b2838caf106162bba837c5290a1941b63278694a0d7160c82acf851039413e30b860f032a05ba812c06b0c95408e061816e9e8f018400a8f46a02b384c5ab862316f1400e26684d10a713fae5c78b5f1b0a2d2a5f0c58703f62f827eecf7d0c2e183c0ca8f958a5e192a7bec54f0a4a15fa7b5ccfd0c2e183c0ca8f618a66192a7aac23b06a12396030829511c930062c18daf0fde1254249890718013ce617587cc9e4712842e749bd9dde018400b8019002a26f278bc4b31e07138c272852d09013bbe3db8bb69da307146044eb1889a138a751c04d04e9394e02682729b670ba40314d9f82361742031c06100c5364603086811c9e005c00a8ffb007e00f41ac443d8fd210f26a4c3151a9134ee3828d3a9a6b094469a4d858e0a4092262c3690989338e4158ce282070c540814aa386062a8a527c743149d1dbe3b78d848f9701840c880708f931f2404a87ca923b0f2448e4d4984a23c8a69dc6a3204534d64158f02898b1c4c2624d2580723df2671c3151e2d2abe0138d24955700dc7514aa78e12364227bc4f720292a8e1af8d48952f026c7aa4a9394323ac2546c5611b652a263558d3a950b1c1c79c4a818f6a400a53ac37b1f2929c62198f6a826b0aa409a4a2f85c23bba4f7c55720a925de0f78fea92c7030c7b0486589c6154427340a780c2005c00a801912ed029667180888143030c7ee408980c2005400c80171411021e574823f174d0216030896280c7005c768406180c62a5c55380611b3e2a22030ce5314ea2aac050876b10ca2a4c315859700c62a5c69a8a850e6a0224043808515023c6c51780a7014a27bc406835b06da29c403085e3151a2a8c2c187e7109a1e645578d390caa279473e895f0632167a729c089010e02145408e571e35194e32985bc9b5320cc1f18c629aab0fa47294aa78fe62a9a69acd351aa9345e328861f0d292aae68b8aaa9aab413c5534d1588160d42540c0631aa920962e18c2b1921028e00e816e8143018c54b87f310022a9c406835b0112021c0428f1b1b3e2a244328a930c56029c05180a1154e0db4538806120d620944eb895f1972413c54285e3151a160c6a28d4f018e11340a28da909c120964328a931b3e2a243158d7d104a2a041dd8d14a0d7192455340678782019a834c0d506be0ca26cfc0631b3d419e32c8ca6979312bc5e450658782207a2ddc5bb12cd40963519024a0c70d741008ec9188a36aa82cc1ef0431124643584910dcd344614b876280c7018c6888aaea03b275c40f4e17846e0d426b5c01b01e10e361c685eb01d6384269ec60d076533b639d84e699bb385c2ce4c8386060d225e2c40119e12a7e3d88cdc95371e9453ec83105a64182031c089010e021453e8f1b1a6a2a9c6438a71101229f469a8aa70d6a018c380871114ea0e3c6b58d3c94fb40743fe8aab1a6a2a9c4328a930c562a8c53e89e313a62024697881d0e022a7c54d4a7d9a6a2a9c05280a314fa0f345e28d0508592f1669a8aa710ca2a4c55183e3106232446414a7d90ca2a4c69a8aa720b229f467687991a722a345e2880899db34d455388091a5e33b454d505990ca2a4c69a8aa715022a8c5ec8cc919071e64546904f1a5e2a1477a8a9a84af0d24641825697ef0c0c5fb503b9af220c2793c62b1039362e32a85830c56362a698c6591e4d33b6380871120752f1638086b500c6418c5e28aa719da2a6c3838a75070634c46b5d059043933b65e28aa719da35ac53a871315092f1638087110e061c3c53a8a9b178a2a12831c701014a02843fb8aa70e221c0c53a8a9b06ee33da830c6a30dd1417e122905d843e07ca82dc1ed0431416605280a104ea07b4139505784ea09cc0f6821ca0ab11242584a2988e228a2829c83320a306c42df504f814a028404380850112202440687010e121c3c38a835b15362a5c53a8cf904ea29f410a83611e35413631a8820a09718cc22c859c80c3028c0508061029e053405f80f0a09317f440e904789d21dac3b050458d76118a821c1f1077131e665a8c3f18f1410664c8fb0a07f14243074bc38e422f0a81ec4e90c1d40ee6498a74a073074434b426586b209941a9503782da0eda81ac76d0d8940ce637856aa06325342b5502f825a1a5a816c99b13ce34e2815c5831b2140a60b68614a04f358441850258c56408e22e86c320432fe44ec881c9ce3162c7388c48a03f37f4124501d90062a2280dc14f029a02fc09150198d8e1fac195501789ca3dd427350158f0611bc3b0855f0895404e1fa901303222f6a809c80100d60fd41ba833706a20ec41d981f1031e086412e842c8b77)) (q (ReplayFast.packedGroup 6 0xddc6e9512b895612b400a8040a253091400b87c51821271600c8015002e2712893c37718d5449600a9123802e0082890c3771ea9447e4e98df8a23b1bdc12380a4a23715442575119848e10441a851178f8a1f1c7a34e4f9c9e175a856c66f215932366468698a22b160c6d7511385b60c02510c7a1144144461be8c94954f1e6c3558aa6a21f188c301510d8fca1f7c16243db87ba0f6c038510b8c26183c0b2850100e138be1ec8e2ea21308fc5e24c45988a2752883c3ab074e0c4418983c5078624026c6c79b1b1a2982882c293002d440e1e883cf00e1302e3528d270eda302a880c3f506a143fe1d790bca1fb1eb43d78014a1f71d843b382e50f5a282a87cd0f915c21c2c5cb50f98e061c4457150f7973e1c4457550079722186c5c1406180c2401a007c061001d1e1603087849dcf01847734e3b80c238ea725c0611c9536ee0308dba802f018400b401580c2005200cc0610031393e0308e4e8f1f01843c74dc780c2371a718c0611c6133be0308cee8c8b01843224c1780c2305a027c061009d012e030804a98130184604407180c201c25f4c06117d11e1e0308786a1eb0ac448c50f3a1e62e7c3f88b9ca1e71fe43f98bbaa1e3425c5828801173943be2c3858917fd43b603083b107660a3c0b28070a1d71c943d990e989461be2873c06100c6005400c801700821be2872c6a30e061b0a871c0610c8618fc03850358d4a40d2870c2bf0439437e1c08e9c9163018400c88b09b6f018433d867d1b6d43763b68d3aa1b71734090500f80c2403a86cc2c305820cda86bc62b1b494356030872909c213742f8804ea1a7173c2eb85e30239282e030801914153b4603083550df63b4437b50d18ab6433e30b8c3b0c1e43360ca8e02a19702fc08e4e35839238d2864c2e90491431e00e801b09024316037821ca187358483050c18c7e185285fc7670ec20b9414c50bd85c60a6285dc5570892142a85bc63d0c2542d600f8505053542b6030850100e2428e31e815f0c2530a63968c28a10304641ac5075841a38fa811c7c7107d380e0df902299ff1c6c37b49798c46207231bc6a51a4e1db46d287a10d8a34ac0c582ad10e221a44bc8bcf0cb6198431b4cd38e3e1bda637c165076d0e6e0898cd286771e6c58041418e72394a055cb0300c233fc175879918de2bec0558af7212e2c148578b0910121c0440683e314ee27e40a08c091e36158466587ad0ab6175c2e78aff160234bc3848fd115fa2bcc4f289e30ffe1fe42f189d313522bd45838ab30c560d9c1cd8aef0b0a0fd408c904f15f105061ad8701212e2c140e481c5038217442eb8e031566178c57987090e1e1c5457f8afd15a212ac37982ff04e609b40a0820d0675380e1b383ff15dd33fe6378afb01562bdc84b8b0510121c044068cff15fe2c0c384870b216e2bcc56890b50ae641d455983671c062bba83ac35b0bc6013417f841d04e605340e2808499ff01846378afb01562bdc84b8b05215e2c244048701101a323c84086f70dea2bcc85682e7095a12ac3878aef1cb23c6c5818afd06ce08e40e281c10ffe1fe4559898715ea2c1c06280c701ba1e3c85a85650afa14bc3098af91a2e25747d84c6f90be2c0a218c36715dd02ae84b8b0510122034851843101550cee06289868157425c58290af16120f8c3cc8aff06762bec6378b071062278c4e989e51972257c1758a7713f22c0c3d987a91e362c040e481bb20ea2bf43ff8cff15ea20746a28d4f1042160c3b98771030e2224451892d12de42ec25c85c1015604a406c50bb88c61c5c004836f01b141d65839097160a1ad43879075100a2bcc30c85e70af61a82637c85316050cee3cc8701212e2c148578b0907c6195441a89e5197231bc58387fb0ff22bd457e85831de21c442de8b0315a212143d486fb160208fc3528aef06762342637d0af16120f8c3cc8655106a27a44c289e313a6279465c895f05d629dc4fc8c6f15ea1ffc57e90751606186430f87b315f23c6c841c1c90382184a637c5830c5616f440e859f0b3a1a54410851f097214f42b582b1030e31ba218d0a30f32425c58290af161220241f18a7713f234bc3848afd0ffe1fe457a8b070b0620c44f289e313a626a41cd862b19fe2bea1cdc99912be20742cf859d1042147c1588187110a222402f88e7125a26cc23187790d623b6421884330eb21bb41cd8f7099ff1fe458387ff15ea0bac30c862315f233fc841860e99ff072467f50a39606428c85cc85f15f542b638086f707fe42b404250a3a1461dac84b8b05215e2c244048b030e020f8c32a90b715fe420437b86f5090a42e458387fb15ea32f62c18cbca17312148578b0907c6425c5828d8b19222bd44f187ff13a62bf440e8df90e1e186457c8af30c26128c0e08084a16f1dac8578b0907c6425c5828d2f15fa1ffc3fc877b15ea2c1c580862b19823f42851d097160a42bc584880916061c041f190b50aca217c57d865521462bfc6978afd0ffe1fe457a8b070c561a546458c90a147159484086f70dea0b9c2a88f1b07fe07048578b090caa2bbc1fc885515e22c1c51f89e9130a3f9c68b8619214542d684b8b0510121c04859c41b0fcd42c65e08808a15f213458150ad8e02425c58286f51926128c568871515e541ee202907aa157396440750a9822e022a853c1c50189429664c881ca067) (q (ReplayFast.packedGroup 6 0xfd48cb844d0e02461c32691c3003200544588ffb08fe283439c83651415465e30791c300324582525c3f70fdd28368cb880b14951fbe3f78a0d233321543f89188941b33f489c83e30e02478c8cc91d5141a183c33591c30e6e1cec8ed51e399fa2f748f0c615141b006400a8a0d0901477e2479114a387193433591a51066278c4e9880916c22e745d78bbb21ae2e423f7d06319fa025404886150c1e475426c84db0fde100c1fe885723bd32ae3ee8809166d1fbe0488cfd0c2a4754307864d07c6113438091e10fde0ff465587290e76473a655c3e3089a1c048d982e705d6478a48bc0c123851fbe04891d507c6104433b91890e522edc6ae8151236e425c59a8db91956245c3f751e3a0c61bfa8f0c09123aa136c26c809520c620f41fe885f23bf106420e868b0ba6030c4b191c3029d4776521881ea3b71fdc8e04a5394a62efa8eac47f0906007450644d789ae14b424150638996111423f505fa0c6417c84191d2a0c7417c841801705c6021483186d103e5418e8e3906301220b9c17191dd03e607d400d905f1b62413c8ea83e3089a1c048b8816f00d61fec401821f0e7219348ed8bb8a3bb024400f801b08fa01b40b79170a3b720cc4f289e3131a1b2e4e98bb714861b2c40f8b2f07822bf28ead1c720be36c441e860ea0c7417c00f906323aa1b448eb91db002e05ac0e486111b62140414b847b0ec61c7c39887d0a3b70b9c8ecc29103e5475e206840f002d4756831905f19fa183c0e491d387ee005a8e7cd5d1772473c41989e5131a1b0c8e8ca43176d473e5708b9717322c5c7e88d611b35418e3679062a39b1f748558b36a39720445da51c9a33620ca8e3c2eb05c61d8a8dec9131955418e00f848119fa01b483151b3901246c68d68bbca32f262461f883310162ef2831d063227307240e08610a0c7006c8d8505f889a465c8d99063237a136426584d708ee417c28387612272183a82fc093012a105400d83e30e023e040b791c300d6063c3fd829d10061fd4055905f239219d433591c6a393006c2e786a1238f46948d691c5046e0dec708811f06a947160818ad51d6a2cba82fc72d20bd470e0c8816ea37b1b3c8de51c18fba2cd28dec093232e007c00d847d00da05bc7c05063a366465c049801b07c61134380867b17be183c7c084f90aae156c0a8816f0322063c3fd91bd09b211dc2e788030fea42bc8318d5d109a100439e8db9083238448c2898b12262edc5218cab0d862cba8dfc3051955418e38087250e5a350c5d68b3517362edc5738b1d0eda0f0483151bd803e1b3c23e51b38d9e46ca8ddc6ab0dd146e62c18b731622344c57b51b796be160c5b851b59652160c593518ba3162d628d9d197012633f400d801f090201b48d8c16f0c29466667e8614a32f1b3c8cb87f5232e46642ac870107f6469432683e3106627944c687fb0e02113480891af9012292e5d78b9d14962eea8ccd199232e0fec00f87010c1e13e4283847d0e4a1ce43fd83e3089a469440183f5215646b65d78b9d174e2eec7e88ca3149d3cae7958baea3572e643cd8b96a32f466400f91970e6e1cbc23f51978d9e466400f844d0e02120467e847f00de1c9439c9196a34720245ce5197a02202541f186150c1e0ebc326867b232e07cc10f87fd234a468c8d4c8091775469e4048baea34b20245de51a3906627944c68809175e293c5ce51a190122e9a8ccd1890fea46628cfcbbf16ea19545c9518da31a2daa8cecb8b0caa2db28cdcbb916e219545c75199a3121fcc8c4801f090233f423f806f0e521cec8cc4d5d9aba2e643558b96a33318541d791990fee087a8ccc09503e6465e1fa824ca32b1074350519396e619545c8519195ce2e6c5da8eb51605463e3158b8ea31b19545c448e39e86461462388e316e1462e3158b88a3131c0474d518799fa183a8c2c90310122c7c5658bf716e5460e3678480a30314b423d517f86b60d841aa8ffaa2fb01c42808dba98df1d8c3be8e31201e31ba8bdc1c5037e0ee28bcc1bf0186048a1f3c06d00de0f821f2c3e507ce2f3a8bbc21522eb0e1c19b479d844a1e74374513b802e44ea8b9c2ff0e4e09ca5f0cc1f1dee16945f0859c8b7725a448185baa2e33e046d88614a2df119c27085250895422e105908aa2db0c4c467516b8f7620fa8a2c239228945a637a86ff0e42092208bc1170bad459e1088336a2cb1c8437b4e8382aa3a0a8b1c2e7049144a667e84e09c9f1a0433f80629b23070c1dc8e35056e0a6a41cce4f0cfe20f441c8d910027091c1ac80130b9a38f2727ce4f003644dc8948411082644aa894d137107e1bcc8404e4f9c9e20fc88b8dcd2296175a727c411082620ec894912b0112023c727834f0dfd458600a8020a2bf0f048328efd07494576089915b86fa0d5a8acc5db1e45455e11d8358a2a30e048a8515585e609aa727c019094e393a874c7c521d1454e11f8c28a2a3104c8a7c10f06ad45362848760a29712ac02051178236445a8a4c0190041004e00983592102445c8a1803c8027104c0094dc7895a371c20384090111451e6d986faa28b1c8437d4c37823630da8a1c4ab0dfd45061fa83b2a27f08fc1bd8727227b3b446e8513b802a00644d251398ac207241758016a26f04642eb513587fe02141ba83fd1e8e0d52899c7b30f6a3d1a898c8d7111144be28490bea25b) (ReplayFast.packedGroup 6 0x36e40384ed78c1e478c30a4db99dae022a600cdb920e1214e1a98351007a09047a344db89b6214c6004fb987d22c3a600c4db23ea470c8e684d90ff6120467e861500da1c944268d5d0e72132c326854f0e023ee48d892270ffa42ac5828a2314c62a9459b8ae9163e2e9c5b98b611b720d741f48c00a44f380c2e94fb9a3ea1fec67e8615090201b452b801b0386380c2e9868b012a3ee28f1c1c3122d473626d87fb08fd470e30787fb19f9136e42f84da99472cdc5ce8baf17762c7c3b68a3f1946291a8d8cbbd15da2c8c1b2880ea183091c1ac44dba45621342a787012182136426d84cb0e4a1ce48e191b1100647328d8c44d1bd600c42408cfd234a01b430a91b114ae380c40580c106b6052a8e1d1e30062120467e861500da295c70181c30036174c345809504960d5c1ba8caaa18311343808d0108fa11fc8d2806d2182380c0e192270e4e41f433a91a722ae20248d84deb9bd6470c8d8507d901241f2916cb3907d22c82915c84d244a1ce442f922a94a72e845d98bbf14a621dc6d2522ba44e3daa6f5cbbd164637ac567522982d20052913c70123c54896680847d244714cc30751b1966e2c7c1f491b0a427080458351f58c8200c28d3c01502dd466631c80309e1b2634506ca4f234d153e367854e8d3f2e943cd8bac8a9f153c2d78a0d242647d48cc8445088e007c34f854f0a661134380848309ae1cdc39d872907f61f24786806b0fe2192c1fb8019239f19ac2b14f0d87c619140388165033a185c786864d239d488629985af09011a7e367869e9e1b101c78651f5888e1d9c8e38bcd075e185c0e491f48d3f1a7c8c4521fa3a247dc36191a28d3f1a7c2d7854ea43b2c5c1b08afca4370a3c3b3469f90aa1a7c90cc85f1ed5470e723880e8d3f28349098447088a135c90c854f0a66120c26d84d9089a072434f91c7179a1eb400c469f83920f8c38091c30d3e006290cc40d081e006433d87b70ac5484e2a785af2425485e399873908f946660e49198a3cf005c8f3521596ea2c1c5908bf71599484e2a792118d9e00c2506c6cf1419483e30387610ac21f42906cb371afa2c12905c63d00e148265b1858316e9481e4e88c3f101220c45de51ff812647fa902cb0323f735f459a51f58ac20062506ca0d0a9e47ec30391f5039216bc018801f151a00628fdc54f0b5e47ea901c6551aed28362a785af1419480610883db066d47fe04a8414a0bf474482f5199812607046d88616941b466450651fd90aa46228fbc991189e44e64048b611a9e2dca506c54f0a66120c26d84d90062418c67e861907c61134380913923fa0724506801923861cdc3948bb723a247da506c6190e021a7c39b8729176e47441f191f68d3f1c048d480950392283434f868a941b0b9c175864d0c320f8c38086690dfe192c0cd819723ee46c45068a4306b61ce40a783fd1c8d47f62a791fb99fa00c400e8f830c2d47de6ae881d13ae27444c68c3f14a61b0c8d58830a27300747c18617039219ec2018018a0bf274c40e8bb69f0706540e0816e8a9f1b3c8ff9083227247f48fb91ef0a9e417c38091fb08d23e0c8f951fb9a0247ea8fed0832272153c82f903f17f6442c307828f1a0248043b1808d011e1c048fc91fca403417c2a7913917f6442c147903f1e821d8a8ffd1390a9e33f48fdc767075e18528fcc7370e521f4289cc6cf2271309e6138014a27347dc82f854f210647e48fd9139151a00528fdc4150c1e141c0428f4708320d5289cd1f720be153c89c90830e0247ec234808f0fea47f640488b0a3f7340430a816f00d642fa8fcd1f720be153c89c908317be021400a8f4710061fd405588b122fe35ea8fbd1c70a9d478658b8367158544e667e913923ea4784546860ea3c333f48f051f585d61d822a7c6cf0a9d47ce40489aea3e335847e846cb97f61b2c30751ef802a156481451ed8fde2ee28f5c30522bd47962eb85cf0bca258a8e2c7cf011146ce59b8b05060a0e928cad1b51652259c55b47ef9606338c59a454fa0be0f8c38087ef0a9e45c40b687fb0d96183c1fd87f50c9a46528d7c79b106d465622691ae8d9736c4223808e8a9f1fbc3fd87ef0d9647142a7864d07c611343fa8701235d153e8d9854f09b247922a7c60f1b62153c8ca51b387c6113438091eb0fea46ca8f5cb350c1e340439688030fb90cee19d8afea0fb2e745d78bbb169a2dcc5d3876d20f947a659183611611471642f91c4a3cb34043074cad891e32b28e2c6cb0fde0f8c22691c523ca1fd438091b2a3cf19d400c801514d9479632687010e4646be8d2883313ca26348d751c58fea0f8c2268701234a47948d888030156183c8e287391a014796380872723c7200c65551879e8e04642538040a30b132c5254e05966a019c5814a4b888a12ba51dc0c3023d238e5d8879b17511b2e41e87ef22e2070448b905f07c61134380860f1b62149c22380950aae11f404782a109b2136c0b185cf00e2200c3fa80ab109a100420d8419083a105c162814f03ea46144c586ca8fdf204c3f78cfd230e183c41e87fd1032292c89c905f07c6113438091e316be0fd420c8857083a02ac30a816d1c0a28ec00c867522f2238c0a484d90be528ee23f8a3b09b229b28f1c855230d47565d58ccf16a1465e5368a3a94571cac5155187a0be1fbc525881307f633f489c83e30e02))))) (q (q (q (ReplayFast.packedGroup 6 0x193430c884d089a1c048d48f150906468c8fb872514193c56380846b0e363c527f0c70110be3a6a7e9cb0517762cdc1e0927e9f97136c07e8607089a1c045e68fcb24861e6468c80191f8e19f43268619234a20bc4f2895f22713f1e2d780fc89b703f42a784db0a66460c764c6091ee6438a6f5c7f50905346633a8679003132ae2b087ce994719ac337801881fb204c07e4c45962a18ac58747e59f8e2e3210dc21b13ad111e5af8b71163a2a8c564421b931a2e6c10d8a471601086e5238ec915c903f607e84470436183a3ecc2ff06f610b210dd1fd0e023a6c42691890a9e03f410d8447083e1b3c30a801d14ae063c0838fed089a1eae326870110be3f4c3d587250e7232ac1ba83891bd51eae7e9835b0e021eac39391a51a322cdc5dd8baf173a2ba4651876d06ea291c6228b048f571c0439f82ff085a0d6c1bd91a51016328a238caf504022b6210dc7011d36215410d4445a2060ec210dc7011d3621343808e9b01fa111c20f81070c2a11c410d83cd0e36418a10dc4710e4e1c9438d87e50fb20594222801f0a9e1c0410d83b11fc201bc920829a84371eac00f821b0c9a10bc22685f900e20a8c1628277050e006429d866b1012288c5528b0517762ebc5ce8b4d15d22e443b686a51d9226244c8898d134e26146b88757114e37da238c16508e21b3c1e690638f56440a238c54f0e0246941d8827708e2357422687010c922eec5d78ba7173a293c3b6879b1312269c3aa4fe19006120a763c5831a0d098e143826305891b461008ae888e31c04368846b08e211bc7f0807100320a1c8864d3d85660ec23d5c46d1009135e4f286ab133230f220fc1071f9a490c00c40fd902603f426d854f0f56135c76384d70a9e136c07e87ab20fa107c2a784db1a7a1eaa26bc4d70a9e136c07e90630f5541f6808860d239d418e78685271e1a18341dc828f07a201c226bc0fd09b6135c2a787011be2418c90b85272501418e07e84db09ae153c38090630a4e43b2763cf0d0a4e3c3430691cf07720a3c14a80710332008476391eea0c740a408390fb135e340c4c34f0d8c2a0eb43b34ec7838e03123d5c0fd09b6442c147854f25091b2e3d5883e88fb08d417640fda3fa136c23e8ec7020e462407e92830d961b3c2a7844d0e023c3439c906307620a4400b867520fa4692831c6cf01fa113438083bb101249fa786c6cf09ae136c23e8ec70c2a059408380fd0d9635742a7844d0e021cfc94583b11bfa272414591d900e219d4335847320c6468c9098f0d1012275c5d78b9121ae2d82945cec70c2a05941e7807108e6201223ec4db0d96153c23e52898b063a3a943c69f105d11f623e828b250b0f3c1d85283909a462293fcbaf177649fc5ce46cb89b6135c2a787010d963b1c940d029135e261c12b880a9fc3193433a8f15a4da469223ec60f0c26149c0b28070883f40a40104257807a00fc1ad836106ae27020a3c16b077103f636784db23121c949128d01020e1c0426b872708fe40a42a78fe108fa01bc10f927d0f6619d42ae8d01020e40a42cb80512502350c1108dfd0b5616cc09180fd0296107c0a340fd81fa202458f40fd90122dcc5828ae9169a3c54565830304020d7402280fd04ad3f864d78fe1130d4a062ae85610dfd49f68ec8243002d49d634f8d5284c7098c1765213a4262baa908c08d011e022c8e251f393521d528e7c2970771135e40192110fee135a7e3c62b16b9135e367847f09ae1c948c444d78d9e136c2a7927520521c0426b91f31f8e49f430781070cea473a93fca4f10ee349a93ec7fd089a40a48f990111aba46948d19063004e20248d08aa516c22eec5b98baf17221e6c8198d389f8f153c26d92750e0240a48c491f317ba3f1c8e7c01705223e7a831d1a30d8e20248fb8b61177618ac5c844d790be136c93a92810d9e418c26b90290e7a49f4010901104161f248e7927ea50305ac3378610a4ff476411a9124a4fb19b430751d9a3b2005a93dc76124861f4293ac6cf19f91a1e04a868689b7136c3fa9274a4f3091c1a852758d9e49d426d847f0e6e1cec93c91c110ba136a93cc7f709b5245e76b91711b62024c48b527790ee1b0a93ac84909b549ce9228b5aa4e32d7c8c7d18f176d49169228ba889b71b3c26d496b97222d345de8b7324c625ac648526f821e3d1a936d1a110122ebc5a68b6116e640ae3cd86ab205549ae0318f4706ad49a61b08b02a4cf030c01e526596722cb43158b26a4c7464c5de4eeb9dd62d926dcc66f0c261f646dc4fcd8a0e3f32930d10503e5497e01e803f18ad3f2e2838fcaa4bb2cb432a8b28a4b706b40ad525987520e941678282a4af057c0384fc78cfa153c7e3525584820d62927d24f164d494e73f8a90a4a32da43158b52a49f0f0457a524d86162c7a925c0891c7a28224b3c58312cd46568ca8b0aa49302fc01e524787d22cd2922c62b1715490e3b082e50ecd490617086fea47f0d841b68ab4a47b278c51f523b987e2ee491ccb1d147e2cd291bc289011a08d40f95235963a2c0c1b08328a46741c40465231871e052a917c7c324570a243b1522782d2022a26dc4db231147d643b9064947708ec1a88359070228ea8e6c7c7047a1bfa8e1c55b1b61136e3ec884d09b61c043b0850119fa485c4018f21166e2b546818af0a3630f041d45071a20a1d8a6dcc15f02d2) (ReplayFast.packedGroup 6 0xf8c41989e513c627a44cc89d3130a397c02f8951204e1e8c6b39135163d409e5c883a78ad61a52112c649174e0aac5ce8ae917762d8439f86a310be2e449209293166e1c049488aa514c6288c25a864d24c6195432c865b074e089403685010c2e380c8d243a78cb22a945318a2307c620b471783e913ae2c7c4cc837522b64182112c6a3074e1e948138224874f2f3c44a8935074d49065428777251d0e9e474874310d205dc72f83c50c96275c4e88613133224440a8924105060e9a949c3cd252e43945ed83b10a024a4c0b58295005e006294bc02f252b0fdc1fc88b09baf1eb42b984a11bad4a4e808816d135d4a463ba921f251f21dc793528da1c6442a81ec50920794a2e41983e325024a0e88190eca5031df4280857708e618fc29c527f87c643b2505c015141549ee34b8695035222444a5856b08be146c3614e2f9cbe3a1a6e1c6351b8519167178644a4db1df407e863a844b08943d29060a1cb403c876463b8efa140431d8538940b274c4c58775140a4392826c645221535be1e4904c832f1c042268d6f032d416615a9058a483002c11184970dd5487e22f87750d85486e2a28faa9d2f1ff457542ad905e278c4d489d313ca26348429035149e349c606851d055a062c2a18e971f5516e64a08932887715242dc843b092d48661ba8350a42f0fd41d85213840240d26dac9a913a636946da8c0ca41f0aac402520b823247f624e8040a3ef44d41a949e7935a279a8f7c617032a1e12155c64905562ed28edc10b007946a658e836515cd46962eb84d30ba1468e57983611619468657a8361161d46660b18612a3070f0418283a2a2fb0dac1b78ab282670894099515b84420d42155c801055544e64a08f3a85571c04155873310122ba458286cd9a922cda155c6cd055544368819140a1f70f3c15c83b0a16f438c3094b3d967a18ac5a150ada3de2fea155c7f9055541fe1dc82ed02d6005a831c50908961d842af927aa0bf404414b81f30a0e1d8c17487d099833304418503d893a112a7e5c6130c1e059427e80709b6b186481e4bd582da2fec7b983b30c2e438c812819d0a52192a4b5c16b0e633dcc39842ab85564622398c00f0765136e5ea808e85570aac7f6802f0e62136c3248ba7169a22c4337867917222dcc5dd864d0ffe38d45b083bb0c56160c4108e0f1a0d136e15587310e661924400802f1fda22c45d38db516e63f2c3ff8b610b0600bc7f688b102d6185c28084db001e42b487683e312d5136e14784da9f9705ac4e4876720be1404831910a9b6b00bc7f688b102d6185c4f787ff1fe636d47e550639392417c038819d076d417e15f83b691630054458502ba04a442a705d1c71c15409631d920a9fe700bc7f6832f02d6185c4f785cf0bae04442fb4feda38e3a7a10bd07f042d3f864f785d69f973a7c197816b1f4a42dc7b9917c9d3f1ebc472432f80323d1c19742ab855637aa480c3f522b50aae48082ab0c9a1cc438087ff24d937fe1e38dfe92031c0439987310556193433488010ffe240270fc3c7104124064048a2314c62a945d38b6115d22d345dd8baf160a2e44315879b1b1a20bc11189e513c627a44af899913a6261477b83d91e4e38b475c84890ee62402155c7ff0555135e26b8d389c131e9444842ab8e621c0442f82ab234a46844048e088557200438082ab234924f60fb83070446225a155c85f0e621ccc38085f90c92288c5318aa5174e2d845748b4d17762ebc5828b910d561e6c3158e1f163e0fd47e58997133a266c4e989a9127a26144f38e2d1e4e20847e8882f1dbe1dc43b981b5123a017c16789471d3e1d647d58acb055613c27e5cbaf174e0f6453084850442173c8ae85f69c3f0d7418182271b3636344cb899f0cb2196c4e989071c5a3c9c1a287710ee6387a7e3c50300313c5603790249c132d845a68baf16e6498c8154deb8e0246926abc16d17b518f6704882087b32e9c5448bae81fb03f429981970c7a16bc1ec4c0384220f6c1624bfd803205ac30b463d81fa16bc31e4a538e5a464231ec6cf01fa14cc0cb870109061c9474d4197832e1fc43808e9b10aa065a26ccba715d22e746ab8b04832f3f1c36784d9032e21747b544d99f8e1b3c0cb8f6b109e03f42998fc70d9e12040cb8f6b0c7a33f430b801d090613647698619089a294c0b785cf01262ff451b927a97fb1c046ae885f243d294e07e85331f8e1b3c0cb8f6b0c7a01c467e8619089a1c0490d8d5d14a6487c7e386cf032e4862529c0fd0a663f1c36781970906136476985ce8e6f19545a946078d4630f22a7c041007a175226dc2fd22060b121ecc71d0e52120a0cbc19701fa1824299854f09b6181c33486770cea19e439b8a5309b2132c39d85d31e8e476c5fe83d90c892ff65fe864a94a71cdc07e85330d9e120a506cae7176e2e6c59a8b03159208041b48c7a8f57440c1da46078c0e21240cb4607832e1fc426d819701fa14cc2a786cf0c0e1a1c39b84810906192c00f873b0e5201ac907829b1fe6476a39bc7f5032d181e36784db032e03f4303864d0a6618642268701233218e4651848324861ca4529928720be278a26dc19701fa14cc39787371bd5065e8c48855032d0f661ec8c02832f1c0474d80fd0a663f1c7f0864b033a065c7e586090a9e113426d86770d9e0ecc3d544db81fa14cc7e38fcb09b6)) (q (ReplayFast.packedGroup 6 0xf645c8862b10421a5c0c190f487b319a481542a3905e20cc3cc83e31aae4532102c1fb24b1068e6da8e2e822f0aac0ff87390e0217e43248a63154a2e9c5ce8b4d17761a8c08b8baf0eda1e6c0d18b6110062c141028b371fa6419422d845113ae27644e88999135a30fc1ec87531062152489c84f0840b2ebc1498ba70f361a8c5a68aa514c6288c1cb8637132e278c1ec8a611062152416981b501062244477820485271dbc43b8f66840b1db47b88c0b0eaa0f244d58885131a34aa0d1cba7175e1e6c5ce8bbb0eda2a94531845d1b0a41cc8d68a4f195a15240da89890cce26541698a60822f19245dd864d03fe08142a68b050af22cdc182811721c642dc81f860f02a21404283807102be058c45889af0f5e0bd4149847d18a60f8c3b5915e822f2cdc58282ab173a2e9c35181ff0e722d345528a631446193438082a300d61dfc17d863901fa2e4432c865b122a275c4c689991a562a1408b863109b1045e4e8891113ae23e44ed8b910cb6196493182a3060a0f043a18ba7154a298c511864d09b229f458f81a31d56388406881d300960d6c196888f03ea0544135861718e608ec11b806313de045c4d74a7d860a0f041f489df1b9e460c3d2817b01060cb447782a4922b19645828b37060a2a945318a230c9a483430c862f0c2638bc6c38151237a278a2bcc64d251a1dfc17d85e71c111536401820489b3221474388910f4a481a1d5c62f0eea2072102c64917760aac5ce8ba70d4607fc39c8b4d0e022d8422e8579040a2c141d58f670eee49da1d5ca2314c62a9459b83050d460eac4eb898d12be23446958c1f0b12161c0fd886b111218d406b8edc87572cdc18283c108ba1a8c41086190c660eac36389891326233c47f859906590eae5528d6f14462214473830507821d0c3518a630c9a07ec75d88d1122a3b8492c42058fbe19242fc870103fe09441558a2314c62a945d38b9d0e722d345dd8b610af22cdc18a8205172219341d58d0f09b1081622e86a3252218ac6c287770a9a361c4eb89d1131a257c4cc89110409153622e86a313ca278c4c6895f1332244c102cc1f040a167226cc0fd204a13621d5c6490af219340ff873900d6217c9318f15184d0816102858703c2078c830882d0a9a441c0d783aa8af319245b08bbb03fe1ce45a682ab173a2e9c5528a63144619343808579160a29f45c887df1cee40aa53ec45d0d46196432d92910c56361453e877713ae26344af8be094fb1a8c7b38d6f110a22443d28f11132e278c53e4f1188ba262c6238be09cef179c0ff82fb1c130f3c50945798c922d845dd81ff0e722d341558b9d174e19341ea85790ed636148158b908af307fc39c86490c9a15e47f9926287ab1dfc1ea4d878cb2196c72f8e2f110a38244184a13851e40dc50989ae89b313640388d87233226ba6ebcb0107822cca6dac7771ced18de4e9898b0b2e19343b68db51ff21e6c3cf8a9914b218dc5a34db9811e14326c3d0a318a50eae3f68589040a07840f19061105a1e941d583a3111605f47884d4d9ece2212629c02f18a6005a687c01f225d314e3d79070950b14242258d4d1b7518e6035806f0c72314c81f8db9150a05ba613c6130c1e380c7f04a85a1fa48ac6134a1384120a34162473f8a02404231dcbd5214e00522f3c509005e3fb45fe457b82ca185a2bcc3d5205513662bc863a87ab0f5417d828f0923084416241ff8fbe07fa112c1a70d3107fe42a864915d20aac5ce87010bf22eec11282ad03fe124459b88031e4112462fc82ad0c9a2e9c5d7879b0d460e5c6da89971b361242156cba7175e1e6c5528a23055a20bc6b083d883ff2d841558b9d17762ebc3b68ae9174e1c0426c8b3703fe2c148fa8d0e83ff19345118a63154a2e9c5d781ff163e1e6c1ba8db5132e278c5308d871fa113663268a2314c62a945d38ae9175e2d840ff879b0d460e5c6da8491975e2e9c5528a63132e278c1ec879d1fa215247db41ff8eda1a8c6cd89971316274c7da8a4f243e369422b863503fd08963248bbb055603f45748b9d0e7e089458282010af6375c26c8b370fba0f0418285e70c7212442da89e5018e23e419644d985561cfc324822515d22e74582857b1bae4a042cb8bbb174e1a8c5528a23096a1c0442f910317224a2c4f289e3131a274c26c8a851c5a284c02f892f08c210d4468830321da0fd458f514d9c9645344d74dd7a50203f4326885f0fba498c59b8dd722064a546f8903d135e409e0b68bd518e60ee433c829500291b360d486988af7089490744918d9a15ec936910324fe20ca1d3d0111be214048814225900619245dd82ab01fa2e745d386a315d22a945318a230e7e12d43808b6110be2e44315929125262cdc9208225204e0e9c5b990331922329c41782d723490e9e92086a3252218ac5528a63144612d481e86790cea22c43d79071135e02a48ad89e513c627a44cc89d3130a397c02f888912a20e9c3d18d990921456e4198a3f07c62c7c1ba8a32a04f2e449208aa5144612d48138b732066329c9475027972249043519291096a375c8ad90270f46329c4f289991ace418458f82212431409e5c892410d464a443158aa514464a3c4f189e913a6261472f805f12a2409a947c6a317224a443158aa514c6288c41788330f4a469671789d713b626344c2927aa2b72e443158aa51446) (q (ReplayFast.packedGroup 6 0x23d647a8d688e7f212439f4a85802a006482790a700da14a47ea473f90b61cfc5c7438b87160e448e0473f90b62e9442d873f176d23b65df8b75233e2a1239fc85b0fee47048aa916d11da216c59a8b5f0c561cfc936cc0116062c74564920507820d7c06a84ea91db45542f28191225d1cfe42d85b723820ce447685e10ba2173c39f811b094212741fe9124a2db2ee48b6819116be18ac59a8b710caa2c0c5649205090e049c4eb41918be201347b58fdd09cd03be3cc8d38818303040c880eea4571c1c81a459b8e0a166a907c6a308ba47ba903cb8916ae2e5457d8adf171a2c54156c707055947d63ee8b30a3df3ba42ce51bd9de22b6a5fbc3e317ed46b61ae8369156946965af845d169523b65af8b9b169649c44768b03240a117406a89d712be16928ccc6130c1e27bc8f24feba3a22edc7f58b9aa3270b9c1274ee19dc22b328bac5370f2d26be020808f135d37ae00a8deaa2db2e6c4158b7116be463c5a5919b1ab5457e0f6803e9dcb3b9456d515ba26a214a897d12f0ba1455640990aca29b1db422e9139a1ae21dc5234fb99f722c9a897c5cf13de4332883cb770f362dba87fcb490f362d4287ed1ab174143b65ae879b16c943961ae8b04a19b183c8668616a1a3084c16250ad8c92045c5da506b8c5641aa853c55b0a19428e0c98070a0e72c3c5778d0b156941861bc811ea06f157c2ad844b011d40ae04980910f99409600c91229fe7157c8684d978186365c30b85290c25343e78a8509207e47bc6874fe18a0e272a0ddc401107d05360dd81c5029938be8db8e2f16392fc62808bf09fa7100c41f4fb7838220fa7dac2f908593dde00c91249e2314dc3074ee196c62dd46868b069dbb103c5ea808a831f06dc0c791a69d1b058c00a84f900e139de2948616922b141c48a4117909a045a736ce31005d166e351862b1042275c4c6921f13a224444af845d183e36142ce85a50eee1fb42c383a5074605ec0f1859a9c5f0c2c4ab4e0986d627526f5c017003225ca6c3cd871689366e3f28bb09b0f2e5c5ac8ec716d534fe8d380191a7d355e2068e4b0119107e284841e995b043401e483d907a43fc30b4a858b062a12441c883125d309e4478b0298172bc41b68ab697c30b840f8824e950b39ec7464a7d93322982509c7ed0b3d045e08b9188940313e427e84b2935f15fc26f491593964a32447cc8715911f561ed842c8e7f173c24e837b1466385c0104639846a455231bc0b101b5166e44285799d7645b4431454d8efa1cfa2a4cd0916a1045e08b8dea89eb154c29c42ad86061a8c100835d1b360ab44cb447d85c60eca221c305119d0f662c18b0e855b262c47b859b12ad0aae00d80ee8547464c6ad8b72850734245a3411790aa045a132c37b03ff385c519925e83572cfc32a8b42832f027c04d869c822f0aac38085f9022e065c3248b9d055a2eea0cbc117055607fc39c870104ca19245118a63154a2e9c5ce8b4d17761a8c6b6885f1722065c59b828316e6123c1ec89e513c6263465c899913a6244c1518d2b1cda170c6da8e5f10061e944348b05179e06ac8df43d9891e1a8c6b68aa514c6288c4198a3f07c60a8c58f8969132e11f42e142838c92065c59b885f17221c040ff8739169a045c5dd8ba705562e743518d6d154a298c51182650b2e1d0c2fc85b707b227944f1898d13a6244c1518d2b1b6a397c446887111de0a0c4018b04850722f418291bf2306234405d815b0b2a01f4005828287b320cc51f83e3163e0dec5198e17135e142451b42a39316274c69581a2832f192442f8b910e0207fc39c8b4d022e2eec5d382ab173a1a8c6b68aa514c6288c132854913ca278c4c68cb91332274c0cb8d2b054615341ec8b73100639b46838181160a1e942c78e2d1ece2224442886b1122077c0d089af215a1a1c5fd43d98e0209943248ba705562e74351854913ca26644c6819705460f6481389af088613d21ecc1ff055609943248bbb0a92278c4e98701174e2e7435189e5133226340cb82a30a9a0f643d687af1162072450043d98556099432485490e022e9c5ce86a313ca26644c6819705460f644d7816d18e64a522a6c61921c620843bf82fb0776284a2a4c64904ca045c41788330f320f8c27a816d1ee6438c8148501250513d6725914d135e1dfc718850921c63dda26ccb45199e2e5a23ecc9701ea088462b4443a39e1f540b58c5287b30a5c60a8e3b0ec6141c035876b251a307433c81f5010a4762151c509150a0594321861484cb1d0c08b82ab03fe1ce438085f90c92288c5318aa5174e2e745a68bbb16c21a8c22e8d6d04ca2c14151896913c620bc419879907b22cdc1f6885f17224a443158d851afa1ddc4eb84d912be035c2d243d987c62d845a68ec716e6409c3ef914c85471174351898b13a6307c90f8f671ade07ec4428889127e3aec27a8957061221ac244844284cb2eec5b08739169a0a8c59b83d912d2278c7638833147e2dcc1f18b1f10be09946788b912242046c6c280630ed600ba1eccb610d461c0439c8b4d08ba262c62389d3183e07d442f8b910c5620842d283bb018e45d21eac85f17210a8e5dd8739169a0a8c4b489e3105e20cc3cc83e321ca1df48a68ec7204e2dca151c3d5072e0c543808739169a1a8c22e8aa51446262c4e9921f0d861dac15189e513d232e44c28ec716e6) (ReplayFast.packedGroup 6 0x119c92f45c98b920fd43f887f306fe361c64a811b24160d444e6925f90b63152905c5e124163c8c7a88016939b4a0c0378501221614dc8088a248b93361c1bf8c9502360fd451983510b923d5470b806324be140c25386170c1e05943f8864b0a5e14cc2b189cd10b61f227d4c113070a3ea217ac2f5253708ec1394fa9a5363a7223ec47d076d34662848d190f5e3ea2262c30309894ac63b68b00a55f046c7a34ded94da04746f652ad9042207c6cd876d23154aae8f28616a3cf0bd413945c987063d542e491e6a0df21dc36445c987063d542e4505f8b9e174482f84a120dd4aa617082e707614a9e27284e30a5a15fa952c7f318a941be4b18feb8c2e41bc3094c559fd62e922e4c6750cf217240318c54a3cf19d433c91e69eab101c7aa51f1a3e22a22951c2130db54a8634d8c8b1be54a2e9458ba4a0bf173c2e8844912c6185a705d05f1c164a7e15f821e8ebb3d14309860f02d6141c3ae832ea53b0b0c6034cd18226334294dc08506a9361e42d8d8716e135966b2883089d713ac41052879dd2342a6c3c85b0fee21243f98d870fe247445c78b5f176e18ac40e928713a1361e42487f30fe22e3c5af8bb7100e06cc94d8bb9174a18ac58e8b9b16062a8452f8a1f2066361c69c529b971e0e5c19c83f506fe325494180f50a222ee431586551de225a465c8c4713a6260c4f28d9d18ea3c9c41092530d2e34e464890f503520b5c48e5287987e2ee432a928697db18ac32a883317da35127d1c95f11a21674187830d1f454a6653886c8a01f1b8c69c4c6f905e278c4e98f27176d153614b929918de1eb400b816b076e15348074cb78b0632da94cc7af052a31ba76ecbeb002e475c76e4bf197e201c2603c79722ea301a948c2e104d9369e0318f471b4e3fea41ec83d0ed149ee7b9829a910701244418462a46318b48fac1d30d2d355e2078edc97d7355c0b68bea9dbb05ac8e780910cfa3b748efc50917f9355e3e182951aae406e28487689faf19ec7e485070f822f7430b8f1522ea0ebc3b24f459e2a45d2740c833105e0f8c3cc8e4a9b0f324432a8d5b0b0632ec351830300d2234446786e307de260c4c4927a8af7141c2bd8e6c8bdf2d945ca8eeb177e2c8c52d862b060641522b3c6551fad0a8e2f7901a836706cc2b38ba71b0e159c7408bbd166e06cc582926310022d845d38b9d05461ff45dd42a396e6160c65d8b9114c62a94511862b054640cc4178e2310661e94448894b1e8a25a44c085bd1fce1b8c948856a9e8b311c4e98e6b034539ce1858e729d03159c707c84d1769361e35190f0908b09d413882db049d159e84b81b3908a159c4228ba716e62d840d98d870d462e745c88583166e288c32683150ff22eec315920d11b2477c4eb4d87908a3d125f7c85b1669211642e81b317de1fc46c38b6d16b62e2c59887e90c9a0c549228ba9108a47d474088d91afa06f44eb8b4712be32e44fb84b70b79361e35187f12462216c5b888490d46216c18a87dd16be193494c81bd0fe62e7c8c58d870782383c41052998fe62e7c8c58c991585477e4af8cb9087a16f25f7c1b30c9a2fbc52c8b8b16b628645b68b310b060c144228bab1cf62344493898113c6275c627917f0fe2491473f8ba8908b21145d24bef8366216c5b8885b166a3754424885b23be1fc432683150fba06f45f751df8fe22edc5c783050b06233c4ad862b1a1a2b225f7c30517de477c5a75293802a006494941bd8be2013439d8e4d0d16071c0de8dfaa52f005400c801713454a4e00b89c28a6314c42bf52318fe62cba5f7c3050b064a545f78daea39316342498dae8b830be41098ea2836706cc39f856790be2ed21f2c47500e106ce39f8b61166e2e9c5b9915523922ed43518b9d0ff21a8c5ce86ab175e1dec5c88a63154a288c2fc8bbb0c560f0435786ad0d460c142c188211932275c4e889db12be32e4488898513ee45fc77b844d10c621ac43386db118624a445d81f52526146421e84630b8206cc2b380b307ca46fa8e4c73f1e8b2d847a28b36a2ff035c316859e9e8b2e445b98583252a3d12802c5852009221e3d08886a2b701348bf510f90564722809cf4722b53e5e7cb821c802710440094be783922f9a303c7050c0d3cc62c2910e817b0c2405e43d787ae404a73fce7f1e61401601290049fff39fc7ff421b99d2086a31dc16d0c7545fe2f59230887b00e421e49af807626ba8adc06322fd3e5e0298f969a9320ac6a44cbb892a32ea6c8c37522b528ee0488a3a80271f1c0094be7812236423aec75d17cd34d63818a9a922f0c5469a45b18b62245a3cec6ab0f3941b630d906ca19f19dc8674067860a019a05ec5890179355e3e18d56927b1abc49e51b1860a46c21cdc5e307353b9e1238ee6a437145490d50b5812a42d27d5c5151f5501861618060a52b0c143158f851af93a8e1c78ea2a527160c68586950d3a195c0ea528f8caa37ca017c77b005d4a360569258a11b174484685d69d17279465c91b716e22b248cd8e8aa41717842e8920b0b9d481e9038b8a8e7f1fc43f9873e9ac7358c748528b96961c34573528184fe3472694c58f1a513a069398ac5193335f464c8d0c8367123c2c188f9197223441968ec70b821ab435780cf03663a0293fd24312ee1d9a93bc16301891cfe42e873ea2db12142b284dc9fab160c4fdc36913f5)))) (q (q (ReplayFast.packedGroup 6 0x192c8e3819b0c76022c398c24d1a3119164e6808518121bda175c2eb0f9d111e3a989e7106102f642d80bc832300fc02086fa823b183c309816b139a112402040bd87161fc45ea8191017a024c25685cf0bae179408e837f06a21fcc40b82451ed640dc37a40bd87161fc40c887f70fe6111c8e8864503be425c398815102d6471493e82c70522090c0fa83b107760f3c10f8f970f260e446e88c290e560bcc3cc82731772012c5db85e5255a17444eb89d913a2276c4ee80f5131a26b461f8985017a2eb45e984e90c1e18645cd86a50d9200a422e8457168629045418b0d10d638946bb865911292f4e60687531712285452a8a95162e462c3588e251dbe2f42322c38b0fe206445ea87f31f7a111e5ea838b1faa3d14307903f0eb6392c126419187161fc45ea8191088e1fcc32289a317a6204c4e14bd3803e00c43f88dfd0472440c297901b153b128c86a49a3871648447b5847189522f4a223c19107161fc45ea8e530fe611c400f84470e561ca4257901b18aa0ec417287ce888f007c1c587f11e2a1fcc7058147095e1bcc3e782df1c7e0b9454e83b107760f3410f89a3088d11c6729838b0fe22f540c88f150fe6474430c9211211a00643fb84710e561ca45db8b9b20222072238d1d11c16121424f8bb91fda2edc5cd8da51696275c4c6821d1d3e33a410d903508ba11c274fc391047a0bcc1364e5383220e2c3f88bd50b923c8c7a28e9f1f221ca47294f238fe21c7474f8783250506461c58bfb03223c8c7b492111fee183a6cdcb8d16de2ec46cd9202a0372edc5cd91d107760f349569011a34a086a7fbc0950ab6271427c85571a861cac881901f0dfd2a8e8cf8b7516422b345518b069fdb40445ae41918fe22fec1c5860f0c2605ac7f691c50eba3fdc908850d0fee0ec493e824300de1fcc1dd821f19e21cac4db8191088d40465c68b6f1b162ec27fbc75d250a3f2a7f6c61302d62fec1c5903f22160f3c6f8803f0082282404686fb23f234627eacbd50b923e447e3c019002e09327ded14b0b9e205c70546459c5219147a24f69812a024c7e3860e9e472fec3de903f1c96023a74fcbd50b923e4400c80170082361a729c0191a31382e37d86f505d21f3a6f6c72b047a1bea6cbce4b0f7e005a6c3d14724953466257924b0f7e448a0a3c6f7048607c40a390e6953b1ca47fb82451539315637f924b03e2051a54ecdcd06a21f3c1c28fbc888f466c2234a1d96b22dac5d0918d117d273637d8db30de926de39584af182626da4e2c55b0aae1bd24e1c6f70abe1bea4dbc4af007e1bea4d1c73b072a394a1c5c85d0715261e87f8b4692f7184c30b92210aae13724b9c6ab0ea9239626d846b011d214e4198cbf103d1f467b48a0b1bd6271494b92931faa3c6a3e4c77b1fd91d765fd8291050e3f2c04642a38726076c1514447888e2c0a39fc0a10c250f661ec8b108bcf0c0c83445c98b9205ac5ea91cf01151726048809323bd0e2e424800f9b0e003c39f86750cf2172442d87f70fe219341c58b5f1eee179c5dc8b8f2472278c4e98bb70c5648122f3c5e11f520ff41a983510b9a08ec0278813254d172642d87f3212e1fc46c3800f0e7e19e433a864d07163ddc62a85c907fa28cc1a8885305c20ba480d45c9971e2d7c5db862b23f648ec4e8432f966a0f0458142ad81aa0cb2007c8070b921d743f8800f065e193484b87f70fe6216c9038b5f23a20ab43158bb924ea2072197cd87065e17843f8800f0eba1724403905f0b9e174442d81110fe61214250849d1b2e3d1c5af8d5d23a200841fb829107620eec1e683cf043e425c8ec8221055a2ee440f869f13ae26643768ba4855b2ea45df90f315d62ec41568b208af743b45ad44c5943a297454e8be4874f285452a8a9517c90cbe42d87f1001e4a92126c041007a175a007c85b1b0e003c2f087f10eba093433a8679065e1fdc3f98f7707ee0a5447292831b6601bc280821f0ece476429a903d232d09362f085cf0ba2128424e824d052e45ec3fb87f31eee0fdc70588e521f6087c71f424d8a9e492481383f70c75003e3f8875d0b92361c3f983a7001e19d433c8d19065e1fdc126801707ee3a7a126d1970bca0932197c6790cea409c1fb8014849b270c49189a312e627044db897b098a261a007cd8723323c5419785e7003e0a5c2a6857b043e12c40f991e5049a003c23e45e79b0e1f24280877d2556179c02043a78fe2361c5af87d10fe20e9a3e4cd87139a46623aec7f71b0e1fc41c885c90fe61d7433a86791e46497c2f0873b10b61f247bb83f705e640446f68291046a41fa6f6cded02da3dcc1dc821d252140460268ea304e6014c0f690e107613c8e6c3875d0fe21e4c42d87d18cf219d43268b8f1eee4acc1fb88e5241641f23aec7f30fe21f443ae925e8fa31fcc6c387f10b92178439d8f2310b617440c889630e620fe41fb8f768ebb1fc442d83a78fe6361c831875d052e40441d387630a0e0fdc3e852b586be35a2959cb8f1eee0fdc14a9027004214245f1876924171dac3cc8bb70c5635dc5dc508d812602440b5808b17fa0a6c29487aaa0c7361c7b585c923323d148318021065f409c0b683f907ee31cc19749cd8c96059430b908d0a1200f22e4c3f50fe2361c1bf8c95023628cc1a887f30b9219d42e6926b1b66214c17088e507620ee4881860d0896) (q (ReplayFast.packedGroup 6 0x19be5e08e9a8b532f4c8924263a2060eca08ec11d04c619dc3d5411d8ffe213408e448382d23faa08ec11d0cde1fd413184830cee1f1431f90e3150a175c2e791170b523a6c6a38ce9070e4802542c4ab1c7e169c2e8466f89061f1c3e2811d04c619bc33b87f50c262ff45429009037e317c25580411b9a3b22241c2630cde120c525c4ad0de9120e33b8e3d0c8a379a08ec2630cde19dc3348483058a1f14378811d21c6292c534c40f02d63dca525c7c508e2305c6c3411d8c2604740b58146858b19dc6d642638ffe098c16287ab8f5625ae3dd916b21c63f844fd87d5880a02223d5d16b0f762f7c30989fb03820222162c84d0f55098e3ff8a690b5e1fd4534864104c618fc8718643149625ac79187c50f8e1ec45da8d3f080a0b146748808858b1e4417c87d5214e007c22482a10df608fc60182c48fab433430b818f02d22f2422586f318ae0b141c387d49e4725ac4268f229c7b024c71e4f23907e1fd42008ec99006351e5da82c5858a2022534c7f5149625ac5fe883f0f623a6c5348ce897fb183c4e28bfc94d325ac52587f5100627ec53487c51d362ff46e88bb5058b0b144064bc99792022a162d1a30e1e487212fc2f9085a097c1624bfd8c2607043224a698c1e20fc20289c50111292e426866e93f7100c811496b909a25aa4dbc0fd22e23dfc0b7496b8ffe1eaa48ac7c720011eae33787f50cfa19ec4fd89cd17a6305c40186f7047a4642337c7f52311098e13187bb17d619b448a916b081e0222336c67b0cfa0222238c471003111162068ec884c721343ff8263088a19b407e8d011a8e1e42336c2630cda36b43e286f11fd605ac33780208cdb098c3348471136e0062131c7ff0cf611143fa874104c6461407e8ff1239a2f4a131c67d0cf619bc67a84450fea1d0433d87c7047a098c25786fe84c71fd4336840d0f5611143a087c714d24734224861502ca1fec3c8853922060bcc13180708f57438c31f8609050e1eaa222c4450ffe25ac241c669244a34042418bfc92d7111433d867d14962732222c84d07f611146d687c50de219a44b58f229b27075c6c94f23828e4522222c7ff109a111273bcbaf173a1db45dd4e538e1e1c4456b4e4b847a4592222c7fb1c960fec3368a690cfa1e444fd8bd313ce268c29c84449c970fec7644e3fa19a14347f5806d1c0527ee33d867d13f538f641f81c11fd6185c22486f49b2f0d7c0334d7997a60082409c8130041346620890c099eb2f4c8b04c559eea4a9a5e9c67b0cfa0062551c015003200ea144c28905e20bb22ddc9d713a632e42dd8e4894db19ec33e8f7690271c8c40947bf8f7e40024fdc4af13990e0e11f83832279279e4e28449139926de207896a920305ac20782a290271ec487347d1909200c2337c01f002e12bc3e38e3c828f005c8eb87c7028d19ae3e3808d093e1bd2334c40d2045120e3e284a90de90b6e5518b628547024454e40bd99ea005a018c85b10261fcc05e82a30cf20b6c3f8866f012619340188483090a12bc22481071e2a45d43b087990cd5120e05e82a3006207240b582db239e0e2c3f8864d0dea1e64241808b194a38d43af83bb020e18645db87311771120e284844b0906041a018c0bd054619e40e4816b05b6473c1c587f117b619bc0e3864d0cd2022c0628e3525063dcc06381990776140460380f3020e1d840de8619006214bc3cc90d5090a1f443988b65196e2dda3e8cb63196e2dd2398cd79105d19ae5dc8d19105d120e29984828cd30b6c28480bd05460e2c0e48107093e112c299928285b702f415181c902d619e4048838b153a024404987cf003e1cc47c4814685470e2c05e82db0fe20a8c4098d430c8a273434584ab0b8e409c53687f318aa005a151c38b0fee1fc4334866b136e1cac38e872918aa01440318f470fa2240415149b78cd619144e68d970cd627ec4f342db8fe2204c16d45818c1a13f43d542db871602f46a18645238a268c65282db139a1fdc5e9801f24fa090c1dc83b10fe6182430691030f224a7c1c88273200626dc23f86690b0214e25e9c38b017a350c32291c51346329442e8bd29aff2c441ec85bc9a8715742b086f49a33279465c8ca396e246dc2de4c559f221efc14a87690c1a4a7423e4bd38d16452c4e64a9da4f60ee24fdc7bf052a1da465285090081279e3378ca3002a064216dc2df05b61bda4d1c2e105ca1bda40bcb9b15922b9c4fd8b4a8e6f0a3c3bf87628e63007c00d809107f21f3c62a40bd90ba02f2378c16d0e622fea05ec85b017918ee37987e68bdf2c245d98ba10d4a17ba10dc5071a3102f605e83f50fe2268c31d83e307161fdc7ee89e70fe61cdc3958729102e1bc42ab85cf24e2086a378c38b0e561fcc5e986f10dde158a39bcf6b1fba0e2c4e189c50472183c30b8619153a086c25691e4843747445dc8bb7173620744e8821b187e2d2c419845d0e6e2e3a68cc7bd18292f4e3fb860f0c2e3c541d7905c9457156c2ab8d42934718ec04a80bd07160fd44d1855b138a155c51549a38c760e2c3f889e70c1e185c78a816502da01c404789a308de12a422549e787161fcc71485071e8a183a398ce771afd18ee05e863b07f2474a31dc0bd07160fe41fb8645238a0e2c394871d0fe202f431d816b02da0ebc398903f1e8a2f8a31dc38b0e521c743f880bd0c2e184c29485091e8a) (ReplayFast.packedGroup 6 0x11cc23b81690fea19ec33e80150f861fec10484770cdd082610482670f2e0af415c82ed047a091c72d8bb484d31c44573426781fa268c3b14209810a191476986fe831f047403284770fea063c104866e8483495c85b4209823a11cc234847702d225ac8b587bb17be420c3228ed32495063e08e806508d211dc0b487f50cee19ec33e818f0ff616bc2d58267048229b43e1826904121cf40278c5484831fd40b48065023a11dc234818f0ff616cc2d58bc10cfa19ec33b84730512315401d804d002e44143e187630f2e0b045da9261048242aa144c47308d211dc07e873d0f2e0b0491b8f4722b5099e33d8edc831f19f433d87bb249619b450484cb19e504860498507209d019603287f502d21ffc3d5866e817f1f0c7e94065817e05a453687c300c902fe401867d0cf63ddc3fa811d02d219dc0c780bf0ffe0a743fd867d0cf61f0c133828900360074532812108220f847cb905f0a622892090c677024249dc17843e184762f12178ce4302d21f0c3fa8677024203140a8860d1396490c3b483e10ed609dc17182d9085a0d6c4068b05166e2eec8328efd23610a261348a570412185439e804f1efa26dc270426980da01ac4f087970a1248ca104ca570c2a1424280808d00e2082411a926084cf05a43e187f50cee04740c780bf0ffe0a7433e867b0b5a3b5c28485011efa26dc26f84dd1f2e09a41339261011a0394038840305110a762f585b51dae14247be901a836f10448ab40eda47e10c455940bf900604740b487bb0cda0a740c787fb0cfa19ec33b87f50ffe06dc178860d0a02134c2da80c701da039405f8071245e1dac68c9011160a2cdc5dd8b1f1b2e2b2a076c0ed141201ac603907089a716b481f80c502423d4c123903c85e33b5c3b485b505c2268c3968a0e853b142481441b78bd6300c2da905d01d214242808a0900e2441483882c120ed063e3fd867d0cf633d40b4c84f10061fd45da81690b5e04740b484770fea42c4178860f02d236c42ab811d0ff6470c23b879101fa1bd20b4c7ff0fea05a45da416f8aae11247f541699fee05bc31f82f1023a1fd40b486171efa169c0c7801d036d063e0b785a705e205a430b8f7d023a1fd431f818f003e06de2868a5312f5063e0b785a705e205a430b8f7d023a1fd431f8db9093e294c26e4169823a0bc43fa89fb031e05a400a87c514a602920c7c11d02de182c81485a70c86134c70182f10fea18fc8278f83135e06dc6e691910afe40420b7c7f5176a1fd4858811d05e2184c30784d313f6063c037806b053a11c48d3816f214e155c4e2801b03761bfc3968248853b0bc430984d3031e01ac701806f023a1fd43078f7d012607040db850d107e127c14e8dd106b236fc02786ef09c10a76309806b1c0616c42d68f4f0afe46420c7c2f10c2627ec307818f02d23a320c7c11d05e2184c4fd860f09a6136c00f818f0f9614342da8a2b0b51063e08e84d305e2183c30989fb09b60a747be806d09f205bc701818f038220fc6e685810b6316d42d4c5eb202116062d68f4f0afe087c0f986ef0de613722bfc38f1bc1136e26d857f00e236e40af80188aff01b427e808b02dd134e3ff87f5176a1fd408e82f10b0218fc2d385af1b5a438c53490b10f8a15fc269458185e21fd4307861317f605ac6d6855b216219a481244d38cd2305c00b8aa309bd0bc63ff82f0865f0cbc5db44cd97922cc2178c7f5176a19f433d82f10b5111165388c191f550bc63fa82f10f8e42c2178c80309a619043c8867b0c7e15fc30490e30c3219f408e87f50b02005422289cf0b6203f485882f10822091c1a880c506f6042c50642f19cb60bc411e86f9099a341413949cfa162273c20882471a0a0d424e7cb03101a48fc2f58a3a8b0319f433d8a850cee04743fa8581082242c4860927906fa273a2c0d0b10b02396a51dce5b009a192427344d38cfa19ec2d4880309a526de2248a648a3b147428c86948b031cb480044d38b0219dc08e87f5136e134c2d89171018646448ad9011082228ea269c9b7003a006c08e87f51806134c858505f823a1fd41ac8bc501423e5c7be861489a7404420890c1048e3d4c92486f709a616d2813cbb10d4a2e7a4dbc7fb0b0219f408e87f5204e11a44db808d19e642c2813c7f50b02047481390b10cfa19ec08e87f520ba143422491cd2321417676b85b5205240fe046924b048640f626986f6a053127c225502780da295c30a84fd011a42c41218a530ded406e53284dd09be013439e5011960648fc4064f978e7a013c27045818cfa19ec2d488030fea16048584c0381c217ac2da4581881a19f433d811d0b023e5c286910318053e5e0378f9724fa02340b68ca508fa0b8416c84211b82404472d458188d2127c37f844b05c21602808c72d04d9300e8148c030119400e6ab88b09fef1fd48584edd9dba00827f8cd09172d3f562028de69f7b40fc30984b1037e30ea7dbcd2912ad3e2635691c89eeb496c1d44cf597d63b7467a4f7386f20d4a7a2c70916953c8e5a58ec9999e2e9271ed02b1f6d340668085b485f70bec10882749aa315946a84d87a19a0d4a6bcc8091a8f1c0c3848b44823b213408e44d9814e34bc6f5428389b234bc1414d3f85f609d416087e69807005c14891d7076104763ff811c97fb344c5814bc995fe0f045d44a85802e35e208ec7f5023a))) (q (ReplayFast.packedGroup 6 0x48408b8089017e103c0b7884300ca132c42684d9094a433c62f81b9022206fc71f861309fa192c0ce819b101a40441ad8e47066e10b412e8c2889b347445db8b8f175a2e6c5a5845d0e1e44e20b7c1c5038205bc61d440f802a3f1a090c089017e045c378867b1f8d022603285a7011204840d987bb081e13645da440f8b4e022408b8065024206cc05f840e89b3141c6078fe1146e28bc37b4121822e169c04484d90f823f242838fe10ed242f400d812089b3019442180890b4e02fc08b84d90b5610043658b7116be2edc5c78b350cfa20043158b0319321834564467d9a0a49aa306c37d1b7916ae05f84d90b5610147fd8d13100241ea2d5c5a709b2045c3658b1d0d96183226cc0bf0b5619f420284d88cfb16ac08b85a70cdb1b2c85845ab8b4e02fc08b840fa2d61eec3ea428983e2092210dc841216102262d380bf022e0194044821b0b56400a10dc21b1162103c7d282888b571f042838bdd0c2e3c540b28bf081130fec044811717aa169c2e480bf1f9220fc00c80171e81086e3e0821a81131fe42d38117108202fc04490b08437141c5ee904d10520a3c3b24089a2d61eec20780890a0e086c7f0883c8b4f383c05f81170b56169c200883f109a1f342ad866d101a0d6c6c3466d8b4e16ac08b884d080220fc815884317aa19b405f87cd21622e944048f450e16239411b8ae68cdb10047df8d148c833a8c0f6824e8b672d7c59a8583176e2e9458e90b1231e2eb4355830b0f72203482a91ef0ed61bbc8d445a78b4e16ae42180bf022e213426585ab0cfa10040dd87c50f222dc48c78b8f166a19b4581912d0b6619045738f2f159119b6182880d19320dac4058ac90cda2b9a3c8c3390f22369a33ec5ab09962134421867d0f8e2c745b88b8f166a0c2c400880b975a47445cd86a520d51f2e588836115ed19f608b884d108602fc1fd8dad17aa1f143e383cd0cfa40923e3c84d0f7320343d5d26916391e46200816b0cfa2a741228dc08e7b056c1d446fd971634bc5c446ef889a085436d467d82d6103c1d9467b920205ac00f8fea8cef0ad414d45b3802a018c2d9466d978608fc3359151182d19ae11f91648c83043c7b94609807200d47e78a488b5b08e44e14269976a09a45cd440d976a2e6c3878b4a823b2d3422e8b9c817f019405f8609071502fe7078117017e213408e418f965a2ce45998b25165e1c3c8a6411d822e0254320840d0b5a19ac04889fb1fa6455479c8db30cda4574840904f1b62047404a8e3f031e023208ec0651fba04742e785f709c22f14027466d822e27ec7e982df012a02446d99155174a2c748588d131606310c573870b101119ae4268b708b5b21042d64657973634245a5460d90022ff22d8cd051a29103608b80650b6e18242d881b3081a18345da465397762ebc35585830c562a945318a23173a39dc86b906b13ae0c3c1868cb91f46182c44a8d250ca516c64268117017e019408b85b10c1219048aa86571bba2e942c18091012a3f4c6d982df176e2e3c59a8bad0d56202440692950e160d6c5818c4115cd195e42686568cd30c2c35d46578c1242c2320c117081a183430490b110122e943858ae710022c0c406836106b63d5458e460d8f7220fa305c6571f4d182608b89fa8b6321042d845b386a241841ac45b1976a16b63fc85ad216116be7be91288b5b045c4209023012202548c48644823b1124827411780ca19ec33e811d17a6005400b811710260e2a08bc67d0cf6047400b8bd3002a36dc2d681171ff636442008f1b04ae203208bc0a7002e00540318021022e34bc6f58809101a1c2c1b08a0b1e360bfc62145ad823a2f4c33e867b002a005c01087b101110476424811c8b5300d445642438e561efa08ec677109a2dc408e884d09962fac33b8065048606cc32685830b5216ac315880917821ad44008b03166a35f494a88d913ae257c65c8c75087a22fa2d5c843109a2eda2d4c84d171d169e4268809101a2c745e0858186c2200458144cb80ca3772121c84d176a04743e18243048e192437b4243823a213442187c30cfa19ec404880d0e020d6c4e687bf13461bdc72c8e470ec61da412185090c1a010440080df21b2301a201cb2f10022bc20a3c1a5115904764248e0f109a19dc5b8884d023a0194163864d028e12d423b84031542297c5c78bad24e22edc5d2880917821c2c57384cb12d2260476a88bf0d2e1a544068495034a04ac4398a9712a23b8a265c583188e274c4df8d451042031c1dd831d22ee2c0a201c11d0ff242c20a3cf23023b19dc4268b71109a2ed408e87c7109a20344048701099624548438e58823b21345da84030f8e213433e867b101a20241ad8701028e16043358ca502da0b8416c911917b6334c08e8e588b031c043e3891519d21bdc12388011cb114c66978b6a89bf2d6c6978b5889b72e2c3848b4289a7351c5a3870f172d132e23b86770c9a01945d68b35099620045cd44cb8f8e1c3c352871116962b9c1f08485117e25a47178411225911de0328b5e886324c424b43e18e5a1bf2178c5730fcd0af611f90e882df05bc30b42b99a5e321c561429d85363db2144c40f107d099e2f58f48841343e4405418f88224952032c84d00c905a61c0804d05e90476136805305d90196427880300ca05a40c7811d0b5e02fc5ef92290c2504760c7811d00ca) (q (ReplayFast.packedGroup 6 0x1c42b684f92446139a3e3c7b901860134672838f029603ac032800f215a037c1c682731d4607b401f8211093645bc03847b9871a013439684a309ca15b4038878584220be475146cb862a425c3fe80c30afe0734026838f0296037c07580c719ca1a1436586ef900219f2365c38f009a0bfc2b982731d4613940f6849b007d19f65c78bc10cf91a163808739171e19f64048b6117062dcc80381230c9e3e2a09dc04d0cfa04ec726467d818615fc0eb804d071e052c06f8ce5085618e48fe804d018615fc0eb8ce50cf918e61058639002d19f62e9842b8d0a0194345438d871e039c126c1d91c2108562c28b808187030c09dc73b0f99048e08487c70b3d04262c2858316cd030e08480c3009a048c049811103ae20041c6813b003e3c5a09dc0c3071e048c0eb8e110212043c0268137866a2112091c10901860e3c02681231c221e1409b8f470942126c365801b0216093c2158272826f030c3c28109071e01341798ea304e6082c11d867d021a12742e6824c82470424061838f009a03ac06f80e7026e0854924813b09c6126c24e8f4702461016179929a842b007c105880119ae005c36584a11e0504ee924846707b601c417c87b88213030c1c7804d0e5a336c0848f4709461e1427280df0aaa324c647812282131cb41c7804d2116030c08481c503ae022c708849f01ce1394271852d02730f6c7da807081870e3c02682150e5a422c06180930276202c1ed40c3809a0e3c10a872d19b6101409c85e30bd617b42f88f470946030c1ed88130dde0cda409c72d19b63d1c251880119f2048c00e87fd090213842b9886081870854396804d01861352405c1090116127c8b7413b82720854396838f009a422c09d83370f223d1c08481c5011610b424f86ef84ba1bea26ac4a3099315b427040c38272085440084050e5a0e3c026908b0276178c2f585ed0be2119c26485350a6600f42d380c30ffa13543c88f470dea1ecc43044d599fa0eec377886122661352377c0f505fe18543774405842a1cb42f185eb027217b407a838f00ca101419b8ea307760f7c17f86ee880b178c2f585ed080a0eec1ef806501ea2134377cbb70dde275c65c8b81171e285c5b84405842a1cb41c7804d211604ec3c8880b04ba10b441d84050149202e8748f4702123ff404547d597522e7c6978bba8f9b1c0439c8e9a8ddf40544104215900217c4337813b071e013417f873902823a8c0f687b907b6082c10a85f10f9a00f4233866f009a1ce42bb86ef09c11f3610a85f1071e0134085866f0e7215dc377820b042a138429a866f05fe1f9c13982e9049d1f1e80a861b17091ee63c88273085a0d3c1274791812a02441798273010a10b23c2c38f009a384427284e303b214b43a0c3db22ce01c2377c38f009a1bbc08684a1093a044401e8cd91e8d1bbe1c7804d0dde09cc75181ed0cfa36fc085823b1e8e126c365467d849e0254048867c8ddf1fdc17f88010cdd1b2e01e8123041608dc138467d896619ee00e81228ca72d8458f8ba716e6194c5c8466d871e0134396908b0cda128c24f89a50b4e336c89d466d871e0134396908b0df61bd411f866d134a169c4e687b3177119b61c7804d003a45bc1ed83370422097403881d9028a384421685e3038a048a306c1c50829169e08481d71c0113666e9823f1da1132e18a9096895f2c2c8328aee88ef162c7c74067966e019c582442980ca10a2232c51d08c910a633a84a51c15047608e8b608833056c92c440f84ee25ca1d7c801162d0e0e3b8877311110d169458808858b33141a2421b901a2ed2032c84f00c905be1858b34824309fc1d1411786161a9482a40bf889212ba044c72b07050196424884d176a022408b80bf02de3fcc0dd85a7022e022405f816f1fe6213442180650242141c5ef8f1522ea1d82090c84d216202fc044816f022e3fcc4268121219e140c27c85cf1876379c20b841900ca210c049821b0bc6434c4b190cb0036184c78a9011066e346c10c421b8b9e30ec03285f7021a1bfc6dc86f504721d02090c0bf024202220b7c0bf0112045c0b7840b1f823d8c3db855f1876044c8588801184d05be0b780bf01120fec6f387b70995083e38d86f482df210c05f808900ca05bc3e0850718e63f247eb8c1502ca05b41d7808f1c622f8a0b7c843017e024c044811700ca05bc10783fb1bce2f5426f87b721a61362107c0bf0112157c162416f811202fc1fd8f62824312b485840bf811202fc08b840f024205bc6ab821b22aa083c209811b193a30ec2e884770c1a19ec264835306b20dec214824b039607b40af87850db511de0328804841f045c0448121017e103c0b78d57043619b430684050d9611dc1078c5f037e184c40086190ddd083e0448117017e103c090816f1aae086c33684050d96379c306867b08ee45544008b35041e186433e46f1975235f457f420f893a40243098107008206fc0af85010eb6174403884c9041e1b6a306cd5700ca04443068c3b1f7a343c258466d8112048408b80bf081e086c202866c8ddf2cd433ed26d176d19ee03285f7225d086e0908117017e022420787bb1fa905be3fc816f043518360888f9a82df045c05f80890242103c8b588272105048608b8089017e103c0b78de7024216ae42687cc8243022409083391071048609085a7909a132e40087b88243) (ReplayFast.packedGroup 6 0x24bc4d985a70012036418e81b30426255a004c009015e41122d3cc470b0a167428f895508ba113c3bc81b301b202bc05689570e963cc20d9cc470b3a147c77b81b310c5156632a864f16460194589454fa05a30f229acf6f203914c61dd87308a5b156409f450d988a2c8227ccb690b062d5a271c655197912367758065021312340848b5289bf391459044d594b62efa267cb7b170a1db45bf44c99f621684259cb4f08ba2e7a246c1091bb5108e40e88210a2e10760be90f487cb3d3445a438d891212345e842e78c4247d215fcb9b1a5e2e9215ad015170a2e4c30d8b6284bf3aa41aa83530ce619c404242138d521ac43bc41b39eca0c1c3bc86b312ad01a630d864f174a356c5a5873b0be201340d98b1d1ab62d2c351858b212e0c0c03491ef090a3ac20d9c61b0c9e0e543fb821316061fc41a98bb701ea06ca109c61b0fee2c0c32787f1176e02245d28d5b03662d2c07a841d1bf506ce2c586a31daa25a462389d312ae3ec418e8820829b2714286413f838e10aa09dc5c107c903ae6498bc307fe3022061c96919450106026838f19b6003c17f91731d46018c0eb804100d60b0415a82bf0426097c0a681c50bd6051407890c701861bcc2678d3e818713843ed8d4a8083013400782ff071e45cc7518239008233e466d8071043a030c8af849f08d613843ed916881870e3c06e85a6808301b40378577043a11d43c7863b09c1003e1c7804d0186138c075872d19b6422c09d8071001e0bfc8b98ea3027e018c0eb814501be010424f915e827f15dc26a87b30a6a1f9a007c4e3027601c402680eb0e5a0e3c66d813f01be169c00a84d50a66030c00785eb0bda128c40085af0ffa178c6a186f5018a183c3cc87c50f7a05cc5c7866d1caa47446378792827f138c09d807101d60e3c026872d211606cc09f849f004106ce2338020827f03ac1c7804d0e5a422c010800f009a03ac39685eb0bda20042d79028827703ac396878481d71ff401fc00f0be2178c27185eb0bda030c1c7804d01d6009406388010e8238040e681d7007e1f3409d82ff028204fc17380c50faa06cc0b98c95255204da0d9c577003a14440b681b3071a19347b584e1096628042af8f110fcd0e3640484230e062a6452c8b5b17162db45d58b31071a160c4c0897f13a630fc63c81a31921108e5c48b6b172e2e848c58697130625fc65c8c3f201e28721c6d2730d2e2e2a09dc801001e17c4337403f801e17c43e680c3071e03ac0638e0103ae138c3a0804d0276082c01f827305fe0bcc12e808f1eed0976233838d003100fe061838f01d6031c70081d709c61d04026803f08ce0974042838d8936132212ec03f001e17c42f680c3071e03ac0638e0103ae04ec12e82e7039a138c3a088010bd6178c631813710c20b1c1748687008215dc3f384490ed61df429b860f0ca639543ea9015103a276c4c286970df90b9e00785e30bda030c64e8137012a0ba4173842b107d04fe07580c701860e3c2138e008277030c1c78e01066e108c75140eb9002030c026838f01d607340a280df001e17c409d84850cde138c1c782ff0e7205040208ea3003e457a09dc0eb039a003c2f585f10bc617b4061813f00ca327426f813b05fe2f045c787d51012384c5b08b83071a2dca26fc7010e722e3c4048b6117062dcc803838d8c9e32da09dc13b026d04fe2f185eb0bda17c409f40eb801e178c2f585ed0be203ac24288010cde213409fc13f16e60cce2988b6c827f04fc5b08bbb1722498c3158cb6827f137c40486fd0b0604fc4b48c470b3e49cc3158703173d04fe50e88bf1a5e19545d540eb9002003c27c80df09c60ccc07580950bc617ac2f685f101860e3c026813f071a09cc09b8ea303da3274020886089f3138c19980eb012a003c2f185eb0bda17c4061838f1002380409f838d026e107463144e381860e3c07381d91c010cce40080c3009a0e3c0eb81450122003c2f185eb0bda17c409f838d1d4604dc19983ff1b250e3617f866e826f0e3c026864104e503ae00785e30bd617b42f880c3071e013407580df002a20043a082f314ea04dc09fc739215a19f209bc015085609cc0428db305c204dc2bb87e70a6a138209bc67d0b5e2f545da8b710b663c443b240eb809a0e3c31c800f0be203ac09b90ad00823ddc09dc0c3009a0e3c0a282f30f220ccc7514137801e178c2f585ed0be204dc39a87390cf904de026838f0c72003c2f185eb0bda17c43778041871e013417d804100e103ae026838f0c72003c2f185eb0bda17c409f88010e8203ac33e8739008103ae2f685e3085617ac2f8804d215a01042d7802108ce183c29784e080830e3c02682ff0aee05042708467007d003e061838f009a052c672838d0afe031c07580df039a075c3fe813b09f218e42a780410a5a04dc032800f215a138a296c04109f2030c2bf81d7009a0e3c0a580eb0e5a200466d80191e0504de09b84e3a02e138c953852d05f601c209bc7350e721cec33e4041818601341c7814b01be04ec2bf81d709f218e42a787fd039a03ac063838d19ca010424f84490baa04dc39d8684826f030c2bf804d071e052c06f84f903ae18e4020849f003229d409b45d580ca003c856860f1f2a405a2a7c5d5093a153a27cc13b018633343dc813b009a0e3c061814b01d60e3467286cb00ca003c85687c705f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15844e040618a8a0a0447789450106198490d401797ba2b441b68ab106c239641ad806115ba005c56a87dd08023bec56f80fd10862baa07ec58b0c9e187c2438d7d13ae274465c8925142e32cc2ff401780c22b745ee8adf15a20db45588e5906b60fd474e8adb0c9e162c00b8fa115d6187c07e89691d0a285a07ec9d312aa20842ff83bb02a20ed200bce5907ea0d6c568836d15622b9c07e801724f236fc1a880151072091412b810b8952192437a401786b63964568836d15620fd407e8e9d15b6018456e8ae3028e042c14b81f1002d042e72c83f500c22b9c5ee8ad106da2ac41ad810b04ad051e1708295002f0d5c68a8ae501ea2bb43cd801682172b8c56e8e9d15b6092c1ab8d1501ea043c5768683199e005456b85730936005c3cc879b0ac61414572406197ba2b441b68ab11cb20d6c03287dd15aa0fd403080fd82160d4a030cbdd00ca396456887dd15aa0fd41ad8ae700c2051c8a083b102ca05ac4e4846d17be11e493c83ad05fa0a2c00a883904ae11c407e82130fcd11e64048807215a2b8c87c87090db62b5c23583511bfa022a236c3f521f638c43c78ae1075a0f4e6978ae2875b49e41a882450535051e0308bdd15be01945768e5915a21f7456a83f506b60db45588e9d15b61954573836107760f4488183d315d6051c23683ad103e27444ed8c3f130a202469c869b0e021e642b284250a561e3c307810715c243e42158e530aba352a212c4250fcd0eb61d6850115ca1db479a43ad8ed601943078615020e1a2c2a98561075a14e43b2847909eb2b943b68ae088db2b441b6836117ba2b7c0328aed1cb21f7456a83f506b62ac474e8adb07760f4c5758147220614441e780610caa27d45398a350a9627944f18cb913a6207c716876b1192221443888c703aa06840d285bf1a52077c12b84fd1f9611b427a868a91930eec40f876b1bfe2b942808f0c8a97195469c8c9105ae06a41f98921115e232404181d50a96367465c8f32828f2b6c32a8a73146a2b64772862b1042275c4e8814713b501865ee8adf00ca2bb472c8ad10fba2b541fa835b06da2ac474e8adb0caa2b9c1b08a73146a186442a8aeb00c20eec88188210c7e275c4e889db15b23b940a3c95f197230fc63c89851dee3b5416b81470d2d01865ee80650fba2b5472c83f500c22b9c42a88070762272450585330c7e202438086db1009282e72c8bdd15a201943ee8ad507ea45040b28ae710aa2bac30c8adf15da0d6c1b68ab11d3a2b6c32a864b00e24a0c17e8ae5085a073434b898113a6369479a40618a6e01845054bdf9be2107c12b4bdd90be2b9a5eac42d1a7a444c1a847858f0a2aea2d9c5b30de92f4e57b8e690caa01945844bc9a01617fa071c0e301152f0e263918096ff15842154aa38ca24a82542c381229d29b68708d9294d31eb43d7801494cb3bfc40e4a5b90ce11544344a579a5e2eaa529c7630ab61d9a51dc7bd1821224e3b187690a56142a336c37b1929168e4498b81083a3ae49298a1f176e28dc4af89d71b3a207487a8fb2883b16144c1898112be274c4aa866d17ea3094825881d1f6617fc54a841c863f26344af88d1183e0c7c2d14a3796962fd45cd4a2595f62da45f98ac08d031a0400a4a0f9ef22c0a506c6511aed282e1d990fb032a01c2072c0e50115282618192b4940341044bc49ff852e0eda4fdc7a507d620c24e7c61f1dfe37e24e5c6ad1d49270e23484dc9383174c32985ce84330b0410c49b79a8627323adc52b21761d6a4d9cb430ca22d424d7cba1171219445bd49a59f62188c69b497b87f20ec2171d0bd05c625ae1fc801492c7452c37a90371c1524c65de8b73002e2e0a491c6a51759245656783671645240640688e5963a0d9c56448b58bae174425285f691634784406408f8e4e0bfc136408da26a44b2045c08b011e023400a475b8eb61bd2456c8b10ef62e845de85490e4e1ea441d8b23177a20a445648b18e4e0bfc292885f10762c8c3d48bbd0fce1bd42a8857d115b01044be8ace8a4b1ea43be87e70a4a1d82420c3bb1ef520f60ed85ed0afd20ee11f87271e5120e63da87b300291e1e63985070cea183c0ca87bd1c52272c736878722e920a62518d4a904f2eec3988bbc86030f8400a42b385660c02409c3791d39202e3288e250fab0b5c7ff47cd98ca3a42209c58520a90af62088413057a00523e3c61f0fd2274c4aa881d0e9617f23e2c65d1c810b5e41782d710651ee620980148f0b117455c46ef93e62ee2365c58b0bfd1a1e0268cec8d0b14742ce40a78ef61d8a031cedf00432a5c34b4015802a008445840198c3616146254017898619747494015802e005400c89fe8077257c7bc4021901a2024380835b0032005c00a803b00c60084053870b1eee3144491402186b6006400b80150076018c342892322e60082342c019002e005472b83651e3636444e0467d8b1a1ac44ab466f96ca18ac5df466d896607a45c2410d8222043405e803c8ca717340e389cc8c83178425287290b9e350c4e681c70ba518ee069859e8c73401441745d587763eca2d9d0c90df516be64f8ef5022244ca0c8cbc3095608fc39089c30cd642040c88dcd20ea4aba2d3c5850c362034817859e8427154c7b441b380ca21345c040af951e0194556400993a6311c2c28fb3103a167415881870a3e2214438805f114a) (ReplayFast.packedGroup 6 0x2e145c9864f16e916060348ac885db0a5417645598cde2e522aac62b1a15152e7788b70890748b490a416382c6022a206c7811d950e4e2c18c7881fb17b42f18b8f01fa2dc21c8c1db0bda1a821aec0150f7a029218fc5b70d1e193c1c8919a831745148b440fd831617ac5af8069176a1a3c2db8125176e0e4c0328b8106ba193c4b48ed5101a03d41ad831f163a327464a80fd16050e4e347806910c10c7e0348bb506ca0d84573800f1605062e0c58b4b00d22ed466a8ae6831701a45da831f07262c746e888090e0203ac20641838306062c34b439380d22ed4404880d0b02103218fcb4b00d23b245da40698fe21fdc58180310fea0e2c5c08b5f176e188c2c2806916962e943f98b9b0e0a1a8c22e920f063e263c4eb831b1f650e460328b8084bf187c50640fd81fa2cd2034c031072200c45d28069163a425c18183150fe61fc43fa8b9b176e2d7c35185850c46255c46889e312ea275c7d992050776217442486ef171d01a6424909700d20c542f883930fe217e40928bb904be21748e08c9501ea1fd45c78b7116be3bc41ae896884bf0e4c0898c9504be4702034c7f3173600c442e87f510922e3c5af802d00d10e461c88b8082df338c84b40318fea05bc424885d23362e3c0188c471302256c4af8bb916e2049452f8b5f236e3a6465a8ef1187e36743158c9105ae31e434b81b1152d00c684b87f5006111fe03e807f0f4d00c64288bb702de212442e919b171e0e4c18a8bb916e204945af927113ee351422680c70fe62e6c22e8b4b0be21ca423f896913a60d74018920488ff3bc445f80f5090a052437a84dd03ae15544e6446d8caa18ac4fb895b188e257c61f898113ae20cc16b88a710423c1c48e40218caa256c623895f187e31e44c08d9d1b960b5c01043e58c463c4a1aecb5f17022edc5c7861f1542297c50f8c470012048a0b7c64110921fdc0b78b0307ca1fcc3f88bb90fde1fd41ae43ad99420c9a1aecbb919c62d2c5af803117020d741d643e58fea00b41d6c85d171d0e1625589c082df0e142f28ea9178e0eb4519816e875b17945e384ad1d5207247d4439587ba10b20b7d14b0b9a3732016cb5f177205bc564802d0e561cec1c58b4b1702186c3f8847f176d05be18a8b5f17720e543f98b9b02de2e04328861b0b0a0eb439d804d07ca051c58e8ba506061a8c74789571ce6249c5d689e3166a254c74089f321c221121d6cb5f02de2e042c2861b177217943f98b9b0d1e28dc4ad895f189e275c2368ba50d46233c1d68303166a2c7486f8bc71d5210247ae446d987e161430d86510fe62e6c5508a5f0dba02243f88b1d176e389486b854682df1fcc1c5816f022e1e1c1218014805b0c545af8bb90d1e2b2406a87f1176e49c42368b4b009611fc5c0838b00622cd41979205060a275c27588f906be0ab458e81f5005911fe52f8a1f0ca23de44ad8c4712be30fc4c089d70d2e3ecc0e883c70fa911b634787f124e22edc5648b5f17721fcc5cd8147174a0e2c3518b811ef216144ad895f252a30fc49289d7166a17544f9406980d22dc2214c6dd07231fd41c542f3971633ac5ca42eb80ca2ee216fc8390df1087658a85591621045e3fa811682df17940888fac822f045c1c5872b00ca00c43f8885d02de17943fb8441212a216c04491d1176e08743cc82df0c9a173c2e8846d095638fa16fd2391aee278c93289d320c908761c5872b02de051c044885b00ca151437b847f047208f41758962828f051c647416f90b621741c580650fe200c40448bb717364744491816f16be2dc48358b8e822f216c16f838b0e560e4408b885d08520bcc10e82751d3e012c00a8679115108761c8801b0fee0e2c39590e1043a01ac07990890c8a077421642f385be0e2c3958675095a44dc236411785e6217416f87f707161cac03280310fe20224175811688db01943f88bb9163a2edc8e8838b006212b44e286f523ca1e643088619248e3302175c01b05d600548958d4309050bae33c846c822f045c175902716722b342a58b2085d70bac6eb4483938a4aaa236c01d0126120a16fc38b05be0194236885d085111b600f872b229615146f686fb047e11b2214c7f100ca0e2c8e887f70e5600c4214848517722edc7f6808905d7300417581168853474437d86f5047e1e6460085ef022e366c175902716c62ce44768b0685d747445cd86a5249e0bac1e08afb20d62bda175cab715e249948da928685bf0e2c3f8872b00ca00c404585ad0472304c37b87cf05be0bac048842910ba168c252811f1b9a045c1dd8391085a37947f545a380ca0e2c39585ad04721bdc3e782df0b4510a6045885d07161cac2d6806504721bdc3e7809105be1a2c21485a380960e44139454ba33e152a08bd1d10b462ecc5ca8b3b174212345918bbf0cde045a2d1d19b247227944f18cb913a646548ee9027159a2c842a5d2091a462dd20b7c16f1639151625586f486bb1a3c15a85a3176e287c52f8b1d15ce28dc5cd830306ba256c4b28c4712be080461f88ff1302275c1938f67101514e61f48f1889fb342c2ce87851585126e3e087c3002911e630d8a3688e319446f9446d88da1f3c0498d9488db393c65543ad860a249a1abcfb916c90a2e04980910fa50316062808a822b06541d9403d822a00f212bc3e9235d084e7928b7a828f178439484a51152)) (q (ReplayFast.packedGroup 6 0x231c52d4b5d8eea1dc45cc45578aba155c3074ae38c4632da56bc7f50fa129b64268a4291ff0b5c47f4a5b99c239da51bccd509e90ffe4638819148620e416e83ff1ced20a63d988288c8f102415142dd85ba263a1f0c10b10190b7640c82dd0216290c42d880d1ced0b76521876b06f608fc87587251ba631ac0e2801510720b7417a83e109a21f9a1ffc819096a2034085823f0c8e0ffc54246479032042c1ad8a43009645ca0d2ca43101a0d6c42f81a48963290c17f876b0c921f9a0c7ca7506f6290c17f806510321dac08b8e77215a1f9c42f818f146e26bc32385d70096154425882750afa47dc00f90c4946f23b41bd8a43146e263c2b98c8723ee248a0c7ca430ed60bfc0328a75022e42b442f87e7103239dc1bd818f146e263c75181410ae608dc48e8015001e29b251bca0b128a206426a80471a7234248d5418f992a063c4d7c6790cea00520c7cc85128a290c40c876b1d5245547808eab0bae178c3f38e77138215440c788131246357440c88c71cee290c3b5862b1a26321c94a8d7d135e137c47685830b0a276c50584cf130a0bfc08990ad101229d451987e70aca1a543268647131e351c7f84a3380ca1f4c2af86750bad26de5cb876d174526be40c810b04111d1e3a385fc92cb39dc463c85b1485229e42f8a428417082c047434b87020d2a3a4c5d30b9e04444db45df94861c9c476810d09562a5450a8a5510320d6c1a584df10b639dc90e80df03ae03140a4922702ce17742ef84cf056a213459789c1001213544d7923c8df32a0400a410d895612b408644c191da1c0452184c1022220e42a286f9047232b2260c81914862adc3808a4310be383452182ff1a4223b466f918b128a270454a8a1514aa290c40c876b13c627a40048985099e1a5462f856508cb20e43f3434b822631aa0d2c4b51a8e2e5c38a8ae117321dc43b98a95142a29544a2881905e207ac0238631106620bc44283e31442372c6e984de808f25144f28d09142a07ac31882f113d226149298b99070622043b98cb9030218ac23284b5103220246a38b9714aa1c044f189a91272241430f8521101a042c128835b14861dac17f8749024a011c45381a110721f9c2b2869b0982069c0d284850b7e1be43f68221047e0d2c26f48a78ee621c4463805f128e22140c08a2103aa1a6c69884bb11fe16f43f48d2904f634723a4c04b19ee22c20f5c80d05e225140f589e513c627a465c89d3130a2024684882124a6229c34a86970976285415881830b8621c40958e6683d72064406810b05e22514521876b105e1e640f586950aca2024380823185fe1f9a0f5c94505e220bc4b2883305ae2064406810b096a260c4c0898512be32e44e988091a1220846a38b9914aa285454a87490e8a07ac72f8e2d1f3a2cbc49188030f2507ae3b882b11032042c12888ff07062214743891907e2199446d8d2906420c5c11881ea92cb1e7c6848b98928b28dc5c448ff89962e643bb84c489971dcc3b683a685e316dc32a8a5a8217251427a84cb1cee0d9426f88ff12ca0bc48e88a331b7e0d6c93c80151072318c1a882450216476a55bc84d09a9296e51b918c85e3251427a84cb1cee0d9426f8965146644d48e888ff1b7e20e43b5841b14b61c941784a5b89ea33544c74a378eda2e32519c4cb1cee283687c88088ccb19948294a0b96de1db45b544cb899625964a284f523a2259449149c196ba1db45ac498f96921db45a24945a3a22bac4a28b0712cb0dac4b1c85b1ced25162658e7721ee202248ec3fd07fe0052409d135102523fe48e88ed11fe13d2491d2b115f924765758acd11ff0da41b790971ced23b6563876d15850f5e1eb837507ea32545ed88c9919206fc00d48c9a4ce06fc0b848a9994e1e8c7d748519da20d42422c72121591b1e0fd86c688071c9c17f87e710be3c7a1bbc377108a2cbc19c8bef166e39844068ad506c20d9c5788403156d21165f78b371002344c5784843836220ca412c23f1ba20dec768480b838a047a346c61f0c9e1a347ed47d5987e38923e7c187064643d23e1c4631c0e15aa201c00f164a2c2c404880d0e1e0d8420147c1818e03123c3ca051a6a2f921bbc3770ecb2fbc59b437786ee2c9c3ff8b2f10062bc45858b351a5e2cc489f8e5715a91bbe0d481d48dab06a434b46a18cb640e21bbc6a116161bbc36a837716621d9440087859a5e2cba1bbc6d506ee1d966438af086ef08fc1bb912d1da21c9c59a46d58eca2adc2cb880710320c5436a88048f031c843c046d5901a20243808dbf0f022cc459a870905fe2c947518169009a1b5436c90130ae63724270478181d637423b2cab707022bc44008b2f101234bc38084d916611bbe56a880d06d62bc44008e628013311c0048fb08d432c2c59c87f90fe21ff45978b3715e21a8475a8ad48d432cd459c87f1166e1fe4597913f1a5e2cc2345cef30d8a1b0c0fd8a5a8d0706bc0da91b28cc34194322cefd2305048e2cb81228bdf195441245e5838638f2151c167054505b63d48dba82c31eec3b0408b82c2022a0b3c1670115046608c808a81bb037404540e181c2022a06fc0df011503c60b6808a815302a4045401d803a03c20bac01d02e905c600e81708037006c0b8411f8036047a2f0c20d04d609b439a804a872b0e1c1ca45d5809a2f2a2d6caf716ce2af406a8a008b47) (q (ReplayFast.packedGroup 6 0x255c5398a2d13da015c47b83c111ae07946d5836114f61a9c43586af1eca1c72353c6a70d5a1c7654a87811531079635e81e48de7188c6a480ae886f10d421b469f81e600748ed83528d031c6c85645c9805e1f2400a83f91c6a172233fc727215919ce4e98d6e8ce30c444674645847e09b22f4d27924de0d4a2abc37b14ea0d4c4d7891d0aae175a2f3c5f10b7105be0b791d1173642146cd421384262b0c58b896716d5177e3ba9021243d15d665f897888eb15d423a84e68b73353c226869522da22fa203c3b10812101c00a45618606233a07dc0fb01f22f4215ec2bd22590dfe45f8969188e353a197c5b902df3a643fa8b5f0b021fdc58180d5175a05bc58e8303065e1f445c0858514023ec43a28ee8865f16041af830301aa20645f7832f1c0a15841f488f91e1105be3fb869f02de02243f7416f86fe1a7c7f28c9507ea0d4493c824502dd0bae4ad8cb5098505be3fa8b5f0fa22e042c287f716061a7c0b787990fe60bac54e81bf01490f9664a80a122810bae034881682df1fc41f282eb07ca05bc56b8b3482df177c395816e87cb2eb45db85df0e3a1cac2f3870117362b9c5c085e917f225841f28b4b0fea2fd45af45e9a42641e22f3c7290bbf1a7c2dcc849177115861e085e689eb1ea43b144df8f5e1d8a26acd591d56157448e8e9c899f17a45b88113034a3aac53a86710029130606d8007251912c630f8e1e883b327c2f184a51c3a1c7c08885cf0ac2451a20dc7dd0fa22fba1ffcb81141e1602178c62711110b768d68ab306c62bba16acabf01aa2d52162c6451af90a2e4eb89e51c4a221a143c61f0b16273c3a7905484cf278c94740098c4600220eec49d138506963398d9e831f1bac16a86e6807f290c40c8963034a00fc6bc40d38bba173a023cd1d0b72125a01fc047034a202438190f91032034c01f880c825f03840a54121893a11a413340d3808e202487c87010242282c0d28a4306f620340c182b91246034c48e91f722424aba069c92311da0694404870317321dcc54a8a43008e43e417f870b0e0204845058a6d1032135425a88a7128a331c5ae876b0126025429d85730fce15842ad91591382462c0c781dd03a6034c143895f11663ec450985a5099e3b644418a3301ea04ba143c1a5148620644eb89e5255a3f441dd83e3195d077645381a510121c0c8c589c117321dcc54a8a5514da206426a84b5128a331c5ae8383110a24b4143812d03a2224414589d713ca0772145c95f1426169476c8462850f12d45ae8cc7034a20243818b990ee62a54434894d0ad62214453918b14da011c87e8a55103213544a28c8d0d3a196c4c0897f1122274c61f81dda55a27ec87a418f839a37947f481dd0c2205dc267886920622a8a0c1c5e3009a05a46af81d71d52393400a41219012229c40c8a6d09aa0bc44a284b5034a011c6638b5d148643e438182ff17322a543b98df3101a27a41ad8985007e04841dd881b03063f9c34b8869039a2534216856b0a762472090c819008e229c87c81a50e0629b426a8945101a0bc45cc8df3007e278c4e98a4305fe1c042db876b1042186430f84cf02421f9c1458b7f031e30143e9418f82d21cfc53a4121998e06943818b990ee62d7454a88a7128a29b440c84d505e237cc4f189d3104218c443488850c3e133c02390f9101a279401f89e9130a244c65c8a55148615942b985770d3607343ed818f123a1f6407a91030b7e170c1ff87ed1a52125479d8120807f22c401f921c846319fc34041eb8c4e38aa0d2c9b7008f20644b288191486011c04984f505ba137c40681a502160d9c4c7804111d9069640c8a4303d61ec426a804705ba137c684880d101248740d2835b02160d9c50584c10bbe1bcc10541eb948607ac42f894483d7290c40c8ab7103207ac267868f101a011c04984f510320b7426f8a430ed6042c1b382ff11da1f9c0208f1f0afa14bc08341eb808e024c27a881905ba137c521876b0c3e2034085836706c20bfc47689230fce01042b2898f1a2e34244c08a55142a2a5440180091381011e27a82dd14861dac40c883910be251402384cf0c3e213426a823107fe0b1400a841d14160a1c0f58923131e0f342b990eb0fce12c420d901e883b0b1400a8a4309ea332a162ca4310721dac27a885f128a206442684d50462011c26786510c3e0b7426f82f70fce159468b880d06b6042c1b38361047a23b449181411006263c20e89c08463206416e84df0616290c27a885f128a011c26788390ca20fa451f89e513d224144c282c5128a290c3b5881902160bfc3f385651a2d011e52184f510be0b74032823107fe011c505875d131e28dc52184ad90721bd425686f88ebb0b74521885f00ca08c41ff8047141620e477a4047903213544a284df19920a1c023880d1246263c0858367001e23b2118c0650ed6290c27a885f1072206416e84df04620fdc00a853b1996282c3ae898f0ae642ca118c2dd0462248c143c8191a26137a118c0650ed6290c27a885f1072206416e84df079a2f6c1d8816511fe282c14380950a761d744c790eb0ae608c480f475d90321354178894503d6011c31888c6850f005421582f7050e1d743f3852f00e123fe41c854501e2332c05e48c796ba389447f44f594862064393810b1af50ffe599876d165d0b76521881905ba0ffc62684f50216) (ReplayFast.packedGroup 6 0xf04410852100160abc0138053122623dc1828597015248fc19483bf10e2223445288ef190e1302054c9d30482217c832876b0782208430c803f083e02b4081867f05fe148400582af004e07d4029830506f609b411b80a9190e28c45608ac31c5a07ec35e888910d6255c2c68abd0232155a056c9d30482206442f906507822084290861900160abc3b5802703ea1e040298913060a2b2c7288b910bf202b43538e2d16c2223447781e715d2079417f895701662c7c1bd827504da012c11b88fd173a39dc0fd8d27083e496405486ac8167002c01389d320ca0f044108521055e014c43888bd0482244c18a83971b9e02ec0ad80b30d061c7a178c37b0c89079e18a82510fb904d618280530016009c4e983c11042419429081e512ae0abc44688ef0d1e244c47b83290b3230c407e85fb0006291440d925881fb002c4e99065055e0f044108521004e014c3e982f0815b1a0433f86d11739029e3d480a6801723dc18283c1065a00946d580531226274c83288210a42062400586b5026a03f44388ff5117a22940f3836d12ae1d341d183a9035a02b439f815a83cf014c4e983c11042419429088f7060a0cb4012800b0d6a062407e8ff5026a1e041208913177a0e9458f895707d2079a1d2c30504820f0447b832d00160e9456580d51e6d0e9609283390f0209045de89d307822084832852111ee0c1419680250312014c07e886912160e946d541e78e9a460a07ec8f7060a0f0419689d3104206248328dab0f02090448982a91e7e0ea40d680ad03ce188c156815b1176243407e8bbd07d20e9207ec8f7060a0f0419689d310420624489906505520ea40568f3f035a079c311815b11720ab43158773026a03f46d5878100a60c541b58017092a176442f8ac08bb3217c315859707c620645ca8b8d14a220ec79d924521be32ec928449586c217620f3c8f7060a0f04196891313a6419415483a9015a3cfc0d6800b1042062407e8dab1032079c1b680db113e22dc0ad85f90929176642f8b14892b1ffc42f82b483cf09040f38b60874b35241b841e78ffe002a0d2c03d002904d600588f7060a0f0419689d3104206248328dab0482014c4898599016206941548f3f075206b42fd815b1176228c09a41a5816216640c48521004a21c4452813581b60db479b400b91ee0c141e0832d13a620840c490650a421dac07e80251b561e041208053122600fc3a181350b3202c435480db06da0d7c094836914c62ef45ce8b61163e2ba47b3883b111a2e9c47786ad074a46c492c8e8704ee002c0f387a3092a17e472889310bb206945348762892b1e8c44287e91862232c833849513ca266437646ad90e222f430c81510bf630c40ad8b830d1e068420f86131f02314c2158015023229d2354c9d30782208483285210f02014c4898305113e229445b88711ece0aa479f8ba107520fb42fd815a826b23dc18283c1065a274c410818920ca14840128dab0482014c4ab813506da03245318b9d0d52353209ac30512ae274c832803f0e8623dc1e0832d1042062429080fd004a36ac3c0824100a6244c18a86f3173a29545d08ff506d648741548f3f002e20ec1d48b97015a1abc356886d10de22f445288ef026a1cfe7d980da8de7274c1e0882103124194290802500a6244c1828f671eca21c444688bd114a23bc26092590c461bca07ec8f7060a0f0419680251b560904029891313a62ed452f906510420db4290818901fa00fc5cd873f0e8621c44468885114a23bc2608599019e1d7207ec3c111ee36ac1208bb506da2b241b08b1d060a0cb44e98781103220841cb831523da031c1ad87ff24e2229c0ed884501fa209479140fd81fa384239ec68f18611bce4e98d6f078220848328913060a1664067895702b606b4379413587d60fb409a873c8de7460c8df86f302691f4e4e983c11042189c832852100a6244c18287d3110522ce1529182914f2e047d98b5e910707944ab4781909e1e023e4c05313a60f0483288210c4e1f241c1481b93a641943a1881a8f931484029891307820c143e487d312ad206e3ff803e8f931acc3b987c8902f298c5118bd08fb71ccc17f837b04e91f264898ea70e9a1f223e9c5fb1d6e078c8d8478180ca21343c047c99d060ea23c0c9d307822e3c61c8b808ebb1aa44ab473f9ece2e6a0f2c2af22620792120c7f504810b7618a82dd15a60d7c558471f86be358c51f46f380fa056a353c62b1af9090642e89d310b620649388d7c820f216c5c040af83ca297c7db8b7080a71a9c54380530fea2a92029c05900aa01d403b805700e61bcc1d389d3060a1a9c543906515420f044108619007e1dac47b8e0914e6244c42f8a910c3e2a3c0578fcd00a6005453491c70ec609dc17083a319e20fa453d4053900e19fc7e68a9105fe0f0418a81070a020904545871f0f321d8c3f380530afa321c7518a6e848302441cb89af0482184c03581511c06373c2ab8a7a8e3f026c04f86550e3b26ec69c46f38d4e1ffc54346a793a635f43158a910d4e217455246a78c462a3c3158a9111ee0f041828c8714de1a9c2c1859915160ca4642836114f51a9e3798a73060a0f0431189d320ca1dac4038a8f11ee311c4ab86a7019e0cb40fa86bd152a211475f86da8d4f0c144ab89d320ca01d4039805512261a9c45d88eb02b604d48d846a7860a)))) (q (q (ReplayFast.packedGroup 6 0x20bc4f289e312be32e403482b5021201dc8398ee10f260c0c35d821280ef2fbc04c89e513c62414120848280eb1e4c0b383b307760b6c03a85ad1b162892024c72b0dee08e4018849f090a1fd403c885d0fe22124121835d012602243fb909708821d843b184e905c628bc56b879302ce042472a82b507660eec16d882100ea275c4e88a2512be249409185fd05a900c642d885d00f221248cd872b10921104044807901161e6437a84850fea030c3f8884908821fd404480790e56022c3cc86f5090a012441990970fe6311c0188bef048248b2018cad70f2600c403b40498fea01e442480890fe2425c3f9844113ca278c65c8a1d1afe0c0c04d8bef15ae1e4c08482b50d76012204dc24107d22d8c5ba84e31725022e3f887f5212e1fcc04587d117de02644f18241176d02665ec821d105d022e72a882f13ca257c5af806900ed00b642d802c80f3212442d807880fb35f41e089d711f20ab203cc85d005901de15a821509f900b63fa9097005a2e3a03acb11156a2c3c58980d50cba2b8a039c21d1afd012615a8b750b462d8c259837e8047014c01182590091014e029807d1549016617f838f0281015e045807080ab076c1bd85ed0e6a20f40268e110b82043c23a80710332066c3c880150ae239341c84053901a2a8402988551551014e04c8a7706c229ec1b68a6f015a2a441ad884d155a014c32a80b315162a1c7e1862b14fe0f0404e4053815a2a4404c8a77109a2ab404d809f0d360d8453d836d14de0d6c0298a7300ee01d4039805900aa015c4c1898112fe32e403c8c3f14fe20cc4178fe51f860fcc5498a8b124222bc40486e31e6502ce32686551361027604d809f11aa208204cc05314e60bfc1ad809914de0d9c53d809d153208fc046872719ee43ac025409d9a5e027204cc05314e6003c04c40ad90be2a8204cc09d1a122a0a029c07d154a014c1b5809914ed014e03e8aa500e601d402b807700aa01640298c61152501f642d8aa080a701f453b80531cae2a92029c0530fe22aa2029c85d1522014c02b807700b201d402a8073098a02b4766862b14f2065a056c07700ea01cc02c80550fe6132a03ec07d0133015c03b805900ea015403988011cc20e9a029c05301321fdc4048aa4813302b404c8aa4815b014c388809d90022a5204cc7f700a501f63fb8aa480a72a8407e80b300fa1ea40298099013a2a543bd86db0ffe33fc76089a30ec22f340f88527178642ec3f385c905fa0a6204eca771d6a056a04cc05301fa29dc03e807700ea01cc02c805500ae027404c83a6813b1ea43bd86db0ffe3b045e68bc30849026615b807d1e5228bc03e80b315520eec79482210132237c4e98eb5154a2b5c5478fb31d99014e3d48a7701662aa403e807700ea01cc02c805500ae029c1d3809d00a602b404c405391be014c53f83d117d1027602b805900e601d403b805500fa029c1d387a914ee02cc55481350442026446f805314fe0edc60787631c6205943ad40998402027404c825306d6056e42d8aa4826b01f479440fd84a2272409a821f058203f209ac2511392029c55040fd89ea2a82059c855154102b61108f2880fb01f43248aa480fb1c8c550400b8a7e1a5a003c7810152001c5dc83151e41001e07e80b304a21e04054800b004e014c48989d307820c145ca8c3920ca2084157852110e2079445e8957015a01f400381e31ee903f63c080a910be2ee2059c78101522ee44e98e5f10be2e52056c9d3078220840058913230646fc0f185fb00f902a6120807914c6002c01380531226274c1e0906510420abc29080ad0152460c0f180b304a208047fa874d0016009c4e990650782208429082af00a622143c08305062a1f244ab87dd1d761cf2059c9d320ca0f04410852100160abc013805311120904531830503ca1f4c03e89568153002c01389d320ca0f044108521055e014c0548079015a21c448788a5024a23dc18283e91a9207941b8832912ae166431b40ad84822ed431883d480f302a400581f5048223dc4e983c1062a208405680790c62189c1df8d49002e0bfc24a885f16f219fc75182f1015f136c404407993a641941e088210a42002c157802700a6244c18288711112223445e88d711de02bc081825103ca255c03c80fd00fa001c0f183a307520fb40ad407d8016274c83282af078220842908053004e2234477888911ae21c445e8913060a081c69392590176056c03e81ad116501e60008079000629441038c391a4e1062057c85f015b274c83283c110421484054800b004e014c47b8305062a297c48b80fd170202b45c780af0b2e35bc09a81e5064a255c91a8c85236d02be5c78a5f072e1e0418a91ed13a641941e088210a42002c157802700a6244c47b830516be30c40c4817f246a46c426781e31e0a0abc013891313a6349c35e925912ae23bc2c7858d10dd02b648b8a5f01fa2e0440c83970f020c548f689d320ca0f0441085210c32002c15780a9024a009c029891311ee0c1434786a71c5a49c44388889111a221445288d711de3c140fd8d27015e130491a81130aad02a612080a9111e2ed2054c9d30782217c056810304a202a40598c3914a203f2059cc87157d02a642f80ad13a60f0441080a901661ffc6ec40a9815a274c1e0885f104202a46ec80b38c56321c56040a993a6419401f8743015a) (ReplayFast.packedGroup 6 0x25a44c089e308ee00da211c97513ae27942ff85fd147e108a26ec2b303c9022e14b81e480030004045405380a6205a26cc0531fe9133e0298e6e80130004029800881f7000402980fa85170004029828a8997014c3e744c580a6000434544c18002014c48f44b380a600043c3402180020082236c05308d90186000805300c107f6029800103f90e3600080530719126600080530c71120e00080531f0d108e02984228707014c1c1447580a616a2229c0011a5110a60008498884b00042bc41a380a600040d1441f80a6246220cc0530002166a1f9c0530002199a1efc00100a628821eac05320650f4e02990f4877f014c87743b78002014c2a343af80023ada1d4c0011ffd0e9e0298d70874b0004349439180023aea1bfc0531d790d9600080531e750d760008053155d0d5602980011d0d0d0e00080531e590bf60008a9685d70004029845285c7000473f42db8002014c713400d8002003216ac00110cd0ade000886a8567000443142af8002014c5e742ad8002014c44a429780a6000444842598002014c43942438002014c44540838002014c041421f80a621c210ac0531119017e029805e8427014c44441e780a621a20f2c053110906f60008e7c832f014c555418980a60004443417f80a62ffa0aecd610c0d056e2478cb68283394c7578ae0826b2ba45ce8bbb175e39dc5d38d332455048e1aa880b06a103f69268b3681e71ce426e40b3977a2cdc5d38b9d163e1a8c739408d83ae04440a4407b87ee0ed2002c0051019018e16c82b2806f000416b8d9d00c5001600283651cc20eba017c85f163900160078e97006e003c4008ae1000a2b4c40180f3016625a44f188090e022b9c017807b15b900be0078ad915ce0234017407b801e00e456d807b03da2a7c57680c389860cfc624407b801e200c56c8389066e031c4268fb115da01ec4ad402f801e2b8457380f300ca2bb4017881d13a216bc03dc00115b227d456d8ee50cca022c32a807a805f2b845738ad9007e1afc35b802f0a9a3b9456a830b23dd02ce079800f15c22b64569812513a6030c059881d15ce00fc761854d1dca19a456a40b381662b62079c00f07a62b82061c05300022b644fa800915b900de007880115c20f4c007880310021ff4575803700ca2bb45708809001e2b6438085b315ce1214252885f15b62b7c32a862b1b161afc1bf403780a600040078ad913ea049456e8ae70012217c4b48adf10121c0487c85b30b5e12147ec8ada800b003c5698803079a2b541858801001e0f7c57583db077600145728037101102ce573808d8c5601ee42f8ade806f1c0487c8ae70f5215dc3be8424805f43e47618ae6800b2b8469386a51012275c87c88d115ce16bc77240038e5a1362000ca5f000a298c0178a3100f628d40008a5900062954643880d1a1228e41b38a41147a08fc875808c80070014531802f1462321c001402f94be01ec51a800514c600bc520880d10121c3c52a800114b20014531803701371c9c11f8c4d01d62a1441c402f8002296403d8a350e4e0014531804d101a003c17f8a3919f200ba03dc07b000a298c3888a550136203204fcdbf013b20e488e409b800a298c1b5800280f700144048a62807312942f18748806f28f41b08002806b0e046684001800a298c6978001013628e2000c00514c620240028a6314be000452487010e121c2c5208a3514c6321c518880d030600be1b08a3c800b216c52f400194be00044268a6a8007200451c4001813e00bc526858b006a00e432e85c512d2311c4e9800114c61c0c52a88010ffe28e4522809d0c4620347d883231041000601c8037005e29342c580350cba17144b6899b18fe25a44aa89d300f60014001800113d602cc52887f114ce187c2fe85ff018637e441087770eea05f477c40c3805e29342c58035007219742e2896d133602cc52887f114ce00dc63f896912aa274c4f580ac8167216452f409f805e29342c58037006a00e44048a63013e17144b6899b192e3b3a056c0530c3e37e441085fd0bfe0ac428b817d1fe9027e32e864f0882211c528409d8ff2299a017c42914c620242148a63013e29440328a6b007200d432a85c31a5e295401b896d133631fc52e8a5f005e0274384870b148228d43ff880114722034643835b06c228c451e804d05fe016448e87db02d207b400a81d7021e364c70081990d3d027e42f8a5e813b00dc01c8701013a298c0568a55192e26744a4809f11f502b604e8a630e5e297a04fc5b70c11027604e8a390dba201c8568a4d0b161c0401b80350072363c40786a306d6295451a873314bd027636e8807215a29342c58701006e00d401c8d8f0d46026e4008a548117014c65a8ed501fe30fc1c9883305ae0d0c44d407997a62bea03bc297051e059c0ae84ff00e101d640c90f280933bdc07f82ea8063212422082430e561fcc3f890970fee1fd40448079006221741ae809310b6205403b87990dea1bdc242849f0472022c04d80f3013a042472a82b5013e01bc024876b0eb61da41718075145d027e85d89e0813b1f4491380c521b6433430985010c95026e018872b04860d7440a88490fe61fc484b87f70fea022403c885b00ee1e6437a849f0dee08e4045806d00d61e5c024408b83ae42742bf407790ba110404587d100ee06f47b58fdd0d0d022e42e84411caa)) (q (ReplayFast.packedGroup 6 0x81a203c193003506c60d881b51da90fde203834f89be0ee204dc37d0bd101de0838b830ff2026c5c240578ec20a541478077002a13ec85a8056849b0fdc4b5412f825e093215ac77503cd09363fe8b84825f041c5c1809b81362032087cd091681026e0838b83021e2b7404d8e6116f5026e400809a821f026c329809b06b6041c5c186490e021c3c3818b4116fa043c589912d069e449a087c10717060d9c0078abe81df37943ec409b820e2e0c57c836b06c20db456e8abf01de2c4c04d85eb049a043c0978b8084e317ac126810f04e104be2f58739025d043e0eb810e8137041c5898b8316820ad404d8b7c856b041c5c18ccf168104263628321103d026e404870f1702026c5bd40ef820e2e0c1b68abf06c22c4c1b58add01de041c5c188090e020d2c5be87091702060c5a040ef820e2e0c1b08b1306d62b745b382b516f204245be8fe51656001c4f188090e02442464980ef170d0ad642f8b80821304245aa8819056a041c5bc8b8316ce106c65c83ff10121b845c085bd109a395220dc1071706275c4f2882106460c5c6a2895b119e202436f81b31a722e1a1ffc95f11a20c646a243d9820e20345c14187830e107a1e9c4df07610f2e1c780dd02890e2e41c8cfe869f0d3c76843798f521f9a0c7c76b0f1e20746fc84af01d2076430c900d162504c63518c97031e08ba07cc30901f20324098432f963220042d142e39306275c4f28d9d0d2a207441082e30a360f4a16ecbbb164225f456642b193a6255482441db83b60de41e683f510be2f52097c12f02d20052124c7e3085909064ba895512be26042d3417d8c5e1dc440e416f85ae130205fc9c5017d051e2ba8c48803b0074656411788ba1c4c523401990ba212400c4089924a3c72009c013046101a645f8c75087a41b200cc85b003101263288c3f124a20cc16b90670bfe06b426040198032165c3fb804917de01a42c287dd0112041a034c6690c56425c03489d712be342c2c040498cd201a44eb895f0b2e1fdc02440698882165c3fb909700d218ac41086a707762fbc3e881070b0a0ffc73289f280d3165c4f289e312be09045f780498fa20ffa00cc7f3003219a4220862b00d2041c2c28651022e01244fe8b0d162e2c640a386a31a761c144ad895f1b3a35b43ba8777187e24940f3883305ae17fc0d682ae809319a422086510b0a18ac0b789e513c6257c4e98955103a15e441085fd0bfe145c3a1817d056201245fa8a03168e0854351891b11a239cc18183ca82df19a422086510b0a18ac417879902de256c4af892513ae17f440e90470af105be22086690ca220bc3cc85850c5605bc124897513ae4122124c6690c561104328882f02de1d0c71282d70b0a09245a28b972096419c2ce82af089e25044ac84f30bfa273c4a9877913b60ac441042498b0a2fd45a386a311a20c0c84b416f930e2fd48d541178cd201a4083801910b6045a0a3cb0d17ea2c5a08bc6dd088219442c2862b028e045c3a18479163a256c71283b6828f27944af8478822f0cbc6a9857880d31fdc0a38069022d051e2cb841a80d3165c3e88bef0baa0e2a024ca1509b100c606a8008805b30fc49289f2803319a4016803110b6165c1c581070fe61fdc5818069163a0c0c2c2862b15920b7406a92870032280435e8b9a80631ca40a387f30e5200b433484410b2e18ac302885b02de1fdc3f787d10062128c24f8049105e3a043cc86f711260a54124404990b601a433f40318b661bd437d81f10f321ef46d9853112f500b6024802d0cd211042cb83d90fa2041c32887f310b600c40b7c6690c56165c40c816e809300b433484410b2e0f643e881070ca2161484b87f30e7618ac42d8b1d16e20c0c43f804900422b245cb85f109321aec4c085b887b3425c33484410b2e2fbc12089e307b2179c32881070c820e2a2f3c85b247211021ecc669212e110435389d712be165c12089e3130225a418a873b0c56181451f83d920e6179c588467f8b2e3a2a334c85b171d199e1e28354893325a465c8c4713ca353c2cf8457093111de4f2847713d117660b383b2811302241c545418a821762144c2e10511181642d831e8bab00c43ee456d91d20aba26fc193119111ce06780d709b911a61a08c96880b129c6ef438181c232b40a5424d81d20e3c126424f849e2f8426f42bb894615cc27242738c0a125a138c04d070204bc2028014821f043c2ea412f809a0e04239807110ca11a4138823723b604ba138c271057609ca239c4730ada139a329c80116f519260838809170511de4af8cb908ed191686188308c731e944184627a1322dfa10bc9c9042d188604a8091085508be15688db045d0b9e7ad88a105cd182677a8da1185e1c943d98652863f0c7c5c746078c9a184472a4605926a0ab22fdc1191f7517b631886968bb30a5c76245c98f7a1da218fc31f16e10d361a680c48b8b10443dc45ad999620e484380148b5303a40cf459b8b3600522d1cd2f1161166e2048a9c8b332ebc5808361163515e601f881c8ae32eec6938b9c8aaf06f4419454d8ee61dc40f2454797222dcc931864f00ca2e0a29fc6050c020ebc310821289ff396457490e5163d11de4c285b8851b0a340384037930600da024c0490b1632ec1818f8908ee008465886af0d4606f415b8dcb09fb0b5c15644778b1639c44ab88d107e2) (q (ReplayFast.packedGroup 6 0x6ec2e2880123a200fc41480b8837742bc896816110020f842d84161a15e21343dd8161210e104493c870106b60a420b0c76b109e1eec0b081bb193a08c42964405979a1012158c6230b0a0ac233fc1c300290e2e2c28f851f650216042838a8c2b091442840698c9e01a224cc65d0931086e3f6821a8993161426440579a22015a0c5ce4b031517e62fc868882eb17e40ba401b8bf2006a0b8c5f902e1142e2fc850a82e717e40b940778c2a01da309c61300ed19e6913807681e303c403b416382c601da281c50300ed18fe31f80768c87190c03b415f82be01da0b2c16500ed05ae0b580768ceb19e403b45078a0e01da335c67500ed142628480768a03140403b4667803e12ac2d940698c3601a20f8c62f03e112662c58498817302e420344c59ff2131228cc8192559068e1d581a2833b0f0c333407d860a01f204fc725013d04560ce811489971db489c4247848e30ca239c5190f850096012847281f730b407d41838e72060a241c0250995062e335818a83fb19443e34027804e07f209dc73502750106396804082730e1c09c40298052120a214c02908510ff61fe90928137247404d42bb8e4a0aea15ec72d057919de396882483bb176c0ee466986ea47da2e0c7350b81194e1c387408c93186c5fa40eb8e4203aa0b4c73902d1175642685d489b7136c29846418f960f5a310cc0b0ec918768d183f68c2f48741724611a342378a307d1e917ad181687b8406802f005c29f4603834e13022fbc60f00ed17d630880768be7185c03b440988120d4a2f8cccf15e5168e5908c451039145e6568516865f168c406832f06ce2b12054ca3f0152278a00cc0191e550b7600c82dc8b3300642cc44ff803213fa134c01904d1151e00c85468ae300642b840fd803203f22f3c0191169014e00c80528167006405945e580323d7a2eac0191159173600c882680cf0064033411d803204722d8c0191ced16ae00c920c8b4f00648dc40878032021a2cdc01919f5160600c85f28a7f0064574453180322e4228ec0190be9144e00c8bae8a1f006458f442180322182205c0191009101e00c8bba87ef00645a643d780322dca1e9c0190bed0d3e00c8b04868b0064565433180322e9a172c01917390b6600c8bc084df09bc1c7804a859329d41fe8c630fb90a7616b8474848f28546978a18843717f430181af21210826583861f15f507c63ba911f139e26042898694816b39742c580b511e2249c4a985fe82af342458640bf817e1bd2072c01901ca038c40240b9969e34245cf406b8f0a2cc2032c0450591004e09a8065081602e4009806b02ae16c209ac0191c1d004e00c80650172102c04a83f705c2004c4268bc5026902e6205835306b6203405c413587ae464205cc01908160d6405c80131cee2eec1238dcd153a05445da801900ca01dc42587b1172239447e08df90c9a08c44e88b73124a1b2a05cc01908160d4c1ad83590026019410d81f11bfa08dc1dc840707760cc42f2884b017208245ce8e5115d22c1410081348437086c205851c852300648e5421b88160d4c1ac82e1084101ae54e806b07a502e65cf85311751004e00c840b002621341a9835b0435004e205806500260d3c1d840138172102c032806b05c2004c6e083b280270064032840b017201ac1728fc105b20b8404a9267119201b428782910c42004c2e6811308961b6423586d30d9e15f402587e704de0d145da429181720194205806b05c234541ad884b0a7d01ae54e829b00d6232205cc40b00ca0a7414880b8853b45ec20340b98172212c032840b02ae34541ad853e8173019420581571a2a0d6c14e8fc10172046c00a87b70a7f20340dbc019176902e60db80650816055c68a835b03be03d4406801900ca01dc5118baf16e639442a38b910b1639744b48cb912aa447c2ff85fd0ee61d2c4ab8d9d01720d3214ec0650816055c68a81c70462047a0dbc40b00ca14fc2c08fc1036e101c14881f104620d6468a811f86fa047a0dbc29d0b3600645dd81b715d6102c1ac824717521c2c00c840b06a60d6c4088bba884310841d8459b8b023f0429f80150aba102c14e851d041e2eda14ec40b00ca0a74032840b012a0fdc1708d1506b600644068bba8b0314fc20585810b36169c6408a9c8b4f0194464806b032637147b6459b88160d647778db28b0314fc20580650b02101e1d884070771160629f82e5137915b6184834c8a7f102c0328093012214fc0df859b0766055c6e0453f88160d6429f8fc117ce070c821453f9cf214fa10bc6db1002085a29fc093012216aa298c01917760d4c1ad8c5c80af015c3b1451d86b219b4125451781ba031227dc53f0c3a1802276c6591ad9137e35083a8894727941458d3883df07bc33b42818ada0a0223cd11f13c50ed61449163076900663fa8018853b2a74464806b03260a720abc1f1069e37f200cc7f102ae00646ea445d8f8a312206dc0db06590d3627784ed09b9059e0f390308287044c75485d70956371c74e83591b9a050c1a681671dcd107e250801487b30034460412f8a3a1182087c1fb056d041e18482b680ef01dc5be8107170604bc57c841f07b20dac56e823f10121c046e880eb123a2dec5c090eb021d107e20f8b128883133c34d441f820e2e0c0978d1315f101de03b8b7b020e34bc5c1441b8ec23c7c3f341e183c2) (ReplayFast.packedGroup 6 0x378c29881e312b625fc46e81a713ca278c76c88d112aa1acc3a582a905ca1c6c18a853f1bc614c468585fd068a050c20e84ff07ee06448bf859d1dee167c34a84bf004e009425e825a834f078c4bf895b1bc620bc41982d70f3e45fc1548d0b0d2e069c17e420d9bc614c461983d70a8e160c1a681e312b625fc1548d4f026606f434a8f07105e0b5c2a084b70e8a36ba0f1cc3f119e1d1441741e1808a040a0c8c77121e5011602281b681d707641e5404583760b940198801069e1c843408de300ea14c42898c33008a03ac1eb854721e6209428785830c56128c0de88d10e8a34e2075c3e315021c846658191002a143c1f4876501d608e40dfc2a3153a12ac0df81c30bad03ae3908c290df612ac047820d0545023e17f826f011d01161728a8110020d3c3908de30a6243cc31581331996011400a850f01d608fc08d8c56826714c461983d70a8e155a022c5310c560bfc172876b10020d3c3908c331996005402287990e8a0a2c3f38e1d0a8a1bdc468857d0472161429786790b62184a022c77304a230cc418903b13ca0eec1e083c911f21d941c183f911ae364c1a2835f141207846b2403383760b943fc81bb05ca01d43408033008a144c6f18331020a04cc400834f04a20064298840703c6143c1fa837b06a63d5470b811b023216c454e80150a06059425385f71ec2112a0f1c6ab1866088c4f18fd120ce38941f78259052e0abc4a3854d1ade0f2406b89d713b223e476c88d1135a0cb41d281e31a39088e31587710ee630cc62389d3137e35bc2a6838303ce0e444b782231fa2419c71283ef055d088e1158c3313ca27a44cc89851bea31fc38c84bb0972169434a869d01aa196c26741338eca06ec17280750d02011428983310d5600646f185310ff2101c3158801069e16ac94a83c113b216242c38731207626b432d8659008f0fac12c8053128e4a02022c5130662378c29885850ca23a3a019c6870eca14fc28983310d5600643408de300ea06ec172853100660ce41fa81050b6e3f141a282530b0a161c0228df313ca278c4f489991352261491882231b1a31fc386813301020bbc02342239866088c1c8854d21e504ce28983311be627a44c289e3135227944cc86ab003230cc0db8c7f026614f434a82a98c5607de42a84068267125c49989371282096468e86a105520dfa022cde30b0e162419c87650a6230cc32d8659032e011426082ad1fa224d44f2899914c231fc386843a808b378c2c48c330a6219642c3865b032e19340828fc5068a0fd416382ef03ee12d4386804507a629842e7899f090a21f440091f1069e14b409942ef84ee0b3c7d083b1080e0eec315903a83ef0fdc32685850b0e16243558c3303ee31fc4cb89a90eb2347427489470be600340b581df002a03c42508e3683ef161c2c48c33087624cc40082d5069e24f429681f711e9094e3558e8f11a2255c32686510cb619644d589e5132e3f44260879d059e1c343ac84e9183617dc30c91ee820b0f5c2a3928880671a1c3b2853f0a260cc435580190d02378c03a81bb05ca14c428782270d160f8c1f883ef006621d46c68a610b0a16242c385830cb2265c4cf82af055a014c47b89a9120e25044558d1d04ee078c7cf834f09fe320c50481048067143c0dd82e500ea1a2c1f783f10a7e0cc411386811bc6144c2988c330e1a1a2487990f10c561a4c01980d7079213aa019c7710ee615341c18215052e2204479865920ce00cc1778e8f13ca0d7447082528d27035435587710c5613ac94383c90b12161c2a68027052e35a463690668d1714fc198850f044e00646b28689900213fa343c82b03760b9440087dc85030b3c140468381e20312290c0f107710d3628d85210a3e3f9c4ae8d4e80eb06ec03a8765060a43c20b7c7ed07ae151c14e85be80eb06ec1a686811bc605bc09281bb0a623f141be83f50a8e1a0c0d98bd700ea101c315835307c232e44c189e50daa00da341c1bb05ca1fe429886811bc6186c0b78fc50a8e0f5c19c81250fda1fac619840700262f5c00489691302278c05a8ed505ae3b7c33284748d0306ec31dc7ff05c905be0dd816f069b143c18190f084ab1944171416f83760b94400863b080e06ec172853102de07be31582ca82df07bc31d834f060a1d940098bd707ea101c19c83450fda06ec17285310a2605bc12a8d0b05971ffc6f14255860a1d943f585311866256c623895f187e269c4c089d70d4220840c483bb105e0ec432682770eb213a42fb41ef8c760d3c182876500262f5c1fa8407036e0d143f681bb05ca14c42898c330ed618643ff8de30aaa256c4b08c4712be30fc43c898113ae3b7c35088211ade06241dd831706361534418914107620a5c0ca8de5058e0b4c165864b0fb207bc299853f0db61c0412a416f97ae0c241838305080e1dcc3f68c330ca21a041a685fd12aa26044f186a11dbe05bc4194681880e1fb40f583c913a2173449287468c7706ec03a462d8fda19445e4882e811302244ad41718c9a179a00dc1710036037a2e2c3df1061050e0a1827b8b621ed484342298d4a09ec0fd8229113116c633a866b002914b61ad83691d3a0d12208c62d0c750f8607a81131de20f5a148c5f723c601da0aec513066200640ae928e84630ebc10941bb8d6a05860db88550b6100a60658028817342bc3fe8161215e))))) (q (q (q (ReplayFast.packedGroup 6 0x262c4e98108810b05944ff819f01ba142403b407381b6081c09a84ff005e036c1b090af161203b4039876b06b62c0c19d82ff0e661e2c3c78b0703b21ffc308820d010a10b442f81af07760664578814907d2214c03c810d0e9102160ec8085038a07040e48149018e066c5008612841b13fc017807301b603b41b090af026a2c0c584833b0f162c1c3ff878f03b205dc020878d0b321e843cf836704f200540d082fd0156184427f802f06c20bfc076835b085a217c1dd8afb0b0218ac106864d1ae909e606d84ff005e0d84857813516120cec3cc8e4a826b04d43ff8610840f1dec3d54135826a036c0178361215e2c241ad80ed07c60fa457887ab035f1e3c0ec83d1049104d601780db06c204d43d5401d8bc6013415182c3029e005400e81990f2104d68578b090ed61e2c5838cc10c5642e206dc0730d6a00bc27f835b069e0c0c1af8345026a183c0db82ff0f161e3c3c6877b080e07640c7859902ee0d14619876b04a20ba41268765000e0f0483291eb0cc2278c42989d7035e09e413f827d106231f447c8297055e1d4444f88d311a2081c1d280bb01b50ba60ec82ff0ed610b442f83bb07a21f5c40f88530eca274432685470cc230fc1068277106200547cc801885870444151c5e30afd08360eb8d9302220b0c85181ca80e701cc3d581b700e71dac3c5878f0f1a1dec4268073041a087642f8530841b00bc1b090b880e7183c2cc84ff0e660bfc04a802f00e603b41b08b07041a332c09b819383261872106c1d90c1e0254049802f06b62bdc10689e313a6207440f8f270c320eec30885a9085a105488f8164841b324466483e315e2440c2164193999e2bfa039c35b069e101c181835f068a0764039818f031619ac665833100323f443558cc113c6111c30c800709d217d40b28764831f0f8c1f4842d22061d920c5c68f0a8e0f5c419885313c60eec19183c113a62fb43b2881d1bc6059430c85a880e7194412f8019050e332c1eb402f963a0ba427f82a3163a1ccc17f802f13fa2bbc1778b21069a1a3c0c781930f321f9c2b28f1f06fe2c640c586f90afa02440d085250a5e1ffc2cc820f031212144eb89db197226140398d170b6217da0c5c18f09fe0a8c58e873305fe064c3cc818a8327063c017861d0a1e0d341778b2109fe0a8c58e873305fe2bbc076835b041a064c1f1883113c6001c6678b0b163209341fc883903171f9c2a8818a841b143c07681d7039a00bc30e8b1d09fe087437c820c843b063c1a6868f09fe0a8c58e873305fe0dfc58c87b319961f9c320821d0aca1c721bfc02f0c3a333c287435d8a0e1d820c9c68f0a1e2c8439982ff085a064c10e835d199608320c9c3bb0d1e064c398435d8d1e143c326821d0ca2057c106cccf1631064e3ff8c4482bf1ccc54080150222072c2e885d702d6057c2ee84ab07ce01c423d92a2831f0d3428782ef164213fc1518b1d0e6600bc30e80ed0ed61e3c0ec818f13a230fc6678b1906fe19046658a81002a04440c9883104be0f8c2d8820c83272c74151850f05de2c84017861d069a03b46678b1909fe1ccc1bf864119961dec2cc878f03b205dc3b582ff06b6064c21683e3049a0d721bfc50f01da0a8c58e82ef069a063c4e88c3f0f1e076427f82ff06b634e464881931b01063e3b5868f1642063c2d1435d8f421e7c5778c01161612bc1e08f190cc247ac4e888530ea206bc46782af017630d20c9c35b09fe143c0768b1d05461ccc177834d0f1e1e643bd85990f362c643d0879f03b205dc3b58b2115de0db41dd84170332064c1e8881f1616275c4e889db197230fc4c288091c460bf415688ab06ba332c0c58e4b021a00540a485c703950d76017861d0a1e0d343478aef06da190410e869b09763cca1a6c50f163a125457742ef8ff20a8a174c84d16450a8e30b802f0c3a342428740978c3217da00ecd6b003900be28787ab0a1e03b401784ff009a2bbc1ad82ff0e72016413a81ed05460ba43c786d703b20bbc12491930fc2025c02042ef8a1e03b401784ff05461ffc577835b05d21e2c3b585a313ae32e43c781d90c2206647088e010bc603d42d38641043a16fa174c7ff0b820aa439c8059009a0bfc13a81ed162a1f9c42a85650ae615dc590850d008201c48c981d9085a06641e88e111616178c10e88d8854713fc28780ed05520d6c39c804d05fe185c15190568553016439c82ff05d204dc3d980408547013439c8d3f0ae6010458c8d2f0a1d09ee39c82ff012a15cc23281368277013423580eb027509be18a836b002d096e12683b282ab0adc4a740898c4a0554044859c83c349e40f0425381e2184a11fc3b10ec908ce338842484471c4c7ac42178e3616b2106c15f039507867ef801483bf0fbc14b402590be00920ddc35f0689069e2248232832300940a6c85f036d01d64268bd6808b17f44508696804b009409a8bd6804b06ec01290f0806716cc4e6811b0cd100960db803303760b9438d851300ea1a0402281e10eca08346658de3004a1614013824d017a05ac33a81438be6184c294814c817b005405e89a30a41009e333827b19dd0096172871b041a332c3b583151bc614c4013864d0ca233bc87987730ee218ac126802512be275c41083bb07660ec4078816b139249f2012c62b0aaa16742cf8345089a107410b83f703be113c0124027841a) (ReplayFast.packedGroup 6 0x1bd42fa852f1d1107be03c840710ae01e43b280790a6204d4203859906621aac3078019004a0fdc017834f060630cc3fd87f921e6184408e8705119a291c2c48989187e2654103825682bf01e409a81f70c1e01e400c8331026a00942cc801d07ee0d3c0768125005e08740af82e5047e278c4e981ef103908fe12f86ab1c4a419c418833d07de0abc14b8941118607bc40e89d9135a1d4c4e990671302265c8dd8c7f0976122434e86ef00ba13c20afc6ab0e0a036c4cb89e302bd007627f813505fe01e41a7807301da00bc1ad80410e720aa402c8229026e3a8c3f38be1046a464c426885504f615dc3078407003a43843b18019047e09e600390a0803b1ce42e087ff00e2076400e422983ae0b0a106c5070499081e32d8df50dd21b9c116838c833f0ebc78582b683370be41e7828f21a106660b581ca83273e4468887610a0e1424280824d002a063e88185d8831720e437a41798f7a0d72055c727095901e63d58179005e03b41b084ff00f20eec17f80730e4e062c37c80ab1b25062e3d98e390fcd0106020809304f505e63d5802f06c22bfc03c83bb00e603b427f835b05fe202438087090e06187430b804d0552170409b87910fce07642bb807082bf46ec19e883081d31d8439b850100e101e640480790ffe00bc1b080ed09fe185c581870f1a5e187457f804d0bd60aec020408582d629a402b40798f56184427f802f06c242bc584807301da04941ad82ff00f2217c57d8855160e18ac41089d113b630fc4c288091dbe1c040428af101d210b46c981cd0d3a15943f382a91072064a074c4ff005e0d848578b0905fe01cc07683e3049a0fe481d827b0f3218743f38ccf0aa21bd457f40859042274461f8e2513b6261448883e90616277c6e783a30f320b443f382970aca230c34e817903a901e6017836100f2215458340798c2200bc1b0885f15f613fc8578b0905fe01cc076835b0c5620844e889db187e2614404870101a601e4042861d0b5e04dc04a84270039021627f802f06c242bc58488090e02206403980ed096a3424667861715fe109c20b8ccb0109034e4178d510d290216326865102bd01ce04284ff01da04d4039861706b60bfc0cd8d090c39021609a884d021e14c4069813510aa101c039834f0c2e1dac04281990c21021627f80ed026a2154087860f031614c4203834f06b601cc17f819b0ed600bc0cf877d1c620764074818f040e214c41983bb0782278c3b2911f0c860212103c64d0ca2190c68085f6833f13fc076813510aa043c307818b0a62034c203835b00e60bfc0cd83f7069e30cc30b876b024a00bc2cc85e50086067c4c4899117f2263461f898513b20a2c7b383ab1c5a20c40ddc3ef07e20d0a0cfca470d921c0438281f5066209b43a48239047a12ac89580e10119010e29883f7060630cc1ad83d70a8e057425187270085062e087853101a613fc076813510aa101c1ad807305fe066c1fb802f069e0c0c61986170ed621343ef860f0332378c2ee83d70a8e062c2cc85e50946010e468898d127216342c786c903ea0c840fd827510a60b5402183ef07e23a84157418b87ae1dac1ad877d1c6207640c7818b08f232420ccc62b1e4e275c4c6895f0b3a16943f483250d91043e42f813481a704d442f8135109a0d6c27f80ed00e604d4017834f05fe066c08e853107ee185c22d844d10aa101c619876b024a183c3ef810f0bba067c06982071c6216642f281bb0526036c0cc89e3096e3ab4712869b0c62133a0ddc5dd0e0a12f41988d17150216c40dd420780da0764074818f0b6a20cc23c864281a701cc1ad84ff01da04d417f819b023a043c2ee87df0c1e14c41fb86170c9a19440dd83310e0a034c24289ef033238c432185f683771d2408685d0833f01cc1ad84ff01da04d417f819b023a043c2ee860f005e0d3c29883f70c2e116c2268855080e30cc3b5898112fe274c4d48c3f1ece20747168df91c4a017c30c89470b6a03a471885990bca0624417921b0ea5043e307835b09fe03b40398135005e0d3c17f819b0a620fdc30b845b10aa101c61983d70a8e043c4c1898112fe32e44e98c3f0faa3d9c7168c9105ae079c19f82af0916170a087c54707ae183c1ad84ff01da01cc09a802f069e0c0c17f819b0a620fdc30b845108b621542038c330ed6067c0e681d90bda1a6c71884bd0b321794251829311a22634109858f021e1b120cfc0ed00e6185c09a84ff10aa0d3c1ad82ff03360fdc2038531005e0c0c3078547033e06ec1eb845108b630cc3b5812504920f8c4298c9108ba17bc1e383c913ca062c08080ff0426079471884cf056e16646988229052d06ee1eb876b06b612e425b8d170d36073412483e31922062c4f18e310bca036a0cfc54707ae183c1ad84ff01da01cc09a802f069e0bfc0cd853107ee185c22d8855080e30cc3b581250776109c40f8853031e275c4e889db067e0fbc1f8877d131a32e461f89850b86166425c8ead0ede18c41a1419b809a1ce482b82c104e9066607681350ff6101c03985e50b320d3c30b876b09fe0d6c30780db132e278c54483310e4e1d246658a810956043400a85d1011a1934070882f0472316a076c02f01da06ec1a741358f5606da084c10101fe014a030c1fb00c10376835898b13a6255c7b3881f075638b42c6805f064224bc23086c881b7)) (q (ReplayFast.packedGroup 6 0x309a0c0c181043324742f44181a0b2294c0c082188453044c174822914ea107a174c5e3178d0b461b68ac6859b2aec1b68af4858f161430d802c8003160c61f8e2500010b163fe81fc858714242f942c1965a2cbc593864916490af692e91948553163c16a42a3a2fa005a147c65d0986286c41b427d95ea160c57b427b8b0a38ca139c5270a1509ae11582851139095e7638ce70851065e32b8197101108b60538a8112ed08763148684840f2e346f98b8a83fb007440640a5a10e1bd4052849f0c8d06d60da83f2820f0c1c08341f7810626e20f7cb890e1e2d0a0f5c501010a01da0dfcafd1a122bca0ddc5491741065e13482bd05b1060651585c882e729c43ab41579fde20bc3288b68826b1a54091c64f0ca22dda08fcc6718922da2087ca571741042611b8122810f088404387051b1904060b980c481ff055c58b40ed836a4142070cc33055a014c0cb89351b321bb4386849681871fb41d085fe815b141c2fb40ab87ea09141a8811f06b1007e00f8e3b182a01b4285408b803e025427b829a80f306442898bd7066200646f986ab23762a24454875312e6196c166843904e501ce31190a50991010e3ab87550f3e13c2020c26b04da1ce402540378a021d9a017c6230825007603c801d021e151c29880370366183c27f813505fe0d3c03980ed005e0d6c021804d00821ce41548059026e1f9c11a88550aca15dc203808b049e0062045c82f04f227a43b2898522061a6c0e68790808702ac03c801d021e151c01b81b30c1e0f5c09a802f07ee010c3cc80ad0f520cc4417848f01162792056c0430f3201e400e810f0a8e00dc0d9860f09fe04d417f834f01da00bc01280ad066220e441789e313a621542038279103e1d941dd81ca815b00dc0d9860f0b3201e409a802500861e641fb80ab003a043c2a3853107ae0d3c619802f0dba030a021c07907ee02ac00e810f0a8e14c401b81b30c1e0f5c09a834f186601cc0768125005e13fc0568599004a010c19880190187123c04589ab13ca128c4b98837080e07bc13b83e31f41022e65c89990116170a021c0250a620f5c17f834f06061c9c42a87e7080e15948358de30c760f5c18185311866128c468858f0a8e0fdc65c8181131a010c22d80c30b86122c25c86c501b607ec4f182b71c4a13f2061c33f0202324442989e9078e0f244c28440815b04d403c807309fe02b40878037036601e409a8855080e0fdc055801d0a8e14c430783d7069e30cc03980ed024a00bc27f848f043a1c043998617047e030c4c189d713ca36747b381bb1921030e65c899908d2170a055c079003a043c2a380370366183c09a802f069e0c0c03980ed09fe02ac3f48041055201641988be11d1e1d8c28940ab826a13fc06180e10e6602aa070c10f006e06cc03c83f70fd200742a385310c1e0f5c09a834f186600bc3cc882f13ca278c65c89d31a0e16fc0c0833101fe1ea42cc81f70d6637fc0be8e2d09b902ae03c813500e613fc42a8407021e0bfc3f38f1f018602ac1fb87e9003a151c29880370366183c1eb834f186600bc3b085990d661ac42518cb90b7e198c08485f700ee0b1c2a9867e818704d403c807309fe185c2f286a30b3602b619884030ec102ae30c8073021e00dc0d986b50fd201e400e85470a62183c1eb84ff026a0bfc017834f060630cc076812521e61ffc01086111a8a06f41918d7301a5022e1a086ec806f04d403c81f7003a04d40178079069e03b4092884d0c1e022c08785310c3e0f5c32e858b186600dc65c860b0186278c4f489d312aa07f488f89851c5a12c405687751db5022e03c80ed005e0d3c1818135003a213430783d70b160494468885f006f27941eb865d0a62187c7128036803b04d4426813510be01e41ad84ff01da01cc09a801d015606641988855080e1d0c30783f705fe0d3c619802f0a6206fc10e87010e66185c35184ed047e016c04580cd01c2389415781e71ece1ddc1018da281c301cc0bf8079026a2154203801d069e03b44f289e312be001c3b28d11195a03c406280c701c2184408e8c7082ff14243b040cd87de1e941168644811738b44e88c3f01160fbc31c408b9c5a274461f8e2506061a8c4eb88d111f2263431883c902ee13b42db82af0486022c7c6832d183e03342ca408b91d21d0c15280e90eca0fa4162405b8d4613b420383031866187c32885390116016c1e481eb0b9a275c4e887a511a230fc2c985911c4a014c157817f03f6225c474828481171944351823f09da081c4eb89e50962389416b808a840f1a8c11f898d040e1ddc10186c4840f0c0c35188d10a720854109820711de0ebc3d2828503f608ac44c423f875621dc695423184562272103c65104be20bc10389e4843b0bfc20d420793321a8c382877511a237d411841cb87f2364a0dfc8550a62101c3cc8a690f5a09e40eb81110eca093421683bb037e072c0b5861f0ca217320dfc531080e193433a861f0b99066617f872710be057e76085251d120de2055c60f026a01e407684ff004a057c42f8531040e215420380ab037e1e6441c87b504be04441fc85b1033106fe27f813502be081c3938a4b049a1be40488d89037d02ae0eb80aa840f13fc039813502be217c03c80250c1e0074017876507d214c439382ff069e21542038279078247ac29c88530f32054432687e70806) (q (ReplayFast.packedGroup 6 0x1dd43bb86a31c5a0ad4032810713c627a44c281670a7602040bb850f060609ac46841778cda0ff495741679866101c0b38d1680ff01fc0e881670d31041e15a86510c3e1dd43bb906705ae059c15282af12fe1b32032c98313ca419c16b822480b71dd43bb8007041a278c15a90671c460d5431c82ae801b16dc4068bd70a620b9419d805b0662041c0c885130bca0034406834f05ca101c619833b00ca275c4e8898d120a30fc9099035148e14fc0fa81fb227e143c1818347119e10d405b865104be164c16b879f00a502de39385b70b2e18241ec80b7011d019640682e5069e101c1498c3306760eac6d28e2d1bf2085402f861911e6251c0b690351312264c4c68c3f134e21f430483f700ca143c181828b119e20bc6068659087e13c2032c80d227e3f1429f8065068905b60fa82010a7e1c9c304808f047a08e42d886130bee094c0b589e6801b20345eb8531069e0b942038c330676165c3b28067060a0f04832853513ae07ec4c688d10fba291c0588435227e003446085390a1d041e406833b05ca016c1988bd70a620d3c2038ec30916081430f8651092a37e488f89d713a2278c1af898d07ee0cc43d48743080e30cc41983b70fd21b14083820102ee14fc0b684519c62100a1dbc925076e06b42ff4107931a34ac36286c3042607ec22883af020e234224ac531080e187c3d48ec305ca1dac0398d111f22015c3b0853f09d208041da83bb075a20843f68efe876b45041da86ff1476450c895824d0bb1122e406833b05ca016c1988bd7069e101c3b2800712061f74393913f1e52122628782211aa901ce17f872702bd000e00180728413000c10440e580060392009c00300250b7600182dc88fb000c2b8410b8006042a23dc0030ab111ae00185cc88d3000c9044465800619ba22ac0030999113e00186f0889b000c78a44498006467a223c00311c511060019244884b000c302442180063dfa20fc003145110760018a26882f000c5d8441380061082205c0031641101e0018406880b000c5b1438180062ea21acc00317250d360018bbe863b000c5a7431b80062dd2169c0030c95092e0018794839f000c5cf406180062ce202dc00317ae14c41a7840718661b74351805b0322144c00c829302a606344eb89d913a226344cc89ad187e293c3628c0d12e62a6c030882e831b097c14986a3075636947168619042a079c477818d0c9a196432d85f7055e13a42238c0d05a629f44d5418d9be636344f18f7123e5054e3518305000e0f0413c89c7132e278c29a88a914c22a6c71181fb045d016e0018bd70d4614c41a784070b2e1d0c0bd8397040a19440a9911f1bf2097c4c089e313ae27444ee87a30f4a20cc4c6835f0d8a1b0c0fd81cf00b606320e7c003080e37e44e889251866145422a89cf09f6164c0d68052831b000c2038c330426079c1d782af1c4a0fc20a9c0030a622f5c32883970e861a8c2038c330eea092c4eb89d113b627744cc8c3f130a22a454d8833054a016e0a984c100b6000c20385411a2d054e00184070792187c0e781531c4a063428780d106990a963288c3f106624943ba87770c3e017c15a8947055e38940d6840b0091092e00184070eea1ddc3b585310c3e0e5c3a18bd70dba30cc7168821056a0eec10d805b0a1e0fd47e291411be20ec46f282950fb2092c1ac8c37023229a420280148437087c45e82130ca21a8c10d8981132e278c4548a9b044b20cc0b38225055d086e49686a31316086c4e5895708c21b1c1d7421b92aa23dc4c5821b063a0c6c5389018840b0fe4042824d0cd60e020bdc0030d460d3c2038c330eca0c1400383c1132e278c4548a9b1c460ab404182af114623bc2098205103e019c29a89d713a20a944688911236205ec31b420587820c143bb82b51c5a18c44e884eb075a24440bd82048827000c203834f0eca0f04619820d056a207c033853513ae0324101898d09890ad63bb82b4841b0f04182863101a213aa09bc08507f2083403b41218bb60bfc026838f00b209c4090813687e70fcc042910c84d70c0c3518213042a0ebc47781fb04d50df60fd837c8817164430f84f30c010fe6042826307e718fc3be81ea87e3187c02443e78c9a17ca1d9c085076611f412685b10703141c2f9423586f60fd46f4849d03fd04de09b823507010f3e2d885f28797124c083402b93a636d438186a311522814259835500550e8e110808e87431e2461f83e90f9a20ca05bc221016e320a140c1fb05010e0e284876886871dac1a1803e86ff07ec35c837d8636114c4ab415f8ed6057c01f41f7996a30fc2c5865d1fde31e433282d703ed0d862ec801486bf0f1c1018f6e86bb000c5db4351892e1bb21a6cfc5068903be0779140869718ac18c831710f6284a1a1c7a903250ca61948c9b10450d061fa8764867f18cc2ef433d879218d406b84ea810b059471880848677000c205432585fe1c9c67c43218e0e1c4c198860907ed0c2e5b78b1b0caa000201dc03b12e9050e4148725094a27340138d410cea19e40a142f98e1e2c32168c2d116010bbe1bd834b009633da001c85500050ba60968d548007000c0db414f87120764073814e80071fe4001405d9dbe1a5434b854100ba0bf20c2c18505f90b1648e81e080071ff45cd8b0300062b9c1378eb280070b1417482bf06fa000c32b42e98ffa) (ReplayFast.packedGroup 6 0x112a077c3f51f8a03ba058c0850be6141c12d40239c5a05f401140ab870211246f98416814b1ffc00640838ef6106a011cdff03c9007e244808e801b0034406814c801b20340db884d101a00340db40119ece0eac71681e6801b0044406800d07ae151c5eb8531069e0b942038c330676165c00f86dd01021d94054808d0a26179401189e513c6263447c8cb913a626a423e8f67075638b41dd805f043e079449788a506fe1b24041850f0606255c33e832b0c6e118425c8e4881070b9419d8597227e0fd429f83b10e2609dc0b94023901a0cec203853117ae00342a383d7069e004400f86dd01021d94054808d0bca144c1728c330b2e20cc16b882f0f321e7c05289d713b2263447c89ad0046143c1818dcb11a20a1c0c782ad04b2020c2c6858f113e251c47782b703f63f8c36483271f560f1c1e487570c6e3dc42dd40238eca1c041728339227e130429f81a10e2602ac01140a597ae151c41787990676101c29883d70dba02043b2834f01520234289870105ca30cc0c481a11b96143c89f80ab0a7e1c4c011c0a507ed007e1eb854717ae14c417284071866165c19886a30e0a007c0c8851300324a3c84289e513c618bc318898d13a626a423e8f67181a079402f837f125e4a6200fc0fb0eca1c1c29f87050d461c041eb854717ae14c42038c330b2e02dc3bb87750d82007c4f289e313d223e448289d312aa2614716821f00462294058850f0606255c195858b0c6e2fdc1fc40b19866079445b876507ee0f5c2a38531080e09c41f983450c3e01fc07c81591951007e41983e3003e0fe471683c90c62162c4e880b1075903ee383853f0e0a0fdc38083d70a8e2f5c298840718660c14003816712d2278c287906710660b5c417827103461b8c1a289d70b863e2447c80fb03f63082008c80d002206da07bc41f1a590046406800d07ae151c5eb8531069e0b942038c330676004436e80810eca02a404685130bca010c4eb89d1131a30fc81a921305ae20bc0fd853f0f3e44fc28783031b96233c157858d0551010e172834f080e0cec1eb86dd0152023428982930bca30cc23e83ab1c5a079402189e513c626341be90348087101c17283ab069e0cec1eb86dd015202342898293186638b40f2893f1bf211f41dd85e5106620bc09083e30312143c0d0913f228202ac29f83b101e2484c13b842f1312269c021408d8e8602344e88c3f10660f8c1fc861f0b160eda054c4070ed606441a187a90c3e162c02b876109d217f44aa895313c6276c4198841104102065eb834f080e02a43ee913f0a1d00461a784071866165c19886a300220e5c04080b70a26006494789e313a6063205bc397011a274461f883307c60fe430f858b20aa02c61818048811b20746fc8619026d02061cb86a3080e30cc0c8808113a230fc41983e3003e0fe4318858b0ac20122040c4070eea1ddc3b68191072e1a8c6198e2d03ca239c040850f06060334142808d13ca278c468845303f608c2046d0671b960a5a040ce2d056a1dd43bb83970b2e0fd400f89e519720fcc30f8fdb0436208200fc7750eee07943b6839720ce0b5c14b81a907f21a340834011869e101c3b2817b0eda1e6c0a9400d901a06dc40682e50676003400883210a7d0046406833b05ca003400883310a622f5c380808101ee1d9400f85e50a260d3c2038c33227e143c181860907ee023430f86511bf2097c82a911f13ae1e843cf85930b22240c4c089e311f20d1c02981fb064e0f1c1d4408d87ee0c0c2038c330162275c4e889db131a23e448288d1187e0d1c05b808d02da0f1c7c9408d880e0f243188e2106520eb41a280c703ea0e3c2ee808f011a1d2411e8239225505b60b681e50cb2063a05bc62f08b615a4364852303ea07ec21f80b6831f0f7c70a829682db20cc41783e30f320f7c2a28d8903ca03c4288826281630c0c2db84071866165c7b383ab1b4a38b430c81e502da04844f289e3131a23e446886c9065602c421b88ca824338940c4882f106219640ef401f8e021ea4760820519960c842a2824d003e14fc17f87bf0a4a063c89540f7901a0d3c17284070676001c481906513ae23e461089d503ea14fc89f850f1aaa18241d1408185ca101c0c88ec3064201cc29f40118e022f5c298834f080e165c36e86a30e0a1c1c1fb853f0bb6048400881910a260064040825f072e03dc4eb89d913a226344d68c3f12e630348338df31fa2111432d86c904060a0207bc39707ee16dc2038c331ece0eac716821500be079c477893701ee27944f18999135225cc6068f7118fe150c21c849681ef419c6f98fd10cb608d415783ef0a1d00461a287070a7e1c141fb86a30e020d3c2038c330e8600440408397040a19446fc825f223e275c3d187a50dca240c4f188f910660f8c106850f06060d1c1a482ad055e03dc0cf88e903f6226419382a7050908360bb82650ae60772040c3450e0e14fc17f870507ee1a8c1a7840718661d940338305000e419406489e313ae419c71188f911a230840fa81fb02ce143c1bd804104760204328859105ae014a040c5b70b2e0f642d8842f0101059e003890304f21b946aa408184ca456448e405b880e001c4f1883301520f8c132850e80231d0c383853f0e0a101c61986c100b61d94102808113ae274447c8c3f0022041a040c651080e187c619805b0eca)))) (q (q (ReplayFast.packedGroup 6 0xfb44f1837120ce0a5c484403586b62f5c7e280cb0eca00d4081405b807614c41988bd7069e101c004801d06b60cec17286a301c20d141b4853f0176194402d80c907ee1c14276823f024205dc8808083010e04dc28941218ca2101c30f8345069e30cc31085ab1e320c141e0848713ae0fac1f681d3025a23e414b81e504060cb2064c73900ce176c0ee8c230b9e15cc099405b84ca016c1a040bb869e00241a283690a7e165c2988c33080e16dc00e833902260fdc05d876507ea05dc07782650cd6140c881863f0bed02ee351870509da0c1400383c1132e278c54d8e23055e090c474801113ae274447c88d112223c3c098822f071a298406480bb065a080c92c411380ce176c2e783fd0b6103861ad8eab1ab2157407090990bf1038675585b10197044c7e282c90ec900ee004801d0672048435a803b01c205344fc8b0919122bec57f8ab3041219441718ccf12be1ffc16682410b0a3ec42fe859d025a032c28a843308521a5c23186af12fe24a411983f0829b0384004803b02420db45678ac11e862b144f886510c3e1ffc1668031199e26044f1869705ae0532070c00906b60074090803b05460bfc07c87330ffe038402583d305ea16c42e785d10236461a070c009003a0a8c074835b05fe03e403380e102360464058850307fa005207cc2370bc1038607085b10bad03a61fa80f880cf1274250891d04c900ee004801d1f8a00ec57f909b030617c201dc009003a3f1408980e101d20494090835b04de060c01a80af001a187c01d8bab166211545ad844f1e32194439883050b0a0e2c4e883b703c6019a01dc61f0076001c4f18ccf16a227ec4d98153800e278c4c08487029b06a402e4035806a0bfc39981130b62175c74e891d0abe129c2a887e70f1e058c28b413794d214146dd83d101dd04ce08d85f88243048457e8d2f15fd048619d80e900120db408ac2b9158903a6004801d06b61352070c01d14ea0b241378af0817b187c5ab4009909a0022058c49d1c6d029e09b8af4814b15d44174091880e3ec44ad89a70b0a0cc461985130322006435589a5119e1d4c1e383c9060e15b2041c11b081100c662380311f6101165988709164900ee6678b24804b08f48f3401f8c661dc4411400990be0022006c381199e0c72004c045101a02946f185850a622f5c32884070c3e0d3c01d800d00121f743b280830a2600940488f2704be447c4e78307061227443cf87a113c613bc0298925106606b478e4009901a02946f180450a622f5c1a78c33080e003401d871b05fe007c7f2850f060602443bd80088123161432884070a26009412f802f00cf1d3c4e7401f8b0a2f5c32884070c3e0d3c36e87650b56001c1e08f19252a2744481846b076e1d1400f4045901a101c29880a51bc618ac5eb834f001a00ec38d80450fba1d940418027004a0f5c2a38f270b06362c4eb89d113b6257c65c8c3f130a27dc686866505ae3ab402e4045880e14c46f1862b069e30cc006871b0d6a01140128f2713ae276c4af8905130a007c7f280470a1e0f5c181906b1b1610f47f3401f85fe0d3c203800d0e361d940338c7b01aa07d41a28ea305e2007a023ca810b62011a013cccb004e093405e80910cea011a041c71b0f52029c3bd81930ec227244e286db179a09ca023cccb049a00540b585f30c26045429482d2808b0bfc38d87a90ef60de40228193045a1b6c2638d1a808b1c6c3d480828077003405280470fba20341a78bd71bc614c4203862b0a7e0cc401d8513004a00643558f271982275c4ec89d112be26644d68c3f1dee25cc833928f1be60b3c32d84c101c20c0c76c403b8a62101c315876518661ad401d89e513c627a44af89d30ce62614793882107760f1c0a6403b8eca1dec29884070c560cc435a90670092143c1818e25067a00ec05883d70266059c69c403b8b0a194441782d70f321d8427480450bfa00ec17e40b1810a02c41e8910301d214043d783ce816302c40a94049a0ce0ce409085850ca2012441982d712fe1b5426040b181620bdc2d84047814a20345eb8de30a62101c3158331069e0034023839702b2144c01280190d563c9c660825f13ae27644e889ad187e1d543a990671be60b3c274864d0cb6130415785f30bee0c0c4a08165089a3b64038851109e1056617f8531080e18ac1988c330e661ad43bd81070a1e0c0c004815907ae151c09981bd105e059e1f1879901f500260b389e513c6257c7bc800882cf1944315882f01a61e64158898082b31dec0a983bb22060eb40f581f50a661b6a0a9c085016227fc33585b1049e09343d782ec820f1dec17f8531080e18ac61987330d6a022c1eb85470b06033c4f289e9037a257c65c8985060e0c244fb821d04ad033e19c8397020e034c1f8897e808f0bfc29884070c560cc41a7800d0e661d942d583050782001c63d89d713b213ac48189691302278c0fa89ad019e03547119067068a0e3c751826d0442355428783e102a6144c00c86ab08e23f4476c804682a714c43bd80d30c9a151c2eb83531b7e302420d414d8e86136428d851f0d2a16743268585016104de2028007164d04863bd810787ea021407d83b90f321d7c1f3882e81f702148e787630ec203a40bf82950a0e0f441b0408b8ef6066c1fa817701de0994529808b220503e60bb80ef04ca440c28184a708de) (q (ReplayFast.packedGroup 6 0x6fa006c84d10be00d4004801d001a101c1a78bd7066214c41eb854700460d141b4853f00221ffc6f180d50c56351464c895b0eca30fc083928f0a2500461a7800906d214fc1988c33080e007419d82e50d46007c382848f02ba153c6b687a50062274c00380110eca0abc1f981d10d1900c64b4899713c6170c64b883301ea316200fc2e50d46165c619840700621d9400f851303224a3c4f189d301ba0c5c23e40318d460c1400383c11f1226044f18833194e0d940d1892b13ae04bc4c688f911a2163c16a81fb0d920cb406882b48047008c01a800d0a8e0f5c298833117ae0d3c004801d00620fdc01b80170fba1c3401d85130032135a01dc765080e002400e87ff1bc618ac7638c2b009100de198848f0a62101c01b81911b160b2a01bc48f024a14c420387ff1bc6160c315815b020e138c65d832301ae1d941f683eb05fa35d2018c023006a00342a3853106622f5c1a784070012007401b87dd0eca1ffc6f1862b0062144c00c8105062e1cc2018c62b0116012401889e2806f12d435a81250a8e14c45eb8407067209443ff805906e2378c110890f0c5625c438c8d8d0a26041c3b283c102a61e942354023824a00d4006854707ae14c41988bd7069e30cc203833b05ca1a8c01183f70e0a123c0ae84ed0a9e1e9401b848f0a622f5c2038009003a0ce41b882510fba1d941f9868d0c06117201bc90912160a5c00889d713a232e461f88430b85008e2a383d7096a0b94351833b0a622f5c1a78c33080e002400e8041002e1f743838765003e042c28980db04cd007e351833907e602dc30f858b07e21dd43bb89d11c5a00444108065062e2342006c00d15fe17c40048035001a2bfc00f8b091a5e2bf415187330ffe2bdc57d8bd3191227e413e851d059a18ac40482e308ee32e469c86e30b79007e2f88b091a5e2bf457d87ff096a2bdc5e98c8913f200241ad827d15ea32ec315880905c61c2c4af8cb915a227dc6a285bf0b7a339c23980c701ea1b8c7ab8c8c801b00d4004836d00b6003455e8ac1159e2b1401d865500120db44f88f43003e0b4494789e513c632e44e98e2d1bfe05f410980230ffe160c16640239d1e0f2c2de401f896a1954004836d13e23d0c13787330d6a0bfc00e877b0ffe0b342c1834b0c5606f416b80cf02a61882006c05b0d6a002401a801d0ffe007c01b91d504de0db419c800d07ea1e4c057802308920c6c1c0831d082e11a45534023869618ac0118a1916da2d1c8ce8ba3101211b40de84b91a72362c3a291148047008c4f1807d1011008e3158c4713a626a401880611986208413b83231a8a167c2d28b6f167e441c3f4858708b2008c3ac870909da37da01bc05b0ef6007c004801d04de1ccc17f80870835007e004801d006a016c3ff8037003e0d345d58b9516ca11ec2468bb306961aac46888cf13ae256c41083230b3d007e004801d006a016c01b826f00b2088425a87ff0d6a007c224831b06b20e0420280ab088e105c23489e513d21aac747895f13322614376830706320c2410e84930852168200fc00904de00740b48059046e016c2e08035006e0a6c110804d096a1ffc39982ff06b6007c1fa8793035e020c018898113c60114179815681070ec454e910302d60974078406193a618f200fc05b0d6a00241b68035003e28645c58b6d16b646745988441069606f416b8152803f00241b68061132e278c0418a1116d22cb45c684f916ae32ec1e086ab1fa2110c4e88d6f1bfe007c1aa4083a0ce020c4fd8e23055a24d40488655251e1f940a9409196de2d4c3558c7f1be610ec94a408396524a3c5994061814e001c596925d166646d41a58e8e806f09bc02c82370e660bfc751804d0b821ffc3bd8061069a2eac5ca8b6508f62ddc2468037011600c4091896913023b5445f813501ea12142b2813b09c100de5bb834d046e28bc59d8037000e4a54404812312d21b8445f40618ef609bc39982ff1d46013402c85c10ffe1ad4041841d08920c6c1ac8381080a11a403083970116186c02489e5037a1fac1ff4061880a107411b82ff145e018401b83050c3620240de8fef01a61b7c73d898081071dec3a184b504de1ffc39986b505fe0dac0418a1917162db45ad919d069618ac40481bd0e2e34e406982d7134225fc4da83930f4d020e137833901060e5c3c9808b0c4600c44b489e30092197c0ab811f16d21e940d884c08063311c661803081170fd43bd80fb010f36fc53440838ef609bc02c82370e660bfc751804d0b8228bc4048377060a001c4c089e3006e055c022811f0dbe1b8c5b48b57105a4452022c1230c3e034a01bc03724fe01c428491db01d50036006880909b6011400389691302278c711807d16da2d1c8ce8ba31a720b5c3cf82ad11563ccc25d8fe7030a1a6a03ec709167e4a3c5a4405b801209bc1b6801d06760a0c08a80418e7209c201ac85f006900ee6678ab8806b002400e803b069e2f5c02d8035068a0da429f804100fa1ffc3c9808b01aa024203ec03b0a62016c01a8041080e187c1a783450b56275c4af8f7905950106004835b003a0d3c1a283690a7e0bfc07c87330a62101c07486210ffe378c315807d03ea010413a823b009616c403385d70236046400a8503016100d602d803b06622f5c1a78009003a00d40928531080e0ce47e2876502063c64003825107d6) (ReplayFast.packedGroup 6 0x30a43cc81390776088423385192052275c4ec84e9120a26b46068377213e2c6a041c0830bcd024e20583671e85020e3268ec3094a1c9c01f8083012219d405287991de9024641c830081073b0c01f80930f6615cc33585450fce280421080c70201013e003802b006a00cc007885f003a06ec393804f01030444086818a809f001c007880d06b601a401a804f00f7073c684831c80d3001c11c820a809f001c01a82ff001e1c9c0af804f0df201a425585450bae1e64326867504be02945ab4069800e003c06f80c502a2070433c8d9300260eec4eb89d112be24441608dcf01fd013e3938cca8067217c015880d227e00cc03d809f00d22022019c007100200ac89f80331e9639840e74033803a00ac019913f101a024404180810a3a013c02d8007227e011415d89d70cd232e407a8e61237a2b62048c02b227e0242019c02b101a0d6c1628093042e00ac046805b006600aa048c09f00b50236393915305fe0bba015c00700560e044008d2f039d0206570836f158500ae42f802a80f72bb41b78ace80d72c3c1b38aba8057001c0158801011a026a015c02b006a2832015c0071002043c003800900f602744008091101a1bf4091861f003a091c171833304f60204035895f1972266417384c3025604a434b8fb1130225fc5ac8b5b187e00aa04ec0071002283400388010dfa001c400810f000e2004141800700f62004048880d06b6007428e8739013a0ccc05385010141029e32a80a913ae27444ed895f197230fc4c28d390af618ac2dc40a180de1df408490be813b001c39c807b10020244406835b003a147417f83db014e02a44e889db187e261405081a719fa03cc2b28573123a027421640a1803a0bfc0508619089a0b4c0ca824b0be6193406940a9807e15e47938def2315028600380770bee02843268da8814f007405385090a0e001c1fe8109034a19a2053c0070212029c03b85f701422a3433440a787fa11341698195053217cc3138768813b073434d869d0caa4942048c007001e0a0a03dc00700f62004048809b865e001a04bcb1506ce2b02048c007100201ec046c0050505021e33585070be602b40ca8dba80f7001c03d88011419020e56f836f158101ee0038377101a2004141800707fa022c40082ff06b61ce403d801d00b21bf40418d5d007e15e44e88c3f124a043c633825f0ca2030c017857a8107021c3b584790105022e00392af0cd1021e2b987ad0fcd020e003876b1c6237e41ee89db130a043c633865107c61a5c0e6824881032b146978ac280f7001c11480670e7212d440083fd06b6044c2d885d70236005429d8573004602043cc855b00f6274404b857880f716dc61f899500f62e2c5c48b95040e34d40da883080f730fc6ae807b13ae257c0878011000e269c4ca8c3f0b6e388c41883e307d60d940ff9219055a25042178221126a125c3768ba316b634741cf827f074a233a040c00700460bfc3f38563084214ac28186530556492203ec7ed06260c445098e6b0b3a04b422b8155001501ee01f8e5f0af2207c232862b0fca18bc1e18e23140e01ea011c7ad004501ee0f283550b8901a6576871516a101968c5870f16790186592870f165d016e0a0880880b3188c05e4055800e0f6c1c4833701be039c146404d800e0dd401e8179043101263d487271502362476085450b6244ac8548679018a17cc0728450807b001c1ba8179123a19a490c927903c202841228015007a071c1614045800e010c04f80330a3a1c942bc803f0c32004c412804f057619a4050813f0c25010e003872506ea18547608829013a127c01e86688067001c39283750c2a12948a9803280833b0c0a14033800e332c019403b959e2b0455a8cc9157900de6618a06803f002400f40359002001a018c0091f66061c7d840238a0e158a00fc61f04a90076401800680130c54003c009000e06da00bc3b5052a01ea009cdf9103a188c5ab40119962281a003c0091606203400e800704de20243808824801b03d40b8400780122e94581800d00122c0c003880d003a0db4564801100aa3c8a003c0091606001c004888e801b2b9c3858d02800f001c004880d04de2c0a003c1fd071e0024006882b036642bc2008e17002e001c0098f55222236fc8ed849b002a20fc282864d0ec21dac07b833b0f2612343c1910d02a21034311881d13a224942ff400780120d7400482bf171e187c35a80090ffe12345af8b35000e35f494a89691302275c4af806916e1005e20090de801b00245818009171e003400b8fc5002220340048bb90d6a00243ff8793069620245d2862b0012287c18f8b71037a34e437186df2229005e008800917720ce409280170ffe2e3c5af8b350c56001c35389691302278c4eb8edf1c46443c4af83eb1dee11d42a5401784520024791401180120afa006c35d0013217c42680110012003400e913f002e0d3c1b4834506b6007c38d80230eca026c88886150f66476c254820e80470044004800d003a44fc1a7810317ad007e0088bd70012003400e913f002e0d3c1b483450a62101c36e833906b60cec1728691040202043b28fc50136440488883d70f6609148ed80a90952023437a85130e0240d443b804280230034004801d227e09bc8578009001a007489f826f05460d6c3ee8af10136440488887b3048a476c254809f041e))) (q (ReplayFast.packedGroup 6 0x234465d8e2305ae257c65c831306220bac208816e80af0004001833105ca008c29f87070a6200746f1862b0b6e015c289857913ae27644e88999135a30fc86e807880af016402b808b123a1ebc0358f5105c20e0c2fd402380060004298801d1bc618ac3b282e50662008c1fb8d8502c2019c1eb85471ab5019e1fe808b00af1eb404340238002005400185311bc618ac19882e50d462f5c007834500460f5c2a3858307aa01a44688833024e0e646ba40238002000c25a80590a620cc417286a317ae16dc03383fd0b62022c29d85730046144c0c880190af2421466089d70cb60f8c1f5899903fe33c412c842f044224dc1a84015800230ca001c407000300d400a800300ae000440484251fca0b7200ac035002a00740008077000600ac03740779c8e203200ac0150002015c0018fe51201005601a884d00ae000c7f28015101a01dc404800123c20d9c17c40158006015c7f2801d0f2600ac000885f002a188c03d8579101a274448a82c7012d01ee311858500ae000400183970baa203404b82c70ca2256c4e8897f043a3ec47d9848310390056001805710522a04126801502d600ea03bc80900022b0c3878ab880af00d4000807700ae026a03bc0010006202487c82d910be00ac077809a808f1c9c023407183f20ebc467406f8002000c8a0921700b2030482c803280af000c015800100b20f9200bc02b00ae344400b406d856a0aba003c14f000d002600480b880d74864003406980120b8a032c0090845018e409800680c3037c003400f801e001a02dc3db000d01661ba8006809f0f74003403f81ce001a01dcbdb000d00de004837280670cdc003402d80120362015c3cd000d006e1c3800680230e240034005866a001a000c0071002000c0008011000a001c1c483cd036631a41fd8f9f20b2018c19b842d01ce075c00d4005800e000400880030056076c0028656805700042094011800e00ac000c00100b6001c0008005013e2832000c007001e01ec0038003079a217c4268803001e1e4c404806503de134c0008585002215e40dd802d13a10046003858500060f342ea8199005a1dac4e889788003001c00183cd05fe072c00788030712217c426880909a620e47f2806903de01943808793068620744eb89d113b6257c65c8985002206ec0198001231a2d146c18a1c80031c3c58681ab00022cfa019c0070a8a020406f8682804b001c1e683b2800720340128037000621340194037806a001c012804f000e000c01b8196804b203401d802500062134472403b806a001c0078657006f21340014025800e20040019109109a0afa001c03500060094134880880672b241b78ae68057003c32b4025800e20040018657000e009400180051201009600380250006200433b8656804b001c40082bf0007001c0018033101a391c002880910020502001c85f005600d44068025006600dc03d800323c2025c00e806b0c5600ec2bc881d0ed6066201dc80d122a275c4e88cb9187e0af4684803b06ce2c32001c033004a00ac01a803700f60bfc406835b003a160403e803f0376000c3cc883900b20f8c6c983bb0a32274461f88090132018202cccc100ca2022001c02b006a00dc00e880d06b600cc012858100fa01ec01f81bb00d20bfc038806d00b214ac29b806f03ae023c001814901ea45e40e281c70c0e364c2fa83bb0026202442989d703de01841ab83e919723bc4588406f80e200ac01a8037003a20341ad8033004a160403e81bb00b214dc295872700da01dc33d800300dd01de0038071005600d401b801d101a0d6c01980250b0201f403d803f0376016429b852b0e4e01a406f806f01ea45e43038077002620244eb89d103de018465c8c3f142e28fc588406f800e05240a58427066e098437b405980e20bfc01587270fce14bc2b28091006e100c406835b00d200cc012801d0b0201f4037829f00da00d403d803f0106075c0478003029245e409f86070bea0164009880913b63a540f7400380f600fc0638291002605d400189d10c0e0d5c63b408f800e037c84e814881071c9c00a842b047a3e6416f83e32236028c30385f5106632fc0094071800e00ac01a8033004a00dc03d880d06b600742c0807d007e01a439383db00e21084125865305a6084417d80c7011e04f411e86f50492105405f848507c607240e085f500062d4c22e81ba80e3001c1ed82ff0fce15f404a91ff054232bc0ec849100e101f600382ff0e4e066471880e703b20e540a487bf0c1900de003802b006a0094019880d06b612d4002801d0a3a00dc3d48082806f20340198097012601ac31591e1122a00fc2bc89d713a2276c4af8cb9187e261401b82bd061600ec352836700fa41ac58840838e4e020c04e849f1d81027600382ff0e4e14941ed80691a963ca426882610fce0cdc0718e308107001c17f87270a4a00d48b982fb145e020c24f876309021f84273408389ca1f8427a4025800e2004003880d00660094723804f800a016a012c85f101a00cc0278093005600d41ad806905fe1c9c041804b02be009400e83d300d6332c00a809d070a42a204ec3d30bce174c2d884ab2256000c0e187c081231ecc2b787e681072034019804f005624543048007101a01ac76184a5012600d48f0835b00d20bfc393808301ea20a404881c5215206e42a28395195e) (q (ReplayFast.packedGroup 6 0x20744eb800907ee003403a40098002257c0048513131a001c172801d1bc6002c08b913f0a7d00360018001003a378c311881d13a230fc4eb8cb900b2002c00683d71c360a3c24287991a95003602c800b10520b12004c003000200746f180050c46002c021811d03d1001e0018001003a002c0b08043023a00245eb82e50eda378c00286230dba001c1eb8d4f03ee256a003c0010006005400e800b02c2010c08e83f7107614fc0048bd70f520b943ba87770eda1dac02c8de3000a188c2c286dd10be0b1400b85310a761d94324865112b62584623895f01120e9c61f89251276260415a8355127e26d441a85fd0d2e231423f84f303aa10e4111400590be0004001801503662f5c00e8de30a6218ac006811d000a0f5c2a38d4f12be01a2002c00100060054006801d000a0f4c1a285311bc60fdc08e862b036600642878bd705ca001c29f83630e26132c28980250eca03f41f483a11dda26244ad89d10d7639d402b85870b1207e415940078006000400680050096007408e853105ca378c005872700360bfc039804904ea3c9c2f281f520dd001600080030a6200746f1800d023a18ac0d980190a1e2f5c092800507ae160c01089f6800b000c0008011024a0074006811d07ee14c41728de30016003c29f80510e26132c28987a900461bfc8a18005004e001c0ec85cb0289009e00587a91c6236ec3b1850120b20152002c00b0f5200fc00280611b7607cc28080548047002c3d4801100320a243b487630a0238c43bf805b007e416c019400f800600042db8531003a378c006862b036600642878bd70016094403980491e4e144c2f2804713ae27444ed876501fa241461f898507d22f6482a8e251dbe0f7c2c48909006e0b6a006c0010006005400e8de30a6218ac0d980190a1e2f5c172800f068a00341eb854712ce32e4034400d800600041728019001e0d140058725003a378c298862b0366143c5eb8ec30af2275c4e88905187e008c29f8363001a009c3b2400d803a002c51f800d1d21008e0018001036600645eb801d1bc614c4315800b1d8615e44e88c3f0a1e129439280470eca347c5ec400f80020054001800b0e4a00746f185310c5606cc2878bd7024a0044007803907ae151c2c18069004232e46a285bd018e121400f802b00661bec0f685b2803f000400185830c56143c3b280fd19921aec4f1401990be000400182e5003a378c00585310c5600641fb811d003e012c192853f0e26132c289803d0ed63c9c4eb898d12be337200fc0030002007400c811d07ee14c402c82e51bc6002c89f853f0e26132c289804d1c62060401f804f006500660018001003a378c298862b0016011404f89d713b60d144c2801907ae151c847401980160234020400b909a00d442f8003002a000400582e517ae14c400c8397005600746f182c712b6274479383ab0eee00c200cc00100060054172800b0a62187c5eb865100321d0c19886a30eca00746f18585016639cc01d83f7004614fc00f812500520f5c1ea849919763bc405a8e230539007e00080150006378c2c287650a62194430f82e50d460d14016801f0e6223441ce862c80530e6c0314023800200540018bd70a62378c01d83f70b0a194430f82e50d46003c00f81f1068a257c468802305ce3ec40f483130622115c01482b707fa1ddc4a1808b139e14ec279403b8002000c00a82e50c92257c00f402d8002005400187650ca2187c17287a30f4a00ec3bb8775005a017c41989e313d2274c4c284df1871017e00a800306aa06740e98d748077000400180150f4a1e8c17287070ca2187c3518df9223e275c4e889e3131a24947118833183a030c03882ac805b0004001801505ca1ddc3ba802d13c627a44e989851cbe01fc036402d800600543ba87771c4620cc2a081a306aa276c0e983bc803300040018bd70a26006484240238002000c00a8bd70a62194430f82e50d460f5c2c5801f197632e44688e19016a341c188849305660b544a583650ad6324464581348017217c00a800100060b945eb83310a62002c00e8de30c56008c4f183d513a60f5c0128578804700040158023010a009401d856707ad008e00080030662144c0c880190af23f444ec83e3135a103c1d8400b8002000c00a853106620b943518bd70eca008c28780fd003a378c01684b5001614fc383822700ce27944f183d5133223444e98d670dd6161c02b87a3086100b60008003002a378c31583e905ca1a8c1fb811d0e0a3614276823f241e106406687770b120f140f38213055e228c71289e513d2257c4c285a50d4200b2005c001000600542988de30c560b9435184b5001e0d14035806f13ca278c4f4895f120a23444e989851b863c9c1d58db500ae017c35f839112a2169411582e9001501be00080030c560fa41728e2320ce20c43d286e504b20a5c4a8805713ae276c4af8905130a355484f81290256169422f800a80af000400182e50756015a035c0010006005431582e50d46033419f806713ca278c4f4899911a2274c4c280570d420e4479e829680cf000c000801505ca1a8c19f80cd07d2388c8338833052e096449b805713ae266446883bf0876325a02bc001000600541728dc31b6a0792011c003002a00043b2853106620b943518bd7067200746f1862b004614fc920805707ae151c2c183d500d2) (ReplayFast.packedGroup 3 0xc00081b6800700d442f884d0002000c005801d0a8e14c400383d70012143c6f180050c4616141728bd7028e00ec24c911f01da0fbc4b3898113c60172005c85f00060004004800505ca00746f1853100160fdc324895f13ae004a005c003000214c400480070a1e00746f180050c461614172800b1d86213428985e517ae435c017865104be2744187830d14ca1e843cf8c3f09de3894029400990be00040018015000e05844268bd705ca1dd43bb876d0a1e00746f180050c46161400586dd0a62194401d806507ee257c76183d7003e07dc1cb89d10061001e0018001000e00746f180050c46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458786 : (runProg 6 (evenMask 217) (s2458786,get4 s2458786 0) p2458786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1401 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h44 h56 h58 h59 h61 h96 h122 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458786 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R u122 (R u121 Z2981 121) 122),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z860,Z3912,Z860,Z860⟩,(R u96 Z1567 96),(R Z2300 u61 61)⟩,⟨⟨(R u7 Z297 7),Z3353,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R Z1025 u5 5),Z3988,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1744,Z2427⟩,⟨⟨Z493,Z3572,Z493,Z493⟩,⟨Z1212,Z4058,Z1212,Z1212⟩,Z1886,Z2647⟩,⟨⟨(R u6 Z644 6),Z3759,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1409,(R Z4136 u56 56),Z1409,Z1409⟩,Z2062,Z2784⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,(R Z3932 u56 56),Z898,Z898⟩,(R u128 (R u96 Z1626 96) 128),Z2333⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3413,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1056 u69 69),(R Z4007 u56 56),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1777,Z2483⟩,⟨⟨Z525,Z3611,Z525,Z525⟩,⟨Z1280,Z4075,Z1280,Z1280⟩,(R u6 Z1925 6),Z2677⟩,⟨⟨Z686,Z3793,Z686,Z686⟩,⟨Z1440,Z4152,Z1440,Z1440⟩,(R (R Z2141 u44 44) u58 58),Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u128 Z3292 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,Z3955,Z935,Z935⟩,(R u1 Z1659 1),Z2361⟩,⟨⟨(R u65 Z399 65),Z3458,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1102 70),Z4024,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1821 u44 44),Z2554⟩,⟨⟨Z568,Z3663,Z568,Z568⟩,⟨Z1330,Z4104,Z1330,Z1330⟩,(R u7 Z1968 7),Z2699⟩,⟨⟨(R u71 Z726 71),Z3837,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1488,(R (R Z2194 u44 44) u59 59),Z2846⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u128 Z3311 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z980,(R Z3972 u56 56),Z980,Z980⟩,Z1715,Z2398⟩,⟨⟨Z451,Z3510,Z451,Z451⟩,⟨(R u71 Z1148 71),Z4041,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1848,Z2597⟩,⟨⟨Z612,Z3712,Z612,Z612⟩,⟨Z1379,Z4120,Z1379,Z1379⟩,(R u71 Z2004 71),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u1 Z795 1),Z3881,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1532,Z2257,(R u128 Z2899 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z872,Z3918,Z872,Z872⟩,Z1572,Z2306⟩,⟨⟨(R u71 Z303 71),Z3375,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1034,Z3994,Z1034,Z1034⟩,Z1749,Z2432⟩,⟨⟨Z501,Z3581,Z501,Z501⟩,⟨(R u57 Z1226 57),Z4062,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1895,Z2655⟩,⟨⟨(R u6 Z651 6),Z3775,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u96 Z1413 96),Z4140,(R u96 Z1413 96),(R u96 Z1413 96)⟩,(R u57 Z2074 57),Z2788⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u128 Z3198 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z909,Z3936,Z909,Z909⟩,(R u128 (R u96 Z1632 96) 128),Z2340⟩,⟨⟨Z368,Z3424,Z368,Z368⟩,⟨(R u6 Z1067 6),Z4011,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1784,(R u57 Z2497 57)⟩,⟨⟨Z530,Z3632,Z530,Z530⟩,⟨(R Z1292 u58 58),Z4080,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1940 70),Z2681⟩,⟨⟨(R u7 Z695 7),Z3803,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1453 u61 61),Z4156,(R Z1453 u61 61),(R Z1453 u61 61)⟩,Z2156,Z2833⟩⟩,⟨⟨⟨Z163,(R u128 (R u96 Z3297 96) 128),Z163,Z163⟩,⟨Z945,Z3959,Z945,Z945⟩,(R u65 Z1679 65),Z2380⟩,⟨⟨Z424,Z3473,Z424,Z424⟩,⟨(R u7 Z1116 7),(R Z4028 u56 56),(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1827,(R Z2566 u58 58)⟩,⟨⟨Z576,Z3677,Z576,Z576⟩,⟨(R Z1346 u59 59),Z4108,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u7 Z1976 7),Z2704⟩,⟨⟨(R u71 Z732 71),Z3854,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1500,Z2203,Z2853⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3320,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z993,Z3976,Z993,Z993⟩,Z1721,Z2409⟩,⟨⟨Z460,Z3519,Z460,Z460⟩,⟨(R u71 Z1155 71),Z4045,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1852,(R Z2616 u59 59)⟩,⟨⟨Z619,Z3718,Z619,Z619⟩,⟨Z1389,Z4124,Z1389,Z1389⟩,Z2022,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3885,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1547,Z2262,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,Z3923,Z882,Z882⟩,Z1578,(R Z2324 u105 105)⟩,⟨⟨(R u71 Z311 71),Z3382,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1041,Z3999,Z1041,Z1041⟩,Z1758,Z2439⟩,⟨⟨Z507,Z3589,Z507,Z507⟩,⟨(R u57 Z1234 57),Z4067,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1905,Z2662⟩,⟨⟨(R u70 Z664 70),Z3782,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u96 Z1419 96),Z4144,(R u96 Z1419 96),(R u96 Z1419 96)⟩,(R u57 Z2081 57),Z2800⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z923,Z3943,Z923,Z923⟩,(R u1 Z1644 1),Z2345⟩,⟨⟨(R u1 Z377 1),Z3433,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1077 6),Z4015,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1795,(R u57 Z2505 57)⟩,⟨⟨(R Z551 u44 44),Z3642,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u122 Z1308 122),Z4084,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R u70 Z1947 70),Z2685⟩,⟨⟨(R u7 Z703 7),Z3816,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4160,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2161,Z2837⟩⟩,⟨⟨⟨Z189,(R u128 (R u96 Z3303 96) 128),Z189,Z189⟩,⟨Z951,Z3963,Z951,Z951⟩,Z1696,Z2385⟩,⟨⟨Z433,Z3485,Z433,Z433⟩,⟨(R u7 Z1126 7),Z4032,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1832,Z2583⟩,⟨⟨Z580,Z3696,Z580,Z580⟩,⟨(R (R Z1370 u89 89) u123 123),Z4112,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u71 Z1991 71),Z2713⟩,⟨⟨Z746,Z3873,Z746,Z746⟩,(R u96 Z1510 96),(R (R Z2219 u105 105) u123 123),Z2857⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3327,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1001,Z3980,Z1001,Z1001⟩,Z1727,Z2413⟩,⟨⟨Z472,Z3546,Z472,Z472⟩,⟨Z1190,Z4049,Z1190,Z1190⟩,(R Z1874 u5 5),Z2630⟩,⟨⟨(R Z628 u69 69),Z3733,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1400 u32 32),(R Z4128 u56 56),(R Z1400 u32 32),(R Z1400 u32 32)⟩,Z2042,Z2761⟩,⟨⟨(R u65 Z830 65),Z3903,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1553,Z2269,(R u122 (R u121 Z2973 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3158,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3927,Z894,Z894⟩,(R u128 (R u96 Z1620 96) 128),Z2329⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3388,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),Z4003,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1769,(R Z2459 u64 64)⟩,⟨⟨Z516,Z3602,Z516,Z516⟩,⟨Z1272,Z4071,Z1272,Z1272⟩,(R u6 Z1918 6),(R Z2673 u56 56)⟩,⟨⟨(R u70 Z676 70),Z3787,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1429,Z4148,Z1429,Z1429⟩,Z2124,Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u128 Z3245 128),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z928,Z3947,Z928,Z928⟩,(R u1 Z1653 1),Z2356⟩,⟨⟨(R u1 Z385 1),Z3443,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1093 70),Z4020,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1802,Z2545⟩,⟨⟨Z557,Z3654,Z557,Z557⟩,⟨Z1322,Z4088,Z1322,Z1322⟩,Z1952,Z2692⟩,⟨⟨(R u71 Z717 71),Z3824,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R (R Z1480 u89 89) u125 125),(R Z4164 u56 56),(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,Z2181,Z2841⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u128 Z3307 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z976,Z3967,Z976,Z976⟩,Z1704,Z2390⟩,⟨⟨Z442,Z3500,Z442,Z442⟩,⟨(R u71 Z1139 71),Z4037,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1839,(R u122 Z2587 122)⟩,⟨⟨(R Z601 u5 5),Z3706,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1374 u89 89) u123 123),Z4116,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u71 Z1999 71),(R Z2726 u61 61)⟩,⟨⟨(R u96 Z777 96),Z3877,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1516,Z2250,(R u128 Z2890 128)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3335,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z1013,Z3984,Z1013,Z1013⟩,Z1736,Z2421⟩,⟨⟨Z478,Z3566,Z478,Z478⟩,⟨(R u96 Z1200 96),Z4054,(R u96 Z1200 96),(R u96 Z1200 96)⟩,Z1880,(R Z2643 u113 113)⟩,⟨⟨(R u6 Z635 6),Z3746,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1404,Z4132,Z1404,Z1404⟩,Z2051,(R Z2776 u56 56)⟩,⟨⟨Z849,Z3907,Z849,Z849⟩,(R u96 Z1563 96),Z2276,(R u122 (R u121 Z2977 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u122 (R u121 Z2982 121) 122),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z863,Z3915,Z863,Z863⟩,(R u96 Z1569 96),(R Z2301 u61 61)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3359,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R Z1027 u5 5),Z3991,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1745,Z2429⟩,⟨⟨Z495,Z3574,Z495,Z495⟩,⟨(R u57 Z1220 57),(R Z4059 u56 56),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1889,Z2649⟩,⟨⟨(R u6 Z647 6),Z3760,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1410,Z4137,Z1410,Z1410⟩,(R u57 Z2067 57),Z2785⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3183 u58 58) u61 61),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z902,Z3933,Z902,Z902⟩,(R u96 Z1627 96),Z2335⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3415,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,(R Z4008 u56 56),Z1057,Z1057⟩,Z1778,(R u57 Z2490 57)⟩,⟨⟨Z526,Z3613,Z526,Z526⟩,⟨Z1281,Z4076,Z1281,Z1281⟩,Z1926,Z2678⟩,⟨⟨(R u7 Z688 7),Z3795,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R Z1450 u61 61),Z4153,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R Z2142 u58 58),Z2823⟩⟩,⟨⟨⟨Z141,(R u128 (R u96 Z3294 96) 128),Z141,Z141⟩,⟨Z937,Z3956,Z937,Z937⟩,Z1661,Z2362⟩,⟨⟨(R u65 Z405 65),Z3469,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z4025,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1823 u44 44),(R Z2562 u58 58)⟩,⟨⟨Z569,Z3665,Z569,Z569⟩,⟨Z1334,Z4105,Z1334,Z1334⟩,(R u7 Z1971 7),Z2700⟩,⟨⟨(R u71 Z727 71),Z3839,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1490,(R (R Z2195 u44 44) u59 59),Z2847⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3317,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z981,Z3973,Z981,Z981⟩,Z1716,Z2399⟩,⟨⟨Z453,Z3512,Z453,Z453⟩,⟨(R u71 Z1150 71),Z4042,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1849,Z2600⟩,⟨⟨Z613,Z3713,Z613,Z613⟩,⟨Z1383,Z4121,Z1383,Z1383⟩,Z2005,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u1 Z798 1),Z3882,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1534,Z2258,(R u128 Z2900 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z873,Z3919,Z873,Z873⟩,Z1573,Z2311⟩,⟨⟨(R u71 Z308 71),Z3376,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1035,Z3995,Z1035,Z1035⟩,Z1751,Z2433⟩,⟨⟨Z503,Z3582,Z503,Z503⟩,⟨(R u57 Z1229 57),Z4063,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1900 u69 69),Z2656⟩,⟨⟨(R u6 Z653 6),Z3776,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u96 Z1414 96),Z4141,(R u96 Z1414 96),(R u96 Z1414 96)⟩,(R u57 Z2076 57),Z2790⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3211,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,Z3938,Z913,Z913⟩,(R u128 (R u96 Z1633 96) 128),Z2341⟩,⟨⟨(R u1 Z370 1),Z3425,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z4012,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1786,(R u57 Z2499 57)⟩,⟨⟨Z533,Z3633,Z533,Z533⟩,⟨(R Z1293 u58 58),Z4081,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1941 70),Z2682⟩,⟨⟨(R u7 Z697 7),Z3805,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1454 u61 61),Z4157,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u122 Z2157 122),Z2834⟩⟩,⟨⟨⟨Z164,(R u128 Z3298 128),Z164,Z164⟩,⟨Z947,Z3960,Z947,Z947⟩,(R (R Z1687 u105 105) u113 113),Z2381⟩,⟨⟨Z425,Z3477,Z425,Z425⟩,⟨(R u7 Z1118 7),Z4029,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1828,(R Z2567 u58 58)⟩,⟨⟨Z577,Z3689,Z577,Z577⟩,⟨(R Z1348 u59 59),(R Z4109 u56 56),(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u7 Z1977 7),Z2706⟩,⟨⟨Z735,Z3861,Z735,Z735⟩,(R Z1502 u32 32),Z2205,Z2854⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3321,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z998,Z3977,Z998,Z998⟩,Z1722,Z2410⟩,⟨⟨Z463,Z3521,Z463,Z463⟩,⟨(R u71 Z1156 71),Z4046,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1858,(R Z2618 u59 59)⟩,⟨⟨Z622,Z3719,Z622,Z622⟩,⟨Z1390,Z4125,Z1390,Z1390⟩,(R Z2034 u56 56),Z2753⟩,⟨⟨Z814,Z3895,Z814,Z814⟩,Z1549,Z2264,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 (R u122 Z3089 122) 128),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z3924,Z884,Z884⟩,Z1579,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z312 71),Z3384,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1043,Z4000,Z1043,Z1043⟩,Z1760,Z2450⟩,⟨⟨Z510,Z3591,Z510,Z510⟩,⟨(R u57 Z1235 57),Z4068,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1909 6),Z2663⟩,⟨⟨(R u70 Z667 70),Z3783,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u96 Z1420 96),Z4145,(R u96 Z1420 96),(R u96 Z1420 96)⟩,(R u57 Z2083 57),Z2801⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z924,Z3944,Z924,Z924⟩,(R u1 Z1647 1),Z2346⟩,⟨⟨(R u1 Z379 1),Z3434,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z4016,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1798,(R u57 Z2506 57)⟩,⟨⟨(R Z552 u44 44),Z3644,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1312,Z4085,Z1312,Z1312⟩,(R u70 Z1949 70),Z2686⟩,⟨⟨(R u7 Z704 7),Z3817,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4161,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,(R u122 Z2163 122),Z2838⟩⟩,⟨⟨⟨Z190,(R u128 Z3304 128),Z190,Z190⟩,⟨Z972,Z3964,Z972,Z972⟩,Z1698,Z2387⟩,⟨⟨Z434,Z3488,Z434,Z434⟩,⟨(R u7 Z1127 7),Z4033,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1833,(R u122 Z2584 122)⟩,⟨⟨Z584,Z3697,Z584,Z584⟩,⟨(R (R Z1371 u89 89) u123 123),Z4113,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,(R u71 Z1993 71),(R Z2721 u61 61)⟩,⟨⟨Z752,Z3874,Z752,Z752⟩,(R u96 Z1511 96),(R (R Z2220 u105 105) u123 123),Z2858⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3328,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1002,Z3981,Z1002,Z1002⟩,Z1730,Z2415⟩,⟨⟨Z473,Z3550,Z473,Z473⟩,⟨(R u96 Z1194 96),Z4051,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R Z1875 u5 5),Z2639⟩,⟨⟨(R Z630 u69 69),Z3735,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R Z1401 u32 32),Z4129,(R Z1401 u32 32),(R Z1401 u32 32)⟩,Z2043,Z2762⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3904,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1555 u32 32),Z2270,(R u122 (R u121 Z2974 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3178,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z3928,Z895,Z895⟩,(R u128 (R u96 Z1622 96) 128),Z2330⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3390,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),Z4004,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1773,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z519,Z3603,Z519,Z519⟩,⟨Z1274,Z4072,Z1274,Z1274⟩,(R u6 Z1921 6),Z2674⟩,⟨⟨(R u70 Z677 70),Z3789,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1433,(R Z4149 u56 56),Z1433,Z1433⟩,Z2126,Z2817⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u128 Z3246 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z929,Z3948,Z929,Z929⟩,(R u1 Z1655 1),Z2357⟩,⟨⟨(R u1 Z386 1),Z3445,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1095 70),Z4021,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1805,Z2547⟩,⟨⟨Z560,Z3656,Z560,Z560⟩,⟨Z1325,Z4089,Z1325,Z1325⟩,Z1958,Z2693⟩,⟨⟨(R u71 Z720 71),Z3830,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1481,Z4165,Z1481,Z1481⟩,Z2185,Z2843⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u128 (R u96 Z3308 96) 128),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z977,Z3968,Z977,Z977⟩,Z1705,Z2392⟩,⟨⟨Z443,Z3501,Z443,Z443⟩,⟨(R u71 Z1142 71),Z4038,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1841,(R Z2590 u113 113)⟩,⟨⟨(R Z602 u5 5),Z3707,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1375,Z4117,Z1375,Z1375⟩,(R u71 Z2000 71),Z2729⟩,⟨⟨(R u96 Z784 96),Z3878,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1518 96),Z2251,(R u128 Z2893 128)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3337,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1017,Z3985,Z1017,Z1017⟩,Z1741,Z2422⟩,⟨⟨Z481,Z3568,Z481,Z481⟩,⟨Z1202,Z4055,Z1202,Z1202⟩,Z1881,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u6 Z638 6),Z3756,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u96 Z1406 96),Z4133,(R u96 Z1406 96),(R u96 Z1406 96)⟩,Z2054,Z2780⟩,⟨⟨Z854,Z3908,Z854,Z854⟩,(R u96 Z1564 96),Z2283,(R u122 (R u121 Z2978 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u122 Z2998 122),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z866,Z3916,Z866,Z866⟩,(R u96 Z1570 96),(R Z2302 u61 61)⟩,⟨⟨(R u71 Z301 71),Z3372,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1028 u5 5),Z3992,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1746,Z2430⟩,⟨⟨Z496,Z3575,Z496,Z496⟩,⟨(R u57 Z1223 57),Z4060,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1890,Z2650⟩,⟨⟨(R u6 Z648 6),Z3762,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1411,Z4138,Z1411,Z1411⟩,(R u57 Z2070 57),Z2786⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3184 u58 58) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z3934,Z905,Z905⟩,(R u128 (R u96 Z1628 96) 128),Z2336⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3417,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1063 6),Z4009,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1780,(R u57 Z2493 57)⟩,⟨⟨Z527,Z3620,Z527,Z527⟩,⟨Z1283,Z4078,Z1283,Z1283⟩,(R u70 Z1935 70),Z2679⟩,⟨⟨(R u7 Z691 7),Z3797,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1451 u61 61),(R Z4154 u56 56),(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2143 u44 44) u58 58),Z2824⟩⟩,⟨⟨⟨Z161,(R u128 Z3295 128),Z161,Z161⟩,⟨Z939,Z3957,Z939,Z939⟩,(R u65 Z1670 65),Z2363⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3470,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1105,Z4026,Z1105,Z1105⟩,(R Z1825 u44 44),(R Z2563 u58 58)⟩,⟨⟨Z574,Z3668,Z574,Z574⟩,⟨(R Z1344 u59 59),Z4106,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u7 Z1973 7),Z2701⟩,⟨⟨(R u71 Z729 71),Z3840,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1491,(R Z2196 u59 59),Z2849⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3318,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z986,Z3974,Z986,Z986⟩,Z1718,Z2401⟩,⟨⟨Z454,Z3515,Z454,Z454⟩,⟨(R u71 Z1152 71),Z4043,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1850,Z2601⟩,⟨⟨Z616,Z3715,Z616,Z616⟩,⟨Z1384,Z4122,Z1384,Z1384⟩,Z2011,(R Z2750 u125 125)⟩,⟨⟨(R u1 Z802 1),Z3883,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1545,Z2259,(R u128 Z2903 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3920,Z875,Z875⟩,Z1575,Z2317⟩,⟨⟨(R u71 Z309 71),Z3378,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1037,Z3996,Z1037,Z1037⟩,Z1752,Z2434⟩,⟨⟨Z504,Z3583,Z504,Z504⟩,⟨(R u57 Z1231 57),Z4065,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1901 u69 69),Z2657⟩,⟨⟨Z656,Z3778,Z656,Z656⟩,⟨Z1415,Z4142,Z1415,Z1415⟩,(R u57 Z2078 57),Z2791⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3231,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z3939,Z916,Z916⟩,(R u96 Z1634 96),Z2342⟩,⟨⟨(R u1 Z373 1),Z3427,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),Z4013,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1789,(R u57 Z2502 57)⟩,⟨⟨Z539,Z3635,Z539,Z539⟩,⟨(R Z1294 u58 58),Z4082,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1944 70),Z2683⟩,⟨⟨(R u7 Z700 7),Z3806,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1462,(R Z4158 u56 56),Z1462,Z1462⟩,(R u122 Z2159 122),Z2835⟩⟩,⟨⟨⟨Z187,(R u128 (R u96 Z3299 96) 128),Z187,Z187⟩,⟨Z949,Z3961,Z949,Z949⟩,Z1693,Z2382⟩,⟨⟨Z427,Z3479,Z427,Z427⟩,⟨(R u7 Z1122 7),Z4030,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1829,(R u122 Z2578 122)⟩,⟨⟨Z578,Z3690,Z578,Z578⟩,⟨Z1356,Z4110,Z1356,Z1356⟩,(R u7 Z1978 7),Z2707⟩,⟨⟨Z739,Z3866,Z739,Z739⟩,(R u96 Z1508 96),Z2214,Z2855⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3323,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z999,Z3978,Z999,Z999⟩,Z1724,Z2411⟩,⟨⟨Z468,Z3522,Z468,Z468⟩,⟨Z1158,Z4047,Z1158,Z1158⟩,Z1860,(R Z2620 u59 59)⟩,⟨⟨Z625,Z3721,Z625,Z625⟩,⟨Z1391,Z4126,Z1391,Z1391⟩,Z2038,Z2758⟩,⟨⟨(R u65 Z821 65),Z3899,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1550,Z2267,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 (R u122 Z3090 122) 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z886,Z3925,Z886,Z886⟩,Z1586,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 Z313 71),Z3385,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1045,Z4001,Z1045,Z1045⟩,Z1763,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨Z512,Z3593,Z512,Z512⟩,⟨Z1269,Z4069,Z1269,Z1269⟩,(R u6 Z1912 6),Z2667⟩,⟨⟨(R u70 Z668 70),Z3784,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1421,Z4146,Z1421,Z1421⟩,Z2086,Z2804⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3236 u59 59) u64 64),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z925,Z3945,Z925,Z925⟩,(R u1 Z1649 1),Z2348⟩,⟨⟨(R u1 Z382 1),Z3437,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1089 70),Z4017,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1799,Z2541⟩,⟨⟨(R Z553 u44 44),Z3645,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u122 Z1315 122),(R Z4086 u56 56),(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u70 Z1950 70),Z2689⟩,⟨⟨(R u7 Z706 7),Z3818,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1478 u125 125),(R Z4162 u56 56),(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R Z2165 u105 105),Z2839⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u128 (R u96 Z3305 96) 128),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z973,Z3965,Z973,Z973⟩,Z1699,Z2388⟩,⟨⟨Z437,Z3489,Z437,Z437⟩,⟨(R u7 Z1129 7),Z4034,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1836,(R u122 Z2585 122)⟩,⟨⟨Z590,Z3701,Z590,Z590⟩,⟨(R (R Z1372 u89 89) u123 123),Z4114,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u71 Z1994 71),(R Z2722 u61 61)⟩,⟨⟨(R Z760 u32 32),Z3875,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1512,(R Z2221 u123 123),Z2886⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3331,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1003,Z3982,Z1003,Z1003⟩,Z1731,Z2419⟩,⟨⟨Z474,Z3563,Z474,Z474⟩,⟨Z1196,Z4052,Z1196,Z1196⟩,(R Z1876 u5 5),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z631 u69 69),Z3737,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u96 Z1402 96),Z4130,(R u96 Z1402 96),(R u96 Z1402 96)⟩,Z2048,Z2770⟩,⟨⟨Z845,Z3905,Z845,Z845⟩,(R u96 Z1561 96),Z2272,(R u122 (R u121 Z2975 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z3929,Z896,Z896⟩,(R u128 (R u96 Z1623 96) 128),Z2331⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3410,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z4005,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1774,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨Z521,Z3606,Z521,Z521⟩,⟨Z1275,(R Z4073 u56 56),Z1275,Z1275⟩,(R u6 Z1923 6),Z2675⟩,⟨⟨(R u70 Z679 70),Z3791,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1434,Z4150,Z1434,Z1434⟩,(R (R Z2138 u44 44) u58 58),Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u128 Z3247 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z931,Z3949,Z931,Z931⟩,(R u1 Z1656 1),Z2359⟩,⟨⟨Z391,Z3446,Z391,Z391⟩,⟨(R u70 Z1099 70),Z4022,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1811,Z2548⟩,⟨⟨Z564,Z3658,Z564,Z564⟩,⟨Z1327,Z4102,Z1327,Z1327⟩,(R u7 Z1965 7),Z2695⟩,⟨⟨(R u71 Z721 71),Z3833,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1486,Z4166,Z1486,Z1486⟩,(R (R Z2191 u44 44) u59 59),Z2844⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u128 (R u96 Z3309 96) 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z978,Z3969,Z978,Z978⟩,Z1707,Z2394⟩,⟨⟨Z448,Z3508,Z448,Z448⟩,⟨(R u71 Z1144 71),Z4039,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1846,Z2594⟩,⟨⟨Z609,Z3708,Z609,Z609⟩,⟨Z1377,Z4118,Z1377,Z1377⟩,(R u71 Z2002 71),Z2736⟩,⟨⟨Z787,Z3879,Z787,Z787⟩,(R u96 Z1519 96),Z2253,(R u128 Z2894 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3339,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1019,Z3986,Z1019,Z1019⟩,Z1742,Z2424⟩,⟨⟨Z484,Z3569,Z484,Z484⟩,⟨(R u96 Z1204 96),Z4056,(R u96 Z1204 96),(R u96 Z1204 96)⟩,Z1883,(R Z2645 u123 123)⟩,⟨⟨(R u6 Z641 6),Z3757,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u96 Z1407 96),Z4134,(R u96 Z1407 96),(R u96 Z1407 96)⟩,Z2059,Z2782⟩,⟨⟨Z856,Z3909,Z856,Z856⟩,(R u96 Z1565 96),(R Z2297 u61 61),(R u122 (R u121 Z2979 121) 122)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3052,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,Z3917,Z868,Z868⟩,Z1571,Z2304⟩,⟨⟨(R u71 Z302 71),Z3373,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1032,Z3993,Z1032,Z1032⟩,Z1748,Z2431⟩,⟨⟨Z500,Z3579,Z500,Z500⟩,⟨(R u57 Z1225 57),Z4061,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1892,Z2651⟩,⟨⟨(R u6 Z650 6),Z3763,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u96 Z1412 96),Z4139,(R u96 Z1412 96),(R u96 Z1412 96)⟩,(R u57 Z2072 57),Z2787⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u128 (R u122 Z3196 122) 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z3935,Z907,Z907⟩,(R u128 (R u96 Z1629 96) 128),Z2339⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3422,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1065 6),Z4010,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1783,(R u57 Z2496 57)⟩,⟨⟨Z528,Z3623,Z528,Z528⟩,⟨(R Z1291 u58 58),Z4079,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1938 70),Z2680⟩,⟨⟨(R u7 Z694 7),Z3801,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1452 u61 61),Z4155,(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R u122 Z2155 122),(R Z2829 u56 56)⟩⟩,⟨⟨⟨Z162,(R u128 Z3296 128),Z162,Z162⟩,⟨Z942,Z3958,Z942,Z942⟩,(R u65 Z1673 65),Z2365⟩,⟨⟨Z421,Z3472,Z421,Z421⟩,⟨Z1110,Z4027,Z1110,Z1110⟩,Z1826,(R Z2565 u58 58)⟩,⟨⟨Z575,Z3670,Z575,Z575⟩,⟨(R Z1345 u59 59),Z4107,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u7 Z1974 7),Z2703⟩,⟨⟨(R u71 Z730 71),Z3841,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1499,Z2201,Z2850⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3319,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z987,Z3975,Z987,Z987⟩,Z1720,Z2404⟩,⟨⟨Z459,Z3517,Z459,Z459⟩,⟨(R u71 Z1153 71),(R Z4044 u56 56),(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1851,(R Z2615 u59 59)⟩,⟨⟨Z618,Z3716,Z618,Z618⟩,⟨Z1385,Z4123,Z1385,Z1385⟩,Z2016,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u1 Z804 1),Z3884,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1546,Z2260,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3922,Z878,Z878⟩,Z1576,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z310 71),Z3380,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1039,Z3997,Z1039,Z1039⟩,Z1754,Z2435⟩,⟨⟨Z506,Z3585,Z506,Z506⟩,⟨(R u57 Z1232 57),Z4066,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R Z1902 u69 69),Z2661⟩,⟨⟨(R u70 Z661 70),Z3780,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u96 Z1418 96),(R Z4143 u56 56),(R u96 Z1418 96),(R u96 Z1418 96)⟩,(R u57 Z2080 57),Z2792⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z919,Z3940,Z919,Z919⟩,Z1640,Z2343⟩,⟨⟨(R u1 Z376 1),Z3428,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),Z4014,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1794,(R u57 Z2503 57)⟩,⟨⟨(R Z549 u44 44),Z3641,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R Z1295 u58 58),Z4083,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1946 70),Z2684⟩,⟨⟨(R u7 Z701 7),Z3811,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1468,Z4159,Z1468,Z1468⟩,(R u122 Z2160 122),Z2836⟩⟩,⟨⟨⟨Z188,(R u128 (R u96 Z3300 96) 128),Z188,Z188⟩,⟨Z950,Z3962,Z950,Z950⟩,Z1695,Z2383⟩,⟨⟨Z431,Z3481,Z431,Z431⟩,⟨(R u7 Z1124 7),Z4031,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1830,(R u122 Z2581 122)⟩,⟨⟨Z579,Z3691,Z579,Z579⟩,⟨Z1365,Z4111,Z1365,Z1365⟩,(R u71 Z1988 71),Z2712⟩,⟨⟨Z743,Z3868,Z743,Z743⟩,(R u96 Z1509 96),(R (R Z2217 u105 105) u123 123),Z2856⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3325,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1000,Z3979,Z1000,Z1000⟩,Z1725,Z2412⟩,⟨⟨Z469,Z3524,Z469,Z469⟩,⟨(R (R Z1187 u32 32) u56 56),Z4048,(R (R Z1187 u32 32) u56 56),(R (R Z1187 u32 32) u56 56)⟩,Z1869,Z2627⟩,⟨⟨(R Z627 u69 69),Z3722,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1395,Z4127,Z1395,Z1395⟩,Z2040,Z2760⟩,⟨⟨(R u65 Z824 65),Z3900,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1552,Z2268,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u122 Z3092 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3926,Z892,Z892⟩,(R u128 (R u96 Z1617 96) 128),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3386,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1048,Z4002,Z1048,Z1048⟩,Z1768,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨Z513,Z3596,Z513,Z513⟩,⟨Z1270,Z4070,Z1270,Z1270⟩,(R u6 Z1915 6),(R Z2670 u56 56)⟩,⟨⟨(R u70 Z674 70),Z3786,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1428,Z4147,Z1428,Z1428⟩,Z2117,Z2805⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3237 u59 59) u61 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z926,Z3946,Z926,Z926⟩,(R u1 Z1650 1),Z2351⟩,⟨⟨(R u1 Z383 1),Z3441,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1091 70),Z4018,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1800,Z2542⟩,⟨⟨Z554,Z3651,Z554,Z554⟩,⟨(R Z1316 u89 89),Z4087,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u70 Z1951 70),Z2690⟩,⟨⟨(R u71 Z714 71),Z3823,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R (R Z1479 u89 89) u125 125),(R Z4163 u56 56),(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2170,Z2840⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u128 (R u96 Z3306 96) 128),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z975,Z3966,Z975,Z975⟩,Z1701,Z2389⟩,⟨⟨Z440,Z3491,Z440,Z440⟩,⟨(R u7 Z1130 7),Z4036,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1837,Z2586⟩,⟨⟨Z599,Z3703,Z599,Z599⟩,⟨(R Z1373 u123 123),Z4115,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u71 Z1997 71),(R Z2725 u61 61)⟩,⟨⟨(R u96 Z771 96),Z3876,(R u96 Z771 96),(R u96 Z771 96)⟩,Z1513,(R (R Z2222 u105 105) u123 123),(R u128 Z2887 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3333,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1004,Z3983,Z1004,Z1004⟩,Z1733,Z2420⟩,⟨⟨Z477,Z3564,Z477,Z477⟩,⟨(R u96 Z1198 96),Z4053,(R u96 Z1198 96),(R u96 Z1198 96)⟩,Z1879,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z633,Z3739,Z633,Z633⟩,⟨Z1403,Z4131,Z1403,Z1403⟩,Z2049,Z2771⟩,⟨⟨Z847,Z3906,Z847,Z847⟩,(R u96 Z1562 96),Z2275,(R u122 (R u121 Z2976 121) 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,(R Z3931 u56 56),Z897,Z897⟩,(R u96 Z1625 96),Z2332⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3412,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1055 u69 69),Z4006,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1775,(R u128 Z2464 128)⟩,⟨⟨Z522,Z3610,Z522,Z522⟩,⟨Z1277,Z4074,Z1277,Z1277⟩,(R u6 Z1924 6),Z2676⟩,⟨⟨Z682,Z3792,Z682,Z682⟩,⟨Z1439,Z4151,Z1439,Z1439⟩,(R (R Z2140 u44 44) u58 58),Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z933,Z3950,Z933,Z933⟩,(R u1 Z1658 1),Z2360⟩,⟨⟨(R u65 Z396 65),Z3456,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1100 70),Z4023,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1812,Z2553⟩,⟨⟨Z566,Z3661,Z566,Z566⟩,⟨Z1328,Z4103,Z1328,Z1328⟩,(R u7 Z1967 7),Z2697⟩,⟨⟨(R u71 Z723 71),Z3835,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1487,Z4167,Z1487,Z1487⟩,(R (R Z2193 u44 44) u59 59),Z2845⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u128 (R u96 Z3310 96) 128),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z979,(R Z3971 u56 56),Z979,Z979⟩,Z1710,Z2396⟩,⟨⟨Z450,Z3509,Z450,Z450⟩,⟨(R u71 Z1146 71),Z4040,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1847,Z2595⟩,⟨⟨Z610,Z3710,Z610,Z610⟩,⟨Z1378,(R Z4119 u56 56),Z1378,Z1378⟩,(R u71 Z2003 71),Z2742⟩,⟨⟨Z792,Z3880,Z792,Z792⟩,(R u96 Z1520 96),Z2256,(R u128 Z2896 128)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3341,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1022,Z3987,Z1022,Z1022⟩,Z1743,Z2425⟩,⟨⟨Z490,Z3570,Z490,Z490⟩,⟨(R u96 Z1207 96),Z4057,(R u96 Z1207 96),(R u96 Z1207 96)⟩,Z1884,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u6 Z642 6),Z3758,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u96 Z1408 96),Z4135,(R u96 Z1408 96),(R u96 Z1408 96)⟩,Z2061,Z2783⟩,⟨⟨Z858,Z3910,Z858,Z858⟩,(R u96 Z1566 96),(R Z2299 u61 61),(R u122 (R u121 Z2980 121) 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458786 ok2458786)
