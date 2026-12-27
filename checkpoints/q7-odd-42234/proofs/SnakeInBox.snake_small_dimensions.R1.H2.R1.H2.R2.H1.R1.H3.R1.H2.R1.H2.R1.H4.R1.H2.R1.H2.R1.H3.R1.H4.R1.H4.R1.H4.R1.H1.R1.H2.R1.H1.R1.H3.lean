import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2312411 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3178801) (lf 155655) (lf 155655)) (node (lf 128104447385737) (lf 17046683768) (lf 128104447385737) (lf 128104447385737)) (lf 98530627489893313900199942) (lf 9445746397715736690848)) (node (node (lf 1695919) (lf 12214919222) (lf 1695919) (lf 1695919)) (lf 97318524526761) (lf 7315529805) (lf 131407411765419)) (node (node (lf 6789122479188201341064) (lf 117657945423896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288719529) (lf 1810581) (lf 508967238281003056)) (node (node (lf 123705863954585) (lf 109964048269376) (lf 123705863954585) (lf 123705863954585)) (lf 140200551866527) (lf 15101305051) (lf 68727664902204))) (node (node (node (lf 565253) (lf 3318163) (lf 565253) (lf 565253)) (lf 129205167038635) (lf 48933166964805) (lf 1892455)) (node (node (lf 10403094675) (lf 15704580202) (lf 10403094675) (lf 10403094675)) (lf 3557187619) (lf 7449747535) (lf 68727060930605)) (node (node (lf 102815008776339) (lf 119858042454056) (lf 102815008776339) (lf 102815008776339)) (lf 104466222637210) (lf 122060287959238) (lf 132507057660081)) (node (node (lf 11476983971) (lf 128656283091016) (lf 11476983971) (lf 11476983971)) (lf 106115691421857) (lf 69825364451407) (lf 140754603065534))) (node (node (node (lf 79791760605864921497911300) (lf 425989) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685025453) (lf 128107668906183) (lf 1908841)) (node (node (lf 84022336846697872777953286) (lf 12482723857) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 4353710855362368126998) (lf 53331750412361) (lf 69826572574799)) (node (node (lf 12684894365) (lf 819252) (lf 12684894365) (lf 12684894365)) (lf 106115557187741) (lf 12691792317210438467608) (lf 1007667)) (node (node (lf 56628540137507) (lf 126458467762266) (lf 56628540137507) (lf 56628540137507)) (lf 7121298999747529801888) (lf 122610245099679) (lf 3219847))) (node (node (node (lf 1417373) (lf 15704342533) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 113813212455107) (lf 66528037642313)) (node (node (lf 7896026205551422750854) (lf 15704342545) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953558569) (lf 8265082710607389065360) (lf 140203907735759)) (node (node (lf 10671579287) (lf 131953610063926) (lf 10671579287) (lf 10671579287)) (lf 69823216672815) (lf 122610379350219) (lf 66528373178424)) (node (node (lf 8486322024707295297670) (lf 983140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 55530505183301) (lf 436900846807679008) (lf 3260687)))) (node (node (node (node (lf 1335429) (lf 3178809) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 118211393167559) (lf 6778806339)) (node (node (lf 401425) (lf 13422362631) (lf 401425) (lf 401425)) (lf 132503030849705) (lf 14832738507) (lf 129758144315562)) (node (node (lf 7969822190145161576584) (lf 126454038577176) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105565532897448) (lf 52232775721043) (lf 141303419363565)) (node (node (lf 123708011454621) (lf 12885721152) (lf 123708011454621) (lf 123708011454621)) (lf 9371810785588751548590) (lf 14832853149) (lf 2089087))) (node (node (node (lf 1613957) (lf 3285391) (lf 1613957) (lf 1613957)) (lf 129205167022243) (lf 57729796874309) (lf 4353927054535982596134)) (node (node (lf 29138736029715) (lf 1106040) (lf 29138736029715) (lf 29138736029715)) (lf 31339638579237) (lf 14027448523) (lf 132507057873101)) (node (node (lf 837756402579759250) (lf 128654135607336) (lf 837756402579759250) (lf 837756402579759250)) (lf 1548349) (lf 122060220711062) (lf 9445818464107210014928)) (node (node (lf 55528894275619) (lf 139651399532616) (lf 55528894275619) (lf 55528894275619)) (lf 141300197744825) (lf 105784551419033653416149022) (lf 140203706269886))) (node (node (node (lf 7379454313395251101828) (lf 12483338298) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906349229) (lf 128107668906181) (lf 57731273498665)) (node (node (lf 118207768879251) (lf 13422362641) (lf 118207768879251) (lf 118207768879251)) (lf 105015777091735) (lf 101553310987325458780586000) (lf 69826438324303)) (node (node (lf 14832607389) (lf 983092) (lf 14832607389) (lf 14832607389)) (lf 103916332482716) (lf 123709622509769) (lf 8523817079)) (node (node (lf 96218610196643) (lf 14630748250) (lf 96218610196643) (lf 96218610196643)) (lf 9445602264933327044768) (lf 140202699579551) (lf 3178761))) (node (node (node (lf 253969) (lf 1089656) (lf 253969) (lf 253969)) (lf 12819226795) (lf 129206375243971) (lf 132506789404873)) (node (node (lf 3246879176145877778440) (lf 983057) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 66524279136281) (lf 6107619411) (lf 131407411994799)) (node (node (lf 14966579351) (lf 105565599039546) (lf 14966579351) (lf 14966579351)) (lf 106115691405487) (lf 122060556427466) (lf 8523849851)) (node (node (lf 3837174991453258285064) (lf 131956831289446) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 13490495683) (lf 141302345490649) (lf 3277077)))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (lf 1400875) (lf 127007486173379) (lf 6913024035)) (node (node (lf 1450129) (lf 14630838362) (lf 1450129) (lf 1450129)) (lf 132504104607917) (lf 15906513101) (lf 68727060930667)) (node (node (lf 50031738740763) (lf 10201563160) (lf 50031738740763) (lf 50031738740763)) (lf 4501284810151336230954) (lf 4353854988144777773126) (lf 132507192074449)) (node (node (lf 8265006124671624773776) (lf 12885884992) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 9371806279240076607646) (lf 1826911) (lf 572024230268092478))) (node (node (node (lf 581639) (lf 3187075) (lf 581639) (lf 581639)) (lf 1053944578930204834) (lf 3837319124235667931144) (lf 131407277777063)) (node (node (lf 10537312403) (lf 10200743953) (lf 10537312403) (lf 10537312403)) (lf 252230719546621972) (lf 13893198023) (lf 130307833036972)) (node (node (lf 4093911069) (lf 139649252048936) (lf 4093911069) (lf 4093911069)) (lf 33539064504349) (lf 53332287348761) (lf 9445818464106941382832)) (node (node (lf 88255274378863047984037892) (lf 126458199326806) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557171377) (lf 123710025195679) (lf 141303419248833))) (node (node (node (lf 368669) (lf 14362386518) (lf 368669) (lf 368669)) (lf 4228259887) (lf 8560262142083443769540) (lf 66527500755017)) (node (node (lf 100615985488019) (lf 14630469649) (lf 100615985488019) (lf 100615985488019)) (lf 101167352037526) (lf 132505178595533) (lf 110620845065368920025317422)) (node (node (lf 4228128799) (lf 105565330604086) (lf 4228128799) (lf 4228128799)) (lf 69823350956091) (lf 15101272217) (lf 8523800679)) (node (node (lf 127005338443943) (lf 128657893703776) (lf 127005338443943) (lf 127005338443943)) (lf 5570601027) (lf 9371950412022486253726) (lf 3195149))) (node (node (node (lf 1302673) (lf 1187975) (lf 1302673) (lf 1302673)) (lf 16040583343) (lf 129207314800843) (lf 131957033582792)) (node (node (lf 101715094462613) (lf 17046683665) (lf 101715094462613) (lf 101715094462613)) (lf 31339638497305) (lf 6107586579) (lf 140203773452463)) (node (node (lf 35736342732825) (lf 123157785346106) (lf 35736342732825) (lf 35736342732825)) (lf 106115691372703) (lf 122060489179290) (lf 8523833451)) (node (node (lf 101716705222823) (lf 131957099724906) (lf 101716705222823) (lf 101716705222823)) (lf 1630279) (lf 141302345474257) (lf 3211553)))) (node (node (node (node (lf 873787397950718084) (lf 3211601) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082665643) (lf 8486430125394151096454) (lf 486445941139456036)) (node (node (lf 3422724115) (lf 1106020) (lf 3422724115) (lf 3422724115)) (lf 8855301943827497320592) (lf 8707854109071898132676) (lf 68726792478797)) (node (node (lf 120407194837147) (lf 102265856147496) (lf 120407194837147) (lf 120407194837147)) (lf 105016045559963) (lf 4353854987594686316566) (lf 141303419347177)) (node (node (lf 6644097059) (lf 119860189937736) (lf 6644097059) (lf 6644097059)) (lf 292768064666533920) (lf 69825498701911) (lf 141304358887615))) (node (node (node (lf 1630343) (lf 10200743941) (lf 1630343) (lf 1630343)) (lf 11611234469) (lf 110514274869385) (lf 130857454854310)) (node (node (lf 30238650343447) (lf 426001) (lf 30238650343447) (lf 30238650343447)) (lf 34638441930791) (lf 16040714439) (lf 69826572574827)) (node (node (lf 10537361557) (lf 13422362676) (lf 10537361557) (lf 10537361557)) (lf 68723839311925) (lf 66526963769417) (lf 974931)) (node (node (lf 94569275629700) (lf 14362312790) (lf 94569275629700) (lf 94569275629700)) (lf 141300197728433) (lf 140202833862863) (lf 141303352131776))) (node (node (node (lf 1679505) (lf 819205) (lf 1679505) (lf 1679505)) (lf 4228243495) (lf 8560262142083443769480) (lf 62129454227497)) (node (node (lf 6715326495144419672198) (lf 819217) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558581) (lf 123709085556937) (lf 132507192090799)) (node (node (lf 10805829787) (lf 123157516910646) (lf 10805829787) (lf 10805829787)) (lf 34638576148511) (lf 1794139) (lf 7986798647)) (node (node (lf 127005875298467) (lf 139653010145376) (lf 127005875298467) (lf 127005875298467)) (lf 13624729795) (lf 53332690018385) (lf 3326221))) (node (node (node (lf 1433735) (lf 11275395112) (lf 1433735) (lf 1433735)) (lf 91880723694654925561987088) (lf 1053962173398221003) (lf 1925227)) (node (node (lf 119307280507017) (lf 100065759117336) (lf 119307280507017) (lf 119307280507017)) (lf 66524816023593) (lf 1777861) (lf 9372022478413690945710)) (node (node (lf 87046201075363972919820304) (lf 131953878499386) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 105015911309487) (lf 68725718605853) (lf 8255266875)) (node (node (lf 128105521160359) (lf 16107110512) (lf 128105521160359) (lf 128105521160359)) (lf 56630151028807) (lf 9445746397716005191888) (lf 3227943))))) (node (node (node (node (node (lf 548883) (lf 3211569) (lf 548883) (lf 548883)) (node (lf 128105521225897) (lf 17046683772) (lf 128105521225897) (lf 128105521225897)) (lf 113812943986883) (lf 9445746396616225063072)) (node (node (lf 927837191354318982) (lf 12483354682) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751783085) (lf 7315628109) (lf 130857723322570)) (node (node (lf 7969714099905612644488) (lf 119856968712216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719513) (lf 1613973) (lf 508967238012370992)) (node (node (lf 123708011454623) (lf 117660629778496) (lf 123708011454623) (lf 123708011454623)) (lf 140200551833775) (lf 123709890977997) (lf 68727664771132))) (node (node (node (lf 1122437) (lf 3342687) (lf 1122437) (lf 1122437)) (lf 102816082649251) (lf 57729259987013) (lf 61029942616103)) (node (node (lf 10403111059) (lf 16107044871) (lf 10403111059) (lf 10403111059)) (lf 3557187603) (lf 6375989319) (lf 68726792429645)) (node (node (lf 120407194820755) (lf 123156577386536) (lf 120407194820755) (lf 120407194820755)) (lf 855787295844155546) (lf 122060287959190) (lf 141303419314385)) (node (node (lf 93469629776035) (lf 131954818023496) (lf 93469629776035) (lf 93469629776035)) (lf 141300197744829) (lf 69825364451359) (lf 140754602934462))) (node (node (node (lf 110512261243017) (lf 1089588) (lf 110512261243017) (lf 110512261243017)) (lf 15906250925) (lf 128106595147913) (lf 62129454243941)) (node (node (lf 84023517438318590189256710) (lf 12483436602) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 4353683833214512447510) (lf 53331750395977) (lf 69826572574767)) (node (node (lf 14832378013) (lf 15435874356) (lf 14832378013) (lf 14832378013)) (lf 105565801365676) (lf 15101272279) (lf 811059)) (node (node (lf 56628540203047) (lf 128657491050586) (lf 56628540203047) (lf 56628540203047)) (lf 9445602264933595545776) (lf 140202699612367) (lf 3227907))) (node (node (node (lf 1679517) (lf 15704563818) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 120410416455883) (lf 66528037642281)) (node (node (lf 1253401) (lf 15704662122) (lf 1253401) (lf 1253401)) (lf 35737953558553) (lf 8855378520966094717072) (lf 140203907735727)) (node (node (lf 12819095707) (lf 12214796342) (lf 12819095707) (lf 12819095707)) (lf 69823216672799) (lf 122610379350171) (lf 66528373047352)) (node (node (lf 1384489) (lf 1015908) (lf 1384489) (lf 1384489)) (lf 11953940561512599404548) (lf 436899747296051232) (lf 3293455)))) (node (node (node (node (lf 1597573) (lf 3211577) (lf 1597573) (lf 1597573)) (lf 8560118005452542083208) (lf 127007486189767) (lf 6778806307)) (node (node (lf 663569) (lf 13422878792) (lf 663569) (lf 663569)) (lf 132504104607919) (lf 15906480331) (lf 130857655943338)) (node (node (lf 7969822190145161560200) (lf 128653061865496) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105565532897432) (lf 52232775721031) (lf 132507192107217)) (node (node (lf 123708011454617) (lf 126456722931776) (lf 123708011454617) (lf 123708011454617)) (lf 9371810785588751548574) (lf 15101305037) (lf 572024230805094494))) (node (node (node (lf 73735) (lf 3309935) (lf 73735) (lf 73735)) (lf 837765199746654370) (lf 57730333745221) (lf 4353900032388126785574)) (node (node (lf 29139004497941) (lf 1106044) (lf 29139004497941) (lf 29139004497941)) (lf 33538930286629) (lf 14027448519) (lf 132507057873069)) (node (node (lf 981871590655615122) (lf 131952670539816) (lf 981871590655615122) (lf 981871590655615122)) (lf 35738222026805) (lf 1777753) (lf 9445818464107210014896)) (node (node (lf 29140078370853) (lf 119861129461846) (lf 29140078370853) (lf 29140078370853)) (lf 106115691323553) (lf 123710025195735) (lf 141304358904033))) (node (node (node (lf 237585) (lf 12885991488) (lf 237585) (lf 237585)) (lf 8707709976289488486564) (lf 128106595131529) (lf 66528037642343)) (node (node (lf 100615985504407) (lf 13422960712) (lf 100615985504407) (lf 100615985504407)) (lf 105015642742935) (lf 101553901283135817486237712) (lf 69826438324271)) (node (node (lf 8117414157133615939732) (lf 1015860) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105565801250972) (lf 123709622509721) (lf 8121147495)) (node (node (lf 100616656707747) (lf 139652607492186) (lf 100616656707747) (lf 100616656707747)) (lf 9445602263833815416992) (lf 8265145767599913156766) (lf 3211529))) (node (node (node (lf 385041) (lf 1089660) (lf 385041) (lf 385041)) (lf 16040452267) (lf 129207314784459) (lf 132506789404841)) (node (node (lf 3246879176145877762056) (lf 1187960) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 35737953542185) (lf 5839151171) (lf 140203773485263)) (node (node (lf 14966841503) (lf 109963645616186) (lf 14966841503) (lf 14966841503)) (lf 106115691405471) (lf 999920078253801626) (lf 8389615723)) (node (node (lf 3837174995301750308872) (lf 15436021862) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 13758931139) (lf 141302345490641) (lf 3211543)))) (node (node (node (node (lf 1335443) (lf 3342661) (lf 1335443) (lf 1335443)) (lf 10994736874783114616866) (lf 127008023044291) (lf 106993846205060452603936802)) (node (node (lf 1712273) (lf 15033171975) (lf 1712273) (lf 1712273)) (lf 132504104607913) (lf 14832738501) (lf 62129722712141)) (node (node (lf 50031738707987) (lf 139648178307096) (lf 50031738707987) (lf 50031738707987)) (lf 4501284810151336230938) (lf 4353854988144777773078) (lf 132507192074417)) (node (node (lf 8265006124671624741008) (lf 12885917760) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1581121) (lf 53332690034775) (lf 572022031244836926))) (node (node (node (lf 1122439) (lf 3219847) (lf 1122439) (lf 1122439)) (lf 1053944579064422562) (lf 3837319128084159971336) (lf 128108608413863)) (node (node (lf 10537345173) (lf 10201735192) (lf 10537345173) (lf 10537345173)) (lf 270245118056103956) (lf 14966972619) (lf 131957301805228)) (node (node (lf 6241361941) (lf 12214255668) (lf 6241361941) (lf 6241361941)) (lf 68723570860085) (lf 66526426882121) (lf 9445818463007429755056)) (node (node (lf 95119098552483) (lf 128657222615126) (lf 95119098552483) (lf 95119098552483)) (lf 106115557171361) (lf 123710025162959) (lf 141304291786976))) (node (node (node (lf 9887797121271134814212) (lf 14630821978) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449485359) (lf 7969930299079227113608) (lf 66527500754985)) (node (node (lf 118208171532435) (lf 14630920282) (lf 118208171532435) (lf 118208171532435)) (lf 855785096552431766) (lf 123709085573321) (lf 132507192090855)) (node (node (lf 6375612447) (lf 109963377180726) (lf 6375612447) (lf 6375612447)) (lf 69823350956087) (lf 14564270233) (lf 8523800663)) (node (node (lf 127005875314855) (lf 131956428636256) (lf 127005875314855) (lf 127005875314855)) (lf 3615931174303144902723) (lf 1843297) (lf 3244301))) (node (node (node (lf 1433745) (lf 10200743943) (lf 1433745) (lf 1433745)) (lf 8781505959783715651750) (lf 129207314768067) (lf 131957033582760)) (node (node (lf 88520954929289) (lf 17046839422) (lf 88520954929289) (lf 88520954929289)) (lf 66524279119913) (lf 14832836805) (lf 8855513644349823500462)) (node (node (lf 53330676293657) (lf 12483067962) (lf 53330676293657) (lf 53330676293657)) (lf 140200686117047) (lf 1810525) (lf 8523833435)) (node (node (lf 97318121824393) (lf 15704457322) (lf 97318121824393) (lf 97318121824393)) (lf 47833655337027) (lf 123709890896033) (lf 3277089)))) (node (node (node (node (lf 73733) (lf 3342673) (lf 73733) (lf 73733)) (lf 129204361732267) (lf 8486466157489704943750) (lf 468429893160960036)) (node (node (lf 5570207763) (lf 15435874311) (lf 5570207763) (lf 5570207763)) (lf 8855301943827497287824) (lf 1695823) (lf 68726792478765)) (node (node (lf 102814874558611) (lf 105564391079976) (lf 102814874558611) (lf 102814874558611)) (lf 103916399583387) (lf 122610110881943) (lf 132507057856721)) (node (node (lf 3615787041520735256611) (lf 123158724870216) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 292768064398032928) (lf 69825498701903) (lf 141304358756543))) (node (node (node (lf 1122313) (lf 10201636888) (lf 1122313) (lf 1122313)) (lf 12684992683) (lf 119311039013063) (lf 1071984270166769830)) (node (node (lf 47832447000599) (lf 1187892) (lf 47832447000599) (lf 47832447000599)) (lf 34638441930775) (lf 16040845519) (lf 69826572574823)) (node (node (lf 12684861595) (lf 14362001460) (lf 12684861595) (lf 12684861595)) (lf 68723570810925) (lf 53332287234073) (lf 974899)) (node (node (lf 1368103) (lf 139652339056726) (lf 1368103) (lf 1368103)) (lf 141300197728417) (lf 140202833862815) (lf 3162371))) (node (node (node (lf 1286277) (lf 1089636) (lf 1286277) (lf 1286277)) (lf 7449468967) (lf 8560262142083443753096) (lf 66527500738633)) (node (node (lf 7895918115861830975622) (lf 1187940) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339772813353) (lf 132505178579145) (lf 140203907735783)) (node (node (lf 10805829783) (lf 12214632502) (lf 10805829783) (lf 10805829783)) (lf 69823216705591) (lf 52233044189267) (lf 7986667575)) (node (node (lf 127005875364007) (lf 15435874404) (lf 127005875364007) (lf 127005875364007)) (lf 111063963566275) (lf 436900847076180048) (lf 3162383))) (node (node (node (lf 1695879) (lf 425991) (lf 1695879) (lf 1695879)) (lf 91882494582086001678942224) (lf 1679437) (lf 131407546245323)) (node (node (lf 88520954912905) (lf 102264782405656) (lf 88520954912905) (lf 88520954912905)) (lf 66524816023577) (lf 1777813) (lf 1974385)) (node (node (lf 88521357631641) (lf 12483231802) (lf 88521357631641) (lf 88521357631641)) (lf 105015911309471) (lf 68725987057741) (lf 8255135803)) (node (node (lf 128104447402121) (lf 16107143280) (lf 128104447402121) (lf 128104447402121)) (lf 56630687899719) (lf 8302034753247350751392) (lf 3309863))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244337) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6789194545579406164104) (lf 118210990497987) (lf 6913040483)) (node (node (lf 139273) (lf 12885426183) (lf 139273) (lf 139273)) (lf 132503030849709) (lf 14027432139) (lf 130857723322538)) (node (node (lf 7969822190145161576596) (lf 123155503644696) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107875993) (lf 120960776175764) (lf 508966138500743216)) (node (node (lf 106113677893785) (lf 119859653066816) (lf 106113677893785) (lf 106113677893785)) (lf 140200551833759) (lf 123709890977949) (lf 563017030879117372))) (node (node (node (lf 1220741) (lf 3309923) (lf 1220741) (lf 1220741)) (lf 129204361715875) (lf 48933703852103) (lf 61029808365607)) (node (node (lf 84672462880915) (lf 16107233392) (lf 84672462880915) (lf 84672462880915)) (lf 3959873587) (lf 7449731143) (lf 68726792429613)) (node (node (lf 120409073901723) (lf 11275108392) (lf 120409073901723) (lf 120409073901723)) (lf 103366643761306) (lf 118761685827734) (lf 141303419314353)) (node (node (lf 1351717) (lf 13422755912) (lf 1351717) (lf 1351717)) (lf 106115691389105) (lf 69825364418639) (lf 1153061708313116862))) (node (node (node (lf 6198790635083801870468) (lf 12214255621) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992677) (lf 128107132035269) (lf 66527500755045)) (node (node (lf 87421443301523) (lf 12885426193) (lf 87421443301523) (lf 87421443301523)) (lf 4353710854812276670486) (lf 62127843418185) (lf 69826438324327)) (node (node (lf 12684861589) (lf 15704342580) (lf 12684861589) (lf 12684861589)) (lf 105565801365660) (lf 14564384969) (lf 679987)) (node (node (lf 88858040197222780681601030) (lf 131956025983066) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 9445602264933595545760) (lf 140202699612319) (lf 3293443))) (node (node (node (lf 1679533) (lf 16107217008) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 129206509478091) (lf 62129453998121)) (node (node (lf 18143619768329) (lf 16107044881) (lf 18143619768329) (lf 18143619768329)) (lf 66524816023607) (lf 8855446076609906966672) (lf 140203773485287)) (node (node (lf 14966579355) (lf 12214829110) (lf 14966579355) (lf 14966579355)) (lf 96111964126363120197550110) (lf 121510733373595) (lf 545000433077911608)) (node (node (lf 2066251531580122365960) (lf 17046683748) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 11953940561512800755716) (lf 141302345490653) (lf 3326223)))) (node (node (node (node (lf 1204359) (lf 3277119) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 127008023060679) (lf 7181492323)) (node (node (lf 1187977) (lf 14362001415) (lf 1187977) (lf 1187977)) (lf 106114751766697) (lf 14027432133) (lf 1941613)) (node (node (lf 1269787) (lf 131951596797976) (lf 1269787) (lf 1269787)) (lf 105565532782744) (lf 52232775720983) (lf 132507192107185)) (node (node (lf 7084274890716363292816) (lf 128655746220096) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9371810785588751483038) (lf 15101304989) (lf 572024230805094462))) (node (node (node (lf 188423) (lf 3342703) (lf 188423) (lf 188423)) (lf 1053937981860438178) (lf 3837319128084159971396) (lf 4353927054535982366758)) (node (node (lf 10182728842672787832836) (lf 17046683655) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 270246767524986916) (lf 14966989007) (lf 131957302051020)) (node (node (lf 981886983952621714) (lf 11275272232) (lf 981886983952621714) (lf 981886983952621714)) (lf 68723839311931) (lf 53332287348809) (lf 8892402629997261095088)) (node (node (lf 55528894308389) (lf 123159664394326) (lf 55528894308389) (lf 55528894308389)) (lf 141300197744817) (lf 123710025195727) (lf 141304358904001))) (node (node (node (lf 368657) (lf 13422862408) (lf 368657) (lf 368657)) (lf 1433647) (lf 128107668971721) (lf 62129454243913)) (node (node (lf 118208171548823) (lf 14362001425) (lf 118208171548823) (lf 118208171548823)) (lf 104465954168998) (lf 101553901350691461298487312) (lf 69826438291535)) (node (node (lf 1302559) (lf 17046683700) (lf 1302559) (lf 1302559)) (lf 1564735) (lf 119311441666201) (lf 8121147479)) (node (node (lf 127004935774371) (lf 15033204832) (lf 127004935774371) (lf 127004935774371)) (lf 1597507) (lf 9371954918371161129118) (lf 3227913))) (node (node (node (lf 647185) (lf 17046683653) (lf 647185) (lf 647185)) (lf 12819226791) (lf 120410416439491) (lf 128108608430249)) (node (node (lf 88520954929301) (lf 1015825) (lf 88520954929301) (lf 88520954929301)) (lf 35737953542169) (lf 5839151123) (lf 140203773485231)) (node (node (lf 8191210140627843104918) (lf 117660227125306) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200686117051) (lf 122060556427418) (lf 8389615707)) (node (node (lf 101716168335525) (lf 15436054630) (lf 101716168335525) (lf 101716168335525)) (lf 13758963909) (lf 123710025113761) (lf 3227927)))) (node (node (node (node (lf 1597587) (lf 3342663) (lf 1597587) (lf 1597587)) (lf 10994736881380318609451) (lf 127008023109831) (lf 59930430971941)) (node (node (lf 1204243) (lf 15033491552) (lf 1204243) (lf 1204243)) (lf 7084346957107568115856) (lf 15906480325) (lf 68726792478821)) (node (node (lf 87421711769747) (lf 11274715176) (lf 87421711769747) (lf 87421711769747)) (lf 4501275802401721630746) (lf 4353827965996922093590) (lf 141303419363537)) (node (node (lf 8265006124671490523280) (lf 139650862661696) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 35738356228129) (lf 69825498701915) (lf 4686022498755334094910))) (node (node (node (lf 1237127) (lf 1106053) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 114912455614661) (lf 131407143297191)) (node (node (lf 702645114753925252) (lf 11274616849) (lf 702645114753925252) (lf 702645114753925252)) (lf 270246767524872212) (lf 16040714443) (lf 1957999)) (node (node (lf 6241624093) (lf 12482723892) (lf 6241624093) (lf 6241624093)) (lf 68723570860077) (lf 48934106505241) (lf 1007735)) (node (node (lf 92370051022980) (lf 131955757547606) (lf 92370051022980) (lf 92370051022980)) (lf 141300197728441) (lf 140202833862871) (lf 141304291786944))) (node (node (node (lf 1286289) (lf 15033171973) (lf 1286289) (lf 1286289)) (lf 4228243499) (lf 8560226109437932765320) (lf 66528037642341)) (node (node (lf 118209782145171) (lf 15033171985) (lf 118209782145171) (lf 118209782145171)) (lf 104465886920854) (lf 132505178595529) (lf 140203907735787)) (node (node (lf 6375596055) (lf 117659958689846) (lf 6375596055) (lf 6375596055)) (lf 69823350956079) (lf 123709622395033) (lf 8523800631)) (node (node (lf 100617059360931) (lf 15033368672) (lf 100617059360931) (lf 100617059360931)) (lf 13356277955) (lf 53332690051161) (lf 3260685))) (node (node (node (lf 1695889) (lf 10201653272) (lf 1695889) (lf 1695889)) (lf 1450033) (lf 981897982156300482) (lf 128108541313192)) (node (node (lf 101715631349911) (lf 92369177608216) (lf 101715631349911) (lf 101715631349911)) (lf 66524279119897) (lf 1810649) (lf 9372026984762365821102)) (node (node (lf 87045020344130017658339344) (lf 126456320278586) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200686117039) (lf 68725987057755) (lf 8523833403)) (node (node (lf 128104984289447) (lf 15704490090) (lf 128104984289447) (lf 128104984289447)) (lf 56629748359235) (lf 123709622460577) (lf 3227941)))) (node (node (node (node (lf 172037) (lf 3178841) (lf 172037) (lf 172037)) (lf 102815948431523) (lf 1646665) (lf 486444291670442020)) (node (node (lf 5570224147) (lf 15436144742) (lf 5570224147) (lf 5570224147)) (lf 3691421747) (lf 5436465223) (lf 68727060930661)) (node (node (lf 120407060603027) (lf 109962437656616) (lf 120407060603027) (lf 120407060603027)) (lf 105015911211163) (lf 119311441649815) (lf 141303419347153)) (node (node (lf 11208532131) (lf 13422592072) (lf 11208532131) (lf 11208532131)) (lf 292766964886405152) (lf 69825498701855) (lf 140203773386943))) (node (node (node (lf 40134926082057) (lf 11274616837) (lf 40134926082057) (lf 40134926082057)) (lf 15906218155) (lf 128107132035271) (lf 127558852591782)) (node (node (lf 47832446984211) (lf 12214255633) (lf 47832446984211) (lf 47832446984211)) (lf 31339772698647) (lf 8781650092566125297862) (lf 62129856897103)) (node (node (lf 14832345243) (lf 14630469684) (lf 14832345243) (lf 14832345243)) (lf 68723570810909) (lf 66526963769369) (lf 1007715)) (node (node (lf 56628003282983) (lf 123159932829786) (lf 56628003282983) (lf 56628003282983)) (lf 141300197695649) (lf 122610245099727) (lf 3187075))) (node (node (node (lf 1417349) (lf 15435874309) (lf 1417349) (lf 1417349)) (lf 7449600047) (lf 1663051) (lf 66527500738601)) (node (node (lf 7896026202252887867526) (lf 15435874321) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 31339772813337) (lf 132506252353741) (lf 132507192058063)) (node (node (lf 12819112095) (lf 126456051843126) (lf 12819112095) (lf 12819112095)) (lf 69823216705583) (lf 4501428942933745877066) (lf 66527500640313)) (node (node (lf 6715398561535624495238) (lf 15704342628) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 1613893) (lf 436900847076180000) (lf 3211535))) (node (node (node (lf 1433759) (lf 1105972) (lf 1433759) (lf 1433759)) (lf 91882494649641645491191824) (lf 5436448837) (lf 131407546245291)) (node (node (lf 101715094446217) (lf 105563317338136) (lf 101715094446217) (lf 101715094446217)) (lf 66524279021593) (lf 1810629) (lf 62129856946281)) (node (node (lf 123705863954589) (lf 12483264570) (lf 123705863954589) (lf 123705863954589)) (lf 140200551866551) (lf 68725987057693) (lf 68726792364093)) (node (node (lf 101716168319113) (lf 139654083887216) (lf 101716168319113) (lf 101716168319113)) (lf 56630151012419) (lf 9445746397716005191840) (lf 3195179))))) (node (node (node (node (node (lf 1204357) (lf 3309873) (lf 1204357) (lf 1204357)) (lf 8560118009301034123428) (lf 127007083520195) (lf 7181475939)) (node (node (lf 270353) (lf 12886007872) (lf 270353) (lf 270353)) (lf 106114751783081) (lf 13758980293) (lf 1071986469458493610)) (node (node (lf 7969822186296669536392) (lf 10201366552) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288604825) (lf 1761367) (lf 132507192107241)) (node (node (lf 123705863938201) (lf 123158187999296) (lf 123705863938201) (lf 123705863938201)) (lf 7084410014100092207262) (lf 14832853197) (lf 68726725247036))) (node (node (node (lf 1351813) (lf 3342701) (lf 1351813) (lf 1351813)) (lf 129205167055019) (lf 48933703852101) (lf 4353927054535982596166)) (node (node (lf 1220629) (lf 983047) (lf 1220629) (lf 1220629)) (lf 33538930286643) (lf 7449862223) (lf 110016382146554406048989228)) (node (node (lf 120409073868947) (lf 126455112319016) (lf 120409073868947) (lf 120409073868947)) (lf 104466155389082) (lf 999917878962077846) (lf 141303419117745)) (node (node (lf 29139809902627) (lf 13422788680) (lf 29139809902627) (lf 29139809902627)) (lf 106115691389089) (lf 69825364418591) (lf 1153061708313116862))) (node (node (node (lf 7379382255801213173892) (lf 12214902838) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218149) (lf 114912455598217) (lf 57731273498697)) (node (node (lf 100615582834835) (lf 12886089792) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091751) (lf 62128917192777) (lf 61030076833839)) (node (node (lf 14832345237) (lf 16107044916) (lf 14832345237) (lf 14832345237)) (lf 864795044787617948) (lf 14564384921) (lf 549504032302579762)) (node (node (lf 88859811084653856798556166) (lf 14630715482) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 9445602264933595480224) (lf 140202699579599) (lf 3350935))) (node (node (node (lf 918828892453732484) (lf 983045) (lf 918828892453732484) (lf 918828892453732484)) (lf 11745452199) (lf 120410282221763) (lf 66527500509225)) (node (node (lf 48930482233365) (lf 16107315312) (lf 48930482233365) (lf 48930482233365)) (lf 66524279136297) (lf 8855446076609906933904) (lf 131407411994831)) (node (node (lf 12819095703) (lf 139650191573046) (lf 12819095703) (lf 12819095703)) (lf 106115691405495) (lf 122610245001371) (lf 66527433523256)) (node (node (lf 3837174995301750325284) (lf 128658296356966) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 112713432342723) (lf 123710025179345) (lf 3227925)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 118211393151171) (lf 6913024067)) (node (node (lf 1319057) (lf 14362402902) (lf 1319057) (lf 1319057)) (lf 132503030833321) (lf 14832771277) (lf 62129722712165)) (node (node (lf 50031738724379) (lf 10201530392) (lf 50031738724379) (lf 50031738724379)) (lf 1531963) (lf 52232641470487) (lf 141303419363561)) (node (node (lf 8264866511433774596240) (lf 131954281152576) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 9371810785588483047582) (lf 1008927827197264028) (lf 572024230804963390))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (lf 1053944579064430763) (lf 3246987285079943315464) (lf 131407277777095)) (node (node (lf 10268876947) (lf 17046757502) (lf 10268876947) (lf 10268876947)) (lf 270246767524986900) (lf 16040730831) (lf 131957302050988)) (node (node (lf 1286173) (lf 11275305000) (lf 1286173) (lf 1286173)) (lf 33539064504365) (lf 66526963769431) (lf 9445818464107209818288)) (node (node (lf 55528894341157) (lf 14362116182) (lf 55528894341157) (lf 55528894341157)) (lf 141300197744801) (lf 140202833862875) (lf 141304358772929))) (node (node (node (lf 630801) (lf 14362001413) (lf 630801) (lf 630801)) (lf 3288719399) (lf 119311039013001) (lf 62129454243881)) (node (node (lf 118209782161559) (lf 14362484822) (lf 118209782161559) (lf 118209782161559)) (lf 104465954168982) (lf 114912858317001) (lf 69826438291503)) (node (node (lf 2214846487) (lf 102266795671606) (lf 2214846487) (lf 2214846487)) (lf 35738356244535) (lf 15101272265) (lf 8121147447)) (node (node (lf 100617059377319) (lf 126458870415456) (lf 100617059377319) (lf 100617059377319)) (lf 4765294659) (lf 9371954918370892693662) (lf 3178765))) (node (node (node (lf 9961593105864873607174) (lf 17046741118) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452263) (lf 129206509461699) (lf 132506789159081)) (node (node (lf 84122774184073) (lf 1187964) (lf 84122774184073) (lf 84122774184073)) (lf 66524816023605) (lf 6107586627) (lf 140203773452495)) (node (node (lf 1318945) (lf 119859250413626) (lf 1318945) (lf 1318945)) (lf 106115691372719) (lf 120960977551514) (lf 8389615675)) (node (node (lf 128104447402149) (lf 139653412798566) (lf 128104447402149) (lf 128104447402149)) (lf 918844288368394372) (lf 141302345490593) (lf 3178785)))) (node (node (node (node (lf 1597603) (lf 3178833) (lf 1597603) (lf 1597603)) (lf 96218878664867) (lf 7896134315035445444742) (lf 486445941139456068)) (node (node (lf 1543675923) (lf 819207) (lf 1543675923) (lf 1543675923)) (lf 8855234388183685070992) (lf 15906611405) (lf 59930565189677)) (node (node (lf 102815008792731) (lf 100066832859176) (lf 102815008792731) (lf 102815008792731)) (lf 105016045559979) (lf 4353854988144777674774) (lf 141303419363505)) (node (node (lf 1335331) (lf 117661166649416) (lf 1335331) (lf 1335331)) (lf 292768064666533936) (lf 53332690001999) (lf 141304358887647))) (node (node (node (lf 1368199) (lf 1187973) (lf 1368199) (lf 1368199)) (lf 11879686315) (lf 128106595147973) (lf 130857454854342)) (node (node (lf 1237015) (lf 11275477032) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 14966972615) (lf 62129856929895)) (node (node (lf 10805813403) (lf 12885426228) (lf 10805813403) (lf 10805813403)) (lf 68723570860061) (lf 66526426882073) (lf 974947)) (node (node (lf 94569074278532) (lf 14362280022) (lf 94569074278532) (lf 94569074278532)) (lf 106115557105825) (lf 123710025162911) (lf 141304291655872))) (node (node (node (lf 1417361) (lf 15033475168) (lf 1417361) (lf 1417361)) (lf 7449468971) (lf 8560262138234951729288) (lf 62129454227529)) (node (node (lf 118209782210711) (lf 15033573472) (lf 118209782210711) (lf 118209782210711)) (lf 1515577) (lf 132506252353743) (lf 132507192090831)) (node (node (lf 6375858207) (lf 119858981978166) (lf 6375858207) (lf 6375858207)) (lf 69823350956063) (lf 1008925627905540248) (lf 7986798679)) (node (node (lf 127005338427555) (lf 15033401440) (lf 127005338427555) (lf 127005338427555)) (lf 13624713411) (lf 53332690051105) (lf 3293453))) (node (node (node (lf 1302663) (lf 11274616839) (lf 1302663) (lf 1302663)) (lf 62126769446953) (lf 1053955576194228418) (lf 131957033337000)) (node (node (lf 119307817394327) (lf 10200973336) (lf 119307817394327) (lf 119307817394327)) (lf 35737953443865) (lf 14832836757) (lf 9372026984762097385646)) (node (node (lf 87046200935750735069642768) (lf 128655343566906) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 140200686117023) (lf 68725718605901) (lf 8255266907)) (node (node (lf 101716168335497) (lf 139653681234026) (lf 101716168335497) (lf 101716168335497)) (lf 47834058006599) (lf 141302345441441) (lf 3309861)))) (node (node (node (node (lf 303109) (lf 3277149) (lf 303109) (lf 303109)) (lf 129204227498147) (lf 44535120453701) (lf 486445941139210276)) (node (node (lf 10134659219) (lf 15704342535) (lf 10134659219) (lf 10134659219)) (lf 3959857203) (lf 6376005711) (lf 68727060930637)) (node (node (lf 120409073885339) (lf 117659019165736) (lf 120409073885339) (lf 120409073885339)) (lf 104466222637226) (lf 122609976533143) (lf 141303419347121)) (node (node (lf 11476967587) (lf 126457259802696) (lf 11476967587) (lf 11476967587)) (lf 106115691421873) (lf 69825364451415) (lf 140754603065566))) (node (node (node (lf 79790579942186610048679940) (lf 11275378728) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 11879686309) (lf 114912455614601) (lf 130857387475110)) (node (node (lf 47832447049751) (lf 12215001142) (lf 47832447049751) (lf 47832447049751)) (lf 4353710855362368127014) (lf 1712209) (lf 62129856897071)) (node (node (lf 10805813397) (lf 15033172020) (lf 10805813397) (lf 10805813397)) (lf 106115557187757) (lf 66526426767385) (lf 1007699)) (node (node (lf 56628540153895) (lf 14630551642) (lf 56628540153895) (lf 56628540153895)) (lf 141300197630113) (lf 140202699612375) (lf 3195139))) (node (node (node (lf 1679493) (lf 15436128358) (lf 1679493) (lf 1679493)) (lf 11879702699) (lf 58829174300739) (lf 57731139051561)) (node (node (lf 7896026205551489900678) (lf 15436226662) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524279136309) (lf 132506252353737) (lf 132507192058031)) (node (node (lf 14966595743) (lf 128655075131446) (lf 14966595743) (lf 14966595743)) (lf 69823216705567) (lf 4501428942933745877018) (lf 66528373178456)) (node (node (lf 8486285992611741450374) (lf 16107044964) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55530236715075) (lf 436900847076114464) (lf 3244303))) (node (node (node (lf 1695903) (lf 12214255623) (lf 1695903) (lf 1695903)) (lf 91882494649641645356941328) (lf 6241787981) (lf 130307900137643)) (node (node (lf 119307817394313) (lf 109961363914776) (lf 119307817394313) (lf 119307817394313)) (lf 94300641436780481776779288) (lf 14832672917) (lf 508967238281003088)) (node (node (lf 106113677910169) (lf 139650460008506) (lf 106113677910169) (lf 106113677910169)) (lf 140200551866543) (lf 12839366271999406604316) (lf 68727664902236)) (node (node (lf 128105521160357) (lf 1015928) (lf 128105521160357) (lf 128105521160357)) (lf 56630687948871) (lf 9445746397716005126304) (lf 3309867))))))
set_option maxRecDepth 524288 in
private def p2312411 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7a5c6c091011a0b5c1748b8c97ab19543b34bd383b218fa5e8c1d90c792f3e32d88ca979b11dc2b84bcb81220234320865d041e22da5e4c6c50c4d2f1e2cc878a978b131c3824bc38e9619143af4bc18d8a18a25dfc2fd0ecd2ef616b8762976b1dac5da4bbb87c2185a5dcc4eb0f752ede1a782c0976b1a543c04bb3869e29ca5d8c6070d1e195430b47bf90661efa5d7c40d08a9296e52d806e975b024c048805900ae1b6c358872c975702ec1614ba9898e1bfa5d3c29d05812e963b886c506a62a325bdc091011e0bbc16f8b7b118d2e8e195839897431d2c3228764973f0bbc5cec29f06560ab25cdc2ef0ecd2e660e982d48f9f1f3c0294b9785be2b1a5cacb0911e52e4e194878297230ccc3c14b8f85ae2afa5c6c20d03a622fa5c5c7670ebe0bbc16f82f30e921d2c46388bf116e23cc46f8b8986e62e1e0e98b60970b1a543bf4b838ed61dfa5c0c66d05fa22da3dec2fb0ec51eee3de87ba96ff2c2c4794b7d87f614425bdcb75117d2de63998b778d1a1dfa5bac37307912dce19c878296e31a443bf482b80de1b443f1882110552dbe30383458d2a185a1a1c34500c20d0a5b6c6050c0e27ac36989f296d71da43c14b6986022d9e0e9820c96cb1b7c5b1c1d70c712d8618082cc96bf278437d8657141210344d24b5d8f3e1e8c1bb8a88965310545944b57892e1ac2332cb570cca247432c899c8ccb199432b892496b71b7c3984b5980ae016404986b10e652d5e4ef89a30cbe24aa5aac3750f4f1b8c3d34b538dc213543984b5186e61e8a5a7c307031604225a6c5550c012d2e205863696930be43b34b478a8e14925a2c5b30bf12d0e17c8760968319a431c4b3f837607a259ec53315e12cee2998abe96731dcc3c74b3785de2afa59ac4090a492cce0e582d096631d2c597c6510ebd2cb63ba878e965719043af4b298dba18da593c6410ec12c9635a878a964714ac3b34b2183b20b4258fc74f0ec12c763a687609637199c3b34b1986b62b8a58bc8610d2a216258ac65d0ec12c4e331876096230d4c15f480d8eaa0d4c3c7436580de0d943f0882910192c3e3a6860d0c960fec3134b0d85ea1d8a585c7490ebd2c263a487628943127c2504b078cc21d9a411c2e9158d1f9641187c780de1f1c3f24b0586660c4a581c34d0f1d2c061ea841895f31d4457c4aff824e0c9a57ec6530ec12bee3a4878e95f31b343c54af78e921d8257ac6bb0f152bce19c839895e31d343af4aef8d762bb6302862695d718143154ae986ce0b3a573c1d30c712b961be832095c71664570c7530f1d2b7e2e38add8dde1e7a56dc40d0c6d2b66367878c95af07d41e14ad584da020a569c3f10c4d2b462da87a2894312843c54acf8b221e2a566c5ab0a452b2e15282be959316443c740eb803a006c0754ac78e9e1d8a562c78f094e1e32561c6c10f152b0614983c8957f1d343b14abd8b3e1e3a55dc32d0f052ae62de84710ae12ade36d87a0956b074c1684ab38a8616d42914ab18b8214a2557c6b50c712ab623985709557007c00e82b4955316042b64aa7803e00741584aa58b7e14a2551c5750f052a861fc86268ff320bc3fc4a9f881a2a6a54ec40d0c792a6e2a2852495331ebc2a485b50c012a5e14f833305592a563028618951312e45444a938de212e40414a9184521a2a547c6d30d152a363a4878c95171a5451e4a8984e2020a52eca5d13a21dac4eb4a878376068a542c6b7139d2a0e245856e950306fc3144a7f8382070c519ca33000929f618e857094bb29744eb4a6d8702297e2e487a894bb297452f82270452088446b889510ae1da43b689d9137a11cc238846b0032020c0338a6d024e0e040a4832094f70c8453cc16b0ad929b652e8a5f044e08a446b889510ae1da43b689d9137a11cc536801914ef049c2b64a7586d60c82539c0bb058129960df82be94c702ec2894a5d94ca298c52f82270442235c44a885713ae1db44de8125023e29b452e80670ad229c624b868294c729c42b88a6294e3297c1138a6311ae22545328a6d8b8a170c0414a6785de1d8252fc89511ae297c4ec8a6d14ba1a2c53389d70eda26f4238808314df0dfc1934a6d94be27645338381064d299e46b889510ae299c09d8a63024a29a452e8a6494d31a1434582490916019a533c8d7112a298c092831f14ce1a2c23889d701061da45344a6b84da068a534c37f13b1299e0b188d7112a09c404186eb14cb297c4ec4a63937a29863b689d694bf1da44eb4a5d8dda1bac0414a5b8fba296602987c18f821f4252bc6b70c5129561778a1c8f771eec0024a5388e61a22528c6550c31293e11e831e949b0b9450e4a4b8a220fc41ed4a498a561d7a523c471148b170c2b44a438c961d7a520c75506b61e3251fc69d147b0ce43c04a3b881a148251cc7570c4d28de2018a3588da0f6a519c06f0f7e20cc3ee4a318fba01ba516c10d145928be1728760945b029c0524a2b87ae1a0a514c3050211289e0e6863c944b033c2924a238c961d2c3b04a21881a287e0e9863c943b19543b04a1b9286192c4a34a1985de254250bc951142b0be448b4a13942626b429c8996942714bc299899a9423254c2998954941f282c4a88a0d85de24ca505c2df05ca24da504ca0913c227ac32189f8941328244ed864b13bd2826322865513d1281e4d7852f13992816094800700cd) (q (ReplayFast.packedGroup 6 0x32ee0ac8137031d2cbe2998b2e997314cc3af4cb78d3a1e0265ac69d0e0132ce23783da99631ec426f87308d5f0c9c18f813b14d11ab635680650d5d32be30287510d7618a2656c1d3059932ae1a88950995332a43aa875b137532a64aa875312cd329e3a6874f12a932964f7875313610e2e0ec82d487130e2c03e838899470d8c650c5a70f1d165e1bd8a88893b165c2f0849d0a21327e1da83a30599327626386b70c9a1a4437f4c078e96301a64dc3711933032c1674c978eb218343a34c9592ee0cb44c64c9389221382648c60d0c51323e3ac8a6495ab00dc56a4c8d8dc6322e1bf87a099130a243718730990f0a7c14e894e990b22a40414c8382ce14a2640c4e90e8d31fe302860713cd20c60d686188fb720c43ed4c7b87ae11da5f1c3fb0b2631d202ccbe300b22dfc2c088eb0e9a31ea63ec7a90f3e0db43dc4c7b984e235a5f1c8db11d613f427a8be298f30a7c1564c7786fa0b5263ac7570a2131ce14e8a72970b1dac5c24bc78ed22f1a638c7690efd31be1ee861698db190c30b4c6b8d221dac634c5730efd319e2cc86b90ee21d4c3c54b7f96fe23aa632c2dd058131760b9839897f71dd45204bcf8ed22dca5cac6050c92300a5bfc8cf164e02440468b7f11e61d245e78bfb172a1d7c3208c0b18ba231c46f8b69116e199c4658c638a8a28ea622c58100b12e565e78bfb16fe2e525fdc059164e14ac29180cf116614f42c088d6979f22fc6118bcf16fe23cc3a48059164e160446b8c450ec52f3e46f88bf16fe23cc3a48c2318ba1d825bfcbcf16fe239c5938093011e1eac300879f0a56152436d88cb1662237a5e7cb7f11ce2c9c46b8bcf17f5318600a80a317992f3e5bf88e70c82317446f86db0c6e10345e788da98bb191446d4bfb97f61d3c3a588bf11be1b6c3d48373118e302c3b38c458a5614e451d88ca97f71d7c3b0852b0a7a308c2918beb9166033c45f4b7f8ae623bc6228beb0a8a232c330852b16fe2fec46f805917d6151446586610b0214ac37d8b270dca31543d487b906e631725fdcbeb0a8a232c3308bfa98bf1dc43c64c5d917e1d3c3af4c5b802a104c06c852898ab1b943cf4bfb8a561d2c3af4beb964e2fec62a8523019e22cc5f588df0e9601642c088d718b314f43af4beb98aa2c9c29180cf116614845fd840d119614fc3b38beb1175315645f874f17f6315262bc30707813156611876098a7028c1904bfb8cc22fec4654c4b8e9a309e297875e97df13a45f74aef8c861d445774bf78a5a2fda02cc8db09ea234c5938093011e015402c857311de163c3b686011896309c628c7b1118e23ac627c2ef1175312e593809309ea023c02a80590b1e180446d8c4b11d6195462788e70e921eac4794c4f9896190446988ef0eda236c2b98a1d0c8a239c46f877f189b024c048868d0d2a1cb436988e298972c9c04984f5011e015402c858f0c02234c477876d11b623ac45d87610e9223cc3d587af11ce28fc4634c49839a18e2623cc2317d622fa622cb7111c5310e29f876698831d344754bfb81260234320864b17f6116261fc4e90b2614bc2884c3d8b2a1e2a61dc3510f1930e630386188fbf1f7c0374c378cc21d7a61ac4e90a2530ce362878a98630d6c3c74b8d85fa2e3445b4c2f89d2164c2894c2b802a049c5e6478786721e1a5b8c76b16e1306e3b5878297231db43c14b2791d62c9c45d4b798ede2e42593cc2b118e2c9c467874d16f2239c60d8091011a30bc16b82df05e62dec45f88b70bca235c297875f0c82192c5b488de985f1d346084c2b8ae623bc5bc88e718561e1c19c88ba98571a7446d4b8f85ca2b1a55dc76f15752de660d8b7911d61eb446385e511ae2c9c467874d0f7a22cc297808f011a2e3c27a850102152de660d8b27119e15cc61588c711d623bc049809118621b54471876b185e2de2618c09301221cc4617c6410e9a1d7c3b0853305f2232c33788b6985723bc0498091117630ac3ce836d0e5e230c3468c2d8ede0ccc3c24c2b91de024404783c70652024c04887830f0e1dac3468c2991c61b543974c218a6e2afa60fc1ad03d1306e593807500e2173c2c085d0983300f40f44b2791d6306461088bf183e306c47788f30ae6308c5938c1111cd2c9e5938769012602445bc4c2791ce309634e877e983323ac60d85e511ae308445f8c1f0f6e308c60c87630ec214f44598307116e197446d4c19984222fc6118c1f0ec614f429c88b31832232a611c2df117530864758c1f09ea13f446d88bb17d61d845f1c093011a190432d8be2983f306c4798c1d8e9223aa60dc05900aa16d42df858e98331514049808f011a0424085851f182f13fc2294c158d6e304e30686269823287446d4c0f898e14e42ed4c0d853a0ab25eec3f117b9302e047808d05ae0b9417d88bf1166033c2a381089813033c5a347bd8a7a1ef2603c6450ec130160d68a94980706b430d4c018caa1d7a5edc77117b52ffe3b8878a97fb1a3430b4bfb881a237a5fcc1730bb92fde26385da97eb0a743a34bf3835a0ab213bc277072d2fc60d6861e97df18143a34bed819e0c0c0844beb811e023416b82f511662fa6067810896fb1d5c5be4be7811e023416b82fb021222ca5f2c1ad0569298e3ad8a6297c7116c4654be184ee1c025efc6950c312f7635a862697b71ae43c54bd98c0e1a3c30c4bd78d6a) (ReplayFast.packedGroup 6 0x365e3af87490e9e259a6cac9e50cba24c20c7c15f031d364e135826f034536460eb863e9b1f27846c6cbb513e5362e1148d050d09362668286829b0f0204259868b112a08aa6c2c6690c6d360e3b7876b12ed3606653875e9aff12dc25983da9afb00e401a85249af705a406f4d7991f630c447c44e7895a139a6bbc4b7083535d63b6876b13852f063068751178135ce1a8835b12a132ae3c78c31195535b66b68d7193ee1a544f24d6f82ca04a26b6c9f71ace27921a2cc7f068935ae4b4880d129d35a642988211acf181c30b4d4d9a9a27c434a89de98631d546184d6589761bdc6b1c07d0b9d358638787190d05357e3b7876912fd35760b480da9ab7356c6ae85390a7e24126aec99b0a7a23fa6adc9d5121e14ec4d24d5987da114a6abc3e908a5328e69f8ca29aab05a40704a85950a27426a9c6590cc627826a8c08d008d353e6a7891705c623d26a7c2f705c223e26a6c6910d3a27726a5c92d12f6252445489e09a93273429e89069a8f27342ba89be9a7f34fc4d685371209229659385871149351606a82ce9a871db43b7896e9a8308dc3424d3f8a5e14f44804d3d90f214bc4414d398fea15d443c4cf787ae0fac4574cd98ede2de43bf869d128132be31c863f088219da651c9d5136e14c44874b2f804a00a42824b1d927e24ec297894894cb00e401b863e915f1a0c44a86b29157198c58e48a9835a2a5a452c5610b12225403348a1853e22761758bf2913311cc1ed48958d0608f434548918eb2223e152834f05c22992445c74b165d221e32587668033219400c488390a2222a440c84b110d21f6423888090d721ac441487990ae21f243ac86910f121c6437887490a7218c4384833909a20ca417c843105d20a641d8828904b217c412482190b62082407c83f101d1ff642487fc8feb214c3fa4083906e020a3f6c8370fd900ce0118032906b009c66c404984be34e2023c0230091011601180448083008c023401b810a006a015c0850081006e015801a808300ac0204083906a020a008c0110105003e0078082801b00340414019914a0062445c88f0031221e44380189103220400c48839156006243ec895003121e6454801890eb22bc00c487191420062419c88b003120be43e8018905321d400c4825913a0062410c8990031203e43c80188ffb220c00c47f5912200623f6c871003101e603c801880ef01dc00c40398072006201bc037003100ce019801880f701ec00c4035806a0062029c80f00a501be410806e800b208400247d590521f523e2c8290f891f0e41787c28fcf20bc3fa47e3905e1fb23f0c82f0fcd1f3641787cc8fb320cc3fe4613904a184a037c7e300dd1f563f0806e80a71f6402947d38fa6014a3e2c7d500a500163e280048f871f0c0024c9b8ea61d7a53fc02f14fd316e0088c5a96bb00e45ae4a8b8ed62a2a602c75519ed2f1e3aa8ca296f71d4c5e34b5981222d6258cc77516312c3e35b8b0e96ab190c65745978072165a59bc30319352a4e3248c0489931eb45aa440185ae2dea13fc52f166d09f601c8a92818700b4061427b811209f213cc08904f505e6044827e82eb021c0ba4177810e05e2056c08702ed007600e80ac8363022413c401f803e06c2060c02d0181071e01781c6838b00bc0e243e380621002010c02107c500fe04584c88037006c01f44cd81161332265c08b0995010600d804087cb00841f24d3b8ed228f266cc23919b134e60488d389927024c6494b0180722c02273c09309cd106e01c841a882f00e420b441980721062024c0330091138604984e089cb024c27244e38126138a05ac02501690a5e0488296852b024414a429b81220a6a0c6c08f0319064e0478192808b00cc0224195811e0652023c033008d063e047818e951300e454440d9806a036206dc03501b5037e01a80de81bb00d406e41dd806e0772070c03501c10a6604882988373009c0dc4191811e06420f0c03703c1077e01b81de87df00a41f741b7804e06da0dac027036932ee0478cba98f7121c63d4d39846e0a6269bc17305da0e6269ac065069534ce02181089a6311c42b44d2f8ed22b8a696c34d0f1934ae20a863e98eb0fec2cf84e918e934a623886829a4f06141e54d25897612b43984d238e5612bc3994d21869a345268fc4710dce1a0a68ec04308b1346e23884bc9a330d3468bc769151934563b4878c9a23010c0854cfb8b3e1e2a3eec53d16191f463b48cff0d9201bc3ee88330fa2344467d4d1385be1d8a688c69b0d32014a687c21904e5343629e87629a1705941904d098a7e1d92683c4dd0bfd341635486ab00cd1f6e3ed806e9a0711943414d01847a08b2609c3fb182533fe2be8cfd867a1e0a67dc7810efe0cf419d857b00a533e612e825b057d33de1b18cf58b3a1e3a679c0ab067a0aba099c133055d1f5e02988210fad33c6274851099df1dac676c6910f0133ae29c875e99d31cac248873099cf09d43824ce584ea1c02671c69d0dfd33863b487808f7f1efc0024cdf85ae1d823e0c27900a61f044014811905e204266ec227063d336e05382ae99b3067c0db4cd783420c7a66ac76d19a715d43bf4cd18ed61e02667c3290f01333637287a899971ad43d44cc985be2c7a308c759038218443144cc789b217ea662c229063d330e2c8852099830f7430d4cbf85be287265ec5bf0f51))) (q (ReplayFast.packedGroup 6 0x2332198cdd912c1095e1a88b2c81d712ac27240c18faa15a2000c0c10662275400080ea803b1f8400e400186622de4060892d0662095c3db800105b6275417881a70eea1e2c35a878f12c6243c16b87b3066615ec2be8613136e127429689a513c223a445388eb10d2219c3ba87811b1e1a343528a591bd2126c57c89eb0cd218e434281a103b62cdc6fa449d81820cc4496800105b60bc44ea8775034e12743c7400193aa000449640eb8982271a060c3310182248c17984a4818303ac19882f30fd60bd416f8db305ae1dd43c7835d06be0d3447a8dcf123e14bc06040eb866203ac3ba8c790f1e1d8c2ea8b7881d70cc4000c77519fe1dd400080ea9c5327cc30389e086630cc44eb4e27816e0b02349c4c50d261bfa3f9c52b16190cc64ff8775066230c412b87b712ca1f744888303125e24443ba8c3112ca1e3c1a687f31b9e26e23f9c2f31c391f560b2856e82eb05d43ea87f29c4b076c31f4e2385e62c4a70fcdd71211386e0ea82cc9ba704e405080b4866327fc2cc8591066214e449789b9134e0bcc6318dd282670a7c09943319b621fac3b14133866204ca6fec32b062537a61af835d146137261528dc898bb0dbc240425784ae026e4a48de9061e357c4a6893f122a026c17e8d0c813b02c40a5409b91ee252445c887b108224fc04d857b0afa3174618878f0f1624cc1a6835f06ba0d4449b83031b9e2c7449d809d14b20cd43c086a5128131762c885990baa24ec6ec8db30ec5026e47b8949117221ec420893f0f061dfc55d8335066e24dc62e8c310f1e24cc1a6835f06ba0c0c04d8dcf1639317647b89150b22166449d8dd91b661d8c29c893918c6250c3298af6907b121427045e3865a3172240c8bb001a0044007882e813737f43ed809b0fde12042f1481f8a5e26ea260c57516f1095e12b893109821fa61798a008983095c6f487c5126110be26083f7085d1f161998df313c9095e6f482571246129417989d48aff15fc3e2881e894b0ccc6f989cc84af37a41878d5f094a095c3f4883d0f1d213e007880e907b24b43f5cdb305ea386c47a47e98f1e2de42ea87631259095e1878d5f04ae0b6c17982f1034e1e3a309c8eb1bb2373c2e085bd06de3212197c00f10e9069e4b181a7121d095e67f80eb81d6387c3c78b7904ae17544338b97108903ae70f878f16f216442cc85d50bae095c075884f1bb220e212bcb790baa095c3b188a684af166c2ce8b790af60cbc52c8257146112961878de91abe184c252892c898715ec26144a586b6245c1a68c7905ae0bd447a87e906b60d741af834d0183245c47a8e1b06662de43c0857b0f1633fc48b88f51c3621dc41e88b51b9e247c04e8a590d4a249204ec7eb1462129428b8511013a030270dc5910b32376448f4c7986b6245c1a8834d1a1a246c47a83030ec61fa62978e1a8137296404d8a308c2737a41878d5f00020bc417982d70fd2184a553c2910e651fc636289ea8fd30d6c4b1890f034e0d444c888e9114e219c1ae835f069a0ccc1878b7919fe1e042bd868d1b9e26dc29689a513c2363c352869d14b227e4518878b15f21ad44f586690e5618e434282610522076411546139bd20c3c6af8001093b0c3c6af82f306b6258c1a8835d06be0d3414f833316f233fc3c0857b0939128626085e0893b0bcc178890f11d2229c43382d71b9e26dc25081ad0d4a0acc52c87c50fe228c43f48175003a13b424e44a185e627820d3c5910b3237644db409b8b3637f4250857b1b721782001c0cf020d00061ae835f053e0ccc5bc8cff0af6387c5538c79065e0abc45481a70fae1f143f48e210baa278429e801d0006026c3a3800115ee194c30987d10f153886454876313c1387e1998df311b138762978abe84af1e3414f833304ae0c4270dcdcf123d37f62cd8dfc9c33251c35d89429c2f251435c89469c2b19a456d4e138d8a2742708c1a10455383e05b85129c1b06ec0f34e0b865634da704c995069e259a703ce0303b214a42de8df49c0b153420685249c07076420a8df49c03021404481ea9bff15b408683129b770b0467c8dbb018537f625085da9bf705bc2ee432f865e06ac63c4df9843e1a126fbc15f078d37d6008800d006d37ce0d68c789be312cc63d4def8da618da6f6c6bb17f537a66f4894a89e313c43e14deb85e62c526f4cde3125d379e0678a9e9bcb36cc3b04de393c6378c32e89fe9bc7376c4ff4de191ba226c52d4ddf8cce26726eec421083e176a6edc2f30ec137662a38dd7819e148a2f1c1750bc537560d28b9e9ba72bf44f644c38986176a6e8cc63153e2b6c25d81690b99373e06782ce9b9b06fc5e04dcb897e176a6e4c35b05812c2e3338b0a9b8f12ac2704dc586be0d7452d4dc3853e32026e0c08b010e17826dfc9cd135e164c4df48d391a60044006800f0fe936f63ba877b139536ee3f187de9b7305d43e287f29b6f24f42c9893a9b6b36d417c82ef122936d648d82f3126d36ce6d982e705e624ca6d9c91505be245a6d8c2f30ec5228619588a09b5f1dd43b9896e9ad735ac6d789bd0b3e26b26d7c5950b3226aa6b5c9d91376164c4e54cab995635aa6d6c21b0d0d36ae4ea8575138d36a62e385c90021369e25684b708b136961a7832d072d368e11486ae9b43248c6cfc52f123d36765e189b09b3721d44408b8f10f936664af869512b5) (q (ReplayFast.packedGroup 6 0x2443a874f16193b2601480250a861412763c78f158a16a23f9cec110ae002c004800710ea211c3a78029004a3b1c3fa85810fe61412763c00b0012001c013884b10d63b163b68b729d83002c004800710ea211c3a787dc804f21a40138842906f077431f4027908e20dc437800b0012001c013880f1d82216a364c6c90fb53b0e258863e9d83197416f8af69d3f1d541b182c102aa1e3a62ec33b18b902e63aa836301720b02732c3071a712ebe014802309be152422d4027906e21bc42380290046002c0048007004e2ebc1498e6510ae3b04419866f09be0824658845504de18d40f04e65975e002c00480071cca14e429e8833107619bc74f4e6585be39925d7c2df0eaa002c0048007175e0062760c85b05be196c57b4e9f860e3a7a75ec35b054a3a2a732c7550ec534e601280231cc920de4238ebd106e0dd41bb80830b8e16e443488510eb6001c004800b1a7a3b0241bc0070012002c41b88470f421eb443a8d3900313b060058009000e344c4174d398e9e001c004800b1a7220ba75fc22701053af641b8ebd108d0e9e1d385fc9d7b0024003800b105e1e7c3d6887500321d3c69cc2df175f287442d48379086211c0058009000e20dc43a874f06ee01fc02f82df1a72220c73085c90f461eb400c84e50ec200a4011800b0012001c320864b0cc2217c5d788329a73211c69c88369d770b7c3a787649d7317142b44d398a0e002c004800710ea0b7c3a783771d721e8c2dd8d389d73141c16f874f0016002400387af1a7334f43b14b5d8cb238ea41bc847106e1b8c378826504de216c0058007001220943ac80190046002c0048007004e21d450e82d705ce3ae2212c6ff0ebe10943134a0586da1e8a41bc0830dd6218c0058009000e1b8400c885b0d1e1bbc4128847096a12ec41b8a0500160024003886b0ed6325c14e8842940b002c00480070e7e1e8c3d7886b0efe002c00480070ae615a469c483781061bac02f805d0dde002c0048863000e209425a84b90976211c41b805b06da1e644248a05054a1de464b88370016002400385710fea13a44418b5d0a52151c06c4eb9840a20fa75bc77506be33d2098c39b02620e5a75ac54d0a452b0e2d28ac29d670744758c28704e53abe0e7836f05a533e61b08cf915193ab6113868498771dd461d4eab8da63852754c85704fe2142753c18b07913a7e01180271d3d3a9626f845a9d4705ac0b283229d432afc4284e9f8526083a74ec5730f05182e304860b0f753a6e3b48a3e9d33009401180029d2f0ce41574bf386722fca743c3fb0c1a3a1a74ac10b020e056c0c840eb88ae03ac22d4e938c8e181451cc3fb14713a46259856e9d1f0094011817f01960402746c2e31d171d6c5394e8982be0642743c6b7147130e60d78c389d0b018c03086b09d07047c2b74e8189be116273fc3d5083539f619c82ac9cf70c9c11d834a9cf30c8411d83269cef05642fd4e7586720bac739c1ad1cdd39c632c8d669cdf18643a182ac9cdb057c0c64e6b86fa0c7a734c76f14ba25c240ac8d7001e003443c47038ada15c40a4848900cd190e19d83e38d4a1e021e7c6050c861d4435d86270ed21aec3a8878b094639ac018878d1cd2055c32186050d3a1c0c37f87db0f8e205c40a861709460f3c23e83e30b3200fa735c6bb0c86181434e86ff083e185a734c25916a92d765ae85209ccf171c37787a89cc31ebc5684e5f82c20362710c1571461378e021845694af183452b40479bc60ccc04d8e21008d2c9e00780110069011e711809b061e378c59383430f620ccc1ad834d03d6397c6f9804712c5397e711809b061e378c59383430f6207ac199835b069a256c023ce61008e397a730c30f164e39841a14e658316042a731c64115ed16862d08af8964f378c199809b164e388671085511cbf243c4838df385e637ca710c52b05e2388272cc6d30c712c9e6f1833306a22c9c7188df313112c9e6f1833306a20d6c1a68e2301361ec459387b103d6397a593cb271cb237ca730c09b1c461ec40f58de31cbf038c0228e5b05e222a44f08e5d9c82267272dc4df05e222a44f08af70ec61904329853708b2276c20689ae9cb30b5c17983c50316243a5a2c4d71689395e29f8535136d011e0c58303079209041a48149028a180c08584df008d395626e86029ca7062c181810a964f26244ad8b27120d394604f80b49c9f0a443974e4b83160f12711ce231c86392a726c6551249392e49583330eea1e0434e89249c931964723c69d0e09391634e89e09c87388c7218e4505e60ccc3ba8cb713c139161878b131a95390e19989f905e637cc4ef4e418cce2bda71fc18b0bf91f9621b83d507dd16a63f285a89c7b0f6425884169c7706b45ec4e239c4624ba71cc211062138de2db85b31be91c0e04580890e0538d63ba835d1c59380670081ad11b12c9e0c58303078907ae0f5808f01262c9c3014e338316152c5f641eb811e024c30041e983d607a4127827a9c630bcc175899084ef0cac13b4e2f8a9228ea711c9ff1c4627ea716c6c30f1938ae63c8de90f9e15ec34f877e9bd315f419b878298f30cd462ec6a10f01026e252809a8fd7095c49b47e186e231723eac54d1bad1f161eb848707dd184e6da8760894b000449884a514020bcc3e244a58002280a1f9c3f3094914461fc862c894b13ac288449d9bb2) (ReplayFast.packedGroup 6 0x1bb44ae83cf12cd13c624b814900cd13be27784f09c07137c2a785f89beb19ac6d1c1d10c712eee3518bba9b170ddc3d14d898de235f61ba87a09a7322fc007800d002221f2682c2930e65175e3c185d70731209e26f87b10c051a9e02988270d4d33ee748856c905322cc0078011001a20a25f1c29d05b20afa5d7c14501692cbe35b89448e071e8c6ae82d48007000c3814b27800638da534c003164d29960018e02914b000c6fa486f8006381a434c0031b1521960018da280f3000c03c485f8006362242dc003114901de0018076806b000c01a407b800601ea01bc003006d215e0018d7c8073000c01c485180062992357c0030d5d21360018d0480cf000c033484b800629a2424c49507dd210e2748be2907f1934743483b8ee633ea3fac48b08ed1fce336863c894b154c0814083890e11d202fc13b0251016e119824a805308e41154027893e3882012c30106ce32b2011c003006e00d414e829f10fa31dc3fe400b86020b4a004c0d7059d001e1b98e608007210c02d802910d20b5c2958027004a008c0058009000e0bbc17982f5110220fc41d80031d9500a602d852b001600240038b2f0ae621ac42485810fea1db43bf805b000e002c004884910d614ac42d80270d3a219401481ad107e3a9442688750a6614fc441883b060a3a62014c05b0052214402f88571095017e42480270016002400388750a6e20ec1818d388053001c005800900b614ac59784a510a621ac3f9886f10be216c34e88650d1a21242c080270052008c02f887510ae220471988290a7e20cc5d78ea509be19a440784531cb610243fe808308ea3aa475f868890af001c005800900b614ac59784a510a621ac3f98ee710dd2126013800b0012001c42b88751a7a14f441d8e99019e0c0c77547f390b61a7443287f3152e21223f9c6d5004e0df43d087a90f561fca42fc74910d1129642d800b0012001c34a886a80b7216c013800b0012001c02d84a510be20ec1828f189d5b1ba47564f1b8dca1e8242fc0e310be3c6a789c16101b5297e38585fe90bf1294789885f0726016c0058009000e3c7c4328875061a1d8c55f866b0e92220c52f886e9e3f016c42d8bd510d13c763358ae69e37001c005800910b6009c252805b11020c0478cc875101e3c5e32e87669e2b10642944f1380160024003885b178621d2754c027001201f406b8ef090c7035c16a40ab867a02ac15a44a590d212940138ea910de0dcc4314f11879e006276fcedf03bd3aa675488689dbf09bc76f4ec9878a0f0439287b29d333a640134d398aa234e2289c4e90a253a662a38e988c130f7c304861a8107009c1bd83790105144e2cf85129d83135c3944ea980b62c22750c6410ecd3a3e3e4801a9a6f0df43d044a58012001c005882f1096129469b8ec90ae61604760886a9a6f002c003800910ea016c7504abd8ee62af2252c00b000e002443a88570016001c00484a5105220bc4258863069a21ac19c8d369ccb196c3b3486380b6216c01387671786197442f8cad107d12960048007001620bc42584a50aa2151c75444a580b6009c74c8ea080b7002c004800710ea20bc02d82ef1095016e0058009000e21d442d805b1786209202dc2d7001600240038875105e0bcc41f8f1105ea20ec2528027195a0dcc02d44a58aa2399202dc86f004e0d9c424877510ae0024003800b105e12940138e8f00b6002c0048007069a0dcc1b3836f10de04a4041878f15c61e342ca88830fea033c55c82d110c6074c36288249e23009c3a5874910be21bc1b98cac9e1f15a425d868282a705440a9878e9e1b18fc28f87a89e1718d42944f098c7e3c1e16585289e0b098c14c4f0386661e02780c7a90e1e1e8a77fc3031dfb033c5744efb819e152c5664a5f804e1b6c31c81db1652020c1c28a5e9df309b40ef4ef78d1a34ea77ac30303160f02779c1bb05a93bc60ef82d49da31eb47684eef82ae0d92776c1830bf53b461b987a09d9714ac0058009000e214469e85371cca20ea423c259049e0e5a3f9c05b00be163c2b185c50b8629bc0414027804e210a02ec5911019009e003800b001201744288ecb10ae21d429780271096211c02e8ed110a10176013884b108e0b640058009000e01742958ac710e9017601387f310763b2c02e80cd00b6008c0128ee89dd7016c01280230a8e3ba60818e890a453b9e2b98bce9d9f19ac31c405d804e212c423805d10de0b6476780271096211c02e886f06a63b2c3aa805b03221fcc41d829d05b200940118e2702053b3e3aa800b0012001c767405d8fe620ec765805d0b7e016c014802500be151c2c785049dcb089c1934ee38eee1d1a770c4a30c4d3b3e295876310e901760138ecb00b60644423884b00ba002c004800706963b3c770852b171e21d2770c02710961fcc41d8847053a0b640128023001600240038103016e21d43a782c09d9f009c425884700ba002c0048007069a0d3c3fe831f1d9e1ea276fc2670d093b762a585229db70a7416c8e269db309c41c74a6f844e29ba76bc339072d3b562dc8ed38f561e7a768c2d9157d2e8e16c834f17453b3e13580830dd608b2766c6b918bd3a9601480230cde3a92765c7f31076009c425800b0012001c2a8886b165e15cc2c08ec19d8a1fd23f9c00b0012001c43a8ec110ae1fcc2b98ec910a214dc42380070016)))) (q (q (ReplayFast.packedGroup 6 0xdf41664073802602d2038c59b15f1016620b8a2680ab0154475853b1166016404686fb0f7201cc18188bf0e9e01c2039c05500b2023437d87b911d614ec459840100e21d3c3a688bf1dfa233a038c07500e601c4240808d012223ac02c88d70ebe07ac50e440180ea01cc0388481011a23bc34e88c3011f1dbc781408d91ce023447980550f5a231c4758091011e2f9a049c2290d09023e049808d11e601543d688c7012223ac3a7874b0e9a22fc46f88cf183a19ac0474093811a23cc02a87ad118e0244475853b1166024c3a7874b0e9a22fc46f88cf1e4630740474093811a23cc02a87ad118e3114048c05511d614ec459808d11e6190432286550cba237c47388b71e462eb43d686d5117e231c3a78c0a80ab23ac02a86410caa024a02ac05511d5023e5a488b680af074c06782d080ab23bc5c08055118e2f9c39a8f1e80ab0234479807500e601c424084010a7622cc02a8303163d0156048808f00ae01543f683ca9717072c1664b1f963e22fa049c09311cd2e0604688f30d3a30a44734b5987320e74128827894431b543d688e386da1e82049c08d11e6024c04887310daa2d6229dc8eb0a76237c02c88d7119714f45e147438e86186229dc53b119601cc038807511d628844718b8b1702074c45b865d090206b4303808d11e6024c0488e3b0c32239c34686db0cd21cb25c5c8eb117e3cfc79580591a1a235a510c05911ae23ac29e808d11e601cc03880750dca120417a8a21158e22fa510c05911ae14f45108b8a971b0a74161453b8a7623aa45dcccf079514ee7a18f47083a22ec5c68677011a23cc29d8b89117d14ee02c88d70a763cfc5634b8d9e862e3462148bb9e86023447988eb11761eb47a3c8c71e8b0bec62148bb811a23cc47586db00b2235c29d809301221cc433588b705fa0244049808d11e61b6c398866b116e1cbc3468f431e8a22ec30c4f4591d61cdc3b248bb835a22ea7a1c65b11d53d061b98b60988f196c6214b8191d62e046234f3f85ba22ea795c74f11d5311e475808d11e62d04473805911ae2f5629e8bd497b319545ec4b418db62d025e5c7490d9e345c12c8eca811b01d40398071090223ac3a4805911ae1f74459808d0ebe1d840f5c52b0a5e311c467408d91d607ac46380570c82197445b8307011a2f2a628c0150169307602c88d70a7a14e44598de7119512862cd84a09443190432e8f2a83d707ac02c88d7183a190451088cf11d61974322852f116e237c7918c5094432884475408d811a06da510c6410cba191432d88b711be28844654c1d983a3112765c6050c51313e0ec81b9034531164758be780b2235c3b0875f0a5614bc5f34c4185f22c52540c7550c0a19245404c238f6e1cba0f5c1eb11d50236048808d041e06741064b7f841e08340ce81b683d72dfc35a81eb11ce22fc3aa8c0b85ca302a608c3d90831302e02c88d70ec21d8c322865b0a5e237c4658e15119d2dfe47588bf06a6345c47741eb917e1d5452688ea80b323ac0478c4501263104465854f0bf607ac046807100ea2dfc47980590ba2236c6088c0b1846231c45f8ecb1c66237c4598b8197022e32608cc411196153c622808f012617ec5bf807500e223cc02c85d111b630442068c0711bd304662088cb0a9e024c5bf88f3011a398c22c4b7f83d61ebc4638c4f0f56239c608874d0e922dfc4794f3d8d222f8279dc339053a0aba628cf3f116531060f58c4118a231040f588eb1e761eac57b88f298833cf41c988e71e8223cc475866116fe310465c4b7f919e150c5bf4f4183d61e243da4f3d83d6023446387af0f6223cc47588e70cc23cf429f85331166233c71988bf18462bda79ec1eb118e23ac3d788f30f6230dc47341eb83d614ac2a1854f11d6233c465874d1e793cfe17d8abe9e7b1d7c79dc65b11b53ce63b4878e96ff024c04788cf16fe16d42fd4f3783420c9a79ac6c306c2345a799c76f065a1e02798c49f094e1bfa797c4730ad130de3a48c369e5b18fc31b81f90ced0166049808f00b217ea795cae7116d01662d58059119d2fae3308c4297cf0b945f382fb17d6233a794c2f50ec13c9e16a81f9059d20660938324899720642654f258d3a185a790c3530f253bae093856e9853024c048868d0d2a30a2626c6510ec91fb61e4836d069101660478eeb11be1fb4297853311ae232c46d80591e42190432a88e7104e231c4778c4d1a7622ea791c091011a074c182820c9e3f01cc0388075147a1202578c10b0212027c07047ed95e23c7c4658eeb11be1d342838091011e02340388f230ec6199c16b8b8d0fda22dc10688b3002a074c070810895e319045784f239dd63c8446f4f1f9dd6237c3a68f230c823c7a791ceeb11be1d342838093011a116422d83d50ec61fb6048808f011a01cc038807505ae2e3445981090216027c07087ed03b2120410682f3116d3bae77588da9e431d2478fc5070122023c046807300e201d43b0875f05ae14dc29988b31196042c08480af0902038417782f3118e22dc3368b689e33116473f845a9df3106c1ec86829d971ec47654eeb8c8a1d243b0875f0a5e235c0f58c511d97239c1e788ee9d7f0a4c3954ea985a23be41674ea58ea2317a74cc2290d113a4632a8d9694d719ec1238a6b0d5d3a1e1bf86ed0f51396e1288e2c9c6f14d45be4e218b82048c2b64e078dd2) (q (ReplayFast.packedGroup 6 0x250a520c055128e1dd44a48a0b05ae14ac49c8539127e062c338863f08263f2c42b81a303660804084810b0a3e02cc28080670bf61214248868314821ae44a24fcb815e03240824fc78c72250c4a083cf129522ee4a48fa7129a1d243af88bb1f793ebe0648a6891773ebc13888bb127625247d3894d0e921d7c3208763069a3f2c2408b290dae3f1c4a14fcb929205ac0b385231f9623dc2a68f869f970bec174893706e224ca7d7cfaf1f96250a3f0c8f705f60ba449b87e112653ebe45d893b12923e9c4a687490ebe190456d8f879272196c4a04d2f85d224ca45dc9491f4e25341a688bb0d6a34ba7b8c1630ad934be68b894a917725247d3894d0e921d8c3af8fc11f0e1a34697893f1f8a0b5c32089491f4e25347b887b112961da47d789331b660ba414988f7031622ea7d7c6410c720dc47d788a49ee3282c7b88db49a5f252c7d3894d069a34ba7e5cfc312913f1e5d689449f0f25247d3894d0e921d7c3b18fc10c823f1c7e5893f1f8a252431c863704da12ac2408f8706e22b9c6da4f879f4e25342cc89491266282c1b58f869f97190426f89390ca2199c4a1891515ce24cc5058fc98f623afa7e3c9491f4e25343a487630ebe1904394872d075a282c6da893315ce3f164a18fc3978625027e0c9491f7b251c32a89409f4f25245638fbd0b8e24ec3a685b9163a1e743af8fa712812afe5058abe9f7b252c7dd893312921d3c7d18a0b0ec23ef44a38ac702d612041bf893504c63e8c49b879b0f3a19043958fbf8d1a3cca7decac71f7624cc4a4874f1f46282c3ce8a230ec2250c3208f74945f1d3c5174fbb870a0e0c2404fb792723eae299893a958f3eac1b9893706fa24d4563894712963ece46f89409f5724cc7db879f12921d3c56389471f76250c7d5879f12921ebc1bb837509023ecc3af86410cc218dc20589389f7725243a7864b14461d7c50587af06ea3eca7dbc9490e9e2b1c4a382710f323edc1bb8481095e1bbc4a18a1b0ebe3ecc3a78a230ebe0ba429588f71f73062c3004fb792921d3c5638fad928e3eae5058a1d12812b1e4a48fab04e21b6c3708799128612041bb815d070a24dc4998a0b158e24fc3a58b8f0ec214ac328860109be24e2563c9490ba63ecc5634fab92921e7c3d587ad1f5a3ecc7d5838512663ed65058ac69f571e7c3d587ad1f5a3eac2404fb3927e2524295853d163a14e429188f70a4224e4066840909013eb61a6894907060dfc49989350e9e282c15282c10ec602dc295852316393eae3cf87ad126e1eac49f89491f5a3eac7d989331f6a3edc49c8539171d3ede4a48409163a2e3a7dac9490c8218dc7d84fb392923ebc7d8c9430c8a25027d7c641129218dc573840b122a199c49c4fad92921d3c3a5874d1266250c49d8f09882a3c227d5c79f0f5a24dc3d58fab126625243b0875f05f614ac58e8dd711ed3eae3cf87ad1292282c3b04fa98dc21e7a7d3c9490c8219147ba89429f4b19bc3994fa386ee0dd42404fa18b6616dc2404f9f81a601da7cec16701493e6e0c086009f33372c3984f978ae631c27cac4a910793e4e1ad82a50589031606280769f23026c49a4f8f8dd21bb436c8943129a3e361e789469f1705a40b582ce9f1308dc14a4f87969224d27c2c80d12653e0e02a85ed031221343974f81839e2d827bfc3cf12853df6069812301493dee2b98b849ef3076c31c4f778bf217f4269815d09013dd60b586390c6e3dce25b88a49ee32b9c4994f6f833a3ac40dc4f6d87f61b145764a6b80aa11cc235811f024e019c53580789ed71da45814f699e6624d27b3cb8512893d960eb81a29ec71da43c54f6187f62bb27afcb7112893d7649a82a512653d6e24484769eb325cc0d689189eaf059c1c34f558ae215a409e81289ea711441ec841a9ea325e434e89729e9f028c0944f4d80aa1e8c6fa879e9e9701540068a6898db18146364b2f928e2cbc4a14f49887210fc24c4f47895212142724f43819a148a79fc1cf05993cae0c88193027e010c0834f2380aa089c3574f1f84423c4e0a2834a9e0706ec7654efd870639c2757c5c71d4b1bac3cf4e718dda1e8272fc2710de5390e20485209c7701540078011001a21aa715ce0b12213846131820c9beb059c5444de98086083a6f0c0430419361e13787ec9a1b035c29147ed80aa1fb263cc0550b9236a4007800d1a7200dc01a82d498a71dbc7154c4583c6390a61cc68f1ce130a63a88c28868b19e41a24c1185ba304234bc69718712f263a88bc89863015409c8066808f078c02340018f120002614c77118652fe629e8bf882eb021c0ba485d90ba378260ec7490f152c463aa8b1098231d6c6394c0d8ede37a2605c76f18f110be296842e97cf12ec6c34bc98c1a2f225d6c6c51d492e0636f8df4957b1d4c55e4b4b8ea6144a013c08b004d16863b985a096931dd46184b1f8dca18fa56ac3011d5d289e1338e1091e712c46084029833e00a2477c0a31cbd23ae22b84ab08b5239e02a800f001a004441248df8d3a3cca46dc339113b1cec44e48d780aa003c00680111101233e5a588be918f028c78948c386fa0c8416a816118a6036a45fc055001a00440078850916f24b40e989ea916702bc05248a580aa2b523f6c00f1149015602a88da8a770d6c565440185b230320f5c27f090102462ca85750bb5023635b86fe80eb) (ReplayFast.packedGroup 6 0x15142568d56983f307c4f2507984c61cba5eac7490e9627bc3a689bb097638544fe8bd513c941de62189a8a0eb05ac25d827120e700340088870a0e312ec0b58271001d41be58d8930a0db3a8431e5049a09226a2835c0d50a5141a620a9067801e415a832c52920c70b2c82f863ea0c31ba43738f4aa0bf1b7436f8f4aa0bb1cc4394824305293c2e2e480d71e15416e36d87ad0f4941662398fd8a0af104c20a800d007141560ec800f0dde34aa829c011001a003c4414bf98aea2fe2828c6e11b0d413e3dc87a2a09b1b8c3708a68a0973d2c1c18d870f510a66106820b047e0a62824c53f177d411e37587a8827f018c09f84e30bf5411631c81db119d410e1c182cca0831bbc3788f4aa07f1ee43cf503d9aa2042281dcda90a5140e60838101026e06442fb879ea06f25642a18ca6a06b0df43d44fd18b623f42819c6d905121cb2818c30703160412817c261052d1b2636586c8a05b0c0c574502b86ee1e82814cc8d0f421b847a550278e4a1c6412550258ada15a408f846b00cd18963b483530eaa18943c65023912a289a810c74b0e9e257280fd01f11fa0b9447c501f85f60ba44a84e6d8c0639b42fc4ae586520cac5728974a03b30cc4d9501b8b1a2132381c70305990896112800ea0331bc43d050178e4617f280ac341067e019a381c30319461ebc381501386ce0b32415c749151a2b1441550118dae1b64006500f8d061a2413586d7109d40362ac8d431545402e80589250ca6276a805c6450cba249a278c9e30cba24ba02ac05509e1000e02a8002964f01545934a6980aa29a2532c05514c921be02a886e90d30154434486580aa219242fc05510bd003e02a800e801b0154006401180aa00426d4c0551b51165e02a85968d5f0154357484d80aa213213ec05504f9011602a8044808301540204a8980aa2a22033c05500cd212e02a884a95fb1d2c57e500980aa0c7c1908221023e019a803c6690dba4016205863aa00701543f6800d0022003c01c863aa0031b6c5a08637081622927ffc6050c8a185a5f4c30517d13ff602a85890b0e019a7fdc2ef14453fe616680f505a92f7e3038bde9fef09140db4ff5956616d42a180d501ae1ea429084b91e963f941358327027604aa7f9c3051b9d0cbe02a8011065d321602a85c30b8a32127f8c7a11b0e0b527f7c9fd06a6263a7f6c5fd0c02123c2714a5f8e12297a427c0550022213a6fac05505a218f46fa86389fd712d47f4c571154a15a47f3c13d1e9d290e3a58a429fcb0dfc18f826b0f51342e0b58d0a9fc701542c5858d00cd3f862c3856e94c71cfc2cc8a629fbf3f74501876d13953f763b4877313913f6e4fd876913f93f66344868304d608aa7ebc055001e003400887fc9fab12c41ec84749fa7005c237822c9fa3015423580670b0a04642b64a9d8cda2a727d7c0d505a93e9e00a80da9e1b1bc43d44e6792921f843a7874d0e9224cc49d894d03a60b5473380d709021bc47864f4f82c23d3a7d0c5fd0e3a17ea7bfc69112893dc60b58f709eef13d42b64a41823e0c9245dc2210d091f864a48fa7129a1d2445d852b0fc21d843208f7711ee14f429b853f148224fc49d89391f4209c44a08adb0c8a250a7bbc9491f4e25343a488bb0fc21d842958f771efe24e429c86610ca2199c299893f128e250c48a893b17023e827bfcf7712923e9c4a6874911761f843b086410a563dfc7d78fb09f9b098c3964fa189023e840b385229f5f015456d8a3b1c0a09c40b58fae9eff3ddc4a48fa7129a1d2445d87e10ec219042958b1d1282287458a8645128e24544a184df00862e0422d84810a06059c0ae81029eef25247d3894d0e9222ec3f087610c8214ac7bb89391efe390c58e84d312822c5432289151286010c20584589eff252445d8fa7129a1d243f087611eee24e4320852b0976369c7ba80431286194c48a4f778c8219843288533128e250c594893a8fc33e9c4a487e100fe020452088f71efe0e3c7e880550fc201fc0408fa71efe0e3c4a48db5148223dc16b852b129a2cd40218b1d09a625044a58fcd1eee102c4a183cf128e19bc22d850307da042c08381870596019c147820c9eef3e9c22c84530cde13f43da8f769f9b25044a484bb096e12cc6d384531ab219bc1ee88af128e2ec44a24f7f92921f8452088f700fe0b5c2958fa7129a3f346d98fab1fa624e402184090a42369c3378f7e9fa7252452088f70a5614e449f818b0b6614844a0894b082a12ac4a18601079e1ec44a34fcd92921f8452088f71f9a3f4649c85390a6624fc49d8fcf8b6637627e6c367126a25243f08a4111ee14ac59a8b1d0316134c4a58fcd0c0217ec3d8857319b2251a7e6cfa7129a1dd44a48749069a2b2259ac0cf16692906295853d0a6e14fc49f893b127216cc72147e192921f8416b852b129229040b5816702ba148c084893b0a6624e40218db5166e36ca520c2d71f4e25344a48481114a098c520836f05a236d4067893b0a6624e40218de1041a3dfe4a38941129619b47bf4a4184c609a413882d70a5625247d3894d0e920d344998db314160da449a87751482378449c8539127e1ec40c583cb12963f3456485fc9f9b0ca45b5c57316d53f1e36289449bc319bc6f04fab8a56252449d8b1d0a66062c49c8ded80862bc2520c949128e3f1c6f6893914823eaa6f6c66d1bda))) (q (q (ReplayFast.packedGroup 6 0x2b443cf838515112fe63d687a297d714ac29e8e1e82e71d2c4a1812d124e0bcc3a689b10a361cd42c885b50b92171c2df89cf11ce27044f6857502e624245f58b7313152fae0678575128640b484441738a7a17742ed876702e612fc3208663131627a437187ad05161cc2572c0cf06060b4a096c51b0e961d347338943136204b42da85c90b8e16fc4e788e71382073c7a0898b13da1cd4551c339154504b63a6874b1cce26c44a1851b213a04b44cf8545188e148c06b88e720963d044c589ed0f520ce43a587350dda1b8c67689e6825b2fe43a6874b1cce26c420e812d00fe035c78a412d8e96399c20e8bf90a3604b420c88e7039e3d04733874b0e9a26c4835909d212e146a096d09d0e96399c4a1874d13622fe428d8735208e279c5f58ab30a86035429089ed104a12e40e58cbd0f4a40d47a0812d0f56262c5728ced99da27a25f5c74b1cce273c28d89430e9a26c46ec890905ea42544ba90350dc22faa84ace670e96146c84e89430e9a26c46ec890905ea42545f5cbeb13d14256187874b0e9a26c43708cbd212a27b284ece6721371d2c3a689b11bb2242428d83850706239c623899f0a7e250c17a87672123196c4ed4c478a8a390a5fcc74b1cce1d344d889430a36311c5fc834d06fa0e0c1b989751b52262c6ec85211212150c70589ce97f31d2c733851b0e9a26c45fc898b212236a484cc1cf1e8142463a5851b1cce1d344d889432122242417a8c47002a14a43d4852101ae41342a289e917d6267a5fcc3931cce1d2c28d874d136242444848c47002a27b484b85910b6a16fc4e78bf91381425e29487a90f46148406b8543209a1ee2623c74b1cce1d344d889430a36103c202899f2126424448482f5188e276a84ac9c106664032849c383070a0042848c0cf1bb20c146d481cf05a5423e1828ece9ccf1d3428d908f03a63d044c1851b1cce423c3a689b903a637544da8735147e26ba847c1d310c6423c82a83830de20e2c31f851f1e19423e0e98863145a0e0c82b863f0706415c590879d0a5142361b98ff2a1132de44ba5085870641d60e782d4a0770044207903aa0db382c48450058dde4012824c1d315393b3e1c28ea181960b4a6eac6db1d9d307e239868297ab104c01c4b2181ae4102516c86305aa3ebc82090870069218e1c288628a371d244a6874b13de1d344dd8b21132a0bbc28d8a2d019e035c4898dd50376076c0e98a650fda24c429084bb0b6618dc4ec864117aa26a401e8c1e9bab28b43a4874b13de1d344dd80cf0a362c846ea89a9081a2a74290863f061a418c1664dd5945a1d243a589ef0e9a26ec067891301ae2534590899505de14fc6ea8ea1082a3d2c166830d17022c1c4fe4ea18e921d2c4f7894d16422654177906c9bab0bbc1648ea11be928b63a687491376146c291874b13de1494209904905aa05ac20a894d164226541778dd5145a21c2837c3051aa2040a6eac00f06f209a44bf8dd5034528b61a6873b0e6a00341bc897f06560abc5168312a0931d243a589ef0e9a26ec28d8525081a26a4291894d1642265417781db03a60764593893113b2199c28ec5390ecd146e3a4894d16422654177874b13de1d344dd852b0a3610344d4906f0e921d2c4f7874d1376146c28e894d164226540e98ab505aa0c141a68913209225fc705854313b1412620a859706f20dec45f451b8a561d244a68b21132a0bbc3a589ef0e9a26ec83a851b209224c40e9906ca09314ac177874920921d243a589ef0e9a318c4dd50758e921d2c4f7874d137641d454f89a8a0eb1d244f2852b129a2c844ca8e6585de3992831d07120e9412658d89a8977f361c31e4b21977e1d243a589ef20c6074c4988b2120921d344dd86410cd226a4842852b0a7e14940678912a10b1d24844894c977f1d243a589ef20c6074c49881db164241243a689bb16521fb459b80d7122614942958d95177d418e59090490e921d2c4f7874d137641dc83d906320e61b7c31f50638e921d2c4f790490e9a26ec831830312260b5c36e9007211a18ea83dc63f0dba1b7c007507781ae0dc416a50498e9225343a589ef0e9a26ec20689a920ce2e1c49882f30cce41dc83183032091419e20a837106de419a83bc7490e9627bc3a689bb081a26a4333894d05e6076c83d8a6496431d244a6874b13de1d344dd89fd1642004c06a9085153e420c4d489310cc20bcc83b905720f72cdc82450778e92253449882f313fa1d344dd874b13de035454f89a90cc22d1c824cc4312252c863a4894d0e9a26ec3a589ef1642244c17a89fd20922a7c8475049a1221d244a6874d13761d2c4f78b2112260bd44fe80d7212a21c423c81db03a61fb4498804520f6198c824447981ae2c84489863d0c7e418483b80452126318c2a283e920f6355c1ed8f47090a16ac23c50778c7a190483b50958e921d2c4f7874d1376035c848894d1642244c17a81d917a2190484a9077953a41da84ac7490e9627bc31f906113ee1d24498894d13fa2d744f250939262190482450918e9225343a689bb0e9627bc590891305ea27f4206908f97d626a2590c0cf168e0c0c590508d9352422e3208c429643104c5908870a1130bcc3b35087882618fa842c1db06de3eba841c301156942061b38320a0c70b4416680d706de418c20a8f4aa0ff074c180866b20fb37d45c3507b98c6) (ReplayFast.packedGroup 6 0x148486f90e18f5617e286fc01306fa038400b83ef06da0d340c88503158e437625290db994642a286ccdb50ecd435e4dc89d7129609fc4c950d58ebe27fa869ca0121a304b43af50cf852a308a866ca01219724c4864c9e52172253285ac9a7216a27ea5cac9e313da24bc5ca894aa18f280c4dc859913ad42de85b89aea18b273c2cc89b0a17727f44da859913a542d64dc89f5107e27b2856c9fd13d22f044f84ca58ea2329263fcc7f13ba18344ed50a58ed21dac4fb4cb58eae3292503d0a5002e33ec85d84630ace12a41f78449140e17e42fd83af0f69281e8528cfb063a0c6485d84b10ace005c23183ef023e019c2248521096a11c41a683dd0c8242b433981b3049609d41468cb5140e29544a54a07825a281c4fe89b513a6166485a50ad8cda42b4861c9ff2183278c4a5892f217304b46f550b3936e16644ea50ad869a19048598d4d0c821f846b690ad0b3242e449181ad139942fe4fe892b13be26d44fc89470ea637aa85dccfb0632047c18e90a507ba3a642b485bd096e12ec85d83ed00ce42c485f86730366092c0fa81a2940f1d7c3b08b1d103e281c17783cf131542fe2c8834d0c8242ca85eca0713c1207e4ec881f140142ce85981a303b232a479c8d6ca17719c433b81cd0c7d2f664fa8bd913c542e66b6861f216f16644e650b593fa3f6c57089b4a167067431f50b193f627fc4fa8bb113c542be85487e0a15b26dc4d789b5176226ca852d0a5063233ea852d0a50b8615a425a879ea15729544ff50a99b02258c4878c11136d429e09689630eb626da7d6cfad129142962e1836d06fa01fc00b80130f7215a423184b109520fbc67d854f0a42140c225831d023e17ec0708067031a041c184820303fe092a52ac12d13f6264c52a89e29f5b04b47d68932996b27ac4f989e113f227fc35b8cb4a1470b5c16f82d11a71428653f82be9e233c44410509f80ce11ac42f509d82ce0584193509b84da0e3a84bc161014603827c9c7551f25425603180650691422617a894ca0e71ec47dc5037825a1914765502185ae39560968760999704b435b860d0c96189a626c12d05ea3132363c1bd0d8e18a2653c00f20e52d363d88e5496471a7430c4b07850e28361b783c88e9f0a4c335820c8a3b33ec63d856e825b04b43a7851c8e9b1b5c36c8f4a8e93137c5a6451d8a3a05cc3a49021194e25844b39089141a2594583874d06ee33344af869116452c1e28e8ca70e92259c844817312c2283403f902118c6254c3308959206e2acc7d7815b11f23fb429f87af160d2c8e506874912ce329c28e90892042318c4a9817312c219843a684c706ee332c37f4a0d82e62584653851d0e92259c84490211a72105450685210a52151c477896512b61a7427a856d164542262e385c91a7141566d98766941b04b465387490e9e259c4ac85b5206e14823a6c74f025a4084653874912ce1474506874d12a52c1e80f8766941b04b43a78951141a14e43a7812d02e62c1c4b04faf8a42148c20a80cd1e952c8e66a89568a3b1d3c096817312c2259428e869d12b51476096874f0e92259c65390210de2147465e89571646256466a896496471d3c096851d0e92259c81086f1194e16d43d448db8d3a335228ec12d0e9e1d244b3837506fe253c4ad89650e9e04b40b9896111be254213bc5b50f3d05ce3a7812d0e92259c810817312a21eb436d879f0e9e04b4653874912ce408436d817312a21eb42e485c71afa34e20b9c7490e9e04b44b390210db6329c13b81730b6a16fc28e895912ae099c4b28b2319a9146e13681dc82e705cc3a7812d20421d244b382770db6146c0ee826d0f51146e0968ca720423ebc46d82770a36075c0078415025a329c3b3852b0a413ebe096874f02e640843a4896712ca09dc65386db00fa29b40ee894f03423ccc591c68d0d0a36620b9c74f025a40843a4896711b609dc28d8ca70db619ac0e68b2302e62f5431b4b2384ee04b481081d10cd6329c59487ec91b709dc096874f12b64084653874912ce197432d891712a607443a6451d8b9214723a6cc63153e17242e38f4a84ef1d3c09689330a364084653874912ce1b6c70a8dd50c72254c48b864104ee256c2da87ab18aa25946cc8e748a3b171c3f6451b825a1d3c50642778a3a25620b9c0d31646148a096c74d04ee26bc3a682771276146c7d781730db63b444c1812d123e236c4dc503b8f5a1e827d7c2770e9a26d47d789af0d3a26e27ddc0c706191cde39b88309f5f1d340968277123e26d4331893b0e6e20c44d7474b82ca0c9c685823b045909de0b9812d0a361d3c13b85c70e961e6c3cb8c791ccf076c16a8a2d0a3e364244ec00d03b63eba3a5c2770b8e17243a587a1070622fa3a5c2770b8e1bc43ce8c7884ef22743a5879f0db609da44ec01320d622741c1838520ad227683587a90c6a3eba3a5c74b0f522c841c58bd50a511d2e1c183850f32415482b88bf00f640ec165863e84ef2b7c5a887a3212636d41a6837d07060e147dd8fd720aa003446b880f04ee00620b9c74b113a27a40b9874d136204b428d8e670f521e8c37186e10f5a239c06b8dd920970c341674e6782e6426a70fca3d131522763a58173128604b449382f30e9a26c428d8663113a262c0038e1e913b1d2c4a189ed067204b4493889d13b5387e4e78beb0ecd33b6067854b0a4e)) (q (ReplayFast.packedGroup 6 0x450c8b490e90fc215a4885866f0f8945a67b8906522861904334866b220e026c3af897aa0cb0dbc3209065215614ac8a3834d0ebe43a2855c5230a423d2c06a840f0071419682b9064984740e47b88173069a0e341c4827104da45842c88c23215616ac3bc83dd225f19048a1912f2161459e21b915ea15702042e790ab0ce2459621b83e91536035403c50ab8a3a18fc21b851f215619dc16883051ab5308e7b89039071a09c413191610102308c2d5859107ba19041a69143223d308e86d8c22a2c7442428e5161810231ec2b4515f87aa105a8acc0a301b542ae32086710c7e0f5401c80a305a20b5c8ac90ab129545666a6915922aa45763af915b9e6626428acc12d12f6023c4a450d3a1a6449c04d897312f6453e48c8deb126940e60b983dd0c8214740b190390b861e743cd85af0b7e436c8a7826307060dd439790a71f5a28648aa90ab22af3534047515592e625ec50e8978a1b7111424684e0a07314740b1910902e60d34320856918f6121c25a83d70952020425883ef00f608cc224844b0146047429080670fc21e7c8aa9039070e1ebc1d483af0216436a81cc16322120dcc87b85fb031a40e416383050c7e19ca8aac7250cde1eb40da83430495454e0da824aa2a321d4429882117620062896d12d065d453e008800d229b38ec6b4c85310421a546b44a199432258c16c89909433282c50c514b8ec22e9c4b150d9a28643628a4c9e513ee27f45d88a00a28704b48a18a00a28f04b44f58751140145160d28204997f280465f894ca213028488451438ea626da3bccd8312fa1de44fa513f814644fc47751418146036c89fd109021544f6194913b9a9a1e0289cccdf040944de4f58a01226b0f3c4fc50bba1764392899c12d0c252936246872e82e705cc7b8800f22262932897c78f1ad92b1e4c4833912811cee39d89670eb227ba526cac702e631ec2b485911ee2003c1bf834d07ba190452690e9225b04b488f512b825a446a526c1731ee2003c138912f158e05cc7b8800f224a0dfc63d85690b220de41b48017069a0fbc032912b192e44a45264ac782e63dc4563800ea1ff43fc4fc50f1934e27d44f689b9161e27ea563d11300fa09b4134912d0892068c009817318f63d548788ac7069a190428e8129221204dc03087e1037219bc0ff8d11221e1644874812d226616ac06d82d10f1e32fe09689e513fa32fc4b35133a1d204b43c789d921a614f448951318312019a896c07d002e004c1f78063225943c613890f1225f10dc6c850f182e631ec00b90f107dd44b6094851ca23b353488e89e2a25719ac0dc51298f1e449e096875512c52b1e8898173158e01f400b8013069a190463d851d0ad204a488481370b5e16fc03180e107de1124225810321b61f82892c26d2247088c0d1512186fe0e040074739a23e325c39c511f992e1e3c652511d93ea1a3c4fd511ba03e1d82526ca01025a27944ca89fd149a259a88bc12d222e279261cc9e1125a30e44f94c97a14a325a88cc91f1882260a88bc9311882265288ac09b1bca25ea862cd5f0eea25f285dc78f0f1a42ec35d90c4a22709c41348684a22331144a450f180c643c2887cd5f192f43b450147398e721cee3a8875512b91ce639d873913de27dc64b8966a21b1ec439750e9a1d22802878d0f1220305ac0b1856aa1e3004c8784ac7870a0e0c007417382e62b1c8808449086e111488684710d0641c42b4510d80fe02041c8838d00260d343208cfb025244240308137045e1f84627910f0b7a16b4886510f802614842fd910d940e4394874910b03960c0468880db05a1442e00089191bd625ca627c66d189d442609c8128a20f284c4d289b70a5a2752880c07f02e6005c00983ef00c604a467d50dd8c8243663c790e4958f05cc040807f00260d3432085c3148e15a467d8463096212d4254812900c204e409b91010892112c29085fb158e1e7c86e90d921ee1ee433983a91a22436a86cd0f3045e0d34320866f0f5a06e41c381a30596129465190d521b224b44bd89d5121e264471885e2a20b0a7c58250dd802619045e980e121b9440e34a8bf0a203005c1f750ff93d626944f990fd907e26da87dc5f9075e17ea87cc6910e0141b64e78975131641b44a150f3825a43cc4db50f786e640fa87ac449086e1482879c12d0eae27aa878c1290add437e63f861b21bd43ae4fb8a03068a279265acc7f1969437e4ee89af13b626741fd8bc8996b186c1a28945035a24a2652cd6d1405281e65a8ca5137505ce503834d0c82437c0b985910b7a12cc2d68e9921ca43b4875866b194a1e3a875ccfb02e612cc74c8641140e437c2de85ad21ca43b425684bb0b22047c18e834d21d60d9c654878ea1db1da43b889f4874b0ea41d2872ea1d7020400b8641219e01941f7844b0cd2140c8754173940e33ec86f811f063a020403f8017069a19042b48463096211c425a84a907de112422586690cde43b42fc85fb0f6206341c78efb21e205cc65a89b6a1e343bc8748db515ed43be500893113ca37ac4a650ed80ce005c1f7834d0a424394652850321d60d9c6f290e8a1d74394040807f069a0e3c3db81910e5e08fc0d182cb094a328c86c90e993e6439e5d689eaa1cb280440f90d08fe31fc44f950e393ba1b144ed50df99f6047c03f80170c82170c5228463096212a41f784490896) (ReplayFast.packedGroup 6 0x2b362a18acca38f25cc1a88988a38b048c00651c3a37e19bc21b8449074a4706320852122c146fe3e283ef092615a28decca30ebd43a64bd899106a243a28ddc97706a226328dcc97b12c60d6c87451b585161cba89ac5c30b8a44d28d9c00d025145ce2d787ab0b0217e26a5c9ff125e25941739172996b3d2c16a43a580023c042d78d4b2366112421b919321e619048da80011a9619048d9866f089210dc8c983dd1e0216bc87983a5196a42f21d2ccb5074946de4b989891bfa25028dad17f13fd46ce0008d4b0c821f141f7867500c6019424684931fc2291475c8569221204a47a785af0b7e004c006910721e608c4371828904e61cbc0fc81fb039e1eb474490d5820243544f189ed13fe407c60350d58ebe25ec82ac9e113e643744a44d4b8c8219a433586db0f8a0fbc6a887a1197a1ea403180651fc21c943d587ad220e171474485c30252004c006823104e6076c853830909f22bc486a8d4f20aa352a8d8c8a9129132568b18783170a32528d7c78d13e327c435d86b913cd27c64f486c513e1000627e8000a35b09a4131824aa3570dfc2e18010a353069430d91a78ec246964ad82df1281468e1108688a34322cc019519f8cde0fba8cecc63153e16f47a543a782d60e9a8b7c00f22dd466e4f989f916e227fa8ccc5bf23262a243cf51978b861bac68d519592921dac5b951938b7e14828c8c1671e95463e35b8be0a31b25ec8c5cb79129146261738afc871b0054239838ca30f026c4bf51858b0a019a7afcb791ebe251a8a6c07f2299460e5b88976a303068c03c4fb98f5e3ee279ec92d13f23cf44c8517f93ae45f661389b8a2f7059c0b180a500ed45e641080191a7a30028bbc333065a24da6a7cdb51a9e26428b9c9ed13fe2bf4497516392e62aec4c4507984e241e28b0d14322af026c4bb897312fa3d645ef514d81020e4289ace3b1ad30044007800d1ad12b864eb852f13711d6e4f0897b13e627fc34a915c874f01fc0b18c7b0ae10e963af89e0871b15c40b9c13d02c604a2000c75b1ee200041c6913522520e940b9834d074e11241f48ae111064526438875310d62b263b48ac895c344a442b43a78f8a0e9a3adcf7100020e3489a9129074a05cc1be879d0b7e170c2d78d39145621d4441875b0c8240e21c6cf7100020e940b98f2f14ee4094410822115c21a14438807900f638ec1a686b507192b860b983a5000229dc797807900f63dc471d90250442190479780791ee201ec01b8039163e239c30283dd0d0a1b547928018874f1a2418e856e871b345c19740239a620032000d13502e60e947b8802309f21f840008ae117ce0032000c391071a15a48558471228622947eb8f4b194e0b4418083a700012b862c8913502e60e947b88023069a37fc22483e922de21ac03d887120a6357c5704dff8f8a15bc09480611fb1008e89a8173074a3dc41a68641148e22947eb8011001a3d2c71d876f00722a9458f905311ce1d5c3f0832f00460ccc6ff85af207144d688983a4a25f278450089ff226a27aa896c95b05d2241a23cca7708f215a2894c00d09663baa888d0df140245ac3b050fba20e1d7a86fc12d224e280286cc6f5117d434e4bd8a01222224b270bce1712990e9e1d483a6a137434c4bd4c4592fa280c4ff892f129604b4622506592f6252414f83129c5738ac4a54c9d993a27e26fec29f1bf90b2608182c9021532a6501875113d9308e0408386874b05cc1a686411ee20e9428e812708f215a4611836906ce0db48328ca9192e164484d85ad0f1e329a84dcc970b224362832cc970b2216f46538d390eaa1e3a611c3a502e6147409384790ad20c6408f831d1ee20f743208c2320ca0e3c76c909b0102098c03c83d507d20fac033824b21f618fc0d2864121be43aa87dc5ab0c7e436c3db872f0ce14196320837f148a00448a650399a7a1d7a611c591069a0de41be8c9722c6325c2c8834d07ba43642c8834d0b7a44b223ccc7b07ae01ea1d2cf7102e640e461183a508f20e448b0859108f20f743bc834d2252452223cc4791ee241942c883dd0ef20d348974f599eb224d285dc7790c824362832c36f22e645ba23cc4792176112483250bb8ad231ec25490faa113150c855447986de1de47b8834d0c8211e48448a072175422685584490ce111e623c83dd22862ec42b487c50cda026a5d8c97712e625ec5d8897888f30dbc3bc8f71069a376463190570cee14a483581d31e9601ec31f86b522ae1e345008913211211e28abc12d223f25ec4ff90d3a2ae25227e3cfc712850e967b8903921a60e448b083a50b561644320911e9edb27844f989a5136e3db44f5517592ca252c4dc8c11122145ae4b382df1299447e654834d07ba447a869c3a5184640e43bc8f71069a0dbc869859122c716b42d5916b194d434e61183a50f62380c832c7c50ad11ce64f289bb13523d844f743a5984640e47b8906507220204138826322c2436c1d2872f075e13e42c88f71069a0f7432090d30e71437634a808ea1a71904334866b22c635440858d5b21a5419661190391ee205cc1a6836f20ca13e486e51738a560dbc2de8547001a1204414832f22e30bd48b6c12d0ec543762c8877922da45bc503877921b945be2de8011001a215a8b6c5910c8245a486c516ba2861e3a8b4c5bd20ae3d2c29250659ee20d34320906521ca))))) (q (q (q (ReplayFast.packedGroup 6 0x35b64bc8b79128d344e3768cdf84361a12622c3bf113a2a041d28671089210dc8c990f3088a465c1f6844b000219042b4856d0a061ea435a86ed0d022b5c0ac81610232048c252806700ee328c0d98bbd834606ec3af917297631a740474ad7804629a469c8481001e0cbc69e8d12950319b468f87c507de46fc3418fe100c61ba40b291b2913b0efc1d286770ce6112421b889d00020f743208ad71502347c78d85c50f2e2c7c3428267117d2b5e1df83a50cee19cc2248437113a00041ee8641199a2a066229143013625cc7ac8f510c3d227668f8521153e17047a590610d0a18fc10d8a26877f0e943bc800109fa2a048e783bf0b2222742d885ad0b5631ec8a1856f1bfe19b453491d1197d29a686c8a68913b0f748e783bf09fa447432084f90a3a227422584370cda31fc8a3915923be451c0b28a9b0b7a3d2c7a780a3026e00d40e48ad7197e46e466f913e95af451c858885716c20b5c8748d6c913b05943d983dd0b2219041f78671194a018c03290951e9e35bc0098231113a450c85d85cf220e2ec425b84bb06a20d6c31f8f2d177a2b5c4a8489d8026164432085250b7a22748b486330c5e437c88a82730ec20a1c7d643bfa39e13f41ee8641237e43d42b4856d0892112c222866d228631ec63f807f010247848e485fb0f6a0efc09b83bd1e9e04a41678013197e07848d491b8a3c3450c8ac8c7f223a477e30b90bca39f13f41ee864123ba140c27c851d0b8a16bc2e185bf226a459c627867121e6112c86c909722b2328c2528107026e0c1c74451598ebe447a86cc1cf059a0b541829158989f1bc40e8863e95030e9433b8437089219cc00083dd0c82477c28e91e10b2205948f19143150216b48e790d903b62d1c31f8f4f014609ac0308c4f0069478e54f919d1e9e028c03080350372364c6c851e18cee111421b84490ce60f742908569150231ec89891c90bf601fc040863f0f6a06241de8f4f02520b3c00981dca3bf0f748ee9193223a44d4378863f03b6429c6f289e1125a2fc44a451dd8f5244c42b451a9a35208128edc5ab0a4147664f08d6713e537fe33887c50ef20f7432085690b2216c42d685ab21b2459c8a181d10c7e1ad46ff50e98ec243a28ebc95b079e25828eac3cf131d2ef65c38cad177a26427d6ca191f59063e16b818f203e0a1c1e451d3811e24fa8e8c9f10f15473e8ab8cbea26312d463d4dff8f163292540d14301362ec2437c96906a6253a1d2c4fd150221bc1d286411bfe030423587c5233e112433491312293060c4135131a28e026c8e74dff90de0e9400091310db21c3c36990110dae361c3a6800f194e3f5c8a382d5007237fc43e866f1536026c1ad905322924722898ca8110de0e94320868308d61f148cf84f9088a19a48a391cf2262026a8e7c97b123224d44bf91c185e62bda8b0c333062944c63d888271c9e44c27fcc2250d092a0627e8a809fb3087c3444a81874a2a048cf866f00c6019424391bf0ade35bc0098fd8950321bc1d280010c823d742228669228e2a042818fbb0e1e3fe42d891609ff319048e491609f770304235807d196a15b40b485b1014a3fe48674cb58232048c7fc8066950332d435a86d920221b5c6c3874d194e003c42788e710420b545408d38996b1a0c342847108d608942818edf06863eec6a58cb500f2097c10d872f00ce1edc08e856d0bde052a7ddc2d5059a3eec01a517393c23b2c4f551618136184c4bd503b996a38ea39cc5690e7215ba7aec7c50cea1b4c341486f89fa21ba65ac00d109e3f5c1978481104245dc6f9486f874a1b54000903b196a00041d2886f1eba112421b919321e619bc22586d50c82352c3418f010b8a159c2818343061245cc578814b1af6427c0528df9105e4584440517382de37944bd896313222e8c4a44ff99bf201da65ac001074a21bc7ae8449088a45cc3378a470daa3b4478087a10b8a358434285670a060d0c7fc909f1bf2086c76f8cb49ff301840a58a271ff2064a8b0c80f10421ff41968df310e93d761d286d50f8a1a0a505cc871eb921be3348f1b0f8a358239cc16522110e961d28641238221bc39c8449088a19a433783dd14163eae4f08d9793e60d144ff4a0b87ba16042d58ca52286164488783ed14161ec4413818900ce2c947274a0ba286184a39cc3a5238221bc2d585b10b0200041ee864107de018c032873922c219ac652914323721d846cb82d714220b7c17491cd1f56282a8e6c9010a6623fa8b0c5ab228616443208ca522af379488ac97b1692258a39cc5ab228616b463d85b10b22443c32091150cea15bc6b791b300260a240e7823104e61ad43c58738a22b15bc7a791b3168f076c16a4a69801a29a43f682d490df47041d280010c8221bc22484370cd219bc8a3911522ae451c5a3809b12f5455e8b088578b7a17042928d451e96386c42b4b47a28e337a437c3dd0c821f141f78ca500c63f847a7816510de19ac8a38f6d0b7a46cc20c90752372365c5a38d5a90df190443790df22ad21be33a864105aa076c4379160a3972c943974f6da20e1d7c7b651c392d614e44b851c1874a470c8df866f23821ec42c091c8a38346fc21b84492381472622484450bf12dbe4f089f316de27fa8e1d1c30b0215a42b691bf18f6121c25484490cde01fc0408e030bf604dc1a180670252004c0da8233204d) (q (ReplayFast.packedGroup 6 0x1b8c111831f244a0d2c142827303aa2e548ce83451bca2782912c6e30f5a46d2911c00123b948860c784790766000432086730ce211242258437232645cc09290f323ba170c00781c9023e0f741f6806703660a0410282d70ec23eaa23cc18f0002190423c8df124273bac43a882f025a44f61de87609ebb15a42b68487023e019a601c95f06a6263243ec9f313f233bc4ff43bd806a00dc16b82df05a621f21d9c18f00020ecc68f8ead18060ef4114800f187304941934c038cd219ac7ae43bd8766063c7568d1f0c820ef433687c51dd6030443a882f006e00d409690a30ec10ef61d9818f1d5a190433b8449086e0ef46018127225205a428180a4980721d4417880f115704b46ed43bd94ee148443a882f0032203c44182f311550ece0c78c390cd246fc3e280c10c8219ac7758001077a300c1f780650372448c2de85ad22861b74040848d242616b42de84b70f8a03047758d51217e2f4c0dd8cd709f2140c070913d020e0ecc081519d93e645464a28cc912bd44f6883913d0ebe258a89ed1070ebe2eae4db8949125a243c14e82db1755300e1ee882f1042214c407860718050ef633487c51dd60f743208a450db616fc8b383bd226930e60c7800107ba147409281272442454461c866d237e073464b90b1217e003c111913d063d42fe25b84bb0c7d30e628e811f024a0f74320867707da019c10e831f048a487c0ec81d721be467485f8de5187145461ee9150a44347742df85c322ce488400786f1077d48862e19220a247448c0eb800ea44321d44178037006a01e44108019025a428c50e521f843a068a0f7c1ef04e5487649689e11292486e5ae89f2a43337ac4a54fef9fde258290bc98b06a6257290ac229064d2bb635a8aeca427433c33b521193121a544c64b4393c224945a18988a41f003c0ea9122a41b21d403c807b00ee2b5a88bd1171401448e891800ea417267c29989b0a1c316bc870509f8daa427a8acd15912c5477e8ef80da9ac702046b15209879e25ca903c1db0599481639c851d18f601fc88452039256263c4478960a40300645b88852a3ff223c4b151779abe1e0c8bb897f126a2f3c4b451fd8f0645dc49a8b7312d147ee88390d0a2cb45dc8b28934a3f3032c7a551f78b5615a28fad147227d47ce50089a923e333ac4ec51ef8b2217f28e6c2cd01e20b5272bd1cd1cae14dc4cb51eb92d60d444c051bb8f1e47ac8dd51ed8fda3d2c16951eb8d8a47928f4c9791c46251a8f3c0a300693dfe7bf89469c1338244bf51e592ea0d444c551df82d2477a8f1d0b3140147860b08528a3bf05842b551cf8b6215b465a81590e1e1c442ff42039d92080c1e34f0f88e23c3a141c283049520964128875101e462443e51b9844a068a8dbc035006e002a8d4c94d05de26528cbc4710b5a15a28c0c6851b0e460437b51738ada15bc2e18c7a862b0104185820484270c541898255042545863b79160a2d3003408e8856a2cb0ce44b4515992a625844ae895f161e25523cbc797078d446e177916c9f1f0c240804f1183aa0b5273bc1850205381e6e088d495030f0c1e38307197522464bd892d13d626444488962910f0a944b143bf917e0ef66c88850874b027c01a418f831e16041d285b1237e15b422484451ced0e961d283bf031e221c0008641077a16b42d58a810ce219cc2258f11225e450c88d868504de1d8416b82cd1f1e0b7c4ad89651c0e258288dc26704be20d489c50e98d0609ac3444a81877e063c44383bd0b56450c2d69167074a2a04874800d001e3f5c6538e23105d43a637486851acb099c31f43bd874a0efc0c788870b02000432091bf239215a42b68449086e11143da847108d617ec09b818b077a14840338f4f23660b3c8a1821b0d0a1ba489787611f1e23e616f82f511f122764b98bfb12b5221e2c085af148e46fc2b4856d0892111423585fb02b204dc8d988579a26019a0c7c3bf074a190444e8a810ce2112c44390e9031e17040b4815f225e451c28184a52379063e1d283bf113a2a0444390e9031e359469485ce831f0e941df889d150219c42248437110e43a41f6912f228e1ecc00086410b7a3c44292885700ce086c342826f1ea21d8403c91650192063a42bc3a5077e22745408671086e112444390e90f66451c89785250b7a3c44000864110ae0354064876122360b5c14383c302820f2242bc3a5077e22745408671086e112444390e9228e44bc29285030b7a3c44000864100f23fe46c981ff10ae03646888185227f283c3b0513783660812788c00d1c76239c0078f11194d3cb610d8f2d00f13e3e4a58f8f128143a644383a5077e22745408671088a10dc225844900020f748cb91930b8a140c8748ad7190943a668985c50dda3fe434186850f4201e40db8567144e097c3dc80a5040a2d841838d7aa1771bb46d64f2d8392068a56bc00d15ad31167fc807895af38ec473800f1042006434e8ffe910f0e941df889d150219c421b844b0892000432083ed188a44bc27e85030a4215a42b6847115ae221c7a78f2d1bfe328a7f0c9590a5e25527a8c1b303453cb68a38b2a9bff1294083830703212b5e03e86f71969221e08691470f66046409d811d026e29a456b80e100f212947fc8ca304ca0f1c6ff89ff13f627b480f88869bff451c6af8dff0ebe44da6ffc9e5238e46da622c4fd1889) (ReplayFast.packedGroup 6 0x48941f486e30c82441c3ad866b051243cc13981f903f6073c84b90d48eb7441c32086750c7e076c853875b214e0f9e8838b2a8407063c1eb856f01f200546b7813700c61124060800107ce080c1f487b507ba42c41ea86411d92403c65f812d213532fe1ee9181197e1d842958d5b0a4a033c7d6500fa286441c65f4ec98b5a16ac27191430c0614ac65fc75f2301080e00a8d6f026e017c1018b6f87d219da101c64116de1ecc1014b6f8b2216b42d5801122860a1c1e082d70602445465f43e787ba00040c780f907ae0304224856f002a017c6b7813716de01841ea86411d9219ac88b90eb0f6e0f9c04086df21b6403a875c5910b5a16ac00891430dbe38948ab4ec98ef216441ee8641228e467c8754b6fa3763b24320902116dd46ee3d885ad078e0a2c00851158ec244528dac287078207e4139519fa3761e2a8c0c9f313c227e434791d8a2e7190489f4b43a02a0c7a07cc18f07ae03041ea80f90b8600445a183e90ce22eae62786769687063c1eb856f023e112407c85bf0b5e03042e1801121b60f5491286e31d122d0c33491070c7e06ec0ed90a70cd219ac6a886410612140c27c810b0ebe2eaa5a1d0f307ba19041f491070ebe3eaa526c261049503e60c783d7089215bc06080f907ba44743208a4d025a4762526c3dd2162447464b8ccf023e0fac03383e907ba4474000864123b229340088b2584320c7a526c5bd0b5a43ea141c219050503e60c783d7089203042b7800101f22934592866b0cd21c9438783eb07ae15bc18d8d510182190480a87b70b5a16ac2f485ef0022450c13981bb03b60c245a1850302162eaa592ca4d0cd619a4392811f0c822c9289ec96306a6264289ac989101a256a592c3eb1649440e0d68bde964b005c0da83dd00ce092c10c80110b7a16b48a191070ebe25244ff89f313c2440c4964a4d823e293418d864107ba1c943878001164a0fac80a4b259f56451c3db8613164a16b40088f6d839e09ca526c7250e1e000489a866f1eda004452690e5843207bc1254f6da28e19042de85ad1eda439289ac3e90ce9403e39782610c7d2d0e3b08a17942e0b94173891a8bcf14cc4c143e780220a5474340f981f219ac0c783d70ade030408f800107ce2d0c00886df0bce019424691b50695179e07c818f07ae0304320856f023e19a4335800107ce2d0c00886df06363544033901504821cbc13990db0bce06ec0ed85ab21be425c1848503020e44ac5d5cbab12c52d0e743824114990f9e00b81b507ce29361f5806687cf0f9c1428a4d04950f9e807801081f3451c0c783d70ade0304224811f00020f7432080f907ce19bc0338b43002e06d4807801104320a14125500f9d0e329611b831e81f303e48a3818f07ae15bc0608449192e047c2c883dd0c8219d4652900f0022436c14491caa01f3a1c1f5828f00cd3a1e25684bb0e5d03e68a3818f07ae15bc0608449023e164400b83dd0c8216b42d5801101f20f9c3378067036a0864142824b168740545a140f9a28e063c1eb8449192e15bc08f8017002a00041ee86410cea0a24526831f1fee3eac87580f9164a489c246901481f30a2432081cf04e61c443b082d705a608148ef80f301f2180a592d1f51f55293610c826b149a019a224c0c11e1e43a400843b3850e11e20c7c4490766063c00086411d0e2c9480783dd22e6121c7dd91351eba4832807c3b3164a00040c784491d0e3eec1ee900f1dd64832807c001031e46047434b258002063c2248e871f76190489e900f0002063c2248e871f760ecc3208675088a2c927ddce990ace4852592d173090e3eec36a85bf1eba1a148798b2504420d040334fbba2e6159c8a383270442089c3408067068205145928fbb2251403e224818f00021904662900f227b467c2439212a01f0ecc7438449031e0004320900f0daa4604341500fa28e403c2439008a26b45cc2b39215064e08841138067028a44f489a9128a27b451c43a913d105d46062b38320a01f3bac060900f10ea376c41751738ade0c6c344513582d202927aec5c5024e29bc8944e8788920ecc0c7800107ba15a42b69025090e11c41108f5d233e0c7c110812514ee09148c081251d0e2b5c1974f5d8892063c81282210ada04942b484710766000432086731b2e451c18f8a77067e091459288651b26003a6cbc6d50f512c96309887488f307241394449831e3d746f880c1226a0ecc224914708f200041ee86411b2e19bc592831f0446003c2de85ad1eda3292592d1351b2e467c24680650cde112464b818f1eba37c42b7811f018216441d9914708f200041ee864106360d2c14990eb1f5645cc2de800f03922c928b9d0eb192e451c91390fa9b2f11240c78f5d1be215bc08f83b308f2000432086752442451c1ee917316872d0c3098d96a2e737c42b7811f067e45ca592cb2504e5489e592910c9ebb44d41d98449228e063c23c80010c8246fc7ae866f043a0c7c19f8613244725244f989ff13222a2c4f05135876619c4224818f08f2000489a8df10ade047c1ee8c97216244ec1949221863e08748b9c3ed00cd44d67ae821d063e0cfc8978673228e19047a881cb1f5a1d82224c479031e00048b981252442112433787c5148a003c371822303920a241394449a442063c23c83b30002190433a8449086e11148c9922321e645cc08f83dd226a))) (q (q (ReplayFast.packedGroup 6 0x26a363cdcd0d8e27aa777c6411b9a16444f989eb0ed24a1c90690b307e24a026e6c9eb13e61b147b14d1b95262522363c9f31b9a181418789f313d623a4453920d0d8e2eb42518eee8e9b03bc4ff8769125a278433a9147129206b468d874d1de225ec927809a9de31d348a3867501de24b44f08949035a346c4ff876922ad1d3633a80ef125a27844a481ad13fe26448ef88a1248a25ec94e874d14fa358c86785cf02d605a47dd8ef0a19f1edc23886d709aa3a1c3438237219d29f653e909b183e1b5c36c9247065d307e4328c1f10e929f61bd8379065e11c436b8a7d0d0d1d362a2874d0b8216f494d529d8b024aac8cb85b1253748fc1974d1b9eb227fc00085912556026c8f1897b0a8a346c3a6929b202a4864662929ca53725248ef92448e9b49cc06b874d25354a76389887524c3049c84d8ab9064e1704113800ca49f1e3c927804712f5493e26f929f202a1e3c1a69008a48b2644200896287ff1b341ff8626a4330da41b5832e9a371b5c26a84091a35453e1bd8379065d376e74c812710e903be0778925228e19046ed89409bd73ff4812471388e6493a077c6751bd63d6432080ef0d561c6438d884d1ffa1c4c8a3809b1ffa19048a78613023e4982389d1470a9e180c0c4861281df451c0778769243224ba077c641228e19d46f5871301de184c922809b1232455e3c7834d22ad491632091471bd603bc309809b0ebe1d846f282f308fa2c748d0ceff1269455e7ac8f91a02a402277cc53d116103be0008675228e190426f854f0b024aac8cb85050b5616c407786d9201e4912077cef91ff21a0c22984730ace011407791a08e2719048a386751bd63d6438992a09eb31aa423584db07da161c24c47138cea37ac2c892ab228e1c4c34686ab1ffa40943208a9501363d62389cdeb0b22451c38990c50ed224bc620899325521b5c36c8e3b06d604948ab925c8e2719d46f585912556451c32087131246166448f88cb11ea37646f247138cea37ac2c892ab228e1904620876105ae0b9c17982fd253a3e4480a92a90d6a1c3c389878d069a0f0a954d0150b224aa48128291044237e48a952a9a02a4aa2956c08701120e6a954cffd04424aa434352ab8a9e16045548e0301f2465c79787190e1e1ec409b815900024a040c68ff90a0a02bc01c52a98aca0c92953cc0d1b894a964269228a5471b6414583691f060f1a950c9270ec20bcc4a1529f8d52000494c529d8b22261c4a888fd0b321f544c1529b8a42148c204840501aa3fe48c041bd837a1b3c76552998d5211ac2c18498a52f11ac24c52958c820f745fe8000a52708741bc9250a51b1ec4942c18b0e9137ae8a38deb228e4a34942529182b204dc0c6528f89be15242fc528da28e19043628771178206ec3b082d71b660b341a68a8ca5171ec4944c5811c054a1e3628bc90f160fc42c892829bd727744a28deb12514a1649389431bd6276a941c5450a414a0655484df0a9e160470180f90e32056409b8001031a114c07d8504a4ff0be417d88f4a4fb24e47fd8980a4f73fec4a6526da4da441a93cc5b10ad949de2998a42a4eb031c01a45a9919a22342d452738a52110429152718b5649b2937c13d0ae149b629585211bae148c4798d5b0ad215c42c28f4ea4d724fc16f8958a4d324e416f8952a4cf1f1c40d8430899b444c197431186660a7c188447d85e60bf447b4431886210cc23e84cc9827304c4db5265a02a4202931c94b13263fec4fd5261a02a15bc33f8324a4bf0cfc527513da27a280292ecffd0ad9496e08f834aa46b0f6c03c5129a25229da522d235148949662e18fa8a4af1b8439752558dc21e92929c37b06f2003a928c32704e60494007524f880a0f6a926cc690ad1492e1f88c14a4930b5c166509b824e426c53b5247824a000e73c8003064111362ff844d0bf928de51b807aa48b003c00684811bb6203a197c00d065d490e0078011001a414c299883299bb444c66e51858b064612920c54b20e548fe889923aa47b23cc294523b8db23c8a78ac0111e963c5291cc4710dae1a0a91bc6cf0fb509ee3ed880104f548d6236807aa46711b40085231932248be5b98948a45b152c915c18b01f148a67278066a44f19043094afd93da24bc4ff899305f22bf2910c2450695484e2b88127043a086401c840f23e948364f58bc913e548069008e3aa3eb0044092857098b714842a58c5aa3bf264419c8948949b29340ef4d739ae638227c7cd511f1d476609689eb0eb2258a8e5c5f3078d46ee4d0853913a1467e34a8988a30300e401a8526a2af40541108cc5036a445e14890150495445611d8688a1d7405419150db8eae304a526c267149943564ff89f3170a2782000c4fd000142c62b1909b9cf23ff282ac21d064d405e2de85c10021403e2d685b100213b260c58912940f281c8e84283a02a0a0c0334cbf8432019a5b7c0631ade15ba0c7c34b063d00060c783d7000215a23dac97b13fe27cc4f089910f2f1a54799475b85260c041e042039b1e27fa0fcc97b20aa27fa07cd0170bf5000607c818f07ae000406084490406170c2d7801103f21d6c3dc901907d219c23adc3d70182170c0088017002a15bc6b78061046204dc02f8b6f236a0a1c3cb41f9840616bc2e190db031e0f5c06080110b7e005c22480f9002a15bc6b78061046204dc39c83d50002) (ReplayFast.packedGroup 6 0xbd4684476380de30cc50091470c822534877866f135247cc3d89011161a26ec41785330ec6062c17a8912961b0a4c50091470f623bc480889131cae2c32619c06f1402451c60fc64123521d82609c25f0e5d2b9608f856f09662b92606c16b1bed2b9690c83209483290408f887984d20c82417c33f202a4614683481b85161b647c14815934a27ac8088c12900f154491545f580222052261c84d0db236b21f1d01506d20f1a18ac301171635148db41ff86560bbc1cb40ef92da0a7c49d406fa28e07fc03780ef1b9a27fa077c64101de19bc0ff806f062a0f8a218c42117910f8e8a383e324161d7a1f1cc9707c6222c80e43e39866268218ac06f03fe03bc3378641228e40444178641228e325c808878b0d8a46ec3af406f83fe03bc33791470c8221e44f589e1134a27fc037831512f60f8c4db910707f61da43c7825716920d344c8896315ca145a1f1c879062a25ec03780ef228e07fc4ff89e113aa19bc4d2876913d62be447488a710ce1e3c12b8b49069a26444b183011b9e356c261850e862b01bc43c89ff0ed207fc077866f228e1e2c3c786b5069a0394093909b24c239e46b18ffd22523c7c775816908d622cc2ab8cde81cb219460f88750d5621342398ffd1d0501be0778879228e07fc4ff876900de25ec3c5878f04ae2d2435a834d132230344b1406f81de19bc43c89a513d640444db8581062a19048a381ff13c23c7c4a483fb0b02174c4ff876915f223a445381e30df61e2c3c786b50d9e0d3466f852b0aa217d4487899123be0bb41ab87c700de206c40384310a2e03941f18b5895cb2bac05b81bb001521e6655914710f243140ff878f069a2b94077866f0c821d7c29c91c31ab6095c5a4898712b20c1c8a54cab90f243140ff914715ca03bc320858119561d7a3f5c7eb126932ae3c7834d0f161ad433785330a7e32ac4b682571692260c6068a10995749c42d58d79245a32aa43cd15715ca451c320902522ae2b940ff80ef0cde451c32087690f161e3c35a834d0ebe219429c910724c221e4239868b112a089c80b8deaa2af2b940ff80ef228e19bc320915723d61d7a808c5810b56150c80851eb8b0214ac29989b923ee23cc8ed51578cde160478f83150c821da43c5878f0d6a0d345248cde9e3f00043e28e8310992b960ff80ef0cde451c32089a71e3e455c4b587690f1e2d241a691eb12a61d7c7dd8301220e356c2de85c123da073c57251578ed219bc4b5878b0f1e2d2435a834d23d630344a94f1f81de19bc8a386411e3e24e43af8761220e356c16b82ef24d2033c5748980a297441c6e78d5a9e3f19bc32083150ec224e417792691302376e1b38f908beb0a4c3d89015078e17d40c492a499bf141480486af202a3c7a606c301052619bc18a87b107920f0c0c481830316019c9528041048a135c10281cf0fd9143e8ab92a6862b137494f41ff81de19bc8a3864103fe27844ff831512921da44f9869713d61b1430289a511d2229c433920d17821e34251825902ae1f6c5da833d17761f3a18ac1ff13fe27844f586050b2203bc8a38949062a25ec2878ffd24ba3cbc2b4846b00ce046408e8875219e29f6346808e8a1f27ac2c89147046a1aac66f89d512f623a44538867231a15ec6064315929227fc3b485910cde19046f586ab051e29f48598ddb12c60cfc122829d132244f450c914b0e8e02dc2878be3136e06ec18a85470a4549162bd86a318e148de3678ecb04b21e32606c7690b36167460692a70f9e48dc3c64ddb844220647ce88748b53376c2b841ff8b2203bc33791470c8207fc4ce875f0ec214cc29c853f135e27342d4890683ff1644077866f228e19040ff89a70ebe1d8429985390a7e26e44eb89110b5316049168dd9141d07fe0ff914701de19043b085a90ebd473e320875f0a5614147dd856d01f2374c0c091088b5316443378641239e2e1429585910ab215cc2ea856911e614849058bc9175a2f2c251850b02ae16a28e7c9a1128a46ec299853f05de16044d9890b245a26328abc6a5066a3382808d1f711e6148238dc07b08ed07fe808884d0d561c6c38c81ff0b2203bc33791470c823ff492e81370bfe3eea808d011000216448a386411ffa49742b4846b1862445e5248504a19f48e4867800ea0b3005c82c50cf8db23fe2812cceb13ad40462c881ff19be03bc33791470c823eee3af876124da49a429c926a99bf0184032858115523cbc8e781292022337c0114f9d8366087c1254ef1860e062c1e54eef88e622520ffc59103fe1aac6f541ff8b2203bc33791470c8207fc4ce8eef19d62732777cdeb00ca42cc2c091cf14ee465c77888208d8f11ac74c41ff81de19bc8a3864103fe1b1c417c99f19d6273a363c5911bd608847dd85911bd60a3c11080652166451c3638127213620642b8833f048a11c43db84e10e5e41e48088f9d06f602bc0f083148d8f21e4675883283ff164485986410b022aa48cb8a77204a0494778882f0d8e16048cb8ef1105e0a3c11080011dde19043d8833f222e07fc1e583c303160d9c47c87609f3b426c7ce800ca16711cc91c923f23e93eee0d98df903461ad40dd90369de348fc0074eef89ba4a62363ca67110103be07786c70d1a346e49689e11a3627aa3a6d18520491b1e077892d13c219d48a3864113fe1d346e685911dde0e4c363897b2516)) (q (ReplayFast.packedGroup 6 0x16fc6fb92591e021b8c44091990a8a3c52440c5bf02ce058c44085708c2701bc30988bb8b7e1eac435c12d0c8221aa309c06f0f56184a440d2732479184e09686410c2619bc7dd41ef80de1b540f78719117628844404f83831217fa440c06f11021a343cf85c31e3e0dd47c14f1f9e3e38ea7c1c7a100dd3ca618383c89e3f3f5c04784809d370dfc4328078917707bc03786d50e3237dc09686410f3e16bc435d01723f507be0f78e9b00de1b540f787ad1102433c78f886b0892291c3cf85af117619bc741884f1c753a0e3d68d7c909f00347eb8481109e20841998df2917701bc3d686d50cea3ca4149872e90d701bc3d68f1f0daa220486785730b0216247fe92a51e5219bc26a886b0ac242ec7eb8e3b16f21202435c88116a21e941ba838d10d507be03786d5025a19040f78df711763a0c3378f8308921e7c2e285af1eba433c81c4f838daa16047fe85871e520a3c39748bb80de07bc45d8f830892171486785af0b861b546fb800107ce19bc81d90cf036a0d0c2248079203a433484f501d86861b548d687a087cf04b41f34f838daa216a45dc06f1d9207be037812d0c821eac80e8f83117503de03c81ef00ce047405885050296155c07b80a483df1c94812821b03dd22ee320812d1176407403787ab1f751ff600680110ff943b67ac8079204a019c866c11d016214140a585530325409610d9026a03b190409690178cde184a45dc06f0f5604b43208e830cde22ec7c1c5bf21f522ee36a88bb1bd53ca676485c309c13c7e0318065213d3b2636a879e889311cc2244e9b944201ba741c12d244d21ae00688248ffb1ff44354df78b7e1e7a440c3770b8a1e923fec7fd157622026bcc0c90069358e6bc85fa9a1324fc29e88f69a0f24d417a88fa983f099c0d081e0961b1dd43c54a67848a0904102486d961a262a198c4e508a501be0379147225e0cc443689d9129a299c3ee891294cf0cc4320914700de44bc43686730ce2299c2a9875f2222207c6eb80cf0b7a170456a8ca697d722546f54a67866201bc4fe89ef225e49ec4ca486d8662280c03789fd13ca44bc3398671228e19042ac85d30ebe1d8429582d7183e253488882f51226062c021810b0212032c2c0886d192e357c8cb83671ac6329a436c2d70d3a21b4478808f0c861e043bf897f06520cf42bf8367210211ec18f83c1046e30c2198c06f225e0cc45f589df13b6278c35d876914ce42dc60e4a6786622fac533806f225e19c433991470c821d7c3b0852b1a9246940218bed019e375c0bf852515aa16f4008800d1a112fae198806f225e451c3208beb1a0e1d7c6d683cf100e14bc4eb4dad939e14bc4d84d0793a6309c4da4beb80de0cc4533912f0ce219cc8a386411b5a2fac6834dcd93ae14f44884beba28e01bc3398671225e299c1988dad0c8215345f5894b0ec20b7c4b28dd7019e16f42e08ad51c752fae1e789cf12861d7c3b082df12ba2fac06785bd0b822b544734dad93a6251c6d687dd121936b6320854d00861d8416f89611bae033c5f6815f0b7a149456a800d080a342600780389a0f341c1e78c59939e31644844d0793ae31644884ceb879e274a198c06f225e0cc44ef89db13c61aec3b48c1d0662451c03786730ce244bc5338ceb13b6277c32089411a0e278c35d8307008615540c581090b22190468b834d0ec2469406585810bf6134c8f690d9155133ae320894119d6341e794890699d73bec8d3433194ce01bc89786710ce6451c320833113da1da46838d091362250c3af87610a5614dc16b82df0b0224244ae818b008604240658c1d0d6a27c48cb8ceb11cd35e625f86fe9a0f19042c88d0913621d7c3b0852b0a6e160448482d70316010c4a181090bf60b7c269895d01962aa48a088e714d20c646834d098c821d844a182f505be242477d895c9a0f0a1c0c5804302160f041b491088663299c037912f0ce219cc8a38641066227ec35d8d090ebe1d8429582d71a0e201c29b89110316010c4a5810b02120b7c4b280cb0b0230743c990ed069a465c7a58d63839e4732683cd0712220bd44a54d0980de0cc4533912f0ce219cc8a386410b2216042a7876105ae252c17a82df122225940c580431df604242fd80cb09a63d2c554836f21b1341e77d896519bf0b7c4a5433194ce01bc89786710ce6451c32083cf0ed20cc43af87610f160b5c2a785810d6a27c466f91970b5616c44038537121a062c021810915e23d2c675c36f039e0a1c139883504090cc61e786050c8216443af876119be0cc4403850b0c4d337e16b854f0b021ad44f891971e5e2aa42b4846b0662201c29b890d0316010c0858109027230c40b08f4b074a3d3c84b828d03924a4a198c94705ea0b7c198890c99570b7c5d34c338452068a586c2ef1285299e037912f228e2c343208c331312299c4a04c338c82498c1e7898f14ce251a586c9e913b627b44a18e9b13152a0617788f6900f26d41e789b88ec72a04190406f80de28048a38641100e19bc4d4876323e120be397883d0d0d1d8e03788070cde26a43b18a01228e19042d585ad0b6226ec653853318661ec43b282d7129a45ac4178ec9160d201e03790cc8ec701bc50091470c82201c4ec87630cde33ac4d4476380de201c3b1897f228e026a403c06f186628048a387b10b024a244d4894d105e201c489482f8c82) (ReplayFast.packedGroup 6 0x7d44c889e101ee25ec4fc88df13fd42ee0fa80f72176447a877c97b22b627fa3ccc799115d42ee0fa89e101ee27e44ff869d12f601bc3d490bb148e15b40b18f33065e0dd44c850bba1762782876c37506ee0cba866c1f513c203dc85dc9f913fe1a744bd876f18d142ce25a8476a0b3480c4f4504f9cbe1e8a611c07f184540ee1c187a8a053190472a501d896a1bca80bc07f00fa1bca7f5c7af16a12c3e4ba897912d625b458789769fc31ebc6c54d298dd634a27ddd1851fa215a26cbc1870bf531860518c610ae212242b64d3f870a2cdc8274c599ff245a403c48819ebe460c6b6444d88e222521a3d0f70f5107d607b867103ea0d1c2c08aa9239211340ac8fba868f0d1c07b81f50ce204b403786411102316469f896519be1d8269fc7a304e2407262cc9d7025a311c8be4881868e275c0fa812d00de19046fb917c868f01bc07b867103ea1e8c3cf834704e204b432088811b2e0ddc1c2913e91031bac25a8779223a49321a3c271110249cc5448feb1e9508ee425823b068d2f364c48a2f12b52c8e538810915e20e0c7a54a7182ba059c084479988d629c20fac79901ee19c403781f50d5a00045918aa91f7601f40b186f30f512c8e07b81f50d5a00043cc8671025a01bc32087b9164634fc3d486f300fa3f844eb812d0c8245f42c385890a8a2f32591c0f703ea1ab40008799025a190459186f300fa31647f0c56d2212445a62cd11d18b12f3693991931e9e10145e64b2381ee1e64339806f0c822c8c3d44c598ef231a2524c2df1fc107d63cc80f70ce219cc0378a490f5e16042b4846b18b216042b48f2f155219ec34080011f763f440918077068606cc0d181f51f3931665548c591d73058c3d44c59825a19047dd800108961ea435988a50486091c89c4a498f3203dc3388673025a01bc32087b918b229248bf4d3f86ea0ddc71d4a4980de03dc33986710f321ee43208b231491294e14683c09493316409686410f521bb46cb8a531e5e15b475c841b024604647a3846b0cf61a0403b806700023d440fd8a4908a5294e3d486ed1b2e3ff42c3828d09ca2cac2958d3f060e010c0bf810b078213fc124823b08a6294c20d4d97825a0044006800f22f12c8e3dc837506ee0eb41d48011001a239c3f6800f104200cc00c8605228a2c8a62cc6410a8a49cc87a91930e260fc42218d97197a1ad43768f4b019a034c0b091810ae2497410f81b30cf60a3412583b514ce06ec096862d18b1365e1ba88811e951e6607b8d970d5a000403f86710ce604b403786411f761e6462387a9095e12e425a856909ea114c02191bc8f3301fc7dd87b9025a1e6487b83a9075e311c3af8ded8a5637b469f4fbb8b022aa42a78f1fa21214126cbc0f700de1bac2388d97115e125c2b44d9788e201bc37586829b1b0e0484d8076965704b45954cb982b204dc8d945a9823a00342318066862312242b841ef8ede0c4207bc0f703de01bc2d48c8519721eb46464cb983de01bc07b85a9190a488c91f884d023e29ba072cc850dc60dfc07290b11eb916a60378f0103de01bc07b837f07020cbc2d49258902b11c440a926f148d309e34a8beb8ed62f5e8ef8780917711c45f545a980de07bc07b89ff13c227ac1bf8381065e1c642d489f30d2a3dec53b856d0ad2291408f8319063a118c033902703662524435ca93125916a623890b30b5103de0f7806f01ee1eb44358f01190a223e37187a090d707bc07b806f06ee0dd419787ad24b12056426923881ef01bc07b87ab10d643cc2d781ef0c824a2476489f317ae205207bc1ef00de03dc8ec90f30b7e3c047dd897b13fe264419689e11b1a0e141c1832f0e3248e207bc1ef12f627fc4c8832d13c22ed407b482f870a0e0c92c832e81ef07bc4bd806f13e61b5407b8ec90f4207bc0378c850b863eec36a899113fe27ac320838304c609a44b1888f125a19bc4179107099b1a348ae40f780de07bc4f986d513d6278438c84cd0b8a16fc3cd8c85219e03dc33a87190b8a433c00086d5068606d442d844921d903de4db87250e32190433789a507f62bac0dd827304363ff482c80f6899b01bc0f789f31b2e07bc4ff89f30e3201bc00087230daa0f9c2249297148e15b465a84cc87cf15cc8c640f78e461c6400092970cde0d0c07b41ef80de0f9c3d68fbb0c8207bc4d788bb0b5e4a2459e899c917704b432090bd0ebd07be03783e70f5a3eec096864103de16bc2c08aa9251215a43e288bb06da04943d286e11ec122ee09691ce83df01bc1f387ad025a190445d81ef0ec236cc5a892590b8a1c3a0f7c8bb03de01bc1f387ad1f7604b4320875f0ec22c7461382f30d2a24ba613c7ad025a37945a88ed124b217143718f1e917701bc1f387ad1f7604b4320866f21f507be03783e70f5a3eec0f7812d0c8226cc45d85af251232e44d048bb83de01bc1f387ad1f7626cc0968641184e2742387c37d20523fc2309c00f002220821f3c641025a405c037861307ce16042d7812d0c821d7c3b0852b141e4384388903487cf01bc1f3806f117601bc309870f206a04b48b94f618d6a1b8c473800f001a004482988331ec2208281cd1b300222f32435c5af15a237dc440919924b21b8c2a48f148c2701bc43585af0c2604b42c092890ad21f148e7502587061e8280ec3851c7521ae03786131f7621aa1f3c3e71f77)))) (q (q (ReplayFast.packedGroup 6 0x6297ac7c50d152b762e18adca5e71ba46d152f1882e4ada977cdf519594bb695a83d9256d4bae2398f54a5d31ba434552e78702491a972c6db20054b8e63b86f11ef1364600b800f082e1bc46c852e1801e448437892b8a5bf1bc403c84070c6d4b761bf8f0ca5b7123c27252d98dde104431b52d780fa48b22f6cb65001d0f8e2f683e2a5ab159c23390eaa5a7264c1a98964a5a312dc25d8636a45b48b4193426184ca098431c52cf84ce09ac31c52cd824a3d6a965c2210d561a12964c85108e622ba188c127062229da69ac0631a694b1e23886e715214b1625a84b117a530ae20883da86230c4461552c3a56e22945448638832b09c437a40dd81ba06540b652c18ad215b409292b707b200e251ac41114694afe008800f252d4af6040807f246615a295dc941053a256a5dfcbbf077d4ae631c81d7034230e480152b78c7a361c31b52b5896a12c431b52b38c7212e431e52b189561802957c12502ce000a955c6b51a294aa62b6857109fa496e2588450a4a3494418f83270482496a953c0ed0bf5467e1948ce0980736646018353233d293e02a8a4ea54b091c0db4b25964a019a950c23d247a0c9294fc97312ea25fc4bc83cf12f9201e40389b0a53b242448683cf120d43b6876898aa537054c1cc520992ce48168eb895c9f1b3e34092909b242a01da7c6c07d00fe4812327d11d0c9e277a52dc07f14da0e04904901691c3250c4a6894b1f1a250244fc06300c21aca430c861113e238452d529990b2225c46c8a5aa52f00e401a8528a52706e46c9528b85124a1e0e7820c90f321e4192523b86f248ea940c695128949ce06b8f4aa3e306dc8f8526f8a42148c937840924e5123622c8457091a139293dc7ed053149ce4778f5b8ae23d6c2b6516f8b7a17048b74f3f86f23cfa938c2d9174d49be290852307b249b64778570a4d709140dc52638a4223cc2b4526184ca0832927c37906f61fb4168524d863e48f6124834a9667033c5994cdd848a33728c7c4710add193e4ed8989124a2774327918ea4733a6c007912124112a0e3599157150521c6775887094f329e41c74c778fda3d2c63b8d38a45b39e41164625853a0b643128bf4a45717141c087a2a44f15f42ee52198dfe1adc494520d87024822410c8212412184c74dce9b024e29ba904c125242a4822410c37f22420e040088820a41301f42e28d8d240b11cc8fa4e9b8dda089c74d84730d15480e3c7878b069a1ad44324bf58ed22fd28f9cc2913b9201e40389aea3af475c4b251d58ede1dd450150eda3aa2622447c7ad23e6496464290ed111d47ce3d687a324b243b28f8c20f041609840f04b119d1a243a3f5c7eb129918963128b10a2d3011478c4c938e62324c3954e7186ea39c2885c00d0022003c41950a389221392850c4eb0e8d3b262aa81810bf934762aa84df1a3920be3d58ec88fa320bc3d146cb8d961f42381c3730e0537fe0218dfe9a53048c6944f6f9e96428a56fcf6f036d1d2e1c1874a828f05ac0a341bd8ea206f23abc6e51bee3c6c56f879f0b92229431f88bf04d21a2c889848b1fa902fe3ab82c1017e02f48504e75825a442a572c34115c92b5e0088ad69bff154c6ff4ded8cba39d26c1cded14250cc60198330940f1e245034d299a5245a264acd831929428e3f690a29edf20d47b74ac38ea62b0a023c789008d09ee044827a98b7104c62d4de5825a379288cc12d2231436603e90d89ccf16042b4474b8de2399a0a3c07d0e9504fe0a3813e94d719fc5354c798b8e31e25e5c645179547263a891c8903717bc40d48158b8620521ffc75307fd06f632481bca3db13fc9024c4d8a7e3132837d06f02093fa62df8fe89feb0df47fa50018cd24002790c7551e41298e2988a62980304b46004b13825a2c4a3dec12d0f79130e03084c2995704b46554e9b8dda3a6a7f0c5bb1fc13d767ae8a76a2c30a7c8b051db8a86476a1c6c38d1e5d44163b79104a35705ac8d54c3f825a30fa583c301160d33b62da8cec908714b44214b358a9a2cd27e5c5471f9537263aa8dc8962b04b458a4c41825a31023eec12d0fb929960ed8a649b6304b46d84765825a1d9250ec12d143935ce1878d729fa702047e950c58f124312831c79d20c5020e1eb808280ab092402a4de9860e37a28f5c08701120e7235ec6bd1461473e5218946a3930d543678792a37b1ea416786e30dc247e24fbc9ef13ee27f441f89a8a36f12c422c51ad8e66348c27051a788322a925dcc4ed17711b163628c5ea32716646144401834a10028c1c45908b639fc25c917f98461ea2746c34f054a3a326b6c00d00223d548598063091204a42b64ceb93ae27344e78ceb13b1336666c8d6ca2fb026c4ba5059a0b225e28bcc015216615c28bbc57322c545ce047894c90430034410515d85b622a28adc26d03c1455e24b86b2a29701dc03d807920710cc601c807b0661451644e89e4a2831214271513fa25225fa89ccf331329184e0068612a25348244bc51178ae645da87dc19d006d43de291852111e63f9a7e3cfc7129943d687189e48f2f25d44ed89e713da1e5c4c550cd85b625227f3c5691fce15c285dd18d13fd237e1ba87a883eb07d407b911f11be01bc0fa90bb0dd61bb419789e101ee19cc4bd89f913fe1dbc34e90cd1e5e15b42b48123023211ac33d887500ce0a346678f9c91bf) (q (ReplayFast.packedGroup 6 0x3f9c2b8812300b20f6c31a800b2127409c868508fa23a466c3bc8be1192a40621d7c661133908ce6b28ffd0ae6441c1d4805f06321e7c11987ad075e2fde5fb8ae79b6a45b21d7c05f0752363418c83af15cd363603f8d8c875f1ea41d7838303a6400c258863a95cf017c3d483a9063215c40b18ae7075f28d41c342338f521e7c52287b906ee0e8c1d69003256a08ca125c9f913c230944ff42338d5a3d5400982330496069488f8881075d359688383a900be3b0c3d486b50db62b746b286649d8715a495a8ec29acb0c6402f83a9220e29146b286b50dde2b7476187a30f722e1c81389a513f241ee32b89e0a04f409c8b6405980b201da813d2690cb6469280cc9fb0caa278a780c28d078207b41254ec38ada058c9614d658ad21ea45f58377256a22fa5f0d0d10efe27fa419c9f9125a2f844c843a98c82017c18c83a90db619ac3cf87ad10652f66009834322a520de03f8163070a3d6c2b8801707b220da419d13317ed0ea61d485810c8215cc88390d123350ebe5ec89fa875319dc320805f063215a42b687c5075244741d788330f5e2fac37786311ada43bc8688e551cae423c5074beb8ada15a43d48163070e074c76188be875f15b4320807d1e1a44241a683830fc21414295855121510ea602f85690f8a15b433b86410632441c52288330f722b7435a87a9068e0ddc1d483af212e442428288bf0aae12c408081fb0c7d2b7688e90d1134a27545d489f8906719dc3208add0f46058c0068832948b1bc478682e78f3e0dd43dc405f80be1b6c2d791070b8a170c18c8a45200628d45f585731ffa161c14284e11aca324c396879b047a09cc0ed82e7134a278432f892c85cf24748b6892505ce256a5f5c05f0b8a170c36d8a452006322c2d78a35063237f420b863b03b62faa6fecd51002a4bb431b86390e7215bc1ea81db0a0a04a484b83090aae04dc0804d65a20e322c8688d0f992a27fa645c7ad1b11291602f866b063229145fbc88f13c224b44bd8949114226425a1c0010a3a3a140944a458c8216bc8fd4a358de2368a441c9e113fe24b44bd896322ba252202fc05f0b5e441c2e285c3260a4adc97f827d0c720744985921d0ecf19948684633a3a625c202fc5910b5e190402f8573220e43444d289b713aa2fdc4fc405f8c8216bc8838c8b06321bc432085af220e170c2e28d910cee313c20b83d9002a15bc094805f00c204dc118863306ea424c3f08a190ece447a429c97d1bfa264a319c7a1236a1ee218cc3190dca3a6c27388bb199a0e0445f44e78b86171445f431989ce1b6c319879f0f562d0c780838125ba0c642b99107248e429c320875f21a91c8e51a8010863315a42b68a77023e0c6418e9233117e2144258846320f6019c87d90268c672d0c27385c30b8a364439185731ffa15843198725001a184c71d8b8510a51c961bf90b08c671b6c8d592ff156e0864142871904e6000431983da8e4717142e18d9109ce1b6c39188bf191a01e43d681271dd621e469a84768e47139c5a186db23564bfc55b87250e321c8c441856707b23594193488380020f6c2b784990c66047c687806689cf2d0c27386ad0001139e5a1867709ce4b7432090190b022aa42b48a77024a20ce91988331b2207343778ec290672914419888310ea14cc97b501989ce4b7480c90e50ae631f437783111eb604946c89200a1cb441c27392dd168619042b6812518fa1bbc97b501989ce4b7451a92e70021139e2e18b430cee139c8b380011092313c97f44e7968616bc883864109ce322e8688c8489cf2d0c33b85c30de2074427384170c7d139e2d7837f2032322c5a186770de2139c62783d90ade047c35687b90932405414390e500cd322e7fe85870ac6086487587b896872d0c645915fa5ba46fc3e292d923e9322e5a185c30b8a457c95b4b4396864b749238c8b0db61e7c3d487ab0f5a0e04801930f256a15a2987d1070ae61f8450c916d21a94bc65c289fe99172d0c92392f11915491e96e82b7206a0df4377924718ed4bc696e8581155215a40929233256a4bc297bd0d1065d322e5a19107191631f437783110d6a447496e930f0ada0494970910b0bea004419786130cb64bda987c36d168631f4377831125ba15cc923930e98af05fc62b4b83970627fa987d2e100224802645cc7d0dde4b743dc922b1a720cbc5c788d69687170c2e285af16861b6c64590030f5a1e6c9678261064e0c7c08f923d1a6a13843964beba20e2fac971930d93e6278434a89fe97d72fac971ca0f22d9247632d865d12392fae4f98beb13fd2d0e2e285c316864c3415b92e296874c3c1b685af09ce1714356930525fe4bb4967849916854c3e1b690b0a61b16bc88385c30b8a4b842d787b919161bc497f800d1b354c2e4fc89df128e42e4495530993aa24fc85c8922a60f3f9c23b8f5b00c63d3a982c5c30b8a4bc28bfc1d10c75322e64590029b1b1ea40b18f5b0ae20f6431b44f78dde45fa06fc015024e363406f8a7709ee029206ec381024a0372981c383168d454e1199152a6033d5491992c50e3539fe73f848ca5ff170c2e28010a5fb0f548df52fb8b861bac45d52f9801a0044019527b8582253a539ca0b14e5314e3ed8c52a4c349ec6c3926094e725b44a78a7311f538466118387114a384210dc21b050209ca715c97d132638ac4eb52f79752) (ReplayFast.packedGroup 6 0x327252dc99113e646544ff4881a4461e5e56e87970ae6092c0058a5b16be43dc2a38b0f110213243d687a324b20ddc78a4b5f94b61e5c56e8ffd0496002c1b6833f1e3e35f4295852111e6484c18f4a5b8f2e2b742b9824b0016296c87b87790a8e47f4587c9ed134e252c626891094b71e5c56e8ffd0ae6092c0058a5b15122c3c97191bb0ed62e145af8988961f002c4f689d7134e264c4a585390ca22e6a544c37d17d5296e3dc8c7d14b61e8c1be8e5f1512466425a85290a8e49b256ec79715ba1de4005824b03ea441c2c38ffd0ae62c3c76187ad05223aec5bb91ac9d771eb45a889ed134e25944a586511d753b0e3bc91fd21ad37f64c082ef12712c3e3cb800b15ba15cc5878f5f21e12b76005824b15ba3c7c6fe4819824e0c448bc857109521cb411b824110312b7688387971ffa2b74761837d25c53b0e12592e317d70adc81a8e790dc61b840928c7696bf1e0c3bf8b7325022b1a56ec7b915ba0df45af4add84961e8a3cbc24b001615a42b688f31d861e5c93185290a8e14ac051816111de41347688cbd206a1de41a6856d021a3dda3cbcec315ba2fac3cb87ad049615b45fc81630f3e1b846b64fcb932625944a5897d069e214a7bbc7e110a636444f389db21ba25d26c8cf6121a11e5e0058beb220e36445e1879697d73b0c1258beb1e3f1eb45024beb9d86092c2b68125220e002c5f58f1e9ec31914328899c9b37003c6cd4beb825a1b845f54f1f849640d49714ec395ba002c125856911e615b471092630a52151c0b08f4b11de12d41a34add8016092c76184c906ea3c7c9318cbd0a561ad45048adc9e3f441c1258ec30992002c6be4ec38016092c2b488f30ada3b0c3718f1f24c614a42a38cbd070623ba78fcec30dc6092c88387a907064b8a786c6e306fe1ea2761c0810496002c3dc904f0f3d38860058dfda20e35f650490d097ef1b8c6be424b849616bc2e285c3001603dc5fb832f1a9e488a5fbc24b001603dc2df85af220e17142e18d611a9e2fda6b0c5bf0b5e002c8838d611b2137de3228d649b23276c4ce8989128219446b2c2ef1ca935865e190d10cb6267a6a7c6e30f5a0a2c6494bf791ce2cc48854be18b861714558837f10f2049c5f04beb8dc63d84309864511cd2f86190831f0ace48d41164b5fa20e4b8a566c28f041e091c3964ab1801e088c890831e917727b45e189e2902b2e3c4c544f7a2b213dc5218b97128513de4f489a309c319446c0424b801628242df85af220e434487f40599b6645b2005c00b00b21d5c27b87ad102a1eac2df8ccd04960e3437288370b123ff42c3884d09c21a146fc9113046e4a5c45f872d070a059c0ae86410cd60c242918fcb0a56353c86889e113fe24b48d8897a906f2054666838d0dca15a42b68ec308d6058c38c8c59117d13de02c800b0b7e3334125838d237e017c2c08acd1552150c0b38f1e84971b942df92dd117629b445f4059801616fc02c86db197a092c03e8d8d0cd620da125c00b1562016436d8b5f0b0e37dc3d6824b0b7e020420a84f720d64c02125ccbd114a16fc125863e96bf0164558800b0db637dc3d68cbd0b7e15a42b687c502c6442476185050cd614ac5fb4ab180b2002c36d85bf25ba491c53688bf082a14a42908547106723bc7bb476782463d6a02cc76700b2002c41985bf0dde15cc12585290a422c842958be08497104c98384f50a45016641986f10dde1ad43b3800b049601642df856d1d8635b471081611562148c20980390a560e2c56e902716be27e25f0d093233520ce005824b00b220cc5dfc4150c6d20ce2df8d8d258632f23b3c00b049601642df92dd22be1d9c3778311106615cc7fe858723362dbc9158381024a1ee482a901521d62f5411b85290a42056c29583c117570b5c8b64b6f8dde1c8c13e8bbe906715b4960812525c11d9e2df8c7c849716fc5668aa923b6028c0b08415082609f401c9307224232f202cc641001616fc02c8573223a1d9c3bc824b0c5e14842958be084971de400585bf148a15cc65e8df70f720ddc45f84150a4214ac868824a8ecf016400585bf0ae6190463e862f2336199629083198a56434202cc677001616fc2b4856d0f8a016452283190dde18bc8f08d6c863316fc2b68cbd17d6058c1b99109117e141420a854711de14a202cc5bf0ada15a496e8a77024a48cc94b800f0dde31f2005c00b00b216042d78aa9148e3cbc6668163082e229458f405980161b9418c8059199a1e7c1c6805f102a105c58f8637114a09b4335871902c60e14342925d043e077202fc05f07531b943cf8ccd1ffa113452287b906ee22fa02fcccd0dca291c2b68a4502c622fa02cc00b0dca0c642e185c509ce216c02c8c8b1702017c6fe930480bf1b9402f8473082e2c7c45282671e361c64342405fa5d235841348f1a80b3170c2e28d9100161b9442d84e70632016420b801508e62dbc964405997564ada005c3a900be0c640058581155215a476187a31e1a1ea43d587af0d6a1bbc88e8d6d1972048c02c852b228217ea02cc0590cca434441940598b0201641ec84670c7a138c0e985fb0aa243bc119d01f22d9002e1d4805f220e35942b9800b25fa18f431b86db233642a43b3400b9aca0c642c385890ae6441c1d4805f04661bbc37886db233640e484783770ece002c85983d90c7a42a60e990928017))) (q (q (ReplayFast.packedGroup 6 0x16fc01088de94830f646bb44418cda368a010c0210b8a16fc0058a41088247b428e811d0146332c6ff8d4f070643626a7cca315b9332e9858c4f22da287485e4c4f85ae36d46d98375059d11065208015002616fc0058797194611046be4b9b80160b547a088c7140a3d1c2b7444195ba0e0c5a381db1c4a0e9431c84410a092906010812d0b8a170c2df800b14820fa427c8b4300f22d8c5048e7f0ebe328c85e8b1d00862b7e85c8d9f261129062df8b9b194635745208383168e35f2520c5bf1736328c010812d15be29042e285c30016327c23b83d90c6e313c65ac6411bc9327e39c850517c2302e03c83bf03ae2fae220863897c3101c1ed4adf80c635bc2b7846700f22b7c6be4b9b8042170c2df800b0aa6141439c8f4717360e0c8e681db039e075401b867307b211425cdcf470aa62e6c23b83d908a2114c32080431bc92e6e7a3855308ce01e45bc81d70c7219043368de496f335dc57fc45108a6010c3394adf83ae2cac31c4adda1a23ef447c916c948328243af4a058ce6011422a40218b8a170c2df802111bf4bfc00684e1801e184c00c8d3d18010086270837f0042405421dca41164900861bf8021141216fc00583ed087615bc2338327044601e43cb888f99464342419c945128e33bc4a54797815e154c282443b86fe13840328adf00160fb43d0802114121ab42e285c30b7e159c093843b07b62f8403c831b241e0ecc6f2443b87da126425f8063141244741f8843d1e9210ec28280b51afa42f458e8dad217220cc18f83b50f2e3cfc90c930a9067099c12f82092616332c4944797876a0eec57844e186fe1ee43d0424b941e3952010c37f0b8a170c00587a10f720f9c1258477202a0082125c7b900ca2b7c8918079024e2bfc43c826704be0ed464f824b1b6640a496743e787d2101c31f83db04ce4b52173c26705aa08ca125c66d040d00867758ab100f1002e005824b10661b540108ed280170b9c1258021106627fc36a84e100160f9c408400b85ce27fc270897b001615cc8c5400b85ce092c010883313fe1b54270897b001607d4523832f0f2e29f44a4483d86ea1bb43d2483385ce27e4270897b13c227fc5d88948905f1bb446f903e89c30b9c1258e9b25f6483419742e78042092c173882f09c1208624087d1a2e220a2270c24b05ce160452380210ad211ac2718aa9001628242708159063217ea270c00b1412008417385810ad22aa4270910906322e6a270c00b05ce40441258581148e3a6c41088e724862f0a173c2e709c2002c07b824b0daa00843e88cbd071a20f420c883302ce2a9241ec6d5148e11c42c48ffd1fd2213425587ca9067092c01086d5197a0e3400590f70a8e106478a8aa5070620ca408cf2f0ad215b42358119109a32d23e8d1071b22441c005899f13b61e9e32d90d089c3092c01084cd8daa10b69658dea85cf008400582e71c4243dc295842d0d6a1f44266442d9c42002c173802121ee14ac21644cd933e273c4f489ed0cc2131c37f869d13b510b61a387d1133e27a44a1895d0cc23322189c53922d90b9e12582e7001610b43d383130dd648347a58011234e47ea216c24b00160c4c375920d11cd0c4e0108c7c85cf3884010824b0dda0b9c65e4021899a16bc2e1800b0626321401089f901ee353a010c313134a16bc4ea800b13d6092c6428e9b12f616fc4db89ff11d2219c88390f312921dbc14f84e1098e2de42be857b0c9a0fec2168c0b011e1f4c34e88110041138630790a08627092c26685bf0b5e441c00585c50b860c4c36a80f71da2353c88584e111cd0c4e2df85af220e1f4418944f78d1a1a1a189c5bf0b5e441c005899f062627a2266c24b0b8616bc27b86d50016358464280e513fe16fc07b89eb12f643cc4d2910713c2191c2668796902b262c4f68f3312e91f2e34382370e591e5e8748685107a097c39641eb8bea414c0f588d689ef16fc2d79107001643cc12584f7134a32144ea89eb136e27e474d83fb0c9a131c4bd84330f723bf444881e312c60a944c8834f13fe23a4433894916f228642bd857d181629643e582c10176006a27bc5af0b7e002c12585c30b8a441c3dc84f7166226048858b8f1dfa254a27bc8e7102a3bf44ae43138cc24342125c24b00161e5c2c0856911e6476c005831309ee26944f989eb136e20fc44789f889ef1e5c189824b09ee13241968a050dc235b41bb8bf8940b1ebc3cf48818aa238fa27bc79704960c4c7f5800b065a3aec29584f68fa343443d3c64b0ca2268a196c7af14090c4e1258797155204340058881134a27cc4f589ff136e26443b5883f13f21eac3d387d112f6258c19682a5069e0c4a440c24b0f2e16042b48aa911021eac5f584dd09ae11dc3cf86e32466058c3d148818f2e2b740058ebb0a5622044c0911b12712206598886d11013aee12585810ad22aa40058b9b22123ae680b8eb8993b3f9480e4add84961e5c56e87a7955204942c085690f562fac26e84d708ee48cc1bf87a697d71eac554858121c217fc2a89290973716045afc7c50a092b7612587970b022aa42b4812501e2283c005888115ba49f44d14add84961e5c2c08aa90ad20494078800b15b903c681a837d096a44c46c382cd14d20b5418680f1161f15442824add941e22043288e549103482c8b6479780161e5c4d289f313aa27ac4ff8881111e) (ReplayFast.packedGroup 6 0x3eaa078c0210b5e16042b4800b223a2aa42a785050272374c078877922123d3c03e81811fc23ae40b185fb0f5213648598017080e05cc07d8bd713fd05ce8e682cf0c6203f422b40fb941e3954320863d08ae010c0ee40f1801600842c085af0a9e15a42828aa91ba6049407d832d141203c412589f313fe477c22040f19bb203c207dc5af15520494005854f0b0214146e9856925ba1c8c0b9847709a6102c2fd80fb08a505ce2d792dd08c6136413e88be80430a0c88f817309fa0a0c3bc800b02e6447409680210ad244c463d8347188e1dac38d8a090ebe44ec3198b1d0a5e0ccc4b6471b804215a40b98c7b096244c435680010c6d08be429894a82e70a0c88f822f050600840058173141207d438d8f470aca28dc18c8450946f12c41ec8f5a8e3705cc11785890506008400585711fce1c6c09180a109ea148c6be8ca3217a2c746ff8ade8e370a0c010857102e63ae47aa4173845e161c010800b18c605cc2b88f4709ea1c6c00a917908ee0d1c52492a88e3708bc27a802102e615c47a3800b18c6291414185870e36005c23b807f25524c04524471b845e13d401081730ae23d1c0058c63148a0a0c2c38589146e1c6c81c84071aae114433685a91a7e01120b9c00b0042318c5228173024600343778347119e292633685a882e7002c117856517c213d42c482831e9e008463185871eaa05cc19881590f460e2c3dc85a911be353a2d4c0591b2242f2117c283223e00842b68283045e282475c910906321412117c00b004215b42b48283148a08bc03280610b521c8c8d98129216612c495a8013068e18fc33681dc8b5300842b68283045e01847a78065001615a47a3807f02c6056423b87a30f52101c3dc85a9170e0b5459b80450c6211522d4c56d00c23d3c2b48f47150e13ec6e9845111be32d2117c0210ada29142b4822f024616a2117c00b004215b4522856905061a3c00b822f186211dc28292c514a908be0058283004215a42b68a450d1e08bc7a3806308c604a47a78cb902c61e8c3d4838b0f722924543c50514ab14ac2a98adc949313ec6e988df0372068c318863508a1237e1838d328d1f28dc34780670e360464008468f80c6119c03b812887cf004419840df801615142a9801301bd0a0e010828313e627e44ff83e716e215cc2b484410652327463e43e793fe27e496e8c7d0dde0cbc0928c6b0ad90a0e010800b07ce3ff42c384f509fa31f446f8a4905060df484d87a30f72405421d8e6b0de6087451b4283801600841f3858709ea13f463e8ffd11be2924504828324de223a141c00b00420f9c2c384f509fa31f47fe88df14921a3c14186f294931bbc272827c91bf0e040928e788ed727ec4f1894b12ca0b7c50e4703a0324342347c4b9095e2bfa270c565024a47d40078d3c85070f9c2c48587141231fc88e86ad1caa46945078619034a0a0a1f3c0210ad215b453b812518fa12d489883e71ba614142958d7d25ba2dbc32092f687cf00842b6812518fa15a425a8d8722623d1c00585530a0a09f450486f31cbe3f948e6832907ce4544220c76b22750f9e4a58cc912c909f696e827d001e4be42294281994608ca046c9fb128e0ccc4bc4021804227cc4f089f90d1e02342b98b82811b00844f9808d07ba002c1f483ed1be2147488f89e10b8a170c775811f10ea019c558824513fe448c5048344811b00844f089f3011a15cc978408d8042447c01089f313c232141bf89ff011a09ac140831e811b27844fc8c8506fe27fc220808d141213844f586b70b7e43cc4f08c8506fe11042e285c307ce21d41118ab1076649ac5438eca89c3309c4ff43e793d61adc879868f0c0e2b9476586270e0206ec1f8827507b609cc2338cbe811b32141bf85c50b86002c3d0808d07ce1ee2220c12706420a061948bb4811b21d42208ab124d6448a010c5c50b8616fc46f80210de2282463f800b0d5a17142e18d870f3a16fc046858709ca0a041ee84f3000239fc5a38d7c850328246be852b194629249248e54811b0084378800b0b8a16fc0468d7d194602bc3cb851d023a028c6ff8cca811b00843788a0900161ab43ce85c50b8616fc04683e907da14740008079050235f46b7852b1946018473f804325250a0655890151caa44cc5348a0e811b0084378800b0b7e02346be852b1946141439c8f4714822bfa046c0210de2282463f826b001617142e18d870f3a1ad409685bf064e159c868852b19462c746d68505239a023403c8ad307b50236504911d002e2de425f8cc912be02344b0402180421ab42e1858709ca158c7fe85730b8a16fc00584e1001a1c9438183dd23da13cc0008d611756328c85e8b1d050236846c84281825a0a040e88043041a082416b8307034a455454b8a549757368c1c181db17560b326d1c0590502074431d843917560832381c7030a56328c0578a491b43031c05247038ef24474868877f203113862e285c30b7e1c0c97f84e08e07008435685c30b0e13942df800b0e060f741f484f3000201e45b18d6198fe28246be8f19168f328c85e804326163c94860470389ea35841c187a10f722d1c6be90bd163a1c0c85c81cf1b41367e2978922968f2d1c90383031ab935865248ca31afa110402c4a499ac242f458e8d910086116c3208a491ca936466d98a1d2615358602c80431656116a010c5c50b86)) (q (ReplayFast.packedGroup 6 0x35740dad085209500de2a985050e7202cc8e68a4103aa00dc0e78451036a119c38e8a4d00cd080600c80f70b7e002c100828085cf081c41a827285070a240308e850e5a113c8f881c9041908062a985050e72290422b804300bd075e5a0866903ae4b7a0fad223001607d428285bf0aa63574295837f04020b9c19342018b7e002c0fa85050aa635741bf85c50b860804534904a8403002c0fa85050aa614ac11941f583ea374c5d7887883eb0dfc05981f51cf621e20fac0190016159c05092230b7e0dfc2e285c303ea29a402f41f580be283c00c80f70b7e13ec1bf85c30016010c78c84db08760ca472a81f5040242f48b642018c8a279c34a89ec83eb05cc60389dd19a2278a0b9cdad22d902865f08b4103ae01e202fd00b226500861448f6c8033008402f85af0b0215a4235800b1552291c2a78019023a3d7405081230a0a46cc1ee86ed08821ea434683750fc20e0c19883e7143202c65048e548033008402f85af1552002c2c08a471e5e02c42a7801907ba07d49068fbb00ee3dc40ac8161043e33342fd85fd1566282487983a9097e111c3d785030f52129435a8201061a0b3c0b98d4a84033d440e5912a83eb1fb4197800f00722c7c56b40198042017c2d78aa9001616045238f2f0162153c2828dd3003248340c08fe102c605842fd8ccd0f522acc25f8a0921e607d435a841b08ae010c07e82cf1a96220c0b9d05919c62f3200cc4810c260cbc0078f6f143a0062058c07d0dda08040b9405f80be0084058828309fa20bc52391c50ad911066948d1324b90a0e058800b00be0fb401085bf0b861714272800d1d361bb427c8503115e159c052844d0882031c141867322d111061ee83a9141213e41f684e51af6110485e8d8088830f741d48a0921a236b430292951e32010c220446380863c62226c331077e1acc121823d04e607440ed84418b52220a21bc65d12550efe00092cf0d090cc645292c30fca18fa0fdc275073902c6005805f07d20f7401080b103f628241df84fd09f220bc2b683311ee205640b083a90f46148c3dc888f166e237c6f24331865e3d2c00785231a7a0cc21dfd2fb08c50ea64fc89e113fe1a741f343319412434443a41fb80160fb41f48021075233343728a471ee24b0c3f283be8163002c02f83e9004216fc2e185c5013e13f427c8331086e328c05886ed040207ec33980451cfd10de010805f07ba002c1f4809f0a0613e450485c50b8616fc1f684371cfe00cc021800f044a1bb4342868d0d66091c1f391b903aa379221bc3ed07d2000433986b3048e01847968f4b1bfd092e2e285c30496003a1f3c9f913c231b44f5438da17a3ffc6d643319412170c2df8e9b2472321469e90d0813f17142e186e5077e139c428843716c5017e010809f00be0ea42c38ffd00160cc427a8501071a00543af81f507ce1bac272800d08a23df420d43e7804240fc3d4844d06ee00321c6c021013e017c1d48a0909ea0cc42c3857300160f9c231838d0e264604291800f01ae033438d90bb1caa23e4684438d80be13d4010809f0752161c19883e703ea002c23184e508a2116c504857308360e3497587a30f721c6c6518043166e11023afd2fb241a003238dca0921a242ea231c07f08e23d52220cde511050f9e010800b25f648e490683e6866320bc010427d8616081a0b9c07d1d3604a202fc09f0ada0084417805f0246008a02fc00b013e15b413e8dd30a0a15142958021105e15a47a3846b1e5e291c0b9805f03ea43cc504841b08aa2814019800f0232058c03387a90366087c35a8bbc82e7027c2b6827d1ba614142958021105e3cbc523812518fa48e419786e502e6006213ec00b0ada15a47a3802108d63cbc52385530f2e141419880b324723d3c02f852303ea106c228409f8b86027c2c384e50b7e0084005827d0aa6216c37286ed25fe2de213ec09f0b7e008465180b104971bb442d41399432283c4a440b18b8a170c4108c84813f027c09c85c50b8616fc010800b0496328c0588c85043712047b7916c8163002c01085bf0272027c12585c50b861bb4058821b002600546bb827d07063bf414187b9140a2e6c8518ede8507073c77e8f410f7109f601085bf194635ec052856721d21a3456e8346843708046b781fb0ade19cc0228f4714821152100c06300c222bc3598473188907ee6b7856f08e611ac03c8067036607248dc40b180421bb42df800b0272027c1258ca3141217142e184fb0e7211cc2358f471482114c2288a05040207ec8dc83a500f24214058806704360d34857424b8aa6141439c84731e8e2de205ac8f91a5e23da04fc00b00421b94273827d027217142e185bf04960a0c2b3846b0536141405a80b1013e019c689868d2606353c1a3c94912f60cb604789fe816b02d4428806115063fe214dc4fb181602946bd8e2503b62faa141c7390d16141413392cf0cda32ba13ec47317c1092e2a987970a0a327c059847308d6214403382251ff2091c7b241398b8a170c2df80211d3648e464292ff0fda003469e803900322c7c09c417380423a6c09cca4311cd03ee4bd899112c62c444db40f19ba61412010c00b004216042d7854f155215a435680f107ba0fb48988c7b000201fc04084d3096217e42fd84590f5e04dc0c6806700860a6c95a80fb17b204a207dca09261640d47d6864f143a) (ReplayFast.packedGroup 6 0x488c507823080b700dc00c80a101ba016c3d684e70dc219cc2c485871b1640e2339c0190dc215b45fc81631ad9139e00c84558f5a1e7a06fc7672071016e06f805b0b0e16242b980dd014200dc00c800b024611543d486db0dc240e427385451a19139e65190bb05070a0c8b6445581ba016c2b980df0246161c2c480a1003200dc00580f7070a113e81c8c47194642ec226d16d15ce07d4141c86d07663f0a0fac1d32009048e01b81f481bf002c2a9805b0b0e162406e80a1006e006407b80df1bb2048c81c83850f521e8c36d871508c60ea2091c4d508b61144021840b0751037e005855300b6161c2c480dd014200dc00c80f701be1b6c37083a92072112c021845b0e2a1e8c7a6815d0a02129206fc00b01ba028401b801901ee037c03f8d8d0752112c091816303db28dc2b8412380b615cc06e8779006e32f420d83d90ae2043464a8fca81bf0e1c3d4405b81ba00641a180a1006e002c07b85690ada037c6e985050a8a231c141844d0dc235b409181630f460b5416787090e2e0c340e581ed00b61a3a226c283006e15b4005801901ee03742b480df1ba61414295810d0ef21ea41a683850fc2400483683b313fe11068ef906487672f0c8b889068507002c01b856d003203dc06e856901be374c282852b0875037e2a98505050602cc8848f4f02c6148c3d187a90e2a1b6c7a940dd806e006478f80a1006e002c00c80f7089e11042c48ffd151204a465180df07661b8406e844c8767002c00c80f7006e11047fe8a8901be113c09480a108ce0eca06fc0190016037c27343b399463ff42c4857301ee113426a8455051e1cb491e823d063e0ecc3f04455808a11542058233042d110605080370016006407b85690ada29dc22081250a5648cc33990b3096a019469a800f089a08b473546738016006407b8037014211042a2852b089e40d43d490a70b530d343f08a19046626dc4878c7312c50ece11983b2889f00dc005801901ee154c273844f024a0e0423385710f4628dc38a845089cf0c4409382830ae1113e01b8019001603dc050855308823ff45448573089e138426a8c4708b6114458e8043081628641188a5a89c30044197800f1eb64604270446787021ea2227d2e314b511360088d9a888315a42b68a77024a48cc141800f08ee00e497c84db1ab10a0e26a925a8143006401b800b010201f437184c905061624220903b014200546308f5b221203640fac129194610ea094c00b0a8a49ba06cc1910aa607d2050c00b003203dc371828300fa00dc2208f550b1204a451b8637207615cc26483a90896036455280a08897154c6f14441803200dc78643b393fe4c343c38990850700dc00c84c90dc601f4040800b01ee15a42b687a904c60e0c1bf9001221214142a9830b07520a0c7088129089e00543fa872c8753017c10bd30d1a3500de01b84fd042d0b9e6cf91188537074407dc043041100de00c85c30b8a00dc00686e31d0600642e185c5006e003400582170a3a047407d80a31be21ce437185bf1d1213e414d8ca3036a10ea07bc66901ed0a6e1f68067050a12940828dff089610e422382d706123894396868d1a3608c68058e54842f00642e185c5006e00343718e830032170c2e28037001a085c7fe8285002a1c942b185730dc616fc00584f50a0202941188ca31af60e0c14d80f71aee115c02281cf05ce0b5c8b690ba8537076c5a04231806e085c2b18501014a02dc27a85c30b8a003400a872500321b8c2df85910016031c853829b16822e0411881bb163a42f450c8b8d12c642e448b429b81ee35dc22b804300be2242118d0a71b0a2e041f8851700b226da10bc0190b86171401b800d0dc63a0c2e180370b8a003407d800b0f2e00643718015002616fc10b8383036a231c1d2856f0a0a11dc14d806509b603dc6bb823108aa008402241b5870606d210bc5c3006e171400680fb00161e5c2df90a71416085c139c94912f626dc4c88963121e28645d942178b7e00dc0058797050103ee00a80190016049c775837f064211dc26d848b244a34d2050cca30466343a01bc5c50b86006401b83dd0142321471d8d690c26190432292e511cd0286005803707d200642df86e300f202842c48ffd0ac613fc142821703aa09cc07d8c8b0f5a0dd41d980f70e561a3468d8331a016379207dce890662328c11980fa84e70dfc82a41d58706075413940a180321b8c741803700160fa403c85bf0142357465183a907ce10ee11987b487cf0e0c78843a98a3a16fc00c86e307ba17142e1837f1562047c11183292442494489181d503922e541408d8e814300dc28e800b07d201e400c86e307ba17142df80a123da2d0c6b78b63026e0cc4100805f125a27844f586491f550cc62a98d5502e70414252804306110286005855300321b8c2e285c30b7e0dfc558811f044648f41a58e8924a2000414281d503921cb4184844715e100de2e285c30b7e00640058037190a4bfc0078d3d0c26003c97c8039090242e4407866f08ae154c3e8403780321b8c741800b003200dc2b080a101ee16fc2b990d50142017c0b982011aba4212100c30500864a2a0b9c57302e507d66ff8309020905ce507817313c62b1c4ee8c1b13c505ce6038172806f00643718e830032002c0eb80f703ea00dc10081f8806f00641a186e30b7e002c1c187a1006e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x113e4fc89eb14ae27ca226c40308a501be005806e88830a1c943443b83a20a1c106443793c627ec60089fe886b201c4dd43bf802a03821d7c3f115d50ea665681d31be90e9e25784bb0c0108be29180cd045d05461c6800b21be280c4fa896513f644744f190190d721c0c2958a2f13262f6c1d389d702a224441748a1c82a316040a843a78bb21bfa0a8c18b1ac5053e0a8814f05810e362c8800b21be280c4fa8bdb13f50d3e68588be862328bc4ca42e385c6243a185c6ab1a821caa173c6ed20750b2e1be87a28593260c5178954850b05fc79442838dc64092140c3d9082d09ce7858862849707346ea4233819a3ad2117c00d257d07f65c7896483d706840ee41d79bd206740f041d592aa0b7c49d41b992c20b7c4a341b58db611520c9c9cf178627320b9c2e5143904a609189f9086e277a091cd531c9a24b2079c0d913f203964ef865b1345036606c907b1349037e3228a2e81b319541d740d385ca2852051c3c307924054124814106910286868809f9ec242444cf409d971e255202dc99305ca259201bd0b9123100a61958df2804727344d7827f13110066336917e8017002c00c80230b5e1eac9444023803200dc36a800b01ee008c2c48ffd109a00a43d6809e8053008c7fe8019006e1b542c4884d1bf23bbc2b9805b0052002c04e80a100ee42ec051854501a6148a051c7a902ba0e147ab82810aa602bc0b940a1806e002c00c80f70052016c011809d0daa3ff42c4884d014237e42b987fc8143135423887ca813b133400c4023806e291c02d802900321b544088e3b001e002c07b900300463cbc240809d0f5a3b443d2836d104a3f5c53e8ebe813b00dc523805b0052006436a881109023d2c0118f2f001e00e455290530bea04a4197405b8016006401b8f5900b61624072405b806e3a6c03e80290ada3cbc00c86d52076002c07b809d23b213240408a0b00b60f7406c8a0f014215142908cbd0a4610d41a6826d04c61f8405b80a30e5a01e434691b9102a069406f808f24f5037e4f186050c8a186a06cc0290ada043401b80190daa40ec2648e9b12f627fc4c889630ede0d3c22040a18016016c00c80290ada00dc79786d5207603dc04e84c91d3601f40408f59141e13e40728c590f3e1ea4030811d026e1c741368079230646e40dc81fd1b0645b204ec07d01024b0c666405b806e3a6c03e80290ada442479780190daa40ec264808100163d6406c879f0a0a20dc2a28c590f5243cc346834d0fc2048c7154029806e16fc2e185c50052016c64292ff001a003c69e809c813f0a44395409d8032016c36a848100323b445cb8d3880b700643d68e70805300dc00c805b00523ff42b084c280b717142e185bf036900a600c805b0686002c01483dd0b7e03dc01b8f590daa028477e80df013a02cc3d0834d04d2444c3f08f750d161a3450c8567029605bc04f89ff15e6264204fc38d22d9027600c80370daa002c7ac80f70142037c77e805b068600a41f485c50b7e328c0c9830b013a027c03c90cf0d1a03cc64482890392111c10640f38466346a06fc84d00ce0a1439540a18032016c1a1800b00520fa42e285c3006e3d6436a850301ca02840c9809d029601e42b382250d15028600c803700163d64014805b07d217142e185bf0daa02844a4897b13fe264414f8fbf219e31641df8079116643cc05b80c714322edc4b140a1803200dc0058f5901ca018436a80a10052140c3cd805b068616fc07b80df0026047404e80a5036e03cc07a80c7041e283c5738e55217a197417340df80160fa400c85c50b861b5404f8079044a11e40ea8330805317142e1800b003203dc01b86d500b6037c2c48ffd049615844268eef09861a1c64287ed1c764be401482370412213a06fc5c50b8616fc06f81b583d63212094c27f11ad048e50c808f14e5037e00c800b006e3d6406f80e5909a215a06fc5c5006e03640c980190016016c1a185bf013a036c0eb81b51416037c8ec827281bf328c141409d823a027206cc0190016154c28280b3109a344c84f40a18e3e097c342405b8b8a170c2df8019006e039474d92390ebe4bfc63b8d3d1f6900de01b800b003203dc02d83ed0142036427e856881b31eb48988c7b09aa2d4c39482910d610286005805b07da0fa401b8019014247b406c86db22621b8c37085690ae23f9c65c858923660ea406f83a72296037409181cb05a9037602184a481b30284005805b07da006401b80f701ba15cc2c480d9024640ec3d483a7089d036602d80dd09e6162405091ed00160fb41f48037003203dc3d483a7032203641c182c9207210e42238043097a0ea42b2900526020b2c45940d998464c1c06c40dd80b6028400c8779001600dc07b85690ada31ec0868c4701ba328c09491dd069a08bc22684408253002c01b805b0ad231ec6238ca3014210ea06ec00b006e016c2b48c7b00321354040807f096203dc2a984590086233c1d440a18016016c1f480370032028489886e30dc215a42b883111ffa13cc0928a8909c2366a050c00b00b60fb400c803701ee40d405085730b123ff427f846701ba03640948ca30466296a06ed0350032002c06e837f1e96311c84b80e12542206206ed035213632f407040a1806e40d4005805b003203dc2b48c7b09624ad426a8c4723b2028465185a923b902862a984590086) (q (ReplayFast.packedGroup 6 0x1cec558838902ba05ac0b383cb13fe0d344f189ed12ca252c16b8a93125e0c1c14e9175057e06ec3228a95034a082402085450a452ac636a868d15622b04569d17312fd2b0636c867d0da61b5436b821b02c619ec552832495631b5436986d90dae086c5548ab087130c941c44ab18d6a1da439d8d2c9553451c1a686b506f62aa4558837b1abe1ad41a6878d12fd2ac61bd834d0d1a1ad41b88aa922720dec6af86b51a592aa65018ca9218a2aa2552c68d00aa4404552837106f60d0a554c78d14052a967ef83290f0227fc4f189ed12ca252c54bc2df180d12d634284b50d112a263738d2a950f1a14345848b08e92a0e3cf87a1191a05ac10d4a7d86022ba253bc3791dc929ce46d894a94d3268c4d3899d079e267a531c325063e058c1c74a5ba5b63c6252ac38106fe086a526c32124be04f40334a498b3a314a523cf2f14ee01da522c22906490d76367835d151928de3d88f8294670ddc1ba821a85330a6403e9260865f06cc1978f50942b101c507c3e908a1281648685371369245e2db8eec91cf104c46bc5210b6622fe29287250a4114d672b89b7121e14d44d248b382b617ea441c21b03ba42fa408d0610d063ab4232821a8e4f4b4495b45ef8bde26fa115c48b1faa08aa390c16915e11c7637386738dd2086a2fbc36b04350d3e6a4834e8be336bc3c545ef8caa2712270c16b19050d3e896916c80f701ec86840e58d7227e203cc66b0526081a03bc07700f101ee06c80e480f301ec03c821a8623395c868422b8cf618da0bec9e502fa21c43698a0122d62764500916d0fda08ac40f41f38da61aa439684850d0505f633586d314020c440f9817d0d521374396417d94020c440f98a030cd62e042f7868d0d5613840be422b9c2a26a20bec87112ce1ec44ca82e50cd639640f98b81039a17bc355884d0e3a1b4c31b817d119e415c4d48b3b137505f6441817d00fe0734345822b22da14ac2fd8b2702d226ec299853713520d3c489814501b9046608c856e8bdf1b4c39685f10bd6135c10d88110ce51226610891283e721c44b387b1132a0b9433587270e3e0a3c14484890bde17dc0f9806702fa061c10d89131652121e61089ba83e70a2433586d31cb218dc0f98683090e11a495a845b0436105c0ad852289130a2414786d30e42019c2448d0304351226369866b0c7201fc14786d30e42019c144887112ce2654172866b039a07cc3418489090e11a431b916d0a5617ec22d8b27082d1c86147866b0da6018c39088b30d051c86144821b1a3e018c3358672862321c44b3866b0da628041888293051e0a244ca82e511a2019c390821b1652135c4dd8c21117e061c48944e18ae6461427048bfa2da14ac45f48d18d521374394472190e20c44149828f0cd628044b38995171e1b4c39086830e52121445947218a562134390817d117f3f8c30143118cd61b4c500872b19d21cc426b8b8104360c4435586d30d1622ce4418dee862319ac369873109ae1cac42684df13ca2e0410d89a90d5633a443889670c7205f432d81cd062201f4115888fa02a0dac1e348839fa23f5243ac18b0aaa237a438c1d30cd63962437c6df0dba086a431c6dd0f5a315451084b3217e408c547485788163612429c12d1cea461a428c96912e6310448c484f8cd6077241bc9ff1ec62802417c5751d8920a63d78d8884fb171c2e4840d0032086a07dc0fb04f90a5e11b8296904b196c72a48218cce395240cc7ab0b6a1e9217ec55500860bf240acabd05762d2a407c995001626120fac383070a07d410d47fd8086375c0678be902be3caa3fac0cd153d1fb632d87668fcb17242e3821a805b00b40178b8d10fd09763c5825d0f1d1f461838ac08f9714bc2ee47b5843616e47524797870a086a3c9c985124222844df479198461e8425d87a28f0f1d443c3878f0ee61aec4e247878f261cd43c8476f8b2a095a3b5c65d2205128e57c86cd094618b2309c54f1d010cbe11b820885fb137c337845884370cbc006821a85b30a4c3378cb080730b6479d40338166061c081400f89b23562006c32f001a184c72a400d801a1dac46b400d8a56003c008800d00723d2c17e880f0a4a14ac008800f001a00cc7a590531a7a14dc5a7882885fb0b5c295800f0022003401c80331e960bf441481090a4a062c69e46138ede239c19786450c251dbe00687ed001e004401c86410c791dae17784808ecf14e4868405d80ba318a3afcae113fd172e2e985cb13711ce62c58cc68193033406485ed00691c9628f8169256d1c6e7028e15019a417a0c6c5f90c02050c0c643d780aa052424983d7222a019a38bc4ad25791c4e22488708e07234400588f08d1f01842c746739bde1b4c7ea86828c37401c7a545cb9222264c2e589648beb26b44dc85751355172e50190c714c620322e2c5611e71170e1a98f388b7f38246b9886e8b5f36644b245a99ae2280a2b3c9bf13921a544e1456192ae0d4c4c2426184c22d6a27ec7550f1913e649c808f12d513ce2da85f889cf39e4789832089c33f7c3bf43f987ea0fe451942c3816e0b0a266cdd705a20b3c2db85b3114912f60b48466894b0834105828d036d08e6021830708760a4c3a78de90fda05fc252824704720914780855314e112960218293060e1d3c6f481cd036d075e183804303ae0832233c5cb0016173a22ac1851a21) (ReplayFast.packedGroup 6 0x1b4c34186850376289c641806500163f5201bc96d129e31ac4be893512e600dc4b485c9126a25ec4b482ef10a21c341828c2111f500de4b9893512f6327c01b4ca189be1ec4130886f119d327e0e98b87060237d264ec59118c5322e0c48f4e990b45948064c83929e25a42df8be284f7253c13d80f698fb062c18183c898ef28cc3d14c738cde3222635c97d176e002c6a14c61894e094c3ed4c5986e60c041e14c4f980e25ca59ac3571941214e1778a1c850703dc4a782830b2e1e8c3cf83850dc23f5a2e4ca3f12f103de4bd8971126a1f744be897101ee15d44b7800b126a253c47d85c90a5614bc8e1896d1bce37644ba806f22de214c89f45c9926a446c4a78973166a24d207bc973126a25f44a78c5911f617246af80f716e62cd6600896912f22f0c4ba907f1b62246207bc5c912e625c429791c312da379c6ec89750c8a03dc8108f8a81ef470c4b8852f12da379c4ba913f166a24d42e6800d01ee214e10088528b9325cc49a897118c214bc8e1896d019e379c59a8dd912ea17240069085189e301a630c00b1a862dcc600896912f22cdc18183731da241441664c59926a1f744b84c57860a15343fe47fb8b2e1e8a0e3c7fb038d314e0b49060822b00d408a80a4988b152c6eb46258eb21892389c00b0e251dd60b28eb886bb1dd41ae4c278dca233a60dc12125ad20ee3a9883a9817002c7fa412b8dca1a0a08dc169255d01de08d8076822b045403b4121824201da06ac0d500ed02be0578076824f049c03b4095812a01da00ac0150255004e009812a81b7004c06d40e180260382495ca231caa194c49542e7810201f423382e697f31ebc77e8aa49453010c5144bf3828204dc5224be7a5a6280a5bccb7912652f665b9893e97af36a42904bd5802e106a5e9c11724291ed677e83850f69133697984cc979b273c3ee8908977b35145c58076823b047403b4bb7a3aa357c4be4bb385ae3082112c22525d12ebe90a9071152121260c585550bf5133610d86e7119d128e24b83c50786050c121806685870b0c083427b819e13320f3c9fb0eda3f6c00589c4837f1f1467b88490d0506f632481bf03ce3a7c0de84a304f50b86170829d17e52eae286878e97372e6c8f44b9f947a263a5cdc12d13f12e5e6a28bd50a3e0e2a5cac16b25852e4e4e78e1313b127de4fb89f116f52e363e28c7b0952010c8db4b8390de18ea2e5c5cb13ad2de649b835312992dc60658ab496df023c4bc4b47882618da4c6c98d0ee2265256ec381043527d66ba8add13e92d0e03f81830b6e3fb2588d0ed13252bfe2e38fa895bb1ddc4e446ed8dd61bb410d4aa99a8647f245fc1cd15391e4678d86e518aa05ac233879117ce12dc5e9481180fe01f437c4723930a0d444b740a5814a01da068c377078d00d606880348e2f12ec45f43bd83161ec41e5431b85062a92063c3750791000640889150002248406389191246130449740c79022248c6d98db506ce0b5c48a82f511ea373c48f852f000224840968aa920590006408891505ea23d46da8db305ae04b4005809b12320d9c00080c7059d00064088923001624c46d98db5025a245404d891906ce0b5c17a88f51b9e247c2cc852f15ba2c4418d9081063e047c0928b4715fe24a45b7920716860a4410e821b10de0ef439180010e2e1cb25b7c00b126230a44934b4786ce497c426892516862f0c4934b43a40e0b340ec822c86372c44408800b126236cc6da812d122a026c48c836705ae0bd447a8dcf06524054497831b19c1173e39683b90e510c6e18d846b164d0c6e346800b0ad215bc06085cf09760c6c3438b2792521a544924b11801624c42b9892f0ed22e4c2c38db51b66204409689150016026c48c83672102047c56e8573124624c416b82f511ea373c48f85990a5e019c1488dfb0781293624b805514992bfe662844907792b76408892305ae36cc6da891505ea23d40968add1b9e247c297892b1802249256bc7070f41204609689151b6a0b5c6d982f515ae24bc3d8892b0f5e24c4711891915ba23d40c58ae506520cfc80a8341166e40b416680c7102204ac57f8cef12512bfe57f82cd0436361c7914affa30a465a408c3270342099c0ef922d10221a346704ae58782329456fd02f05992b5e47a818b122a04b456b8add07920f14120902f025a0b3456ec37306ce24c4711891895af23d40c58a0d15ae15447f1829107960f2402a83710436135c743860095af062c5068ad704360dc406583c50792090456e85551aa204040a2902d06912b760c5882720792b5e0c584d70aa2180a506c28b14192a965a88fe115492b061b98ed10dc212f41674ab1831615543014aa9816e30ba552c5b904352a4e49d8db70b32002c4a6473b852a1cb22cbc5b90b2d1c1e25d84668b2f16ec10d4487896e05a410d42af8cd6074c38682d7060a244c15782d5140218e443780d7090d0abe383870d0602265450082d7129a21c40e9866b069a18f431c92b32586165c4bf910f053e0cac5cf82af034a029c8bd8e3903451c360e9866b25dd1c1e33581d30c7a104c4dd8407135218e4437801713ca25343838995140214cc7328a008e130c14750470783a619ac1498301094a0dc403c80411fee315a33ec6d70db2086a0adc15d02b60b521c4c68d0db219f436b86d30e0e1c24386867b0daa086c0b18aa51552))) (q (q (ReplayFast.packedGroup 6 0x2e0c41082c71a9a299416a82cd1a520b5c335930d1c822c9a5c1c821082a2ecc10d83850b522e0c41084151766086c0b58d1903a6331c06b85230a56358268cc6130c712ece30981db070616a431c8b839a9a19ac5c1930c90434c346a68613172a331c5938821058d2e5633581d30c752e0e58582c68ef30974687474f9c824c32309cd4d10de184c4d980d70e9e33442db85291a9a1b6c2d4930d10de184c4d980d70d6a18d468c82d48e9f1de4908874f19792c2e5938cc71c811de6163930d0a72353443786131366035c36d85a921062c2c593474f858e4c3429c911a8c27353443782c7261a14cc3a7438b9a9a1b7478e8cc6858f35344d082c70dba215a163c9a1058e353420386690c6e1b6c2d486b51a7226cc6b18cb916f633446a6866909be155450a42c793420e2c5d982c7008a32e46a68669197a4c3430987dd19a114c61bd8c1a858f353429882c70cd22f4469c89b31766331c5938cbd0ef20b3c16a830303b64c3410d8b8309be15540c0845901fa2c54052816522ee17ea5c1d21104fe33423bcc7791a7226cc6a68669069a32fc6b78cd117060e1457185a8970721bc452863a858f0b1c92782ce858f19a45e882c705aa076c60d821a858f0b1c1bd8b82871726842988bb3198e2c9c6a686690d1a35a46b684df261a2e541818cbd1ade0e2c16a81db0c6a086c394872d0f5609d414a85a9046e09046b88121064535c690883391ae21a546f989769ae348448e38ed69adf35342aa84df0cd21a346b8837b1add35c64378fcd043535be0c0816b070a445c2fd4b959a9a35b4986855509be14c45d98cc7164e19a416782d1197e22945ca818106f617ec2b98b1522c535b669c89b31766331c6688e1d261935a66b489a09ac7358c9864d69976632e469c89b3198e35a26b1cd3913662ecc6638c208a6334e44d98bb3198e353433485310816101c6b18cb91ad330849864d63819617b493a4d5d9c3a3342298cd391766331c6ae80cb008a32e44d98d4d0cd2184c66885311ac345b49864d5d9a9a21bc6c24d399a9a19a42068bd1153e035c69c4d57875a1cb25d9cbb3209226ca5d9cd4d0d1a10fc9868305176632e221fc1d3200e19a46568ab502ce086c43782632516006421f872c8e9f10748b68cc703a61d3c38483711aab32f417792108e9f331c16b8d4d1972010417d874f2421353e7b090909a971eb492b4d458b8216f410d4d4193b61a544f34d2f998e08c2682c6411a0a402a411c68d1a9a34f40c187b110461ccc3018b1b85223f8a411cd4d164e331c26f882313421b6c6974823904626cc3468d4d261a137c4d085330f623afc6638b1b164d34f63d8886f1d8234b2411d30d1a9a1a343d88d3d082a34b4699840d1342350469485af019a32e429f88229a83150c2914d3f86ee416a69ec68d1a9a34cc2a185209a7321bc5a380d49a671ec42d985b71a5934be72085a89a5b21bc10d828b0e5534a6209841501ae17b406a4d1b9a3634a2695c30500ad34a69868cb91a3e10344d084150a4645b429c89cd0b6e344a68fc5250a4203343934d1b99720b5c02b91a52619344e5c0821a8193104c20a80c8961321bc39647cb9612331c2998ce10ea633443b48d4d0d1a1e3c3c586b50bb61f2c25f8395167a1fb4320898905261cb2584c5331611334666889cc9a1f343c4ee86a510c1343e34d869525313386283859919c133e659e89b299c342dc668c69513a1332e2aa8826936726cc34a89ae998f332c5938cc7197926864d086951339332e497894b198f0bcc9864cbf86de0dc410d4cbda502250265cc90b0d2a241a65ac5970f4932be3d686db0e5212b40da4ca98b66320a652c66909aa1ca2471c7ad0db6238a650cca102c2004a650d1e702c200525bac7af16e9320e2a18ab1882a1482068c18301a12a961478fa486ab0d545464aa195f21b347704a3b9bea0b324b5c66d00dd246616f829d1d3d1c5e3668aa08e1b1b4c72c830b144d09ee33582931d7e1cb43d88f9481ef04b467c403792f600dc4b589730cb624d459e8e5521a225b416b8d0705be14ac13d4037806e03dc4ba866d123219044bd8e5505e624d207bc935006e1c3448c866f12f219044bd8ffb1caa25a416f894f01ee25f4428913e8e1b00dc32088ab12f50a0e2d183570f1d00de49a897d05061c5c01b897512f644fc26f89730c8a395417789690f62153c4bd82d71a0e0bcc0c58ab112321404688428392e61c5c01b897512f6191449a870d129e0a0c4bc90b912323fec4b488518f5e426455242838f560a0a386c97b025a1c343b047178e2e25b44bd897110a203da38bc03712ea25ec38b8a3a989f062c3d887d091f7191457b4717806e25d438b8c4f12f625cc322870d11f5313e2a4897b189e0b5c13d8d06989f00dc4ba897b12e6191438b88fb95ee25fa38bc97b0e2e313c2da85210a463d343d787ab12d225e43258c83129e375c47d82fb1445320e3d78969145e25ea627c97b147703dc3868c4e8e2f14ac2a4854d01ee23ec411897a806f00dc2a285c995b6103438b8a3a806f00dc2e4870d190625b44bd916d1caa14dc47d89730caa2c544bc8919194201fc11c470d8e1a25ea641c03712da25ec4b888518a5e25ec8b6870d85be24d22e4c97b12d20b9415b812d12fa31ac49a897322ca28744bc8bb5147a25dc3468e591bde) (ReplayFast.packedGroup 6 0x484400685a90016159c0b88cd10aea27d453241719a9a13f44d0866f001a16a434684df0f5632245528597104502ae1ab8cf4803f49d4083400d85d24844006838b22d9003623c852b02621de432289dd201613f44d082e9001a352485e801f060a1ff200fc2e92422007c3bc400d8eba1de432286530262402c320800c803f2e942d7400d89fa26842958d4d09be18ac65c85371366014c4ee82e924221de43468cbd158e25dc5858b27001a093414481cf0e5a09c45d6835705aa007c15681a51b260352029c405141d007e65c84fd1a9a277434d813111b2225c17492110ef231fc58b86990df61d1415082a302e2007c0558d0f0f9e014c3dd881308be0ff41f283d282e31fdc3f387d7100a05c45ac4b278b66311a585c5b71a1918ae27e89a11a9a137c4ee804308b60fa41f68977060a18ac05980af00ce072c1478de092ef0ba409890e3025a300c68a462b9a9a13f44d08d1d0086137c3c482e90ef204c46888187175a019c6018acd040212e437c44fd826210749868d4f09fa16a423cc47915ed13f620e8131261a353c67c841d02624c346a782e924223d143158cd11a9a1eac20e8131261a353c1749211197233b427e462b883a04c49868d4f0ecd096e315825b0c4d176e1ab929a86ab1b3c1aa44fd945e16ba23cd30d05d235521c5c2ef19790ba6986877905d233441c589a11ec21d9a1c5c5db02621de4585864521ea353480582930c8225dc4d990a50b520ba459385af069e075c2a68de900860c1c040807d106a08344528d8708f23fdc27e835b07160c8c5c191e7174f02bc0834b83880a0fa42254b2782622c2c805864112ee26cc3bc8d4d164e2b2c1d98cbc959715340218aca964f1de458586450262402c320897713660ba46a6852b1a92010c6ec820117da369c0af800c961725dc4d985db0b520ba46688d4d15ee4344663852b0a7a19bc65c8043197a0b7c2d78acb9bb22fb41008da7156f057c10d497785d2334429790d105d2176c2d48ce10ef219148f945db85d233440988d4d0d1a002c3d685670aea176c4d9852f0b2643446e58d048bb735342ed84c90f5a0ba466881310d1a25dc68290d11caa14f46638cb9052619bc6ec81d692ef35342ed87ad09aa31da2edc2e919a2002c2b385751a9a1eb4098868d12ee12fc2ed89b30fca0a2c371872b0cde34ba2edc5910a5e176a4bbc2e919a235343d681310d1a341491287e5189626ca3e5c7b105261f2a174c13105d234ba411cfe31c050ba66a687b10ef21a3414987cb13423d8417447cb89be3e92174c2e9197214fc868479d8af233f23bcc1311a810ba66a687b10262062c2a882e9250a41cc4d084d71a9e1de43e88cbf0b5e25dc72a4779826226846a7877885d3062c6a687b102621a343ce859705160dd43e882e88f3b1a346a681310f62062c3ce87cb0ef11fd67278fe28f9742942d48d4d0f62062c2c8812d16061f423cec641201634143e88ebf095e09c43ce86f889373f8c44042e9a44a1b8c26f86750e550b1e26b8d4a82ab14dc5d04131a61a0ba46a6849b026216a436d82c70b5e484466882e5205205523a7c7ab191a1a562cb879e82ab35343d5868d0e561ca413a84d71b4a2a0c1c54131893633441749211058e16bc1728d4d0d1a300c0aa8a2f0d2a19044d084df1a2e1ad4396827502611a561749211058e16bc5178641171e14ac1728d4d0cb614cc29f8e41136632e45938d1f0192346a0aac2e9058e300c90885af0ed220340968ac505ca1a6434a8d0f02aa2e9c65e469585d20b1c6018d17242216bc096825b17c632f224dc2e924220b1c2d78b8f1a9a14f429785390e9e32e44d989a10fea21ba174c49b0f963344174853d0a5e14e465c89b30fea2682174cd4d093601fc34a82c70b5e45b44118cc705d2268411c8cb890471f2c66882c70fda46948b647cb9a9a126c34a82c70b5e1a343d887cb05261ccc26f89a1104645b44bbc2df1979208e29585330a7e26cc65c85b71e851f2e34a8cc722da14ac411463b8b7634fa24dc695058e35343468d3d093626cc3e58cbc8937126c10d8d4d0d2a2ca224dcd4d10de1a3434a8d3d19a21d3c31d85a90936159c145872d097e02423a7cd4d0a5e14e44d98e15134118ee3d68caf1a59126e3468d4d0d2a34f4163800b09360e2c3a789b30c76002c2d489a116163534410c86f0c6e1054689463b858e1a346a686951a7a002c24d838b0e9e26cc2d785a906b621bc096840d0c7606ec4108cc715952086437829300321cb426a821a8e9f16a46688b190b5d126e005868d1a9a1a5469e886f058e16bc41083690436126c59489b30e9e268426a8d57194920863468d4d0d2a34f443782c7197a1f2c4d98821064240542e784db1f2a123c2b747cb8b5e0b7c6ae474f8b5233848528cd1025a1f2c2be874e904321bc5a38127165217b23bcccc71ca91d3e34c8c050ef11a566a6866b198e40a2309c5330ec90e2e4bb869512e50b1e6a682c70c260e2c2d48f1d164e331c3a746998d461a644ee452d8a5a33c21c5c82113660b1c55b83850706086c9868533071645b255bc00b0ace27d43098d4d1da22adc90887ab19a215d4532cb73197920863098d4d170620842d4800b1032159c668857514ca416c81a8c9494cb0adc3a58c7890432e0c41080d705aa074c59382c701ae0b3c16b874e9043)) (q (ReplayFast.packedGroup 6 0x2cac2cc88e4965714ac04288b50602312c458853f0a6e2324466866f09be014c5de485d809a013c034806b00da012c94c808b06e623c459588fb10b92cae1b988f10116021445a907f11ca30e457b4acb809a013c034806b00da012c94c808b010a22d43b28ba11872196c46e88e51192074c5c39007197d2896045916d010a22d42978539119a232477c8703819e3fcc54d8dd9096e32fa2ccc08b14391276045916c889b164c2cc870281172d9c22688e50116235416b8085116a22e417a82df116222f461c90d10a5614bc29c88cd1192033c5998a25008610145d3444d91da22e416f88bd05ea22c404588d5089a23c424e808b11aa22e417a88b105be22f46e08085116a14e4565866f11912b2e04288b50a5e14e44668acb119112762c885990939113604288b505261e243d68c590e060ca42ba8b9081172e94045844d1161022e0458b2b11ca434461cc65511b12cae16b808b11720bbc4628085116a0a4c3d88c4f197e2cac657408b81162d9e46282ef1171022e2958085116a022c4668b67119214fc458867317492d9e5b38ba5917a0b7c45c4b678116233404288b5089a22c40218e32889b0bd445c408b8eba14ac16b8085116a141c29b853311622324021818b10ea22e408582df016622f40658b67174a022c7f1869b09a61132045c18b011201b40358069009e012c045804d197a239494c8e4711d92e965b383a503962e94033873909b2003c22d866d1aed2e96146913696cf0fb41f48067074a2cd614681cb226d0216474806900d60134036804b009e021442e86531caa0bcc45c4861867247aa042c04d00da013c035804b00d2021443088b911d223b43b588d88e8b08cc3bf408591da0224036806b00d2013c025808b009a02144728e49253107960dd8e58810b0134027806900d601b4025929911721d140dd81ad011202140f282f311d11d163a28e5895a719748e04745917223a432082f31c011c4e209863f0a42314c29243899cb606c218ec31d07121c4c500874513ca1c3472a911105ae3c3c65f8b8a8e8b2534500874512260bd453aca751ca91d1638983891e1e0c745008745137627943869111197e3fca3a2c31d07121c4c2248a010e8a29d638689e48e8b141c50090d122222cf440f927510ea26a2386c7450caa27f218eca0112620c744fe866314e90c764988389063a25fc500812d15a61b4c342894d013622ac3d886410e192b4e500893113de194c53ac8ab12991c4e18e8b670b021c4c4bf8a01025a05f404d47138b0227945008b67063a25fc096806f013628043a289d91402253472a916b05ea43443f68913103e2b2c4d445f3830617cc33e910c87131a34569831d8e261a3453a831d044e0da4667831e863b1c4c5d2831d149a3e44523846b0d5215bc55b900f024d0c765d287130d1a29d41b58ca708e20e243458317063a2cd435f438988e21c4c1c49063156e15c43a68cf9024d2e96389822919fa2a4461c8ca70cfa2e9455b4c3986d630e267ec67b08e217dc4324ba5974a465a67cc4731dde497c8318ba50ad133d61108324962f11cc22491a3230929d67ef90a51abe1c4c53a8ab7109a162408f83410d7d29d658b893114ea26a45008fdf214a357c4f2865b0b0229948cb821b19ea395258bd0c9140129d65008cf921951c4e58b871308d611c480a8a7504351c4e74c871299f327947ef90a51abe280467c8ab70e8a3d646ed911099f33f7c8528d5f140216045329197194e33d460389ef0cda4bca67aca0105ae3cfc8b54ce1947a280a668c4a90105331e3e58055197b153c4134cb9a1be451c18081d300f132be0c583bd194b135c69187311a4a015452f48f985e6000416f895912a2313c47c4c4b85261ec463e4c038f5e39c4625483d8b6a1ebc41e8c02992b1ebc3728bec98971ebc5f68fe10dd6086a601c7af1d5e3f8410d44af829212bc2ff438b89921b841c58a5e97db1e843cf83750b2d1a567f0867d1ce21a525f4c66b1d7d2ece14587b103160ef41e4805520f12e960058b678b022ada5accead04352cd66348a028fd31fa44984a75824a29d256ec66b00dd2ade56e89fd13ca280432a89d921a228743f6852b0a7a207c4d48913129a44441798dd9019e3024498840900862fa456a8ab6962f0da4874846b1f212b7e06084670ad12b764fe8a0113ca46a450e4aa58cc21d9a08cc149028a046423980a4941f033c16a81db141e086a53dd20723f20b3a532c581024a49e2507c54b1615270e122814500cd047608e925c8e271c4c8d18ffc9367060c44749a182c6004a4bbc84b14891bde6c986f690f30c7c1bd83790435204e040807d0ba1203e040807d08ce4b723fec69119a509f613e8c628d73271435c89c28fef0d8c55e47e799aa27323a9c75316691eee05985048ef31b4c34247459b2a19140be89ee8d7f1afc43c856d0ade12cc10d46bf824a29ea35ecc091bb212dc65f8dce8d3732fc10d8a53039e299a34cc66d16cd19ce0678b0b1bb22b542d9821a84830dcc181818b18fa0f141208ade8c57374c27345af8b26166440744fda42a219496381250ce511e69678f890e59117e2cb835687fb16d429092b11fd90f9635f86bc87a709c48c8437f8f421e7c1bf85968717060c10d435795ba1e8a174ca3d04674c34006c131001a34ba0b8c7e5188e08cc10d400d85d2) (ReplayFast.packedGroup 6 0x4641a540c180fa016400b81e10016299408d812502d605742b68aad0ae6140427a8c97020a021e09885ca80b32994092800b00b203042b6925d1cf208841a6815d02ce0dec1b5808700aa09143f0850109ea1a1486f8a19014a148c35a81a3020a172c68a81f794ea2802082c105020607dc18441019402279481b89ee818301640b5816900e742c447280c080b301fc966816b2162030423b8485024a0c9c60d819f03421474685832902d2057c2e0859114ca002c8a182d51a6a016429590bd220e328c46f88d500e6114420d92b90d6a23a472a8ae10cba2ed449440738c8201bc334919d176a0e3202cc07f08ee34d40058c970b82450c242848b0652164402c82d7076a0ec403986b50e5e44ec1c64073a2da23a202cc07f08ee34d400585c12286121424580630b2201f408080730a0a155c02c806f1022173c5048ab7086a326c897405980b22fac31f410180fe11dc69a8485091605a40af85c100fa002c22185050202154c6a884fb082e01e437a44fb8016170403788110b9e23b41c6444380fe11dc69a800b090a122c0b4815f0b82164403e84fb0212110c0378a41102211442e790b511db33ac4fb84348887450c20b80598d6a1bd4474807900b1105e31f86390886105a474ca0117fe27ca072c0e513e5239609283211cf211ac90a811900cd2376093856e91b327544db91e30b26002c4e348d59b6624b486689628d4f09743ef404b80961a9a466c04b1b7100b6016804b1d8d0f96016804b07c92326025802d18c106f601681bc86cb00b40258364918b00b40258a4887f300b402583f8817f012c05f48b5805a2ee23e0c04b0f81143e025802d0a1d22c6025802d24cd20ae025802d1055182e016860a8d9300b402586c889df00b42774027805a009a456c04b005a37122bfc04b0afd05d60168174914f00b40258dba800b00b400247bf805a1efa3e1c02d0f85228e016804b14611f7e016804b0fbd1f6e025802d0fb51f1e016804b0f8d1f5e02587d68fa7012c3e9489b809629623e7c04b0f9d1b2e025802d0d95225e0258a7e912719f442f45af930e16bc4c1488d923a377c492413182621dfa069c0d31ca9222644489ea8f6b1b5477e87b5196922264bd899123fe24b2443c88712f52216337845090ef1a2c2598a86899b19b426648278316153443b882687730ee4635487f82fe033408244c98f5a2bfc264429784be0a5a23fd16d162a42f201fc47f007d21ee50e89e490ef137c8398bb305f316cc2db821a805f062c665402d85f20b5c444802d110a229c017889b10f60bcc16f887710fe19b40e9907c85f3229c45a888d10ee0be444988ad1146195444b48ad9112153c0168885005e226c14987b109be0b644378183198e21ce606860085f3223443b88a722da14f417c8872911b22d4453865d112d222643d88a71112223445a865b112d223645888a3005a22144468877005e226c45382df20fe21fa446c8b111462224453866705e61d9472085390a6622b444988c5111922c6444887b114e22c44498661116a232445382f310ee150c0168885114e0b7c17a887f0ce621ca462c02d110a00bc44d863b0b6a320c264c4c904350be6453802f113614bc17c402d805a21ea17cc88d0a721274444402d914e00b44628877114e0be458a8896918b229c44b88c51112196c6b2887a91932cf444648c5805e226c0e9866d118a232420588cd10e60c146fa8a7a919b223445382fb18412326017889b0cda287a462c02f2092226a460cb3710de411245ace55114d22c655288a6809b152c51a804c893b19b4206854d1a3d117e18183731b9d113632887668477171c92a402f914e04b4017402d85de04b40164031909608a411d402f805e00c444b864515d5098633482608773350c3bd89c887372a4c49f408b84520884090811708d2019a043c07d00fe21e453140858cde3afa036c17f018a237a035cc9309561cc2034c3b9041a083c0e68ff6809f20d49528684809b1f947d7404b91d20134027806900d601b402592991162196c464864511ba021446a844d119a103432085451a3e3be424e4085809a013c034806b00da012c94c88b10caa239432288dd0cb62324320839b0116021445a84df010e23143d882d910de18d40c18d1d08bd021e476804d009e01a4035806d00964a644588655010e239245ec7b1078e1cc40c187fa9163022c72a4861825a1ad45678a5e90bb135c69285f887370e6c464808b00da01ac034804f0096013441292988ff7135c10d45998b162d321fec7af07f91136297849c87370e6c46a886111ba021445a8a9d119a14bc2268e0687370e6c472859911b10e6e04288b510c22374336839b10de18e21cdc86111ba2d0447887fb0f620e6c46247fb810a22d443088dd168223c426f808b07362314512818308bf22c48b6852b0a6e18042db88cc81a319bc26f8c890b2e0b643e582930dc2086c0c180d100aa17fa1cdc85d117a022c1a992ac81131eac3a78c8d0dc2117a043c85d117a022c0448087073636941a68353118223c43d58c8d0ff5218604588611ca928961498a249657010c183818b10ea2bc40b4816709360a341424acb8d6a0b62512c3071bc101de03b806691730c1c72548618c8a236242ec85d118a022c45c886111d92176026804f00d201ac036804b2532289446a8acb10ba)))) (q (q (ReplayFast.packedGroup 6 0xb4200fcca3006e284c1f68067016604bc1f483dd01de14bc2958923139a010c58e805901ba133408e8305003d04760f08c1f01021094137811d150d0376059817b018a0372075c1e1183e1b6434240598a5e39a442a812d032e07340e589cf12b2181414e80590d4a1a8c3e788b50e8d020e4b58083137901660e68fff139d00de077852f12462b8403282350a56284c4e68ca300862c7402c89bd006e274400686070106087c12789d301d61954637424f8086064411c8a8b130d087e00689d100c201944e68043043e0a3c4e689cf0c8a010c0968e5505ae0b7c1778de102be25644c381bb08823b2c65f91bd1725087e4e786450c0e31bc075408393a239a44918855025a1904337866d13a6273c5428c9121f23fec12781b10efe200c2bb8579113500de077852f14262c7465180370c8219bc33689d3139e33ac7fd8e55130e0b5c16f895905ce0dcc59b8b8b1e4e086c93a904707d235fa01bc05900ca328c50980430a5600dc7ea844b19a2116201bc05900ca14ac5098ca3008604b404183e901d6225435586d50d6a468c40f8d6b161a00da041c52b1426328c02180ef0a5e087c16180af01050b0e030806503663f6444a884d048603ac2468e7f0c6a0822041c52b1426328c077852f02b2087c02c8ae11cd2018403289cd00862c74362850512b20b7c44a82c301060cbe50e89d28587256465180430a5639fc14784c30daa075c1618986843f01fc44a84cd0dae1bac675405980ca05646518a13008614ac4b5819500b2369c69840598a56284c651815900ca25ac0ca800b103e2b8458e80ef0a5e2b7c239821f065e33ac14786ab08fe02bc0d98f9d219e37a402c834288ff27344e7864500c2010c36283af99922562197c52f1cd20184021852b025a140c3628959099a016401b835b175632aa10fc06500861414075844b015e1aac20d821f0ef106560ca8adf08ee31ec1ec844a832b010c4758da7171a15a20accca302b20c1c0ca42c3903e35ac40640838cda010c0c886d310be020c7ea844a832b03bc29789870ae62c741978ae082b315cc6518a13008603bc297852b02b206547fe8067137a2b841f6848f14c2116c33789cd184a274a0cac4e50a56284c6518159163a03bc297828d075e0b0c23f896b032911fe0218a5b010211040eb42c3851a0194021812d0cda1a6411f80eb12b206ec27f829d05be0b0a1d7c4e51946284c021852b0cde0ebc0c88238875f03bc29784e51426328c33789cd008611fc0d28a25037604b44e786050c8a33044e789cd075e112a272c52b1426328c0ac80430a023a5223fc66f051e083a197ce6916e5056605981431a2103be6518a130a5603bc58e895505be056423f891e82b3255416f89af00861bd44dc815901661394336844b08b6101c25f80af039a0cbc31c80670d6a136c4da865519c513963cb89ae82b326e416f89af0f2e141402189ad025a19b4225845b11d6101c24784e5047205644c18dd50c7226ec35a85d51ec51bd64aa82df135e140c37a895505be26bc3928797980e26c2392c66f07d2010c4d68955025a06440ac8239130637544dc89bb06a6175479c46f5943a26d20acc1d1039a19b402181910436031408181590149064620584d508b105860ac8161021103be0778b1d123e0bcc58a89ae81df284c0c889af135a19bc4da80ef1356236c4dc46c5860a041c74a8b3524e906463628ca3142614ac0c885d88d8b03bc4d58ca3142614ac05985cf030a2c744c189b90bea3b122ecc043060a110410d81cf041a0a1c13191cd1d2906466518a1300860c142958a7101962e6408489b102fe26bc4c18df7163903be6518a1300860c1429585d912d6064422080ef04361a3e0658a288883010c182844100ce23ac1f4823f039618f693a8ba6847f082c11f820c88830fb4267845a8323073c1068263059903be509896b0a56328c2ec8043060a03bc10d8441032103be2958a1319460c140218003019605fc0838983014e2c7407789b905de3a5a0afcda7097a119c0af81088bb3162405985cf026e05ec2b68cfb08cd175688d85d5179d173e1828d108b9719a436d826120b90dfe1bf8fde8aaf04ec53b42db835a0a7416d82ac8a3b443426b84dd1366086a27dc6c11145006e00d87cd0fbd13d60dd8aea88a30d8471644438eaa2f8a212c08100fa119a0e2c7df0ff2071220bc181018a040a1d8ce1518c62a7c33486dd0e490e3603f807d0832005c0f0430982d63dca0f6c0d51d51068e04086e10e750656032868e827f148c09f8e5082a320344b2413587061e5a098c53d21a100fe32581310c1a1aec3a88425007d04c63b886bb0ea23cc43c5403f8ee2192c35d875102622f6c868877f0dfe176401f41318c9604c43b886bb0ea2205c3c587510fb6055c36241318ee21aec3a88e5b21f1046e4848537136104664838537135d041609a857e81bf08cc3c040c192ca278c043c0df13d901ce4f9894505be257a001c059002e049403e811b010e0dac00180732459021e0058a650236016400b812500fe1edc082816b02ba0dec2b6925d155a07b42b9850109ea325c0608521010e01bc408874513fe05442e58afd051e037464940878016325c31f863d032a19a456e8f8f010d03060928059002e046c082816b0ada13d455681ed06f614840604105824a01f473c8321245a) (q (ReplayFast.packedGroup 6 0x270203bc2270442022c10d84651fa601da414c6550df620a245ac9c103a22482459caf713950eb61d688558caa27221d6c34d127a174c4e3812d1166272c7ef83ad10aa271426b84df197e17dc4cc8957190e246407b916d0a6600b242ac8b313961bec42a43ad916a22cc4e583ad10a922d645989cb0f6221521d6c9c71166272c1d68e630e6117de1b485f691671ebc5f64829938e17bc72a43ad875a2fb44e58829138e24f442a829309be248444691c090ab271c2f78af690530eb44e388290bde214c5f689ca90a72bdc4e348299052098c2cb89cb0526248449e89c715a626fa414c29312420eac1d689c7127a18042958db0903f271c32a8e54902f26fc32289c09023271c32e89be82ef1a8c44d414f829e05da377c7af10523f845f686ef04351ff601b90d08e9732ec3ad4655938e24f417782f305be0bd449089030caa255c4c289c70e96154c02c868f0f2627142ec86410cda27044df83cf1396434401b80cf15aa05c22ecc55300b21a3c2ec47938aa619bc267468f82fe1a3a3a5c9bd138e26643f689be8cab271c17a890305be255c179892105de261416b84ff0e96062c3c9865510261ebc583479389fe26ac2a8818b138e1e4c4e0888b13324a3402c8739137e271403383cf051a2dd44e5479389fe26ac4e381d30e46266459e865b137d1c8e2a8818b008619b402c8739047e019a339c661167919564e3812d0b22165c4e5878b0f1e0d3462789c50d762e1c4e044ff8aa219ca1ccc2f918890e5e14983bc8657271c32a872482e705cc4e341078b2e1ee2056c17b063d013602689c705de014650e89be809b271c02689cb061e0e4c391832b05de0e648b680511be626fa028c9c7025a01344e5830f07261c8c083825718760cac177815309fe0e5c46482530fde200401682790a6e0144056404d938a0c3c4e382ef009a13fc4de87ab0b6a165c4d5916d1caa14cc32089990f26137c144826112421fe632989c0809b271418787f902de271c177916d1caa14ac27f8641137a1eac30084df1332194433385330a7e270449089ab009a240a3fcc32b138e0bbc72a8641073a09d43c989ab061e1f3427f89bc8f9b1eac3cbc5430b6a2acc7a685208f27271c177827f22da26f429585330a6e1eac4cc890309be2d4c39886e30b2e3e6c10d4779900209e227fc4ff138e25bc177839322da1f7472a8539120626644e389bf0f26191424e89c089ff271c13f89aa897b0df43708707097a059427f437f86fe350a3a5cd7517f23f7a393c645137d1c964e3871f9caa0bbc49e46f5937e002c4f246eb93aa1ff44f946d9806e45b2362d1df10f918e6369872c8c6b05a445946078086082414d81cd0436175605784168b43194486d406b8db601aa28ac60515d6096c0e240a981520ac2280c333129113fe0a38f3705a90dfe7ef8d750f561b541bf44f59a4a086a1cfc549081a19a45e888e701aa14921bbc37506ee086c1cf80551a9513961ba837704361eac3708bec858f137c2a792250b2e208c300829103060b1c10d44db98d21412267c4410402086a261c3071a4d12661498ef0891f0f0438f83c4843f087c343448d846634ea221c35308850a0e3a882830b421f6a140d2b50501025e04b82c0831b086c2d9818c88ff1a147c4872e88d30604065810888ab323c48d4357991a2bfc3f2835688971d2c3f242738dde1bc4139821a88373c2409a43af8f463e2c56b424f95f2093a086c10d21010d0e2ca8f62866f0cdc456432f957a24ea173cb5513d90b0e0908320849f0a0c12e88a2843f11c410d41fb82d622920f5cfe30a09071e13381ea832b0df4432417b82763282002c005038d01ae149866b00d618da0acc51502970af4575411d86ee0a12083cdbd1b5e25fa081c40f196503d60578d79020d0166059805881df318c20685c10e4d020e08c8a1d140900de0068b1d01de14bc85c89cc801b2c74077852f1946284c295892302b2273401b801f01060fb403380b300b2261c177832f0cde06544de8a6115c2003451e40dd980e273a041c0ef0a5e14ac509892302b2273401b8ca300862c7428280b300ce03744e9808310a6261a041c0ef0a5e14ac509892302b227346518043006e1414059806701ba274c32a801f13a22c740968ae1001a1a5c50e82df12b2020c021844b11d60fc465f8c15170e273a06ec66f09b6116a00fc01f15c101661838454803f00dc077852f0a56284c4918159139a328c0218b1d003e1414059806700b2037407a89cf0cda116c25f84db13a61a7432a902119ce083207ac9cd008603d426784650932356434684b9152218ca07ac621002e010c20d844b1ab219bc7a390a313a63a6434e863281bb27340e681cb139e2a5c4ac40598a0a02cc03389cd025a06dc057846907b62f841f88403139e191427a89cd139e19148108043025a082c02c866f01da12f46758b2315da1ea202cc2d1075d007e01b80ef0a5e14ac509892302b2273458e8ca307da0fa403380b3003e016402180dd020e040c73b830502de2fcc4c38959174625c206ec0dd02de061407a8bf3130e45941778a1d13a607ec6f040dd8b9e344484b80e1060e052c0b38bd30685016605989cd008606dc06e84cd139e191402c895905be04740bd8d11060e28bc4c3417b808603d41058a1d0cde274a08ec103026e029202cc30524ea) (ReplayFast.packedGroup 6 0xf74249806717fa468a173c56500162edc092811f140608a454886890cfa125c02a89fb00ce40244f18247243e06ec45292c705cd07f61df800b176e07f40938565152107f62c481fc87af1ef448841fd80162edc0fe822912ed07f61df873f13fe04b42e5899303fa11c455c8571137216442d689d70f7a24440578e0f014907f62e5899300162edc4ff821b14ee07f21dfc00b176e11cc1df8437137211cc0058bb70e7e27fc0968aad0b22147c0b5832107ae292a28fcaad00162edc42d8707230a403c58b8221049209c4191443788e6002c5db84370b962ab42e08d45044e29dc874868b00aa17ac191443788e6002c5db83bf823e049444984368533002c5db8127023e27fc224884d203243440058bb7023e049c224884d148e11cc09289ff0a3e26e41df8fa715c214cc8cb900f134e4304113896b039e010c182868b094a0a6228fc47313fe47dc28f89d7113214e41f489a68b97002c5db85cb00162edc4ff856f08d61afc80a89932236252a1bccbc313d90086113837900411b8e61089b88477206411d86e304351806021830509be15542cb84690c0217e40a187928e1f1b6c78e4155932223f480f8154875f0dcc1d787a30e1e0b3413787e48e4b166c462471f8016236c026470f8f3e40943f2441b80160132139c44b04e6106c3d446f18eae1e4235ccabd009919567e38c3d127d17be11985ba8a37089c756822b25d1071e0e3851b064517ae3768ed88b97161c7fe901519e90d2e0a4834a82f706840bd8cd68b8b480c8e845bb99aa1e0449f8339130d132e6818066849f1d4412744c9a2da1fb401b853d1352127448940999136132a04bc099012d0cae0d487c280a30a8c3e1404d809a13244e0893d137a271c19589bf00a2197432d8921133212743ee89028657013419545b9869a2e1a2b3c1d31512158665f8b868a1b00dc52144c99392271c393881e88cb1eb42328bf70fc911963d68d8b09910e2e7359035044e1f921bfc0371785004e09d80128657272432a86d9138d013602689be81171f6c74788b0809b01344cc89c70cb6022c38f898482e73bcc81b404d809a26fa028c81f139101364e48655138e013460389c0809b022c4c2804d00a227241bf817310e2159c51e893c82e7272432a89bf0716271a028c08b130a271419589be809b26fc0458985138e255c172804d0cd205ca026c9c7011626144ab82e5137e05cc02684df139201444e587ab0db61ca441182430e610e2e58a8920858f137c3d585ca82e728744e240518116255c2b080510116271c4c282e5009a318c4d5812d22da1434938893c80a3022c4c289bf02e627141bf880c809b022c4c289c7025a164402882c713560e2c02689cb1026272432a84650b72270433489bf1842310448189211a3a121c5cc85c48b73272402689cb0caa271c3938af688cb272432a89c7058e1d944d5404d858e26ac0458985138e01344ab82e50eca271c2cb838b0f56137c13089c118e62484329808b130a01345178956809b0e2c3d585bb0b72022c4c2870f12de013449e438b88ca2712163c2f90b6a272c4e4838b138a19544e38af71626288c45a82c6871716d44e58fdd011626142c8838b101a255a2e8c72b0bd61cb21c5c5d105f201441c589c720ea0b5449081db0ff10e2e2e8838b0a3e1bc44df45d1939219544e385b5116509b643c817b82f60c9a028c38b0b22022c4c2834d02d617bc040826d04d21cbc02889cb0ba21c944ab8f210f0e1ae44e09087150d01464e3808b130a1cbc4e285ef0706255c17280508e5f17bc4e3872f0f360e0c4ab88171332137c6398261124246244e04817938e17bc39785b5135626fc1c189570116261417286138cb6184a3b2cb3b13311cbe4e389cb0b2204b41a68fdd0f1d1c960458985138e04b41bc825712dd17be0b5838b0116165c469838f096e17bc4e289bf0e4a1bc64e3865d0c8a24845ca89c08bdf271c37d88550bde22cc4e3438b8716272c2cb86e30de227044e289c70c961c96045872513090e2e4e386b50b2204b47ee878a858f27144e386630cc2192c4908999153a2702045c855058e27144e3808b07161bbc4e543ad860629ea1c5c9c9058e271c2f7865510a50b1e1d689c70f620b1c38589c90caa1d942b98817071617fc4e5872f15ed205e1d6881713961b8c2cb4817875a0b1c4e487650ae60dfc32a89c710c21cbc72a481184e205ac25d821a8ecb0dfc5bb82c68e5f0eb44e3818310de205a163c72f13321f2c4908811138e24f439789990f96248417987b115ee0b1c4e5472f9392271c4df865b0caa1ec41d689c70eca2bdc29989cb135616d43708c76875b11944e289c9075a26fc472872f11d22662397c465138a0b6439789208f4b1ec43d292a319691cbe39789c90caa11944e287b1075a24f44e38f1715a6272c40c8cb513560a2c29b8829078d239623289c5138e196c32e899905b22482397c9c908ca27141d6872f09be266447288e98caa271c3b28af70a66272c40c89aa91cb24f423289c50e5e137c4cc83ad138e199c4908c4f120614fc8b8472f86521cbc34689bf08ca27144e486550f620eb44e388e51242313c14982d912061cc4845899891cb272432a89c7127a197473948298316240a397c465138a272432a87b1075a271c394872f0c820a2c65a88b288cb20a44e4408b9446))) (q (q (ReplayFast.packedGroup 6 0x8c4116408780b605cc044837d0016000c10b821f00c2092c370821b0196035c65180868497002c00182170112013476885ee843f0224005804d03ce1eb42f7421780b605cc4ff89e3129627b4322821703ce1eb46b28992842f27fc4f1805b02e627b4322837d001601840bd902100e905ce044837d00161b6c81a816908961094233806102f642fa02dc37d05aa0b3c16b805b03b605cc10b80890db640d43f286d8842f016c1be82d502e6074c16782d703e105ce1be82d500b6074c98689ff042e04a410f903505961ad411687af02e508b64fc800b03fa013210fc05b06fa0b540ed89ff261a085c4fc800b009a165c0fe421780160134044821e80b70df416782d705aa016c0e58231042d016e116837d059e0b5c16a81bb245a077c53e805b0eea041c504821b097212ec29490f31caa113a116cc7f06fa0b3c16a800b010201f40f383e7210a09bc1339035063e0c9c1da813b061a34d400a80af045a109404485e50bd24474504864f18de1412116c00b1812151c2da84191dd2163c21c8504843f33544ea41f1825239520f3c07d01020df40058d371fe209ac1364147a0323952056c07f0c6a14142718445088e0822030d22d00c202b202dc37d059e29f416a81cb043e07c4793808900b6051c3f284bd03ce119a10fce851a02493202dca7d01120df416a81d30016013400190350bde278c02d89ec83fb000c37589fe83cf12b4396419593f2477c67741739e7a27ca030d22d045a01846504013a13a004a043d0f300160df40bd807505ae02dc8b6800b009a26dc46c8c34806336ac9184013863e004c1934003800627d40058c968007000c026876d13c6021c001804d0eda3f7c01886e513da27fc36a8a2303cd021e001804d0eda3f7c01886e513da27fc36a81e70c960ee435a873505ae021c4b28f0300e9021e66f89fe80b71ad40b989fe806b40541904031806a1a0c0018fdf0772021c0188a6f0fca165c2598467070207f404380031fbe01343b689ff0fca165c01b83b914ba278c01a90d1178606543f684f1203227b416b89a7144210fc02d41fd8f423f7a018c003006a00c41dc81f78d0a01dc34140878006021c3d48fde810f000c01a868307721a141138fdf0702086c026876d206a25944ff836d13260b94258834d13c61e7c0438195809a1db44ff8fdf143a45b40f387ab15c1021e3a087351c4e14a201ac00307723f7c01a819506fa40d40438f23020d021e0018fdf077201343b689e313fe1cd45fc8a5d1296430485c909914fa1f9405b8086832b000c026876d13fe00d480c896519be000c026876d1caa27fa0c7cf230435041e3d081070f5104f678d8107199900d6001804d0eda278c4ff83b91fbe00d415b837d206a1d3c09e89ed2186008463c837e827b000c026876d13fe3c748604035800601343b689e313fe0ee47ef8965006a02244718a5d13260b948b687ed15c238544d34035800601343b6803513c504063e3882c810f27fc4dc800d185d00d6001804d0eda27fc4f6864512ca21341dc8fdf231224bc01a87ad06da0d0414987a50ec500d651789928063000c026876d13fe0ee47ef8229032a024c432896506da264c0188a451096278c44f90c10496021a018c003009a1db41dc8fdf032a25944328a91002e08a45438877012612a40018fdf07720db44d0813d17e601343b689ff1326278c44f801100621c6411580868063000c026876d13fe3f7c57f8c55006e0de2008c7ab0bfd000e0058bb7000604940088127045200c434586af012629ac23885f724a60e3a018c00b176e000c0088127045200d42b280310d1100d60058bb70006049433e81e702020044093811f0ab21cf401a818f0d1a19ec2b49071097613f437b81a514a1063e3638f0f00ce086c66e8d92820328043b489fe8063002c5db8003024a19f435a8011024e0b9c02a91570ed23314123831d0bd630cc0dd81d90201004600580111402156401a870d14060c748d48e5480231da40058bb7000627fc08f82e70892213480c8017148e0a64239812521a2395401882d704423bbc25d88110022361c97482d311c20b7c904403593c61da437a403180162edc6f5800b176e000c08f80670a5611cc00b81250ac6112442684951afe004411392e90d1601bc89788111b0e099401887690a0a0c7c91e81b72182374c1838206806311cc0338449092a35fc00882270d1620440058a03063a063a001c3bf00162edc001832504423ff435f400380061da40fb800b00061da4500831d2351000e018800300162edc19f901508d62a4424940318006002c5db803114ee100401a80a5028a139c91e831706f6087a01ac00b176e000c2008a7713fe49d401a80d51222086c4dc918f0a6e07f2200ca91242a11c492940319326252c194800300162edc5f38965086e125c01881490802002c5db9215224a29e224bc7351db6029221bc14509ce48f418b86848007002c5db843708e21a0433d83272226000c10d41f7801607da21bc57100162edc21b8baf09273ff446e443784420c941248688877f002c5db8473155a15bc7fe8eef097608848d1824906463a8c138801085cf002c5db811f0aca0b9c42f879885cf002c5db82e7024e159409283bf002209c4874849700aa40221dfc00b176e0b9c09389ff024a19f480c89e30aca047c39e84b91132) (ReplayFast.packedGroup 6 0x25f44f18029125d034e005804d0092020c03080d30aea27fc4be89e3125e00a44a540d393aa248c49f900b115503060568087222502b6030808307261b543f287a9015a030452a813502861904069889082871b54056808701060e4c00581431faa0194242873a82871b54043868281830184043808307261b5420484b1095619d4343872d046e068a056c6d50fca1ea405680c114aa021c04183930daa1a0c965815881831b543f287a901060e4c06086d50f5201840248083028614a20acc4a90345050e1a680cf028649fc11840ad80c202b20a1c92d121e0bdc0bd40c189c20e1a056c6750fca4a0a030c0870daa002c06080931d5a018453687e520ae02b481a884f163d0186043812b08ba012403086d5010e04ac0a181310c8201243fe4143810e030475686d5012604ac04183930016215c3348d85184e101c52a8fd51a6a0b0a098c2810c6d0306043812b08ba1b543428049001603045138267034201947ea8def1b0a190433581dd0262441c868806082631f9478387a881830124041800b1baa396432080c113fe25ec6d58aba81830e4c899409d8fda269a043c0830726012400586ab010e02743788719045639645138a8e813b002c026804901061a34043809d026200dc0c9409d810e213435586a90d1a012404186d5001601340ac80c1013a27fa060c00b032a14ac06080cf0a4a3f543458a27033e376405985c720de2c040a18504833f102409a82d48183002c026809d01810656005804d0327027445d4159810e1a340248083001601340c9815907ae27fa0c9c09d13ad05ee4ea89ff12f6178c4874159810e1a3402480830016013404ecf3319aa25c2043c84d0106012436a800b02b202745368357010e1c64056817b032614ac2e38c470a42148c6ad88f3081e2a446bc41938daa29b452a818e82f72e3c4ad8bc312b9027604e80490d1a020c1c9800b009a05ec0248159006e22ea0bdc0030b7502760ac8049006e020c1c986d500160134407817b0c6e0fc40c98a550f52164404e887115cd027601b812d19e202720c9c6d500160124407817b0c6e0fc40ac80370d1a020c1c98003009a12dc81a81930efe17d42ba8abf12b1064e4eb8c3f137105ee36a866b0e3234dc3cf8a830f4205ac2598a9111050566346804902ab002c098c04d13aa33544ff40ad8a362ca410d4087a06a0e2c2ab87e48107000c024800b010626444ff80870d1a28846d5897b0a021e12043c0831322119436a804900c2117434140838092020c2328037010e064c04180870092119401b800b009a22ec0568dbf0b263672056c0870092119401b86d50f5a002c026857521a2190480582931f31021e23287ad00921b540da88632056119a041c0490106262c04380490106262c005898713121b5402686410cb618dc4c083f11d5630fc4c14087809226244c387ed21a2260475580368107262404186451caa19143108987010e1fb44c0408785ae25444c38087026223f2043c7fd019e30246ec8c57080a1f941f381ec810726243228e55056e04e2024c6d50f561e84044808300ea1eac02486d51846021c4c580830daa1eac13b80750092308c043895d13d602b42cb821b02ba2e3c4f5811b0e92482a056c0830daa1eac03a80491846021c4f5895d05ca020c36a87ab04ee27ac4f6800322261a348b6877f0236482c2b98154810f002c62a816b0b2e22941348b1f25d20f64543408380ea1b543d582770092429c310808314aa02b426f808712c626dc4c8897b11123a34083890e810f1b5402487ab00ea020c52a80ad09be021c32086450e62278c4b9895b131209d41728da4810f012403a808314aa021c4a78a2f12d1021e36a80490f5601d413b82c90daa01243d58075069a020c52a80ad04ee021a0aac4df0f56155430185f9030e165c4269078810f137c3108087054a28bc4c481550aaa051c50b8454828f19bc231408789be254472a80d3010e041e33780430aaa3c62056c2770016013400190a7020e02b47b090a70ec1041e083896312a625547b08b3c820f429c005804d020e3d8417289891302260c1fd84e90a660562083c00b009a000c85380ad910e26dc5f789e0810f407c4b182e31321020e36a8ed480eb1eac34a4061801601344db84e911b2000c4ff8dab0ab9016e001878280931eac3da401380b60df40058087010601840bd807505ae051c005837d00b6020c030817b00ea0b5c043819503ce0654005837d00b6020c030801302f601d40cf821d010e012408381fd060a02b480b86f301b612ec60587b9059502b603a830506fa087c16b9041164205a446182cb1a6a0d2c3dc916d0a5602b20fec2d7061a08c4065904083cf3d040f841958016020c043804d13e627e40ca81fd02e7165c7f54147828e27fa041c1e70016016c1be808104da09ac81a8173084a1ebc2f485e504ce01d41118087043e14141ee808324ea0c141ea81291c4a3eac10b90c08107079c005805b06fa0204136826b206a05cc21285e90bca099c3d7821f0a0a01d416b807d010e3e9c461830d065234d41f7822d042e21f44f189ed01062f0a116c66d259d087e8e6862a842f079c005805b06fa0204136826b206a05cc21287af04ce01d416b80871412395436241738016016c1be808104da099c03a82d704d640d411181e7010e28b42da87b91e82)) (q (ReplayFast.packedGroup 6 0x4e402b80dd034201bc21c8389132910e6096898b131e192c4c4859715da26244c78389132a40d44b48bb113250e264c5898915de263a0d0c13901ba24dc17a88fd0aaa0b5c6da804308d2015c1f8843908a6134c10d81a1071110e602b898b13120f744c78c6d131e1a740434389962226520bcc38902f110de2c9852c864b0d9c192442da28e45f20fbc09303ed10762ac85cc802b156400a44018ab211d2026c56f00990f9e2b4804c87b315b40264127824e01321ebc46d00990f562c3804c877f1624026411f823e0132092c12500990ee62e0804c876b16c402643ad8b5a01321cac5ab00990e3e2c2804c8717160c02643878b0201321c2c47100990e062de804c86fb11cc026437988d601321abc003147d0d3e0018cfe8697000c5b941bd8eb206f219bc65922050cd62a98b2a80d30ed403443278ea22a82192c30315c90c76922850e849f1dcc127431b866a0cda141c773050503be0778dd085ef154c22042e78f6232ba172c30f19b10b8e33488c085a30c0434d42cb8eaa2fd2164c2ef11f10a6e3a8871684831ebc1204299979a27aa11cc66d04710a06336829a84ef0be4844426d86de3e02135ccbf075901662a98058832319a40c842678cda327a132c7ad16a1098e3aa853a81a31eb406840538a8a014a125c055094507d633681f4846f1eb418d422d8a9e1ce2007c54f001d00ce2a88032845737344ff4077845201da08cc11913c1046e08d89ea844710746a7417d805205f20eac1d5136d087e43689ea843b341c4bd42179a122522106d269134908068d289e083fb45ac50041fb89e227fa0f6cd4913c1079e5088962836b286c4a44001800224b20d0c1391b6a073c16b904280df04e46da893705ea23f406e80d31306073c021805705ae410c8d482cd069a098c106806f0d71015e49b82f511fa03746da813905ae067c02b8980833f010c2aa8469033d015e16b81391b6a24dc17a88fd16e20b5c09c8db5126e0bd447e8057130606840d1c86f1e390686339898e833f074c02181a281bb36d409c82d700160bbc17a898711fa03744c5819f131e064c55289808327010c3368192833f04e46da800b05de03744c581d305ea23f409688711e3a34ac36d886f0b5e46a44c68b030e11037600582ef01ba26043288767130d020e7f981fb0105050e2b5804c81bb36d409c800b05de0bd447e8c57006e2f0c4c4400b9b6a04e416b893705f623dc0d0803712760e6c0a180dd033e24e402181a3001621b20d1c66d156a064c945861a834324dc17d88f7127e36d409c8c57127224dc17d88f71b6a04e416b80cf156a1134436419f927e06563f689408287141c01b8db50272074c4368143166224e20a1cdb50272074c436893705f623dc28380370017002c8e740dd82720bbc17d88f701960b5c76782d305de04b409c837b0fd5007e2b8804c8017154c01f8029235224dc0968139003e24d400587eb06a201342c88abd0ede24ec622893e803f00fc01491a9126e021c0018db5008619bc0f1813905ae037449f8c57003e24ec0af8a9316f62b8c35a83950bba0304216804c81bb00fc01491a9027236d4337820100860b5c069846909be347406e893b09022b3420184b702860d3455e874d0099002e00581391b6a19bc1008043025a0b5c3f585911bae0e6c2348d1d090212c4733419383a61a6411f8f051959056606e8139126e00fc04380290b2e40d40ac894682f719cc49c41599f6624d20a1c13905ae219431e40dd81ba00fc49b82fb11ee04e416b86ed070a326206ec6b5027236d449b82fb11ee00fc069893b000604b48d4878d0f1630ec41d834d0b2224d40268f8d0cfa2382069cc4505f2073c041403f926e0bec47b8db5025a04e416b803f01ba034c62285910b6a0be48d48fc71e7e17c206ec03f009a021c001812d0272037432a91a881bb01340608003002647f2069c03f127621b449b82fb11ee36d409c81431f8e2cbc06e888b127100fe4a2808710da002c069803f2351050e49d8937010e21b46da8139009a20ec4a6801322ca0bec47b883b129a25142d089391066037633782010f56180201fc9471efe00fa069c945126e0bec47b886d1b6a04e416b800b23523f1c069893b01ba050c2d08938828701bc0218d1d09be155478c84690b5a12c425c8acd230a15ac2fd8137099d037649d9193127d034e77d8c57127e113449c4087929627fc17789928107033c18282d080c339548b68645179a3422024c209060e0102018cad5013500a6005804901060e4c0018029006227fa014c00b009a012404180610052021c056c037015903064a58575127d02b68b68bc305de2502043c003139e27b42ba8b73128500a60438029018202b40248083072604e472a80dd0c8a3d84069834e81bb0124041839300c202b401480c1027245b404389cf12862f3429c899f01a748fc0b84029815a00a4030804901060e4c069813901ba278c09acc0713d903761c9813901ba002c642804c81bb03744e640d38006034c4f189ed1bee252a069c00b009a034c2ba8d47139e37dc49f40d397b20e4c3de80d313b6250448382ef18ae3d8472a40d387261fb45b988f718ae24e2060c0290daa40d401087e4815b020c4ff800b009236ac001922e80531b5405680c11e46002c041806101a60e4c014805f129100a61c98aa913fe) (ReplayFast.packedGroup 6 0xb5c238828703a2081c0d2883508ea0ff414083a3037111d603e808125850e8e09c88d500da08344b1865b07462594759869d0d6a187c37f842721a111c61948963040204e423887b108b111c64b180b511aa04e423883fd052632941a6821b0c7605ac0fe888108e7258c096805512ca4aac395447180da258c05a813908e214ac0f38d1f168641a2238c96300da08343d3820088b304740dc443d92c606e40368aa50419078655289588213042439085fc823b000c65b896480db0474036895c823b078408e8621241101b64b180b500da235424e803703c206e408e823f9d2208020f0c13911aa258c05a826f05ae01b43378a2500860a4c107819d047e08040f08b7e84df2894337829304de075c36e823883c3010c3378acd09aa08e40f0895c847f010c4b1852b006e2e0c07a41e19786258a0a2c66f0526020426a8b0903ad04764b180b511aa04e416b8145052619bc51287ad023a2d4c6c38ce9114a028c75f414592c602d420d896300da25640dc896511b60802036c8d50086258c09c82d7031615541848459021611c426c806d12ce1ebc14083c5051a051480a834880db1e240368963061223540f087f32411078646a80430aaa0b5c09c818b12c6116426c810b087a08fc059806680db235409c82d712c60c2422c84d3008615545a7847304360334036848117aa0782036c8d5008604e42aa896308b2134c1848473043611d433681cd08ae0fa4036447592c60c24904447383a2482222cc0b50612235409c855505ae11cc0fe845908ea07449024475808615545a7818b08ea05a417c8af088eb1554021818b021611d490484818aaa062c021849d039a101c0368af088b315540218b4f23ae2574336843b08b2121c3914473816a04e41c485971f7111c62aa82d711aa010c09c818b169e059c578849d12ba11cc54c847088e704e4269847288eb15540218c17109111ce5198471a3ae07f2184c0b511aa04e41fe928d05fa0c24512446d823e0132235c2f3000106d686881b522e21154484446393e627e446c8bda88ab0bd4521890c88a70bd45114009a40e0022227c12707b10f6e20983da871f0e2c1c780668013002410d444d830621ba225cb7d1349112671b89a4888f1ec469187330bee472a222c125076a0f62220c4d7075a17fa212c3610fb50b7616e890e882f1484294854b016e3194487440b8b220f6203ccc81136d0126149804900f1100e46c878e836706cc4ea43b9a1be450c1818c091bb2419c5cb43ab824e01321bacc3b12f50a3e14e897b0026258a132c3b90702086a122c1a5035a32e4496419b835207040cd41f585e2243a0d9cae3136d05ce4f9919313d505664a48a191c623c74496403f807e24fc0ac8947011224d4014806b126e252c1198f3282b305644a0413da5e604f20acc94902b22874005806b126e252416b81391b6a0bec65688f703ea34ac7db41599802252201fc06b1292174c06e902900d625242e980dd0db2002c01f893900d625242e980dd081a25248b6852b1a3e085a01fc9490a7201ac2e980dd22d9002e4a4806b126e00fc01489471282252c34e817305ae04e40058db502b23cfc7b44173928200fc0148947143a252201fc94912862504322806b007e3952081ca2b020501ae0b9893f00d6251c20d8a73128101ae0b9894900d625040d9916d1caa2c5410b8b1d0c8a245424e8942836701ac3d681b312920b5c05a88d50526010c3378b531bd22dfc7d18245078501ae3d681b302e624fc4a489390a7211348b6894300d623520d9c173051e251c4a48375006e43448b68641036605cc1478265128d0dd60b9828f08ca251a0b9c94906ea0dcc1d5894702e62e1c12089150cc611f472a417386ea0eac0da894902e60dd45fc83ab12963dfc3d78b2f036a251c20d89450eee1dfc37f8573097e150c27943ab846e0dd64a4837507560ff4201840b122a03447c3440b92920dd41d583fd08061ebc33386531272250c26f82610b2e416a1fec0b5189e23521d5c3750f5e251c7e08ad1082d0dd64a483fd016a100c7e0864106ea165c7d187af00521b8426b87310e520eac1488b570bfd0ff61ba85971f461ebc4a4818b081624e41fe84d70bfe0ddc24c88d5122a199c20143fd9f460dd42cb840b1272062c4a489470cc2105c2a583fc882f105c20189490712165c46a80b50f5e0a04146849a882f24ec20189490712165c05a8fa302f6102e26985551f71100e72a8948871323543d78375050e0a020b9c93b21a21ebc4a4853711ee062c1208b0702e50a3e1b986fb12920a3c7e090d107123952147c949006e252437d90d1051e190433181b505ae0ea61d489148713085c16b8dce851f45b44a4428185ae3a9c05a41b39292037421282d70f5a2b0405a88d50526047427a41a183b228ea070c983132214ac01b853709be23f417e804308b60fb40378fe300ce061c01980b30b9e17ec0b4848701c20a240db828080df0bf4205804309be28541478607048e06cc39680af082e21ba02bc93701ba04e46da82f511fa068406e81391b6a015c49b82f511fa01bc16b850707122604337804305fa155426f8f190972100c6bb8acd05ee3f8c6cb443f8aaa0bdc21cc3871b2d0e2602b888b131501be49b82f511fa36d409c80dd00de0686069898280df015c4c5806f130249dc4c7406f926e))))) (q (q (q (ReplayFast.packedGroup 6 0x3ce4260840a80cb020409c88d5009e006c4ff82d70526080403980910fa2028c07f806516fe19043358344812301d44ea804f13fe0d342a390a711b202442ba841b1e7207f2048c9ff00062dda03ac13911aa013c00d82d7052606c43d88c4f077a0eec02a818b0f6215442cc849b0c06019c358901502d61c2c05980750722141413492f481030b5c46a804f003604e414983dd01021ec40c583bd0aa20eec2cc80550f76019a040c9ff00061a344ea808119a6106a040c2d702722354027801b0022252414981b1020a27544d2820107c227fc433800301c60e4c0fe90df03661c6416e854706560f6c426807301221a5c040841f1bba30142f0857d119902462a38647085227ac04884219702099406443db80c606141c4878e86570b5c46a804f003604e414981b105ba151c0d9871903fa27544d282010b22165406489eb0c8e0cac1f888f3010221341df83e68657151c29040c99a3e032429142dd91b226dc86f82d702722354027801b0022252414e8293036204144ea89a504020f7c1f089ff10ce000c34682dd02de061491385e1109a10a40398e290d2e1d1c3e984ed0656186216ec139009e006c16b89ff03fa437c46c82dd1ed6123a16ec45903f906ce0fe89ff0d1a467c16b813911aa013c00d829300060f2c1e184c302fe0d3442680730366439c112c66b16524b0a082c04f00360f7416b88d502720a4c0d889ff000614ac3468105109a02cc26d41b1808619bc5bf8247041d0416295804f003604e44d29107085610842328081809e006c03988d502720b5c0fe90df0ee22f244f5866b1a3e2ca45c084130192086c291887f0b2202bc3c581cd155d013e00880b505ba252200dc6ad0272235402784930036041486f81fd01e612144d289490402004489781b113aa27e434681e3010106c62958224810306c4040422585ae0892126c5b3156108964ff818b044a27e2040c9f91292219c1c984c70e0a000c4ff8643248a0d3c3e0401b820a124c86f81fd009e03cc24289a51292080400888d502720b5c1ed854713f2275426380e303c6000c4ff86ad225e1ecc2458081043611c412681d10dd205bc31f83f108661284602801a8103020420a84270a4111c610d828708e1122e03e80cd0a46109e048826487b727e40c5854b0d5a27fc897822599520f1421391570d66245c245849504360f6c2828225015d109e1468249078217dc155cbb112f506c60018450820b04e4242849303fa0e4c46a81e3002208044a4804f136e03cc4d289f910ce1a3400189ff017a190c638878105560cf430f83e1020a226c5bd8bc510061b0c0d840bd93fe000c4fc8867094615dc2bc86430f021f3c155861f084e186405e860a884f226c21386c30d821fdc451442799c6109c5a544a393fe125e001877e8927121410081390d5a124c60189d4892727fc20d810991b627e2027c48505ae04e446a804f021212464ea841b13f2080446d89fe8213010c0c587af0aaa0eec356883d22ae0422027c8d5090a04e416b804f092644ba027d0df03fa121400888d50272275402182d700061ab4897866d093a26dc46c85530f162c6457186b512f60d34432804f041e0a343598491092a116a242c201002204e446a82d705be06e401f848511c2127424980371d21124e24e80430316155443a8af114e205a4249805514a6455a249c66d0bfa17ec03484d914a61aca242c13900220b7c46a820103723f0401f820d0006252c552893f11c20b5c59e8e9103aa14ac65483c51952062c01f894d0d1a31c43c085730652245c10d82870fc20f0223ac0c91a3d11ce8cf83c088e3275400183cb07920154124834d0bee1e3c1a485910b2a04ec1ec44598d1a467c4ff443d811e25ea201c0cd0a9a237a1e2c49109c50eee14682491de10e8e57a89ea874332a4339893a87130d341ad83c1202a25ea18cc5d308050b261c2868283c304c444a838f07cd04761c2806d875a0f9a008c06d041a258c05a88d502720b5c00882c9037204740fe81e103160c641a683c1050e482461b852b03ce0dde17c8ca9045d0c664b1811d03fa000c57d859112c60b240dc820112ca1a7408e920903c207f400880b5025a24cc09c8ecd00e60c640a685a703aa023c2a58c5b129e14842918d79082a17dc662431992c60b240dc811d03fa000c499806d041a08044b28643108a23540f18139072604b43c686c3158a1f6c40088a30d3a196c0bc8705098a226c19e878083c3258c16481b900da0784106411d92ca258c16481b900220804036820d016a24cc09c82d7063225640c587af078a0db408e8333129d0c6629c8c00859301b41068963016a0b5c008813911aa0a4c1de895905031fb4100401180da08344b182010cb624cc05a88d502720ca414083a312c219ac1d08959059200440fe800312ca3a744b1818b06ee164418c80f886ef0eec4b14011816a04e40c583890b2e28cc26b837700210e861d0895c87770d3457d43a38652047410042818652258c100845904020a044ae88d502720a4c036820d12c6196c49980b5025a000c1d089590592062c3d88ca5069a28cc0fe847321a21e3c29591ee874301b410689630a722f0a140c963016a235409c82d70502062c0bf83bb07420edc4ac843d10de2fa467480a285030804140895900da08343f68962850308044b188d50272) (q (ReplayFast.packedGroup 6 0xcd40b88287018d04ee006806909222802034c00d13fe02f402788d502720b5c3c4806901ca44bc24e89b7021e2dec4ea410f8aa6016424e866d0086062c09d887480d305542b980690b2200343c4804f11aa02f409c912f093a26dc46c859f10ea425c1ec4069801a27e48938003017a013c46a8069093a0e8a034c00d0f12013c46a80bd008604e416b810f0316155443a8af102ce05a40aa85731d9217ec26c912f0cda01a4529805900cd055600689ff13f239140068c7113fd043e00689ff13f21e2402788d5017a010c00d813905ae27542a98201225e1a74336843b02be31c42b9857500ea0f640b0821a818b0e142fb40bd817a00344ff89f90272080434e80c518060552062c00d13fe27e410080bd018a04e420d89a500e6043c46d89d4821f0db43778e6121fa27aa062c0bd001a04e406289ff129225ec199841b223e403464a89d4818b00344ff894912f602f420d8003134a27e40088867003647644f5864d018a4c3434f86a10d22043c0c286b50d0a08448b0418592f60ccc14e861122c24414109825505720d643ec8511114505d630886290c4e070c1fc410f8c9a0444087811311361f4c1f286110f86183c1fa8626818b00341a340bd801a27fc4fc80111292006c027813903fa03140ba86b501ca1aec4f580f3040202f42a5824d055604162a58ead020902f64d289ff13f21a744db80bd037210f20bac0f321be07f400689ff13f200444a482010d3a1bfc4ff869d0006269443384c502ea1e0419e889b08a21e2c013878c82eb27fc0018c5c818b437c0fe800d000627e40088949009e04e44ea80c502ea16742cd818508a2228a0c2c00d129227fc4ea800313f2219c105857d0af60612105c00d129227fc4ea800313f2219c3bf869f0d4207561a7889a82db04940b641b99d5a024c341838506fa0de42fb821b03674054161417593f226944ea84c713fe000c433834f0bbe15ec0ba818598ba226a0bac9f913aa03fe00180fe828b1b0c27d40ff88a2301427d878a818b27544ff834f13aa27fc4fc80e3072603142ce859b02ea1b0c1b08d14818b275400189f901c60e4c2288c050f161b040ba400d80220b7c062820d001a0a0449f40758dce0b22032c66b10410036062820d00220b7c03a893500ca003419488d5009e04e416b818b072e06e42a880ff07820a1c0a2837703a9051616b813911aa013c0068329072e03141068673037103fe1d085f6818b004416f8075126a2354032800d0652013c09c82d7008619b424e8145127e062c2aa887501fe2bc484b8323106a082c0e68481018a0fa422b414582722354027801b00ca01f40dc801105be127449d803f0a5e08fa07fc043093a15545388af080fb08e403f814480eb004416f803f129a0d6c03a800d06520b5c027813911aa0a4c1de80650cd6004416f803f129a000c57d85910736151c064407580220b7c01f894d06b6252c032801b009e01d449f8d1716921ad470b859100fa154465485210a46104c0668ff91af101f6027801105be01d449f85510272062c0dc82a511aa00fc4a6835b00ca04b416b893b0ce60834021887515e202dc0b482c503761c8a03ac1b900220b7c4a5803f129a210479a87251691019600882df007e238400882df12860194322820080cb2354006832905ae013c09c8293077a01f2006c01105be00fc4a6800d01fe019403a8e1900fb01f486840758402004416f8065127e235402780ff00ea12743fe413b95e205a40b3822d00ce0cd40348a5280cb004416f80650402004416f81b9000632dc4a5410585f208ba07fc00d0d6a190400882df0036013c46a813904023f0432d864505261cb4106894309aa08e2006c01105be003407f82011f82196c184820c81ff0034001801105be00fc4a6812d009e1e2c2c8839b0a8e1d74320801105be013c1008fc1178603244a1400d91aa004416f803f009e078c86880ff020a24fc0068539041a12744704105802204b416f894b007e253409d80ff037243442958003159e041209dc03f16d62532082c04f0272062c2fd84bf0dfe1a7410040ff80220b7c01f894d12964344096813900fa34841fe407d91aa04e4149801105be013c0f1893f001a14e4106866f144a016438d8b831bd2075c0ce807d010335e40578dfe80cb04e43f083fc8037013c00888d502720b5c346801b0526019416f803f129a252c040893f233e0ef2040c06511aa04e4027801b04020b5c14981b100eb1fb410640658d1a27fc03a89d500ca335420d406582722354027801b00ea437c0fe806513aa27fc16b82930362004404086a9109a061405983891e7216442ca83bf16be0f9a040c13911aa013c00d807521be07f4032808113fe0b5c14981b1134a252400182010d1a00440398e290076359c30e86410c8e06944f582071a3e07340e8841320ae0246057887e807727544d2829d10ce0b5c4db88d9220e05cc33587470c3a0fcc276803a80cb01d44ea808102722354027801b13fe0b5c14981b1134a00444a4829d10ce000c100868d00ca1eb438c81fd21be151c4db88d9012238a43a384eb09da187401dc1a50352083c79c87bf00760d841b1842f1145024616b86a9109a06141c4831880cb01d44ea813911aa013c00d89ff12920a4c00882d700ca00a4354884d03fa437c0c284c3068204ec1c4805512f6) (ReplayFast.packedGroup 6 0x137c65888d106160a2c033838f031228dc22082068657000c4c482e913c50c8e3d8829306020bbc0d14319852619ac5b4431781ca1bfa184c5f3078d0c0e324865f13d60ec44d242fb900607a20c9c00d0326280215cc2b912890bbe0c1837107910b9e2fb83c685bb06ec13142cd97522692164c54f08b50b1665f8008857b19b42ec42bb997e29ea15cc2f512150816132806580ca0812154c66d15b50a96486853d13a50a8633680ee853711f40004215842a03ca143c7e905ea244c0c58b07073104fe654854318c604fa142c11508cd0a0649b893f15263e1213dd1e512ea250c4158a8d03ff094c0ff426f935e43d441d426985ae015c6da8ab50196068a07bc0f71055096e335847e84ab4a441ec424d94462c4c493423f9ef218dc46784070a61050e23b814281a726441768e31121e034c496423980ae034c6da422f872a148210ac5490c822824109c40d11ad08463208adb14110066206801905f238ba107c5911c5d083608f8066841729dc10d4207876a086a102c21b024a0f62080c1010da104ee4c489dd13ca277c09d895a80a30a84028420193de485c59c41fd8c0a1dec6e141f98512324a002c847000901a6237806883df0df403441c3914224b20cdc379009a006e00d81250cf9064e4d4861313c9061649c853f11ed015e02b82fb150105fe182819282eb05d450e811922d905d64a3890d140a45c20b8ce55167a37f20b6c2ef00ad05a65bc832e82c703cc72a414b93fa0d444bc406d87ae01b209dc3531d9904e60dd88b70c8e2f02089c7f11d2627aa088c18b0aa21662075c367031631f42a88e530b320a446189264819b00bc58d8c7c811704b43a3861905523952042c5a919c101ce7e7914f141d01a61f48be080cb0e141f3406386ce076416682d50606036a00bc01710d22a440318400809f0814103866f0081006e08f816710d2049a008c6b513f2039435d81b913d5003609c88d5009e006c0068069052601944db8085083607f404589d50022441c03e866f144a075c4f581c901d6464c03940c386b62cb2008c00d00ca022c46c8085083607f485388d5027201a4149801b009e004403e866f144a075c0e480030f1603ac3f84011801a019404588d9010a106c0fe90a700221ad401dc0030f15004600680cd00ca022c042841b03fa429c034801111aa04e40618073261a0a4c4a489ff13c226dc14e877113aa219c3a384ed11b226941f9803b0222145c1fb84230c3206a43e18c050d4d044615d8ae2818701a4006801b11aa04e4061808b010a106c006813900d2269403288d903fa429c4db801b009e004446a83fb02761904100814b0a2d0336006806501162364042841b03fa01a400d804f11aa04e4066807d04de28944f58c1f18521a144f940cd80d2003400d88d502720804714860516da030e4f5827b0d05022e0428387001a04e403482d711aa013c1cb818b010a106c62780c3202a453400d87cb134a1ec42e981fd00ca429c4db86fb01c600440f180cd17d23f244f5864104020fec57586051d26096c15e829b0fe2059c1f7808b0a5617f41da85051ff202ba045c08b0b4e145a066c13900d20b5c46a804f072e062c042841b189e030c80a914d00060d340fe8065214e1ad41388795043616440b183d881871ec41c59095088217da042c00d13fe019485388d5027201a41498011001a252414e801b009e1db404281fd018625ec0668111022601f43378a2503ae27ac0e4860d01d627ca089c9b7220e2052088c069001a006c02788d502720b5c1cb8c4f062e17dc25a8e28819b00340088949053a0194853876d00f1030e0068065136e00444a4829d00d2429c3b6808503fa167c5a44085805238a403c4065827201a4232808511aa04e40348293002200344a4829d0036013c16b81fd21be019400189ff019a27ac0b48397189e0ca41a6820102da443426e84d7202a030c0b383950832105a061c9a50c8e18144a4897b069a141c14e80e3022625244bd829b10ce41940f78111042205d434386cf08021f7c1e687e3112e030c7c9411382262c120b6c54b189e0e5c149867d0dae0f4c2db836b10fe149c920909513860e34388820682d3003416b813911aa013c00d8069010a019406689eb13fe000c86f81fd1292219c00889d5040201c4922834f02c2301445186431135059e1be868282c30d8456c415f800627fc433879d0c0a49140af86a5035e18620afc29d0c0a1d1c26087d70fa630f43ff84ef0d9e08540cd413b85261cb41498f950276018c268815f12f62fec35a885e82bf0a4c2fb885f0cfa1c54142413b9f2a46b438a8682819b0a4c335813b018f37bc0f98dc70c71019686f81fd00d2003400d804f11aa04e416b80c7027627540af89ff00ca058435a886f0dbe0d0c066836b04ca05b20b0c2d7027223540278069018e057c032800d13fe19ac98681fd05262efc2fb847280cb05fc032415f801a07e20aac32d129104ee3358293189e3f24173886f07a616dc76e40c783fa00343f889eb00e6437c04289a5002227843b8864719220ae43c6408591aa04e40348293001a006c027801105ae209c03e866f04de289404289d523b2075c6f48c1f0392456c3d681fd13fe3fdc34287f106862fec4bd83231706049a05ec17f080501a60068069140202f402788d502720b5c09d818b0f5e))) (q (q (ReplayFast.packedGroup 6 0x1740a189e313be262451e89e302fa1edc0b3417d93c608cc346892501fa2234455414383e202440a181b882cf1a3411986d30d0a1a0c07c86691f2a304c23f40f98d0a0c2c395825f052903b61c3844f07b20f9c09287c50bda141407880ed01f1050e02e81fb0096395432e83da80971a34119804b01fb1b4c16440c18da601d40b38ead0126081c22740af8cd2153c26f8a150182141402280fd034202ba048c01d012205f44ef8143139a08540a8c3b102a108564ef86d9028741fc33583870f62050c1c383f3133a2cec4d7417d812200740be821504331b6472a834322d908560be866b042a0ec48b6852b0842356a10ac6d902fb05f410a833502c508560be81e79caa05d4320810f01e505f60be83870cd641fc3d8823503ce050e1ca8ca90a860a044738363019217e447784dd0285079e1a5916c82fb0e1c4fd83f30355024600e809113be05f40dcce55111a067e1d886d883271a340dc823282fb24941c381911cb902460f8809102fa45b472a865d111a248c38d853d11e905f636c8091803a02440f8416b8bf222042fe841309ba06241f78e510a0902461c381910097223472a401d80060174025801d13c62794048898902d62a8c4e6416b93be05ac2a18281065505ae4c4812d135e167c8b6811902d614cc4ce416b93c6067c2e1895a8123012c00e89df0cd602444e686d901de0546189899c812319ac04889af0a8600644ce916d0a7e241c62780c902d60892048c09116762672048c07d010b3084483401d8006012c02e801d13fa05f40a88091010a26520a8c4c913b1024604889bb0032038641289a88123000c501817d04660abc0c98c6907e50076025805d02a239548b6865b0122007401b81e7093a038415241e7933620bc4c040e1876200da00ec09122da39540a8804b003a03cc10a812d136a28142cf817f1fde3ce200ec003012245b42958e550cb60544025805d003a006414082e9130100760488e550cb645b40a8804b025a00744cb89810a6a167c79c834d06a6079c1828cac803b000c048916d1caa19040a8804b00ba137c0708a3d0006054402e8e550c820244025916d01c20ce434682330d4a1a8c30a863904ea1e741ce8aab055a0ad43e982a301ce0072048ce550cb619048b68151009604b410c803701220d0e079849d0549024629580ef1336356c1a183070192347c35a84b708263124048841c843345b42958e550cb6190410c80f3078f043c2e48174821f0c1c02c88750086043c21d80cb05ee086a10cc0030a560a4c3d882350696006465482810f0213e419485f7078e060c4378d3d043633a475982190d610d2e00187b10efe1e042b9832907e6126429a42818cd6239c3698def25e6312482b82f91f3e148a063c68d018e08ca11ac66b0d1a08cc3698fc882a3012c4fd8235132639548b6865b134e05443af871b0455054600180191372167c29b8911033e054211ac9fb009639548b6865b134e01f4488822b0a6e26e400cc66b0a9e137c50a88bf07ea00620d5c825134d012e02e828113c6279402581ab1a7626220d5c9df13c6395444687e70792278a025c9df13c6216434682330cf23954320888d1d561b640b484df131206ac0258483069506ae31c8989124a08d40d58295173a3ab44b9404b80061e74025428185020f4e58a89308503017414090c31caa04a432e888d07a60f241edcd3b12350f4e66a892287933e5c0c843c18f624a8c17c42818d1a0a040fd82331caa04a444686d31d5645b401b82c987a61a120fdc1fb1ca90a0672a868d03f604a444682331d561b640b4c7b10cd2064426f8aa71fc5030633484df059101764a08a1d07820f244a68941128e01740608e550cb624e40b48003126e24cc4068c9d050105a619a893b07b601be2a784df0cd6010c03782fd08b60fb4033843900662e0424340c19282252c72a865b02d231c44a3893900fa15cc1f980c082d3251c4a08e550cb624e403e868d0f96030610b916c80bb251c1e489410182395432d8939000624dc499894d00ba05a2060c3c1129a25044a583e51caa196c49c80c118e10fd654f8f9f10dd03062b980c107e732f422682d885cf135c0c482e687cb0f04335894112961a3411986d31f92395432d893905422c748b643c1878225021f0c0af0a090f264a08a1d1282251c1e489371caa197432d891512720f8449f87bd22da23dc6f38b1c87c30e7c0cf893b07b7308447b43d389be19a423c43c9928e250483f83c1962a24520c8c6690a9e00bc8a4804510de0644658828b8516086a1ddc0030bb50e8e88189f2874312bc3794371801a099c23541b18e96420203ec267036201f218cc3190082074c0d183710e110e6e1d9890883731b4c0dc43778f620dda1cbc29305b21ec418082ef009e073c6c382f91c850e460d887ca871f1ec41b387cb05b20a4c1808b6104960bbc42e8d86851f0a7c147438d86ce25ea0d8c293060e06c219dc33b035e39ba1c4c7d507110e2e0019236823f00fc95d829f002625ca00dc11f109a006a1c4c3950a92137c94785fb07b21ec49484377831628341cc436b8a92137c947860310360be2170c96313fe0b844c842618f561b6c01486690aaa137c13087310e52165c1218b570bf10d8e1ca8522833f0c14133819e86b30c8c4964335872a38ba173c34105cd0cbe3d886d30cd2) (ReplayFast.packedGroup 6 0x380c0c484d7160210646288504815b01744f180b1158e262400e89db015a27944ed808120163d840018989139a278c8b681ed18ae256c89a83530bad02c605886d8806b03ec00d80348163017400e89db013e19048058f61016207b48b640b18a8a0a4c0218307144a17645c180d0813f0174040caf713c9018607d801b24c90176001801d00ba018420d8c0713da273c2ba8a1d13d200a43a24061803a02c4001805d003a020460389ed139e250c4f7898b0db20ce472a900b013e018462b895d242e175c4064081980e020208dceff122503ee1ea86a9033502f61c2801e8103017400e89ef0db2018457b8231060e190404f82931bc22e0c05e80591bd2067404040f586020d9c6618405177903460eb81c901e9017600e805d007e301c058800313da00a41198e1f09ca03ec0688c4f133e027c621890881f700a44f389ed0ed6249a02ec01d0162301c02e40f78cfa008202ec13101f6017400e894313de262c72a916d0c82027c29584df01ee0e1c08d83950bf605bc5798389242d046e1c384df0a56262c08d8147075a10fc2fd921702de2bca07bc003003a04c407d89ef1caa027c320812d1316250c19c83bb22da1bec02e8135091a19e413d809112ba485c14e80f6826b137c29589ef1362046c2cf8043028e080417b8da70b1a365a098c15b129a04d409d805d0f622e84295813f137603844d48c4d122613fc24c8c4f027a259c5058329069a04c20adc8fb026905461808cbf14ce0f0a09ac13b00ba007472a813501c2027a0a5c543109a16340c4834107823e8209ec7b10279050e26f82d917ba221209fc5370a66244c1c889a8827b126408890148277301c001801d13ce27bc02e82930f6203ec0968e550c82027c65886b50f1616447bd8e02826b007472a916d013e0e4408d4131995602dc66d903082570384149830109fe041402788f3034a20d427b8a94820b150c29082f910362c1a080c543045d03ee00e813481c31ec41b5901b0f9503662a782d9229219f2064c7b10cfa1ca439584d7051502462a18b0b164e48ec10d408f8b22380a03ac36b1fc6162c355829100ea17cc447867c80eb137c3fa836a80df4a3401780cd1fc632fc35582911d0d017600e8230809700f417d40238a9e19a426f819102d23f8c12482430e6221bc0c18872803b007402e806f00521b940118e5501e60aa436c402380960074011806f8006007420d804b13c601744e685750e890176025801d00ba00a437289df004639548b6864101b208442958119189218dc2668043080e1752011c0290046277a02ec04b003a00fc02e89df0046395406c809103ce0caa02ed16d0a563954320805d133a14cc29f89af120e16d4064405d84c2024408c404b943a007420d804b00ba395403789d319aa03cc11986e504221b62037c06f0039017602e804b003a00fc72a864100ea03cc04780030dde2e7a048c5b518c5023e20d868d046604ac64a86e525e6133495a813d0c6e165c0ae8407045a100203ac01d0096395432d805d00520224119800309f21e04068916480bb012c00e805d1caa04a4037c003083600a411985ef19aa238c319405d803a3954094888d0dde0b1a025c01d13f61b6c861804b1caa196c4d3827d0ebe45b2025c04b1caa45b432d8537134e0984488404b8f561e5c4dc401d803a21ec00e804b1caa190406c80ef0db1012e0258091003a038407d8e5501b201bc4b9807500b901be1c3810080bb01bc047805c80eb000c06c83870d1a1bf45468075238e099c44e40fb943a0072070c01d0122012c50e8e5501b20cd400e86fb025a05d40f3817f0275024600e809100de008c50e89cd0aea1654607899d05421b62048c01d0df602440b140df92da00944aa40c1995206fc06083c50bee3c8c5268917043503066548ead020a1a1417c813f044207aa04ec8e725e60be410d85231f3e08a484e4091803a153c025866d143a02441098003003a1bec4d7859f02ea05fc89a4091803a012c336854f0df60f1a037c01d143a278a025c01d0047048c72a401d804600744ec89e50992008c1e989e4803b008c4f280e1003a008c4fe83351376012c0378488809700741c3802313ca27f4501805d126206444ca804b1bd9008e00e805d0122050c04e89df018227340a880228183278c09680c1133a45b4335852b0a6614fc4d7890708ea0d8a060c0fb02b502760a1809d043203040b14075888a01d45ac40c1803a0e1c048898f028601743108335136a030433c80df0203111426640df800604b44bc814b18762b143a981ff0201030600189fb00ba02444c78339227502760a18091003a027406087b701bd03b63948f950d05037e0cf866b0db245b42958d5b1a3e032420a82650dbe07e2060c66b00ba0e1c06f844510de03ec07680c103462134098846c81db08cc8b6852b02fa0e5465480ec82fb000c51e85e7130103ee1c3844510de19ac037854f09be06841d6821b03a20a24396817d01f62d8c95240df8cd604b48b2815b01be21c436985bf03462b240f041a38a860a0206fc00301bd056e037854f09be056c2df8ac903430e1c12a85fa82b7153c26f838703a6068c1da815b0bf50276048805d0342275c04e89d713260ec413f89b8834300740a181a1035503b61b188e701d9068603783b10dc624420bec387088a068a0a1c0030122)) (q (ReplayFast.packedGroup 6 0x25ec231912f2286236450089d502ba039c01d8191069a00420aec9ff029b04244f040118d6a1abc00881ef0cfe29341d540ff82de49140ea406393fe030c79c85b912c500d601680331292017c01a91431402236401d86b513fe27544db81b312f6252408180ef13e619044f088670d9605340ad896320fe018c496865f047e269201ac9b7140227544f089eb01ea03fc4bd89b72286236450089d513fe219c07780e7069a0d3c01a40ffa286236450089d513fe219c04cc071063a039a02fc02d006626dc50089d51292278404c89f900be03fc63389f281ff26dc8a188d9140227544ff89f90d3a33546388573017a0ca40b78867248a0d3c44d830f072603fc073819d0076058c0c88963069a0d9435a9081029a3c8c0938065043633dc6bf405f93f226dc8a18a0113aa25ec75b8e3502c6017c4514099805a00cc4db914311b228044ea89e1013206cc4bd89ff13c249144a489b7020603bc4f9869710ce0d3c3e7815d12c641fc0c9d1031259040e4ff868d261a064c369857509d21a0c22e810283672804061809b20fe258a04cc94913fe27ac040809901de03d68c989f281df31c466a8573018902664ff86a30d4a4c34433834f0f9e02644b1800300e2056c3ed4099869e0d9c01ac6fb006a210c04c4033805a00cc89780f50c8203bc07940f5805a278401989f9225e25240d9892d243627fc50089f90d3a2754025897b01ea1ba41b48f22836727844ea912f009625ec4ff89f90d3a280401290df036627cc0728bdb0b22318c16641b393fe1a7450089d5018e03d66388cd50ae60812063c1d10dd20da41138eb0809727fc5d889f8806700b44f0804b00660c0c4964033805a2784025803313d6275450080c701ea25ec0d989f3129241fc86f81cd12c5075e36487db06c2047a0e6c9ff10ce05bc922834f0f9e05760ae86cb0076047c2cd8424836719043698def013e2ca41818b470bee005c496829325e607cc0d9905681eb00b40aa40c793c227fc9868eab0606031c4964033940227544a486470c922694496854500664c344f98347134a27fc433816f248a0d3c44d807118522eb42ce80f511460d844b14033929227fc019834719aa027a0e4c0ad062a1354029415397f6188c1314125965a030c1a6831512c500ce32389ff10ce00cc4bd809f13fe219c37d834f013102b653e826d24e5026602e85950aea1a8c352875100e2067404c88a302a6177a019c6a30d4a1d44019805d00e23adc45688a30d9e047a025c02d13aa278405689eb00964c344f981c9005a27844a489ff170a33542b98bdf034a06b4496866b076201240e881cd04ca0f641f3844f024a4bb20e4c02d068d012e01689e1015a27ac4ea89ff0096027c0e48cd483a72eec30c86170fa606a41ef84ef00a204fa0e4c9d513fe15d43698eab0d1a031c0498ead03ee071c194805a838f42040e3863f1512421c82b85f70585012e01689e1015a27ac7558a01129227fc4bd8333009639bc122809b0cd641fc72c816185ba258a025c02d13fe25244bd89a513c202b44f586fb0726275435280c7125a026c0d683b9121e017c02540c7852619ac0634003800605820dfc00315e901e600180788117000c04541bd80061e720dcc0030b8906ae001874482f3000c0bc41a180060c9a038c00300e102ae00180aa833f000c0de419d800609720cdc003235d0646001920282fb000c5034177800630720bac0031cb5054e001815282df000c321416380062b0a0afc003147905760018c0482b7000c5e3413f80061d1a09dc00315c504d60018af88263000c406411f80061e3208cc0030abd040e001855c8203000c3ca40e780061e3a05ec0030f0102b650089d5129227fc4338621015a27cc3f887510d2e49141a7889b1852166c2ce88a318be09645e040ad940227544a489ff0102027c66a800313fe1a344ea85750cf228043a886210f060ca40af896306ce3bfc8408cc5063e32ec113875b03be0b5483b80d50cfa040c10d409f806a006c2fb83810179020600187510c0a25244ff886712f60ccc193838b1d6e228c3c0834f00b9017e00189ff129225ec199886700661e0402ec6a502ed00ce00183330afa1e0a016c01d00ba276c0168a2313bd00b6001805d1282278c0168029046600cc51e89888067000c02e802d0052007463f811f083604b40198c81135d00ce232802d8006017401689af010202b44f2801d13b604b457b805f22da3d84295811909be0bf4021814707e201fc25b84b10122167c27491350a321e4c05b803281230e1c1f3402d80ba02044a0832b0006141c02e89e301022b1c4c480ad0ba6279400e89db128204b457b916d06aa0eec7b08223005a0a0c40e8541013e02444ad83530886188c546409f9312278c4b991c7053e3a5c0738af2805b000c28385d3070e0e5401683d90036471a040c05d13ca0074040809f04de02b402e89e5003a276c57b900b1ec203463e5901b01b1027e05687b100ba279400e89db013e43d44ee8af70c82402c7b087cb09be014c5d68c29069a164418a8e031046293c8a2409f815a007402e89db013e402c0708f60810b052c2a18b0b0cfa024c3d880750296150c58582770192008433a4081815a017400e89db016226bc040900b1ec20e4404240c5803600d4062804c81630e1c3d8854302020e542fe85f91102) (ReplayFast.packedGroup 6 0x1de0c9801f0f6200b44a4813d052619ac83f8be9121e33a44b186b11822405411e834d1d6622f2022c9f313d6044c614808f1349009e0168017136e280400f894913c227fc433802713f244bc34e833b008a014405c892d035a39bc19e807712c6128c2bb80aa80ef27fc4f089f90d3a02e449681ad1cde0ca4433836721020c7c110829700ee3bd448780a908f622bc03381170e3902a634e8e6f067a13a419d87cf018604fc054860a81871a743a140b993fe27844fc869d0676219c0128963094615dc2bc80ab913601d641d815b028901461c38445023a1c7410d85f71e45011601689ff13c225245008017004e0aac4fc403d870e04742b04027805a26dc1c9801f129227844ff86fb0f62009c36980450b3e0144023897b25963f8c04a892d004635440d689a51cde0ca4055896300ea0a744ff81ad1cde0cf419d88671136200c5f881e905620f7401e80a7161e243a055c9a50f620d9c0759081121e231c01e8b3f05a9025636987b1052619ac5f4873105ce2132023c94913fe030c79c8963008e0d62028c6d30f6227844ff868d046a05a449681ad115225ec75686830a3a38f413a86d31c1a18fa022c01f005a25244f089ff065e01144bd833300a239bc0d281ad125a19ac83f8161009101464f089ff046a0202013c01f005a25244ff8027065a25ec022805100eb15dc24b4051805a27844a489eb004e21ac01689b7003e27844a487b113d6009c196897b008a167c4ff833b10ce04f414980ab121e21340978189068202e41e5830112c501161c380c4804f00b44f089eb0df626dc1c9801f129227fc34686a50d46009c2cf84e900ea0254055892d035a01140cf82ad12c60ca40868118808b24b40d689ff10ce0a744b183670182011402881bd0fa503063d88fe305220cfc18440ab805a26dc274801f027a1f2c04fc449121d02564ff86a30d4a1a344f588670ae61df42bc87d3012a24b40d6804500a20ab2022c3cd008a18244d240458f62153c70184df197a45240178d77031219f4022800f245102564db84e90b3e04f43e58535089501d62cf89ff10ce25ec85d8b0d0af22af436688ac804f00b44f089ff1292007c1c380c512f60ccc35186a50ba6016c4a4897b10ce04cc2bf4017872600b4500894913c227fc4338017261a27cc19d807513f244bc0728bdb1d9a1c046718591093e055c128802718c61f6c4d288010d2605e444d81ad067a39ba03ac02d1292007c4f089ff13e64c3471480750326007c01680851292219c4f089ff067600644d281d3067a02f2042c7b10a860e1c1ca8335045e05ac1b1407593e6150c4f58bc918520fc46614017803e00b4500894913c227fc43380750676005c8978ca9013e17dc04e892d035a39bc1948cc5092e02ac04285430aee15e43e788310c16025447387130c623c8c0ee40ab8a862c2c13b871d1e4502766548543018e027417c866d0a4218bc060409f93f2252415589fe810b32a42a18387072a024419a836307b20de43e284e30a0a4a9c078401780ea007c2a1802d12921ec404f832d12f6052c0428ca903461b4c00b408593c20cb44bd89ff067627ac0428963092e25ec4ff88670ae615dc2bc80ab0172243a055c7b10222220480a83c080eb007c2a1802d129227844ff868d0d3a27e43d8809f00ea32a40d186d3125a22a44bd80179d5a005c0fb92cb05f214740e38fe3076e17f203ac01f005a27fc4f0869d13f2027c35186a50d1a252405590bb010a258c3d8807513d627844ff8867037a016c19483c10172243c09e8881093619d4148844681731f3c001829d0c0a03b2055c9e113d618144ff869d13f21a8c35288670efa15e402e80ab12f602144b1829d00060b6c496813d121e04fc2ad81350172228a076c0b903421f6a055c60503420e2c45688a30b462cb204fc7b10a860e1c1ca809f0bfa0f646458522810322a4496406589d204fa00fc011083600b44ea89e113fe042401689d513fe004420d8575005206aa008c02d129227844ff80111322007c02fc35713f1007e008802d13fe2644500894913c2017c00f9143228e01940ae401f805a278450080110f6e017c00f89ff1322252404088d90262095c01d896312f61ad40554081932228044ea87b713fe252428380ec80cb18843208e59060606ec45b844312c5007e4f589ff132227544a48867003e236401a404d81f6006c2738e790642019c0a48065009a0df41c28284803f26444ea89eb13fe477c4a4815f0a0e02044bd89ff10ce4c3430a80350b22165407d801b07b2007c1df8385055a019c14e8e79229e258a02fc011005a27fc4c88a0113aa25244f0886700be23648a1803513d626dc8a188d90f6e264450089d513fe2dec09d82570d6a44f44bd80ab82be1a3498680ab10e219a407c405f80221edc01689ff132227544a4805f033a437c0b381cd90e205720b3c99113fe059c0af419d805a275400887b700be141c4c88a01129227fc076c08112f605744c889ff1d5602ac346815e81571b4c756868301da3e5412d4081815627fc14f8c3b06a2095c2538e0b1d2e069c04b88a680bf00b44ff8991140225244f089eb228e020402f815da61a057a02fc949132228044ff8867006a16442ca801b1dce0f6201ac0ab00e24724019c0ff114500460168a01006623648a1805f006a44bc09480f300c6)))) (q (q (ReplayFast.packedGroup 6 0x269400c80ad2026011409c806d13e5014e33780730a8a014c54d852109aa017a019c315024a0e32004c949000a243c176899105e224b44ea886713fe003403e89a5006625ec1b380ad00120c541c083d7202a0f541f340338c8e01c41c5803280fb01cc2a2852104da0992018c2d71bb2302425b80311f161072018cdd9181212dc8a38265006238c4041892c8063033c77f803112f501ce2028409197e0c52036c67d08de217c1a0800880bf035c20e405d80ba017c4a0893f1286232c47b405f80ba001406e914705ea241c48989051212017c6ad83b280bf001414d800d0cde017c1b381c880bf0bd441c8911043a2f2c03880339d6e00ca02ec00501ba003416b86bc80934c344bd85751859011606b837b059d00e626f8106803327fc2ba918c80130d9c77f81b0800b007c016894913c20014004808912f600643778991038600643d5870f0f2e429a00cc7ab21e647642a18ced161608ec1b9838301090026002802d13c225244ff801f2286437c500914700322644004897b06a23b5c13a81c30a862c2c4378ca90436076c843839f0cd634ac624804101aa082429192a50ba1006600290df003e451c8a1839f005a28044f087b1063200e40244005805a2524002801f005238a4147841b0f9a01e2002c0050df6000c320802d1402007c4a489e113fe00644c891df00fa25ec02e8045125a197c4d2815d09be153c50a86d31cb23de496580fd03b2233c7f1884d015e140c08a405d93fe28044c8896300e60572022c02d13fe252400c81cd1321006600f802d13c227fc3d88039046a41fc4b1801912f6025409e8081008a243c4db8497017615cc28983f30a690066016907f12c6007c3d8806d003226da01cc7b1125a008c32f89a48037361c0134005805a27ac0018a01129200144b1801b132244f42218623023d006e0168a01000627ac002896302a625ec00f89e10c8e2694324892d0f620b643e586b5003627cc01d8bad0b220d3492f882280371f2c34689ff01b215cc24b4005803e00b400189e113d6191c4d2854f0c9224b43208a01129227fc002897b002e477c10189ff23be26444a48a01125a153c002897b13d6219c047801b136e167c05280a900fe057a00bc54f071d001626f86fb13fe0ccc03e89910f620b643e583010d6a00ec08f8591069a092c2fc4003805a25244f089ff002e264402f8017005a27fc8ef8991140225244f088670006188402e8963227a0b8414e8443007224b473e866b0352025c039930d1c52185c16583d1000901ce0f2844280bb000c01689ff13c2252450080171322477c37d807d12f6007c004805d125a06b40af868d261a1b4c34192cb01fa38f43e28fe3134a18fc0dd80730a0a154460c890e80e7029c5f2405d805a005c4ff89491322073400140098a8632a40398b0b229e002410d8b810619000e0168017132228044a489e113fe219c4f58605000626dc02e8963227a0a7431284eb07fe02fa02ec02d1402005c43389ff13c225244c891df0df601f40498003136e27ac4bd801f0036167c0af805b0af20172052c9ff0ae6016a03fc4df00361a34055807f06f618d4315850507d20fb42008e9902420292055c66f09be1a34819867d043602ac097805d80ba093a058c0b106f6032c0c0906f09ce05940fb87150bf502c633e80f704361a0c05587c50f7502ae96584ca8153137c3378043028e0bdc6d38d96813f26dc00d84e91402167c4f580ab015215442a7809e81573f8c41b86ab04421ad434240a9936e006c274859f13d627fc054890f0892137c7368603026e05047b58320815302a405880f7015502c61bd80cb030241bc2fe816509cd02ae33e821b09ae180c2fc81870966217a054c4df05fa380c25b814680370e1c00d4093805a488a00dc445003604741054003805a27ac4ff89e11292280400b899123be1bec03e897b003e150c0018b0b02be1a34986867d012648fc13b408f8a862c2c33e80f705f242ac10d852109622a42001c991140227fc4338963227a0b8414e80030886189473e81c1035e49c405b808f09de201413c8ed6811f150c1b140858ff6063203ec29f06a22cb476b811f1cfa0eec4648253035a06bc3bc406d805a252475e890f003e01f40364049803e00b44a489e113fe01244bd8081125a0e8c2a18ca90bee052c0608ead05f20212040cca90bee150c83f813d010202142918fe311de39e2040c66b05260be40478b5a809300b44a489e113fe020400cc02d003e150c335907f0032258c6e48263016e06ec291804905f234cc5b292a4811f13741f14085968a17f42fc81890306137410d90151649013e2a1829309fe0c040208521009e0be42d9836f1c3605440db4077837604aa022c02d003e01144db838712920a4c335907f07e6258c036897b088a21bc69e8ce90e621ac426b823d0bee3acc10d406d853a19ac149835b057e0b0474581bb016e243c024855102223bc44e19030808f11140e781cb043648b40368126808b0214058402785260c0465f8c7d009e0b4c1e182ef01b63fda00bc393005a28044a489e113fe005c4db8027261a27cc19d804513f203945ed81630e02169c0ba87db10022d740bc4045805a252400f89e113fe27cc022859f10761ad43f8804700ee25ea022c01f0f6200b44a489e113fe27cc9868387008a05544bd844510de) (q (ReplayFast.packedGroup 6 0x35f200ac59709350026002894713d2006c0028947002e00b4006800917f244740098b6e8013001400b802d001a251c17a890d003226d429989a300b2062c29585cf0d1e21d402189e913be04b44fe800903fa44a4007c4e90b3e02dc28c81b907e20e94007801524c9002600289fd002e251c01682f5121a062c006852b003226d429989a30b9e029c02c868f00861d7416f82d7004e0d9c0178591045a40545298008805f00b400683670a5600144a382f5121a005c00c89b50a66268c347812d00530e1c0be803b023a1ad40c74027800a27f44d189e913be18144a38017025a4a7c046829f07fe2f2c011802703520aca013c38703c627a428a81c507e242b4007811d05a2019a011c5a706be2cb200bc005002e008c4f6822b004d008e00b8023016a00a2011c017005e01ac011802f00d6005c002802905ea24240188ca308a900c61b98017000a0c540da852b1ab601cc84c8bd6805300bc014806a805f005c002802f1286085c8e7402385320a6c011402f800a2adc00b802905ea4a72014c029002e288c14c4029802e00144e987dd1219006e235892a802f006c00b83308047001449540178036005c035846b08be1b6200bc01b025a001404d801708d6250c4a389351dfe143200bc017000a2adc00d8b9b144610b200dc01b001a00b200dc01b211a008a013ca4313f5008e01b80051af9006e0028ab719d6282486880370a721c0c53440179dfe1b62004c20d24c90016002800d0012188400b801b004625244c881591c620bb435a86db10de1b7c49688b7121e28041cc870922860dec1ba4023800a006c00682690011006e00b8009000a003419180010036008623e81f51291006e002800d0012005c19187b105ae062c50680230aa204446a8810b08d202cc437821b00ce135c1488e4f0c0601541de401780121884002800d002e0374043899102b2252417582ed0db621bc49688b7121e28043848d2b069a450c46c8f38802f0014006801713fe25244ea801b083600a400980488037005c50080050012003483f800112920bc448789d513fe0adc16b89e1034e0ee40d681b312f63bfc1359013205a26dc36e81d924ea040c20880ef0c6e27cc3208bde802f0014004800d20fe11ac49f829b05c6065449c4009800a0034004841b005200fc00b87ab003605b410f8991051e27cc176860d121e33b487980788037005c0048005046e003200bc005001a002401480130836005c06e808723be40344ea4017800a003400487ad05ae0eba004c021005e25240028031121e0bb44c882f1125a00244db89eb1402451c4f08605002e269429a811313c226dc1fd86470f6200140068c7515d60e1c0dd811d004d005e4a48005121e0bb44c887b105e224b414989b7001a034416c854f0cde005c4f9821d053e006c42e838709d23b8a00dc00505ae1ec4006829305de006a018c02f129200140188e31125a00244db8a01004200344f08039134a044c01789eb001226dc002800d004225240188e31125a00e44d283fb13c2191c2a889ff23be26445009147056e00cc4bd809f014a3bdc05840338aa20d4412b8abd0b22169c2d28387012214543e2837d032e0f82018c021031600c4004802f136e28048a38005001a0b5c4f08551006626946a88675022611a408580c901662132019c7b1019a4a34022834d0b221fc4080402f805e0024019893b11ee14dc7e2402f800a00bc6da8033001224ec010800d1f6205c401cc551007219bc17b858d015100be019894112860014010894b001224ec006888b127200bc02285731ecd01163d8806e806700840049147000a0bd4235816d00622424489800505ea11ac0b6803112021ec4483864500660c442c8859f070e380a019c311159600ea018c7b1052600140068c4f0932062c65f84d70aa20e9c3018055221900860049147006628044ea89b711b200844878949000a27ac00689e105da264443389ff01320112010c0e3001200cc46c89b713aa27ac500894910ce27fc8a38005001a27843028031134a191c1fd817314721ad401a804f1c622644496843704ae25ec0108005001a039c0c8834d0099013e4ea8005001a0adc1c982ff03c6026c4bd884300c100d607f880a8063278446c89b713aa28044a4886713fe00c401a8990806327844ea8a01129227fc002800d0062026c022c97b01ea1814030857509d2016c153813e80670024019894306fe2502019c00508d60bd4004803701ba00340198031073500ce01b80a0806319bc2ec4009a28e001400680090062252450080d31292001416b800d06ee243c178892d0f6227ac4f08053134a191c01989f317922f041f881bb009d00ce002800d05ae0ddc4a4890f05e224b402989a513d6278432380448063002400280310066250c00282d7001a0ddc14d894100a606145e140538a86137c07087cb00e60e5c4428495048e1ac2019c005001200c400687b1050e0b5c1bb82f51222242414d9147120e18143228bc3006623fc02982b908620d12029c00505ae0034018837705360bd448489070c8a01163d8829305de19f408283f100ee2baa019c54305261ec48a380e105b21f2c59381430df209c424a80a2806308e40064019801a11ac27f816c801301744ea89eb14022524002800d228e0b5c4f08031121e0bc4176892d132200242ca803300a6) (ReplayFast.packedGroup 5 0x1f243f7802b027e33cc0a7850901d1003e0008009800a44ba000c009002e1bbc00480050002252c4fd800f05ae00341b8801b134e19cc4dc4001800a002400e800f000225344fe89bb06e219cc4d44001801e003400e802f127600c400289470002198c0198941002e0a6c0c58005128e2104004800d05ae00dc49a8ae9202609ac19281d9202a49d41f6846117c100de004801705ae003401b869d02c62af400282e5017a15dc18d4037870e0aec1d684d3109100c649d80051f8200c4019cb3d127100c61338008805f003c006801d002e0024096837108d600940178031007a167c2dc8f38806300140798b3d000a447427c402f800a002401782b701be2ec44d7402f81e626d459e89a2805305ec49d401d801e0b5c006801b8012005c00ccca90589005e0048017001a007200bc009002e01ac1b98019170e11aa00cc009002e09cc36c4017800a006c4a38019001a0b5c00b80370012434432086630751006e00c800d001211ac00b803721a2190464f40198db2005e09680170136003c006846b23420a6a00bc0050012003c0068d2b2092356c03d400f803a0026002800913f627b44a5800f08a6244200ac54900e61482007c005001227ec4a5800f08d60932007c009001e26e41838017031600b400680190f5e2dd4583828d002900664f689e3000a27ec325812d140606fc868850b15dd003e00b8005001227ec4f684ff001a288a004c017000a00b416b800d0032250c23582f51212062c00489ef0f5e2fe41b98b75002622e4583828d0b2e32d41d083488013006400b802d001a250c23582f5121213fc4d882d7001204b40028a0913b600bc00d800f0ce6267a007c55109fe26c40c5800510ea010c2e780590d1e003a00dc36709fe0adc1c9838700360e1c222830f0d3a26c44f8870102c600a40cd81750b4e0d92017c0090032276c4a18bb112e9006600c800b000a238200cc009005a003400b82f5005e00640188033002626ec27489e50c96181434e808a80272fe40094033804e046a018c0090c9600b4235802f003200c435d80051076201a018c02d001a0d9c00b80ad062a16cc20786648033005c004802d001a0064235885112fe2ec44f24019805a002400b83cf0f120bd4179800d056e00144838019006100be00b802d001a00bc235836705ae0e1c0198047202500ce1c3801b9e7e006a017c41b001200bc4bf8bb10de900be20d802d05e6002400682b7000a00bc018c6bb0c9604b489f843521a205dc1ae802302c6142c316862703320712017c46b001a005c0028395188a06d4295822f00e623cc048402786da398200dc445023a086a004c0050012))) (q (q (ReplayFast.packedGroup 4 0x24b4012806312f50046000800f136e450c50089ff000a2784001800d000e275416b89490726038c008846316f61ad4009867721a618dc1b38ae904d62194208927480270adc43389ff03c600d417f40118002003c8a189e100060034003800505ae27e44a489ff057a24b4869833720262ba413589f303b201a493a400f800228044ff800513f2278434e800713aa000c006800f134a03cc2638011004224b42b383168023001c0028003001a00041dc8d2b1dfe434a007c003001a00048248de7004224b2003c00113aa27fc007841b000a0532001c003000e1bbc00f40078006004487991d9000e007a008c00113d6000c20d800513f2252400f89e114121814008897b0026009c4b189b7053a0192008c60508360a7c03c85b5107a150c290924b13e5000e001914721be001400089f9129227fc4f0869d002225ec012892d02521cda008c04b13c1000e0078011000a0004500800301e6005c00d80e5107600ec10789b68037005c00089ff000a27e4001812300222804007894901e6099c4b189e1176225ec34e809d136e128c2bc857710ce27fc03a816f1135005e00089ff000a27e4001812300222804007894901e6099c4b185d313c21904087890f176225ec14e86571aa60e4c19a8051136e27cc0728e290176058c01d815b03ae) (ReplayFast.packedGroup 3 0x9ac8098ae9202a076493a83eb08c230aa009c001000a27e400889b7228628040078003001a0adc1c981e3004a0bfc4bd880902c638d401187da8023000c006800f000e0b5c00c400f800227ac0038003001a0b5c00289f9225e0dcc5fc89f3001e00844968b8b002226943388041107e12944db81cf0b6a150c58590aa8023000c0068001000a44bc0078021125a001c5fc89f313f227ac504801121e6295c0dd8f40802316d400a400f800227fc001800d000e001489789f913d62fe44f986b70f5e0dcc4f0869d1412339463e40078002275400289f913fe278438f8001000600340038a01001e450c46c80110042)) (q (ReplayFast.packedGroup 2 0x27e44ff80011322002c007c35713c1000e00480010006002a004c009000a2384003c001000705b40164001800a0004001800d000e003c0088b89125a09040104011800200140078003001a27e44a489ff13c20044010892d004a0aaa008c01122860014001800d001e001c16b800101c6062c00990d3064a) (ReplayFast.packedGroup 1 0xa000c4fc89ff0002264400789488007000c0028001000e251c016800d1b6a015c0bf8d2b0051000e0048003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2312411 : (runProg 6 (evenMask 217) (s2312411,get4 s2312411 0) p2312411).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1719 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  intro h64 h106 h122 h181
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u181 := posOk (f:=f) (i:=181) ((endpointIff z 52 (by decide)).mpr h181)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have u205 := (R u181 Z3801 181)
  have u207 := (R u181 Z3803 181)
  have u210 := (R u181 Z3805 181)
  have u211 := (R u181 Z3806 181)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3877 u212 212)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3882 u208 208)
  have u5 := Z3893
  have u69 := Z3894
  have u140 := (R Z3432 u206 206)
  have u145 := (R Z3481 u209 209)
  have u148 := (R Z3508 u206 206)
  have u154 := (R Z3563 u206 206)
  have u155 := (R Z3574 u208 208)
  have u157 := (R Z3594 u212 212)
  have u160 := (R Z3614 u206 206)
  have u161 := (R Z3625 u209 209)
  have u164 := (R Z3652 u206 206)
  have u171 := (R Z3718 u208 208)
  have u173 := (R Z3738 u212 212)
  have u176 := (R Z3758 u206 206)
  have u178 := (R Z3775 u206 206)
  have u179 := (R Z3786 u208 208)
  have u184 := (R Z3826 u206 206)
  have good : Claims4 f s2312411 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z993,(R Z4166 u124 124),Z993,Z993⟩,Z1768,Z2486⟩,⟨⟨(R u71 Z313 71),Z3950,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1190,(R u6 Z1921 6),Z2742⟩,⟨⟨Z574,Z4022,Z574,Z574⟩,Z1406,(R u122 (R u106 Z2162 106) 122),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z772,Z4090,Z772,Z772⟩,Z1576,(R u106 Z2356 106),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3756,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1039,Z1801,Z2594⟩,⟨⟨(R u65 Z399 65),Z3970,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u57 Z1225 57),(R u7 Z1968 7),Z2768⟩,⟨⟨Z618,Z4039,Z618,Z618⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2217 u105 105) u123 123),Z2901⟩,⟨⟨(R u65 Z830 65),Z4108,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1616,Z2396,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨Z164,(R Z3907 u90 90),Z164,Z164⟩,(R u70 Z1097 70),Z1833,Z2647⟩,⟨⟨Z495,Z3987,Z495,Z495⟩,(R Z1345 u155 155),Z2016,Z2814⟩,⟨⟨(R u70 Z673 70),(R (R Z4056 u90 90) u114 114),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1510,(R Z2245 u42 42),(R u57 Z2925 57)⟩,⟨⟨Z913,Z4134,Z913,Z913⟩,Z1634,Z2421,Z3320⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3929,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),Z1879,Z2664⟩,⟨⟨Z526,Z4005,Z526,Z526⟩,Z1380,Z2059,Z2840⟩,⟨⟨(R u71 Z723 71),Z4073,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1552,Z2304,(R (R (R Z3074 u58 58) u64 64) u188 188)⟩,⟨⟨Z950,(R (R Z4150 u114 114) u124 124),Z950,Z950⟩,Z1705,(R (R Z2460 u64 64) u176 176),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3581,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1000,Z1777,(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3955,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1196,(R u70 Z1940 70),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z578,Z4026,Z578,Z578⟩,(R (R Z1423 u90 90) u124 124),Z2171,Z2887⟩,⟨⟨Z781,(R Z4095 u114 114),Z781,Z781⟩,Z1582,(R u106 Z2362 106),Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3823,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1048,Z1811,(R Z2616 u179 179)⟩,⟨⟨Z424,(R Z3974 u124 124),Z424,Z424⟩,Z1271,(R u71 Z1988 71),Z2782⟩,⟨⟨(R Z627 u69 69),Z4043,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1481,(R (R Z2222 u105 105) u123 123),Z2906⟩,⟨⟨Z854,Z4112,Z854,Z854⟩,Z1620,Z2404,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨Z190,Z3912,Z190,Z190⟩,(R u70 Z1103 70),Z1839,Z2651⟩,⟨⟨Z504,Z3991,Z504,Z504⟩,Z1354,Z2033,Z2820⟩,⟨⟨(R u70 Z679 70),(R (R Z4060 u90 90) u124 124),(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1532 u90 90) u126 126),Z2254,(R u57 Z3000 57)⟩,⟨⟨Z925,(R Z4138 u126 126),Z925,Z925⟩,Z1638,Z2427,Z3351⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z3934 u124 124),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1150 71),Z1884,Z2679⟩,⟨⟨(R Z552 u140 140),(R Z4009 u124 124),(R Z552 u140 140),(R Z552 u140 140)⟩,Z1385,(R u57 Z2076 57),Z2845⟩,⟨⟨(R u71 Z730 71),Z4077,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1562,(R (R Z2323 u105 105) u125 125),(R u57 Z3106 57)⟩,⟨⟨(R Z975 u148 148),Z4154,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u106 Z1721 106),Z2467,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1004,Z1784,(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3962,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1204,(R u70 Z1947 70),Z2755⟩,⟨⟨Z596,(R Z4030 u126 126),Z596,Z596⟩,(R Z1450 u157 157),(R Z2191 u171 171),Z2891⟩,⟨⟨Z789,(R Z4099 u124 124),Z789,Z789⟩,Z1586,Z2382,(R (R Z3235 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1055 u69 69),(R Z1823 u164 164),Z2627⟩,⟨⟨(R u106 Z454 106),Z3979,(R u106 Z454 106),(R u106 Z454 106)⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1997 71),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u6 Z647 6),Z4047,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1487,Z2230,Z2910⟩,⟨⟨Z868,Z4126,Z868,Z868⟩,Z1624,Z2412,Z3310⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3920,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1118 7),Z1846,Z2655⟩,⟨⟨Z512,Z3997,Z512,Z512⟩,(R (R Z1372 u89 89) u123 123),Z2040,Z2829⟩,⟨⟨(R u7 Z694 7),Z4064,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1538,(R u106 Z2262 106),(R u57 Z3010 57)⟩,⟨⟨Z931,Z4142,Z931,Z931⟩,(R u1 Z1649 1),Z2434,Z3373⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3942,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1156 71),Z1892,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨Z556,Z4013,Z556,Z556⟩,Z1389,(R u57 Z2083 57),Z2850⟩,⟨⟨Z751,Z4082,Z751,Z751⟩,Z1566,(R (R Z2328 u105 105) u125 125),(R u57 Z3116 57)⟩,⟨⟨Z982,Z4158,Z982,Z982⟩,Z1746,Z2475,Z3470⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3690,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1032,Z1795,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u1 Z376 1),(R Z3966 u114 114),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1213,Z1952,Z2761⟩,⟨⟨Z610,Z4034,Z610,Z610⟩,Z1457,(R Z2196 u171 171),Z2896⟩,⟨⟨(R u1 Z808 1),Z4104,(R u1 Z808 1),(R u1 Z808 1)⟩,(R (R Z1610 u64 64) u160 160),Z2388,Z3246⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3903,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1089 70),Z1829,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z480,(R Z3983 u90 90),Z480,Z480⟩,Z1327,(R u71 Z2003 71),Z2808⟩,⟨⟨(R u70 Z664 70),(R Z4051 u90 90),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1494,Z2240,(R u57 Z2921 57)⟩,⟨⟨(R (R Z897 u90 90) u114 114),(R Z4130 u126 126),(R (R Z897 u90 90) u114 114),(R (R Z897 u90 90) u114 114)⟩,Z1628,Z2416,(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3925 u114 114),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1127 7),Z1850,Z2660⟩,⟨⟨Z521,(R Z4001 u114 114),Z521,Z521⟩,Z1376,Z2048,Z2836⟩,⟨⟨(R u71 Z714 71),Z4069,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1546,Z2276,(R u57 Z3014 57)⟩,⟨⟨Z939,Z4146,Z939,Z939⟩,(R u65 Z1679 65),Z2440,Z3380⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3946,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1184,(R Z1902 u69 69),Z2700⟩,⟨⟨Z562,Z4017,Z562,Z562⟩,Z1393,(R u122 (R u106 Z2157 106) 122),Z2858⟩,⟨⟨Z763,Z4086,Z763,Z763⟩,Z1571,Z2339,(R u57 Z3123 57)⟩,⟨⟨Z986,(R Z4162 u124 124),Z986,Z986⟩,Z1752,Z2482,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3546,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z995,(R Z4167 u126 126),Z995,Z995⟩,Z1773,Z2487⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3952,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1191,(R u6 Z1925 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z575,Z4023,Z575,Z575⟩,Z1407,(R u122 (R u106 Z2163 106) 122),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z775,Z4092,Z775,Z775⟩,Z1578,Z2357,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3757,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1041,Z1802,Z2601⟩,⟨⟨(R u65 Z405 65),Z3971,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1226 57),(R u7 Z1976 7),Z2770⟩,⟨⟨Z619,Z4040,Z619,Z619⟩,(R Z1478 u125 125),(R (R Z2219 u105 105) u123 123),Z2902⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4109,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1617,Z2398,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨Z187,(R Z3908 u90 90),Z187,Z187⟩,(R u70 Z1099 70),Z1835,Z2648⟩,⟨⟨Z496,Z3988,Z496,Z496⟩,(R Z1346 u155 155),Z2022,Z2815⟩,⟨⟨(R u70 Z674 70),(R Z4057 u90 90),(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1529 u90 90) u126 126),(R u106 Z2250 106),(R u57 Z2927 57)⟩,⟨⟨Z916,Z4135,Z916,Z916⟩,Z1635,Z2422,Z3321⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3930,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),Z1880,Z2665⟩,⟨⟨Z527,Z4006,Z527,Z527⟩,Z1381,Z2060,Z2841⟩,⟨⟨(R u71 Z726 71),(R Z4074 u124 124),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1553,Z2306,(R (R (R Z3075 u58 58) u64 64) u188 188)⟩,⟨⟨Z951,(R (R Z4151 u114 114) u126 126),Z951,Z951⟩,(R Z1718 u42 42),(R (R Z2461 u64 64) u176 176),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3582,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1001,Z1778,(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3956,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1198,(R u70 Z1941 70),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z579,Z4027,Z579,Z579⟩,(R (R Z1424 u90 90) u124 124),Z2175,Z2888⟩,⟨⟨Z784,Z4096,Z784,Z784⟩,Z1583,(R u106 Z2366 106),(R (R Z3232 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1051 u69 69),Z1813,(R Z2618 u179 179)⟩,⟨⟨Z433,(R Z3976 u126 126),Z433,Z433⟩,Z1280,(R u71 Z1991 71),Z2783⟩,⟨⟨(R Z628 u69 69),Z4044,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1482,Z2223,Z2907⟩,⟨⟨Z856,Z4123,Z856,Z856⟩,Z1621,Z2409,Z3298⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3914,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1105,Z1841,Z2652⟩,⟨⟨Z506,Z3992,Z506,Z506⟩,Z1365,Z2034,Z2821⟩,⟨⟨Z682,(R (R Z4061 u90 90) u126 126),Z682,Z682⟩,(R (R Z1533 u90 90) u126 126),Z2256,(R u57 Z3001 57)⟩,⟨⟨Z926,Z4139,Z926,Z926⟩,Z1639,Z2430,Z3352⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3936 u126 126),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1152 71),Z1886,Z2680⟩,⟨⟨(R Z553 u140 140),(R Z4010 u124 124),(R Z553 u140 140),(R Z553 u140 140)⟩,Z1386,(R u57 Z2078 57),Z2846⟩,⟨⟨(R u71 Z732 71),Z4078,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1563,(R Z2324 u105 105),(R u57 Z3110 57)⟩,⟨⟨(R Z977 u148 148),(R Z4155 u124 124),(R Z977 u148 148),(R Z977 u148 148)⟩,(R u106 Z1724 106),Z2469,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3641,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1027 u5 5),Z1786,Z2511⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3963,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1207,(R u70 Z1949 70),Z2756⟩,⟨⟨Z599,Z4031,Z599,Z599⟩,(R Z1451 u157 157),(R Z2193 u171 171),Z2892⟩,⟨⟨Z790,(R Z4100 u126 126),Z790,Z790⟩,Z1587,Z2383,(R (R Z3236 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1056 u69 69),(R Z1824 u164 164),Z2630⟩,⟨⟨(R u106 Z460 106),Z3980,(R u106 Z460 106),(R u106 Z460 106)⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z1999 71),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u6 Z651 6),(R Z4048 u90 90),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1488,Z2231,Z2911⟩,⟨⟨Z872,Z4127,Z872,Z872⟩,Z1625,Z2413,(R (R Z3311 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3922,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1120 7),Z1847,Z2656⟩,⟨⟨Z513,Z3998,Z513,Z513⟩,(R Z1373 u123 123),Z2042,Z2833⟩,⟨⟨(R u7 Z695 7),Z4065,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1541,(R u106 Z2264 106),(R u57 Z3011 57)⟩,⟨⟨Z933,Z4143,Z933,Z933⟩,(R Z1661 u161 161),Z2435,Z3375⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3943,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1158,Z1895,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨Z558,Z4014,Z558,Z558⟩,Z1390,(R u106 Z2154 106),Z2855⟩,⟨⟨Z758,(R Z4083 u114 114),Z758,Z758⟩,Z1567,Z2329,(R u57 Z3117 57)⟩,⟨⟨Z983,(R Z4159 u124 124),Z983,Z983⟩,Z1748,Z2476,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3696,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1034,Z1798,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u1 Z377 1),Z3967,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1214,Z1958,Z2762⟩,⟨⟨Z612,Z4035,Z612,Z612⟩,Z1462,Z2203,Z2897⟩,⟨⟨(R Z814 u145 145),Z4105,(R Z814 u145 145),(R Z814 u145 145)⟩,(R (R Z1612 u64 64) u160 160),Z2390,Z3247⟩⟩,⟨⟨⟨Z141,Z3904,Z141,Z141⟩,(R u70 Z1091 70),Z1830,(R Z2643 u113 113)⟩,⟨⟨Z484,(R Z3984 u90 90),Z484,Z484⟩,Z1328,(R u71 Z2004 71),Z2811⟩,⟨⟨(R u70 Z667 70),(R Z4053 u90 90),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1499,Z2241,(R u57 Z2922 57)⟩,⟨⟨Z898,Z4131,Z898,Z898⟩,Z1629,Z2418,Z3317⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3926 u114 114),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1129 7),Z1851,Z2661⟩,⟨⟨Z522,(R Z4002 u114 114),Z522,Z522⟩,Z1377,Z2049,Z2837⟩,⟨⟨(R u71 Z717 71),(R Z4070 u114 114),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1547,Z2277,(R u57 Z3015 57)⟩,⟨⟨Z942,(R Z4147 u114 114),Z942,Z942⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2456 u64 64) u176 176),Z3382⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3947 u90 90),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1186,Z1905,Z2729⟩,⟨⟨Z564,Z4018,Z564,Z564⟩,Z1394,(R u122 (R u106 Z2159 106) 122),Z2859⟩,⟨⟨Z766,(R Z4087 u124 124),Z766,Z766⟩,Z1572,Z2343,(R u57 Z3124 57)⟩,⟨⟨Z987,(R Z4163 u126 126),Z987,Z987⟩,Z1754,Z2483,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3547,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z998,Z1774,(R u57 Z2490 57)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3953,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1193,(R u70 Z1935 70),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z576,Z4024,Z576,Z576⟩,Z1409,(R u106 (R Z2165 u105 105) 106),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z777,Z4093,Z777,Z777⟩,Z1579,Z2359,(R (R Z3183 u58 58) u190 190)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3773,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1043,Z1804,Z2607⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3972,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u57 Z1229 57),(R u7 Z1977 7),Z2771⟩,⟨⟨Z622,(R Z4041 u114 114),Z622,Z622⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2220 u105 105) u123 123),Z2903⟩,⟨⟨Z845,(R Z4110 u124 124),Z845,Z845⟩,Z1618,Z2399,(R Z3261 u125 125)⟩⟩,⟨⟨⟨Z188,Z3909,Z188,Z188⟩,(R u70 Z1100 70),Z1837,Z2649⟩,⟨⟨Z501,Z3989,Z501,Z501⟩,(R Z1348 u155 155),Z2023,Z2817⟩,⟨⟨(R u70 Z676 70),(R Z4058 u90 90),(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1530 u90 90) u126 126),(R u106 Z2251 106),(R u57 Z2928 57)⟩,⟨⟨Z919,Z4136,Z919,Z919⟩,Z1636,Z2424,Z3325⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3932,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),Z1881,Z2666⟩,⟨⟨Z532,Z4007,Z532,Z532⟩,Z1382,Z2061,Z2843⟩,⟨⟨(R u71 Z727 71),(R Z4075 u126 126),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1555,Z2311,(R (R Z3076 u58 58) u188 188)⟩,⟨⟨(R Z972 u148 148),(R Z4152 u114 114),(R Z972 u148 148),(R Z972 u148 148)⟩,(R Z1719 u42 42),Z2464,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3610,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1002,Z1780,(R u57 Z2499 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3959,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1200,(R u70 Z1944 70),Z2753⟩,⟨⟨Z580,Z4028,Z580,Z580⟩,(R (R Z1427 u90 90) u124 124),Z2177,Z2889⟩,⟨⟨Z786,Z4097,Z786,Z786⟩,Z1584,(R u106 Z2368 106),(R (R Z3233 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3825,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1053 u69 69),(R Z1820 u164 164),(R Z2619 u179 179)⟩,⟨⟨(R Z443 u42 42),Z3977,(R Z443 u42 42),(R Z443 u42 42)⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1993 71),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R Z632 u69 69),(R Z4045 u124 124),(R Z632 u69 69),(R Z632 u69 69)⟩,Z1485,Z2228,Z2908⟩,⟨⟨Z860,Z4124,Z860,Z860⟩,Z1622,Z2410,Z3299⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3916,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1110,Z1842,Z2653⟩,⟨⟨Z507,Z3995,Z507,Z507⟩,(R (R Z1370 u89 89) u123 123),Z2035,Z2823⟩,⟨⟨Z686,(R Z4062 u90 90),Z686,Z686⟩,Z1534,Z2258,(R u57 Z3002 57)⟩,⟨⟨Z928,(R Z4140 u114 114),Z928,Z928⟩,Z1640,Z2432,Z3353⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3937,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1153 71),Z1889,Z2683⟩,⟨⟨Z554,(R Z4011 u126 126),Z554,Z554⟩,Z1387,(R u57 Z2080 57),Z2847⟩,⟨⟨Z735,Z4080,Z735,Z735⟩,Z1564,(R (R Z2325 u105 105) u125 125),(R u57 Z3111 57)⟩,⟨⟨Z979,(R Z4156 u126 126),Z979,Z979⟩,(R u106 Z1730 106),Z2470,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3651,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1028 u5 5),Z1789,Z2554⟩,⟨⟨Z368,Z3964,Z368,Z368⟩,Z1210,(R u70 Z1950 70),Z2758⟩,⟨⟨Z607,(R Z4032 u90 90),Z607,Z607⟩,(R Z1453 u157 157),(R Z2194 u171 171),Z2893⟩,⟨⟨Z791,Z4101,Z791,Z791⟩,Z1593,Z2385,(R Z3237 u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3898,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1057,Z1826,Z2639⟩,⟨⟨(R Z468 u90 90),Z3981,(R Z468 u90 90),(R Z468 u90 90)⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2000 71),Z2806⟩,⟨⟨(R u6 Z653 6),(R Z4049 u90 90),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1490,Z2232,(R u57 Z2919 57)⟩,⟨⟨(R (R Z895 u90 90) u114 114),Z4128,(R (R Z895 u90 90) u114 114),(R (R Z895 u90 90) u114 114)⟩,Z1626,Z2414,(R (R Z3312 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3923,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1124 7),Z1848,Z2658⟩,⟨⟨Z516,Z3999,Z516,Z516⟩,(R (R Z1374 u89 89) u123 123),Z2043,Z2834⟩,⟨⟨(R u7 Z704 7),Z4067,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1543,Z2267,(R u57 Z3012 57)⟩,⟨⟨Z935,(R Z4144 u124 124),Z935,Z935⟩,(R u65 Z1670 65),Z2436,Z3376⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3944,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1163,(R Z1900 u69 69),(R (R Z2697 u114 114) u124 124)⟩,⟨⟨Z559,Z4015,Z559,Z559⟩,Z1391,(R u122 (R u106 Z2155 106) 122),Z2856⟩,⟨⟨Z760,Z4084,Z760,Z760⟩,Z1569,Z2332,(R u57 Z3118 57)⟩,⟨⟨Z984,(R Z4160 u126 126),Z984,Z984⟩,Z1749,Z2479,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3725,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1035,Z1799,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u1 Z383 1),Z3968,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1220 57),(R u7 Z1965 7),Z2764⟩,⟨⟨Z613,Z4036,Z613,Z613⟩,Z1468,Z2205,Z2899⟩,⟨⟨(R u65 Z821 65),(R Z4106 u114 114),(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1613 u64 64) u160 160),Z2392,Z3257⟩⟩,⟨⟨⟨Z161,Z3905,Z161,Z161⟩,(R u70 Z1093 70),Z1831,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z490,Z3985,Z490,Z490⟩,Z1330,Z2005,Z2812⟩,⟨⟨(R u70 Z668 70),(R Z4054 u90 90),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1500,Z2242,(R u57 Z2923 57)⟩,⟨⟨Z905,Z4132,Z905,Z905⟩,Z1632,Z2419,Z3318⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3927,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1130 7),Z1852,Z2662⟩,⟨⟨Z524,Z4003,Z524,Z524⟩,Z1378,Z2051,Z2838⟩,⟨⟨(R u71 Z720 71),Z4071,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1549,(R Z2297 u173 173),Z3072⟩,⟨⟨Z945,(R Z4148 u114 114),Z945,Z945⟩,Z1693,(R (R Z2458 u64 64) u176 176),Z3384⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3948 u90 90),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1187,(R u6 Z1918 6),Z2730⟩,⟨⟨Z567,Z4019,Z567,Z567⟩,Z1395,(R u122 (R u106 Z2160 106) 122),Z2860⟩,⟨⟨Z769,(R Z4088 u126 126),Z769,Z769⟩,Z1573,Z2345,Z3178⟩,⟨⟨Z991,Z4164,Z991,Z991⟩,Z1758,Z2484,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R u65 Z21 65),(R u65 Z21 65)⟩,Z999,Z1775,(R u57 Z2493 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3954,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1194,(R u70 Z1938 70),(R Z2750 u125 125)⟩,⟨⟨Z577,(R Z4025 u114 114),Z577,Z577⟩,Z1418,Z2170,Z2886⟩,⟨⟨Z778,Z4094,Z778,Z778⟩,Z1581,(R u106 Z2360 106),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3817,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1045,Z1810,(R Z2615 u179 179)⟩,⟨⟨Z421,(R Z3973 u124 124),Z421,Z421⟩,Z1270,(R u7 Z1978 7),Z2776⟩,⟨⟨Z625,Z4042,Z625,Z625⟩,(R (R Z1480 u89 89) u125 125),(R Z2221 u123 123),Z2905⟩,⟨⟨Z847,(R Z4111 u126 126),Z847,Z847⟩,Z1619,Z2401,(R Z3262 u123 123)⟩⟩,⟨⟨⟨Z189,Z3910,Z189,Z189⟩,(R u70 Z1102 70),Z1838,Z2650⟩,⟨⟨Z503,Z3990,Z503,Z503⟩,Z1353,Z2028,Z2819⟩,⟨⟨(R u70 Z677 70),(R Z4059 u90 90),(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1531 u126 126),(R u106 Z2253 106),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z921,(R Z4137 u124 124),Z921,Z921⟩,Z1637,Z2425,Z3328⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3933 u124 124),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1148 71),Z1883,Z2667⟩,⟨⟨Z540,Z4008,Z540,Z540⟩,Z1384,Z2062,Z2844⟩,⟨⟨(R u71 Z729 71),Z4076,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1561,Z2317,(R (R (R Z3078 u58 58) u64 64) u188 188)⟩,⟨⟨(R Z973 u148 148),Z4153,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1720,Z2466,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1003,Z1783,(R u57 Z2502 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3960,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1202,(R u70 Z1946 70),Z2754⟩,⟨⟨Z590,(R Z4029 u124 124),Z590,Z590⟩,Z1428,Z2183,Z2890⟩,⟨⟨Z787,Z4098,Z787,Z787⟩,Z1585,(R Z2379 u126 126),(R (R Z3234 u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3854,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1054 u69 69),(R Z1821 u164 164),Z2626⟩,⟨⟨(R u106 Z451 106),Z3978,(R u106 Z451 106),(R u106 Z451 106)⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1994 71),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z633,(R Z4046 u126 126),Z633,Z633⟩,Z1486,Z2229,Z2909⟩,⟨⟨Z863,(R Z4125 u114 114),Z863,Z863⟩,Z1623,Z2411,Z3300⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3919,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1116 7),Z1843,Z2654⟩,⟨⟨Z510,Z3996,Z510,Z510⟩,(R (R Z1371 u89 89) u123 123),Z2038,Z2824⟩,⟨⟨(R u7 Z691 7),Z4063,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1535,(R u106 Z2260 106),(R u57 Z3003 57)⟩,⟨⟨Z929,Z4141,Z929,Z929⟩,(R u1 Z1644 1),Z2433,Z3372⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3938,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1155 71),Z1890,Z2692⟩,⟨⟨Z555,(R Z4012 u126 126),Z555,Z555⟩,Z1388,(R u57 Z2081 57),Z2849⟩,⟨⟨Z739,Z4081,Z739,Z739⟩,Z1565,(R (R Z2327 u105 105) u125 125),(R u57 Z3112 57)⟩,⟨⟨Z981,Z4157,Z981,Z981⟩,(R Z1742 u114 114),Z2471,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3689,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1031,Z1794,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u1 Z370 1),(R Z3965 u114 114),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1212,(R u70 Z1951 70),Z2760⟩,⟨⟨Z609,Z4033,Z609,Z609⟩,Z1456,(R Z2195 u171 171),Z2894⟩,⟨⟨Z792,Z4103,Z792,Z792⟩,(R (R Z1609 u64 64) u160 160),Z2387,Z3245⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3902,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1086 70),Z1828,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z474,Z3982,Z474,Z474⟩,Z1322,(R u71 Z2002 71),Z2807⟩,⟨⟨(R u70 Z661 70),(R Z4050 u90 90),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1491,Z2233,(R u57 Z2920 57)⟩,⟨⟨(R (R Z896 u90 90) u114 114),(R Z4129 u124 124),(R (R Z896 u90 90) u114 114),(R (R Z896 u90 90) u114 114)⟩,Z1627,Z2415,(R (R Z3313 u124 124) u126 126)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3924,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1126 7),Z1849,Z2659⟩,⟨⟨Z519,Z4000,Z519,Z519⟩,Z1375,Z2045,Z2835⟩,⟨⟨(R u7 Z706 7),Z4068,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1544,(R Z2274 u124 124),(R u57 Z3013 57)⟩,⟨⟨Z937,(R Z4145 u126 126),Z937,Z937⟩,(R u65 Z1673 65),Z2439,Z3378⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3945,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1181,(R Z1901 u69 69),(R (R Z2699 u114 114) u124 124)⟩,⟨⟨Z560,(R Z4016 u90 90),Z560,Z560⟩,Z1392,(R u106 Z2156 106),Z2857⟩,⟨⟨Z761,Z4085,Z761,Z761⟩,Z1570,Z2337,(R u57 Z3122 57)⟩,⟨⟨Z985,Z4161,Z985,Z985⟩,Z1751,Z2480,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3746,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1037,Z1800,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u65 Z396 65),Z3969,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u57 Z1223 57),(R u7 Z1967 7),Z2767⟩,⟨⟨Z616,Z4038,Z616,Z616⟩,(R (R Z1476 u89 89) u125 125),Z2214,Z2900⟩,⟨⟨(R u65 Z824 65),Z4107,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1615,Z2394,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z162,Z3906,Z162,Z162⟩,(R u70 Z1095 70),Z1832,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z493,Z3986,Z493,Z493⟩,(R Z1344 u155 155),Z2011,Z2813⟩,⟨⟨(R u70 Z670 70),(R Z4055 u90 90),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1509,Z2243,(R u57 Z2924 57)⟩,⟨⟨Z907,(R Z4133 u114 114),Z907,Z907⟩,Z1633,Z2420,Z3319⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3928,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1139 71),Z1864,Z2663⟩,⟨⟨Z525,Z4004,Z525,Z525⟩,Z1379,Z2054,Z2839⟩,⟨⟨(R u71 Z721 71),Z4072,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1550,(R Z2299 u173 173),(R (R (R Z3073 u58 58) u64 64) u188 188)⟩,⟨⟨Z947,(R Z4149 u114 114),Z947,Z947⟩,Z1696,(R (R Z2459 u64 64) u176 176),Z3385⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3949,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1189,(R u6 Z1920 6),Z2736⟩,⟨⟨Z571,Z4020,Z571,Z571⟩,Z1400,(R u106 Z2161 106),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z771,Z4089,Z771,Z771⟩,Z1575,(R Z2351 u42 42),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z992,(R (R Z4165 u124 124) u126 126),Z992,Z992⟩,Z1763,Z2485,Z3524⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2312411 ok2312411)
