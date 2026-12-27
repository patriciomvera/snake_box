import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2464782 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1135039063399366860) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 3391835) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 103916399648923) (lf 125358956118106) (lf 103916399648923) (lf 103916399648923)) (lf 48933972254741)) (node (node (lf 927837191354318982) (lf 1040471) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521160359) (lf 10200743941) (lf 128105521160359) (lf 128105521160359)) (lf 96114251527134608588390430) (lf 1558297154291458122)) (node (node (lf 118209782145171) (lf 141304358904001) (lf 118209782145171) (lf 118209782145171)) (node (lf 62125695688745) (lf 16912539772) (lf 62125695688745) (lf 62125695688745)) (lf 15235375299) (lf 140202833862875)) (node (node (lf 6241624093) (lf 3195173) (lf 6241624093) (lf 6241624093)) (node (lf 105015642742935) (lf 100067638165556) (lf 105015642742935) (lf 105015642742935)) (lf 5167996997) (lf 130307497681061))) (node (node (node (lf 172037) (lf 140203907735759) (lf 172037) (lf 172037)) (node (lf 99517413499043) (lf 3506533) (lf 99517413499043) (lf 99517413499043)) (node (lf 68723839311931) (lf 139653278580836) (lf 68723839311931) (lf 68723839311931)) (lf 990910679573102740)) (node (node (lf 12013707411) (lf 136904768684216) (lf 12013707411) (lf 12013707411)) (node (lf 3959808043) (lf 14630469637) (lf 3959808043) (lf 3959808043)) (lf 140200551833759) (lf 53332555817045)) (node (node (lf 84628054252200188107194376) (lf 9482761497348356702400) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132504104607917) (lf 14228267092) (lf 132504104607917) (lf 132504104607917)) (lf 15369674949) (lf 9371954918370892693662)) (node (node (lf 2080595991) (lf 3211569) (lf 2080595991) (lf 2080595991)) (node (lf 66524279136281) (lf 117659958689846) (lf 66524279136281) (lf 66524279136281)) (lf 14832738501) (lf 57731273498665))) (node (node (node (lf 1122313) (lf 13577312605488242360368) (lf 1122313) (lf 1122313)) (node (lf 56628540153895) (lf 3457393) (lf 56628540153895) (lf 56628540153895)) (lf 106115557187757) (lf 66526426882133)) (node (node (lf 46731190542357) (lf 139105067180253) (lf 46731190542357) (lf 46731190542357)) (node (lf 90673421238059478307651620) (lf 1187847) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 106115691421857) (lf 139103322218715)) (node (node (lf 7969714099905612644488) (lf 3178765) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 6863008549520194945170) (lf 16912621692) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15638143175) (lf 123710025212065)) (node (node (lf 14966841503) (lf 3350935) (lf 14966841503) (lf 14966841503)) (node (lf 136901614297269) (lf 131953878499386) (lf 136901614297269) (lf 136901614297269)) (lf 14966972619) (lf 16175145129))) (node (node (node (lf 1679517) (lf 8892402629997261095088) (lf 1679517) (lf 1679517)) (node (lf 31339370061861) (lf 3416479) (lf 31339370061861) (lf 31339370061861)) (lf 9298023808194401697964) (lf 16711885015)) (node (node (lf 7822230218758660702340) (lf 141304358756543) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228243499) (lf 14228185172) (lf 4228243499) (lf 4228243499)) (lf 9445602264933595545760) (lf 9298167940976811344028)) (node (node (lf 120409073885339) (lf 3408153) (lf 120409073885339) (lf 120409073885339)) (node (lf 846777897163571364) (lf 138548666662936) (lf 846777897163571364) (lf 846777897163571364)) (lf 50033081294923) (lf 9445746397715736690848)) (node (node (lf 123708011454617) (lf 3195211) (lf 123708011454617) (lf 123708011454617)) (node (lf 136901614182553) (lf 123159530176596) (lf 136901614182553) (lf 136901614182553)) (lf 15101206733) (lf 8389501005)))) (node (node (node (node (lf 1204357) (lf 1135037413527748780) (lf 1204357) (lf 1204357)) (node (lf 29140078338083) (lf 3318163) (lf 29140078338083) (lf 29140078338083)) (node (lf 105015911211163) (lf 138553095848026) (lf 105015911211163) (lf 105015911211163)) (lf 1531274456545656852)) (node (node (lf 401425) (lf 712759) (lf 401425) (lf 401425)) (node (lf 128105521225897) (lf 12080021509) (lf 128105521225897) (lf 128105521225897)) (lf 140200686117051) (lf 138003676373211)) (node (node (lf 7896026205551489900678) (lf 141304224751809) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62126769446957) (lf 10201735192) (lf 62126769446957) (lf 62126769446957)) (lf 55530505150531) (lf 123710025162911)) (node (node (lf 12684861595) (lf 3227943) (lf 12684861595) (lf 12684861595)) (node (lf 855785096552431766) (lf 117659824472116) (lf 855785096552431766) (lf 855785096552431766)) (lf 7315529805) (lf 130307497435301))) (node (node (node (lf 1220741) (lf 131957436039342) (lf 1220741) (lf 1220741)) (node (lf 125905692598437) (lf 3424615) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723570860077) (lf 17046683750) (lf 68723570860077) (lf 68723570860077)) (lf 119311441748119)) (node (node (lf 14161207443) (lf 16980598971) (lf 14161207443) (lf 14161207443)) (node (lf 102816082665643) (lf 15301640197) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588751483038) (lf 51133398294605)) (node (node (lf 119307280507029) (lf 3219847) (lf 119307280507029) (lf 119307280507029)) (node (lf 8855301943827497320592) (lf 14630920282) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 12027664488512300269574) (lf 53332690018385)) (node (node (lf 6375596055) (lf 3424565) (lf 6375596055) (lf 6375596055)) (node (lf 31339638497305) (lf 12214648886) (lf 31339638497305) (lf 31339638497305)) (lf 1695823) (lf 66528037642341))) (node (node (node (lf 6198790635083801870468) (lf 132507192107185) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811120685952352403462) (lf 3162487) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 103916399665309) (lf 66526426882073)) (node (node (lf 86321931657363) (lf 141304224522429) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218155) (lf 10201653272) (lf 15906218155) (lf 15906218155)) (lf 141300197744825) (lf 121510733455517)) (node (node (lf 7969822190145161560200) (lf 3293453) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1387141674337476644) (lf 98966247473176) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14027366537) (lf 141302345490641)) (node (node (lf 53330676293663) (lf 3473729) (lf 53330676293663) (lf 53330676293663)) (node (lf 101717107875993) (lf 116561118134336) (lf 101717107875993) (lf 101717107875993)) (lf 16040845519) (lf 199018987487306))) (node (node (node (lf 385041) (lf 2056419) (lf 385041) (lf 385041)) (node (lf 57727649128457) (lf 3539325) (lf 57727649128457) (lf 57727649128457)) (lf 9298023808193998979228) (lf 136904298930389)) (node (node (lf 47830433718291) (lf 1153061709118554302) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702695) (lf 14630838362) (lf 11879702695) (lf 11879702695)) (lf 1597507) (lf 1826911)) (node (node (lf 120409073868947) (lf 3522841) (lf 120409073868947) (lf 120409073868947)) (node (lf 846777897163456660) (lf 102265856147496) (lf 846777897163456660) (lf 846777897163456660)) (lf 6107553867) (lf 125359560868002)) (node (node (lf 8265006124671624741008) (lf 3178833) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9150449853405299277976) (lf 136353669906516) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 14430150867) (lf 62129722662957)))) (node (node (node (node (lf 1335431) (lf 7584211023) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 3473761) (lf 55528894308389) (lf 55528894308389)) (node (lf 9224227824150620029082) (lf 131956428636256) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 121510599237829)) (node (node (lf 1450129) (lf 1693419987324829752) (lf 1450129) (lf 1450129)) (node (lf 8560081976655523119240) (lf 12482723845) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117039) (lf 138003676356763)) (node (node (lf 48930482233367) (lf 141303956250849) (lf 48930482233367) (lf 48930482233367)) (node (lf 97318524526761) (lf 12080783412) (lf 97318524526761) (lf 97318524526761)) (lf 11953940561512599404548) (lf 140202699612375)) (node (node (lf 14832378013) (lf 3522857) (lf 14832378013) (lf 14832378013)) (node (lf 31339772813353) (lf 12080431156) (lf 31339772813353) (lf 31339772813353)) (lf 100344827939109294114947140) (lf 1062975421309026468))) (node (node (node (lf 73735) (lf 62129856716849) (lf 73735) (lf 73735)) (node (lf 8412490009117514285188) (lf 3441003) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 68723839311925) (lf 138555109113976) (lf 68723839311925) (lf 68723839311925)) (lf 122609976533143)) (node (node (lf 1220629) (lf 2072701) (lf 1220629) (lf 1220629)) (node (lf 102266259734699) (lf 16107044869) (lf 102266259734699) (lf 102266259734699)) (lf 35738356228145) (lf 68725987057749)) (node (node (lf 119309428007063) (lf 3449251) (lf 119309428007063) (lf 119309428007063)) (node (lf 12550840499) (lf 15302008932) (lf 12550840499) (lf 12550840499)) (lf 118211393151171) (lf 53332287299617)) (node (node (lf 10805829783) (lf 3424567) (lf 10805829783) (lf 10805829783)) (node (lf 66524816023593) (lf 139650191573046) (lf 66524816023593) (lf 66524816023593)) (lf 6375989323) (lf 136905372803301))) (node (node (node (lf 9887797121271134814212) (lf 141303419363537) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 100617059360931) (lf 3449251) (lf 100617059360931) (lf 100617059360931)) (lf 106115557138605) (lf 66526963769369)) (node (node (lf 117108525670547) (lf 1153060609606779068) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992677) (lf 12080701492) (lf 12684992677) (lf 12684992677)) (lf 106115557171361) (lf 139103322218709)) (node (node (lf 50031738724379) (lf 3244303) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608667668) (lf 116558433779736) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 15638143185) (lf 123709890961569)) (node (node (lf 53330676293657) (lf 3457347) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288703129) (lf 125357211287616) (lf 106115288703129) (lf 106115288703129)) (lf 62128917192783) (lf 1941613))) (node (node (node (lf 1433745) (lf 1859763) (lf 1433745) (lf 1433745)) (node (lf 89464347826474012186542088) (lf 3441023) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 35738356244511) (lf 136903762026649)) (node (node (lf 84023517546404981246148614) (lf 141304359002361) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819226795) (lf 15301927012) (lf 12819226795) (lf 12819226795)) (lf 13356277955) (lf 53332690034719)) (node (node (lf 981886983818403986) (lf 3440925) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34638307581975) (lf 119858042454056) (lf 34638307581975) (lf 34638307581975)) (lf 120410416455883) (lf 1603340847951945764)) (node (node (lf 11208532131) (lf 3375445) (lf 11208532131) (lf 11208532131)) (node (lf 34638576050203) (lf 123159664394326) (lf 34638576050203) (lf 34638576050203)) (lf 14698602707) (lf 68726792429613)))) (node (node (node (node (lf 1597603) (lf 69826572574799) (lf 1597603) (lf 1597603)) (node (lf 88255274414894044026257412) (lf 3375461) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1548349) (lf 15301656676) (lf 1548349) (lf 1548349)) (lf 990910679573217476)) (node (node (lf 1812111379) (lf 136904835801273) (lf 1812111379) (lf 1812111379)) (node (lf 1400875) (lf 14227767301) (lf 1400875) (lf 1400875)) (lf 140200551866551) (lf 9224371956933029609626)) (node (node (lf 84626873552489231146975240) (lf 9482770506747171700928) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 132503030849705) (lf 12483436602) (lf 132503030849705) (lf 132503030849705)) (lf 125907840311491) (lf 140202699579599)) (node (node (lf 8117414157133615939732) (lf 3391789) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35737953558553) (lf 139650057355316) (lf 35737953558553) (lf 35737953558553)) (lf 15906480331) (lf 13208364209916567142438))) (node (node (node (lf 1122439) (lf 13577312605488510992464) (lf 1122439) (lf 1122439)) (node (lf 1368103) (lf 3285391) (lf 1368103) (lf 1368103)) (lf 68723570810909) (lf 999917878962077846)) (node (node (lf 29139004465171) (lf 208915598639164) (lf 29139004465171) (lf 29139004465171)) (node (lf 3288703013) (lf 16912449541) (lf 3288703013) (lf 3288703013)) (lf 11806208975238779502624) (lf 68725718556749)) (node (node (lf 101715094446217) (lf 3383707) (lf 101715094446217) (lf 101715094446217)) (node (lf 12282388643) (lf 16107315312) (lf 12282388643) (lf 12282388643)) (lf 15637995717) (lf 12986944728738332016672)) (node (node (lf 12819095707) (lf 3440955) (lf 12819095707) (lf 12819095707)) (node (lf 94300641405253634983526424) (lf 119859250413626) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 14027448519) (lf 136904835899561))) (node (node (node (lf 1286277) (lf 141303419347153) (lf 1286277) (lf 1286277)) (node (lf 1384489) (lf 3187075) (lf 1384489) (lf 1384489)) (lf 139101174472861) (lf 119311441764505)) (node (node (lf 117110136316053) (lf 1720444884026638398) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 12483354682) (lf 1433647) (lf 1433647)) (lf 141300197695649) (lf 139103053717709)) (node (node (lf 10404224882845128286226) (lf 3227925) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447589) (lf 125354526933016) (lf 103916265447589) (lf 103916265447589)) (lf 1044953874094915720) (lf 9445746397716005191888)) (node (node (lf 123705863954585) (lf 3342661) (lf 123705863954585) (lf 123705863954585)) (node (lf 136901614280857) (lf 138551351017536) (lf 136901614280857) (lf 136901614280857)) (lf 14027448525) (lf 7584194605))) (node (node (node (lf 1695879) (lf 991335) (lf 1695879) (lf 1695879)) (node (lf 101716168335525) (lf 1106053) (lf 101716168335525) (lf 101716168335525)) (lf 69823350956087) (lf 16711884953)) (node (node (lf 100615985504407) (lf 141304358969585) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040583343) (lf 16107233392) (lf 16040583343) (lf 16040583343)) (lf 13624729795) (lf 69825364451415)) (node (node (lf 1946378261) (lf 3277089) (lf 1946378261) (lf 1946378261)) (node (lf 105015777091735) (lf 131952670539816) (lf 105015777091735) (lf 105015777091735)) (lf 119860593524939) (lf 130307766132963)) (node (node (lf 11476983971) (lf 3490133) (lf 11476983971) (lf 11476983971)) (node (lf 105016045559987) (lf 136353804124246) (lf 105016045559987) (lf 105016045559987)) (lf 14698569875) (lf 139104396091597))))) (node (node (node (node (node (lf 548883) (lf 1135039063399366828) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 3440987) (lf 1351717) (lf 1351717)) (node (lf 103916399583387) (lf 14630568026) (lf 103916399583387) (lf 103916399583387)) (lf 1531274456747122756)) (node (node (lf 1187857) (lf 1040439) (lf 1187857) (lf 1187857)) (node (lf 101716705222821) (lf 10201636888) (lf 101716705222821) (lf 101716705222821)) (lf 96114251522628260181950494) (lf 1558297154291458074)) (node (node (lf 118209782210711) (lf 141304358772929) (lf 118209782210711) (lf 118209782210711)) (node (lf 62126769446959) (lf 17046683655) (lf 62126769446959) (lf 62126769446959)) (lf 8338874188302428700867) (lf 123710025195679)) (node (node (lf 85837127663781805736280084) (lf 3227941) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 855785096552530086) (lf 102266661453876) (lf 855785096552530086) (lf 855785096552530086)) (lf 7315497035) (lf 125909316706469))) (node (node (node (lf 303109) (lf 140203907735727) (lf 303109) (lf 303109)) (node (lf 125905692565667) (lf 3539301) (lf 125905692565667) (lf 125905692565667)) (node (lf 33539064504365) (lf 16107044966) (lf 33539064504365) (lf 33539064504365)) (lf 1761367)) (node (node (lf 14161191059) (lf 1153058409375531192) (lf 14161191059) (lf 14161191059)) (node (lf 3959775267) (lf 14630821978) (lf 3959775267) (lf 3959775267)) (lf 7084410014100092207262) (lf 53332555817037)) (node (node (lf 88520954929301) (lf 3162371) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607913) (lf 14362001425) (lf 132504104607913) (lf 132504104607913)) (lf 125908377247941) (lf 9371950412022486253726)) (node (node (lf 4228112411) (lf 3309873) (lf 4228112411) (lf 4228112411)) (node (lf 35737953542185) (lf 119858981978166) (lf 35737953542185) (lf 35737953542185)) (lf 15906480325) (lf 66528037642343))) (node (node (node (lf 9739988966106397196292) (lf 13577312604388730732592) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628003266595) (lf 3482023) (lf 56628003266595) (lf 56628003266595)) (lf 106115557187741) (lf 48934106603545)) (node (node (lf 46732801155093) (lf 139105067180221) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686315) (lf 1105937) (lf 11879686315) (lf 11879686315)) (lf 141300197744829) (lf 123709890977949)) (node (node (lf 7969822190145161576596) (lf 3195149) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1482805) (lf 17046683665) (lf 1482805) (lf 1482805)) (lf 15637995657) (lf 123710025179345)) (node (node (lf 8191210140627843104918) (lf 3375425) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288719529) (lf 136351925076026) (lf 106115288719529) (lf 106115288719529)) (lf 16040714443) (lf 16712016041))) (node (node (node (lf 1679533) (lf 9445818464107209818288) (lf 1679533) (lf 1679533)) (node (lf 26940786647049) (lf 3441021) (lf 26940786647049) (lf 26940786647049)) (lf 9298023808194401697948) (lf 14564384921)) (node (node (lf 7822230220957683957892) (lf 140204578824415) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243495) (lf 14362001415) (lf 4228243495) (lf 4228243495)) (lf 9445602264933595480224) (lf 9298167940976811278492)) (node (node (lf 102815008776339) (lf 3424537) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163571348) (lf 139648178307096) (lf 846777897163571348) (lf 846777897163571348)) (lf 50032947060803) (lf 9445746396616225063072)) (node (node (lf 7084274890716363292816) (lf 3293515) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 7084382990303170461848) (lf 125358553464916) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 16174948557) (lf 8389500973)))) (node (node (node (node (lf 1335429) (lf 1957999) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 3375457) (lf 55528894275619) (lf 55528894275619)) (node (lf 102816351084699) (lf 139652607492186) (lf 102816351084699) (lf 102816351084699)) (lf 12544200349672429617172)) (node (node (lf 663569) (lf 13798732086665336766518) (lf 663569) (lf 663569)) (node (lf 128105521160329) (lf 12080685108) (lf 128105521160329) (lf 128105521160329)) (lf 106115691372719) (lf 122610379350171)) (node (node (lf 7896026205551422750854) (lf 141304224686305) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62126769446953) (lf 11274616849) (lf 62126769446953) (lf 62126769446953)) (lf 55531042021443) (lf 140202833862863)) (node (node (lf 14832345243) (lf 3408169) (lf 14832345243) (lf 14832345243)) (node (lf 855784546461073558) (lf 119858847760436) (lf 855784546461073558) (lf 855784546461073558)) (lf 6241755205) (lf 1062977070778040516))) (node (node (node (lf 1351813) (lf 1144046262788145326) (lf 1351813) (lf 1351813)) (node (lf 125906229469349) (lf 3539303) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570860061) (lf 136355548954736) (lf 68723570860061) (lf 68723570860061)) (lf 122610110881943)) (node (node (lf 12013756563) (lf 17114816731) (lf 12013756563) (lf 12013756563)) (node (lf 102815948431523) (lf 15301910628) (lf 102815948431523) (lf 102815948431523)) (lf 9371810785588483047582) (lf 68725718605909)) (node (node (lf 101715631349911) (lf 3227907) (lf 101715631349911) (lf 101715631349911)) (node (lf 8855301943827497287824) (lf 15033171985) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 13893165251) (lf 53332690018337)) (node (node (lf 6375858207) (lf 3473717) (lf 6375858207) (lf 6375858207)) (node (lf 66524279119913) (lf 131953610063926) (lf 66524279119913) (lf 66524279119913)) (lf 5436465227) (lf 62129454227497))) (node (node (node (lf 237585) (lf 141303419363561) (lf 237585) (lf 237585)) (node (lf 96218610196643) (lf 3252619) (lf 96218610196643) (lf 96218610196643)) (lf 139100906021045) (lf 66526963769429)) (node (node (lf 99516071190675) (lf 139104127525053) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686309) (lf 11274616839) (lf 11879686309) (lf 11879686309)) (lf 106115691323553) (lf 139103053766861)) (node (node (lf 1269787) (lf 3326221) (lf 1269787) (lf 1269787)) (node (lf 1387141674337476628) (lf 100065759117336) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 15638143173) (lf 123710025113761)) (node (node (lf 35736342732825) (lf 3506497) (lf 35736342732825) (lf 35736342732825)) (node (lf 136901614297257) (lf 117660629778496) (lf 136901614297257) (lf 136901614297257)) (lf 8781650092566125297862) (lf 199018987487274))) (node (node (node (lf 647185) (lf 2056403) (lf 647185) (lf 647185)) (node (lf 89462576903014139050622984) (lf 3359103) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1564735) (lf 123709622493337)) (node (node (lf 30238650343447) (lf 1153061709118423230) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819243183) (lf 15033171975) (lf 12819243183) (lf 12819243183)) (lf 4765294659) (lf 53332690034775)) (node (node (lf 837756402579759250) (lf 3162395) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1499191) (lf 105564391079976) (lf 1499191) (lf 1499191)) (lf 6107521091) (lf 1876069)) (node (node (lf 1335331) (lf 3211601) (lf 1335331) (lf 1335331)) (node (lf 1531963) (lf 138552693194836) (lf 1531963) (lf 1531963)) (lf 14698586323) (lf 68727060930637)))) (node (node (node (node (lf 1597575) (lf 7584210991) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 3490145) (lf 55528894341157) (lf 55528894341157)) (node (lf 9224227824150619963546) (lf 136354475212896) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 121510599237781)) (node (node (lf 1712273) (lf 141303956185305) (lf 1712273) (lf 1712273)) (node (lf 8560118005452542083208) (lf 12483338298) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117023) (lf 9224371956933029675210)) (node (node (lf 48932092846103) (lf 141303956250817) (lf 48932092846103) (lf 48932092846103)) (node (lf 106114751783085) (lf 12214255633) (lf 106114751783085) (lf 106114751783085)) (lf 13758931139) (lf 122610245099679)) (node (node (lf 12684861589) (lf 3162411) (lf 12684861589) (lf 12684861589)) (node (lf 31339772813337) (lf 131953475846196) (lf 31339772813337) (lf 31339772813337)) (lf 14027432139) (lf 1062977070777794724))) (node (node (node (lf 188423) (lf 62129722695761) (lf 188423) (lf 188423)) (node (lf 8412526037914533249156) (lf 3457387) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 68723839311917) (lf 139654620758136) (lf 68723839311917) (lf 68723839311917)) (lf 999917878962176198)) (node (node (lf 15944596496403) (lf 68726792364093) (lf 15944596496403) (lf 15944596496403)) (node (lf 1417261) (lf 16107217008) (lf 1417261) (lf 1417261)) (lf 35738222010401) (lf 53332555767837)) (node (node (lf 88520954912905) (lf 3482023) (lf 88520954912905) (lf 88520954912905)) (node (lf 12148170915) (lf 835601) (lf 12148170915) (lf 12148170915)) (lf 963883583311200390) (lf 12986944728738600517712)) (node (node (lf 12819112095) (lf 3178809) (lf 12819112095) (lf 12819112095)) (node (lf 66524816023577) (lf 105565599039546) (lf 66524816023577) (lf 66524816023577)) (lf 7449731147) (lf 16175145189))) (node (node (node (lf 1286289) (lf 132507191877809) (lf 1286289) (lf 1286289)) (node (lf 783718705347707014) (lf 3473785) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115557138589) (lf 123709622509781)) (node (node (lf 117110136283283) (lf 1139548160517701820) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218149) (lf 12214255623) (lf 15906218149) (lf 15906218149)) (lf 141300197728441) (lf 123709890928797)) (node (node (lf 50029859659795) (lf 3260687) (lf 50029859659795) (lf 50029859659795)) (node (lf 103916265447603) (lf 117657945423896) (lf 103916265447603) (lf 103916265447603)) (lf 1044953874766020804) (lf 141302345474257)) (node (node (lf 87045020344130017658339344) (lf 3178821) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 136902151184565) (lf 12885737536) (lf 136902151184565) (lf 136902151184565)) (lf 62128917192781) (lf 7584194661))) (node (node (node (lf 1695889) (lf 1728691) (lf 1695889) (lf 1695889)) (node (lf 89464347826477860678582280) (lf 57349) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 69823350956091) (lf 16711950553)) (node (node (lf 84023517546408279781031942) (lf 141304359002353) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16040452267) (lf 835591) (lf 16040452267) (lf 16040452267)) (lf 13624713411) (lf 69825498701911)) (node (node (lf 981886983952621714) (lf 3490077) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11437260579666835849238) (lf 123156577386536) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 120410282221763) (lf 1603338648727093284)) (node (node (lf 11476967587) (lf 3391829) (lf 11476967587) (lf 11476967587)) (node (lf 1414164371881812010) (lf 125358687682646) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 14430134467) (lf 139104396091621)))) (node (node (node (node (lf 873787397950718084) (lf 8523735143) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119098552483) (lf 3391845) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738222026805) (lf 131956697071716) (lf 35738222026805) (lf 35738222026805)) (lf 990910679573217428)) (node (node (lf 1812127763) (lf 140754200363224) (lf 1812127763) (lf 1812127763)) (node (lf 3154485291) (lf 14228168788) (lf 3154485291) (lf 3154485291)) (lf 140200551866543) (lf 9224362949183415074970)) (node (node (lf 84628054252200188107210772) (lf 9482770506747171569856) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 132504104607919) (lf 12885426193) (lf 132504104607919) (lf 132504104607919)) (lf 125908377182403) (lf 140202699579551)) (node (node (lf 1302559) (lf 3440941) (lf 1302559) (lf 1302559)) (node (lf 66524816023607) (lf 102266795671606) (lf 66524816023607) (lf 66524816023607)) (lf 14027432133) (lf 1908841))) (node (node (node (lf 1237127) (lf 13577312605488510992432) (lf 1237127) (lf 1237127)) (node (lf 56627600613411) (lf 3375473) (lf 56627600613411) (lf 56627600613411)) (lf 95507501207548606221221916) (lf 999917328870719638)) (node (node (lf 46731190509587) (lf 1711436585126035516) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315267629) (lf 16912523388) (lf 7315267629) (lf 7315267629)) (lf 11806208975238511067168) (lf 68725718556701)) (node (node (lf 119307280490633) (lf 3178761) (lf 119307280490633) (lf 119307280490633)) (node (lf 12282388627) (lf 16643981329) (lf 12282388627) (lf 12282388627)) (lf 13356277897) (lf 12986944727638820388896)) (node (node (lf 14966579355) (lf 3522875) (lf 14966579355) (lf 14966579355)) (node (lf 106115288719541) (lf 123157785346106) (lf 106115288719541) (lf 106115288719541)) (lf 14966989007) (lf 15638241449))) (node (node (node (lf 1417349) (lf 141303419314353) (lf 1417349) (lf 1417349)) (node (lf 26940786663461) (lf 3219847) (lf 26940786663461) (lf 26940786663461)) (lf 139100905971885) (lf 15101272279)) (node (node (lf 117110136348821) (lf 141304358985967) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719403) (lf 12885426183) (lf 3288719403) (lf 3288719403)) (lf 141300197630113) (lf 139103053717661)) (node (node (lf 10404368998033204142098) (lf 3277077) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447573) (lf 10201382936) (lf 103916265447573) (lf 103916265447573)) (lf 1044953874766020744) (lf 8302034753247350751392)) (node (node (lf 123708011454623) (lf 3162439) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115288604825) (lf 139650862661696) (lf 106115288604825) (lf 106115288604825)) (lf 15101206735) (lf 8389501029))) (node (node (node (lf 1433759) (lf 991319) (lf 1433759) (lf 1433759)) (node (lf 92919941079177) (lf 1187845) (lf 92919941079177) (lf 92919941079177)) (lf 69823216705591) (lf 1794139)) (node (node (lf 118208171548823) (lf 141304358969569) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 16643981319) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14161600707) (lf 69825364451359)) (node (node (lf 4093878299) (lf 3359011) (lf 4093878299) (lf 4093878299)) (node (lf 101717107859607) (lf 136350717116456) (lf 101717107859607) (lf 101717107859607)) (lf 119860459299010) (lf 128108474425541)) (node (node (lf 12013854883) (lf 3539285) (lf 12013854883) (lf 12013854883)) (node (lf 105016045559979) (lf 138552827412566) (lf 105016045559979) (lf 105016045559979)) (lf 1744981) (lf 139104396091565))))) (node (node (node (node (node (lf 548899) (lf 1080994217999302828) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 3490139) (lf 29139809902627) (lf 29139809902627)) (node (lf 105015911276715) (lf 131956025983066) (lf 105015911276715) (lf 105015911276715)) (lf 1531274456747122708)) (node (node (lf 139273) (lf 843863) (lf 139273) (lf 139273)) (node (lf 101716168319113) (lf 11274616837) (lf 101716168319113) (lf 101716168319113)) (lf 106115691405495) (lf 1558296054712582170)) (node (node (lf 6715326495144419672198) (lf 141304224751857) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737416605737) (lf 17046757502) (lf 35737416605737) (lf 35737416605737)) (lf 1613893) (lf 123710025162959)) (node (node (lf 10805813403) (lf 3309861) (lf 10805813403) (lf 10805813403)) (node (lf 855785096552530070) (lf 105565196386356) (lf 855785096552530070) (lf 855785096552530070)) (lf 5436448837) (lf 130307766132901))) (node (node (node (lf 565253) (lf 139654084813006) (lf 565253) (lf 565253)) (node (lf 125906229436579) (lf 3359079) (lf 125906229436579) (lf 125906229436579)) (node (lf 33539064504349) (lf 16643981414) (lf 33539064504349) (lf 33539064504349)) (lf 5973401623)) (node (node (lf 10403111059) (lf 17114833147) (lf 10403111059) (lf 10403111059)) (node (lf 10994520702001000833058) (lf 15033171973) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371810785588751548590) (lf 68725987057755)) (node (node (lf 84122774184073) (lf 3187075) (lf 84122774184073) (lf 84122774184073)) (node (lf 7084346957107568115856) (lf 14362484822) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8412670172895966150788) (lf 1843297)) (node (node (lf 6375596059) (lf 3375413) (lf 6375596059) (lf 6375596059)) (node (lf 35737953542169) (lf 123157516910646) (lf 35737953542169) (lf 35737953542169)) (lf 15906611405) (lf 62129454243881))) (node (node (node (lf 9740061023700435124228) (lf 132507192107241) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 56628540203047) (lf 3506545) (lf 56628540203047) (lf 56628540203047)) (lf 139101174472891) (lf 66526963769431)) (node (node (lf 46732801187861) (lf 141304224653533) (lf 46732801187861) (lf 46732801187861)) (node (lf 11611234469) (lf 1187975) (lf 11611234469) (lf 11611234469)) (lf 106115691389105) (lf 121510733455565)) (node (node (lf 7969822186296669536392) (lf 3244301) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638464533) (lf 17046839422) (lf 31339638464533) (lf 31339638464533)) (lf 14564335813) (lf 141302345490649)) (node (node (lf 1318945) (lf 3408193) (lf 1318945) (lf 1318945)) (node (lf 106115288719513) (lf 138550948364346) (lf 106115288719513) (lf 106115288719513)) (lf 14966972615) (lf 1117024664621449384))) (node (node (node (lf 918828892453732484) (lf 9445818464106941382832) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 57727649128485) (lf 3473789) (lf 57727649128485) (lf 57727649128485)) (lf 9298023808194401632412) (lf 136903762043033)) (node (node (lf 7822230220957885309060) (lf 140203773386943) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449600047) (lf 14362402902) (lf 7449600047) (lf 7449600047)) (lf 9445602264933327044768) (lf 9298154428528259072156)) (node (node (lf 120407194820755) (lf 3473689) (lf 120407194820755) (lf 120407194820755)) (node (lf 828761849185206420) (lf 98967321215016) (lf 828761849185206420) (lf 828761849185206420)) (lf 6107537483) (lf 15369789635)) (node (node (lf 8264866511433774596240) (lf 3342667) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 9150449853405433594024) (lf 14227914836) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 16175079633) (lf 68727060930661)))) (node (node (node (node (lf 1597573) (lf 7584211047) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 3408225) (lf 29140078370853) (lf 29140078370853)) (node (lf 7010609527555859234970) (lf 125359358771296) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 121510599237843)) (node (node (lf 1187977) (lf 2039929) (lf 1187977) (lf 1187977)) (node (lf 6789194545579406164104) (lf 12214255621) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691372703) (lf 121510733439131)) (node (node (lf 1253401) (lf 141304224686273) (lf 1253401) (lf 1253401)) (node (lf 91880723694654925561987088) (lf 11275477032) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 55531042086981) (lf 140202833862815)) (node (node (lf 10805813397) (lf 3424553) (lf 10805813397) (lf 10805813397)) (node (lf 1515577) (lf 123157382692916) (lf 1515577) (lf 1515577)) (lf 7315497029) (lf 1062977070778040484))) (node (node (node (lf 1613957) (lf 139654017433774) (lf 1613957) (lf 1613957)) (node (lf 125906229502117) (lf 3359083) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738221977645) (lf 138554572243056) (lf 35738221977645) (lf 35738221977645)) (lf 122609976631447)) (node (node (lf 14161240211) (lf 17114816699) (lf 14161240211) (lf 14161240211)) (node (lf 102816082649251) (lf 835589) (lf 102816082649251) (lf 102816082649251)) (lf 9371806279240076607646) (lf 51133398294557)) (node (node (lf 119307817394327) (lf 3350935) (lf 119307817394327) (lf 119307817394327)) (node (lf 8855301943827363070096) (lf 15033573472) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 14430036163) (lf 53332689952801)) (node (node (lf 86441664369572614550798358) (lf 3506485) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 66524279119897) (lf 136351656640566) (lf 66524279119897) (lf 66524279119897)) (lf 6376005711) (lf 66527500738601))) (node (node (node (lf 368657) (lf 132507192074449) (lf 368657) (lf 368657)) (node (lf 100616656707747) (lf 3408249) (lf 100616656707747) (lf 100616656707747)) (lf 139100906021037) (lf 53332287332377)) (node (node (lf 117108257235091) (lf 1153060609606910172) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685025453) (lf 11275395112) (lf 12685025453) (lf 12685025453)) (lf 141300197744801) (lf 139103053766813)) (node (node (lf 32437673631771) (lf 3162383) (lf 32437673631771) (lf 32437673631771)) (node (lf 1387139475112755220) (lf 102264782405656) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 14564237449) (lf 123709890961617)) (node (node (lf 53328528777241) (lf 3522881) (lf 53328528777241) (lf 53328528777241)) (node (lf 136901614297241) (lf 119859653066816) (lf 136901614297241) (lf 136901614297241)) (lf 1712209) (lf 199018852991018))) (node (node (node (lf 9961593105864873607174) (lf 2056371) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 89464347826477860678582308) (lf 3383707) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 35738356244535) (lf 16711885013)) (node (node (lf 47830836387863) (lf 1153061708313116862) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 15033491552) (lf 16040468655) (lf 16040468655)) (lf 5033730115) (lf 53332690034767)) (node (node (lf 981871590655615122) (lf 3244315) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228325431) (lf 116559507521576) (lf 4228325431) (lf 4228325431)) (lf 12175256455500821782594) (lf 59930430971973)) (node (node (lf 2885984291) (lf 3260753) (lf 2885984291) (lf 2885984291)) (node (lf 34638710399019) (lf 139652204838996) (lf 34638710399019) (lf 34638710399019)) (lf 14295916739) (lf 68727060930605)))) (node (node (node (node (lf 1335443) (lf 69826572574823) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 3514795) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9224218816401005428890) (lf 138553498501216) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 119311307415701)) (node (node (lf 1204243) (lf 141303956185273) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034123400) (lf 12885426181) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 105015911309487) (lf 8191345281055680184474)) (node (node (lf 48930482233365) (lf 141303956119745) (lf 48930482233365) (lf 48930482233365)) (node (lf 132503030849709) (lf 12215001142) (lf 132503030849709) (lf 132503030849709)) (lf 14295802051) (lf 140202699612367)) (node (node (lf 14832345237) (lf 3195179) (lf 14832345237) (lf 14832345237)) (node (lf 66524279136309) (lf 136351522422836) (lf 66524279136309) (lf 66524279136309)) (lf 13758980293) (lf 7449944167))) (node (node (node (lf 319495) (lf 62129722499121) (lf 319495) (lf 319495)) (node (lf 8412526040113556504708) (lf 3506539) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 68723839311901) (lf 139654889193596) (lf 68723839311901) (lf 68723839311901)) (lf 999917878962176150)) (node (node (lf 29138736029715) (lf 208915598770268) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288703019) (lf 16643981317) (lf 3288703019) (lf 3288703019)) (lf 11806208975238779568176) (lf 68725987057741)) (node (node (lf 101715631349909) (lf 3514795) (lf 101715631349909) (lf 101715631349909)) (node (lf 12148170899) (lf 1187942) (lf 12148170899) (lf 12148170899)) (lf 14027382981) (lf 12986944728738600517664)) (node (node (lf 14966595743) (lf 3359035) (lf 14966595743) (lf 14966595743)) (node (lf 66524279021593) (lf 116560715481146) (lf 66524279021593) (lf 66524279021593)) (lf 7449862223) (lf 132506789388457))) (node (node (node (lf 1417361) (lf 141303419347177) (lf 1417361) (lf 1417361)) (node (lf 819750800968704134) (lf 3506553) (lf 819750800968704134) (lf 819750800968704134)) (lf 139101174472885) (lf 14564384981)) (node (node (lf 99516339658901) (lf 1153060608667254972) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906349229) (lf 12214919222) (lf 15906349229) (lf 15906349229)) (lf 106115557105825) (lf 139103322218701)) (node (node (lf 50031738740763) (lf 3293455) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716973740197) (lf 119856968712216) (lf 101716973740197) (lf 101716973740197)) (lf 972891882010476680) (lf 141302345474209)) (node (node (lf 123705863954589) (lf 3195205) (lf 123705863954589) (lf 123705863954589)) (node (lf 101716973658265) (lf 131954281152576) (lf 101716973658265) (lf 101716973658265)) (lf 12396644407632502292496) (lf 8389533805))) (node (node (node (lf 1302663) (lf 137454121795762) (lf 1302663) (lf 1302663)) (node (lf 89464347826477860678565896) (lf 1105925) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 35738356211759) (lf 15101272217)) (node (node (lf 100615582834835) (lf 141304359002337) (lf 100615582834835) (lf 100615582834835)) (node (lf 12819226791) (lf 1106022) (lf 12819226791) (lf 12819226791)) (lf 14161584323) (lf 53332690001951)) (node (node (lf 1286173) (lf 3522845) (lf 1286173) (lf 1286173)) (node (lf 101717107957911) (lf 125355600674856) (lf 101717107957911) (lf 101717107957911)) (lf 120410416439491) (lf 1603340847750348836)) (node (node (lf 12013838499) (lf 3424597) (lf 12013838499) (lf 12013838499)) (node (lf 1414164371881811994) (lf 14362132566) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 14430134419) (lf 132507057823949)))) (node (node (node (node (lf 1089541) (lf 7449927759) (lf 1089541) (lf 1089541)) (node (lf 99517145063587) (lf 3424613) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738222026797) (lf 136354743648356) (lf 35738222026797) (lf 35738222026797)) (lf 972894631594852500)) (node (node (lf 10134659219) (lf 140754200363192) (lf 10134659219) (lf 10134659219)) (node (lf 3959791659) (lf 14362001413) (lf 3959791659) (lf 3959791659)) (lf 140200551866527) (lf 9224371956382669815962)) (node (node (lf 84628054252196339615170568) (lf 9482770506746634698944) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106114751766697) (lf 12886089792) (lf 106114751766697) (lf 106114751766697)) (lf 14295867589) (lf 8265145767599913156766)) (node (node (lf 2214846491) (lf 3457325) (lf 2214846491) (lf 2214846491)) (node (lf 31339772715033) (lf 105565330604086) (lf 31339772715033) (lf 31339772715033)) (lf 14832771277) (lf 62129454243941))) (node (node (node (lf 1368199) (lf 111225344864161882050265136) (lf 1368199) (lf 1368199)) (node (lf 30239724216359) (lf 3408241) (lf 30239724216359) (lf 30239724216359)) (lf 95509714816837451367415836) (lf 1777753)) (node (node (lf 46732801122323) (lf 1711436585126035516) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 17046683653) (lf 4094009381) (lf 4094009381)) (lf 11806208974138999439392) (lf 123709890978005)) (node (node (lf 101715631349897) (lf 3211529) (lf 101715631349897) (lf 101715631349897)) (node (lf 12550824099) (lf 16644186232) (lf 12550824099) (lf 12550824099)) (lf 14564335815) (lf 123710025212113)) (node (node (lf 12819095703) (lf 3277117) (lf 12819095703) (lf 12819095703)) (node (lf 101717107974313) (lf 125356808634426) (lf 101717107974313) (lf 101717107974313)) (lf 16040730831) (lf 16712081641))) (node (node (node (lf 1679493) (lf 9445818464107210014928) (lf 1679493) (lf 1679493)) (node (lf 22542605918217) (lf 3375485) (lf 22542605918217) (lf 22542605918217)) (lf 139100905971869) (lf 136904298930391)) (node (node (lf 6641530511650192507012) (lf 141304358887647) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228259887) (lf 12886007872) (lf 4228259887) (lf 4228259887)) (lf 7121298999747529801888) (lf 9298167940976811344076)) (node (node (lf 120407194837147) (lf 3162391) (lf 120407194837147) (lf 120407194837147)) (node (lf 101716973625493) (lf 131951596797976) (lf 101716973625493) (lf 101716973625493)) (lf 1044953874766004360) (lf 9445746397716005191840)) (node (node (lf 106113677893785) (lf 3227975) (lf 106113677893785) (lf 106113677893785)) (node (lf 136902151184553) (lf 117661971955796) (lf 136902151184553) (lf 136902151184553)) (lf 16174948559) (lf 7315693645))) (node (node (node (lf 1695903) (lf 991287) (lf 1695903) (lf 1695903)) (node (lf 101716705222823) (lf 1089553) (lf 101716705222823) (lf 101716705222823)) (lf 69823216705583) (lf 52233044189259)) (node (node (lf 118209782161559) (lf 141304358969537) (lf 118209782161559) (lf 118209782161559)) (node (lf 1450033) (lf 16644104312) (lf 1450033) (lf 1450033)) (lf 15235342531) (lf 123710025195735)) (node (node (lf 4093911069) (lf 3522851) (lf 4093911069) (lf 4093911069)) (node (lf 105015642841239) (lf 138549740404776) (lf 105015642841239) (lf 105015642841239)) (lf 119860593516738) (lf 128108474425509)) (node (node (lf 15235080355) (lf 3359063) (lf 15235080355) (lf 15235080355)) (node (lf 105016045559963) (lf 139652339056726) (lf 105016045559963) (lf 105016045559963)) (lf 51133264076869) (lf 139104127590605))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1135039063399170220) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 3539291) (lf 55528088969251) (lf 55528088969251)) (node (lf 105015911276699) (lf 136354072559706) (lf 105015911276699) (lf 105015911276699)) (lf 1531272257522401300)) (node (node (lf 270353) (lf 843831) (lf 270353) (lf 270353)) (node (lf 128105521160357) (lf 11275378728) (lf 128105521160357) (lf 128105521160357)) (lf 106115691405487) (lf 122610379350227)) (node (node (lf 7895918115861830975622) (lf 141304224751841) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62125695672361) (lf 10200743953) (lf 62125695672361) (lf 62125695672361)) (lf 46734412128323) (lf 140202833862871)) (node (node (lf 10537361557) (lf 3326245) (lf 10537361557) (lf 10537361557)) (node (lf 828762948696850582) (lf 116560312827956) (lf 828762948696850582) (lf 828762948696850582)) (lf 6241787981) (lf 128108474179749))) (node (node (node (lf 1122437) (lf 139654084812974) (lf 1122437) (lf 1122437)) (node (lf 99517413531813) (lf 3408231) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723570860085) (lf 16912449638) (lf 68723570860085) (lf 68723570860085)) (lf 12617996333166656798742)) (node (node (lf 12013723795) (lf 16980599003) (lf 12013723795) (lf 12013723795)) (node (lf 96218878664867) (lf 15033475168) (lf 96218878664867) (lf 96218878664867)) (lf 9371810785588751548574) (lf 53332555816989)) (node (node (lf 101715094462613) (lf 3195139) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855234388183685070992) (lf 14630469649) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1630279) (lf 53332690051153)) (node (node (lf 4228112407) (lf 3391797) (lf 4228112407) (lf 4228112407)) (node (lf 66524816023605) (lf 125356540198966) (lf 66524816023605) (lf 66524816023605)) (lf 8707854109071898132676) (lf 66527500754985))) (node (node (node (lf 11342651529) (lf 141303419363565) (lf 11342651529) (lf 11342651529)) (node (lf 88858040197222780681601030) (lf 3539313) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 103916399665325) (lf 53332287348761)) (node (node (lf 83417800140907063963435012) (lf 141304224653501) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12684992683) (lf 10200743943) (lf 12684992683) (lf 12684992683)) (lf 106115691389089) (lf 139103053766869)) (node (node (lf 7969822190145161576584) (lf 3260685) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 33538661720085) (lf 92369177608216) (lf 33538661720085) (lf 33538661720085)) (lf 15638077637) (lf 123710025179297)) (node (node (lf 53328528793625) (lf 3440961) (lf 53328528793625) (lf 53328528793625)) (node (lf 136902151184567) (lf 139650460008506) (lf 136902151184567) (lf 136902151184567)) (lf 16040714439) (lf 7449976907))) (node (node (node (lf 253969) (lf 9445818463007429755056) (lf 253969) (lf 253969)) (node (lf 57727112224777) (lf 3506557) (lf 57727112224777) (lf 57727112224777)) (lf 9298010295745849426076) (lf 15101272277)) (node (node (lf 1237015) (lf 1153061709118554334) (lf 1237015) (lf 1237015)) (node (lf 11879702699) (lf 14630469639) (lf 11879702699) (lf 11879702699)) (lf 9445602263833815416992) (lf 9298167940976408625308)) (node (node (lf 120409073901723) (lf 3490073) (lf 120409073901723) (lf 120409073901723)) (node (lf 846776247694688404) (lf 100066832859176) (lf 846776247694688404) (lf 846776247694688404)) (lf 50033081278531) (lf 15369789603)) (node (node (lf 8265006124671624773776) (lf 3490125) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9150449853405433495704) (lf 131955623329876) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 8855446076609906966672) (lf 62129722662989)))) (node (node (node (node (lf 1204359) (lf 8523751535) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 3440993) (lf 55528357437477) (lf 55528357437477)) (node (lf 9224227824150620029098) (lf 15033221216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 121510330785941)) (node (node (lf 1319057) (lf 8121032761) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034123428) (lf 12214902838) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200686117047) (lf 122610245066907)) (node (node (lf 18143619768341) (lf 141304224555201) (lf 18143619768341) (lf 18143619768341)) (node (lf 91882494582086001678942224) (lf 12080021521) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 11953868503918561476612) (lf 122610245099727)) (node (node (lf 12684894365) (lf 3457321) (lf 12684894365) (lf 12684894365)) (node (lf 35737953558581) (lf 125356405981236) (lf 35737953558581) (lf 35737953558581)) (lf 7315628109) (lf 1044961022799544484))) (node (node (node (lf 1105927) (lf 1974385) (lf 1105927) (lf 1105927)) (node (lf 6641602578041397330052) (lf 3391851) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738221977629) (lf 139654083887216) (lf 35738221977629) (lf 35738221977629)) (lf 118211661586583)) (node (node (lf 7748434236364146507923) (lf 16846119099) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 95669055742114) (lf 1089638) (lf 95669055742114) (lf 95669055742114)) (lf 1581121) (lf 53332555767885)) (node (node (lf 101715094462601) (lf 3416479) (lf 101715094462601) (lf 101715094462601)) (node (lf 12282405043) (lf 15301640209) (lf 12282405043) (lf 12282405043)) (lf 14430101703) (lf 53332555735073)) (node (node (lf 10805829787) (lf 3522869) (lf 10805829787) (lf 10805829787)) (node (lf 35737953443865) (lf 138550679928886) (lf 35737953443865) (lf 35737953443865)) (lf 7449747535) (lf 66528037642281))) (node (node (node (lf 630801) (lf 132507192074417) (lf 630801) (lf 630801)) (node (lf 100617059377319) (lf 3424633) (lf 100617059377319) (lf 100617059377319)) (lf 139100906021021) (lf 66526426865689)) (node (node (lf 99516339626131) (lf 1153060609606910140) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906250925) (lf 12080021511) (lf 15906250925) (lf 15906250925)) (lf 106115557171377) (lf 123709890928845)) (node (node (lf 50029859676187) (lf 3211535) (lf 50029859676187) (lf 50029859676187)) (node (lf 1387141674136010772) (lf 105563317338136) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 15637979273) (lf 141302345474265)) (node (node (lf 53330676293661) (lf 3547567) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115288703145) (lf 123158187999296) (lf 106115288703145) (lf 106115288703145)) (lf 53331750412365) (lf 199018987208746))) (node (node (node (lf 1302673) (lf 1859795) (lf 1302673) (lf 1302673)) (node (lf 89464347790445215167578120) (lf 3408255) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 35738356244527) (lf 14564368537)) (node (node (lf 47832447000599) (lf 1148555359906676926) (lf 47832447000599) (lf 47832447000599)) (node (lf 11745452199) (lf 15301640199) (lf 11745452199) (lf 11745452199)) (lf 1450199766641705027) (lf 69825498701915)) (node (node (lf 981886983952629915) (lf 3277083) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 3825655831) (lf 117659019165736) (lf 3825655831) (lf 3825655831)) (lf 113813212455107) (lf 1603340847951945796)) (node (node (lf 1306066984232058915) (lf 3342673) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 34638710399003) (lf 119861129461846) (lf 34638710399003) (lf 34638710399003)) (lf 14295916691) (lf 68726792429645)))) (node (node (node (node (lf 1597587) (lf 62129856897071) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 3539297) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9224227823600260169882) (lf 139653010145376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 121510330671253)) (node (node (lf 1543675923) (lf 141303956054201) (lf 1543675923) (lf 1543675923)) (node (lf 8560118009301034107016) (lf 12885991488) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 105015911309471) (lf 9224371956933029675162)) (node (node (lf 48930482233353) (lf 141303419248833) (lf 48930482233353) (lf 48930482233353)) (node (lf 106114751783081) (lf 12482723857) (lf 106114751783081) (lf 106114751783081)) (lf 15369543875) (lf 140202699612319)) (node (node (lf 14832607389) (lf 3309867) (lf 14832607389) (lf 14832607389)) (node (lf 35737953558569) (lf 138550545711156) (lf 35737953558569) (lf 35737953558569)) (lf 14832738507) (lf 7449927751))) (node (node (node (lf 581639) (lf 62129454063665) (lf 581639) (lf 581639)) (node (lf 8412526040113757855876) (lf 3539307) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 68723570810925) (lf 972895731106496662)) (node (node (lf 46730922074131) (lf 208915598770236) (lf 46730922074131) (lf 46730922074131)) (node (lf 3020251173) (lf 16644087928) (lf 3020251173) (lf 3020251173)) (lf 11806208975238779568160) (lf 68725987057693)) (node (node (lf 119307817394325) (lf 3547567) (lf 119307817394325) (lf 119307817394325)) (node (lf 12550856883) (lf 16107044881) (lf 12550856883) (lf 12550856883)) (lf 14564253893) (lf 12986944728738600452128)) (node (node (lf 10671579287) (lf 3391803) (lf 10671579287) (lf 10671579287)) (node (lf 94300641436780481776877592) (lf 117660227125306) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (lf 14027448523) (lf 16712016101))) (node (node (node (lf 1679505) (lf 132507057856721) (lf 1679505) (lf 1679505)) (node (lf 819750800901554310) (lf 3539321) (lf 819750800901554310) (lf 819750800901554310)) (lf 139101174472877) (lf 136903762043093)) (node (node (lf 117108525703317) (lf 2089087) (lf 117108525703317) (lf 117108525703317)) (node (lf 8707709976289488486564) (lf 12482723847) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 141300197728417) (lf 139103322218653)) (node (node (lf 50031738707987) (lf 3326223) (lf 50031738707987) (lf 50031738707987)) (node (lf 101716973740181) (lf 123155503644696) (lf 101716973740181) (lf 101716973740181)) (lf 1044949476048404616) (lf 141302345441441)) (node (node (lf 106113677910169) (lf 3227973) (lf 106113677910169) (lf 106113677910169)) (node (lf 136901614280873) (lf 136352327729216) (lf 136901614280873) (lf 136901614280873)) (lf 12396716465226540220432) (lf 7584194637))) (node (node (node (lf 1433735) (lf 1040505) (lf 1433735) (lf 1433735)) (node (lf 97318121824421) (lf 1089543) (lf 97318121824421) (lf 97318121824421)) (lf 35738356211743) (lf 136904298930329)) (node (node (lf 118207768879251) (lf 141304359002305) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040452263) (lf 16107044871) (lf 16040452263) (lf 16040452263)) (lf 15235326147) (lf 69825498701855)) (node (node (lf 2214830107) (lf 3359007) (lf 2214830107) (lf 2214830107)) (node (lf 105015777091751) (lf 11275124776) (lf 105015777091751) (lf 105015777091751)) (lf 113263389532354) (lf 13134568226422339960868)) (node (node (lf 15235063971) (lf 3473749) (lf 15235063971) (lf 15235063971)) (node (lf 1414163272302936090) (lf 131955757547606) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 14698569923) (lf 132507057823917)))) (node (node (node (node (lf 73733) (lf 7449927727) (lf 73733) (lf 73733)) (node (lf 125905424130211) (lf 3457381) (lf 125905424130211) (lf 125905424130211)) (node (lf 35738222026781) (lf 138553766936676) (lf 35738222026781) (lf 35738222026781)) (lf 990909030104334484)) (node (node (lf 10403094675) (lf 140754200232120) (lf 10403094675) (lf 10403094675)) (node (lf 3154468899) (lf 14362386518) (lf 3154468899) (lf 3154468899)) (lf 140200551833775) (lf 1810525)) (node (node (lf 84628054252200188107210760) (lf 9482770504547611443392) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 132503030833321) (lf 14227767313) (lf 132503030833321) (lf 132503030833321)) (lf 15369609413) (lf 9371954918371161129118)) (node (node (lf 4228128799) (lf 3178801) (lf 4228128799) (lf 4228128799)) (node (lf 66524279136297) (lf 116560447045686) (lf 66524279136297) (lf 66524279136297)) (lf 15906513101) (lf 66527500755045))) (node (node (node (lf 1630343) (lf 13577312605488510795824) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 3441009) (lf 56628003282983) (lf 56628003282983)) (lf 106115557187765) (lf 53332287348821)) (node (node (lf 29139004497941) (lf 1711436585126035516) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315365933) (lf 17046741118) (lf 7315365933) (lf 7315365933)) (lf 106115691421881) (lf 123709890977997)) (node (node (lf 6789122479188201341064) (lf 3227913) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12550824083) (lf 16912449553) (lf 12550824083) (lf 12550824083)) (lf 15638077639) (lf 141302345490653)) (node (node (lf 14966579351) (lf 3309887) (lf 14966579351) (lf 14966579351)) (node (lf 101717107974297) (lf 12483084346) (lf 101717107974297) (lf 101717107974297)) (lf 13893198023) (lf 136905372803241))) (node (node (node (lf 1417373) (lf 9445818464107210014896) (lf 1417373) (lf 1417373)) (node (lf 57727112241161) (lf 3391869) (lf 57727112241161) (lf 57727112241161)) (lf 7084401006900703232156) (lf 123709622509721)) (node (node (lf 7822122132367603810436) (lf 141304358887615) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449485359) (lf 14227767303) (lf 7449485359) (lf 7449485359)) (lf 9445602264933595545776) (lf 8265136760400524181660)) (node (node (lf 102814874558611) (lf 3227927) (lf 102814874558611) (lf 102814874558611)) (node (lf 103915996881045) (lf 136349643374616) (lf 103915996881045) (lf 103915996881045)) (lf 1663051) (lf 9445746397716005126304)) (node (node (lf 123708011454621) (lf 3162443) (lf 123708011454621) (lf 123708011454621)) (node (lf 136902151184537) (lf 119860995244116) (lf 136902151184537) (lf 136902151184537)) (lf 132506252353743) (lf 7315693613))) (node (node (node (lf 1695919) (lf 1040487) (lf 1695919) (lf 1695919)) (node (lf 128104984289447) (lf 1187973) (lf 128104984289447) (lf 128104984289447)) (lf 69823216705567) (lf 52232909840411)) (node (node (lf 118208171532435) (lf 141304358904033) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416622121) (lf 16912449543) (lf 35737416622121) (lf 35737416622121)) (lf 14161633475) (lf 123710025195727)) (node (node (lf 4093878293) (lf 3178789) (lf 4093878293) (lf 4093878293)) (node (lf 100617327796375) (lf 139649252048936) (lf 100617327796375) (lf 100617327796375)) (lf 1679437) (lf 130307497681093)) (node (node (lf 15235113123) (lf 3359067) (lf 15235113123) (lf 15235113123)) (node (lf 138001528627387) (lf 123159932829786) (lf 138001528627387) (lf 138001528627387)) (lf 51133264076821) (lf 139104127590573))))))
set_option maxRecDepth 524288 in
private def p2464782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24b6036892d12ad04466558110997b109c1fa4cbb99b2344a626c8f11975044e2f88d7282232a7407381130221263e1c6889e82271984089496593e62984506411382262a541c688a1021a1f0c542839d07522a3468c8a88822729ec53a801d07320e941d78a8d15122a1469c8ca5049e093462686370c6a17140e0808082232a743308113153a044454a898f126626ac65e411182262a7408880e7004a008400f8965153235542358d7b157a345455281d10242258449789f30c161ac43508ab9154222946734d5592ca2a646bd8abd1a2a35545524d1594f629d438386350c7221ac47588e7190e06cc68a4d55804a008400f81d1024225844b1892f126227cc4e3860b096e1a7c35886a108322ae46aa8aa092cb008400f898f1266259409081d1154a33d46be498f9136263c6c48d431abe2a32089c113153a044407380250042007c6bd8abd11f623c45528ab903a204844b08963125e24c44f98a0f1ab632546958a989ab71ba438887350d4a2a82089c113152918961e088a0822318940884d599b0e36526abc7f500c9344622a88d0822304446ad8ab4932324dc4c841118c7a044454a81131966355a089c8fd1af904460898d11151a04446ac498d94a226326acc63d1b1104466888a8d153a044c08880e7004600846b1846b1a722a246bd8abd11f635645528ab90c9a10c454c8351192a26a438889311542298c6624d63804600846bd8abd1ac6356469c8d97157136860e082f50951367e1e58d9d8f8622826cdc3511b33364445c4d97951210c425b8d7906a1365601280230ee5364e290878a9adf1fe46b74cfb891e33ea6c8cc4f1351363e3e18a849b1b313c4fa4d45890a35126a8c337093235426c5ca9511fa32ea6c4c0250046007c44f889b07960f1c3cd87bd0f6e2a1454a8ab115520c2c13a87731b0f35c44c54d5b953a039c6ad8877157936166ba89609b070bd40404d819262283a6bfc3c1113d35f655e8d7b90fe2ab26bccd751389350e011801f0f361f0c6a14d7787a6227a65ec023004232f26baca61134d35ce37e8634997b32f444f4d5f8cc2357a6b8ca61143535be3fd80649adb29544b3ca1512cd35ae32b8d009ad31ef444d4d678a3a18626afcd5f113535964988a4e92d729644b54d638c7a23846ad8635156a17a447d8a990c9a2a926b0ca4f14a2271a6afcaad0f8609045424d5d9a022a126adc64f0ca22a6467a8aa49ab323d44788aa50ca22ad26abcd111519355645388d09aa717c438886969aa322b42084d4f866e11142084d4d8cda22826a5c7e50f3a1dc26a4c455077613826a3c44b0821351619b83849a8709c45424d41954a23ec65d4d3f920e0f0469ec673113d34ee29180649a730cbc1e083849a6f108445c4d359266263a699c7b7113534c63ff80649a5f14b431b4d2d87ba2272695c6b10c1534a60f982ae9a4f1f0c6744d2587860e22691c5bf0aed34865268d1f94c2297a68ec65d122a226a68dc657114134661e38a75003a0cbc6528cfb05ea094c00a81f106c20d9422984c301be345e32b889e9a2b197447d87070ec218e429f889a9a27009401086069a23221c5564d0f8cae226a686c3d31139342e2f486369a13198444d4d078f863342682c8ad09123172681c8a70d2d34063e18cce99ff23ec67ec7c3113533ee19783bb070933e61e18cf7891e0e2267ac5e90ca633ce383863499e324042724ced8bd633b2677c7c3113933b635e869699d70d344d7c937135d33a633088a299cf1c444754ce588ae0192671ca61134e0d32670c32f077a0e1a66fc93513f13376484889e99b7287c52189f699b30d3466bc9f919ab28544d64cd394c227ca668c6611141333e1eb88a0999b1dcc665cc69135533265368a6a998f1c4431d4cc58d4a22e2661ca75003a0cec19c801a9313292c4c44cc1921232fe1e3889c997b0f4c1a68a889977220455e4cb9996a2a224dac939136932de47b88cc996b008c010834c99670f1c44f4cb190f22ab2657c66d113532b61e989131139277652589dc995722145564ca984822ab2653c5e90caa18da652c32f07820e1a651c9111135328645288f708aa233a64fc427069128965368a24993b16840324c9b91f619dc44f4c9981a6186a64bc45100c931fe2cb8c7e992b17a432b863499270b6c1524c9193be29644e94c8f8f1e1e342d187f700c9321e2e38c86991b1f4c3e54c8b8fb61f22644ca5d145b29b45164c8785f20202642c8f911cd320e2cc82c900c932064068c0e98ff16644664c7d90e6100434b4c7b8552104a63cc76710e931de4108c7591e6239a639cb5701862e3262acc55000d31c6058860498df127438d88ee98db065c2084c6b82d21a5a634c933143d318e003821318c5319e3658064929f23c44754943929e24a602889291285248e491800698cb001c631c051124629644a04c5f98be2532630c8f111d1317e52c89e898bb0cc421f841098b71f9462cc431116d315e29585750a053156036892714b6253a629c94f00d9314645a8c4f9262298a626c5f30bea006a625c0fd0c6d312606c861c988f0e9c5ce4c45973a310e1d88b669883148430c4c3f872a0e6c5c24c3d98763074612879d185530ee61d8c190f46306a61dc79f0f52308a61ccc3918762f743228be09877192c3208bf098732fa45fc863f182530de0b5800900c9) (q (ReplayFast.packedGroup 6 0x35a2732c5050c39398e50f88749cc308443b84e5f80ae014c7028e570e0e1c4436f4e5d8cca358a72dc9051cb31ef46844e579c9a2d1272ac8831689394e3268e3a9ca3030c1a64e4f8f862c32726c87f166926c652889b09c971edc5984a2994a228a2724c34d0c021dca723c0fd028d39160298a7f01fa040406f4e4380aa29fc0fa822e943f005400b876893e7287c4f94d8189fa13dc2ab4a4f9b02293a720c79b0a4e024c04687b70aaa2cc42828e3f84221dca71ec30b04e538ee0e887349c730abc20b4e3780de2b1405481069c6b227c25f807100de112c6bf84a29c670c2c41d4e318f7a2ce2717c1f710e938b670b8b409c5717e40b54e2987960e1a713c3d7113938964408b249c4719b459e4e21914e1b044684e1f9b6a323270ec5770d39386e45288f3119d386645288f31199385e45288cc9c2b375459e49cd8ed221d249bc9371399384e4788e1191022d12707c6b10c0a38366c688bc9c1722b44744c4f989e2872704c091011e22244408b15168a123c47e84e49c0f0f0419783609c0b37bc5924df79baa37dc59e4e03812202341e582969bef37bc6fb425b84b612d2700cb2d1bff1ac445a4dfd865e374a6fdc333066a006a3eec7dd0a1a1dba6fcc05314fe0d841b4833501bd37de3308b249beb1f6c45b4df391122c526f8cac114f6020c05b80c118c937be4428b349bdb10641b04deb91e223326f4c8891649379e0e580bf0235249e52d89269287250c0364de5857a0ae425e4de390f22cf26f0c1c908ee12ea6efc3d7052d37763e088669bb702fc1a54dd98186181a6ebc41b096d375643c8b34928325040284dd390fa2c526e8c6551b7d373e45c8dcd94c624c44d4834a98a31f546288a4e9b9712242714dc9818618126e3c8771689371643d8b3c924b19cc59e4923924a248a6e1c65b164937063ed88b49b7f21ec5924dbd891e13926ddc431117136e6061834a9b6f336c3014db5853a0a8c341868102a2055c2b5856518c936c61088db119961dc26d9c47311b136c6061821107520d324efca5913bd118e27985950a491186231805f08c10dee0f8837b06c936be2f586969b5b234446786db1add36ae053810499cb11646724da98b3e166c3c54da787860e0a6d1cda31b4b1b543fe88cc9b4734c446688cf0dae33926cbc8e711d6124c6434d958b4a019436b88089b1f19843398bf09b1716842924d87811e024c5928b2d0cba1d826afcbf30f3a2fd26aec05500ae024c40488669ab7115c3fe87ff18ce01946acc45911a1115e46688cf08ae319a6a1cbfd0cae2fb26a0c8a5114e30cc3778c069a3317c434e86930c760294366816a8a7b18d429e863a98cf1b346334d0b8922208c4764cc3904217744324cbb891e22944754ca987b607840a34c4d8cea1d8255cc86f0c392a1632c8d0a94e7145c3c74a1f925e26ce5068734934f092c149498f849a0e1a499c87307090ee638283b78a5e18e21b8c047028d0dbe375873484df0b44032426b808e0512088c3d91139000655a826b000204445408679131d00061358ab500020e340738023004209bc1b88a9512122ae41b78a8d1a8a2a44213834f135624cc50f8a9886e30e8c6c7426f871a0dc2078c66511410006544826b156a00046c5838d06e2224c3cd80e70046007c4d38a8d194a08e43de8ab101e209bc54240f191263402000c26b0222000453983b906de03c41db895d14b226ca1dccab504d60e34544837111261e6c08880e70046007c0008a73134e2a340788ca512ba08e449289b307721ef4558826f861609bc4c5892f14362a663cd87b71ab5269e1cb8d5c86e304446b98a8084d72ad413581111502269c54e83711af9269e0888a810cca227c0888a810cca350c544802300420f341f08a8d150a0d344d3892f1316226c011801f0f3632a249ac7b7114109ae55a89351a82362c0888a810cf235646a18a89004600841358cbb153109ae1358a8d1a32350c54488a1189a1c9401180211572357c21888f906a2365c55889a90d3e1a944988aa114c617ac4558c5b0c322aa428d877b198621d2135cd191a862a240118021069a269c4d4892f1262262c4e28a6311062af447888f904d62ae455888a1150a316c3dc8aa89ab3346431e88a10f361f0c3de87b7150a2ac45548aad1b2a361c6ac4d1982222a041b8c3cd11122a32135c023003e23e4558830b04d60dc44788d19096924d655a8a9d126a044454086651a862a24450879b004600843db8aa91b2a366e50f893313560d326afc4af0046008455c891d0862357c66583509b2f008c0108d9a926b044454086651a862a24073802300420f341ef83e1151a2a54542834d134e26a44d6892f126224d44e28a6313f2365c5528907122223ec55c8ab1157a10c418584790969365e01280211b2e325431a8a990be218243508aa09b2f220c55e88f10e222ae455084311989350e0888a8107b2350c6bec679113d350e0738d7d1126350a6bec111150235ee1ec8d738cf222826a1cd011a862a145568239048232945464d6387b2227a654cca904e13566011801f0f4a0c2c13a4d438f361edc6ac8d429abf1e6c3d88d5a9ab335645544d5b9b2a2aa26aac7d5116d34ae333861a9a3310c455c4cb184560d82088c11119622ad268ac65b0c71339e01280211a5532ae198843f06c1255e1e7832309b9) (ReplayFast.packedGroup 6 0x22dc788cd1f1479355e28f878a90071fdc6ab48019002018c4014e63815a398a787c30d00da25344cf49db94b2276a786c7ab1c653c2e785888311122ff2785cba111022ec2784cb9b11122eda783cc291e0b22045fa4f0380c2017c4024f018bd61b1c4688daf1dff1a4c16a818918fe0192253c1bd03823252252c4a700f612920beca63141e1adc45c817d0e693bf617982ae9df71b6c36c8064850f1b5436b8064850b0a1c142855c9df3134c26183829def0184031845e92670f3407e8933028e150c77b889e926706340f381b5036624cc31a4ef78c6e18e44398385070e23846d04ef591f2226a779c63f0c053bc61b283610326037a777c48d01f20e12776c8ab115e2f1a775cc0b115a2ee2774c02d0f1d3b9e47c8e589dcb1efc7134ee3843e1e326c1c03d1b053b86411849b11d13b7e18c882310c93b76014802d0c393b6e3d887929db312844754ed7859a117a76ac5e90cae186a769c2111d9e3982768cafd010113fe34b869909fe15da4a6ca5912993b3e66583489d9b13cc2bb4ecb8cda301a764c029032635ba763c029005a187a762c8ef11ce12244904ec38c06336c3b94ec189320e2a75fc8f11cbd3af618588429d772c747458b449d731e743b74eb786ba1e3a6f7cdef0c1937ee53f8ac51bf538e63368e389d6b22d4759cd8d0c0527d652889f49d63336c3b74eaf866e21d2754cc4f0ee128765288a1c8c1b2c946ea8b3d0cc201c43068dd5167a395c4788845114e043c03988e711361ef4414496394a2258a739c4a311dd361e47e889e8c1b374c5928dd5167a21142f8810f0d3e183439286bd0cba361c59086350c6639cc48a8e4516122c745a0805500a63aa458883c1065e0d8c1b288a108ca22bc43a84fd0efa3ab60fb87689d5310c40618e3f874a37346dd460d96822c946ea8b3d108a17c4087805314fe015c34f86e70cae32543198e7302023a9458e8ea9168a183406e861d0a7238fc450460d908a22ac59285f1021e375459e863300de014c03980571afe0cbc306887502d613f470e4eab8f622282754cb4111ae195c7398b1d0be238fc753c89f11421ef448e4e3f966a014c53f83c107962c4406e8b0d1b761874531850514a238e450e8b310f4238fa752ce8b1cad3a8e59686bd16413a8632d87609d3b01bc0298e99815605aa742c32f10e938d600b80a51c3921164228e149b870d0443a48459d0a370c087805500a63a647268b45114a23ac44f889b1cbe3a744228b35119e12fc71a845f09323a7e4438b149d3b01c403988291cbd3a6e72089c89d333a1474bc8f11cad3a3e6b288909d0b043c0498dc3011e014c02b86e30ec23a066ea8b3d1ce323ec72b4d219a42224271cc7b71c71397e45288e69c83290c5204e398a42024c046855c9c470cd443a4e1b8fe6024c04889050f62219a6e8c5e90c65370e6e88e1b1b853356526889093f327e466a834a9c373744492c87b124937ce3d9886692a325440364dd180a6015c36f8dd11c4537a644c84e499771fcc70d4a4f83a21cd4527889094bf23dc65d4a13942a284a497c92f14be39e2306c60d0932374e7388b149b7f20a44774a1b8a2a18724fec7d30ee124e664487ca92630cdc6e94723855e104a313c01702d23872306c8ad021e23bc70a807300e223e4414410f8d3e01bc56286e91cbe286c59287231b7e2cf46f98b1d1bd22c5408783c1065e39ec584860d0e7e23845968d390c8e3a5c0838a0d01a624bc1b18a5f1d1d18366f48b15021e0cbc6df8b3d078237cc3918e5f1d02286c039807100de01540298d7f0cd2184c306871d06c60d94455868b08ca21d424c81f71c71043e6f48b151be61c8c740806f00aa014c5888469021e2c646a8833709321a2c0b68015115a01c402a8115855e103a087ce81168237cc58e84311bd22c546df8b3d1cbe3a1459c8a1b164a1ba434f8d3714ba297c5318939125e24c44fe89c5141a26a450e8e99165a19a439f889b113e0e341e683cb06962c24586830b1c8212f408a810f0c4d3a66047808d1d361cd40e88b090cda3a6274dc08f011a18f43238b091d330f3445081490f8602c458683a3069539ee047808d1cf53a5e047808d0e6a07445848e7b8cda0f6473d4e9584061dc2749c7d510753a261e98e889d2319b444f4df394362c943918dbf167a3a2c6f94e8f88323a045a08e8d8d3e22e2745c8fd0122023c24783c709c93a26048808f09ba23842734e87884e22e2742c7231d0a23e459e8dbf943636fa742ca1b164a397c43d8b3d0f7a32ba6f4ca1b1bd13a0e4978a5f11693a0650d8e5f00e601bc36386d10e391c8e50d8e5f00e601bc39086bd0e4529ae5358a6d147539fe19884109cfb0cf41574e7b81b2052273cc7d51169286e50d8e569cef1cd445c8e759a3e2832739c08f011a03f4733c3cd028d286e72f808f011a015c02987070e221b8c7338e71162a286c584865901fa051c1e68e14943739c458a8e15167222943838b2d00e601c44788657113e0f1c1e58b1d161a07441858a1b105223a250dc8f1113e0f2c58683c7163a226c3cd838d1afe2c44452805500a611ac24c84bb0f6e117c4e28b31119e24bc10887d114361dc2738c887166939be20c87d1119d39960588e649cdb11ac41d880b11d139ae06983669cd303f45424e679c2a014c02b87070e221b8c4798e5f0cae))) (q (q (ReplayFast.packedGroup 6 0xbdc1004fbb9bea30727dcc7ad149d3ede01f803b0c6d3ed60df81089f6717042be4fb183a21cda7d7c5c50a653eb64418fab90fe2ea223dc47308f62e727d1cfa31f531f6c6104fa7901a1f227d2c1bb02d53e8e3b78c209f431f6c3b74f9f8ede279a7cec7d50fb6306a774c02b1dd13e6e6148f99910e2ec27cbc02b00520d927cac33310e93e4e03c80750e413e460df81069f1f14742aa4b058a2a155257ccb0515f13e363d587af18393e2e199887503ee0d827c4c36306d20ccc1184f879f0e2d9c1cc8b469f0f0ebc1cb8b4a9eff05ac34d4ed3974e2b745c04b05960a2fc43248b569c1f368c37186189b4718740ca86189a9f0cd42f788749a8f04041c24b058c8a19445a94b01942a191452c4ad1802a0cd45684afd9d0e22d43f28b8e95f3304c5fc864716bd2bd621387e515ba2bc66c888b695db0d0401d803d07112ba6030816a95cb2eb450481f907052a8e0f98aa295c32d241e68b8095bb084464f4ad98f3a2dda56acba7079a2d62568c0d3159b0d941b182d104612b261d1821106912b16236839709692b0e3368934957707441d784bc95470b141174a7d841e1dc253cc7371482210a53bc7a11da529d631f8e0e94db243c6d14a6191f63dfa313c8af0c4d006e559801a94b32a7c52c4a4b9536292a524ca971491290e5478a4294732aec51c4a15954e2852504cab71411281655f8a0494032a2c50049ff950627fa4f6caaf13d9279e55589e693c72a1c4f149e1952627824e8caa313a1296e4548d46939f12146a7408194fe02024e0ca7f139d26ee53e89c08073009c01c402f94ee00ba00ec01d137501260138048808702140214045810a0112021c031008501160188044810329e4040401380260202008c0110101003e007808080372be400d4a5995ca006a525cae10035292656e801a94872b5400d4a399602006a50acaed0035282657e801a940b2c1400d4a0195a2006a4ffcac9003527b657a801a93cf2bc400d49e3959a006a4f0cad900352746574801a939f2b1400d49c19586006a03bc077003501d603a801a807f00fc00d403d807a006a01cc039003500be017801a937729d400d407980f2006a01dc03b003501464e08050930f27044c3406d941201b24dbca0913c5251e51c8946925728e4495499d947227b2003ca4b000d260e525898292bf292c4af49599496256249fca4b127d266e52d89e0932b296c4ca498194b62602445ca591115264e52c899292bb29644ae497394c225ca4ccca61140125f653089b692ab29b44aa41ad94da06b24bdca6d13fd07be4e781ee8307273c0c14977939e26ea4b4c9cf12d1164650a859092a728544a94975942a2812277ca4309dd0b0652182c091172924445459193ce1642277c9d109dd0b064ce82c092e72664160497193360b020f7c97d03dd25564bd81ee835b25dc0d6418392ea060a4a9c9730305252e4b8818280db2554036494792a601b2028c94b00a125164a280509257251c02840079256001a68cc8a71a31398e0558e629c6b17e471a46278bf2189a6cbc03f1b2d379e1d28de686f70ce41bd4d5d812235727a4c3e11e913cf61f08f3c9ddf0f147774d478662351a7c2c7a11cc1342e4808d0a9a9f22a46a7430f81120c3a0e9c08703a50c36044830c8433008c10c42158046085210bc023042d03ce01980f2848f00d41234249806a0922294c0370a51144601285108a1f009428745d58116175263bc8a518ed010e00f80428baf022c2eb4045803e0112063c021018d31f64368c7c9f071edc6684f7192123dc26d5c3d31955362e0168d8a992700ec6d54533807e14ca637c8ad18dd179e04985e681bb00a406e40e18052038206fc02901bd038e01480e2864f0244193432581220c92195c09106550cb6048832c83c7023c0f141e9811e07a2024c03900910ad615a8c9283cb023c0f24c87807e321a082c03b0209041e01d8106821300ec0844255807a0952085c03b0215039601480e4865302441944237805608da0f3c08f03cd095e01e825684a700f41294525805a149211ac02b046908c60158230846700ac119422f805608ba793c08f1e4d3d160148f449d9b16547664eeb9dda3baa231c02d08c53e063dc88a09eff197444f4f7d843a089c1574f7b83a20e9425b4f79832e1b9c7bbc06308d13dd62e485bb10c93dce42f85bd10cd3dc64548f4a9edf21dc5f44a33948628ca7b6c04702913dae4438be494a30f7479249a994a226a2517ca61145d3da60c284e09ecf22245ee4f658a2e140a7b1c51f0f253d860dd8410929b25340364f5f85920aba7aec70711d53d6e35b843911713d6605f8439069525260288a0912913d5e3528bde948329045218a109e273c4c41c4927924e001a7aac69f0d253d4e3528e7893af292c4eb4f5180f60aba7a7c0b106953d364f589d594b627527a5c445119d3d263e18f478cf2228a7a2c09f030e038a7a1c2ef055d3d0616282ae9e7f07ec0fc840e822b21a4438876702293cf60238679028d3cee35288b49e7322245cf4f37858a103a79ac80b11dd3cce435863498bf175c62f806c9e63145c3c54f2f8bca219a796c52d0c653cae38888ee9e5317c443a4f27835e06140f24f258f722272791c7e51e293c865f68f1f90fe2f9278ec88517b93c6e48a8f198f86228a78bc9170bca219278ac83b1e27) (ReplayFast.packedGroup 6 0x1dbc87dcf0d1ae228f22eac5d521f627aa0e5c435039612f22c3c8b7116a10d42198587222529ae6d98a6b1e19134636888cd11a20b5489880650b3e1d643b184d122d306d40f15131831e064c8985167915a126420751658b02143a7a5c86d1e95458e5968011001e2852631c20b18c545862508106a2bf10dc3f888b6a2bb0f041c1515b884e1aac831515991fa40e28abc9031eb945560db8104a2a706ac6295151816a0d2a7e4c913211934ee30d861d032e34ea64bcfc9192d453e0238558a29b0044009803aa29707840a45149805200b431051478ce624441e39074a28b19a465951438bca1d8a8a0c32109c544fe04e80dca1031ea45ba4cb58faa3c52540c91520010006010801f000232d48408a80a27b2454659513b8fca20e289cca5d12f61a0289bc97714d144d618184b4a26707843ae4db9874a36e2898c9070da218843b18547113544be4fe8bd0a25b063406e512b85aa117a894c5eb0d7a186a4fec7ab13f9449e20c8348a24b1b5c4685123922a44863398d3284e300c401a8aef042209c288fc08b01122102698c7fd1a61447682e8211165d445e50e8770821f445c0478093021e1d8a88dc6d1223317a430d5117811e024c3b049fd842227f288ac8a71ab5444e2ea89ef80a227ba888c7d30edd443e3548602a21b0eac1d18bd6a043106c810510b8fa2234a884c6670d7a17ac62051078d6e10ac45c50b9867242e2882c42922071fb445b51018a0a3bca87fc3af03a212ea87ec7d9107543ee53e8928a14b11cc85250f98bd6432a87bd0931d0d2ae633687b70a422ae43c750f5927e2512879c14b0d3943c629090ef8bd2195430c50ed8bd61b1c30d50eb8cf224d2874cd1f1aa9439e3db878ca1cb364474350e3875236e2870c63d1141437e45b86b10faa2f9a86ec7bd1141436e18387ed107543663cd88a09a47325476a809d1a4539d67438e750e65435e0458fd2a0d30e948344e6781fa199473350d592f6282a869c3a91bb6406c49450d188e6404e20d9012a19f16e42f350cd9f4a1a6a865c66d1881348e32b85eb1daa186485b80dd09e21a540308d2292f325e434950c9a0ee41c2863c5f9067621d2860c6a72181431623990c388363dea860c1510d0525e60dd869a83a7074c4a38978a17f3b3434d50bd8e72161c39a50bba0562d6a85cc251070542de0c3809f01b942d64be89c4a16719546e850b1830e027c0b590af89e6165403e85769bb710946ed50ad8c7a192c61c8b5f0be240aa855c7f114f942a623990a7884242960e884b6a1472c44007801300222802850c7db171d427e68f8e869eaf1ac47ab509d8a4217a430e509b8322052284cc7a10ee5425e00889e2a12b0044504509394ce42465098734950b1964542508f989e22da846c7b1197d2a1607e8385150a0e2419c833b0c3213c401e508b878e2b0a844c6570ce22d4a843c5210f254216290861ca10703f40a25081935a259c08e507f8692406c83ec20518c941ee28d8618a0f317c4332902aa0ef02f430250758f7a228a838c94d20e2314a81ec8a70d8e233446885eb207a3bfa839c8a711a2233c3ff8c66a0e3250428389268d5f1abc819506f8cc218d204dc09b01e541b6282878ea0d725346298951000e25043578506a0d3106c82650678cf234ca832cbdb08da2ec2831c9f90c094186332900aa0bf203c615505d810a022413a505b82961a5a283c5070c05416607e90578cc618d222bc8a708ad403e5478a830cf2403a6acc8a70d9a356282ac0c320a72a7c541903987be40e2828c6610ab9413e41d883906023f4a826c0c31ef635e41a5504b8836072425b5049884a411e062834aa08b06d427150438026003c01e50418a42187a81fc7e70ba620e281ec45919ca31fc2d1869b207a187a77fc8a711a2233477f86969e0317047664ec7914e1b1c46888cd05aa17ac7638f012076064c0328c7f0d3640f604f8fa4a07717ac363866d0c3540e6332889e8d5f1acc35789288c17335c30550378186336481950358cc2227a819c64d1b9140c65998af3128540be3de8c2e9ccb35c46ba87731cca0d32816c5e90cb240ae07e8634a053106c1a550278cb21862812c2650969408e3c7878b05a608ba810c30b0969407e1e2901d81fa0e1280dc423203308341a4501786162aea40dc81b184540560cb86dea0270c2c1d184b4a02325644b6447d88fe11f44a1500f913e0f1c1e68b4e9fef083c20e8305053a3fda806c67120170f3444f500982ae3192800c6712001401e04580870e7140161e68d7ca00730345f986eb18012ca65948013001e00444e8500187be227a7ffc97b145a36d43e54ffd97da22045ee4ffb91022fba7fccc2111022fca7fbc7df05813fd61e6889c9fe70ce41294ff18d5e3fbe28686029fdb2e2c3758b889fd72f845ef86eb17b93fa635086049fcf27d45014fe59fca0ec41d38b649fcb2dac1d58b849fc7106c5644fe19fc23f8c5ff86f917e13f8e37786f317dd3f8660b8bfd0dd6302a6a0cd4118253f7e60986a5180d3f7638c871b00253f6e2dd85c50ab53f667db84fd0c6d3f5e236842109693f565b587ab17a93f4e2e985d112853f465fb8bf51f9f20343e54fcd8a8a152c4304fcb941221f45214fc981b6114c1b14fc78fb62e9a7e2c1bb02d93f0e60b86a518153f060da81e49f7f148c3c84fbd85e6)) (q (ReplayFast.packedGroup 6 0xb48f987930fa20034004800b23c22adc4f6880d151e0f2c1e389e3152e31863d2830b18c220ea921c93713f531860058009001a478455b925114020e8c630846b13da2a3c523893720422784920c499241f21fc55f51b385ea094a630d20f152e20bc84691e1156e2a3c016800d0016002401589ed101a47cc3c9878f0fa221a48d98c6107964662630c00d0012002c4f6825305ee21fc6308abea36720bc0058009001a49445008a8f06a60e0c1c5838d079a0f2c07389ff13c60c2c3d2883b147e258c920889b120e46ca920c63d0ce619b45538a9b03a2030c08d51f3a3c247ca907d08d151e478455b835300b2002c00483c712120e0c1c28f25113e094c03d82e909ca04b4083865d03c942368e88a8f23c22adc02d802d0056483c55988f9211a1ec444e878f079621a4920849f09420c9404091cb1eea3212907d20f08d6492a907c00d0012002c8f08ab7105e483c4f6879b249e278c51c87d524a228045478353005a00ac921879110d220349298a49078e23f41c188e924ab0bdc1295253861610c478a5251951e0d4c014802b07820d92907c05b005a0174015920ea49f2a3c1e58f250f72493647e9198a4970024005800d14721f5441791e1156e2a3c1a9805b00b200a4015848f09322a5c2328a9306ce280462c8a69126e404c54383cb0f724662924c4b5248f22dc922cd1f1389490e02d805d100d49064348a8f06a6002c47488eb2396208c0df923f84a60e2a91ec901091e23a291dc80d1075484e31e800d0016002454f8b010c92484c54152398e7616b42eb5237a122272a547ca8f110e2aba91ac353005200ac919c44b06cd475e38591d6a4631aac45c522f8d56181280cc42d203126c624d840e86e71ac4743425b871e298c53489a9136224dc1a4825b06e548b64e28d1f1b7548ae1578414a0fb083483e5047885e411a6ebc38f08da375a8edc02d004e1f048ed4edd94b217a432a8edca45310c4913c0c30d621934831522585e6105a911c657240d27e6061864313f23722910c8a911a1484690f8ab30f7a484290fc7e5117d4876336921b80b200b4014805d0c3a45242f586e2a433244c83a52178ce6228a90ac80f1919440e04c8158886f10dc881521387b6452a908c02d004e179432d855ca41f201c3c9520d8bd6187a905c045024126f649589bca41300b4013879b23b5481e2f48edca40b1ae445a514b8052009c8a552038b664806276856ca3ff131c3ae51fd90d6239a21dc92b137a10ea8fdc6b11cf147e63378140a3ef1c3447551f58186456a8d7c07b235d47ce3db8ab6a3e3221c4f651ef85da0c9a8f6c46b0dd223ba825c471209547ae47a8e5ea3cb21cc8f251e98e0223aa8f3c24f09160e228f2c65f0c690d4e006800b00120d4c8f1ca0923c321e455751df90f227b28eec93d0085476e2f2855ca3b31c2c63b51d78e1a02028eac8771411472e4118821010146a632e91a3922a35da774c7c323310d4e557835315160cbc8e543538012002c0068ee914720d4c47891baa333016c013802b05260a5c174832886a746a41a98d08a32f1994829c3e1113d0d4e3cd8009001600347748a39235221b433087b70f861ef444f8aab13c627b400d838d0422414c5118f850fa2233c20c835306922a3c8cc89ab04822a5c69a9055861609b2829c38d2352465c54d8623132226bc1a680c31506414c1e68a97151e0c2c120826c9dd346a48cb8a9b0c46003400580091dd21e6c8d187b70f861ef455589e313da006c108887f0fca1dc455f8a77144610c44d78a49069a23f482a51d391f6474655f91cf90fe2aba8d1d1a90cc20e348d4800d0016002444f91a315064734547838f149245648dd51cd8052009c84151a3801a002c00483a5149223f48dd4ee9a3523ba41c68cd09dd321c47748aab2352465c54d802d004e003400580090cc2157444d88a113da468c0618a83079a472e4438a8ea34746a48cb8a9b10e6003400580092346278c108834d110e26a45218a63066e0dd454986351d0e1d248e551a3a352465c54d886d10e60034005800907c20f741e58a9708620d2c4d48a6323461a7c35586b113a22a9c37e869722aa044a8e5c6b1154d472648891c78f7a4702578caf10695471653188b6a38724548e0c673113546fe1858ac4a37b24543398d76a3772afc8dcc87f13d946de10887ab0616445c4e384b486a70d4c02d8059066e0f1c22f51b5829205140d881e6a36700b4013805d219f1564867855ca36318fc4f9c1d113e637228d7c07d105146b647e8a48a357122447e88eaa3532a7c006800b0012469e44289eca34b41dc109820b018a14342858c64a347003400580091a6e27841988dbb140146864408a9ea33f220455f519d8b821a6a8cdc67902814666005800908aa11141a0519790e6195c76e5195836a079a8c9c3d91af946463299118a31f084c3b8518d87b2462e06c8362a313018402f8808a30f1ef42ae518589f616e4299518388b611740324c9d919e233422d845d193909be46788cd0f1a065c1375181889a113c77d80650b4623328bfcec70d8e2344466844d089e168c032517d88d610428bdc6a1206545e632180c313f2181a8bbc5e50ab545d62788532a2e7190c6e4517188220b1c20b516f9cfe10541788f5ea2db08ac3c6516b86161ebc42051318422445a889c7ab101e) (ReplayFast.packedGroup 6 0x340058009244646ec54d89ff00b60ea41d28aa7150e3c6c5244027871a18f45478029004e00340058009074e0eac1d68a49150e2a0c8419212805b2abc006800b0012478c3aa802b0c7a2a3c006800b0012016c553802d150e0f2c4f691db0f86466480788a280b72a3c006800b0012193431f8a8314b20f348dd402d805618f4671802d155608443aa802b151e00340058009079a0f1c4ff8a970c86030c52c89ed00b61e844c589c51b363e1484c87d10bfa0d344d48a631566484451c89071cb2006c1858275022e12f2559c00d0016002420c841b0862278451c88a9120e233a3aac02d155600ac31e8a8f001a002c0048a4b22921a7c3aa8a39160230dc45a8a6323c22adc67183cb13c644c43d592091565338e8e9889e986f0024005800d005630dc5254b018eaa18f490d47558c7a4524006800b00121b449038b01153e1d546718ab69f2f439464f47558c7a0034005800916021d5455b4ce38c7a2a3c553864715060f348d04c378c7a45240168aab151e003400580090fb61f4c51c8ab30da2481c5538a9f1602191c55b8a83120a402a55fc8f311d12a4e0db810694ff1eac89847a98f522242015c02b155d274648391c086a7334c303405d885a084c1a8402b801a002c0048a8f010200ac1e591e280574944015920e80b700b455580598422338a015c9d100b222bc547802d15560034005800913c61e8492c8a9700560d4c02d84990e22493447588ef1016472c92f801b071603f44ff8a7f154e2a4c02e84191dfa459a549c02b005a2aac006800b0012271c4e48d651c8222447868ab70fca23c451c4a7f801a002c00488fb23c501664e88a8f001a002c00489e30102016491a405d801a002c00489e303a22aec25b830b08d62acc92691cb11dd016692c8a97152617c4547802d15561e84040802b14fe016c02c800d001601740048fe3243a26b46ba8cdf149a224455b83cd244627fc54d80c30cc221fc3028abf0d3e473c38886970c6a06dc61b49d1801a002c00489e324b2020401589d11f2e2a4c92087d115262a3c02d8059001a002c004887910fe2adc55f83c1079a488c8e78a0108be27fc54d91f5147223c44675241805a2aac92c8a97010200ac547800d0016002491a921d883629da7cbca8f24820024006800b01022a3c02c924d02da3e5c90e923595160f048f1521d801a002c00489e3005a2aac90e8ccb1f093e5e0048059249a05b4006800b13a200b455589e30f4202040158a8f0fa23e5c500921d135a35d466f8a4d11222adc1e6922313fe2a6c061922f0c0a28e434f86a1115223344838aa69f2f0024006800b005a2aac91a8f96a43b0034005800913c6496454b8081005600b45558a8f06a6084490e83cd244627fc54d80c306a210642188411115228e292cc081151e00340058009078e478a926ca8f06a6002c03d8103247d4876006800b0012478e43c8a08a3a3040c1c551cf805a2aac006800b001222947cbc7db147134f621c80bf06a1020669e802b001a002c0048081239e2afc8e891e3001a002c00489e3151e0d4c2478383005a2aac7cb88fd140249743de801b04a62bd417b8e0b13c1474669e91cf157e478455b87c3249a34b2040c00d0016002451c8d3d23a22a3c1a9848f14be02040df838481032a3c1a9848f14be23dc452838311d20bdc04051df836213928ebc1d1023534f6006800b001234f476ed1df141134f6006800b00123b7455391d71472241c69e51d780563b7455391d1001600240068f97140200b455588fb23ae2a4c33988a30f7a006c57a87c3150d475e5478353093222b4705838311d60bdc8eb4edd8e4a48748e78abf001600240068f9714022a3c76e8a9b152e00ac1a9810d24b20e149148a3911e2229444f86611f2223aa92cca8f08d612648348a92a43b2a0c33c91a180b200a401391b49dbb3b7490e8abf2446468290ec00d0012002c76e91f3243a28e44788e90a43b22c490e524f8932382a8f9c669239b23ec44f4edd801a00240058a0900120034005887b1db9467e45288f311d5403e47e920e8eab2a3c6598909243509fe54780590052009c8068671029205148a481b10eaa486c48481e68057478455b827f0056493c8078abf23e62a1a015c38d23762a7c547802b091e467a8ddd1cd151d09fe0058009001a0e348f08ab71f2e28044ff83a5149209fc8dd51cd8cca4732015c00b001200341c68f9714022a3c02c8029004e2a5c1d18a8724b200aa927c38d151e0d4c1c280fd234147ce3e1924e8057016c013802b051a0a4c3df91f284ff2a3c1c68353091e0e0c1c288fd001600240068f97140201644ff83a9150e493c13f84e50362041c53081e4a4bf002c92a525d91fa2272040c5c90101496e3588602a4b30e0409f8145036619dc0f3525792122272927c00d0012002c4f6924f24a3221454f524d91f24932927ca8f071a0d4c1c2800b001200347cb8a0101fa27fc1d28a4911fa34b2807c38d06a62a3c1c2800b001200347cb8a0106d60e8c1d48a49150603f454f8881157e23f48074f9786a63e5a925c5c30aed47ce1758328a11b23bc42588ea822703f432f811298c3078c3b0402d805a00ac8f08ab7211a318455987f31db5318600680090016478455b89ed211a00b4015882f101a47cc3c987d1249622744848a97233231844f1524b8056)))) (q (q (ReplayFast.packedGroup 6 0x4af62f58b28a5770cbc8ae52b991523aba95bc6a10e694ad62f88eaea5671f6c6fa87710832080c1b052b183e208c2957c875255b17e42fb89c0a5570244046829703e20a52954c297052a07c411a52a7886a1aec45c4ff3811e02340298149028e02740714c9d86063272740c7ed061220ea492c3851fe60e22306c48f11d5043e3068e81124a043a952c1f9082d4a8e3ea9252a543030c1a8529f8f462cd2938c5f902d222bc34b4e71844a0d9a6e3c5050f151836592860d167a39c4938460d8c1a2c94049808f0cb61d6c3838dc69d3b1dfc34b887506623a7294ec421116d16d621984b48b5b16b42da88389cdb39b425a529b861612f294cc4f510e91dfe3bf8b34a52f03f409f529586ca02746ca5293838e1cd2948c4fd0a654a3e47a88d0a51b0e2c1408384a51705a420a4ea3908a183432286411d454a263ed8770a50f1f9459c528590e20f0c1c2528388620d2a3bfc77f1bc527be4f785d693d727ac2eb527b8fca49ec7d0527d8d6238c275ac885164938c63ea8eb49bdb1aac45a477f9c0a198493e8b310efe2ce459a879d10de37bc6f68b210c32141471887d3101a21fc5a288fd11e22c745a08fa118d235c45328a3d18b63c345888d01161949f64378def1bda432c590477f90de37bc6f68b210c3238c4049809100e201cc47c928316621dec3bf927ca507015c3b587bd1c6223e44828093012201c402a8073101249f641688609d77491425b4e978e3e18d26f6c093011a015c2fd8e97250237b48c38b389bdb49f402b85fb1d2e4a045988e31012602342ae85550f3622543e18527161a2cd47268b4511e223ec5a08b2d0d6237b45138a3d101a3aea6f6c8711ae2347c3b88f85117e080c6f6528189ee149293ece970fa62cc274bce3101260244046807100e63a5c59c88f90f6220b4430877f230d3a5e59a8e311d2e2cb447d927ca4ff05a434d4e979d2e2d043ea87b711422cd440687670126024404680710d6239e45318a650aba156c5148e410f06149c75d8b0d0796095c1484ebb8f4a1e6441d824110fe0c2c75d8b149d2f3a5c718527d90fe2d126f6cded162149de40288cc9c63395c44d92771c6149ee6348a65116949de44d87b7113e49dc93d8b10a4ef2cc493e92771682227c1c6889b0f36393c3f28af504222c643b88c6914ca372c62c8b1c9b9702440478dcaa4fb49dc44f805500a62cd493d84691d163a7a93dcb3524f30f0474f5277905e226c6f7886900aa015c4668779100949d61c88a76a4e73b9c70252718cba043a937c43115e149b60a48147013a042a935c0d90c3549a62ad91750ab934a624283bb00be49a40c3818d081a13741738d2906c149a61dd836290bf0c8c42f52678f7e49961e5889ca4c7112c198840ea4c31f4c3e4525f90fe2f1a92cc38723660e12562c46d158a42d41f9523586ca0d840c99234a4a30cc41b0924d888e1124032524186661d9c1b283610f1a1e3c0c985a3246b0b540325223867a0cfc521521b87ae0f6402452138092155a7e2c87110d2103c20b81891f893ece2808fb2a41317a490452118ece1e42907c5f90e26059434b52098cae1862903c5f90bee290a8f1c5a5032e01928f0c3312315476e0c2816c8daf474c45486d7050e33948eac44d119d474e45488d1119a113c67251cf91a22354435886d0c3e1e241b347cf85421f3a8e5c5e50cce1d628ddc71b234f124c47551a5892223a28d0cb150022003c0098a42a33b1d943b38a42a3331af48c84777804a008c3bb518581a6036c0b651838bd646746d751818c7e03148a9896592ca18128bfc0a91f2127fe58480110026003c4ff5153839e1acc39a514d90e60e0c1c381bd020d452e2ae91850ab1038605180e0a293064c06e514591d63e441c551159112420a872cb91110e2e02841c88717e941ce1b280a31b29327618489428013002464e5043801245fa81ec0092301325e0048c96a01f00248c14fd980124532698c0091a6109be004826e9a77002469d44d18012134277fc0091dfd3ede0049072950b002454244578012115a7c9c00920853c6e004903c80ef002403b4efb80123e4a03ac00900e900ee004803a95db00245764079801201e201ec00900793bc60048fb6807f002401f4ee980123f6270bc0091df5200e0048802850f00241434dad801244526cac0091de135be0048dac9ab700246ca4ce5801235ba671c0091ab529b60048a6c991f00246724c678012319a641c0091905318e0048c8e80cb002403246af8186074402e81210d5e24f40224c37832e062c2094b01a34a181255bc66f01b92ace282876e955f0b341944aab831205aa553c009007600fc65391a714b12a7e8ea8a0495371f943b84a9788aa131c0c8818d11a22a3e4368362951706342714a8783220792541c18b02d929f62d691528eab0d8c1b383d7046117f647a8e1684ff10c445f40ef8a1a142c63140818ee229f41038c6480b7082c1a6402d81de046a015c82304a500a60818384804f0f2c006c7bf1145002e247915680132a3c006800b001200ac31e8027151602041e083bf141227fc32786491496481c52c4027805618f4016838d004e2adc0148a8304fe2a6c02d8aa722962a5c1d18a8723b63ba2014c029153e009c55b8a8f001a002c00483a50c86191c5248a4b154e045e48a91448053009c55b838d0c7a) (q (ReplayFast.packedGroup 6 0x446047808d2335024e02b8b310f6e043c596884516421ac40498331163222d45348937065e2c541bf8b0d02222ce412d8b1d07a6227447e8e5484b710848df4111865e32b458e8df9161204441ec88a111f21994785409386fe043c596884516421ac402b8b310efe01c403780732146390c0498b090c9a030c12d878f0a0a182c3bf837f1c86015c5988b0d01262c244228b2100e601c403790a304b61e3c871842716320cf428b89c084b7015c725409380e601c403790a3108a2c840878b2d0d6222c412d8b1d04fe298c4fa809284b7014c0718091011e023402a83df027e38b41be833708ce1372049c84500a6038c1bf8e4300e601c403790a3161a2c840878b2d0d62015c598877f011e02347278e2d07be2c74218827f012605043328899164a44043c74093962a015c5988093011a01bc07381310216096c2368b19067a270428b852d0aa938b602980e3011e02340378e2c9c9f015c5988e4d879a43aa1bfc8451642043c59686b100a6015c5988091011e0234038806f00e61ee459a90a301c6393c58e83dd052e0a5410188b514c626a473d8b0906fe393273dc0c31ca20d3c1c98427162a0cdc58c4e4f80e601c40378b352146015c59887b9108a2c840878b2d0862316453189a91c9e0e341f092291611393e048808f011a0a5c14a8203069e0d24061838f16122c541bfc37f027d39360298b3501c6023c046806f07c238b67f990ab027d211602b8b311baa211259ac05716621ee4048808d1669377e06c83d506c92cd61158dde94ff109c45b48459c722cf2140c8fd2001015e038806f00e639345a2828116123854716805711f22ce453f8e7b21462cd453188451c2a44641408b091bf70f846ce4b3580e601c403782811612385453f8e7b214639345a2805711fa3ad458e4a7f9c2a44641408b0914fe0f644508e4f1c2a39345a2805711e22d040878b2d16421ac47168b351d0628f259ace151c9a2d1402b88fd163a23e459c8e2d1e1a203459a4a7f9c9a2d1470a805711e22d040878b2d16421ac447c8b39223223f458e8e2d05022c24038806f00e6428c7f9827f07c2298c422ca7f1619015e70a8057108a01cc038806f238a428c02b8b411c5a38546f782811612446490f900d2002227c6fd8b1d071a02c4937521f80ae2d0459c8e15223201cc038806f238a428c71682811612043c5968b211fe61ac41ef83e1163a2c3413f82110f563aa202bce151c9a2d149398056a38b38541409193161138b66f78e4d168a1f448e287db1c59471670a8e4d168a23c447c9287168144661408b090cf23852855c66502153ad647888f91682316c59c4ea383e608c24dec44b11a510f64de843c9bf7023c046806f1bf53a7e337861a9d13043c596863d0c9619147518b21164a036488c4cc78be2331a71bc431226247126fdd1f90c3617bc2f4810a9bc709341c140579c9a2d14452876b1bde015402b92769b970f5433780d91ed933be23b84b68503378c6778b410fb6043c5968b35050231a443c8b3d14ca39345a2807100de01cc71b8419116a1a946fd8b291d12428c21884271b962c72744c8ab0efe21d46f78df91d3a3a2458e4e3799de2d043ed908f050133be59a8879167a38dc6f18e4d168a2cd41408879167a22945118def11a24b4c20c89af00e201bc03990a3069208445868de3166a33bc1e58e9e9bc72cd47268b451d6a23c46f14eb5850231a45328b351c9a2d14038806f00e62d0443c8b3d11f223f459c8b1d0fca3ad462d90a29d6b23f458e929d163222b447c8b390efe37e443a8e791bf7043c596807100de01cc35886a5257a2c826fcc10f165a0744198832f16322c54210839908da3aec45b4df7896e12f416e830e9abb1224474428185022ce459a8de31c9a49cc5a24a9b8f7a3bd2422c7bd0ed63572140cb3525ae2d043f2879d0ede141454d810f165a39345a28ac1010601c40378a7b00e60a0443588ad11562c646fb8b29108a203430c86a5164222d43268a6314ca29747ff89f51c8228cc378922f107620e464680c105720a847e94df18f861572140c10f166a1e7496b8b410fca2a6c3b78281105e37c44908eb51bde1414101810d0efe024c0468661241215542ae852d112a1f0c5868211162237ec43a85f51b2937c61408b351c9a2d1447e8de285032cd41408de29b97372c58c4281966a4b5c5a087e50f3a1dbc54d820300e201bc0398df121463e141408b0c9be32cd496b8b410fca1e743b78a9b04064b6458690ab040e49e4086810f165a227c31e866d164237e4286850b0d6210646f886051b1a487a96cc3d719dd4b5e59a879d1c9a2d146f788a51baa2cf447888cd1c6e1f4459a807100de01cc8518f850ee21dbc5868203050333bc96b83cb05014b5e048808d0f860a42140c50501260234038807304ae0a0400c889b0cc24b5629985569c6f39345a288a511e22cd474f810d0efe0cbc1e08d7f10ea227471b8ca50f86496433692cf802a4b3a969c8f1071a22749698b1d075e393a71bc6291c6d4b4e038806f00e63a2c22a8b150726428a968c8a511ee3442967c1f11b294b362fa85f313814b2e45588e6a593123c6d347a98ca21ea2963cd710edd4b168008d7701b94b0e00b80dc8b1f32cc81c810485770aec15f84bc8b13163c2c4873aa3bb24a48ee52c18782334295fc3a52451) (ReplayFast.packedGroup 6 0x80c6a54def97e62f2c5fb8b6f08621f941d18a769bab011c14b4dd385ee015a6c1c1030c69351e5ce92bf169532de95f8b5280af014c02b4b4580a61c6c7ee8011001e468401e803b07152d067ab88b4967b080c7de4b3996b64afc5e94b318fa6444a592c5fb16492c861d88b20949f194452747df8fbe463a413c33b1a8d2096029818700c91b86412807f104d1b7636e80610dc1175604585d4965b0e8c8db40ef804603ba592c64d21592c863288fb883a7021c0e94b1d955a40c2527c3b3149d2c361d1921c96130e8c80c4a858bd22a12560c86f1dd129f60458a7c952722b47704a7b9152498a4e0c3c323cd1dfe329911a86a713b48b241a1866e459a04dc1a10135099e0529154834f15642dc855c821f014c008800f002627b2041c3a315e901ce0298011001e004c5244071814a2a4a037c0531b05015e0088f9280ab30d44408bfa80a7015c59880530f6e3852029c05500e601c403789c12146374c02983a7074a2cf47278b0880a7395c6ea8b3d00a62d0447888a5021e2cb402a80571662014c5a08dd5167a386c59c807300e201bc4e090a31c722c846e98e4f1612030c6f78083113a23441e58419161a0d4418580a39aea069a041c2030146020a0d3c9c51575028e039807100de2704851805716621dfc3c785211642374c282810f165a26b466f8dd5167a393c584864d1bb1020e6e9805716621dfc101878f0a422c843c680a3167214143e88e1500e601c403789c121460154823810f165a080c560808314f6393c7018b09161a19340e880c320320c2c1a98961138a28f408d812121fe069c133904f1d7a204c7e94b1592d227ea029cdd300a61f447008b21162a2c247278e14962b0154039807100de2704851810f257e2cb202acb1d1baa2cf4039807100de27048518055164a2c241c98b151d162d1402b8b31071a3e0c7124b2580aa0e3402b8b311baa43ac59e40559baa2cf458e8055078e374a046c4452441015604680571662375459e87b7163a381402a925716810156039807100de2704851805716623e0c5928e3916421edc3bf805500a632dc3e889fb0f1a26bc101822f1ca200547168b089c0b2c746ea8ea51679023602b8b311baa2cf458e83dd1f062c940468e1081231ac481b408d9baa2cf458e83dd1d16015c59887bb0122023403882952556095a700c05716621dfc6c949c180ae2cc44e08b1d1c2a0f4c7c18e09164937f61dd848f070537e608092589b8b1ac47794cb780a61f4402b8b310efe1e2c65b8521164127066e980571662270431e8dc5167a371e1e089349b8b043c59686511d122c224e0c9c11c2933c64538f2893830cbc02b8b31021e2cb46f78e390f6e0f04590889d1f0643ac5928b0903a232b44e08a0f13ea32dc7098b40996f015c598810f165a1dfc02986b10fa2371c7794cad802a08946ca49c1821e2cb43bf807100de01cc4e087350d621a845a08b29114e4aba4e0c10f165a1bcc4e08b4498e30e3c1a44b358f6a45b258cc33d10e92c462f488749383043c596807100de01cc37486eb165222ac9568e9c92630cdc24c8382908b0cbc07e83bf070d182e07e83c512490ffe00a80dc8147015c59887d10fe6028a088c32f1b2a4a5400a92588147014c5a0408f914a32da029c08f164a37140478b2500a6182c1e98e08811f014c30580571662023c59e83d31f05024e3d88cac811f014c3058093108a2c840878b2d0d62192c0888a6313ea35940518c71071a015c598808f011a0d941158b0d076a0e7c58492971629028e0878b2d0c960244047889110fa21dc58a8b4507764a7c2478cf11671014e70a811114d224dc5338a1314ba25ec53189f51262043c5968b1d0c160d0c049884516421ac4458805716621dfc038806f00aa014c03980a3044a0ffc58a83c113822c9431f860501620d8c23283eb162221d49568b290dd6454c39a868303a2072404c80c720220562588c8ad1c21270658a83c100ae3e0c59843ff80ae2cc430588b1108a043c5968b210d62024c58e89310222298c4fa8a67142629a449b80a3044a2cd4586877f11122c9496688751caa043c5968057166222b458c846d04b6429c59c8b090f62199477a40a3966a2c3458e8b21021e2cb43bf8ac1010601540298a7b1382106423283ff10ea028c1b283d9161219340e88abb0c0a180c39d8735096e0bfc18280c10b0a24a453e40a380ae2cc4029835b014643ac06f43ff87fe22b45a28883162a0f0469c83651c8a38924e0cb21021e2cb41b0836707b202c4584864d0c0924c63058e15071a2c7402b8b31166a2c341d790eb1611182e039807100de428c4228b21021e2cb43588dd5167a182c8198b0912623fcc1e68dd292631994702460b908a2c840878b2d0d620e564fa8a63116904464228b21021e3802049c093167a0444039807100de024c59e8dfd2146182c58488451642043c596864b0d6222c402b8b310efe015402983eb084e29fc2338a6313ea26a46b2839506922244101879b20da180a1cac07300e201bc8518091011e0234029838d072a0e9c58a8b1d06761374071837d027d182e3058dfd1621182e4228b21075a030c053811192622c62053c42715e1024e4228b21021e2cb4358807100de01cc04980a1067e029c19a833b1632428c58a8427117a298c4d4811116120dfe06183930695))) (q (q (ReplayFast.packedGroup 6 0x35413d813b076d09ee43c887b17ea1c6413d865f076d1d5e6b0889084f721e443d8bf503ce198c0a3416f90f221ec5fa935d077e0cbc80e84a1093e043c38c9058827f4d749ad83bf065e21e443d801501ea032c67d8387070a12840378bf524b217d438c80af0c76171c09f827b06c904fe0a2813f030a079c0b7875725954d7643c887718514d6e43c887710f630a41df832f093240745fa41fb893222b447741f583f607d4148535998324d5e4428bf29cfb0ba419348c18b4a23044848e7d09c6137c0c883df00ca0b24209840f1e4e06bc19f86c102d939f62d288c1059e01940c58c3708220b9c73e535587ba137c270831d032201929a9c3c51a894d4654988e910423a0a42dc0d506c5215603f806510aa0cac40082d690ab216c42a82d6a69f114c2288064a69b3b5490481930b4601929a5c5f70bf227b2322c64b0c8a4c245f25349896a35e41a45347922639629a2c3cd079601229a1c6571ba14a3e36888a5251d4d0645288f51eb94cfe3e1866d267b0f2c450533b90f221f45d443a187422d3c1cd8b4a87430ecc1d08b9ca2d31d8c8b48758a6734534126803c8ff335bc3fc9332a66f19b454d53358832106c6a88bbea667233c46686d9201d4cc64548874a65f076425080f903854cb610f878ea657347c6625329861643fa993c21d06c14c9646888cd0ff31fe480751f7920221ac98f88231042004424991f6a64701242aa53218da217f298fc86b23fa23a40e0870b0922004298ec51d0c414c6e439822108b60d9a7dfcbf510fe2ff2221c44308b611747df444390e621ac1b384430c1e34c44695319882a06e40b6444390e6036c1b3444188861104032531791a64c56227844d00c94c4e46888cd089e34c2988c56512853efe43780651a623efa987c8f3261e35bc2268e16a61f23cc8e9530d97ee20345fa46d792161b5a985cdf50fb624e2984c5e910f22fd2983c48507054c160b68065037211348f1c2ab081d1e9e8f18b750f4e30628f1c79f0f5a2dda029c05323c5486e029921aa46b014c91a525180a64942909c05324251b5e02986d6a3a7014c8e9524180a64902004c0530011410e0299042a07b014c81e4c9780a6325a807c053201d3f660298fd89a63014c698426f80a609ba69dc0531a75134602984d09dff014c77f4fb780a63eda763c0531d8d115e02984569e37014c78d401180a60042007c053001d004e02980129fbb014c7ee493380a624ca70bc0531c2d200e0298802850f014c1434dad80a636b2764c0531d9135be0298d6e9ab7014c6ad4ce580a63392671c05319c529b60298a6c9b2f014c6cb4c8f80a6323a633c05318cd320e0298c8298c7014c631404980a60122643c053190d0196029806488770afc21d5303882a103c0dc8a829c8f0f24723530180a61b243628064a5ff17a432c861ca5fb21cc2f685ef06ca087401d52fb81b2063c0c8918b10e6186a97cc879184d4bde45288a718154bd62f48337115a33d438386530202040c47786330b8e3a0c93182f3082e4bce0c4816ca5e30f2480e52ef874a4542976c8ff1eb94bae3b2876714114ba6029900f119e4b9e1698366a12b014c00990949da3014c38a87171da14b8e02992e30e361c6400752e58dd223aa971c0530e361c640088fdd14114b864748dd307154b7e0298e17100d45b6029822b22da1e3c2d192349eaf1c1c7ae88e705f2128c7ab81b30c7214fc3b052dd8bea041296dc9111cb14936029924ca5af0b44969c19708c94b3616a82d306d142a685492bda48a4a72957c6b11b814ab60e486f521254aae319863b0cc6041284bc0530026425a94fc87b17e94a5e7888838a50f170c93cc5f10d3a331c349927783163a72939d2730c6a17a42fa80dea4e702740825263915a126c20782f311dd3d860e08f6099e71974679522986161eac42185850edd488602986cf0da6019290fc0530022003c00989e0a43b06541b151e780a61484620878b0f1e368c2d282d300c9475e43f8b98801b0f74489800ca38b04041c551b7802e041a74ec1b71d39466e0c681e2a2cf1f545c95165838206e4681515582c210528a9c52f0c65446e2109230a233128424f90a2a20739e45c941a58d0a1a040d29102a2271c2c880c82111cd03fe07f8074a15b27d430150ab9c8220ea4cdc24f1b4d265632e863288571ac46e08a65146632346458a5d12f639045318a1d14ce1f6c93d87dd0ee220e441d850b03da0adc2e882db21ae314c4ca899b124e0ad42b6815701764304215872d12a541b64408b88a0632e4c4078b98a0330b4420750119282264c1524ff38c7e1bac3994fd3977e3ee64438b9a9f272ef41088b689da73b4c5b34f57837a128a774c69d0d26062c0b54ee180be1b9a75acbc10fca2ef2752c0c3014d3a76052816a9c07014c4758e0311cd3a2e5c28b8116922e0c744c39908da429a741c053001e3f6273dcbe516732e4459c8c0e9caf2e4c4068b909cab1e843ce8b789c9f3d5c5f086ab17fd392e2cb85769c8b0ab42074e439c721a74349818b0b3a1b9a71cc5b70b26179a716c4630d3a1a4c0c585a10dcd27ce32689f29c4b093c1c1426b81860e948eb41e983ce07a40c6826a9c37064c2344e158796105c0fc82529c2706fc6e94e1185f220a2704c0530022004c0078a389c0b15642ad859b0a49380e0de8c869c03) (ReplayFast.packedGroup 6 0x2ab459985af181e194482d82db07d622b42b78bd30766074430a83bd16ee223c47581fb1016175461189210f5e0c2c458889126e229544e38a0f147e259c25e883b023605fc2c482bb0879223e45686e90c5618b43888c030d4639fc0a5816d030e062c3d486a10c362f923d4c73521aa1a0a351c41908964cac6134615915a040419783830c2a1c643888e8305de105c97981a08c2b0cbc1c188ad11d607ec2ea82f7124229ec225836103e63df4129456f915a0cbc1dd8c5d087e0e0c793840f1e7e137417782c3055d0b6e43c8bbf20b616bc6078b3315e62ab409f8b5b253e040419786a3071a223c1d983b507062f4c5bb87a926de09346138fd9007616a438c85f30a62260461186150faa15bc40588db0b8635b493c8a6514ba300c7208a330d4a20ec3e58fff05b60a743788f0e8adf23bc434910b14c628742b7934f06c2080c1159289183115be2b785cb0b36140a4c0c9010baa23b2351d05b0b5e4a7c080813f065e21e43518bd307760e0c4c089010baa23b438c8e8305d2137c272845303c9260643c813f0b5e416c3518bd307761ea4613832f07062d6c6078651253e308c4c08d53112230ec3d78cb116ed354e5268d1f221635b43888d52a21722ac6a94d6d91de374c2e385c324f2354e7a98c02930321e4611813f0b5e416c3518bd307761ea46138b5b181e194494f81010832114c0b5898116ee1ebc4488a4d1a3e22e4662869f180622ac6a9498190f2308c197905b070604fc5ad85af181e194494f8101049a00ec6aa8a631aca22443cd8c3b0eca45b230ac32f07760e0c080898108a2114c9a781e509ca0ba473e8fd9049a09dc38c803b11d617cc298856f10d218cc2818d950c2a0d924c0c4e109be0794174805f031a0c9c13b83688f53115496888f7150e1382351c879177e416c09f8b5b0b5e303c3288af3155a4a7c08080e7111a12bc0e88d6d08e211bc9bd8c2326fa1a8c60187111e5623ac405892126e21ea44e38a0f147e12f420c841d083e435c39d883f0d3e442a351c8790b5e303c09f8b5b0ca2074494f810120b62efc6b6847108de4dec611937d15e62ab40739371138e283c3d484bd083a107c86b87390e761bb43518b1c8f5321e4073813f16b616bc607865103a24dc45188c2320b62ccc579929f02020cbc1a1888d06160c245bb83bd26de0e0c7ec824d0b521c6401d8c5311de17cc4c0880b10ea1d9460c8c3d0f521f4c6468a4d054635c410a8770a6e3308c1978d6526e222441de87af16ed4df65df88a51156309c6018421198a1a945318a6714d23594509893711221cec41b84bca6f7074443c8bbf0ca22ccc57980e70baa3cac6019377114a309c2108cc50d4a298c5338a6912c635945098937023e224439a84bd0dda09a49bcc94d127601129bbcbbf11de23a437488f3184e1084995ccc50d4a424a6b6c879177e416c2d78c0f027e2d6c94f81011ada3a0c9b78b770eae308c2ea8f2b1806318461388a5157d3cae4558f2a9adb416c43c85af181e04fc5ad929f0202039c19787192656308c3ab8b77077a35b29bac92111d51d5e32887af0eae4ca26b6cc2303a219449b889c7096e4ca420c8b7706c60d8411580b11832046c6b687a8a6e3308c4b18d65023622440588c3b0f5e0d941158b76a6572efc2ea8c7726e223ba82dc8790b5e303c09f8b5b253e0404073832f08d6126424f848f06f20e045df8fd917a61c641d992f9265631dc6138421214e31844e28c031a3e25f42f88d3707ea1a7c82d532b981e2f4c0e883b30ca2308c995836306c202c408d896312ce271c52a932911222ddc1158c3aa657308c5e983b308322abc25b89c712c6359408f889100821e6c3d7829516ed4be643c848f17a60ecc24c8bbf08d62294455932b25f131862108c61214d4dc661388ab265710848538c0318c34cac4e245afa53e040409f832f0e0e16bc47f85d503f623b424f848f06f23f642ef8c611cbe3a3c1b182d108ca063c0cb875e9d1f466c3b0875f0ca6065406f4c61a52a0d9432980db18c1175641188211fb116be94f865b10f2308c94f8707027e2d6c080832f111a16bc29785db0c6637442f980790baa0de46ca8cad043a1f14024855a8bab21e4383852f1ba22f9432786330be2300c43585db2682455c6138bd30d560ecc73c8e3114c614146b285530f3622422d7c87918464a7c3838725027e2d6c080832f1d06127c9a0936f184e2ddc3d783b50baa2f4c18585af183248a49b881fb11de3a3c5df886910d610843198d550a5a14fc29c8a6314d200ec6b28937044a080444884bd0f220a9c32781c5100e2f94367875aa6e3202c3ea937126e73c4441d4e8f90f207ec4778bbf10d221ac21091e71aaa3a3c5f252299d06127c0808dd304a223bc01d886b1e59175619783bb12060e0c6e988ec8b5f1f941da87af10f22ab4185937114c629945348a1d1c8224dc9148ebd1e1a072c2d785d4a6e322dc94e841924c62efa9b7c32f077a38929b6ce4f11714dae6ca936981be017c11853679a3e3cea9b2c96914d14a7e43c929ea6c70b2c1934e8f94c6193c74753618cd6488430d535f844a0d929adc6051b1a39e291ac50524f5358649088e684f708b491a879082df3f742f9863a827f04fc9ae83bf065e21e443d8bf5203a211407e849f091e1284087871902de17cc01e81f106ca)) (q (ReplayFast.packedGroup 6 0x12f4101879b05fa0a44020811f01ce329a41bc87910f62fd43888c031fba1ba40e88651075a4c2412c90bd0e6a1ce434f86a70b9a20dc66a8d7506960d24058821324de187a66ac9c5149a12f444883090f36308c4798ede906f0eb443c8b33155a25044a489a3253e35d44e284bd1bee20dc66a529f875a13a443d930910f22bcc556834b22a20d2405889230c3e082c937c51b1831483e0e88651075a298c5338a6913523594509893706960d2444890bd0e72379425e80bf129220dc4d18df6a41712bc43c935d10f62fd408e8be519f22d6c8858017261204fc5c8888d184e10c490586e90e0e1c446078c030ca20744995520b8c7623bc4758dd10206194c2ea8920a21721e443d852d17e942ae127838aa0b7127c25080129fd318746d180dc99f303f481683c91fba260612783888edb187c09486188c0f1d1439f8618874f1c2c8f5416f914a21d208ec13f10f22e4408e83ad074e0e349ae813f10f221ec5fa8bd316b6123c07e9353104e4bc419c816f15d904769ae887910f62fd467c80e701fa040c0808b5b0c9e047461d8c270c0e303c95f8bd3091e26047f48c228c0f21e49ae887b17ea33e407e8b5b0c9e039c081811d1876309c78780c30202002c5e9843106962bc44d68d750fa2337c52686050c0e48bc448869f0a0a1db4601879b183217c434987930cb6087c31984f900753c3e45688ab1e1e2efa7f4c0c30c9e1ac49ad411d81861c1c38c8711181e043c601824f0d42181481b89fb040625a4135811d17a601041e18fd9862e0a3261dc87910f62fd407e8b5b0186193c08180e726ba297c5e98c3b177e106c1a589ad19be259c302826b02361a7c60781c5268247ac47a849f0ebe16f47414c3b90f24d7452f8bd30186193c43d8bf5066e12649a0919f181e09ac4b0896719a635d452a90330c0e0d2c72888910d42141420c82030f3630ec601926303421e4c67881ff1ebd3d56134871b1a413c3e8fa8c0299f321ec43c8bf526ba05bc78789ed0672093467c8d1507160e1c5e98499093e0f245df801116b6106c38c852f0c9e030c1a58639198e26b432d8c0319be3fa46074f0f90f621e45fa935d0bea35b4787871b0c6a196c60784a110f621e45fa935d03360cec04a825910fa4bc44138b5b0786193c5e981d1257e309c4528f550d3e1a849078c029eab030c81989fb12d2046c90580f312ba24ea787c00f0a5e34826b6c33b093e093c8e2416f90f621e45fa935d0be614b431b863b02de331c331865b0dd227046018b5b181e2f4c35089f29aa71f549374d2184d21c640074d1589424742658c431096d223e3f288b49097121420846a38fa636c230ac2eb10c504fe43c8877027e30a22c4c00f0026281216dc7d321f61dc2134c1010bea18ea10cc48d00de0cbc1dd848b1d060e1a09fc87905b64a7c0818cfb17a60cbc16d84a1253e040c1c283bd071a0e2c11c8cfb0e3601ec09f834310f222341348589184e185447588ef1242202c67a8b5b155a2ccc5bb825318462f943d7830b03d6193c4488a4d14a6347c7208d35254e436c41d826d0fd61f9410c898312891856250871b020601ec03e888d10521a8c49088ec8b130cbc2508103070a0ef41c6838b0e364d045ad8589181d09a616d84a1253e0cbc0818385077a21e45bb82db09424a7c081871b10f21854134863d0c6a191460746158d464bb2134c8790c2a09a4607461585b6128494f871b233e0cbc0818385077a0e341c5807b10f222b40fd88eb108e212c1298c2703fa3cfc0f881f908321e3420b8b110f4e059c690936c84d304fc43c8b5b10f20b6c03d84a1253e0cbc081838b070a0ef430a82691805185645585f104a607f4742426985b6128494f871b233e0cbc0818385071a21e4613887910fa21ec13443b383a20ed43d7830b0eae293c448846f111d0b6e43c887b17ea0ecc30a849f05b632c2670c30b1e2932c63838879021e14bc68a4c5d831e078a1d9c615093e126423582db19f604fc43c887b16b62fd45e98c0f177e043c1d9871925f2317461390a718c227146018d1f0be2331c69b85bf1ea9317638c8cfb17a6303c5ad83b318ee308c3ab8b7719c20934297816f0c7617d44f648db8026003c0088a588c2b0cbc16d8385077a0e3467d813f0c2a21e443d8b5b17ea2f4c5bb870719ea4d045f28c270c9e1a8c97688ef1846202c3d7830b1122294c3ea90aa8d4721e443d8bf50e0e196c7994615865e0b6c1c283bd071a0e2c11c8cfb027e21e443e887b0c2a1ba45ad8bf517a62ddc60787190e22015c6e98c0305b20bbc35188a5115a09a461346a383a2194443c887d10f623a446d8c2704d21a8c20748db83a219445798aad11e629ec6118bbf0eae1ebc18584711122293c447ca5314aa295c3538d35142624dc13687391bca435a30ac32f05b60e141de838d071633ec09f887910fa21ec4468b5b17a62ddc6078589184e18544558c03115a09a6352865103a22ccc5798bbf08423184662847108de298c5338a6912c63594509893711221cd425e86ed04d2254408f812112be025e04b80f28c2b23ac47789210b5f20846e945898ca207445bb8af3155a22948cf88ef1846202c17b87570f5e0c2c129889103f2294c52b8a7b1c8224dc5df883b22d612f4238846f057615be20f90d685b704fc1a18879111a039c94f810116b6) (ReplayFast.packedGroup 6 0xb8e43c935d02e621ec5fa8561027e2e4408e8b7707562bcc5568c27114a297c5e982e305b2127c8cf88ef1846202c3d7830b112229345298a571aea390449b8b0922d6435c396842f09790b8e43c817326ba309c52f8bd3114a21ec5fa8561027e2e4408e8b7707561ea461187af1122295c49b82e311de07ec2359013177d0b8e1d5887918461ebc4488a4d1aea2c2452b893714a634d47208cd306162bcc556887b17ea202c8b5872d097a12ec21790d705c609b41a3860517ca20a498483ac833b21e443d8bf502e6158409f8b91023a2ddc1d5935d060e06745ad873111221e6c3d787a718461ea461383b3141a1cd40e88bd3091e20de48088eb10d221ac7878be50f8f19548f347a9a33e31dc250810e8e63293452a83b31426309c39a8a5f03a22f4a0cec30710f221ec5fa81730ac204fc5c8811d16ee0eac5998af3155a4d748168be50ac622445268a5519a635d44cc83b31426181483b86030d061a0461387350e6605e42c2814b033a13b452f8bd3266a2c2483f8645928225ac0ac456381fa2ddc3cd87af0f4e308c3318f330c7240ac296852f10de21cc2fa89ed021e345425081f111de23ac423878c8ac318f4328864521750c1e0b9813f10f22e4408e8b77075621ec5fa935d093e0c1c50189991aca28343988b5b01fa40b45f2864b11221ebc611866310463ccc4774307893e0b645998af3155a1a0c340814b0ac22efc86081550ac623bc4118c230ad236d42b28b1d0846083480d83070fb2159e4d489708ac722946138f970ad215941068b1c8ac3127c19b88ad244a07ea0b9c13f10f22e4408e8b77075621ec5fa935d0dd21c1c38d87190e22303c0878c0305b2127c0b98c270d4a0ecc4e28a0d149a1cc45ad80fd0f522f4c2188dbb14c629744d4897b16120d2c1a486830d0202640bc8205029615845df8337115a293c20b456196662bcc556904b0ac6159c2b0907e8ac72ccc5798aad12a22c742b180068f5303f435282d916662bcc5568b9126a60f145df901d104e42e42138e871f2e2bb45318a5d040a13a44d4897b06961a0c34090c10132055483f80070ac22542398c6510e6a1ccc44881d10b9a1e6c3d78bd31846208c480831b10c90ece68f899911723a1c3418419177e052c6a84173a6ba21e443d8bf50e321c6c087849f05b21c446018707181e1ba409f8b91023a2ddc1d588a50eea308c3d7817311ee23a46e9817716b619444488a4d14aa35c46ba8999142627f460c83b30d3e023e04788d108b234c21d9cb3315e62ab434186810e6a052c2b48565038e273c62990d3177d05de07e83c5071105ce08e887916ee4d7443d8bf50e321c6c087849f0eea308c3d788a50e22300c3838c0f027e2e441d58bd302e62d6c07e8abf02ee1a7c3508be52612196430c85050a421ea460c89ab042231a43b9417790f204fc5c8935d10f62fd438c871b021e127c4528bd302e62d6c07e8abf023a2ddc3ba8c2306161c1c60787af05b21c4460186e907562bcc55683b317ca05dc41b89c5147a12f43d48731134a45ac75e897b0f8e1a0255fc41908362efc19b840f149f0bbc1c548378e22300c3748d7513321a0c0a593350f530d2c56480b11832148497f41778f5e0eac4488a4d14aa35d44cc8a1316121a0c39a873302ee067486b43b3875621e432583b311211dd64528823157d0ece5268a5519a635d44cc8a130c062c2482386830d021cd43998581033a16ac58e417390f221ec5fa935d0e0e303c5e987190e36043c24f86e9023a2ddc09f8b91111a04341f48827217227b40b98b2113e6293c60c8be50f36146c3b2902282e74d7443c887b17ea1c6438d810f093e209c85c89ed0e0e303c0e88651114a1c4460186e9027e2e4408e8b7707562bcc556869f0d422f949848173066e2efc3ba838904720bdc9bb8c230eae11c41d947758c560a4628a861882e70e140b7862b09ee186208ed35d027e21e443d8259023a2e445fa8aad16662f94984817305221ba4383871b0e321c44607810f18060b6424f824f1ada27b419c92f125920e0c1c58b5b17a60e34073862b0ca207443ba8c27114a05bc63c81ff1f8a2efc20d87a90d3e186c058834b1b0a046a3d4c879177e0744328887b17ea223452787a9187a05549bd477588621a9490788b8852305cc43d8879023a2f949848bf5027e2e449ae888d205a20dc32a83ad0c6618d40818101021e48a44f6833925922f4c66a8c2708623fa4282853b0a4214e460c87db1bea298c50e8fa10eea30f4101831905213356452816f11de3fa40fb82ed0a7614e4148483790f221ec5fa811d17ca4c249ae849f0942043c1d6c65522a505ce43c811d17ca21ec5fa935d221605cc24f8fdd216505ce8858879023a2f9443d8bf5216621e49ae8173114a309c09f8b91115a2efc21388ab180621b443d8bf5023a2f9467c8b5b16662ab412c86e90e0e3f74607824f259233149078bd282e721e49ae887b17ea05cc5e9813f023a2f9467c801726120eb47ee89c10c5614547f443ad90f221ec5fa811d17ca442c859417390f24d7443d8bf5023a2f9467c910b24164d0460790b310f204745f2910b002e21ec9848bf5027e2e449ae871b0e223f7412783ad266a42dc0b9816d25721b6c27b861e875b21e45ad81d10ca20eb443d8bf5106e283c50b89631352359449b83491122))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5445785eb0d26170c4735009915e38b47e2c5f11d1d3d6e08e8c309e1f316445a8bc90d622f3a747c11d1bef2eb44448bf89acb1c5445780190f36237c6b28d6d8d2617ac292859b0a72172a6b2c48912421c5419e88af00fa15c42db8463230617ac3339129081221d43ad919b104a03640fb82d705fa348608e8b95184a30746158c3117ae10c44068f2299f315c419e8019115e33e434b840907fa058446989190f6e1f0c43a81f710a933e645785eb0a4a1edc98b891899ab49348aa4c6b837a06dc20b4c51836e02940854c4d984e1aac6014c3b80c2018c2334b3d8f66364a590c5f918d529b6487912514d9071e0e387350352047a576c7090e0a16260088588957f0c5c52bc48b09c9295622d87fb119d29361989232937f3084292859b0ab61f4c81749718bd6460c85f48b38b424d3a432c5e5189920de43a8333066a00fa3fcc87106c91ebe0f8878c8f53196439780d90c36168470b900f0f4f089c1b4411d823a4cea3bfc8ed11de22944904731835616b4240c06d137e1202241c9bf09051cbe06c92fe8c172e9c3e98baa8bab0544804456394c64aba183c4630aad067638d819c858f229447987f884cb03dc057419d8e32015a0b9c9fd0fa643ea09fc1bb066e105c7b082c7055d04769ae813f10f221ec5fa8173033a099461383071846047434f88ab18061a943558c0f17ca23fc8168cf50ca64644080912d0eb9047643c830718460994613819d02e621ec5fa811d26ba04fc446856325da23bc4758c0f1046208448086b1021e2f94081902d07d224922b1c173033a1a7c43c935d10f62fd41328c27060e308c2ea8c030be21a5c0a5813f1722158c4598693023a2ddc1d5846b0932127c24784a1177e2f4c08783f50b7e26e44be8633135235944e2863d0692409444845d58d4a1aac6078be511fe4bb467a88e7094204042ea45638be21a4c34b855f0296158c47788eb101624043e48bd31466299462c456388d612645df8561884e29fc21bd13707e90c1e43c8265184e067434f8173027e2e4408e8b77075621ec5fa935d0f5e0c1c21b8bd30ac6303c2b086a51122300c52688ab0be21a4c7958d1f145e157c4058d5511661f222ffc33900e9158e34f800b115a22ac5df8c030d561f545f280a70162464221bc879027e2e441328c27086210dc5318d54886f04fc43c8b9104ca309c218811d16ee1ebc0ce869f02e60eac43d8bf5135235941a58891016217fc2b08be52322303a183c46b0932123c5df8bd305c7109c80990e9138909960ce8173027e21e45c8811d16ee0eac43d8bf526ba297c5e982e318461ebc132846b09322efc20d9013138e26a46b2834b112202c42ff856117ca1dfc607426590f205cc9ae8a5f17a604745bb82e318460c2c3d788a5033a1a7c09f8b91075621ec5fa934111de303c40585611122294c52b8e41126e45ac41d872f0fa212f420c88d2833b05cc9ae887904ca309c0ce8c2305c7467c24f87a8833b10dc43c817326ba09946138a5f17a60b8c607887b17ea15840ce8c030be204fc5c8811d16ee0eac3d7830b1122295c49b8306886f21e40b9935d04ca309c52f8bd310f62fd40ce8c030be222ac09f8b91023a2ddc1d58419266a106c5df833703f6498c0b3810f0b8e170c31d869318761b1c5f2426590f24d740b982e3181e21ec5fa8561033a300c455813f172204745bb83ab04ca2f4c306890118461ebc628889084cb21e40b982e3181e21ec5fa8561033a300c2f8813f172204745bb83ab086236ec5318a691352359449b834911220994183cabb20b22d6a171d35d10f2067460188ab02e604fc5c8811d16ee0eac43d8bf50226002c5ad8bd305c6309c2188dbb14c626a41a590e3016246645f242e38be222ac9a086c123d6459424f86930b86043a0cec879033a303c0b9813f172204745bb83ab10f62fd49ae8307184e4d0447a8a5f23d611ac24c849f09420ecc5e98c87177e1ea40878b5b1a42106c61185bd20423a3c4e3877f05c50c1e43c819d181e21ec5fa813f17224d741838a4d1a3e3a1c6dd8bbf17a622b4005430790f20674607867b02e604fc5c8811d16ee0eac43d8bf526ba0c1c61187af112218f421b8b5b01fa0ecc8f2890317a610c46dd830b14c629a44c689a9126e0d2c25a84bd016211ac0e2838b028208e40208272886f2e445bb83ab112218f4446810d0c9e2f9467a8dd10a5a14bc081810113da043c9148339093e0e0c97a83e9177e002c4818f9710d22cf4476430782e604fc43c8b91023a2ddc43d8bf526ba23fc1838bd3086236ec53189a9159230641d98b5b21c62f949848cf50ca604042908fe8876703f432f8f330c723d7447384a1190d0c1e47f8b77091e002c68588ed115a182c4108bbf16b6043c74384270206298c67a82e39352438c5f2419d82e604fc43c8b91023a2ddc1d5887b17ea4d742b0819d0de21bb4171830717a6123c1d9860b16b610dc52688910f361ebc3d38837184510de43c935d02e6067437886ed05c60c1c5e9813f1722347c7438bbf115a18344808e7918450ece1d5887905b2342c61187af1122293468f8f5b1e7610dc3f58b1c860f21e49ae817310f62fd42b0813f172204745bb83ab16662bcc55684311b76298c53489f51352359449b8b09069222441028265097a2aec0e78b5b205a158c5f282d92191) (q (ReplayFast.packedGroup 6 0x45ac03d891b0bd6015400a879b1d9a152c29c920f26fe1f0c3de861b233225c4453938714a54e261858bd0a70f4e0c37e8ca71f5a4e162458379123a227a9c1d3092703122c97c537fa2d64a7a907c5eb241e1a529bdc7d514fd4cee7ce933b183d4cae08e8883175945ae455807b123617ac00a916b12e1246e02a891b26561d9c3c3937b0022059c0e0937d9d9a1a529bdc33d05ea4dde1568200a6e3126c24e8010a657246c02a8463265607049b6c01126bb126c9adc49525f14cee3e98c2ca65722bc34a869302ce17c4008849b14a5482e905926f90fe3062905c87f16ee43366118b3117a5246e00c8015123621a4437877b0a4a118c03090cd0d25246e02a891b0f0e1edc766920b24de0704008806f05e2080419c92f9264f1c44747526f8d2a0574008806f05e20804439886d0d25246e02a85470a9600642928463244a01849058063002a05ac34a926f12361a6c2f88a52a6132dfc61a8c2118522f1c5ed8c2f061620342108f229237004448d92f99f5a3e6a48dc2f905d6122c48d82370f864a7e08e9059a0b230ca48dc8a7043a246c3de8d7f24fa247248dc7c510c6246c93ec6fd14a549be00a816b0d2a0ddc919c7112011482e9059225838206e434ac69510d61a62905c01100de482c178886d0401482e00a801100de05ac178869b10e608021bbc4a1093e004202ac37700aa152c29c920aa41f466430d520b9ada374452951e58672434c06d822100c946660c3816a8563017c1584d239a464d0a02ac3770bd6015403e80151156460c8b5c16b030e41fe2a5861a86ef41fc3b3878706ee16fc2e090e70a9645963ab9124a2ab2ddc5df8bd320262e4265acc2516f62f5c618830b101a32d289bc145028e0634071512d981e2efc5e98b9121862d6a892c11d217a2fe2885cbc117aa2e4c608906916b943a64438c26a1932f9c5c98dd916b935862478d608eaf17c4319437786ee1d5c6b690c8a1a74d3c1dd8360a1931b8429c85470b9542fe2f890218a9614e431947578f6641fa1bbd07f0f0e1d9c02a807f00fa0054235850511561c5485d869302d621cc2f8805f030e06240c288d321ce0d9c2a5854f0a8e1eec3d9875b0562080412a838106ee123c0a39021186230b460a8b7d17b22d847f28756a04330e481090bd823a2214612507f80aa01f400c80150a4a118c030816b217641fa448c89117c538be71790bb91561c5434c507f9c5e35b434c4e2f90d61a546b6c70f14a50156457833d1c5e17ac63c80550f7a35b2529ca531f7d35b6717907f00aa35b4859c70f0b510f461e8918aa0ff01547178d6d0bd60eb42d4505990fe30926b6c8af0bd6006438a8d6d0b7e152c31984991d1d38be02a87bd00aa1ecc00c88af00aa118c6b68e2f1f8b17c42d44d6d8e2a20846b64e2f915e1a4c38787150b5326fc144c11d18650156457833d051201542f5918307fa058420480151c5e1c3c2a5854f0f86147430d85a900c93dbe1eb93269e0f0f5c1b04e2f915e0cf414480550bd6460c1fe81610812005434985710b7e01949a1854b0a9e1f0c30d85a99c5e16a26b2cc271a43221c5d74cf990fe303c3798bf490ab30bc5fb86f3182116a603f807d05ae0cac26284cb090a36ac93680dc80ab0a243db80548b0f0954100405585122154457801908d6141429284630b36152c2a785390f86246438786ff0b0e01547b889bd11a610642d489bf90fe3c1a2d4cc2f16fe30844df8b99165a2f6a2c3c8b11a4240947858485123a402a1fdccf917f90a26144852110aa22bc28285870e1e1bfc1fd8d648b0f0a2442a85051f8a16a42a585390a8e24642c38d659aca3ca661a887f184d359661c8d2194a6408267ccc171b8a2fb2529c8851e0d246637085ca8b531d9c19e88af1e51161e3ac875b099a33e2194cbf90de6304a144c8af0652460c1fe88d302c2102428e80650f361f1410d82d705fa0a2418e92511a410ca642a88af00321414292846300c2018c2a78a5310de17c42c3868f0dfe0ca41fdc8d3119a111448f43299ede30e46b2833d00fe00543cd8f9d0f8a3c2c242824d07f610540f9905906510fee23483fb067a01fc03e843f043a12ac12682008b0f141442a84630032149403080630a96153c52985f10b3622bc2d4879b1f8a35b440585870eb21d6c26689188b0f015461c8f9d204241fc859858711022fb2859c8811f45161e2c384851e15161e5108c691ae2337c5328a3d0c06344c41c911f0d62161c5e7507f910230ba529c8af0d261a6c38786ff07fa294c46a891f090a3a3a529cf6f0f8a0cf43cd8e2f1aca30e419e807f20fe294c0fe887494a73e741948f0a91231ac46064329890a0ca4146838d0792224460e887b17e522463b78c6914a62ce4448887f186541fe00a905986c20d9c1ea80dea05f30bc4408bf69edf30d443b8c309acb3dbc5f648558e2a3f146b287b70e2a3f146b28489067a22bc81791830bd610241fe81610d2621d42b885c303ee239c3e18854a05f1c5424c88af08c61a4c2f89008a04b40948178b510c8e2f82817c63f0c862d5a812cbf117ba19345a9502197e22f7493e8bf6a01344545d0888517513f164578fc50ae24c5a7e2c8af0d320ff44694d659aca1d9c24c833d115e3f1443a4d658e2a22bc6b283fd0d32460c2314d658e2a12646b285472042152c3ac9008a043) (ReplayFast.packedGroup 6 0x298c4e28a1d0ede2ef45d38bd11836096c5ba50cd8e22433408e8ed0a19b127c747507f915612942f5805520fe005c2799398a0ff12942f588ab2706015498086c70c22185c36486bd0a9e14e43ab90cd276e45943de87c3277623f447385c320fd4eee25181e706564e8c9dd88750ed2287c0fe81ff03ee041c16b8ca508c14eee19c833b00f13f1699d8fc4a773287c9cc53b7a7063b3400793999df61a729c1c07d03723b3434e50cd80aa129445586c90bd601fc03d8ecd20ff1a74731816a895b3074618927b1855129602a85a108c614e46c59281002e17dc2a58efb219a229c360869d038241fc9c184a50e4201fc25484ad2727242465944a58c6e21d41be8c93094a4e1e4849038a70741fc94f5327a01e370a866c0551b16118c2829327270e07049c9879b253e1ef43e1938325f221fc2458b77219a30629c3c05508c614e46c5854b264e17dc995c63314a54c9e00b8efb0bee22ac34e907f8e221c5482d90089f8b35c468f88b522213bee0c581b902d52a7e926836690ef17c49ce46918bd641fc34b40558d221edc02a86910f0e21dc7e2877b1df62a7c242932aa41f22bc5908db70d252a7e3bd8efb241e2a7c2554fc5915e01fc17882eb270e3b3493f869b00ee0ff40b0851927312a7e3bd8efb1f8a483c24a8517153e003c2e0927f915e17e493f52b5915e4ad27e2c8af164236dc7e24efb89324c9c24c8efb1d1d4ed65e1937b986230ac9bd8b949cd70cd47354c97865e0eec64b836090ef1a443db8876a1bf437c45c5397910e2e4243bc877272e4caa9d9cbc7186a2e649d48a7ea763497c5df532b823a4cac61953978d221edc9cb8877241e4ec42d4848b0e1e4db29d8c877217e294a8ffc4c923fd4e565e18c2b172a1f542b04877a72e1a4402a8491091e483c3bd939510ed420e8418ba0a72b17c47178c47240d21de455920f10ee1c549ca53af87ea2f0a9ccc2d700c94e5e34887b7272e16a49cb8055241e12a49c384a50d22152c29c8517273218da9d6c32f252a0e1a9d5c7d517814ea63ea8c2ea72f1a443db9397274f1c4489253a588360fd29d1c14106f205229cfc87f17a54e5e02a88ab272e4e7c2fb85f9270e01d4251539f8d2e1a4c0dc8ecd273701fc251539791561a443c3877b00aa128443b88730bee17e401e8039007636dc1c38695233205ac0c4818521ce0d9c2a587bb02820fa277dc8ab0be221de43a86970d2602ac6db469180aa1a442f5920f10ee22bc4b881691b6e1a4c77d8487090a1224785870f0b12220c8d04efb8d2217ac43b88af00aa25c40b48db70d26101c9078efb27364e5c255539b8bd622bc349849b21664e563888c4723413bee457849509323bec37f86fd26bb162444088da9df717ac9ae887509ee3bec32b8ef0a6bb4d7428a8efaa6bb1c3c9ae4db79d9a13cc03c48778d2201546db939525f2483c245939b273e045c37f8876a73f152c9cf53a1865e0d929cfd39b241e4e7c2f585a9078e186c8cc897110da14543e193a11df53e4e7c98b82a73f122c2f5939f27394e6e245920f0bd64e6c52953a1813a49629cfc48b0e1e195c9b6539d8e1e004c0078ef0a737152c31a8dd11d060404298803ea72b36dc348920f00aa12a4252939524fa01fc39085390a2a329c9ccc10100ed4e5e28a8076a41f01f490753958d2217ac03f807b1d9a41fc34a5381814a041a83fd19920fd36de34888ab12e206e48cc85eb20fd30fe7788efa8d2330fc34880551b6e4e0497c5391801e006a9c0cdb72702118c9129391272735b400953918ed24e442fc934b10fe28129c8c337271b22bc43a5385807649629c0c8af08c62c8434985f7237346e450248778b12003c43b9094a6db003c9aec11d21293f167e286929b6f22bc23192250a72126485991a11d06331c623c88911b530fe9ae869095d32ba45d6838f17ad2ba661f8c468d23118c912805526da1a446db9385095a12a49c08ae91c5e1a4c38785a9121223329c2c463244a42cc57493850d2936de23192250f3636dc25684a927022ba47178d6d0d254e062a384630d361a5443985f70be217e401d8efb007a152c9c683869b6f118c859850515d236da859c7150d2638be2fb85f900f136de85d869b0d2a004c0078e090be21c045258a5922c6279c31f86b11b6e3e82348d36d0a8e14e423188ab1c5e06e4348854b15d2172c85987bd0dc142ce43586910c6622ac2d44ae98026003c57485249c5f22ac436936d08c6015434a81c1095a12a485983c70f8649647178e82a16722ac0e090b30026003c76e536da6da118c02a93870d364e0403d8e631556234a9c2c8e111994e06231936d00aa4e1c349939127264e049c2538d89924e328ccc09f23314e1623193870d264e4c2a58539253e49f49c284a4a727127c919539185d60be42a3886311c21ef494f53878bee17e403b536d91564dfc9c3938126d94e362638762a6db22ac2528539114e21ac282879b26da152c9c693850dfa26fa888cc1f222230b29c7cf9d116d4e1603d807f270a18dc390538d8c6626fa9c5c07b00fe4e143158720a6db229c4558eed186a2f6c7d4936d189e4a729c3c7bd26ff22ac94f536d9f4630d248dc06100c6119202ac91b00aa483c9b6537d97a210c45c7516b943a3e827c5c8951f15246e02a891b241e0044290916aa41f07040dc937ca2d7))) (q (q (ReplayFast.packedGroup 6 0xe1474e869527de294a37fd441070a509c74e86950d361bfc2fc93f2a8bb308461a8c2f17da305c358927aa7f70f4c19790e7a2ba4ac4a198a52a16317ac9fb90b112e13e4e44a83cd22d104de09b88ab1d5a23c476388cd119e362c63382d10ef6439a09bcead0a9614e409b93d5199b361c1e39008826f5124756813728ba14143cd87c31f2633345e24f939d5a1f0c09b94490f7a517428293fb0d3e519c5de8f93177e2f0475a8b831766352c627827ea8cf50f45318a1d135251a4a338c1b16f22f547f18b92a8d330645bb8bd31fc62e42a33c79b26763e845ba8bd1080a2e3aa32c38d15e9518e6139461910a2feaa2fc5eb217d517629c854b27aa1f0c2f588ab27f6185ca2c9008a8b7221c5d35459865e0f049d0887503ee2b32a29c80d1e194fee2a585eb27f5513619582d69de72f4c2368ba8826f015475691e9115614143cd94491b161494231853900c2018c2a587bd0f864f5409b88fd1aee23ac4748c3b0e2e47bc26f84e307be079209bd1e9289a04dc041c083177a3e4c5dd8bb51d862eda041c08317c62fac93d8be68107020c7798c1f16fa2fec5cb945184223b0a779d43d14c627d47798bf324f62fda041c083182104de48d88ab00c25104031945100c622ac43a85f9026e08c40f8915d20113b0e31f8ec2a89b47a4a16944d28a62f8c5f58be517ce515e5b68bc9170e51563f28b0ca8a7511404186b1199b307c5be8bd9172e08446668fe2810730546068b73171a020c5e7544d923622ac030944100c65134a28c86f27ee0d9c0fb8754a89b47a4a1688ab10ea17e409b820322222f8c5f58be117921dcc2108c4f21bd444699d940f288a51343588b7d17b24444185880d1ae2513e51e883aa89b30546068b73179e3204210944b86163c8aa24c7b71d59511ea078be4a82f505c5fd5445985a1ac4608540fa81e309a09bc06300c2510c48d88fd07a635dc47483651b2a04dc8f784e4a8870d9c1b083d901bd5106439869b12f23a628f4c8ab11f647a2a1fc3c51f821832a1ec8b9219a2e0c6dd8bb2a8774334a0c8b82a8730cd45045437916a1f545e08d3717a950d62f886fd0d2550ce197901d022150c61c18127071550be02b8e83071132d665a8c2aa717029401d4cb5996a2f0c9c58c30a0cb41945e3542d978a2eec3588bb4a8572efc2398bd2a84f06fca134329865230caa14cbc7186a2f6c9d4929ca84f06dc34a431386260b5a692c03b007a3492a12c32f077a0d82a11cdd30711508645586970d361c54766541f915623bc9fe86989bb32d445b69017179119265f08b8d1bb22d5a320c64117f22fa43218b5e8c8319045ee864916a150765e9929b16ed506e5b78bf725362f2aa0cc43117653da60c48f689517064c5455007a00e2caaa0bcbf10d622f72a0acbd508da2eaaa08d411173d4e269c48b74a827027401d541188da2f22a07c6b1181d5036087887f0b11502e8fc814507b6079aa04cbc11d0e2e4a2ffc33b0bfd501e3f28a7ea80b17c4892540391de4ff43495401844e0d826e8c6fd1ba14ffe18b84dea7e329fc5c650bfa17e25c49f8861aa7fb170c76653fb915642fc4b8861b0e2e46629fccbb308f22e6a9fbc69327e21a6a9fac87307160e0c1df917ea7e70e141c1803b04a23a0a9f8c1bb23314fbe38787130c6e209c74190b91de145ae7d08c6914ca37d22b1d16b0ac54fb66098b5f0c9a2fa29f5c86d25193ab6756929ea7d3220c5d753e7977a3e4c3b945a9a04216a29f2cbc508e62f629f1c6c71b154f8618d8862a7bb003c0b550bf8d2642bc3484ead8a963a2e29c93d52249206e6e0907e894b3a2c5c643f9901e206a02ac4a5115e01542fb938309ee13cc2fb83f9115e3abc97c43f98bee22bc9ee869d080e21d202ad0bf0f6e01542d090bf0f7a152c252869f0a0a1e6c29c85250bd61b1c98087c326763ab424c83f91aca157c45a939d94c6299450e8a330ede306c7d38c189d5b4be424a939d14a50fe6457849b09120cac1fc93d91d5a21d29ecc33127b10fe645783f910ea1da4155937105ae1c541fe869ca7bf0bc417582d6a457125419b922aa7bb126c38a8012a7b712ac9c1c1c127054f6619e8232a73b125c3ab870f00224e729ebc71127aa321c47353d58e221d5a54fc331153d42fe85f929ea7a706f474153d18faa2eaa85fc4a5217e4f3e24c9008880b203492943f9880a0fe416b50bf8e2242fa9e6cbc31d0e2e529e5c36106d20cd406f53c996fe2e648718b62a783305c5f68b9917b627cc5b153ab8d860192264d3c1275622d2252c4c9094a4f1e3c3877b21ce4f169d3929ea7870ccc19a8ef0a7833a1c88153bf86ce0d841df80dea77b06540cb8366a7770ef49d0516585f2239a264c4a50f0e1dec2a5853922c9131e26384c90ec1434e19790d28c83193c3208b52a7330cbc1b35165a1ce4592671c8ab11ee338a9c5c42117ad4cae1df93a0a19b109c2108b849fcb3f947c38bd6a0ff2ef469b8bd0894b41fc529932b219a070402a907f094a1b1c30886bd0bd614e438786371d064e649c592f8a76f4d3c1b453998f7a4cae83f929e8c2b0be430a50cd80aa129429c85eb0c224cac83fc055094a1b1c34f85050f3641fc0e088e111ca1c542a390cd2732004c0078e090022279c3de927b00354e66175849f0922218c282879b0f86359499d88b51f8a) (ReplayFast.packedGroup 6 0x4fba22bc90908ad31ee271889509b925e63de93c48a33113463d44f3a262298a189c33d0556105a11bc237002e17dc27984f70a320c4c34988ab0d37408452945a98ce249aa28cc8a711a61a6c4bc887508022aaa189cc7d046e13cc2d485f70032005c02a85050f360c4c28c88ab23d2508438b871127ee3e94555805f030a145c28a87c3046246b4804939926763f143b78a23135e020ca16911128d22db45c38b0d179146b647e84e3219347bc4744f9fa86e3554a0f4519862631f411b85a909e217dc00c801700aa14143cd851900fe01ec28a927d0e42145c2a587c30c6e517452492f901fa20ac6bf891d065e0f1c9fd805f01be2b32415cf2910fe2efc2138b908a33294c38787130025118e2e4882a8627432411b84f30bee22bc34d816112f231f42d480550626465428c87150e22004c28a87c308c53146198887488c7145c99d80170a0a1e6c2a5854f0a2601947e2944f05521dbc20c840f1ae2068419893d9147a31440718d6505ae050473d82fd2476118a28cc313219208dc27985f7115e1a6c0b08c7d0b52015428c85150a2e1f0c45785050f36144c032944f05521064207833725f114662fb88af09e625e4009870f1f3d0c4e11b84f30bee22bc34d816112f216a402a91e30e2a23f400991ad0f86146400c82330625478e11b84f30bee22bc34d816112f216a402a91e30f86146427b887527b20c4e2898312a41f2e943588b9ea3c7004c38787c300323c2c19b83c704a60e0a8d6c331087e0f4c74550c9846e01542d485f723d21bf47cfc4f7115e3abc7854e8b881e0b9c26f45198f0e1464189c441062601926b6c86d070931f63de85a8988b2a2c96245a9846e13cc2fb93c50d2622ac2d44a1590da266a500cb8704222db23bdd24d081d0c4e1548312873f31141cd839f16d5161e2dd85c910c5118e5fb8889175508de75682370a8e22bc74580550a0a1e6c50a841914022c843498697241e296463e855f1d9a100c22682d10f7a01fc3bd84632676152c3e1861b0b0e45240fe94311aca4e749c7477b8ef61ee42c34a01942a3ab411b8547115e0154780927f0d36100450088cd11e2224c44a890710ea30fc0fe838325f128062a38a15115e08dc780869b0802058493f84191d5a3a2c02a8a011ada1c44873938d03fa3e7c29280630a9633342344f9f8a96186c8a494312011391647c8a929adb3ab450a84190a0a1e6c3db8a49a1923ca443f916b1831161e757858694033c0493f85050f36280403c8a3928a61ef400d91ad271e1f546278f9e942b3ab411b8547115e3a2c02a88d3142a483c52c833d23c5285645785051e0249fc34d897902c235b48f48715142a0cf47228010942b1e6c5008a39142a1ef400d87d5235a279c7cf927b18d21ac45328a4b18b2292447e828101ba3c9c30d889909c146b600d87d500ee1e6c3dc89ed1052278c4068e0b24a646b26b6c8af1e0225e4a29833d081e0ab46b68010a8a73c0493f91b899d7288c1c88ceaa8834afc52553e184960bea864cc2122d630d2758c82312024f826f5cc3122d6307252cc8af0d261a5c2ca816100c91a3e44391a0846f17c452994050bd6514c3e187bd0a9e152c292806300c2151c4578e8b00aa14147588deb23d208dc2f585f901c617c4439886f115e1e6c99d8a592882225447e84691f8a079c20784110ede052414c868f1432288481288ef145a337c4058c8d2191514e3db9404a88b1f5449c8d54a88322bc4758e0b0e2a3ef67de8828a83f51145f34f3788623552745c547115e01541988e8b283e168430b9301249a3cdc54f541f8a963a2c2f5861b0a8e22bc02a80db283e0cc428e924d00ca103c43a82ab0ed1507e19890e6a77f1f6c5e850e78ef621d2745c547066222bc02a8e8b0b42152c6c5924d0f0e14e43db8e7f06ce0d849de81690d16037c09383bf0c723a3a745c54b0a8e0154873927f115e26f4282879b277e149429c80611d161ef43e19441283e46e49ea8a58a83f507c20c843f289f4cec7e2876f18d235c45328a3d1bea2df46138c2d28a62f62a0fc331081e07cca214fc5a676306460f8c1b16ea2f44448880d06163f14a274eb182ce1c5ca0f4a599496279c00d8a39142a29643f2863f1d62496aa20c8af23d250d45294e8b9d164a7a381c1670e061a52a13c80f17554dde9bb8010a77f151c02a90e724fe1e1c19888af0a3e493454f840f1cfe058441293bf05564fbe4f688871485439e19888af0b2a118c9268787081e39fc54f8169104a0aac6db45479d5a51242a388a727c6233446988931212439c77b945f0a49439e7568547114e51249f188cd1126234c807859521ce17ac9fb90eca1cf151c453944927c63ab4469845d201e165422d88cd112a04dc02a87c325f251048734dd1a84e041a2a3cead0f7a151c2f581371d5a01542a585391ba2294c97c9021078e4fba6e8cead0f86152c09b8dd128922474a3694551e5221fc44f8bbf184630645bb9465172151b609b8dd11d5a152c48e946b9afe4be2a33d41324b151566108bc7186a30a46178f9396fe2e64a2a8bda9ba33ab42a386690a7204dc6e88a528a8f512409b8ead0a0a1e6c3de854728ba3ca443f8c2318322f94a07927a8a8f3ab42a581370a8e1bfe89e92f88a8f3ab4a24854b0a4a018429c84630a8e362c09b805525f23e4c37f886b10da)) (q (ReplayFast.packedGroup 6 0x250414c89df0f96480c3e6468b8d1630faa50cfe316d9527e45585f129121504905908d10464f4aa4ec07d00fe208425188ec9c3b4f740098e1ca9371a6c2bb5499915617c47ae94930cb64f5aa4bc49f11d152562508e08a9271c440de8540a85b206ca1688910fb64a745e492af179d524638086c303be1d7aa47c3db09c9523686688b6a917327c2524b2180be2c82a40c73529015226455871111cd521e249871711d952165fd9417179634dc5db548381ee00eaa40cbcf1a6e2eea9fbc0bd01dd26de36385eb114e2344466844b201e168c2cc93f72419268e90089b7134551fe97786b301dd51f66699032a8f71dc4077876e8ca3186c328915ea8f342dc30d4651a16e25c2327c6510c9e2f82a3bc5f10d2e15040528aaaa8eb319c462831d09bd51ce33786189d3f17ac74f5451879e11543658c67044e0c74a2890d306c20ccc12b82f505de137c46282d6a7970f3c22a86c718ce1b3411393caa8e315c42b98532a8df179c2aa546d8be20cbc8158845203a1c3c389806e84cb17ac0b4833f04c94fee9669300a78717aca2e80d9264e4fec98048b3a89a4c021e8c6630e5e0f4428a93c287a31cbca2e88b307a13f661258fd8a67317dc2fc9338a8cf3a742968e1ca8cb06340c783629e5b3cb49e1545f969a2d3c69b8b60a8bb19bc93553fba59a0022808c81f2021215e42b93fb19c941160e0904485e30bc42084e2b8012169a34cc6931c561a62764c2a9081d35be45386c71ade23346728ec9031225c490654558e8e0784991534b945a4d2aa29c01322c551461e782270519513e50f833f10e9457e2f586189bc70f0c3f888271a491fc619c8de288fb1fc423e47df8fbe313c8af4265819a09923f7c6b50fde22d2a26c447044e0cc41b047f18fe210a445b543180f215daa10cbbf1a6e2f4a9fdc18f0ebd33561988cd500c93b8619f8ee0a7cf021c04484baa12f003c84b53d9a01e234a23ed10708f908661dd832f0a5e14b410c882727e516d618285b498fb17ac3338c7c9d470b147515131915e44c29e3c91710cb078443253c5921623529d5c1af030a078a9ced20d0cde42da8e5c6bd23954e6610892889f4b28bc68f8dc11f4a322a9c6c101270314b401f427b80c609ea9bfc0d324194dd64418baaa697157c3e44ce188423382993c66f189103d607a803aa58b0cbc3c883650eca1d9ca334c498bd631222a0c63b0a8218d2711c5f11d0927b69a58e2313d92c862f580db16414a2e21383f2a4fb0eac1da8b4890970cdc4255223a60236ba859c16108d1253e4a790b2a4171c5488051e39042218a8d6c82111d946562268c66a283125c24a8010a2630cf420b82fb02ce0042888c33f251542564de822d18cd2c86980861e8a4b0cc40b48525164140662fb86970d2605842b980649f4b1a7c2af86929dc305a4590917108221a749808ee1032e165c3734c5798ae01e22a8c75f0aa21d727c4c00f21293bbe19b92229dc31afc9d54eada03208ba63ec6bd0c3131ee19885eb002a05a459080d30a4a1b141168a9e987f45c49804c37840a08ec4aa494f8aea01e234dc575002514e60318ee08a4b1a742cb924d026f39fc20a82f1055d01563b28767007500260048055026e229c756894f0d3508de9378c20826f08dc2d08137289214942fb800900aa14e434d88ab23d238b234dc009026e08dc2d094490a4a17dc34d4539a6fe04dca2482370b4214942fb853900120154716929f08164492524cbd708622e5223dc47b20c925e6777942e90574504032477b823a152e6128547910e2eb2205cf5d0e9e4f52200c88717490c4e9268331288504de2a58fa5026e002411b85470a724d0c2a588ab00aa23ac47e8895211a1af498086170d9218442a785150f860c4c0b4816703ce05249c08401070a4022200d3d9067a1004205807728990c4e18991710d0f0cdc19f91f12445152e09b80090a724d0c52945478f6e04da28cca9f06620b143bd4137846e1af436393010bd600242d08055253e22ac28c85150a8e04dc0b48edd067a0aac207844126e9146694f8055115600248464341807e00ec31c41378d3a0c4c8b8833f1b6d00269e282370d161a2434386e90b421a7c02a85050f3625e400486fd0e221c3c38981370a96153c29c87b70f8618dc94085251d06005c00c851910561b3422b8cf1232a0d0419792f886830d04733920b278120ae373945d00be06540cb8a4925f220ac1e08f888a3330dc28c8c66986f1a7c3cd86e70322065c61b911105ce31ea09bc0090e221bf411b868b0d121a1c02a8611260214542a3917106260cfc61f408396f230b460d8bc117262d7410883a91f2d00264bc93c5046e1a2434385a10d3e0154282879b14a647a40418c670d8e115c4788009119e23a420c844d101604dc00b801909ee4c9c3db854b0f86227c805838d204a31f45fb8bf316de2fd45c487d314ed31f663e8fc50c0627dc4fd8c69135e4f9c44294689f8b2db45f18bc902e62e1a63ecb7917ce306c60894511725020e5298055278a47a44bc82370d161a242d0869f0a0a1e6c63e86e700be06540c88197278e1f0c8d68fc526761dbc5108c6919be299488880831f1250dc1ec8beb204a180a888cfc526761dbc6348a6508220cdc6e08d6498fb294c11b930100aa1a2c3448c7d1f4b145409b4c7da2e20cdc189833f0a2a) (ReplayFast.packedGroup 6 0x527e5fb8be714ea3042a43c8ab28cf4acc8045405801e527a93bc6b10c7e52bc5318a1d13ea352c93b8604a56723f43065277840602c49d0500b8f7a053271ac3a922f1388e33b900a99c707c401e4c979ae2347c9594695a01a325c36286951ba205ac0dc8d38996b41e4088497780fa018435f85710d311e162f586c71dfd12b645588e7095a23aa348c7fd0d9623320efd1af290d05360a687bb03bd12b69438e1083bf020408e8c2b03be30c43ea814d184a4a7c45584ad224a4a1c2f88541297a4bac2a8855f1f4e28cc53293b51c461dea2a8c69324ee1a72258c4211c663c4445d44ad823a02040ef929f0f3632d48928f2b061b123c3bd41df829a1eec08e814d253e338c5eb80811346304ca248c25178630ac4558b7b280a077c8d794e517d24494a5a92870a8252f4975830d172a53d43c2430d8616106c4438bad01fa2d7c55d8d7921c5077ea028081029a53a4892414d823a2f0c6128081253e22ac3cd867b0f8a096471a814d095e46bc2588c31095a17ac5f4830d0d3e1ac460989030aa223ac0ef94e6861b30c46158e791e220c32258c14d253e297c3bd414da80a047494f80810cf61e6c6158bc30f8a09645eb814d1346304c60e87d31c6a46bc4058c2515f62ad445594671a061a4c348814b2332157c2e18be91f4e20a45188a37145e0b6450e89a912ee28f43b8883b1072080c15c84b1172a4eeca70912489634e9423884b12092435aa33c0810cf61e6c08e8c2b17861f1412c8bd7029a319ca6e867b0f3604740408c2b17861f1412c8bd7029a1b34365929f134638d48d78b9528ce538c89254678cf61e6c0408c2b0f8a09640a686c717d21a7c6098b25224a150407380fd16be51f44b0826a9c6b047404087c5253e22ac3cd8e3528ce23dc4735467984a5014256cc31095e307461587d3101a2f0c12c88ab0cf63e9451e883b05fa0c3434f86970d26157c6458a31146628745328d4b276a355410183cf08320da48cc8493035e1372186cc2b101a30743e9883b107230c42568e790b0a298c5328a1d1466352c7d38c8d05720c3271ad4051c694fde06293f69c6b4a7c040811d178619ec3cd8c2b0f8a09645eb814d1c6a519c89254dd88b6089ca12877a930f27944c38214a92711ac3bf4e35823a4a7c33d879b010230ac5e187c504b22f5c0a691eb0d961b34a6f94dd224a524c71a54df823a19ec3cd808118562f0c3e2825917ae05343668c1d0fa6309494f88ab29b6537c8928f2b0a824e6c1be8cf0a9bf319c40688ab143e1da472f88ef1df607fc0fb88c511921a7416b855f05fa3e9c6f5c83b125b28b451d414d983a1f4c612880d16762bec55a8c31253a10847918a6314ca37aca2294f9061228747208a330546352c41c8fa70b0a16ac90089e5130e0144496821508e205342b054dda9ba537c7c454fb8922124c7c4443788424a742368436a9f30c0c40b8f22a9ef1ffc1118790a9eb319c462822d0f2153ce5df8bc129e32034a775477945e1f223c2c8ab0d26340ca3b94e1065e1e12a77cbc116d238cc5d9515588da45523c2c8d31a621e140c38366a9db08ac9dd54eb80321d946e154e9a53e338c4d188ab1e56524ca758d030d261504a74939b29c153ae94f94931e56338c4d188ab0d961b342a08e9d0d3a53a49cd8e34a9d33cac67188ab29be04041be869b18f200eaa72c6c713bd268e45588f50d8247ac8d789a30bf238844758aab29ca38424d1d1eb0d8223d445589a2a9cf38442e18698a9cb170c34a49a38d26170c70888ea861b16ac15089a30619538e9438e34a9c3150474e80a500c24aac2968576a8cf340c455854129263a74a3b8f0311a54e6e03e939a9c6b22ac2a094670cc638d408254df893e1dfaa49d4931e555376250877ea9b701f400b857502d61a72a6cc2d129af0624032539da73a457aa6acba5173e2e048198b4aa9a701cc23691a0a9a3319c46494cf844e5092a66cbd508362e4aa65c91b0aed53262e385c30a0601e2a63c9030c19531632f8104a987240c8d354c1945e347ca5f84c8a50f22ac2e39286a97f1a7ca0f94470d261f54a5d54bd814a38d434e85970d2d52ee2af8fa6a97314bc9ea54b7901a2f026b0cd6111dd52d645594b511d5525647582f9292952d617c88ab0be2524c2a08c87250e3a0aa59c1b3037a051aa58d07f295f22d445c8eb50fca10845ea54ad98463064a23888ea9571b1436485eb0caa519e455854128ce4f52348c69113bd52a603085a50d3102063d98080a94f22ac24e80751dc317e477054a58fee200c0b09222a94706bc0c293dca933062423252038b2e1a726d7cdaf241a06e48cc49df9b5e46649064081a53e4e9c040929f1156480c3bd42bd9ae2347c51782bc81034a7c04088f313bd020694f80811202277e4ef9124a4eb109c93a4081a53e020447f94992249472e47f91ca810304745e18c3117ae108460e8b3b15f62ad494f88ab0f36304c892877b0e22423423594a317d21ac4592942d1bd61f6c5318a5d0a16143450e89f5136a1f0430283f516f602640bc8080a947047494f877b11564494388908d0942127c7c485f107594d4619b9350a55f2f745f892af17f5472e38091caa6a312649a892e0a93f004400989e6a40712648464c3f901607ea4efc711293d0af66e08fa11bea1f6c94480250b1610640c082bd081e)))) (q (q (q (ReplayFast.packedGroup 6 0x2f4c5ad8dff2099540e44294e997e62e245e5817316dd51d67318cb4a85b2e3c5b28f0d1709442e8858be69ab3402c2a08695114e053447888eb1d7e115c6cb8d59092638442e185bd0d32319c46582cf285a22641ef80490aaa362e6c585f729b550b644f84e70cf2079265ac0170bf2492c34e413b8a821a54453814d11e223ac75f8cb51c22170c34c86cb270a403ca16813b284a4ee2a16c695029a15044788cb51d7e229c4758e110b861a649c29193285a4ee4a28c3c102211a6645388f111d623347818698a70b229c3658c67201e0b4c46752c5914e3edc348900e8ef31ee4a2488a707820cbc3bc85f90bee4e141978225195a4d7c96280d51a614f2e2399068a59b319c36686cb0796115c647831d28ea139c24681e482770f5c4538457121234449e5945118ce358c09d92cc8d33489434c4541829a1a544538a530be2150433085510c6613e42df857700c21b2c74e8d02a85b229c22b890907a6356422a8d1118ce464c7c5c2d3259a3e2c1b053c391022dba8f2c883174932d6453890514aa319c9924695829a1edc34a47798f720f043bc8e848d2b4794455814d0d2a309c8058c23177e30643f28cb51722543453f4cb58d2a309c805814d196a53a460791e5177e1f0c6118c190fca22ac3cd8b770cda37445e98ce1253a202c53488e711de24dc44a846b26524f0c5ad51e5a85a402c34a8c27177e05343cd8c1923ca540c5c851e5829a1f0c34a8c271832402c61187e51852053465a85eb177e1e6c5bb866d07f22004670800917a64c9c30c861d00921a7c36280d3252e173444088830aaa2fd45d4852d23ca3bc265ac14d0f6e32d26ffc39107462ea49598bd2996b05343e18cb5029a543c45588fb11ce202c34a8c272016308c60c87e51bfe2e443cd8b77296a494ca338bd2aa1f1a546ff8b91196a22ac6138bbf2016308c0a694471d0e543653189a90f86542660c8b9116ee51a457a92b307222ea26ffc14d0f6e37fa7c5c0a101bd37fe0a687c30d2a309c8058c2318321f9465a88ab029a2efc3cd8b771bfe23ec33988e71aee202c6708bd29bff1a545f28cb51f162fd4613900b184630643f2814d0f36303ca23863f116a298c50e89f50c0a02c4944820320120f049958110996b1a5465a8b910d2a05346ff8695184e2efc805814d0f36540e3e18c230fca29fc53194ff943a52ae7308b769bff1edc60c4cb5829a1f0c0a68695177e402c6118c29184e0fe465a87d50f362ddc67091bd17a532d661387d517ca1e6c6078dff14c61edc50e8c192512220c44087c304062ea465a8bf48d2b05343db8694a93f1f54a4f548d9d06003c89b4695829a52342f594ff0cae1a5481083ad2956186234ac14d291a53fc64a86570bd61a54810861d013a4be483c8fe8a9ff5184804900b0d2a294c0a688ab256653faa74cc7d29972004004548d8d2a402c0a694cb1156540ca8485f10f86150433086331c0623ec47e8d6528b7516c8728fd329d21f94a468a63143a3e14a85c88716cd54268049503a99622ac0a6869520164acca819500aa0f22145fb5505801e279aa81c8ab029a17c42a086610202040c319852f0a5a380c7418341112a127c85c5501a8c253fe3e194fd910a53d66f78b88a9d32f045bc941f17262f5410883a31f2d515e5f394571769532e0a687c32995539e339913c9f2721fc7948c2f178e3e4c61054e58a5e14b42bb8550a997532c97c54e3978a2fac61a8c1516c22f645cb93e520d153864438baaa9bf2fb45fe89f916c553765fb8be713f22d72a65c695201605343cd8f2910fe294c6178bed18422dfc5cc90790fca36c45b1542d8f6e053234ac14d0f6e1a527cac7671f291d4603a807900ee387234ac6950ea23e2c80453b991d6239c9cd8e10a2bb46bc4774dd187a6361a3bec03f00f251ba3a8d2f90d2b1d442f5814d07820cbc8ae94490f722c843bc827b26020194904937f0c32224c338869508ca0d841129259007615cc6e846958bd60cbc1e0827b26021864338937f24122c84032877d044a1e442cc86948efb0cbc1e092592772041a3bcc77d0ef24b128aec32f029a0f043a885eb201650b44558f8b10ea200450f8009164252443b481fd03ee32948ae93a1094203640835491865e22ac43a94db0a02416c2a88d38a85b0cbc1e085eb100200249c8866d267e4c9c30c861d1afe2b44362891d23ca49649dc810704324d0a9dcc32f00f61234129915ca72317ac35e86690c311d460a687b70ea14ce60089390a6130ccc6564cb5878232d23a8c7511f164c22991c87f18413e2e0a687c3115617c40a686610a8218cc79685510a5e14b470188fd112a4c8ca658f8aa647504c5665309829a1f0c3a892f9201617c40a686610c6615043cd887f02060864984497785960b341b34751a85a402c400800914a6053445591e911f6239c8d78e11190e25dc2de85c326460f5c64d889f26724e6c9a7949100ca1a6418e875109cd4ce6197933910ea4ee43495323a32619cc9915297a52e22d2a4fcb6d19c22f22a16d42d28c14fce19783c106ee34e48ae93f303e203e4088542da85a521e4428bb6a85b05343e1935720160534529933b0f36521ca168a63143a1dc4101900924ef0f0419793a106c202c420c949f29ba537c93b8b6f17964c3467054df96e62f3c6408ce0a9bb2db45e4880d19c1) (ReplayFast.packedGroup 6 0x22245cd40e1915623e44758c851042208c09d80e120fe0ddc82d84a12232458c03989ff001e5102070c8ab11f223ac067813b113a3bd431e8c851042208c25181b303721a5407088ab11f223ac09d889d190a20844118ee504aa066443788730bf217dc03a822518c60ac4100419983724e0c34b869d0b2e15dc3b2887506aa1e3a070c461219a0f8c674886f0bf217dc0708075043e318c3c6878f03321f44282869f1d6622f2674c6970d3a165c2bb8cb529d51a5679c8bdc819f033c34a8ce91b1e3ca2674d4630d2b033c09d8ce90cba363c34a8915299a228a34ac0cf19d2363c2f889950cba18d47768695046d363e2f8865d0c6a26544558d8e9ddb2efc43f925f1dda363e47d8e028d2b33a4067865d0d2a04ec6c78c2317ca2f4c3f28421253a298c4d4921711f64be483c8b5b1b7218945c852178cba226a6c7cce9019e197434a813b242e23ec97c8d8f1141485e67480cf0cba04ec44d4ce9819e33a448a813b20120f1c90b4ce999d24d62769c885183133a60678ed3177e497c47d867319d23f4a83fc3c111393b4e06786730d2a04ec83f8c2317a62fd43f28421116e298c4d4888917523b4c4518d7f079651a283fc0cf0ce640246748ed391f6294a6c7c3cb07823e4a674c6950276228c6bf83cb29f92bf678e8be48d2b033c488813b113619cc06741f5871e0e4c5a740cf99d222ac06792b31aca33a445580cf25664f940fa838d07a60f741ef86949123538461146959fa61a5457e941f288e2244358920f0fca2e3493a8b7295fb3f4ca048afd14c626a4a8488871da51a565f18b8717ce2bd45b641f599d2033c47e813b1139033e9f280cf184e2fac0fa8695172e0f046904695985a2f6460a8bc50d2a2d841e68d648d2b106c1c681d120d2030c236834b175e35d41e589c525362df20fac0cf17b233a49f288ab0276228431e867916c207d4a6e90e90d2a2eba0facbc5172e106c6168c1517d622ac09d9069018607441d2846b08da0d2c4778baf135a35d44b389c504d6048425e80e700820bf4185838507122df4438887303ea0cec1278e2d299220a26acca69126e3a22067d3e51ab2033c1e0921b19d222ac09d90090be238b4a4a40cf9ab233a409d88a1019e19e4448907f14d224dc53189f5181a2f445f18bbd114218f44558b591d122e9c19794d919a2453490e8604819f04ec45080cf181e35ce4428d8e819f04ec45086791ab233a409d93e51156033c6b98bbf18462f4ca568b5b0fca108453489371d122ea41978cd129b22fd48a68a75243b1a5c0588539243935ce06786b11ab204ec450863d27ca52bc5318a1d13ea18140588cd11ae5487696983629ae722148048bf71c024e8234ac32f229a5264a6c869d0a72165c969921d0dcd033e6ac93e519d222ac5da8be517922f9c5a884210fca22dc5318a69143a24dc6a58dd904061a5419794252776365448d80cf0bf21b9ca4c46959792504434a8b9e9ab34f946b994571ab2516ca338b5917a2303495f8b8ea8cf516c9f28d7328ae35641c694f51776519c608545b9ae60f34a2d9008a9eb4f946b994571ab21ac4a1e8a6313ea221c4428ce9115604eca6a83cb268a020c3ce927b0a0a53d42f894958cc25442a33cb8d16ae1f94752545ba7ca35cca2b907907c2516aa2bc38d177e308c60c8b911cf62bd41f08b769ab32ed45f18be117922e1c5f3945718b60f2c1f08a69282235645a84d738276334409d88a11ae62f946078bd317224afc33c8b5a9ae722145ee8bf117962e246b98cb6a7cb33a4455813b1dea1984a338ce9115623e49058c8502763bd433093e5292a40229f2cce911f204ec77a8661113a4f941e09008aa07303c9f4c88517e14f9667488ab11f223ac9058c85104604ec77a8661113a4f9480483cd1cf54f9680488850942236a674cce92a0653349f28eff14a54f96a6695132a1e2f145f58c3517b24f949f48f932a2e2e5a9f4c3c127d1543ea6695132a3a3e4c1f0887f2a1d54761e092f8aa331984529540997262eac5ae9409084e0e4c0618dccaa23390c2ae4ce999d2540c5298eff2a32544277fc38d288e3bfca8dd07925f15466529950319d23ca497c887f20f20f04a875517a0d20f845b055158cc2099c31a5513981e544643f8c16aa1f2fb45ed900b1731540ea6e8a52a9b352d41b1836512365362a6ec13b19a15266197869710ea52d43fc836328b2089ca4c514d865e17e42fb914d19c63652674cce9299b0f1c97c4ce994a604ec4898ce8a96b027c0c380dea66b1e8494450bb982e402e95f8b629dff2efc6138c29181e2f4ca158b5b2842491485346958732429a0a6c5a50b3a219a09dc14d0d2a229c09d85eb1d8e1b1c449861b2162186242bc8a711e21a447db88eb1d7e3bfc46685f71a62492c7088189217504ee0a687b7027515065db8bdd17e22f2c8348b528277053434a854111e204ec3608e210bfa215c4d1413b829a1f0c09d4d59926e430a09dc695029a150445388f12016356409d93b8a21735e4a344dff96f22f045c98bd5299a0e8ca6e413b8a821a54453814d11e223ac8058ebf027635648028e110b861a6436594751df652d4235880b2216540c6ff8b91266a2f4aa86cbbd16d22e0c0b98bb29bff1a540a685411d7e202c45388f10276402c6ac900511d611ac8858fc5296a540c5bb8b91181e)) (q (ReplayFast.packedGroup 6 0x4d4644491a0a4330f7c33c9218a69b45cc5b1532f91122ec297ac491263d4b06007801325814b4e1ba834314a6402444288ab0e2a1c5c5db8bcb11b6106c24f931f25a64bd41e686791c9a540445052d397e22f2c5ee8b53074a4afc0e88db917f635d447892d2a63f23e4982c82311d14bd64788887200a2e82974c8f120cd4b7e4789004a5a749944e2941aa59b210458490d6a583004452552658f86499294dc41b1b723f8c5a352798f7a19e477a5275a0ee51ea92dc59f0bcd490e23893a4a4830314302518f8fd2463a85fc5eb217d48a60239242a403040c91451c58d8249020b8c01502e1134648384d0a29b17c48a64df9802a37e243bc71310ed04fe0e0813e918323047b85019915e4062888c8af1dc11ea61ea87a89b4b22ac9004a9780a64442536c33b238911262248a9694ab242c52a82872649243e4878a6d1b4a323a357c3a50d5d413e88f904e9603009458050bfa17e18627abc65b1ead490e337940aa09b0e9482649338cf224ca920c90925991df601c877c82e34c140b84ec5915a3b12268c66909a137e619d8df8a44b1d2ca2a4e8b8d8e4e72465c79d29f1121e2438e8a826f0cc409b44d989b250fa09fc07b027d1a8e3d586a29183232c460518180c64ba25a2c719168945be35991809c5f0cc48b7468b915a4d42344c6890d15315e7178c56881722ac205451980c61462858c6172161487645593d6a4170cf49bb47a98bd21ea2135c64d04d53fce3508ff2a4031c4493c51db89324bd2821c8a720852c963928b249e5b21cc796517f877e51b21e8c5e907a145e638694c299ab22bc66a51639156482a4a7c8ab129d3dbe1998f6ea2bf1c34997515d92064c7a888c2d5269943ce2f483ac957f0f0c55f43b38e0e0eca694c5a525bd2a5e1978d28899b133454b503d915240f2445c11d111511ee1f5847a84ab12bc12a4d8f8dfa363a856c76729ed41be363915e8d23229c3484a15891628527b1c8af22212ba61a18ae895db1c1c5764dff86664d7a4dec8a9137937562c09200937f235c4df41af835e476a6d6c62d22fd014e16a805290af0f6c6ea46f5810e022425e45418dea115e0e4873486eb4494067c457019e546c2a040cf9bfe033c42b85410be2340c6d6906f014a015467883751f053d1e4638f63201d215e6ff80cf114e215c2a085f11a061a4ca5a8dad07820cbca2c93a119e2087428087689b5b17c4a8a48579bfe033c6d6890910ae229c2a085f11a061a4c7a3805f1d3a41ba7a3cf4711a6062422f4f478b32201277fca5325824be2752c6610c6a4e343194dff819e1b2c22b88a72a32294c2f8863529ca18ca6d6c4570276365ea8c889a9b17537c5cc49a387be3d1a42bc0cf120a39642a046998a8a219a2a0ca5308af033c453813b11e22274752845707a60f049dc4457819e23c445388eb1d7e115c2508c87027622749a283cb1fea297c75284ad08d6268c70885bd0aae141434c8fb710ae106434f8dff097e15045da8bbb17662e0c5a6903324863dea2a0c8f1113618f444e838d114e23ac23585411b162e345a48b8516ca4ca485689c69b1745e44428b5a8d333afc2e188a70d321b346c545419d7e23c445388eb1c22170c235880b17c22f247e28b8716a2430c7db869110ae2714465897d04de4e9443790f2897f15045c44457819e04ec4788ea5113a229c4758ebf277238448d78dad08ae0f741ef8d97097e16f42e194a9009223442ab94751df64f8c2fb869c9d4b033c75f88f1114e23ac17c8ee7241603842508ce991b6221408740e19dce4022067c13b01c2033c32e8d8f11425474070813b019e1974450838d1136244468e8d8f1d4a41e47948ce910fe2f945e98b911846354e5ad80c31aa53a9607080cf1b1e4be2674cbed17322f1c5b193a91d49033e070921d019e0f1c97c813b11fa3422067d21d01c217c4067813b1dfe0f0490d915d112e18d43199163123a22ac674855120a214bc7665163a43a457477f83c111f24be28aec0e10276342285dd16321753bfe07085f1019e04ec330889b0c6a18cc297852d1dfe24744558551297a3b342bb805522b93bfe07086610276226c47c921d01c23bfc97c907910fe42ee85d8beca43b03847c180cea3834464115829705260c5c12b516390fe39ea85dcbdb173242ec61a515d8b321e2a8aac22b28494466112924081c3038409d9009197e23f45294f1d8cee0d52070ca5301c204ec47d91c086ab0f84451425583ea0e645a440e1a8c60954a23942114d224dc5298bf5019e04ec0708c231e3a0d5479cc88917513c765e98bbf1cf643ac72683e122aa2ea2776c991148d095612a8a528c930f648754255a90e038445580cf027640241aa90cd1e3a393412a886f115604ec7cf8a6313ea1924282878f0f160b4c40385990b4a52a4912915c8c93409492d864884ab409486694c11f3e28345318a6513ea26a451994bf04aa2e4c5c68a89159e2e145a48b891cae0744302944505420a7439d873501821bd486b4255a19a0954656c88516a50d5645583c1065e43ac65694d9229a0d52759d0d70e7533a64558e4310de36a42f385bd0b2f4e6c47743558d2e1a7429c85970dce4b4c403819506c621c419a8db70f150ac63b2878a84ab45cc6dc8bca83330f8487540e1915604ec6428ef511f2208c410867911d603845db921f0942) (ReplayFast.packedGroup 6 0x2b3412980b105de068420c88851dda303a66ac1a907ae04b45298331115e402424c8d3926de340433c929500e23df420b49ed866222bc22588f1119e23447818c67270a0b247b194428b833c44786452586be1052189c1a914a604243d888f920fe4022173c717294d04265298f43062604243db87670eca21bc09681a90d2217e4173852507b23354031853924fe49c42e085768a4b1d9c3b2886f025a0cc445787f906c2494406584470a4a147c7d787930b3e484a173c169066222bc78383d71e4a111c29287150e2e2384007841705ce0bbc147410986261d9c4378f430352294c08485f98ece1d948f8919c821308b40968331115e05a429281370e2e0d7c057864902110c4e7a1812d03521a4419888af10ea17e44f682250f6e1e343c785a30626017c40349ed8bee481c44389ec9e8704b40d48a53066222bc1e08499126234e47da87650ece0154a0981690a323d0c20b4fb5835204b41e088af1d5e39348a64eed94ea309a6abceed04d9335619888af0a4a05a47da813706b602ba65bc05f045a318a3fac7f51aad1b2e2f185568d230cc445792c508961a4465b8cd5118a1b2c3668c67212a510c92885f902d23d8c44a8a5b05524f6c3c94cd5889622bc4de8d310ffa1ffc0b08cd514b638bc15684ab038201f427f4cb788960cc445783c10ef244641b090951a62058471741a9825a06a4a368bdd17962e2452990830d222fec5f88e4d196d51ee7268b52a8db221409681a9271a294c8048691184e393459c4eef9c9a2d6a760c05700263a0c8d08eef1d81519e8b882aea8b7515486b500ba01630d2a2bc431202d515623a83030975511e19b8382a88339345d8543f9c9a2d9aa1cc71728371274475538d910a2f92393c431097a27144e48d1f1c8209fc393883e9f6f20ec74d84bc8d2323c47db869126294de61f08934a1f71c5c47541a98352294a0e6c1cd0e6938a619b8e28960343ec7c241a9a6b206a41c4d38d172106a6580812d11e246543e88389115e06a4677cbd3110a2f2a1baca1f218d06a6a818afd11e20dd454e8b2315c62fd45fb879d261a53a40b987c324ca3d2444e8ba116a640941c681d12836271c5078a3f107620e418483030ba206a434f86b311a2435c20c8cee83530744061947d0e6a2584135812103524de2a0dc9f512c626a4357437595fa23c431f8375138e283c51f8d13110a506c5bb83a3061605cc3d58ebd1cda204c40885d3083210b421788d1163a1a7c2a0541b91e2499479c540f901a20e2956c3031075344e4428c2286eb18fc4788a1d13ea258c4d48d13255a221459989fd16ee1abc1ba52ad8c7e27d468989a912c628746118b371f0a2de43578f4916b9465645788cd232a233a580c38916022e245c38b8d170a2e3c5cb8b9117261e74358863f15122b3c58791031cae4ab42154b01a8c62c049ac4f0f89364dc424e80132a092c061c48afd16022bcc5998bf5181e2f4ca238c230c7e10c43f288bf14c627d44d48dc5167218149fb8c710cf22ea41e688a10f361f0ca7f4b01aa0e1f945808a631e1d2c063f28a1d13ea352c75c940f17962f3c56d8b1b0c7e1ac4580540fa7d21f9450e8f85257e22145b78b53281719e46fd4389825a22bc1c4890523a61b2c366931519ca233a70ac337070a38541c543898712294aa04c3cd258319e486e4389825a22bc72288f922c6502438b90a3258249e41c4540991f24f3c47553e58ce624d29bbc7bd20fd4c1611587bb0f1e44648b6851728713b4648088ab26ee458c76894fb26094dde455890111d6458ca7d5277845644647cf412d825a44927cfc29705260ba412b412d825a3e7c0679377172249dc52953a592264e929bbd38d26ee294a9d2c7bd197d4dde067927791561c5438b900911fa0f4c24792bb26ee50ba7cfc12d24ee294c9d28c2317ea2f94607863f17222f4c5df80cf11561c5438b810f20120f04197849f26de42e495d8b7705ee0c2c47488f1281e309c2108f9f14c629a44fa89370c0a2aec0588b5b1c9a2b329d2cb91019e4e945295277a4ee521a9f1cd1f286d49de096927714a54f5e4438b9ca4ef033c38a871724ee402444288f111562e2446d93d7093e4dba9ebd2c5065e0f048c98111229a4e1443a945911a2287c0c980dea753221c5d05277a8c2033c9d487150e2e40244428b8917e22f2c46d8bf7290a108424f8a6314d24dbc50e893716de1e941858abb16a639345f987e51a96080c93b4f9f88423e7a9d4d3a914a54ee64448b80a7534e3406793a591561c5438b9009273b4c7c741805719494c7e24f931ea71b22145c4537785ee23a2096c12d224926061e489809e330f7478c43759e922d6a096c375025a1c0452943558f7e0d529afcbdb1b722d8a969cbd11b722d621c4c07328a627fc95f8e08825b0dd49698a5326be22ac38a871711fa043c24888e91ba60bb480483c719660e2426f84e5031e04b40f2535f94a62f4c5df8bf517ca1ba445587150e2e043c16c9009093e4c7c611935f079a4b7c607916f0c7e503c6138d371cea43dc53185d30ba207140e489f513522c743028b090cf202c47b68b76a6bf2efc5e9841b17ca303c1a18e7b16b6309c1d281d11b7223c46ba9265138a5072969c37525a6294c45587150e2e23f48048885078e123c65988db11d2374c17683830712139419d812d1f21))) (q (q (ReplayFast.packedGroup 6 0x2ddc6138f0d1f4a28f295cc8870b832ebc5ce8bab16ce483c2e088be8d1b4cec3468c1aa3af198472d8d9f1262012444a9050a37312244754f7fa35e31ba2e5c1090b96033c389870f014617c4330934723ae4ae4a068801299a341c450800925f24e746fc848b009242e48dc852d0aaa38e42f3859d0a0601844348f7ea573028c0848661121232cc97c51d7814604248e2d4cd1f0545fe8eb8b909e0f0c6c2458f06a1bf21fc08745cb8b964be24a1caa915de2cbc4a150dd8b4a201a85dc03f007618ea692c3dd12261efc44e48c184ae0a522e5c0a3090a172c3578337078e042480e8049288e209c45785f11d5e07f4096825309ee13f417482ef081e105c20c8f2709ca244ca898f210cc23a942aa86e90b9a3ca486f86b114ce284c399864d0dcf2d8c43f8b5a8d5f242446045cb8212028c1e38d45020612144139447066e407445785f10d5e38943f880571a4a15d4298869d0d2605848e286e70b3a16942e586e112260c8c3df88669cb703f41e681df203912a6254942e86330c6443bc24f0529028e05192f881cb1ac4a2f81d12901028e05188770212039406787130e1e0f0484a862b21b921de43b92f895831efc792487781ca028c0848ac110ee3ca49ce90ba90ef1efc43b4ac18146396c08448779e4a42eca7140e581ca4be2366c76716310bc617884148b2718d431980f70a5a015458c8ef081cb042433080a30f7a2284366917f115e17c419b92b507824d1407292c5289e14bc296803f228207fc2078ac11ef218c43498e2d0aee164c82840e5866e19842f887650ece3bc475280e510ed1496433885d05da0c92189c5f1115e0cc443a8313078237e408881f7025a1d94a2c8ea3296a1492366c905232a474c3668ce4a2ff0424788c6611b3e4be2357c3cb1c4a21dc1e58e250d5d099e2f886330c6a3c4429782669f27200c3c54f2587c203c273dc55b0ab2166c2f34d3387b203c2051c0a325f133c65dd8be1179e2d5c5c6841b1b711de65e48b5107322e7a16dc7b907ae49da051c2db0212028c48e87790cc235fc7948cf11cf634cc7c94cf18cc217c407e83cd22fe18dc2a188a28ef3028c48e86910211028e16d81090be2229c95c8661273a028c19783c102221de46788df928b207dc9b440a39e4a2f1c5f68bdb182e30bc5bf8b6317320c2c20d80a327913c967be939f1e3e21fc792539d8cc217c407e83cd01e245fc2a18636a12b4254652477987821de4450517fa2fe03f41e68df9226d4ae608492818cc2367a84ac06f1a713df643f8c0e9e4b50ac5ad8b9120d22efa16dc1090cc20b6a725c3cb1e49099e1338b398d3a392c34b42dba5f20b6c48e81091afe34cc790869106262ce46148bdb184230bc5bf909517312ce61fc926f1c5221fc59c4e29972e2f64616817316f91a461e58d2685b722bc08485f10d22513c33082da8d5f1c3c389862b00ae38a216dc2db25f10cb632686ae85b73df434886e1021217c419b92b91b3e0cb443b8495158218c494082daa55f3f145f342db98522f6c6108c2f16fe20343ce817305b62e641019450a503042443b870f009217c495c92af258a22548ca925b0aaa168c9404ac195824e160fe838aa58b156427b8e04a55f1254a2382ef14f649bc9cf83f910fe2e44611875782e62dda196c5f125720cdc457875709fa3bc40fe81ff0a5e4504898840f059a0cb243bc70f0e26004443b4e25866e12547124f7d82123df418992f8a40f308c5bb91f18fa63c328cec38f072e2d9284ac80d02e53ed65c08b9d175605cc5b34f7d82123d0e1f087c301e11a46348866102111a467a187670eca21c434888af021217c477881691f6a1c3c389800f229a03947be88af0eca17c43b38ef102d23ed43878713001e21c407b80af1f061edc8338139212a49fc7668e3920a103960b488af0be20c4c0808495015e10440c980e4a29b3e0487dc3cb25f1425663388c905523d8a6c2cd8504d53ed62f886330c6a52f42df869c9efb0f8c49a4f43821217c495c92f89e2317c4319863509f23356133869c931f0b54234498781fa263a189c33720f203f41e6901d0e1e450492c41df80de0e1a096c03b007a0e1a084c12d115e04240ef8bf519aa23f424488eb0626382c38a8dd3130e4ea2783c4e509be3bb60c781e499ab3efc0efc10903be244c09688af19aa294a6afc48911fa2306460808c99ab4bd48b1831311123b024f6cfc92011077e084812d115e294c47e848903be23ac70587151ba640244c3c3c7126106a64fa917282530f7c8754109825a19ec0d4834302522f745fa8bf11796294c66a8bf70212357c5f989ed26764c34a0b8bfb255e4a5c5318a6524f6174c2e88a1d1c8228cc2858d4b1e1a3a047d38c8d0ada07b44c34cd59c8a23e48b1831311b50af61158f06825306a4094812d14a60af48044313915e50e215ec8f922c622bc24c90fb273904a6189812d03520cc4457867b14a627b499d8cd502522f9458f8bc917c62f9c5f58b6d0f3a20344438f0d173e28f424c82bc825304a48044e2ba48a2aea346cc1917a22dd460f837b8f4a0c2c4068f1482533354189812d0352294c4f68801066222bc1e08499126234e47768015003207e40f881fd06f64fcc43a841724a2044438a85710d1a04a40fd88a10b7a38aa776c1a9025a294c1e0893119aa0c4c4f6933b0662) (ReplayFast.packedGroup 6 0x17ac2c98fe890374cec33688a10f364cfc2f588010012186434f881b14ca3904a798a631352101ca7e94688d130cdc3444d4f915604ec0fd8eaf126207f492a4a1f893e23ba459c3a3168d1c5619c8c788b2709942f588ab065e0f0443a8a1f0b2607f401e85011a9e093c27b8b210e2a524445986928e2b1c5438b80129a9f094c17b91b324b23e44477459387820cbc65291610705099606e88f11aca353c06e88f911e202ac2f588ab20121c4432b8c9526863dfc13383ad0b2614b42038dfb04ca3a0c99d83411d8e126c156833d1e56103c40584191eee3ed42bb86930d3e22fc5328e41110e481c5e9504397562e4c6e6c4310d8109fe218827f071e373278dc67126f13c4e6e6827e9d8f4df43464e918866435a6f4ca1d1a95370e0078013007106360f3818d0322186a6afc80d1e25353e2f588ab246604ec6a786711142402464a9343024e154427c83ad25fe16542bb4d4fa46622ac804865704cd33a63d5927a9893534c90f44a5894a018c2f591af28ea3ba49fe8fe8894b17ac911930128f11026066861c880f19c42f5926b01b20f649fd867107b2312400488a087fb17ac33690cb0a42479c36292910bce154a1abcbf111122e92195c66d1a0108ce5318a69135224dc6f484a481bb02ac2f588ab06ae01f403f871522c623ac4738c870b7a170c349869d26020374859840707fa102443a823305ae0cac622c67120a50cae85b8d5e85af0f5ca2642338f0a200419582d703ee08cc3b49193009219b458240dd86ae1c5406e435791560d5c99b882911ce522438b8ce891cb221446d435d9156128c47281b90d3a2ce400b80190a02370a1abc35d266e0d5a2fcd469177d0d762f588ab0d7a4e443808ecd0d250d5e05585eb115617e4474849b093e3b1c1ab8671113e358c6a7838d21ca02c48588d650c321a7c6e790cd28310d5e24f80ab0bd622ac1ae88750cda226c44f8d4f0f860d5c1f1435d8936127c6228ec7015622ac9b488010cda226c44f8d4f0f8642fc1f1835b06ba4f7c9804c458bd622ac62288750142357e3368d4e8bf322ac17c88eb0e22357c2fc4e43a08641ba6afd00d2011353e44d85eb21da18746af94ca8bf317ac4558d4f136e17e443a866d067e226c44f880100123fa41ab861c9bd310c41a445f9915601ec17c8dd31a9e26dc475871110e2451467e92910bd601242fc88010cda39ec0048555289e18624dbc5eb0d8e26dc46890432292187a6a7c8ab015631146a790c71bd233f63368cfc9bd30f8c7484d5f8bd6226ca24861c81bb04ec65740ab81ba02ac47e8c45943e0cfe3db8cae81bb4a8c47e85eb1156037438a91ab067d03760558d5f01ba4cdc951828111fa22aca11868f0922390c47588e900921c4417692910cda39ec6228de89abf23f46af8f1a81bb1af4334870123d247fc8f940aba54623f42f588ab10ea02ac00a833d01ba004438a833f91ce170c77440dd91fa4a8c05588ab0bd621d419e8ec70666005499b8281092247a447482ed28be2a2c06e40ab915617ac43a88fd26d602ac19f87152306239c3628cb4867f17ac47e92a326d622ac43a80ab067e3b1c0508017266e0a040078b3909221c0447482ed28bf32bc6f4c5eb1bd25124a654de98c3e18745438de8a6d74a8c2f588ab26d61c5403c857523563ba29b5c28126d6508e95188fd11564acc24783c70e2223a47c894229c870f7447e84911c860c5c47584e5031e3f029b5c5eb25461a3c03b82810a2a19b46e88fe88d1f1a3c0874925891e0f1c49252a391fa22ac38b91a68e47241c44d45f797662f045b48bc525462e0a27fd36b15990b9e0b3849d0e2e01ec03e88af05ce50bc2fb83310d2e13fc29c8722a8a351940f34dd997c237645f3544f8b3a179aa23cc7f24fd2cb63e98b2ca87301ec03a833f285f519c20b54278e861d2444d4e299c52307aa0bcc2f16fe3c346104fd597a23f543b7534d97da4d345fe53ffa5a62f8a7bcc5350eb5189e45781690c4e49c227fcf7909fe3dde0308f76a4070aac20a4627a406189a9add4271f690236484808c9b1f01fc03e85f70d361a4a189c1731841033e18981090e02033c8f48d8f279d44de9eb8bd2a263127424d8ec1110e043a754d33b117e3aa43464c9b87b2326a859c69d02d2101c99788749e3b170c366869d02d24cbca644e2592221efc78e46fd87963892370c5bf0aa5172e02383e1226d0c4e0848a530dfa197406788af0626245481c913d04cd0c4e0848a530dfa033c32e92db0b96340418992f88b97042452986fd019e172c45785f10cba18d44ca93ff0a5e14b4370944f007e0cf443a81ff03fa31ac741935b067a22bc898840f082e0b3485953ff915e17c437e865d0d9a164c7528266a7e7263c20753db8f4a38ca9ead42d17254f266138c1f185a2f645cb8b0116f94e7666d8eb8a6d31d943b38076a65f1d943b38078a58b0e2c8ebc071082d08d61698234a32b4cbc5fe5111a4e20ab4154901900ed390e1ee93fe9c5b38843c5859900c938863c782d30f151c0e7d58bb08d830e3c6e745cb915e241c3608e21232a023422793150b3e31fc3af87590e0619dc0f14109821217c42e587111156033c8d5866127aa18d4297852d1c0623c447c8e431efe3a0c24d8f2b2222202c6e990bb067a1b349318e2d267610648eb81051e861a3495c8bd31846)) (q (ReplayFast.packedGroup 6 0x3f947ad943d0466298a133c8ab0caa099a63dc1e70cde31ea764cae91d161b14364807b00fe37540418185010217ac4558ee90aee14047168083030a02044118e8b00f6375445585eb15d23ba4364816b1566287c6858d6f1abe3a740828cc71d1d3a76337914e95d306146ea88231156126c47740ab972a30c46918bd715d202aa745cdd511561df26afc11d1a462e545e18c1d17ae30945868b7a9a0708b43c94ced85de103a65ac11d178630c46918f1298fb127c128833907150c661e48047063131ee91483e50285315e587911d16152c6602392688f5b1eb45bc4ab78fca2e4a52ccc1b181a2d645ba938915762f423c2c05325cd102633784088b7f1eec9964447893e42aa0c2c5eb1156111c35e87010cce33b48848e9d0d2620043c28ecd001201f42ed85bf0eb21d6c2ad8903030a078c09991288f0b31f4223c0830bd622ac6ea84470f0a04746158a590a0a148428e8c1d187a2c6461287d31862203493d8fa10d3e28649a5869294b3020c223811d182630ac3c28dd50bf619ec612880d156e296460e8c3d0d3e1b1c3e98c3124aa174494b4b19a16217ac3638d030d2642bc8f44ab782762c842f588ab1f2a296498086c5045a38843c9876500a632d252cc5eb11561a5c45f89de8f0b111c0418a590a0a148408e8c2b183a1f4c3c293b514c6287461e876e8f0b020c223811d17862e5460988ab14b242c46ea85eb0d8e340c3c286931d3e052c5eb93fd16be106ca4990b494b3111c6ea80830bd622ac52c877d0d924c0436286c7027638843b387650ea204746128c2b18624ed440687d514ca28cc3e4855f0d3a027c30e86552249296622380830bf619ec52c869f0d8e4cec08e8c2b183a2e546188bc3276a109c5328a33187a30944068fa71abe16ac92a4ab38b7e13e459c4a59888e375404185eb11561a4c34b855f02963a2c99d811d172a30c45e19395084e11ac79a8c88917f46bc0dc88ee86e30f6c1b8457380c215cc03a816a8efb17aca399144888f37544558ab3117e31ec52c8521066222ac98086c5045a111c8ff8d61156e2a7c85980130c261df252ccdd5117e2acc2908b2114b22c644558c7b066217ac3498697241a059c62b8063088e358455b949a98af20942cc8c571bef08949084c57a0324fba52cc6c71a6226f245fcab31baa020c08e8c2b183a37dc28288bf1862315c34f9182917f14742828083183a30ac3e98c13115617ac19886c70f0a1a4ca2e8a5917ae3b345af88bf22ea0eb45d680b117f22be40168c3d258e25826fbc083023a307461587d3182622ac2f58ab31baa17ec33d8df7186230f4612880d1f4a28f441c85d124aa1a7c87791249bef020c99386c721de22fc6fb4c578a3a145404185eb1156315c3494d6189363b2262bd24b1d8926c6455911113612ace6ea808311562acc29092330d8e1dec58cc521010617ac4558d61066e126443a8f1d10523b849b44ab78a4217ac455932f1632315a559cdd5010617ac2fd88ab0cf604746158c13183a1f4c9118c31187a30944068fa5147a20e42e892550d3e1a4c34b92710abe05846458a31143a2acc55b52559cf249ec5328a331922322a919c5eb0d2e49c40b08ab6a447020c2f588ab0d8e340c7458693243f3b349fe83ad242707ec74751ff915612740b3917099131f24644938ea3e71f545328a331f4d00b60e8839900593ce679c8bf4a0f341e45df51e9a7b23c0c4028e9922e9460e61e927a9bab020c9d34c9186a632446ea5175a7b2403c97345858b16161439951618f8a484a8a4cc1b101a306226bc4d309ae49b255bc5eb0c322adc90651458bd61a5c85b920ca26719ac899512b915646e285acb95275e42d47bd4c8391122eb245fc8ab0bd61b1c3498d0302c2320c0fd849914f64ff485b88bea18f12648634f6391563cac42388ea863f0c7c1138296996b39ac3a845b782d2189c65a869d0b6e218416182cd1ec5431e455836b066e07ec8b888231042059c7605011920222ac475487b90f62fea6fac76704461e320c0cdf50fb6322c3e6818120213f2e0088fca9907100c64188d2a17f0cdc77c81a08f0b23dc3c250b3867a00441569371081d41e65c88427184d40f624f89809fab3c0c8954fb5a07a23427bfc16516713c4e5eb843717593a7647a87849adf23cc6b74e55a7e22eea6a7c0d301b921f643e8f889a4730743ed8c30917f17ac363861e8e23047461544b784222e52119ca69135208cc49b948b176512967f18ccb13f90ff62a885771672018474e4265839e12da06ec331153e111c1628414815710c47894083815617ac45580dd11e223e413280830e2241e432b8c950202040c1d68ea5267e0ddc9008e830e2a3cac95d82f32676202c2528d231fd206849e4869f0a0a106476388bf14c6299450e8e411faa3e8472a92068107099406e88f911f60ff404146898616084420d93488b2745d473d43fd8cda24d43db8521268a069c1fe408384ca4cfc33680dd11f223c405585eb11564cec34483cd0782164c28285151a9e42c430d869f01063dfc6138bd916fa307c5e28b0d172d3dfe76384c924f6298c3ce89a90bf1353e24c8eaf066e1da40ff81fd2589206e038838a8d13037447c88f110024cec132933f0cda02ac2f588a1001218646a788e10d12164c203881b184e30b440693c88b2722ac13283750cda) (ReplayFast.packedGroup 6 0x148428a851d04664d3c1ae86930d3a1b249808321198639cca518efb09c505ae6ea818501ba24044558d0b0156020c04085eb16424c9c0b593010d8a0c846618ec908a20cc424491ff150e138a0b5cdd5030a037448088ab0c1a02ac99382671642020c04085eb0d261a5c793816b1b5e06049a7882a8303178c2cc947110ce155c191804882d74c9c0c289011a16122421f816712ae23b4271869b0092208442992d481bb02ac6ea8083030a02042f588ab03021b2498086c502d6148428a861701ba07dc1978e850f0a25dc11193fd10421da42a883772709088e0c285eb1156287c47788612706177470e41f79baa020c5748dd50156060436493010d8a05ac28a861701ba020c0c285eb115607dc9fe882310421a742a894a323f214ec6d28e8e83ef375405581810d924c04362816b0a2a185c06e88ab0b2e375405581810d924c04362816b0a2a185c06e8083030a02042f588ab03ee4e0c47741f78bd614541fe8b390c2e1b1498086c903ce3a6470e91f90f0a0c542a4886081bb061404188ab066249348638a9f01ba47fc1b18227044205a40f383e7007200ec8fc416b83024c0436480ab01060614040816b1006340a0b5c1f701564c9c0c086c526021b246ea8083030a02042f588ab04463a140b588231042387425088eb10a20dd474e929086eb154c2ab86130092089c9dd416b8d8a1b240c285eb1156287c47784a11c3a0dd436485eb29b6177499386c526023ba40b5875115661b8411085570c264eec0244223810602ac993840883ef02ac99381810d8a4c046ea8083030a02046b788ab0662493486391ff1ac2099c1d68223104207da1d6d4a51a0507de198924d1ac2088c2ee81f7153e1e14165886083ef2be434f80b1023a304c60e8c3117f22f5c5af8bad1b824d940164181815637542f588ab0d261a5c0c085211d9a01f403f83ad2162500c73184a31b6e2aac1978e8503ee0d9a1d6c0830bd637544558693243e06062f580ab28ba22ac6ea86970d26020c0c2808126fe2c8487780710302208c41083ad1b5e0f9471687670eca15cca1843e59d1e0cbc742838b0a0207f43b443ad8106059c111c87d1d8106064558dd5030236bc4774181815643bc590937f0bd622ac6ea86970d26020c0c2808102ce0604716932f0ece1d949b492911b861b2ca1841819baa07ec05583eb241a02c42f586190c7a43bc590937f11565174349855f010606146b782231b1e15c403c806503d60acc08e8ab51676304c60e8c3117f22f5c5af8bad184a00b44b08d1f145e370435a8180844717ac455869702ce020c2db849b26d902ae6ea8083030a02046b785eb115602ac290851d0446342c480823306ba1a4c34e86c926020c8466193dd270623aa1aec90127fa3b342ee8cc310ba0c844044233830a240489542238156147428a85211baa06146b780830bd622ac11990b104464ff441188210d261a742a894a30d924f746af8e7327061d441ae877d0bfe09341c5435d808e47e2111c233010606146b78dd51156088c34f835d1bea23ba1aec0ab0446184436488ab046642c428a85211baa020c0c28d6f0bd623bc9c181e706ba0f949d1435d8bd64e6c1fe8c7a844702ac4558233030a35bc0418dd50bd61a4c34b8ecd02960eb41ae940308d621ec08e8223182521ee43d8c3086bb02ac455823321623a7a119c0ab0a2a37540c280830bd622ac11993fd10462084349869d0c4e4c040b390c71f9508ce6ea81fb01061dea055cdd5030a17ac455823301560d744808e8b1042277c36486c51d93469c70e49df830a17ac4558697202206e44ef4e8b830a24049654e739efe38721aec35d1d161b1436480ab046637540c280830bd622ac3be8e7311de208470e91251d3b19546c14e7381563a2c34f835d010606146b78df588d6047458ccc13172a2f0c6188bd716be4f3492290c28efb020c204cdd515d10d7674586c526021b240558dd50106061404085eb11560d744018df51c4210243b2875086bb19bc74586c50d9202ac1198dd5010606140408d6f0bd622ac1ae902d0efa387425088ef11d6214458c8d5e8efb17742ae83e5808e357a1aec66f015608cc6ea8083030a02046b785eb11560f944108d5f008e1574428835d11d50f9605582331baa020c0c280811ade17ac45583e51abe3a743be81b9196b2acc34e477d9baa16de45588ee87cb22ac739422397ae292485a8b5e815737540c288ab044602ac48091b88447020c0c280810bd622aca52877d0f26364c98086c504461d942db8edc8157020c0c28dd507ca4c0486380ab15d3099c74743e58466375404181851ade17ac45586930d2e49c40b3869b07ca492c2e180631eee00445748577855e06821f2c8ab030a020c0408dd5046615dc32a9212815737540418185010217ac455866f196a02ac0b3849d07ca1a744758ab310a2154a65ac62702d21b8434e40ab9baa06144558083010208cc33785772602431c364869f1ade17ac05543e59156127447740ab8cde079c57485dd0aba011c05583ad07ca02c40858142815704740554ae980263f2a2bbc5eb0d261a5c93881670d361b840088577007e370c2f18f8e8dc317743704233810606146b78dd5010217ac455807f00f6208c6858e8b0d3e1b249808ae9143e3b2400b94bd1672052c8cc8c7b196a200c3c982030452)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115448488ce8d97241c46788cd0d8b1b5480746c1819e0f5c5cc8bed07962ec41f08b6301860f745ed838d18161b1460b8723186a10c435586c08d8b226c34ecb9917b62d8c5f68b03157a1c940e892bf0d4245ec3268c35278240dc4fd8cd3120a1bc44d78937141a30bc82394551bca3aca34dcbdb16c636149af462786620d8c92880db05a60192309c659189517fe218830b245a12d22e1cbb914fe2e2a29dcbc3014e2e5218ac8a72161099e1338be681030c5404044ad87322d7a205c2cf05aa138a0aec013267102062058081023a05748b18c2a82bb0204205807d02ba1c04455882f224a17c47ae88e7095a48742e185c70a92189a205c081023a057445588ff120623d46158bd718621f54892853b08162f0c94e8c25297229943a78a33297650d229dd1250bfe0574481808100fa1c0430981690a75155e51e88428a03173475e4081823a02040ae870111563e2434d85010aae3d72280c11d01023e2434d85011d1d1a6e040811d1f12057438088ab11fe449445f85fe8c9f2d341bf8b828c4f331c32f8cd48a931264475453b8a5e1522205c15d0e0222ac20544378fd64812205c49903f6170c2e3840b28690206455815d0e0202048928113a2ca3d72040c07b02ba1c0445588ff120623d489285f1023a30c46158bd70faa17fc0a5808117864a7421b8a65175a28cc24f8a1f05ee30945368fa70abe3ba2040d12502ba23d408e8c3111fe30ac3ea890317ae02045f48701093614ec3bd8f2b184a298c5328113066e202c4d48e4116be498c9ed841916f64dbc6dc8b948bff17c40ae870111561a5c65a874f0c6514ee29d8d55066229222bad0cd170515262f8815d0e02331ca6286328a7705743808e791aaa1a7c20c89b08a73075ca47450191561c5c76c44f99046525a0aec31502b90b9e210825b248a22ea0b2c1651779099ea4f8bea84674ef4a2141819d364ca20b2cf0d16d1057608e8c1301022fa41338c310d620b9c5e19125046606040ae92871e5611ac0b28cc71b4a157c2ba8c2502760df46158ed117ae184c69b84211eaa03f41bc838114d228245af8b19126e074485384b9075e0bf45bd821d051d0df68f991fa82cb4494297815d823a0b9c0408be9182644942f88233030222ac7c485571e56202c1be8bad164a040c6638635027620a44178ed11ec62f5c0ae8c1d0a5a14dc59c85ff0f2605946718d1482bb0204133811d18262fa461886b105ce2f0c69b8a6714262994519842103362cec57d91250be20604455930b19160a842af85970d261a745af853902ba0744032873b0afe16ac62f437da24a0604119811d1f12155c7958c1301022fa41338c310d620b9c5e1837d198e03ec5af88291da22f5c6ac8d3686fb04741738bc3224a06041198f890aae3cac609808117d2099c61886b10be222ac4148ed117ae34dc210846d14ba26d41fa814b1969099e08e82e7178602045f48c13224a17c41198181115613e403e8c77250e3cac473846b11ee2f5c309813b0a5e331c68c8f5506fa03f42ba8a0916be31e48348267172a14ec02444f9823a449411981811f12155c27c8f2a85cf020408e8be918264494119818111561dec24c81fb11d6202c2808c310d620b9c41085c71856248466391fb0faa03f45318a6516be27d451987cb0532068421f903317290b9e0c082330ef6449408e8c130a020b9c768864e8a0322ac24c81fb01022fa42f8854917ae14042e185c70d261a74663869f18ce039c07e8b5f296a1464313464f83023b14119882885cf047489285f10466060404088ab05ce3e22313cb9504d651f44b04613a50e4e6c79545b7984e3a1c5c845998c9e2d443258b568b2f03ec82b45739de644b22b8c401181d155e2f888ab037a06e465a8cc685cf059c17380191671108e120827282b7248c003894112da0a74211815b07ed1546250905b001e04b22a4c8f7225514ee1de94d1129e08741269425155e0a3a280c1fb093213e68cf882889470c2487e44678fa6204c1508e33125a3232204c0c10c090ff67f88cdb0fb90f96101826c875b0eb461587ad18350eb67c6908116f50c5604080ce846702040678232860f22245e5423380f601fc0c08081115642f408e8c1317f22fa42f8823318620c1c2488ed111d623bc6158c251ba60bcc8fd87d514ca28cc7d3855f0ef642fc5368ee8860f08cc0c088ab060e127c3bd430791d623bc411892084670604455823309220c52119c11d04662f0c0c08307217a2fe42f8808117d2304c03d807f11562f5c3bd8a1f093e374c09d8a6d1dd20f9471c8ecd09f2331c07380fd16be155c024936f172a106c6c28db886bb005c1d64233823a06041838c2b217a2fe42f8808117d2304c59d8afb00f601fc455849b0c4e08cc1ae88ef172a2f5c6e982f30ef60cdc0d0838b0832039c07e92b516be4bac1358c1d187a25843e98d711aea51f43b7947f0ee10f9603f88ab07fa31f403b43ad8a5a4aaa1cdcc63045201921bac39b18850d7624d88ab062b23dc47543079156208c63a42338662112c455823284cf38e41834233936235846334223883a24a20fbc4df09ca11049a782d5031e119a0c2c11d17ad060604080cf274d05ae8978b6a81bb106c59640ab91a23f5446640838c0a2f82040c185239606146b780830bd622ac0408dd501560374685890102d6) (q (ReplayFast.packedGroup 6 0x17fc6dd843108d611dc23a8a6314ca373c47489a91c82031440592cc8b13004c00780111de217c45948341149600fc7418639281a1c1ca2986a111fa40e46bb8d87113627fc851838d07ba40dc84b82110f6e5012096c12d0b12278c46d45898f7a0044009800f007e00e43478e830cc2033c31c8ef50e3d04b60088013001e04b42c491a093c704b49a8479f8cda135a2c4c341188d12a60588ab8825b4e940969337001e0044009812d26ba0d0632b8340825b04b44ff80731d06015c65290a3002600440078a4b095224144888e09257e514a254c4a91cb2236a254c4a9025a27fc0398e8300ae329485185890022004c0078a4b019e2ca437c879f0022004c007803f00721a3c4f994528f3f033c59480110026003c525803f00721a84a29868f8ce61a3a254c10f1dce2392096c3cd24f2004c008800f025a0cdc25443418bd23bc20aec0130022003c553936d0c7a0044009800f00723a0c525834111b618fc321945313fe0574a4690952342326c441858882bb00440078013007200fc31e936d14960d0446d863f28a61a3c00d864313fe05741c683df079a0f641f080732342428c84b830b0f3e1edc4f3810f04220904136898b1ae235d4724479fa6da0044009800f14960d0446d864313fe0f348d08039007e18f431f94531c0a220c2c488fb22411a3e3de91768683004c31e800f00224db477888730682514c32689ff1cb61a3a1a0c0130c7a003c008834121be2bb2325d28f0da20b542fe45cb8bc23e3a16dc6d10c35057631e80110026003c01f80390f36043c16d8f890f3e1e8c0ae42db821e1e6c31e80110026003c01f80391d06192c00d879d0f4a50144f18e7b0ab2156c6cf852105b6292c2e589ff0c86236ca1383408c971e6c31e80110026003c01f80391d06192c7028ca70c7a0044009800f007e00e43cd864b1c0a043c4f387a113c6156c2f2945311b6345432389fe8c9718f40088013001e00fc3cd80390ab61794a2985591d06148477a80cf14961c7c31f863911b505760ae94050ab2156c29085e51496192ca294d858fe638626b7c6670da231026afcd5f113d35a61f090531abf22843df891c9a3318742d08ed49a2b19c46fd4c99837e041c6d68c988b37065c37244138b3616843af440d882621b42064d0397da1ac461a4cd5865e45b2663c8a525a21b84661cf0303b932a61ec832f1cce40740d9945098f74af47eb4c7580921572631c5a106ce4ef430b86de98bf1d643b08c438322078a59cc5c70ab52cb67c1921b20a12c961e58f80903b15a440e87c8964324543398f18963317b428d861f00a61e4258acb2701022d0a574c6f30dd62ec40408ba2959b22b48dc417b839e05ec25e4ab380be1b8a111c41f04452aae7e18c34950b2fc45fd86a517dd13fe566809d09fd287e9078bae9413220c5ce447ba0ca11ec9fc4a059f8e2eba4efcfa9186926c660087db1811269e5d18479179925de5a98bf11c762f2a4b0c4211175255e4889216929f2c54090492d91022fc2309c7bf199d1716383875883bf0f348168a8501fa184c19c85c5094e077a460c24f259122ae8b88e1b082121f645486d11f6921de5d286ef1745202632b85e9101202c430d869f287a21dc534487b97b62e649418c34901320244e3888313522e045ce9029173521de49b88099106202242bc7c30cae22841e58cfd105723c497c4809974a2e045a58b9d218a2e6a3eec69f24111e9e19e92028e4308b4032471d8c3a17a48a546a78a4219b4865862110de02c43c7820306a114ae10887ab0fca445a275c7b7185230841088d4a89bb26a46dc8bec89b7167443790ca89af244c6b441cd8d4e07321dbc4eb0a510c7e7278c09182a1a845f54257924610bc4a04123a31a0364464931d201d03de0df831c807b21c443985028077137401d83db008e0514654812306e2032c0eb803d076e1c7426b825701ee49a42ac8e7b0b360c7c03242578076011c1ed8145019600f41b881d7076e1c7426b8257007d135e31c852d06810ede01e803b076e01fc01d837103ae0f6c02391250f86367c7a484d709b63dbc460403d8076011c01e8fdb0f864a7c67d877a807b00ec1b881d7008e0f6c0a280cb19520c7438e9381008e0f6c01d837103ae1c74654831d0a5600f238ec21d1fb2004201ec04707b600ec0a280cb01b200f4422871d0f863b7238ed1c11c0914ae18e85f30c6d144e296852b063b1c74040872084af004c4e0900883bb169436f412387b603540ee8f6c807700ec3e1812301fa1dea091c03b01ef1f0c892403b807603ec07c90088077137401d87a71a0203dc741852f224903de26e87a707b6011c18b8857052a087412787dd01ee14b43178631217500ee26e83db008e036406580d5024600eca0982570ab214ac2968e8302160c5c43b403b8032087488c89a7002200ec2978e0484af504c289934f00ca0c7412b44dd8cc619e4892425790120a5426e838104ad202603f807b062e0a5403784dc8f4f0f6c0238f6d0ab615640ee859b269e1e9c03247dd84ae01fc03d87dc807700ec085821d049a0a4a3eec5330f5b005c085477d8fca423c6a542ff85fe11bc87f4763919a167c3b147518b7a17243b0471781b619b42908ab91b4608942f685ef1409052606d83d90ce24bec0a447018d321e2c176854510b91a6634c878a8dc3) (ReplayFast.packedGroup 6 0x6f447745998b324fb2654c2d30461329e43990729893290441f4c478eee2aa203cd22f0d56383203bcba30d422e9203ac07500f201dc0174c4387be199445145c397d21aac60344c9a67613242e186a51ca92d160408bee965323f465f4aed9b764914a2b4ad1877e4072553c86b0c32186c28e8a8381b60192525c6671881290e47f870711d928e600b8fe893ff17944ff4a0198861d624ffc70713fe17143b0807b188527fe2f288ad10d6196c383949d0c6a1d840d8802e93cf2f6c0408bcc93c725ec52e49bb87aa011c3dd927683d3011c81580fd1c8e06d40f448e58e361c6401748db8da223423c0c41912ea299c91846fd8f724972322c7bb1b25189e3db8ac30a420cfc90d855d0ea6432c310886f1d6d09be2d0826e8c1f2eac5d3879d1751164e32e87228a3336e41bf8b9c8957128401742d78686106c1a493ff2536280215ec80d17cd08ce9cd88e90b9223aa0d7ce170c1e4c6a0afc3d319b904de2d1861881bf22a42258331035e241c48488f1120a037c00a815f046604dc2f780d30a320d8c3aa83c12436225444b80630c3a353c0b1859300fe12aa09bc15f035e0ac406f8015120e1bf431394b5026d057e15880df002a06bc48382d7026e0ac416b81af120e1bf42258331057a012406f815f013e34c41b189bd112a225c36f859d0b42157209bc331089622a420a813700be018c16486df1379189e15880df002a06bc4838331089622a43aa806300be1b7c8ba45198466037c2fa82b1035e23c448489070662112c45480d31cd6195c42b84a728b23a8c255841500fe029474b434187823c2a178c3c106c50b5e06f81af0662112c2f780d31cd60d8c11688971c2e186a158c0df019e2784938927f1e024dfa119c0df002a0cc422588a914b6027c28c875481bf06bc48286fd0662112c11989bd05620b5c17883631e06037a178c1af05ae0ac40678233137a2414198844b07ae0bc4781944285e33a8c781858885af06bc198844b05e20d8c44b82d685e308cc4de87ff08960ac40d788f10dfa22a4a5a81372a3a4c2216bc6fd08960cc415e8049046626f40d788a906c6293444a82250f121e0446d887509f61562158c233137a06bc22582b11a621ff406d8627149a225c3c4862085630ac411989bd035e24143368805035e1bf42d1859f20de0d040248645112a1572162c66d20dd0ac611989bd035e23c422580632a3a189a119c1af120a23c448489070dfa0cc422588a9118a278498182331c2e1b6c16b86d9058a0aac024836106ce318c46d83c1112e183c178933100fa13f4a374233846607cc16288db056206544dd83630eca225494c878a8563236c06f806506c61d542d08895056106be22588a911a206bc47289e18d8e033a0d7c44b1152233c46885a5035e0cc400a89bb00ca38bc04f91809377017c0ca875491cb112c45488cf11a216940d7833126060b2470b8065046606540f987548dfb0cc422588a907b247841b08363019e03540658589058a019437e88cf0b4a234237ec33108960f641b180cb06c2478406780d50b1207cc16288a9121223c437e8f5105e30cc40b682f1095639fa46dc07900ee01d400945898662112c45485888dfb0cc422583d906c603541b091e1019e032c47282c503e6236c75186fd055d2396198844b115229ec20a849702d9236e198844b07b20d8c06580d523c2033c1b088a9057a0894116925901f205b49158e7e8e3f0bc4362c1f31e811a3e0238df08c8b0cc422588a906c20d8c5688ea301b6162698c8a7a86830cc422588a907ae3dbca00836301a6036c717816d00f606e41578a7a85773f6c73d41af8662112c45488cf11a234c43ff818b277a089409b415d8fca3cea0a0cd330cca32a407e85430c71044e3838112825b116c467410f8fa62f8a05bc76902dd01ce40693da80af23d42fe86c5119d00fe276851080731a8481b402f80264db200ec3230f823c5a00dce6f0691004e08788e5001f19840074011878e33da007c0110026003c1a08a4b007e3a0c02b8ef10c7221cca06870728a61624039801d0036290c5a28ec1194a396c23589e1214641a44ff401d8022004c007803f1d0618e4a06870728a616240398ef10be22ca41a08a4b0d421ba4439815d0072227c4788e09003a1cd40e281d1028e27fa00ec6a102ba283c50689f51a3e48bc9188dbb016210641b190a280370044009800f007e3a0c31c940d0e0e04b401c801b112a39ea00dc0110026003c01f8e830c72503438394530b1201cc77885f116520d0452586a10dd2006c82983d713fe27cc851401b871a0dac0088013001e00fc7418639281a1c1ca29812d003616240398ef10be22ca41a08a4b0d421ba4439886b02ba00e484b830b003a28e401790a307c606bc0a081c5246e02da0d7c86b01c606540c988d0816f07140f381af1bae12ec0c7917d13c100be2c480730022003c009812d00360c2c01f8e830c72503438394531de217c4594834114961a84374886b02ba39744ff81d10e6a285c49b9329097a11ac624841914b62a0c468401d8b1201cc008800f002604b400d830b1de2226c3cd803f1d0618e4a06870728a617c4594834114961a84374886b02ba26ec00e802f0d1e428c72e89ff03a21cd45078a0d142e27d468f8999126e48bc79d8437254e34dc3418de1016e0aec322468f8616))) (q (q (ReplayFast.packedGroup 6 0x10648e981750fa209bc074808126b2056c5a78bcf170a2dac5e48bcd04bf084401c415b82b62ed46ae8bbe82b7056c3808b9082b70b5c4d68cdf02b62d1c5b88b7322f62db20adcb0d0422303c6018b5b00722f92074cabd16062d0c5cc8c21182e2ff45e38b6317b62dfc5f68d8b26be084434d8e3509ba030c0e8858b0d4226944d680e901da142c4dc815b12ce36c4151812104be2552262d1d9098a13e4255464f920a32ba057c0af00e90386482926701c224b444d40e1920a499c07044cf91122e22262c7751d2e467a192cb9b0c9e2ed20a6c0a30ff609bc4828d5b1c2e053442484cf1dce23a472f81c1113a1314175831d064a1a5493382328a8b499c785414d920a227444d814d079624b40a68905113a0f2c07041c191d2070472f414d829a241444e826f01461fec6ad84cf1dce151493c86d518cf00bc18e882319091b563fd8e1719ca06440c58c671ab6014c34f87d10d320f8c6a884a1233e23a4374880b0daa4d5c3808bb51abb1c045c18b6917762ee45a68f8519b645ea380c8850df72e245b78b0d17951b565568b3315e6300c5df85f91ffe269234cc49309c515167ba8c76899f24146cb428393e62d6a0a6c905113a0f0407092f88147241446688cf032e226c0a68065191e0b34433874d0cda3b4404080a2829b241444e819700c6053436a86d90b3a133c29286951dca117a137c9050f621fcc2a2826f10d2227446688cf032e0b3426780650b42167476d82830a4909be3f987b1120a1e2c1378699113509be13788cc8d3315143d887f30f1a2414452889d05061bec1e3892c8a8b1fcc3d889050a8a1a6444d45458fe61ec4482886710d2226c46688cf029a065c032854505a23b6a37dc6990e021e322d8c8ad11fa35722c4c7d30f5638cc51f8a1d0ee2080c51e8a2f24c22cc42c088831476332446c85b1191a04743bb897d1a3e05cc33d86fb0cfa1bbc33f8dc10b120a841fa84191e3a3c9c7038b0f159e3c5a793cb3b15f63c5a78ecb1315a63c5e1118c528b131f4c3d58e33147e28743b882031106220451e8a2f191a0a6408e88d71e0e3ca42c48bc3176e2e6c5dd865d120e35fa2c4c331089622a45268415013e061c2c44f0782e621fc5c84d4980f63c1a3fac7b30fe932a619783851a92214e0d88dc28e8f0cbc24783830e8e3a5c47688211ba6094c0ed81f109ca434c08888530d9e1d7a3a3c48f19f60cbc18d8d0b14ae42e426f87070e961d1c0c787411d6232644018ca925293c4e27c82569e030c6c24884e49df71f6c5ba4ee985de50ba52bc31b14ad095e30691791dd1016e02d805d04ae0d42778c6d1278915be2378471083a15ba70ec9751469293e52782ae83bb23440ee88ce88bb117470e4ee98e1600ba770cb891fda1bcc0408b989cf7197474e40d581aa426a15dc2bb1cf618cc31c807d25b93b7669f92f89db31ee47134ed1919a40544674ecd8ece08ba380c70105960c9219ac333066a01d2764cecd08b611746988ec89d9b229447a8ec09d8b03547624ec9850e17f2762c3bf06c5318e63188d29d83233c46887ff050d3a5e3858e969d6f22944874e2d91d638b44744eb38b920c721bcc8a511f63d7432e87070942227c8f58379190f321c31c4e9f8f6241fa74ec8fb1135216e1ec885a9d33138427382eb064d3a5e386802e9d1f1e0c30f4059874601626d0c32f079a40744228da102813a2e4838e229d0f188c48487b7197e4652741c673123939ce4418b809cdf220c5d14e6b8cc2396c31a4509924e14244944e638662105272dc5f50be601d272ace592049392621892a09c8f0f0c6a2435b90de49341ad861b0b42187271dc30b0f5609b266ec3df19b938365ed830b03a219343928c0b1fc21cd45068a17133224dc3418abb07de4ca26fac6a1181528265048bed267e215c7854a098f8617ec46483cb0d8224b63308f0a9193341c5294877912e1b02096cf8b02591a761eb8d068d2b033c34f86dd1152037c6fa8695120a23c4464869d170e2e345c58b8517321bbc43b8a0d1416266466486831106052c5c08337082211ac81888d890ef502c7298b488d3b033c34e86dd0d2a23c460b91e5250224b234ec0cf0d3e1b7406f8df50d2a24144968e3b281623c434e88770cc2367c50488831c191a765ed8c0b16c60e9434e9281176121de3778c0516aa030c3778bcd074a07443268ae715421bdc3308d9f10ee269c826842f085a18144fd8cd3126e2834a2a8eb29c77033c36e869511e22fb4496888325022e7a496c0cf0dba1a544788df501be1a7c7f0940b278241b47fe8fe1125a22045e589f316a538365c089f316951a567048e3b0d2a49945d246959c761a547068df5019e1b7406f869f1e9249945a58b9d170246c45d04e3b9c124452717cd7119a649d2716c5c9235e0c7270ecf03119d386e4448bf09c332e2c5e68bff13e62d5234ad2651c121a52706c6e9019e1b744548e0d0a9238248044e0d819e3f84704c7c31a1138164448bee9beb033c36e89091ee2169422293550912121497c40d181a201d26f8cc952042187404e8fe89baf3d144554d8d9b1a48ba6eac32f0782496403d81bd04a64aea6e1d46503c936de058835b21c218126d7c6a522723cea6d2c493092200ba6c7c8ff10d6444a260c4c118b9353e2f785ed00ea21bc2dfc5210b7d154e28a855299ef) (ReplayFast.packedGroup 6 0x2fdc2f4811d1856221c5d586611b3e2de40408c051822224c687900d067e35fc6598df118362e4c5ea87190e360844017849f132630b445280a5292e2f046e98fe314da26ac7f48c690a0a42624c9c6a51131224e6088c23110a2fdc2f4811d1856221c5d586611b3e2de40408c0511e223f46168bd50d4a224c3cd88950f6e37e460d88991726264c5318a1d266a3e8410185051c0e48246d1872f0dc601242ce8f8f123614b445689311d5e07f403a4993a6763cea44cc4311b763644564489398220204602811d185623c461686a511fa2f54611888517ee17a44438bab0cc2367c5bc862511422e4c1c683cd086236ec6e78a6314d202c44d489370c3a2b242908a58904b04746158be70a1e209447888fd11f630b4a0f8bd5182210c46dd92bf14c62d744d4811d1856308c443940b17562de47268ac9183520960408c05023a30ac3308c23110e226c44f8e0917561edc1c68b7920c2306c5ae8211007230441bc933a8a1f0204602811d18561984287889b1c121e6c3db889916f1143e08e8c2b17ce23c447e88fb156230b4a0f8bd51822298c53389a91426143c5bc8825257e10c45ae8ac9183639344484825823a30ac4c98b9311260204602811d18563e0c412450f8102301408e8c2b0a1e2e4ca0583d71a022d74683863d03a20dbc5fb489998362f9c4f08c2f15d22ac45318a1d11312ba64c9811d185619846118887113e2eac1e083cd172636c45ae4ab1823a30ac47888fb185a507c45a48999836398444c8a61985e278643f8c22913322644c9cd1317ed22665c9811d18562094449c3c1112120964128c1b17262f9c5308c110d4219846e888a1113e1e6c4788c23185a221c45a8bab14c637e41978a1d0ee2080ca1983651b2a126449948258d3a2e4a11bc857046d143e59b8af7156209641a18081180a1a9479d8a6314ca29a44fa89a9146624dc287838d07c20f741e58b5d17aa2eac821917b03a210c47448c71016202fc5f38cb1097a080c6f2847708ea0c3c55c84d1133e306c4c9820b056a1f32287c081180a3cec53189f51b3a19e43368b5d22f62f9a196d33b116a2994720832d1cae50b2196d33b116a298c50e8ec70ede1dc46238a5d12f629945198e411352258c4fa82110416084c5b88b6b16ee2b2c585881d281e10c47d3880d0ba63c54a2288cb0ad61944287832d08564fdc5a386f11b6a09fc53a85f716ce53a419b8499203919464e989d91326253402882b50de243022c5c7c3185e45fc2758b7e88bf17ac98086190c3625c428e882486bf03648da43158cda3a9a162c6570c250ac63e1808121f6353406742378cae343c45083dd123907d60fa8b4b17020e945ce41df974a2ba45d0416797b62e644ef8c58825b116c44c88930259058627384df03662a1a085c10b019d04960c982d106be117a085c10b058a0c5481d410b8d8e0234085808117b6162c363808d0102042c5ed80a317aa0ac45c288a7136e241c42b865724123b545b5823712e202c406b816703ce27840928bd126b6084467589fc824b03f4092410b8562042c33682368217042c0518081185e229c36385eb0ce2186487680cd0ca2077c03a84f702c1077e0ef88908ca30204051810b205d08de36385eb114e19420b0ceaf26e9042e33688a7136e241c363808d056217ac040861921da25c40b08167216e079c08592f9024b0f34450854f028d042e04082b1114e26dc4838ed10d8e17ac30c897102d2059c87690b7011a05840f389e10216203c0928173046d049687682b10d8e229c2f5861912e242dc0928127136e241c7688167011a05840f38ee51cce26fa772d26d10ae220c5b3410b901e2e3c7838b6510ae042a768c8a705621b1c2f58081173219b430c897102c227846108a0916fe05cc71ac80d1851042e79e8d9f021527862918d31262d26de4f080cf1c8623443389315288e26da6fac49d005d1b564788cfc889f1b5470b87ff23a9029619b84990a9223a42e491af10524b8417981a1082e113c052816c9b2f1ec477a4d8d8e0e239a6c5cc5b0a56298a6aece4f19af36346dd4cc3a0162f6a4f1c9e30d05321e20b92f3081d28063a885bd140132164e290d08aeb2e4c2ba8b6528962e3a459c9b9169e22cc5a449b993720ea41d28b6a93732e141d78b6492ab45ec66b8db8925b1c6488049058156330c0ad458f91fa17d472d886b22f2455c32e870722ba163c64347759bea2fb2380c88716b5095637781d1256d07d612a81f517091b5645493128d3738244788a088c9f215c3dc8e091a0e23c443b83cb1f5915465ad8c03181e45ec5c8454597722ed45a6917b1705118e0ce846289a315a498844598cd2134444f40a38f7a028a12fc3850706097c7c8426f820e0bdc12fc01504a5056e4678ef71da105361bb85508147241444d866d120a226c33c89050146226c44e88a50cc20d040518905238e226c330889d071a229c452826f02b6053497b8b991842305c5b18b7f04be2fb20adc89b0cc215120a6c38d02b503868bd8b52814724140518ce5029a474c99288d108b2226c3278661238e19e407088d71ffa22045c48bb717e22d4c9e58bca8b1722045e5415b91ae3fe483688d727863ff4440821117de2fc401c8b5281d301f403d882c81c30384482814d264a22740518ce511a2116444d8679238e1984327863d071a)) (q (ReplayFast.packedGroup 6 0x2edc8b989f718d227f45b486731b3d16164438bbe8b071c1c319443b866a0d9a0b2cbbd17821e7412c830b296e160c5c1843b178a3ad40b28f15147e106450e8d4b023a080c7038bc28b072f045de8b011d6a2f1421dc8f1130d0afe0ae817f94ca3904039417d8bf6033c5dc872501462f145dd86a5105e2a4458b8bbf02fe27c466989f512f62834531817d0d021ccc45c88b50b0616ac15f89ee82ff028c5e28bbb0d4a180c3de882f13aa039452e8a6712f6284c34087330b0a13b42d585111e9a175a072cbbd178a2eec35286030a0a48bc1a18a91162e2b5c45c88b5057e05fc3e8858d00a210ec3c589d9095e1d9c3b285110c92025400280e521aa1e1a4eac0a3178a2eec35285fb13aa2ecc6e0899d976a1aac4178a6314ba299c4fa897b142648bc301850d0df21a0c340809902f228045dd84570e6605642d585d7133a25ba500d2db290d1be63de8a0117764b6c3398bb71dea1be45e34a018dde1bac5e38ee7176d275648987bd268e32fc78449a5891e0f0c26f4443888608940a644c5914a131237bc6f72525261e08e8bc283d30f2433181e892cf02f41a649559d2e23aa284c7710ede082c28443b9a24a0ee43cd886b10d21f1c61e43b99856259c61988a518621f540408c0712aa2ad457d8b3b0b8622d45328a5d146625ec1dc8db51f9e30921dccc2b12ce30cc4528c310faa02042e188b514ca28cc53189f517d2301c4aa83eb156a2bec59d8869184a30f4406879d0f4a20747d387cb16f619fc14e82a30542261c0d5939507720ef43bd49878aca15ac62984d113aa249c05d85110c11259e46b929e8cbf197c8154955978622b482c494f91e2229447448bf829a21d2413c94f0c091e1e0108a6c8ebb22c475440a58102029216bc4af05ad15ce2b98bbe8d9322c476343b98f460ee22c4c80f0b1118be2fd8e548bff0e8c2ff45f5837622fa233c7ab08cd10163d284048bdf17cc768455b874a3922016c64700590d762f9835c8a2f0ce44c3416382c650e2281c79d231d0e062f586c886fb0cbc762433b9cb63a92133c08123b5079e1978ad082db17b483d414d8bda05b2069c339029901d6069807482c7058c03a4101820201d2064c0c900e9033606680748197032c03a416982d201d2050c0a100e902b6056807482db17bc03a409f813e01d20a6c33b00e902a60548074812b025403a4017802e05b200ac01502d9041600a8104820f0054083406f97ca2ed415e826680ab0674984832f01c6079c383871b0e3201bc0a68385104e0124315863100ea015428b85590aaa140c3d98e3884d31f54670421f875e41520f3c1e7043e0cbc1c280e3104e015474288a5033a4c2403a80811f0614b490085170cb6140c2af85790fea04745f48c25182630ac1be8c30843f1284037414d865e08ac1279295029a0e120f3c19d26120cbc03f852f04d236541158252838b2dc43558b6c833b0cbc56880fd108a128424f806f033a050a071c8730bd217d472d85f3038a0e1c1c28c7d19c60ddc0ce80e3194e050e29786630c71038e72d8873038a0e141bb821f094217d424c848f0bd23e0c071827703ce0e0433181428703020408e8c0717d22e545eb8bc318262d7c20d8954843f21cc0e283850bea12641c38e5b18fa06741bb848f08d617cc67185e907020d8410f438190e607141c38e5b18fa06741c283770932123c23585f50be6338c2f4819306ca087e08e8f8317d22e545e18bd704ee14bc609863920d2198c5af41c5823a0712100c8f5140247aa0e2c6291cb617a407e9309126a18bc6d6810301ce17cc2fa887310d621bc5af8be9172a1d740618bc3038a16640058bd7074a106c1a589a5135226d4531896708d60e041bb83f30bb60a64100821f0092156c3c3855492cf4bb49a093b4838b030c0408c07038a2f5c52f848f18621fc48ad83a916f51d76040836b09322b9464341c5874a030c0408c07083647d41a58c31135a337c4b3917b0c0a046c609869f038a23d43ae4f278e0e248222bc6a108ad1b4e06b86d30a42188278ecc09182a1bac5fd4f179c9a2d8c61a8bed0d560e545ed88b50862137453143959c9a0f1c7c1839526993b965d48b7717a646fc5df4ed19fba18ca744c8e52836004a6fccc1517b207445b04df191fa32ca6d8ca63131a38f26ccc46d18c135367c38b4f16d60e745ce4b5d985a30445e08b5d17aa50546308c049a272fac5ef8bb516a22f246308be09a0731345f242eb89ce0bac27046879a06305a26ac6b12065114641387f100e90ee63d2930516f50cf619e868684ef196c1dc409d9a264d3c228838319f613541748e7d1d2e095c3f8827711da104c434886b235e374ca64809d06c9344e1c184df05d20d8413b936299d7169427084df03220b3c03248558c461c943758ceb10a90bae17593628d93035c364861a99d702046024c6582920192574c0d926552b261ef8d86956322b4498849911f623ac705870d0e16374a536c6830d0205e42768c6494c30cdc1e6867901fa2b4492c849922820ee475348938bd203f41e683371896224c2a180f091270e140a381452966035c0f348259b320d22287ca61023a30ac6118885110e2fdc5d586611126143c4128b930c4a35fc3db88f12675224e08e8c2b184622145fb8661110e2eac2f4889311f61c1c73d8e231afe37c2449cc23110a) (ReplayFast.packedGroup 6 0x348c56089df21423e74489872503ea03942d888ad1c8a12245668821001e319c57280f7037638544448a0497672ecc5a64bbd819a05125dcc917064617946ee470f8bbe1c3a5dac3cf0646123c7898a15065e2804548838303b616ba5d9c7db1765003e97a892d2376003a56bc8ff115a2a4c74b88e68e2721b48e8470f9202478a1cec7130e1e00ba0fac8b115ae3e743de8bb9277e22c40fa839d176a02045de89b0976b07d45dc93bf176a2b447ce891311620e7421389df11022b94687922707612ed67ce89131162310c5728bb5178f0f7c92e4bb98e4a07d44588bc713623bec213839d0d4a20941088cc514c626a464384af11620e7477d83431f3a0fac2fc8ad526460b5c47c8bb91a1e2b92643c7bd1f392f1e45880811783277c560c87f04af1f6c60c41f59f3a22c41f587bf04ae277c4408ae517824efc56089b1019e195c99e81f4978322c412b89df11022b947ce87bf0fa20c8c489800d10ce343c31e85cd0762033c35889b10dde39d212bcf9d04ae34949df4257916202044d88f9d15822b94444825714092b065608bc1074a2b42560cac11f392f06352842707d619846e78bc10762030c6fd8ad097833e744589337267e07d44ef4bbd9f3a48643cf8ad1076219348fa4bb9969a1a948508427214220941088ed2976b22044ef4bb3916230645d9888714092ece8a38f9c970725bc0d24b698186209a56acc19021a22c4443887f15aa277c7ce88f90cf241d25a6c7db18192cb63f187db12852b963ed8bf287631f6c5f1439d87620e7499d921915af047469143b58916123401743b1873a0e3499d83b516fa0ec45ec43b5873a0e3499d8efb0fb62f441d8c3b12582348a1cecad71df62b441d793bf073a281456b8ad11df60ed469193a526752b5e1ce8a0516fa2d841da8d2307522e5c99d83af17b2244c9bb439d95ae2df41ce8b6095af3bec1ce8ad18fb62d62548ce9711d9112621f833108920eec2428d45070629b420682ef03f23d046554a6d94da06dc00a4a6da71606dc00b4a01920636f234cc1db0d310886110836693ab040c10c48a3886248c22fbc0c319b115160618d5c86df080c412417d837a041a0b2c9a90d4d03960b285f7176a033c5dc87b701ca1aac3508bc513a22eea072c1650f6e17dc0678bb9176a1dac5df88a3169a27545dd864d10fe2f1c0be8a0f141a27d468f854506de19845db86eb1e120394478907e86df17dc45189d51776033c0be8a0f13ea15145df81650f6e18947dc417d977e17dc0678bb902fa28044ea8bbb176a228c5a6864d1766074443f8bc702ca1edc5488ad706de1cd439d88a111361bc41c688f1178a29b44fd89f5126e298ca1e92a724621894219945b173529b62fb80cf177227545dd8a011766228c5a681d1176a193439a86eb176e1cec2e681650f6e15143018505165927560b287b7177e19cc4ea4a01977e28041e38fb8940305943db925d1f06294a4eace9d24bd228e0b28e4d1fa505f60b28bc102fa1be6726927925f105f62fb80cf17722ed40518bc50d56059437c8b4d23922eec32688a31f922ecc4f9817d1705228e0b287b71e12198477a8fad178d17de0b28fd3211617da3c3c7b71b2517de5df816513aa19a44f78bc1114623ec5e38815120e1e1c5b487a50c4e17da4f7c7b1194527567e9878702ca2efc726866d0a421edc02486250aba15642dc899d266e497a4cec52124b6179c6c9879300c63b3226dc55d0ab216e492d85e709b6364a4c3c6690c4d255e48a833e91470cfc0b24809904a3734254c20309511e1e99f8fd28c5f3354a769119064b1d9403a425791f2499a0b2d3b104ae4cdc3178bb302ca4ec40408257177a1e1c478832506562e0a3c3c25719fa0592365ce03268505969d88165266e095a0b2c62f17662efc5b493b10d9605947dc46cb8c5e095c3368bc1177e228c44f462f977e4ec412b866d1be23ee22ebc3cb1abd07d632b8ac10c2634943df81f512ae202212bcbbf24be2efc12b85d70cc2521a2ebcdf11fa5095e0678bb9176a095c5e286ab177e2ef45d9862f0d962eec2eb878711f22f0475a94b10f3a29945338e4114260dbc68094f086df18f433c8661169a2edc0e8836e8f0f2ecc44f889d0c7a19e433087bd169a2edca5881d10dd6424a365c673239918be5df862f177619cc47d889b238e1f0c4518bc08c5f095c5de8bbf0f0e175e5d98bc50e4a033c5dc8bb50d562efc5c1943d064a23e493c862f1339095e5da80cf17722ef45df80a311e222945e0879d04ae2eec35087d3101a175c36588a325b22412451c80d2a1a1e1e44383c117351b2e5d9889f113a18f433c86610f862d345db94ef03a21bac8488a448baf2eec0518bc1177a331c5c1858d0a8a27dc63489fd16d20f743e1925c8b1b19e466e45858ce22282192c343177e2f045e2925f0862316c6c58a6316d227d44d483251776502c1a18545267e3ee2192c7c311f619cc4518f4919fa0f2c192425791ea229412b8113290e2efa1bcc1e1078a139212bc8a506f223d412b8fd286f3261c47a837922422ef21bcc0a30ed623d445285851e060de405588d1201e326c2cf867322d10de62c2876b1ab6014c16983791706381c7e943799fa61b445da869f01462f0447a83788b0b028c5e088f5114a2334365869f0da22e0c5da858517360de67118379169a)))) (q (q (q (ReplayFast.packedGroup 6 0x2ddc5798aad17a60e5c1858ebd1bc2435c0e78435283915060408c030f6e30640ae8a69126e299c50981bd0f862ddc19783c11c0e0d9420c854117ea19846e88bd306162aec5ad88ab94c224ca2a0c32f07820d940588e070832020460186a515e62ccc3758a751b5e2f941a9866d15d2274c6e88b5b129a2f4c32385408ffb309c4068c2c8fb738d4617472397a6367c5bb87231a7e1edc5c88c1918460fe40b94751816210641784327891e0f140f0837909c20b3473e832723de0e0c436949685d7115417583608e17052c342458fa16e22aa1b4c369045a34ec30e83630a360cd21b4c3650b1e0da237dc6eb0de6279a2e0c5210f6e19b42ae85590b722672178c32f05e1163e4388b19066914fe70b845b0a7d0c963b383248a7f1b6c70b8d31045a14fc1b38871066a15d628d87908a7f385c11686db1a62185c2ba444f9152113c198853f1c2e1b1c462822d18c60d9c2bac791215a0c9229fc3311152113c22189bd0fe634c43fe891f01b62a7c747816e865b22b420b427f91ce23a424d88e4838b3a5c321412b886212bc1a188b1105e1f5409e8d55101a2c2c5658b6d16e20714531853f143a27d4364887910fe1e746a5876f16f62dfc9fb812b04fe48bc5b985c10c9a0cb41e68b468a7f298c43c89f5027a2dec43f8b7f037a2dcc26a8b47110e50fa202c87f1b162dda1bbcc3517b630846178d8b16fd0be61fc88d883c7061c53641bd8ce604ac3db8e9c827b1f54202412b825604f41c488fb0ce604ac1bb413d8b1e0be40de813d1d2e208c09581e30a7e2f2c5fb86fb094a039229fc0810a7e2214601453f8a7e280c1a188fb0ce6227c1c68e9d0f362b4417c81bd027a3a5c41182d911c61ba409581e30df603942ba80ab0d3e0a1c3418681056605440aa90091b1222145798b3309a11bee095870b201114fe0f188fb0ce6227c1c68e9d0f362b440de813d1d2e208c471812b0df6084429f46fb935228743b887d12676449c467458f95a204ac29fcb77110a2dba263c419084e103c07242f98ce604ac6664201815a273209ec12b037a078c33988fb027a468c5668f1901ca227c8e38df1071a080447588a519c62e245588b6e8403131c2ed8e10827b06f429f88fb238e04f417c867311f638448d7939b1c46080217cc53f02564f3a09ec6731d3a1e6c47d91c7113e14fc0de81e305f21264898849d0bb61d442e3875918be04f434f850f0aaa141493d8d6485f323ec339889f071a3a743cd8ad1238e06f429f812b03c6039470882f91afe4e6a29fc12b03c619cc47d88eb115a229474e889f238e2b44072879b071a0be41bbcd7f20110be62ba86fa825706f433988fb0e0e227c17c807d0a5e176c13b87510c6604ac2c78c5e85f31c1c73d867311f60be47998cf31cd623ac2c7937106ee3d5a17ccad11cf623ec33981bd0fb6227c1c6870703c646bc01782f902264d0443588ad26762654072853f0eb21d8434f812b18be46a46f890e5193643a42138891117a298c295888716ed326e5b38baf15ea2eaa3edc70710462084426802f0ec206cc0d88f331eb906f647d86730fb6468c6bf8e9d1936402447d8cdd0ce61c1c7ab88ed23fa2654799853f037a317a3edc8fb0fb633fc72f8707201133fe56886731d3a1ef447d889f071a1e6c3ed8cdd01ca078c99d8d1519fe439268ad50b16ed33fe66e82110ee2288c4d78349193e348483c4ce38c4640223edc8fb19ba03940f18673074e3a7444f8cb31c461e6c1c683cb19c6127c47687070df61ef42bac7db0aea2e5a3edc50f110a309c57a8b768df72fd45fd87db0df5338e74b8a91094200bc2ed8c5e99bb22b470588e709363a5a2bacb851cae15d21d3c8a5074e0704a4b802e95632fec57a8bf683c7078c3398df119b10b8e0ed802e83c733745c7867311f62f4466c870b01ca2ac4235849f09423a5c01781e31d7e307c44f8e2307962dd41718c1b0bbe317a0f1ccd91562127c250802f1d2e23ec33987510b7a1d640c88e2303c52ac647d8ab111da1c1c9ac4ab19562202c66c870b01ca23ec5e88673114a3a7444f8c1f0f360f2c0078b7519c2471c60d4ab191f63d749ac470b91f622b424c8ab10a92382c7ae83cd0e1a3a5c38582f3169904d609a876299bb19cc47d8d7f19b32e9c66bc887183127e620d83a513f1331e3ea8072978322c46818e78969b22b419b91d725c12b965c88c0317ca47d45ad4ad596ca2dc45b691f5168d2b463398cfe9583197489e492592260f1c6a4848f124a2b04436838304be094c4768107109e477a560d2b3247a172407b47dd9042190e6fa88ea876335c468f876f116a14143ee4257801e50245d38257175234543d08b6684af48645ce92c1021a0f841ec8b671c6e2b82007c8b1023a348c0078ad10fb62b52007cf9d1162047469187bd001e2b044ef9337076219343218b4d1cf62b92007cf9d116204746918257001e0ec499b887f13bd25c6457897096732ce4416400f91622f04458811d1a4617ec06789b10d56003c9df8cc70186335a663c8b1023a348c7ce88f90f7a428483f8e59140a22245724cab91ca43cc2cb802e994f0f541af45538a5a154a651c7091b05321e1df918a98cf3aec45c4c4391f23914456892d1d112ece0049390801f22c408e8d23001e3e740fac9130f7a3432007c8b1023a348c5d988b1023a) (ReplayFast.packedGroup 6 0x3923aaca0916fe17ec60b8775185e1ff45fe8fe11d0e4be47268b63278238343aa47fd94122dfc6148c170bf630bc33087db17b60c2c97c86251c9a2e645b193c120661ba44fd833b12d224dc19c826b15764ca40738419083611ac79980e51e7e0e2a3edccc11f311e0e60b8c2f23f630d2248c05b182e30bc8fd84908d4717ec067805b0f6e308461787d3182e17ec0758b41186a1f0c3518f9a8eab037c07246a38bf6305c3ba8c21185e1f4c3cd8c290d462e6406f83c101ca0504484858d11b105061e08b7f182e1dd46058c2f0fa62d0c55e8b0317b63c3451f8a3b143a3ffc3b886e91fc2080c0a081108d472dfc6108c171f0a28846b88cdf147a40cc5b1858d282e2f6a02dc755092230d460589d10f6e30840758c2f0d463b745cc87d317b62d0c55e8b030f8630a45bf8f991f0a0e8c1088e8b1432288c5b18a2d135e030c93089670ad6159402d46a3920e1e0c35194e71e151a8e6108c2f0cba46a481c889f17322d8c1ee86a316fd1e0e7438bfd18522b047cc4755985e1f542fd88b50d56033c60545b791122e8a248c081021630d212dc3cd0b09088e1ef858483831f54173410591e2226a075c50f101a0fe42878e35020a1ff407588f1113619e41fc850f1c6a041407587fd11e2226c4058ebf113a22940e081bd04b6088c06f83c10466198418e422387f2143c71a880b020a1ff447888a50446029413f8f3886b722245fa42239cae0fe42878e35037a202c0758c81020a1ff4478825b04462d6c44d894f08d60394834866d17c9096e4a78ebf198212445d488e52229041628783f91c6a06f404080eb101622c43c188e3020a16c447e85411652039472b9079175216dc53189a904b62d6c1bf888917ca343c986425b91c6143c1fc8e3501d62f1c082c2230a1e0fe471a81bd190202043c18c030faa096c5ad810503a22fd432386eb11121cd45d48a0d1a3e26644b08f3711761a0c5df8e570832052c45684991cfd096e1ad940b04b50d6e0758d7b1cad096e5bb850f1026088c1fc8e35037a32040408783101610c46dd8d8b0bfe0e8c5318a5d14d2452423589a912f624dca0e81cf039239345bb8af316662ab40408c031dca22b4584887d11dd0416082822307f2143c71a8081101a1f540de8c810f062d6c3aa8b7700922bb472b835b0782096c5e089610bd223145df425b9752143c1fc8e35037a3204040878316b62bb472b83af06160744075880b14d224dc12d84bd09762efc20c846b0cc20aec4568c6f066239fc296852f10ea42cc05647558a1e20343aa41058a1e203408287558d3a03ac7928b5b04460fe42878e350102300c0de8c811cae236c1d280e50cc2367c7798c60820b21bc43482230a1e20345798b33155a0fe471a808118061f544088813037a32043c180eb16ee0c2c0828d3301e20f3472b838d175210c46dd8d8b0bfe31ec52e8a69229211dc4128bbf12f624dc3668765041a12f404a81cf0fb50416287880d16ee088c1fc8e35037a3204040878316b60d6c0828aed1cad0416111850f0faa20341fc8e35037a02043c183c1020a2ea417380e486b703ac668410587f2143c71a880b10d209fc6378223101a2d6c1d7830b10de1f540de8c81010203ac44b83c117521d5447786330c6a11ac27e810526521da44e2835b1a3e2d023aac2230a1e0fe471a81bd190207444068af3155a204c04087830dd21d545338a69142624dc7d884bd1bc2072c74847558a1e1f5440683f91c6a06f4040878317821d5445d478399021a944068c028eab1c64472880b115a09fc470887110de16c411188f10ffa31bc0408419086210446b090b31cae46143c1875491b7236c72b48fb925e283246dc50f115a1a9473c8a6314ce29a44fa8a13126e45ec46d88fb1791236e1d288da91f7395c0758d1b071a143c40688ad1cf2299c5348a13126e2f4c46dc80b0862074465884bd08d620c447786e90e6d21f637484d10d010d6e19888ad1a36195c2f48b1106b61e0a3edc94709a225bc0ac86848f07195c192861d0f060d9a2a0c3d324b90af63128e8320fd04d63348907113e1b44454887d11b611643108135262903ae1fc812d20121edc3ed85411016253c75f88e50922088c47888a504fe03948a480eb0a1e465c72e8e57101a12945bb422397aa20345e940eb8fb61504405894f1d7e239424882d911e2229413f80e5025a11ac37481bd02161e6c3e18661113e0f8c22e82bd26661f4454b88d10d3e238c6118aad16662bcc6018c0f16b62ea45bb881103a20c2c9948a79138a270c2e9899911f6088c629815501d606b247dcdb515890af615e81dd0832238c6118c03181e2d6c77286a103a2193491b48e3901a143a15ec2bd17c9058670b8053059e0582096c7db0a8223c4802854111e2499409687b7229104b62a0880b129e12640728ebf11e22294a4b88e5091e07043b588e3078235fc22e866d025a044411892b1020e3292471ce570a1e20345bb84a517a523661978ca905d612346e1435f8cd2468a0a4c3d90ce205241af48c5915a31422a0c5410a1d097e0de8df1078e123c47e866111d223b4436825f070a01fc07b45418f6e4cec3fe83f90f861e6c4068811102630a460c8b77010206f46018c810d4a057493d8a6314ca29a450e8e41126e4e649448e570406083c2a08ba9118a37443309008918b)) (q (ReplayFast.packedGroup 6 0xbae22e81dc84ab115417583611b8601ec9b1417f825602448e289be8257024c12a805b0122033c0bf8f291166143c1bb8bc902562f922c5c12b18050dde9cf812b1aa505fe5cb8b8516ca2e4c5c38b8b22ce2e440bf8dec84ab1edc04982bd25f1024e048809302160ddc02d825489cf21fc5bb42559e3e04d47be825513ea137643f855084ab283c43f8b5b18062f4c326825486ef1edc4848cbf1e160d463db8d08826b1edc4e840938f6e3bfa048c00501221edc09a8b99012619b42908ac30e2e486c401855d1db6178c3904093872a024409a8b9901262f6c05187b7182e1a1c06792f91c9a0f043128b631f0618f40e88fe1092e26ca09ac091026a2f6c7e49347232904d60518c3501220e545bf83a3086204d43438dbb14c6137437c8b62826b028c61a8c1706a204d45d843519586148419f866d014630d421887b71c9a4d145b185590e3a157405885cd0bba21643c38edb10de1d9c948820321960cec1a8869f0dd226b45098fb081232dfc6108377173230a43d0809117b600140518c351842277c71b44cd89ce0572048c4cd16fe30841bb8b9904220e5460b8b6307520014051879f186a02445f6437789d60e5497c8a53078219841bb8ea68adb16742aa44eb94a64d1c00244e79bd2298a266d2190009129696784fe86d303641b44497814630d45f68cd31a3e4afc5cc80cf181648c43a8922e88b302c417843fb83a20ebc08f41b9837200521cad1c900090dde0518004868347240de92f90ce621fc391431398122f345b887e524a50ad672180ce846f103c24b8495005d081e0de92f8826b04d434f90f9155504d6218838f1011016e7268fad000b30bc0028a63143a04d45cc8207021628245bf89fd18421edc4e8805a841f24545284207840e04d45cc800514c62874617820f164224545bf912113fa3082107c237041e2ff409a8b99186a00145318bdb086213745b182b506ee2224a2042b5846e0014531813517322f6c61a843109ba0ad211bc20f040e04d45cc800514c62874334823705b7367c7854237986a30bc33482db164224545bf84eb1135083e1038135000a298c4d48a1d041e30d411b858b1a3908de6178b99186a0c4c5b185e90cba1f545ed8431074a08dc6cf8bb110f631c405882030c3a2ae42828c211d7230a211bcbdb186a08dc61743139502502c16dcbdb046f2dfc09e8c28841f081c6178c350faa04d45cc800514c628740678c0b041e08dc6108f171f3508de32e8c2f13fa37ec5bf420f985e30d43ea8b9913ea28745b1820f184227f45bf8b2117b610c426e420f97da30d43558b9922424f9478b820f122a0f8a103c20716fe1f0c16d8237267e3c2a16dc20716fe305c09a8b99000a298c4fa8bed0562302c8bd82b5a8162d8a111cbfd07f63fcc28285cd0d1d083e3e18199269a341c43b8e08840f04d45cc8c2f000a298c50e89fd184205043438bed182e30d41038bdb123a4afc8338b62840f30bc3ea83951f35050619f82230252247209ac00514ba25ec5328a331c82298c50e8b43157a2c0c61780eb026a2dfc15a8c210fa6323493087ab028230d416d92891f46080c103820f0b0236ac07282a1237a305c74988390ba20c4c2fd8c910ca20d4a189cc17186a1f4c5a18abd16062fb4343842b019e302c3788ffe82833b7455e80df01ca03ac0028a65146630bc15a8c21191a0a740858c0b24c215ac581856516860a8c2ea813516fe1eac52e897b182e0c4c35085fb0d063f84330815f02824be216dcc2f1c662f6a15ac7b71852221c5d895190c4904d61eb88c880b71d54189400585b6016c5f680050cd2468c1958135186a2f6c61782b518421f4c16d94290662016c5f680eb16fe505c3d58a3d07620d0464b42db826a30d4617805b17da00145cc8f3717b6045c7cd4135985e0ad461087d300b62fb40028669120e13345cc813505b60394540905317b612945bf42db8cd2241c44d879b0da2227c09a8459071a039443582db0c3202c4282876f144626bc1a5834d083608445ed83dd16fd133602d8bed000a19a4483946a856b016c5f68005056a241c19f42b5800a30bc61a82b517323cdc8918bda856b016c5f689870009059e1eb8f80800b016c5f6831302ce0014111c33f158624741e983dd001301242e04005985e016c1898c350faa305c5f68b43157a03ac610880102ba3704605869f0d6e1ad42f582b116fe1eac33686190a0a00243b78a191ae228b451e8c8b191a436c74988391e1a252402885d117b6265c4f2856d000a0ad41f593b307a622820b3c05b06262fb40b3833f0f6e088c48e416780b62fb43388c2f062630d460b8c21100205746e08c0b0d3e17ac2d4861902ce00241ef88a086272fb418984cd14122dfa266cc290ce203ac2668c2f17b6139c61088872881139e33887d31602221c5cc8bb1065e048c6bf44df8f6e148468d813925fd0c4e5f68c2901d630bc5b18a0916fe139c4428d4300921a8c5cc84df0b820c4c5ed46a3985230bc5bf87a5182e03ac0af8bdb25f20ebc0e886250f6e30843e9883b1f6e28fc20c8a1d1d2a381a273cc2917da30bc1858bdb0cda133226fcc291a8613369c98f98892324241e9845509be139c0d984cd03c9016e02d86a309221e0c3aac5fb185228243aa8c210fb630bc3e98c2916fe1e940758bdb25f22c045cc80df0282) (ReplayFast.packedGroup 6 0x6a4187c1bd0ee906a60338069009a01ac025804f163a1dd459588d7162a1a94187898d03520b1459b806700d20134035804b009e2c743d2808b1f06250c3f28321252d06a60d48b0f00ce01a4026806b0096013c58e82c5166e1e940448085071a0f04139824116250c8616280ea861f0b1459b806700d20134035804b009e2c743d28089011611e20d4c8b10642198433686790ce60c3c5918b1f019e2c1c18f81a9141d0c861628b3708462cbc0338069009a01ac025804f163a1e9423b8a3f148e263449b8321162624d41c683c71636125e21886f488ef2cdc044808b08ed11e651f847781d62102211c06700d20134035804b009e2c743d28089011608443f284771a950c860338069009a01ac025804f163a0224042839108450b161908b1b08f22c4c9a382c488f30c849d28b1a86430c841c683af092d0c861908b0f04b213ac37a93e7083210842358b170662155c58984791686310c0de88f9115a23ac4748f611d65155e1988e0705e24aec69c81f104a63754a09807f05de08dc20688af030e005a275c321138e272c50984eb0f3647241878ef50f062d0a187cb2b1162021c045863d061e19b439d8081063d13ae4c68963161e019c034804d00d6012c0278b1d01120214043905d04e6080c11c824116260cbc1e08ca506ca039c0588119092f4b04583432188620e8c37a89c51a3e271c4d488b100ce01a4035804b009e0c845968dbb0d3e1ec48e486a7019e0c7a23bcd710aad0e56044808b20ba262c4c68d71147e4a2459f80a3166e03ac3e9883c872723c40bf432188620e8c92386f4861f18f45958b43200e1bcc3308b22858b222459142899ed229b2111d2390e6902460028288801b01949108d66800b0e540028321182e0244051800d058a2fb41118cc30c262e62111c0910f7e088c5cc8d3314a5088e162832101221efc05186870d8200345ed8c351b7603c45338a1314c627d41908091058a033c6058bed014630d41118c16858b0244190800d014635a404883210c262e6438b809116c64cfc5d880a3186a0c840068bdb08620e9460b81d1105e096455e8b031686302c5558393058a17744448c67104a02fc5338a6917fa11d423b89370bd212f46f2861d061e1344282899f1342253449485cf0fc216421c9c0b1058b028c5558091064200345ed8c35058a2e6499f8dcd17610b1604887bf06420b143129194864319b431e8c1701222fb43e186610cf228245b1868709d62f6c6618b99019e46547f082bd1ca6125c506418586e64a7c08e8d1f030a22c41b9834326f5061608e8d1f14fe1f440c2842711721a7c32e808106e635d42e1874311fe0e341908bad07262d7c0f091330b5f3c0474b432191fe123c789886d070618446ba91250642194c65185ae830b19741b98185023a1c3c39e8d1f084e22e40408373023a170c34f865d1aea1d0e1a580b12322449239ec8ff074a2d7c1d991248e1f0dcc3bd418586e60612308d1f70299104e47f88231d2e166c410802f0f1a104c3c844cb95f62ad462a432191fe0c8474b8eb10e7a1d0c3a5861b0f0e3c02190c8ff11da369438785df0642132c910875e8b3721a4475441391fe076c2098081109e213434c875f0ec218442cd4677878a123c685860d11da21b441089788cbb02041b98d1f084e22e408e8fde86e72044107c65d01020dcc3fe909f1aea109c458866d01222fb43438677041e4d7a32ec42706e61ff432e81bd1162427c336831e8cbb347c66988b118161774334865d0cee2fb4355934c901322145e947fd86e635d468f842711621ff444d88a1071a29fc45c8c9f06961f4434f820301621e34437861b019e0c7c3ea81bd122230ba3fecd1f084e1ec46aa850e8fb70f747c04373901e0dcc3ed87fd1a3e109c4ab938e86e71ff41b98d1f084e202241cc66913dd203e40787fd905e0dcc408876b0ff9204668f800f14fd203e68f8427271e22c446b81410fb7033c3ed48099aaa2f523fec8d710fe143c97c8c191f922f4a3edcd1f084e21fc5f2923118050dce68f8c5906e61dac0074787871a3d3a1b9cd1f1b7622c41b985fb019e21fc68143739a3e36ec6ba8373084e0d2c058869f11ae21fc5298ed517c90dce3c38d1f1b7612bc1a1838d07460dcc3ed8b6d11662dd43388eaa8fb7347c6dd878706e60e941c7940b16962d445ac8b25110242221b9c3a5071e12bc6ba8d1f084e22c42fd83730fb61ff45a592d316ae244472547fd9c4a30347268a1e8fb70e8c257834311662dd45b9867713dd1e1e68f8f370a1d1e0e035806900ce013c025804d10fe2c723bac87f16851d561518c368ea310dc8ee8e3c8e470cbc42291b320391c7628a92c30c391c5e04082b101211be61e480708d6f08a484346b58ba21bb4399456d829a195439790ef0c3a368c024807500ca14b42b646a391aa473c06d8d3088af1bc422b42a5929225144cb800709da49843e6881305491a3e495894512de001c27681a48bbb2aac45c8c348b53033430e425584aa05fc04880cf273e3c84287880f10fe3ca45bb8c1906161eac3f293730b5109568de82548b5321fc3f28c4d11690956048817f019e09542c6831f07f24cec97c844901ca3ca445a887f13c2299452e8c03155a2ccc5798c19146625ec70f458daa261bbc1bbc87f180509561e9845512121634248825510da))) (q (q (ReplayFast.packedGroup 6 0x14742a78c64902b202c40a894f000925be3368d7e92af1e1c51d41238cda464c28b8122892324248008490925f148456190cb0f6e452c3108d4f125d25464378d92826b215c05181350b82137c024494d91e20cfa365c6cb192914de069838a89fb1eec36d8d310a6d0a2e32a84fd0aa60a2c58241af835e053238cc71921e525260318ab28923124468882cf1c2d251e1978c869037126440d8d50928b01d430d436981b20da46ff814c90ab21545fb47c78bd21f1a4a1c51d201d25066248738926b188430e8e17215a053226fc4df0b81051606c83d50cde011ca2e92fd02890ad643982b4926724cc3d58ad892672de43d08c22925f04e402442858a4216942ce8285210d18be3da83bd0c5d1c8639090d28957127c255492b84561eec8434929824a1e4246cc6d911b1249e4348b3c92471ecc84348e38c66466c7bc48db9e7e0bbc7af48d98a3a43ba46ac0eb20bd032e3b28767019523263dd85371a9e41021cec5eb073a32d49a148c1801e22d244ec66f0c4121f67dd8c3090f71b340b1487981fa40f49714817902e4ab243bc901091e23b2194cc1317f20ca43758081180d21960a0817e84cb10bc132484f8db2385c64787ff119d213639e86a6907b306c0518c1e8ea31bec35344cb8d8202d4003404b8096132a152c04b0ea100c6025803105491a3e018804b0d1d1946018804b0ca11346025803109a1142602580310a1115be018856e902300c40258e2e901f012c018907c8ffb00c4025906a8f5f00c40258c9c88fb012c018847c8f5b012c01893f68903012c01884808e6300c402587308bab00c402585d48857012c018842a887b012c21e47878062012c7ff40ef8062012c0774783806229f23bac031209d074e01881d28e9700c402590708e8f00c486b47438062249a003c031000d1cf601889228e2f00c40258c528e1f00c402589508df7012c018894c80db00c4025806c8df3012c49546f580962522028c04b00a11b0602589448d73012c49446a78096250234cc031009636d2348cbcf0df62f2a343cb7b183a4cd4612465d9046290a0bec38702fa0e0a309d221150634aa308d2210cce2a9a2eec1bb1d650bae0408455114a23dc17545cf92023c02138c901125a09c2122c887181d08f611e824516ed16be48181e10b5e219228bc33510e619bc28b4591866a21cc28bc0d914350c9e3828709005d09c6685802e806b240c0c6832680632bcc4428ae3006200d41a8803500622214571887f1606221c5699061158e06f4575808115ce2bbc28b8acb0f4216441c683c1159e0844138803913162b7c32b85e91cc9164601a888515c600c481a4517806a00c44428ae3110e1a445694487878a19dc24788e5203a21b427c443f8e3246b208fc8ad087e0cc4566848711c900de1e48516806300c401ac11d15f500c608f803115de00d401b808111e206f447c8ae715fe2bac57b879d02ba298c514803381d61e62018c035006200cc5658591159e21fc581808111e206f447c88fd15ce2bfc5758af715b61a943d283a31b6236ea2c8c88515c6221c569858987823e0a019c033023f21fc5814033910a2b8c3dc8f25158e193c57f80310066020473d88fd15ce2bac56d86a503a21a745678dbb074a298c4fa896322f6046408f8adf016218f484e455780aa4eb229bd0870452385a113c0d91b96089c02383d503b20cd419787ad0289125e3c8808990de1d9c3b285a8810b2f743508bf080d7309c681942080d33b845c64067980a028c603404f8d723fba022c32b22fd007e025801f21ea0112026c8f124c9012e0338069009a01ac025804f163a02144428b22810b047459d8089161614dc1c683d707c22c3c5838497167e215c0678b27010a2cac4838e08892f0224585811d167614dc1eb8b0f07c22c1c1c68557163610c424b89c7138a26a468f834b1b7202c458f8e8d1da9155e08e8b3b01122c2c1ee8783168623f4693453781122c2c08e8d07167513ae43787af1cb511ee2ef8f750eb111e62ef802e887714fc30f85230a36403c21d40538f82179476f8e97003a2ee41918821005e076c34c80530ebd071645688ff15ae2a4c41081c488ef353c62044238f7608ac1b0887114e60cd21cac3830df20e2a190c5370c75087694a8633043a396a187c3bd0f7618ba113c2b5044d0b16481848f11822a4215acddf043a0532113c0d91bbe089c9b041a9866e4c1a0c6c3bb0e8e19dc74b81e114ad022e1978dfc8113022459d806700d20134035804b009e21e458e40878bd219c48168e67036a0632042c085010e2c7c350864d16d102260448b3f014603ac0448b3f0f062d0c4788b1503522cac0338069009a01ac025804f163a028c59b87a504b2447c51f8a45131a284c15a888716264014583808b163e19b46bf8df11372315a045c08701161934350873a856b022c19f8351163e3fcc59141a981122cfc0518b3700d601a4033804f009601340de8135120e19cc5a18943056a2c9c0d48b0f01be057c69f8b1b08f616220d4c67301122cfc4838135113e0e34026804f00ce01a4035804b12862c740518b370f4a08441ca408980ce01a4026806b0096013c58e82c5166e1e940d48b23061e2cdc0338069009a01ac025804f163a2cac044887f16290226044808701161a9437587d514f106a60338069009a01ac025804f163a) (ReplayFast.packedGroup 6 0x393c1c1943d14c627d44d48ff519e20a5477080e117b90e0e45685488627303c14a8bf485972dcc5b782958de61bac002808100110a4ea818293000a1bcc7df42938f7a1a44a81829301020024375885501ca235c3cd87b70f862fcc5b790830fca04b467042938102002437586e9115a2fd42a493a884df40141e38b2924ca24941c18385235e09ba0dac4930a7104ce46188c70da2064c16a80650ec6167c3ac81b50b4618642f6814d0266317496883fe82671d640c9806502663ebc2e542658db633920b8c6d91c2e1b1c454931502e21e9a130c52101122cf20eec86f0c35035602383d501aa329a02ecbfb17e62fdc7df815d168900b64068fa70f9640fc41d865106a5004602383c9002201940d38515005a093407a8bbc805b0a4c1658294802314742ec855c80130024600805d16e209940de8bff10961d04602802d181223c44528011179a0c2c07587d302e620ec5c58a4708ba24dc13081dd08322aec8c98b5484c300b46048741180a0024600805d16e200445e6826501d605cc5c588f112de1fea0b0d117138e28fc736401180ba2dc40048c0104ca1d040168c0904c22e2c10881bd114a23c460289fd144626bc008899d16aa0ea41a48419119e23440b083c70ff50046132802d181222944788741037a0024008841905d7233c78181dc802300246008741180a0174132802d181209845c58b7113fa288c4d7821111e20d241c880111745098645281bd0dc2124417541cb875e394c0e381cb21fe10cc35c82e50f05071e71588b6805b1d04602800918021f9413281bd10962ffc02e8b7101d60c4c5c581c7179a0c2c6708e331e2a039451f8a3d08320cc450e89631a3e325c9448b4107b20f0410183b116aa2e8c1b38bef016200b20e3c31317161d040758c05001230043f28265037a22c44258bff00ba2dc45508dd10c7a10345ef831f168210ac5318a6514ce28744b18e41142619e49448e9316aa098413181c6881b09941898b8b1ba22234765411f87a623f40de8d05159a047c2ee85b086271d040758c05001230043f28265037a22c44258bff11ae01745b8834313fa0c4c50c8c6911fa28b45328c8d14fe13246aa8b4111820a6477584890832131c33690010d3e103443994788e83212c02e8b71001230040518c090e822e2c3ee8bcd136238da3eec741171601745b8921916aa0ea44478009180208440518c0904ca23e44259399144626bc64f80e50fba1a2c3fd488f8e822e2c0518c091096099446b805d16e200246008eeb15ba332c9cc47418f7a300c13288f920fe1d02425c05d16e2002460087a1180513ce3f284f3280d0a261e38d45090a0a2442548078fca0c2c92446f781d63c1a2dbc88300090176601805d00ce235c478869b24ca26f21bbc3dd0f86495a02ecc0306ee017418f8593837a019a2a3c93f0e1d0dde67e837706562e2a1bbd33f137a0ddc392805d0d3e215c32b9209181214146018547180a244c47c80050bae39ba2a3c00918021f9443f8eb9000a31a447e8a6518b62f3226cc3e10b090176601805d17be4cfc3a044a98bd2195c9048da30dc5017602e940b16a9017602e8b8b1a02198426c405d80ba19341bbcbff037a09961bb800480cf21fc002405d8f8612a4604805d07ba495a02ec4a91812030c1a1810d001230045e683a51b9227ec66989af126e283402e806717de22245d1926511e2241c7f08e1880cf2f341d2888d00ce1f0c55085930d36341c5ff86f7079607445d189a728aa1cec13287468953030c30289f514c612a46928dbb179912a60048c01111e3012004c54700122f3447e800509520f746838ffa8953151c0048bcd0952244c47e817e8953151c0048bcd122a242447e8913028100260048b8b09520f043fd458b9c421e2c2ae8da9100d12a63db8cd109b100261bb8005037a151c47888f9068612a45aa800917de3024602866526f2162c332937909bd002600485b689530ddc00281bd17fe151c4788c0900122e8c95f8bdf071e10c447c8c051e6e298c4d49283095231c2004c377000a06f45ff854711e230244f38bef1c9a2d5400492bf17bd00261bb8005037a39341a1854711f2195c592800893cf279c5ef8623111a3b2c3db8ac314134d142dc49e78a8e0ddc00288f1181206f45ff92bf1c9a2d523a9c6b90f0504ae488812b0f6e19b429085b90aba1d4c90449e595463ab24f0c22b0f720f5c149829705d22abc7038f9e93bf193c051812b0bd214fc86549d18c9e028c09a812a9397393400447dd91ae03947758e450fba239a4dece0517451fee5d1888718051d064438ba28d17126470585c9263e1a2c0df81bb1c29151e1a884d9980622145f74011914a06f4051848f14be32cc4a78e2d11ca18ac17b8010807b00f419e440b80fe01ec18e43fb90261342186c8f7114a2344467830d11ee0fec143934108162fe43a08a5f19050fee47b8ceb0b4a22941fd8c1d1a621ffc0c884e30ef60f0c86443fb984a1dac7818805081613642a342478e1e262412341cda18243540e641218c221fec778409783a20ebc1fd8097024126e6150829d09a126ce336886b10d21edc8f346fd87ba1bf24d0c8f91d3d267e5aa86eb16ad26764849000932f01444ec417d867205f24cac0d3020249622dcc5210ab215742dc92912296479a4c3c67107b20da24bcc3d90b0a)) (q (ReplayFast.packedGroup 6 0x2640bc81588107020c00291e5080212e42fd808302fe22c4725840d1239020e0418b8d080217ec04080091c9e067c37e8199179e2d5c63985451b9a18f46cf8ba4833f020c5c684010f6e12e46088b73181e15c409e8b29179d020e2b884010f6e12e44588083081a0af2041c5fb08020f047c180690f6e189431e84b90c922d5c3b58c11154a02042a080091c9e2f3c0f1923114c6299452e8a6913ea25ec49b860301061a0434184ed0b0202c404c81790a224e84a7689d313b2080c5b9896b00a20c2c1d787ed0b6a0b0425e819f07e20562200c4b9182217ec60684d70f361f0c5b980cf2a2610041228ba5094a2f3c0f1830b19023c8a252c3c1065e23f467d808b200a1292200c5fb019e30346078e4f2a26132420044d7981a17ec0678c0f2a2610042fd8e4f099235cc31244c9897230443f28b8d27d213245318c5b117a2f3c263c427098d13263308b8d143a3e146cf8b72898f124c07244b98bf6033ca8186610f7a3bd445893470972175c5b98cd107822e341e68c7316ae4d145e7889b0bf6002472788a314c627d44d486090ab614141018211230e303442c879289731ef4a8186611dea479400244938b6223f41e38383035235142e48e12881b3df460b88fd0f6e0d445948356851322a44db844505110ede5fb8b6f0422366c4fe43918ad6159414e884c868319cc1238207272606f41a0800487034264300805886e70f741b6c66d1b390ce60fe8ced04a5091e1238f2886670e04401826086071edc8e184d70fb62192180d0eb0cf206f404085210b720adc09c89490c3a34a44a842b78cda24ba123c2471ac909be19888ad0ece08949b88fbd11dd091e1378247037a305404080091c9a2ca45b08bd91bf20adc616946319a219841c683cb268a0f045be8b970b820c7c5f5864d13e645ec06186e913f60cec4b489370672046c994901701ce11ac20c841b1e660e2c79f8bc4859753b492c42b7848e2ca45ec826f1c9a2d840de8c15010223e499b8e5913420c7c5f58f1d13e62e5a137cc2704de1984a30426f984e091c450826f07963482137c247113623f477a80eb184e38a43128d20848f309c69087bd0f86091c47e83c7200a40d412fc25f091e23f40de826f10da38b2123cc27048e518212cc1f104a5091e12c88950f7a2f6461387b7183e30b43e18b7d0f3606f460a933b048e01cc1978a3f148e287449b87710406381c1b28419202e22ac5b042598f7a1f0c3db94630cc235fc123c0eb1c51085e45686cc842b30c46158c25101a51120fac40b11dd06ae456807b093a50ba0cac7650be623120b3c3331ce10386032934f032a2a3a034c0e1048e06ac0fa816701c200cc374808111fa2b3437e80091c9e3fac07282cb1cf2298c4d4825900d2109c871821507be085a12cc03311fa06ac3db8d0c835707d40b387d501d6038401988b1100233e4002808111fa002472786dd1fd6400c73c8a6314ca28744fa8a330f92157c0d583d31aee343431e879b0c0648bc94b87710a0a02c42e682030b4e4eda0d5c0330dd207d467c800511fa2b3407281670faa03ac04080e11c9e39e45328a330f960a7415080090f9219fc2b2856914ba26d453189a91fd612bc0348cbd035612041b686fb1972412435341f581c207d446b824782123f820fac03313da038400280810066349416583131c9e400c46087a114c628749cc81f500d1085e4cf8b5281c30e4407080330cda3742070c06900661ba40708fe111fa2b340728373147a109c46b8009095e085c007900314fe298c5328a1d1466091c0b380eb191a27f464482a1059619fc696856106261e6c4438730848f1e7c0194217806603847f088fd067d085601986e911fa2b34072842702ce355452e89b514ca28cc3ea80eb0dfa0b2c1b98a3d11ae12bc92e879b06263c544438fa706021cc433f8cbc81c30204529403381c210347f088f90066059e42a8c108067103400481670cfa00cc16582150f4a0c4a10ac03305961a4420687d501c23f8447c80eb1c6651dc51e416780660b2c34887d51cf229947208073062500ce1898885006501760c48a6c80670174206800917e21bb437888b1150a03847f088f917ee2a74019900306261a4407587d51e76298c53289f5135228cc7d3856528162d4c10a80690456059a10ac1d1074a1c9c69e87ae82cf1ee41eb816722320cac21189e117ba15346db87f90f1d0176070840d1fc223e45fb87d5081a3f8401980e111f203ac0048bf10dda1bc44588a8517ee0c4c34888b5153a09645328a69146624dc7d387cb03da159415b8217281625fc4c28b530df61bd40e8830305c210d425c403386260964206800901c23f8447c869100ba143c03487e50f3a316c2188a6314ca232c50e8a291c823ae46a585ad041622145f886f10e1e27741db88870626091c019405d8626103400480e11fc223e4348805d04060a4c0ef81e3042a1bac3be8c10842b2fc42668bf683c7106421082f101ca12646a881e31a710176189888506860c4c3b58259081a00240708fe111f21a4445886e917e22fdc37886ed00ba1f943ce84cd14ca390451988170e1e260c14981df1c0e4eec0c98493042a07b47e8449391620acc7408c3f08c9124605e80c510991036040839199f20012070c0e103be0a4e443831281c30a4c657829320fe1ba40678fe10012) (ReplayFast.packedGroup 6 0x6e420a403f810603bc0e5812d068600940cc808100121ac4072806b0c7a19346e881d30fca1fb43f582171a6600fc32494b0807f298c52e8a1d13ea25ec54c86810d0643040ab86f90d82256c4eb80c7007e182210bc7011695074e096819900d618f46e880830c9a039401286b103a62d2c5a78d0105ce2d1a0e9c1990102002407280830d6217ec5a08a5d12f61a0c0aa81572182299c5098a651c82298c4fa8a1d1b5e01ac32680ef025a0d0c699879b15320a6c15c825f042e44ec39b88430f5e0b7c0e942b98d620a6c2c085d30c124a5c42180c705be2564387429b8b5616cc94b425f825a0f6401281e2842f020c0cc80810012039435885fb168229744bd868302aa43045318a1d0eee085c3a388130f0d085e0cc8081010617ec5a08a63143a072c2148771057203ac78a41e3a1d63362035c0ef025a066403586611ba101ae07280830396066404080090d62078c39986b50ba601ac5318a6514ba27d4519897b19ce180c34086832182055402887e501d61ac452e8a6313ea339c3c3405189da14444e989d90df60144409829b0fda1f2a035c0e5004a066404080090bf622c488d93d700d5078e9f18a0c827b2d1c6cc8b6a825b04b40f180ef004a066404186b1027a2ea4556821717a636ec218838f1b9a4afc5328a69104a03145ad8e41126e19946cb93790a1e2ddca0e85ff061608340e484750e8e03ac3ea883e842f078c0778217033104f60f180ef0332221c09e821791fa0d4209ec02503c603bc0cc80831a8e2e743328d9726f22eac09e8b6683c703bc0128199010604b40e581e311fa336410b88871756351c5ce86651b1637ec5b342178106308c5e98d8b257e2ddc7a18b5a83c703bc09681cb03320204004808303c63064611815d0fca298c50e8e09126652aa0f1c199004a02040048083110e2e9c5d584cd042238245b341cb857a03ba0bac8ad152624b44728642825b009487240ef804a4022018c4370d0213b44cb8510804b009433c80ef0332009431e803100d2020c35880f119de39dc0e88111995a2d6a078c3c711fa497493287bd04bd03be018819901de03c41c48431098e33ba078c41901020cbc1e081e319de123c47e84e110a633ea077c679004b00c403481990102002404186b11be204449188a6714260094077810d0c9a394c404897681df51ec4428eee804b020c358803101e206640408009022248c42878a63143a4d643f2812d0712009410b8824804b04b4018811126b203bc45881991be2118424c8081001201a404186b101e248c452e897b0d06052c19b88ad22e211a40ba838914c628744fa850f0396143401287e506d6235c10987ad0d4e29d44458d9f1bdd04b6041803101e206646f8808100120444918850f26b21f945328e4114c6287446b83c10c4a1e6c3b88203274202c453a8d9f17ea2f2c5b7812d27b503be04186b1006201a407881990102002408892310a1e1f9452e897b0d06052c53189f5143a354407290c102ae03bc1c486251c0e1e6c74a40ef8d621f940e580ef1f2e085e3b8838d21b1072e3f28dc51d722fd2088c199006237c407880690102002404186b1083204440a9943b26fa35440a5868312f6143c52e815c82a71064040800903c6381c101814e822310640cc8df100d2020400480830d62054c506811113e225ec341814b1aa2371ca1d4153883202040048d1f13321a0c0a58d51286d044620c80690332020400480830d6204448bd84311c9a2d3a088c1110c9a394c302845917090446a3d863f0c0a02c41788e4d169103c654d8198806306643308a9b033219846f88031042e020400480830d6217ec6cf80f107821894088879b0406053c0f1875c829f2f545e884cd17a503c60cc80810012020c0788bd517a22f4c5c28b6b04221332078c1990102002404186b101e2298c5328a6714d227d47208a13126e143c2a8814f08624afc52c852b168d053e3588b4916ca2a245c7864d03a21e9418587e5009e1cec0e5883a81e33cec45c8dbb156e4df2018c19920c223e428783cd01e2199456482172816066447c879b0102002404186b101d623040078a6314ca297494b8a1d1c8228cc4bd85d3153220ec9c4877124f60ae43e5842b03da1bc4341869902a6053c01842179c9a0af40cc80810012020c10b87b71f062ca41e08bd5169e2e148bd89f514c647ea10bc217071a3e0a10bc2bd0106162410b863d0c9a2c945a4850f16b604f45a34217810612bc15e81990d6217ec45882c1115a0cdc24c8dd7250201243db8661042e21bc2c585050c0627d45318dbb2205085e0cc8499066e22b4040800901061ac410b8eaf06761d9437488e5020202bc1c5814b05de1a0c3c081a085830af42879281095e020c3588199010250f453489370bf60394572943b15aa405c09e8b48857b3b9c0cc428391f222b434583828333020c35885fb000a4be40cc887f274a0af414180cf17a6300c5c88b770dde27cc44c8b5b1c9a3062141c2bd01061ac400292f903324e943df887f0bf6033c4df8bd318062e4479286ef05050af600292f9033226fc1e087bd19a106660cc819f937e00120ccd2f90bf606641e08d07116209520ccc19914c627d450e8f1125f200142fd80cf0a1e137400283cd01e21e6c43f8b7717221edc60c87e51cc1066678880830d6217ec0bf88c082b3))))) (q (q (q (ReplayFast.packedGroup 6 0x298c1ec80d90a2e28745d48e0106c909264588025173e09045ce866d1bf62d9c0868ba71d4e0f645708d8b04ae2eaa120c2810e0508f63378260845f08bc2a584f9233e4b8c892422f9c2e0b34132877b0956161c63b422d827e4a941c5422981961fe210bc24913121b02107cbe5041e009461388f1200a4022107cbe5004a309c47881e31832308c72e919716ee03ac5e981731721078e5e981e317ca0094613820f25d22d6a107c025184e23c41a881bd181e19340e88081004a309c47888a518061a8461183131c5a1cd44f9846b142e2e4449b8ed926522dda0f1cbd3041e2d6c4a681bd181e02046018c270d4a078a107d2e9037a261c78d87b709be0c020f1c1bd181e0204613802517ca078c31e864717ea1edc2f488a12196148484291e71b4625243718767064a437414281e9845e421a0f1c1bd181e07440128be503c61cd439d86e900d217343db86570bd232542a9908523ce1d9ca0941e391f6308a0c6cbb5031907663d985210cce17940e9855d0452012206bcd3101ae24d20e9c7b30a42199c2f2922108ee31d2008c011063200ba0e5c5650d521a020dcc1e9034f00dc72d41658b1e186c0b2861c8333031c45885d725f105962d086e3031631b20a7c025179204b499b80f8828f221c5e9412d97a6031c5e7939f17b60204004812d028e2f440a7821116d6367c9eb4147818e04b40128bc9068644dc59289ca825b00943368bc8825719a459281bd15860cfc9a2812a818f031c0de80f9a73e0012063c1bd000a21fc0de800501f2306406384052392308a063c0c7022b06f40028883267e1c0a07cc1bd018e19a48a68593040e031c41c81bd000a19a46118b77061603e434f8dbb07f229943ea8e4124a620fc3cd90d90b9a14849a2855c81f306f400280c7107203e207fc20f190903e65bb83a3184610c41fc87d51e6e494c531879b02c903be33486bd272222bc2f5897102da1b340b440c7837a01460128f20807f00bc3828c5e8063076407c8146804b17ec01280cf001100960128673006227bc28786ab1cf200940de8005116217ec018867313de05fc1818d9f00a2502c7398a631352220c5ce8b4b08621462018c025006200fca738025037a3c2a01fc025037a19cc01882db004a06f400288b10bf647243398051007d020e5c48bf316de362c5e540519a020952018c03123920092018c8b10bf6009401880cf00121aac33981bd000a0144590917f273e36ec2188a631352367c7a1870306fe1b9a028c8b10bf600940188673037a001437f803fa2fe003c9cf86c9007e24cc71b8b78807f101493740318ce606f468092db04a9009601281cb112203bc0968025033219846e89137025a066407786611ba2340404180250d6200fc45c8a6514d2390449b80310c9235340288b5b03a25072028c7d500e6542a018c0830d62066401f88b914c627d45348937131a04b407786611ba200c43748f2d1a02072c01280c70c0a02c40288a5918322e9c9c48b7507b21e941cb824107ca0d92028c6b11172298c5328e41143a1f9449980510e5a03fc1c68e9506c903fe35888b914ca390402887e514d224dc2fd88b1097a507441892b8818f1ac445c8a69126e2994720872b0e5201445d3938916ea0e5c25e40518fca24cc75e8d14807f04b401886e901de19847968d010106066404080090de21bb40e580250832108421a843301ca498c028803f02ba1f944998a6314ca29a450e89f51c8224dc62380c70e5203ac89d40c78fca1ac4302804f01621a9c3d783630df6210c41d838d0e5a0b9425d403f8332009409681cb01de00c4374842101ca1984796841924c601446808083174e2dd41cb80c7155200fa063c6e90cc23cb49318051174e30646808b7504821e946e893890c9a1ca45ac80eb07b20d8442082031aad01463308d010c9206543db8049057614bc017826f01fe39aa01fc12d00621ba407786611e5a10640cc842101ca498c0e580830d6222c401f80510c0a180c058850506ce0d8c1ec921b16b21edc0b3822d0b16069c73593d30229014601f8433086a04b40cc80ef0cc2374468080830102002401886f10dda00944fb89fb13ea34d449b8a63086e1a9c37d8051096633643248b4b16b62d1c11e87a50549014602883d903c501465a58d4d28a900fe2198435025a066407786611ba200c468080830102002437881cb004a1ac408681d11a9a00fc4fd8cd313ea24dc5068a630e7622d43a3945527a100fe0778661025a34040cc8dd1004a04346a680490106074421984350842020400480310de21bb435886050c06141401f8a07133224dc506873b0b9a1d1c82894550f6e2e9a01fc6b123f629945338a3314261cec2e986f900a22e0a018c0830332020400486b1007e19340638e5303a2283c5068e7713ea347c4cc84350866339c301815d006100fe0dc80ef025a00940418199010200245a58b5b0d3a2d1c01f811f1a9a2d3c3ea824106161e9435885fb168236bc5318a6514d20a6c4c68e41126e09cc40b8de10a8e010a0dcc08301de072c01281990102002433280c7037205743f28a651c8237ec0758f0d1a2906e60dc812d01de0f6472e8665007e0cc40cc88ad023e072c0408dfb03a6106442d83611d46103c73188e11e1e29b40a141d391621a320dcc6490259031e096803f0332047c012913680d7) (q (ReplayFast.packedGroup 6 0x502c5bb428992120a22035c06b081d0e1e529837f9152028c47880a486fb14142d3437787fe4b0c1b6c769117d0da60728bc286bb0c94173433b800a30ca199c56b0aca213202dce1700b50c0640992ac85e30cbc1c392cf24b10b9e30f843b0a461e249ec42df8d7227aa165c42f1bce4bbc07940f58caa4212065c767019603d41df82ca85b706549c542cd86620efc24c837d1aa229b41c242c18a5e00ba15ec5f523090aee3b285748573080c49142a5921a11144548489233e23a47598f61208a21247a5429b914a23dc427808f914a23dc047429186ba520a13fc66f00b509ce4568271920209c44728823234909c648091a704e109be6a488e482e31b6c0b84265831200520d5c1bb0355069e0d3865e84c3179412fc65b18bd095e33583bf06d1016e0a6829100b509563dd86b680b30534148805884930efc52d94b5149908de19b82370483017420b423b888635ba116c5e50f6621720a2ce952849035601d866f01aa0512008c66f0f820042114c7bb045608a466a89ba83bf3a5c490419980ba103a0bfc8a911ea02920b0c8ff0765056e8cf8c77095503de4568499066e208475980f7037608b209cc0810013002408e8c0681ff30a40408c0280ef1d9c2df406d9492085202dc14d0c32186c28e80d100c901660a68944808301b4241401b80b219b400d8baf00b63eac5d881bd174a02045d18ba9174e01640208b6700ee37445c08211099a4cdc5d540779f562ec400d8baf00b6095200dcfab176206f45d28ba900822d9c02d8ba70f42016400d8b4b151a028c45288f1175619b444f838d20121b2c3748077173a0f8c18581d101be4ccc5cd80eb0c162a5c7868fb711a22914523869f142624dc7d8856f265101de7d58bb1175240244788059114a1b2c472871b0e3219b444f838d014606f402d8ba700822d9c00d815f1b4a182c5c088e914ee0bb420c84e3150e234202dc0590082006c02d807701af01243db8ac3136619b429083030b7215641f185e90a5a20dc192908480ef016400d8041009206f43db866d0a424cdc26d405b80b2006c020804911620d0405185c10cda148429f84430c31016602d8b9f004a2ebc02c8b9d12120d44804405980b62e7c0128341175e028c5d580cf00821edc04981050cc2077c02c405ba0122e9c5cf8025175e028c5d580cf068201dc0208b6700361984075860b00b62e740af8b8129aa336c4fe405b80822d9c5d48b9f004a2ebc0518bab0f4a006c5a58341174a1934067807717462a347c381d10616016c7868fb700b2037c52286f11736284c233841f083a1d1c39d405b8082006c7c38b67173e00945a58341019e01dc5c094d5042217da02ccba3174a01045b3801b169601dc4f98e531702283450b80df133224dc5cd868326520fbc80b404180822e940de8702808301041b990090e4a010442b80410bd2195c5d7836d0f860cac5c08199010209546208521050a12a2020c01b16962e7c067802517462ebc1a08ba500ee01045ce8059170227cc377869b03bd01665cf80250f862ebc5d48ccf1c4e1984478887f232901065cf802506ee2eba00dc041170201645ce82410035010602d8041112a006c33880d9080e261c5d18ba717521ef42c8812317560d945d78703040606f42668ba480b3016c020889500360db402d8041112a006c5618b6700821e6c5d38059175e281471b4041803619c402088a080b32d9c051805880b7006c3389001188a358c44d8b9d16ce2e043de906700b32e9c5d580eb02e5006e00d8d7d173e00944158bae80372e7c0128baf01ae23c400d9067174d006e5cf8025175e035c45288f100b60f7c5ce80a317560f845b3830b06820f645c0838d04221eac00d8b9b083605843e8815a80372e7c0128baf01462eac1f08b670f560f645c0821101ae2294478805b068201dc1ef8b9d06160e345d2810d151a2ea400d80590ee63b0c5108a231ae22e8466f8991147a09fc304827510160314021883b207e24f43f486b880b31eac108830b0a16143402c898b138a09d4021893b127e1cf44b380bd135626b463485030d8205ec0e7842f12a50166286850b1ae20164281849080371eac108823b1c76262c6b88d7500361dc206bc3d907c20f7c5ce8b8116ce2e7c0128baf0146024c5d3888d02fe2ec202dcb9f004a042c5d7404187c22d9c1ef8b9d07b22e04338889b01ae2ebc020808100b624741248671066503be401823c80b702045d889111756362c5d380ff01de0392020c0d7175e19c41f08b6707be2e741ec8b8104ae2eac6c58ba700823a7402d404187c22d9c1ec8b8107be2e7406b8baf04ae2eac6c58ba706162e8c218838d174a1a9445c8a63131a170402081391572080c5d487a504e9035e06b888d07b22e041ef8b9d07c22d9c33880a3020a2ec45d3817f975623540b940d78ce205fc29080d682ff19c4082825707c205fc6c985210111095e0518baf004a2e7c3388ef50e0502663418681013215ac2b2880e84ab02045d181bd174a2e9c0128b9f266e2eac0ae8a5d12f629945198e4114c628743f28b9d151a2ea43078817099a3ae412a8b6706562e04109820b005b2074016425581022e8c0de8ba5004a2e7c99b8bab02ba299472087e5173a03ac7864249804a2e7c3368ba7174a37ec5b38241173a0924040933717462eac6c5815d1702) (ReplayFast.packedGroup 6 0xe5c1d7801b0dce0cbc5748c8701b24b5c16889790c41016e02d801301ca0d040de8005273e143c210847309ce201c937406b868206f4063917e80b719a41a08627018e04ac872401380b6004c80440458cda1edc2dc401380b604d4035805b0036051c04980eb008a004c12380df00b6006c28788870eae2e42049c09300b6335c00d401385ba024c02d801b01a2004c66b40d180b615c2009c09301a20114499800f076228f41418081001222c416e86570bd201ac075805b00361a9479d8a63143a1dbc28292090c3a252405881710e32004c9ea88ad01020cc4588856d03fe053a068c06b008a016c00d80d11ed6009412380df07c60ce481a40d180b601ac00d8283011b221c107406b8cc2024c06888b10216037c4549387088a242404686af1ee20d041758e17094e3c0c2f482c9023e1c74035836c81a3016c00d8247004a3dac02d820701a20a0a08fc5e900b60cf46498d2e81a317a402d88ad23560a0438d80d1067a324c289863681a316c445691ab11ca0bcc1408489023e17a4196840f216e05a42204045808a016c00d93971ad603420a7c2bd065904d662192f8808b034432b805b003601141ee8d870b6d011604982b101a2215c123805b00360d0c00786570bd2053c1c7843105062bc4058861d115a034402288570cae17a438c940b0a2a004c19e8164808b215c12381bd1642031c02240d1826a009412383410d2a023405180eb01be033c004809301a2303c5e98b9107be1bbc34d40d180b60336443801a8127024c066802501a10336066813580b63dac00d40d1848e24241a84051837a01441a04093819a016c00d80930c9e0342049cf830126033402d801b07c6037c0684093819a19949bc805b0036024c068c247004a3daa049c0a325d2024a066c0cd00321d9428d80d1130e3c6c3db902281a3033428d87650bd2195c6d1861d258626cc62840cd8bd203344d986cc819b17a4066941301e903360f6833d0cae17a402d8c95015e01d406880cd067e2b0c29087b7026a26cc30381e90102117c0a080d70fee09520f4cc4112921b8c142813703d107b62f481ed013e03d20f6c1ed0bd21b344578a6d002a06ec64a433980b620aa16ec1bd05050ade441801a8513082c199428380b607d62db801a83573d9c00d41a98b9216f43ad41378b4a04da009c49d0936004a0b8cdcd029d05a632b8d1880b705c49a283cd078e0f0402d810b066e22bc1f085eb10ea19b422f805f0e3a06a43b390850f6e05a42c785b9092a0e720d4c05b0216091c0408171078e0f841e083cd115e19b422f805f03520ffc19b85eb10ea077434f83e5000a139c43f8bd3183222645c841a982e20f041e683e10cda016c2f588af08be017c38e8337139905c61f2805b02160cdc45783e10bd621d40408ac30cda228422f87bd00c620045d98315090a06a4220833882c7017c0c4857680b7016c24c88ad07c20cdc0b1817103ea253c1f78e170b9206ac2268d61002507d60b8816300b6126424981bd115a0cdc4a481f5032e0a2495d8d3914da3ba419641f589320cdc0d08d51031629b4527417182c6016c4568283092606f41f0833702e225240fa82891aa217d40c580148513065c23441f580b6126419b92bb00ba34e20b1c05b115a12640de83e1066e0a2445f816303ea040427b920883eb05340fa938b00e213dc3b641f5915a0cb48b8942f1dfa07d20b1c05b115a0f8419b88bf029a0dfc24c8493037a34e41c283cd0b1e059476a861f112e13dc2a488e902c63aca144c05b115a0a0c24c833705120e2c63e8f3f1c2a06242fa80148513016c1bf88ad0506126424983e1066e017449892bb079a163c07c8ed5020d03e68d781bf03f5017645681f91e7e0174196405b81f2091c1a082b705ba22a41f08337117e053414480df0cda016c02f87690e3a224c1c342dd81f2091c1f080df026a2b0c33687b714110ade07c824711520f8419b817105ba31e42f482b685bb0f8499f80f9048e0a2406f800500ce2f4c60c8b77048e028c37b8c22822f091c0518933107a30643d28b7481f30f8408b83c7158603e20f6c18703163b5207cc11707c21e7c08b8449078e03e4004800507c217ec2c6951322fe1a945298d1b0f36003c07588c10a1e49bc9b3929710fe298c5328a5d24f628f453785d10ba636bc5568a1d146625ec1a9883b05f248543ef928905ba07b43284117822e03e400283e114a6195c7be800510fe306400488b10bae0014273887f17a60c541e089931721045e45880f907c2050445880f907c21ec42908ac30cda4d142dc90510bc612a207cc3e1022e04ac07c926f00090f9699f83e081f3001443f8f0501f20f848e4850f267e24cc002888d105e1f941d8933f147a139c46a8f0c81f30f8408b80f887c30f941f08247004a2db42008493179210141418be6880b06f4067802517c200243ea8f5314ca39040398be488030f841fcc051048d0f861f0838687df23c41c143e186fe0a241f080df13a10f8614480df01460f94067800901d60dfc00283e1255d0f9606783ef06fe0f921f7c247004a0f2c5f288851a0e2f721f2c0051e3e0014004828901be0f8643f83e082e730445e78c0d171a05cc5b943e1804a091c05180eb0682303c5e98b910dde1a844f98b5b1c9a0f7e0128341181e1a844f98b5b048e028c6118c1902e6))) (q (q (ReplayFast.packedGroup 6 0x1984019801b004e003c033824711e2227c04683e280cf00cc00d801301ca11b4013800f012600943528be7170e17fc5b6405b808a235c019801b0d36091c0128f6b0126004c02288d70d36003c123943b010200246628a69126e1f0c019801b00a213644438572808b07d4019c027001e004c07280450066009412386611b3e016c00289d10a1e21fc5c88bd318322ddca1580dc80b700cc2fd80cf004a091c0228027001e014400988f1114a0d44482404d91ce525c472403380662f9402d804d0066009c0078093002603945c88bd303c6106c0378b5b03a20e9499f941d1af217e202dc033008a004c002942b00de003c5c8802700a2004c072912d138e27144d48185048e215c02485c10bf10136013850e8067009c446887f0676020c287808100120114007805100260394026871900de12ac02488b30b8200cc54a8b8517a204b412388f1114a205497280ab02d61a7c0358a18809b009c446887f0676020c28780450cc2003c0264033808a19840408009004e003c028801301ca17a438c806f095601242e0805b048e045c47888a5102a362497280ab0d3e1b6c38e80d306ee18742828033171e2d645ba841b00ce271c4e289a913320d241a58ddb013100ce3e980330edd016e013800f0126014400980e528761a946628a69126e29643ce87e524f6141430e80b1014e016a041d281008901be022805104b6021c2a18e6880cf2f4420d8a58809b2db43d2804d020a1edc0758fc4809b009c009806e808b011457e804d004a091c96f8a52809b294c677804500a24094067800900ce004c072804d16a62f7404283a501050136022938d008a019c06380250099031e0289025002603940678009001e024c4598afd0d42020c14a8cef13e60442041cb531796030c20d906280d325ec341868102ae0cca033c00f0711011699f8027001e004c0728045201a143c6778a5311e2091c0338b9116ee078c1d18af51831019e123800f004e143c1e6888521d6020a022ccef001e0e240338045110a2dda022c0670092009c02281110a1e024c00980e50836003c80b89c7135222142fc40678092009c0078093002603945c48b5317962dbc5fb841b202e271c02289a91fc62fca02dcb65202e2d22019c7871431009e0288033000a009c0518247001e004c07287bd10fe4be4a158b9104b6016a019d337004f028c1238025001e014400980e5111a2e1c067831f17ca2f2469b8a63135221fc19d88f90066047c5a883a500ce365c01382d680cf028c1238025179201440078b87019e0c7c00980e51a6e298c4d4888d17ca21fc19d80330cc201a2019c67911f2028c1238025002603946cb835529422f8a007c00f07b24b04007803302460522019c00f232601440098033004a091c47880051106006c6d0819e8067033c004800f07b219e4450879b281643ac8c980eb0a1e024c00980e5179201bc5f1810f16da23c400286ef14d5003e00787b700ce00cc1e0907f1586033c0a780a30725019e00787b707ae0cac96c84230456033c7a3814e8067033400787b70066078c80489df022900ce0518247004a2f9499b80d6801f024c00980e500662f4c60c8b5b00ce006c7798399018e2ddc06880a3048e003c8548d9901fd03460758c23030247c2063c3d71a0e0d6a033c03316b630645568bd30126014400980e50782019c1958d07019e2f941898009029e1a8472980a3141603ac611806b8fa61e1a033c3c118322f4c0498051002603945bb8067048e00940078421038e2f941858315266e308a033cb7717a6024c05180eb184601ac903403381a2002401985fb004a091c06683c1065e042417884ff259e05f4063806682130f04012824724ca341c4788a5281a3014404081090216001409583148067024c028801301ca19ec06683c101a205a43368d7f0c4a1e6c3de806711e2091c99d86a502a622ec5318a5d14d228744bd8937188e29643b8876f040614149d08e0701b6246c2328e0f09520acc0a680330d061a040f584ed0b0217520b4c3c101262f245a88be316da053c05180eb17ce1f4c786806b9d3601aa068c0cd078219ec19592651a0e03440a7411f848e047c0128778829f014400980e5048e0c7c0128bc9084234dc534893700d2341c66887bd1bb101a60288025002603945e48d3714ce284c0498b5103a2409403487348293036433883d90b0a01440a480130a2e153c8c5836525ae188209ec7cb13721f2209ac24701261a946a6801b00a2004c0728b5d038204f208fc247004a014400980e52822344a08ac051123a3422068c8f11ff9024e028950300a22f3c08a8b7301a2304460787a5023e0454049805101a22234607887f067623c41a880eb02e5024e04983c100360144122412b87820ada068c0510146091c0128be1266e0342049c05101a201445e7811516e6024c09a8d1b1a2e1e6c47c812a826b0144a81409380a2540c0288be1004a024c123412b91e2047e1238c11002603940758268822b045468380510796091400d411580a204540cf811f009b0134123411f804a4cfc5f0411580a20d5a06fc889003503467be8004818f0f04049c8f1206901ae185801301ca22349948abb08d611cc20c842125760cec703824704b20bdc4a7405ba25a06144e2405180a2472408a8669068222c40de8005002601ac02d939f09ce) (ReplayFast.packedGroup 6 0x16ec43040699c8e01a2019c3370932016c1c588ad006607e41778403285d00ce0008081115a0cdc24c8071082e17d40288189002e02b401987d10832016c1c2803110ea02144c788b7077a299408e8e41185630945bd8cc717ad021619b849900e2016c1c2838b250a134c9a98087011a2d32019c00100b601c419b849900664a3445684170312052c1c2838b006202042fa8051002e094c056807f05ee439c970857d03f6134c49086e90e7e1d242d38a4b249a0212019c071066e126445684170312016c1c2838b006202040498447077a0f24723824d04f217d423480330f26005c01785c90b8e1414056863b04aa00040408641023a028e0008c2b0b8638c45f44093800201c419b8499115a105c20c805b070a0e2c018808d0bea4b84269811d18562dec5eb8c250faa0dea046c499066e22b4040807d00fe01441294087866e12644568417071602040468051010e01fc129408d915a17d2043c001066e12641c2838b115a374c97081fb09a63c9a038c337093222b420b818900b60e2c0188803010e0234049825311ca07c4846879309d601c2049c8ad0062016c043818910060cdc24c8385071631f417b82e91cb6024c3d988610f263f3429a863681270d644f2408d838a0cdc24c838b011a094c17b840b03f5023619b8499115a105c1c580810ece07c402881bb211a1e32043c0010312200c0e2814b08320cdc24c83850716111c1de928d0792391c12682790f2611a4282808715f2095404080091c9e22e45318a5d13ea25ec3018feb0d05021e4728e5b00e30c8431a405b89320cdc456808100b60904207405b80b6126419b88ad0102020c03f82f305de07ec927807108223be40438ad7081604040ca862d0c621d947bb85791ec9021e0008337010222b424c805b01060bcc92782ef00e2104477c81fb12421c1c0334071810222b419b849900b6020c17981fb00fe4e2c536876500c215e4038840b0c5a18c47b2407180b60204536818b2716052c45683370932020c177893105e6493c0fd86e9006207143a28707120605b403883bf010b04740008081001230ac52485c313c63552041d42f055e017c536405b89320cdc456808100d60ab402d406b98d6014202dc29900b6071407c83370102126402e893100d60efc4568f950532016c74b94c703f607140f982ab0ece00bc08382670c5201bc62e924d0352168486e879080df3544a5a816680d70a6402d81c5115a3a5ca638031000201a608e806c80b70204018805b03f6202c0338103005e208408e80011fbe30ac73c87d51271019e000912480b70cdc040849900ba24c445681bf11ca00bc7598107078a04bc09880330f663f6a028c40f04ca105a022c0c9015d00ce0008e0b03be23ba018c0011eb5009e521843f104600ba012c70707860c8c2478a011a1610fc1714011808e1f041e480810bca19d474b80310ec21d642ae81910b420044372401b8cb600fa009c001156a2f0c0ab81510665003e0008c1317ae2d7c5ca8c31074a3182002c53f0d450006007800511fa000400d9005001e37c433080f080034454002800f22b2003c00286611b0e009c002800100261ef400788fd0cc235dc3e18081008a0022009c00f11fa00946848012804b268c00740138026003c01282470146495c1c683dd1ece22245f98b5301860eda009c00f0a82133a000c00f000a23f401381290f6e0d4459485410036004c00084ce802706f41494001801e49741c68b29002606f4812888d000200cc00d8025048e023c34f86fd010200240728e1b00a22d4c5b780c322f640dc83189f1040a0834212806880a3003c59480de8067003c59481aa804b00947b34005804e294c0028fad0cc2003c9c983f8804f00cc028800500b621fc03381f5004e003c336815f0f3e0d7c0a09513000a2ab46118c1916ee01bc00980e508fe003c336815f048e1f941e98d1b0f360ec40358a3d18d229943f79105220e11f440c877480df003c3cf8c230cda019c0af824706be050460c87e503ea0f4c68d879b2a26001400983b114de01ac6348a6502ba002409d86e905f101ae00783d31a361e6c01383d1009219b46bb87710ede080c28290d31c0e43bc2ce84c30aaa275469c4067804e003c3cf866d00ce003c181917f048e0014007801301ca143c7d6887f09ce0f1c60c90d909e5019e00780050cda4e4c7d6405b9f7e0146336800f1be2006c3cf808100120a046e888fd1e320cfc6c38045871a221c075801301ca2ab46118c1916b62e445bb821113fa28645118a2d135e4984646901b069a376c2b585650546132a019c623001e037c3368df114a5009e1b9800f8066006c02d830700de003c086806a801f01bc049800f00b6004c072803300a22234033833b008a106c00d846d004e2d4c25f8f7b138a061436a824680df00cc06f406b80b62d4ca05802680cf00cc15b4045801e016c5c480332771009e022806f004e003c00980e50066143c5c88bd31de62ddc80981e32215016e00780130066006c01380e500b601ac236919d00ce0d44287806f172230643448b7680df00cc0664067801e016c019801b008a019c035919d0026039423685e9010200243308027012601444788247026a4394a1d86a51b9e143c26f85ff01622dd430e8933246901ae01981470035019e019801b028e016c02280810012)) (q (ReplayFast.packedGroup 6 0x43bc6fb8da30a7e15b403182048523396c81586350b2e0a420adc7d90fae1a9a07bc8f302b603dc927428b8e3e398a142c44b14f6296ca5a836306ce0ef4751425b84b6042a141c2a300950a0635089651ca509f61c683a9203a028a13cc3a9014509be0dc80a284d31acc2044265910202b20e4c1cf03921d4212dc76b022208dc123c0670483074c041422f845e0902122c0c105bd08be0e9822e8303061c43b83bb120206041374241823a08de28787d3011908be08e811083b31f5428741d391e622940ad84f911c905c6238815507e903be0e9817101dd074e0ec81d30fee248a114c3c30646285417184e4844f0474053421d91ca040c08086330a6200ba10ac375018e0e5c06b420f90d618f462586330e0a047a106c65b064e00bc297821c83cf211417a81e682cf059c19381a6813b0eec04e41c78cb6071a099c1332641081e03191748353110c0d4419f833e0352065c76501950636139818c840b19ec37142018cf61b920ffc67b0dbd005633d8014802f19ec00b41fb8cf615ea0fcc67b0af10026349800883eb1a5c00441f38d8e00220f8c6c3001107b635f800883d317c400441e38bd600220efc8a700110086010868e8133008404c409d865e02720e3c8ff13fd04ce099928e83833adc20940a5915a02920dfc7770a1106f61cc8d9883770cdc40d41b78bda1c72022ce5b00890036333800c83571ed41cd41a98a7e0b9a040c0810599067e33a8226833705342d44199877e1c8a094c44b0251008e011880e8323122c4cd40cb866a032a0c6c1c5054905fe0e2817e8313240433b41879202121a029c90100a5060647f818c82e717a465541718cde1b4a0b6c2f708c505ae1de8cd482d3240478941678f820c620b2c8ad1ac1058e45690b281eb17a407a415f915a4c3a0aec3d50451054e47a83a6829f0474067414991e613120a3c1b30981050608e80d680231f0418c88ff002104fe3b28767020104ee07e8980808b520c0224001800208ba09ac001075904c60008328825f0004186412d80020852095c00110f1012e000804a82530004227412380020ee208fc0010b31045e000853a822b00048b041118002348a087c0011491042e000929e8213000482c410780024ed2082c0010c8103fe00093cc81f300043bf40f180024432075c00115f103960008d4081bf00041f340dd80020fa206bc00116f503460008c12819f000455a40cd80022f5a064c001123d031e0008bac815f000461840ad80022fe2055c001187102a60008be8814f00045ca40a380022d7a049c001184902360008c1c810f00043e24085800230f2041c0010ef501c6297852d095614da036c001182630c45e18c6116bd01ae94e8f3b177501a600083a1175a12b45eb40618862017663391ed1ced016e000808100120ca46188fdf0d0101460008103224900ce0198499066e22b4040805100f6016c1c58c7d05de103c20b82010312005a02dc11d000200cc0288081115a01fc24c8237055a0bbc19b805b1cb63abc08084f705e607ec383862b01fa1ba449882a9053200246188d23184a2d7c6098fdf1e764d9c5328a0d14661f2c4068c2b247a2f5c7298fb117d217340b2828b0ad9016e0008051010222b403f8499046e0bcc0fd82ef0532016c01983370816071439f87490e8a240c400805d10ea3ecc08e8c3100da00040408931066e0efc64c881b0c82028c1be924c80bb0204456807f093208dc17981fb0816016c3a2874905de24c415680a909ea13ec6d6812f0aa9016e03d807f09320cdc4568081249e4b84179823680a3000419b88ad09320184208841900a2020402d806b03fe21d4038829900ba00cc08e8c31183a348c5bd8083116e202c53181fb143a239434393f5096d018600083370102126402888ad00b6017403581ff10ea01c414c81f3036e29b49058061030e2a7c03481fb11ca4492034c0010066020400485c910420e0c1d68711023a30c4034890300d901c604080851aa201c4536408589321fc41e48dad03f6202c19b8081115a01ac14c803308320474041c00118624c2c60e4071800212643f883c91b5a0e0c0fd8337010201746d388ad00d607fc0f981b7072a4eac0c5920b0c5220840d4892080b750bc041819880a300cc24c8337115a02041c58051049a50bc02d85f50402058c00b405b915a0cdc24c8033070a0ef4723838b049a021413e928d038a016c09f88e501ee01c418e4085a3123d7c9f9405b8002391c0e2833709320e141e483bd071a00cc1f5836b03f6202c410802f033600c408e8a490002020400488d7186230746918c2517ae304c7ef8b5f116e4c2c0e88a6518ce28cc170881d0081014619b8499071600cc456808100b6200404281f900a2105c0dd81fb108e0e0a042c337093248fa02dc33709320e2c456805b10ea07f41294069800230c460e8b7b18262e547a98c4f2731016e000833709320e2c01988ad0102094c00c81f91e7e014420b841900fa17d40dd857d038a07ec1c18851023a30c460e8c2516f621f43d08a6322d628742829399224a2e542f4924d0dba169a019c499066e22b402d838b00663cfc0d082ef04a6000402d833709320e2c45680331e7e06841778f5f055e018c02f82c3010a0a641c28031077a01a2042c33709320e2c4568253251a0e6c437876510f600bc41081fb00e3) (ReplayFast.packedGroup 6 0x8b203dc0830002009432d807b050e242c3e880df0cbe03f44398e5b013e18e485685350c29037e48585e518bd02560418001012a00bc06f810a813f0e2c12882f705d2396c31a874f0e9a218a04ac0010fa2020c065809f012a01ec08180ef0402168408588ff0956166c47587910f161c4c9f5825881df07540c581c30942042a04fc06300be080404f40e98cb6328a065c0cb0001037e255865c81bb23fc476409f8272042a012c001004a027c041409583da07c403240258222025400080830fa2019c3d989170bca219c18d8bb9278e012411680250cb62ce2012c91702d2123c47680271a1600940e082590e25032e368800101de044204ac00101060254052c111013f052408540998292294a04ac7b30fa2000448b8099012a00bc18d8f2e8133177c2e4885c812b245c38680e90459005e00b809e80eb17946f940038f6632dc2f2852480031f4412d808d055e0cec00081d9015e000c03a80c7110e024a03ac5210536229403887bb1256095403b84fd11921914155879311a609fc85b88712826049422384990d8a105a038c29b114a019c29081390bd2195414987151b4601c406e81b7132901c632a8e690a5a066a020c12b205900ae47b88a514be123c026816d02ed000e12d82af067604e404980010a1e1f643eb806701a202a4350880d03b202bc06787d10106221c02080230146047c03a8a5f019a01c40e886f10dda0254015860513e227dc4fd8cd3144a34d44b489af126e2834001873a805704e437686f1014602a435080cf0182032c35386c1138a25ac37d89d7145e00ac288856b0d09025609c80a90d42280c50389f5126e032c3024075815204e406880cf0dd201c447b8ca1014a029c1b4917b1fce0ada038c0d101521a8406780cd00ea0a045068999001d008e06881390d42024c287880d0cc603f407386e911ca04ac0f38c7d093e035c0538e5b0f4a18dc293852d00e202540698239203e09f43cc80cd144e28ac1858d7513322644823868104da15ac011404181060abc19d81390126000428787d900ce034405486a103b202bc02080df0132039e52f8050813303f43318139101a239409581e718fa127c06b80a71cb61e9431b85270a5a01c40698239203e09f43cc80cd144e28ac1858cd31aea26644c88609208e026413640df81a204e405486a1019e028c08f860313e2334c4bd8a0d0d06052c03a8a5f139e0adc1b4407581a2394c06640418126221c041825b055e0cec09c80010a1e1f643eb806701a202a435081d9015e033c37486f10dda297c06680510146047c0e8860313e227dc4fd8cd31a6a25a44d78937141a1cec0658a25000720d4419800302b601042178db88083028c0e88093110e020c19d808d014e0a5419780d7075e405c994811b0832107c235804101ce0da41c582d900de094a001c11f0146033431180af114a203404680d112ba1bec00182cb014e0a5419780d705fe0ebc994823f06d209b4235828b04060922001c6fb13b6257406580a303a2188c09c80a90d4201d413583a51ca203cc4138003003e0974294879880eb028c067829500ea035a065c0a30152033c06180c1052a1a9c06b86fb00eb0bfc21e901680a3198c07e8291028631f441484ab01f100ae33f87cf02b1003e34086830ad614440bc899680030abc19d8001001e2294158400f855e0cec00780011202096c04687d10f6600ac191885f055a219c7b98823005e019c0418e5b11ca014429e402b811a02bc3e8802b00ce01860c380828057035c3d980a90146047c03080a700ce09c4434878d044a00ac041406182720ea48fa806704e60da2015c1810056022a007c2af0676000412d808d0fa2019c49382708003019c157833b04b602340658001015e1f843f187d1001d017634090d50e690116397851b066a17a432c872f24d6168410293bd03160894022400f811a003c11e80c70272034400080af0d4a03340518069037a0a941b4805d032a0aec053810f06dd01760638139019a028c0de8369115a17a4366817503a201a4352833d02d60184053807501be106402e40df86c60d9c11580de82d722b4411882111be21ec017400f8bd204e4068808d000202bc35280cd019e00cc1b48d3714c6299c4d48a1302d61ed431782ab055a029c0698101088e239481686350146003c31e81d1074a3d6423790f70ea61cea0b5c0d1015e1a9406683690842035c14980a701e20ae44124001914a23cc6c280011975032e04982af0676032c057806703a6221c06340cb80ce1f4412d82af06761f8c137882f011a1ecc05387e10fc622c406882af067604e405486a1019a096c04680cf010600cc1b48d3714c6299c4fa8a13019605ac051811f03a2394c302873b0dda09120b5c3bf22320662065c0a7011a05ac065829484df22c4068813901521a84066808d019e36ec52e806712f6020c0198369056e1ecc13742b782721a8437488e50d061a0486082d902aa1342137c0d10152033495f80a301fa10c4046826f01ae03c441282030cc61e34437863484df034405480cd257e09ba158c27100cd0abe46b810a855b1d9c77142ab8eca146c3c542a98bd2409a086c10d019a01a41d7862f01ad0a9608680cd01d603d459e80b1064a029c0878e3e851704a4225836306c252d41454295811a029c11583bd0aad0a4e2f486550a42)))) (q (q (q (ReplayFast.packedGroup 6 0x16f400d40158216229452a88f508ba00540338d8d268208cc70840b7901a255c03940818c7a042c45288f526820ecc04c81130942176c01f406f877a08ac02a88452759015e197810b1d922294002844b093202040d08d5100de0a2c12486c524c60bbc20582db0715005e197810b000a112c24c80810509005602b88f5114a04e4225833111a20a1c164878514f6398c24e8015002d02860dc80d680e31ab4920403d84220e02004c50d221d00160048005023a042c0498019110e031c03887ff1c2e43c403340058216020c00281d300cd0016041811d000a042c11380cd007a0e8c03dc3a501ae028c020806680d3033c000880d027901960aa9242807b047428780850106023404980050216089c066803d06d2106c09c800901a2033c4528001161a203406b80670bd2010405181d111b219547db80a10612017c0db80d316221da40f583ff0c3a14143b78a19144628b44d78fa71bb64544199405d88de44d202cc1bf0e2d00f601e85e900cd00f6085806711b24c5438c865502be229409c80a103f2037c19e85150a5a00f2023c7350e661ad42e981c8804b15ac2b4804a80130014368800902160524947817f0c9617f477b8065100a064c33385211269002636892f9114a4a3c2fe88f5004a0024672818f0cce450a012c5e90ca61c1c0774009a5f21b442fe864b0cce04cc31085210a3a2012002c11d01060cbc06680cf00d20004002869f0da207cc70b86d9035e14fc06882b308b6533c4a380d701460744079850f026a0c2c085816f001204c4075873500ba28345088a171332390449b868306024ca40d1817b09a100264a394cf00920cbc32a87190bce021c8678d810c2e08843b44005800a020c0668009004a403c33388d90a3a1884056813300f50096287928f0476294c046928f067617a446c90ef0c261414a678b3101ad00260028a55004a048452a40058106001406c894701ba403a002c0d100020334067806901460744079850f000a1064225900f06d2002446c833b015a04c4075813901b602340e680b701ae04d4233901701ca27244e180f91fee1d1c0aa80ed03590016079850f01a2033405181d10002020c0678069000a04e445280db11a2234c0468047015a04c4075805906d2073405b80d7026a119c06480b101ca03e499489c71392258c7fb811b01da1d1a07cc4710ade1d1c80b8ff71391039639c8a411d790326233830b026a229446888d3008e0744197836b040e0d9c402823104064ac42bf851d03d6187c0649329138e27244c68e411fee087c0398216819311ac9fa88ef10163edc2b78940816f020c1de80b680b306ec0d0849911b5011e452832f11b21c645888655100a12ac0ee805905920b3c02381fd11ba0bec47240058a1e000404180cd0676032446a800511a2023445480e502460da46d98a6b14e2035c50e814480130da420c88d508e642944e289c312fa33246d986ef001103ce163810a81df18d4701863281bf1c640b2913111ca36fa06dc53f0886229476481a906ba04a406d8d3127b2234c291892880d3047403440dd8a3a2272034c0cd00d2037406b83af01462ba406c89470cde0b448078e17263903761c68069016f02dc70b832f01aa037406d806511b2019a06ec3631286187a06ac5e9029a0ad4126817c816f116ca67406980d202dc3d4819e816f08541cf80cc80af229402b40a1900a0372023c05f11b223d438c88f30bce229432a85e90c6a18cc29694130142011c10d80d5201e509493991af19ed028632a85e90c6a18cc296941311e6021447b88f511b21c6408e80d1019a023428780010126035c4068e3316020c2c4438a3d148e029c0638a2f126e03648078103191a028c0b1932915760fb41b4404780be17a405b80a10c6a44fca09804702e6049c10d824b06220a3205bc52d036e011c58240a191ca17a418880b7054e028205bc5e911ca238446e93e10143028405b40dd80ca385c30d819311a5032e00080cf0f920e443e5400983e6077c0f184190e4a235c37486f3001207d4065814b0192115464785950c3e42dc15483f5176d032e0ef88cd11a20b5400481f518fe535a05cc7c1051d02460eb8090814b011c3e092a905a60a5a04fc0cf0df6012c05c86a6812303ec331837080fb1e943d180d680ef0eac0a0401980ce0abc6a7865500ee03d43dd87c70eca504c31a887101222394223808280070474000c067000608dc04180010fa2029429780190cb6027a00cc0010106000c11b81d9015e0294297870500fe01f42ed865b04ee18cc07e886b1cb607a4024890f0032155401f851f11ea07ec48c40a58106000c0ec8001015e0264085409f8f760ab472d8637027e3cc4080409989564d02001c0830002000c04c80670216196c47f8ca30b8a009c2ef84aa81330004041810b012b21ac47f8d8f09f212ac4aa407b91020cea012c45b0c21000e08580010006020c3e888ff0292208411681108007000400180670e0e042a001c0830002025404f833b11fe12ac2cd87f5019601ec04a80990002027c19d88ff01060e0c0128139014a12ac06e8823005e166c1b480a9015a1a7c06687d100ca062c8af80a313f2029c59a8002814b018c02f8200813f01ec132409981060264000409580f6020c0008099022101ee0418001014a020c00087d1012a01ec4858149105a) (ReplayFast.packedGroup 6 0x33c00f80cd021e36ec5328a33004204e400a8dcf104a02f43d6820b0426158c1998c8b0f2a024a010c005023a033400b80d1015e029c05486b11b76298c95f80a3143a0004046833b01263e1444092f901ae06e4056401f823a02a400b801f023e02ac030810a803f029c0858083000a04e4057803306d247d400ec0a3030e019a00bc021010604740538017019a03c41d280d70146059c033401780420e3408e80a7002e035c1d4810b0b5e028a00bc9170042020c1c6801f0c7a1f0400b8bb90646041400e823505a61fc46ad847b0769008608e8093014e0234085802101ae00140538001015e02a409c86ab00a6043c01180c300ce028c0b380828043001400080af14ee109c01040238696364445e401d8646007448b83c3003602e4127824d1ba60c9c72d9152802f005c5dc401f800a047405480a7015e042c09c88ff0002020c0198369084e01e4061801f014500860e28368803f0ecc033401786460f6c052401588721aec0628dce800b008c002801f021500160028015002e0a6c0854017802a04740538023019e0014054810b0106019c09c88a511ee023c75b8021091e013434f80d106d24b94000802b10161e1c00b4015823a00540518023000a042c041802b00cd005608e808d014e005406b83a90216005408e80d70422008c2878005025e106476789fc8047091c0854021800a11140c6812e802b0054033401f823a001422a812e802b0054120810a802b007c08580150105007e002810b01062294005401b83b612342724017814627c48bd4015800a297c45288f7091e23a42e491af10523acc09d8317157e3bb44d2400f83ce0964422400981fa002404889c10581002601b86631cb6312a002c10b002a002400b88f3197636143f98197003e00240858017197636140cb800f002a04e400280ab03fe006c77b401f8dae3b5c03a4017823a0334287800f000a005c08f80ab010602a40dc80d70616042c049807d0272014404086e9004628f44cc81ca801f003c00f8082801f042c09c8005023a02a4041804301a21a8428780cd019e00541138001001e0da420d804700420c2414e8025138a283451e8057097a1ad4831805d096a074438b80bd08d6028c03487430412159c1a4406989d2034c0344025853a0c2420d8cd312fa28bc4b9907707e6082423780250f99011e22b8065136a282a010c10b002a089c08e80cd001e0da420d800102720014054808300860344350850f019e00844e28a0d00ae418c02e80c3008e028c37480e70261015e0668227007b03c41d28141014606e403340218272034435080cf19a628bc0389077007a11bc2688020801f042c08e80050106010c068850f019a002400a8227001e28f402b8499066e033411383a50131015e002810b02720054113811d019a02a4287808300860344004800f147a1a8402b8499066e418c0618099814601a6000809300ce01cc97880d680433e9c049400f8ed602a409c8cd322f6028c0078d7509320cdc58480d725e2019a007c1390d42334c302860300e228bc4cc8499066e0fac00080cf004201a437881cb001d01a609c806905320a7c19684d10e15015e09c80010d42033c20c842f085a35440d0814b0532015c506845700d228c451a8a3713ea25d483b86050d0a02641a384d103de090c049409986661a1470e87cc80d31f2c1fd87cc80af04e44cc8a2f0d061ba461f87ca8087042c002811d015203340048015044e229447a8ec102a61064033870726820ecc04c80a3028e16f41d280c30ebe1a7c831403d88361a84669897d133201941f9829d05460a8434c86ed0ff9008666986050c0641dc4cc803d0a0e008201eccd3133241dc3028007066625b40d2401f8012042c65d8d85032e005409c80050292074c0ff80f71ded00260858015000a005c08e800901560904055811f011a03342878093010a007c51e80830372035c01cc30b0101007e04980a90156047c06682271ae2020c0dc803d01ad00260858247023a02340858139002e001405480cd002a089c28780850106007c07883a50282028c0348a0d147a06e406886a10d6a115c0498009019e02b4098916f0f5e020200fc005021604e400a8227023a0334046801701a2021404180a90d4201a44c589c5141a019c02b80d10a1e04e435086b5019a115c0498009019e1ebc01c801f0d82028c49f80430372035c108827480131f9c286939d001100e62818213085a3b3a00fc6a103a2030c01c88271bca084400f4081800248ea034c10b000a04e400a8227023a023400b80d1010a02a43508cd300e200044084057818a10bc83140178106019c085814902a646bc47a8707076602642de825e802b0054002810b0106005c08f819d0155005e00a80830102019a00ac11d000a042c0338015010601bc06b809303a6143c09c80a91d92034435080cd019e000402b880d00e60da451f8a3d016e27d451786ed0de218143e587c900d20a8c150856b0176012a00ac0670216001408e80a9011a005404181d3045e005c0428369018304e406880930a1e0334067880d07fa03240e7841f0182028c0f388e500a1032635080c9141a282c51787870de204f2064c6a108ae1ad406440c18d42054413480c113ea252a064c13d0f5e37aa00dc8f302e90056033810b114a23d49a08d8d022600541d980990942)) (q (ReplayFast.packedGroup 6 0x3e9c251801506d20a8c05e83328027001c004811d0056042c11380cd0272004405488a314ca390453189f50126143c068917b03b2028c03980a08023002408e80cd0216089c00880f1074a035c02080a28023047404980070a1e00ac004810f0216089c09c801104ce1c1c1b4902d014607640218037022e20341518a65016a02fc51980ca802304740158009021e042c113813901a2004c35280571b9d0026033811d0056029c00e80830012042c00f8369084e001c0ec8903091e04e400c838d0e0e0ecc00588ed014600444368033235e035c96480a91ba611440618531041e01e200cc017003a020c08e8109091e0e3400c801101ae1fc40a6800900ce1c1c0124019823a00ac05380830012001c084801f06d2109c2878093101a240c247808d0fca02141bc82fd1e2900260338009003a020c085848f071a047407180190152008408e80d1005604e43528083014e028c8bd89f5003e298c07f4021a03a198c8158c4b01a61c6c2894019823a00ac068810b02721a9400e808300120e34071801f01fe298c4d480a706d2109c07a85210caa006405890ef1b46035c1a780510022080c2d2849680130474068802b021604e435280070a1e0234042927b0a0a019c08e80a7011a001c28781390056024c266821101ae005c0418009003a020c247838d08a21fc40a68655147100760858139023a029c015800700ce020c247802d1206007400583b303b20da40518427004200cc05486ab0186008a019c86b12061c1c476800719ea194c31985c7105203d41768a8b227d008608e802b014e019c085802d003a0da42138083001621ac2478707000e07642878017011a194c57a80210c66035c2788de2805b020c08e8093021604e4003850f014e033c01580d10d4a076400f8f3b022e20341b48a6514ba109c519878700863e9c40e86f105420a7415185650ad6027a013cf3b116a1aac5f040258cb6009c319401d891222b48ab4011a4fa09e40534007800e020c0858227003a009408e80f1019a035c1d280110145009600e810b044e001c041803f009a050403b8278803b001c0418227003a0474012401d808a001c041810b044e00b40a0807707520072016c00701060e34480848f003e0c8c4d284e50066063c01e81ab005a3f042cd40458216089c0038083002e011408e80f100f60332022c0070106042c00f822702720e34480848f023a00ac04980d100020da404686a5084e22ec5318a1d1f0a035c19189a509ca00cc0c7803d005a3f040f2860d036235b2016c3231202061c0c481b50b0e0c72013c52d0a5e0ed46f14007823a042c1138139008a019c041801f000e011c47f8707005a02540138052808f0474022810b044e001c051802b0106007c1b4842700ce000409c80d10d4a22ec53189f5135240cc02d834a800f020c0338161023a020c0338187019a00ac00f8369030a271421380930002033c09c80d100d62bc4352904b14c6299452e89f5135228cc40e80470152411c09e8797103e028438780bd0eaa2c24003874b09a21804277405380b2014a02dc0570151012e2f281c704c2012c0d992ec80b318f4651826080af02c407a40478f661484023404d83120f140f085cf1d2d009e480848f009a009a029c02b06d2029c05191f5015101360ed89170bca012e3848ea0808f17a432c80891b463e4a022c0170026042c016c8ff00ce020c2f486530766328c013848f093e00b201fc8ff02d2123c436822910420b12016c479007d004e08e80d10056042c09c86a5014e023400b80131182298c5328a5d143a26a451989b512f6011401680cd021e264c41280d70416000409c802b0126020c40e8795003e01043e58c8b06d2028c150856b00ca4bbc025404581a200ac09c86a5019e04c480480470d06007c1b48c9f02a2055c1098288805b00040468093010a020c7c28271091e035c50a8de30caa14b42f74013823a0344015810b02721a94053808d002e00b4066810f1b76209452e8213041625ec02281312012011c341801f0025011601580d102721a944128213000200ac06881390d4a36ec5328a3314c626a450e899301ae024c041881d0082007c051804d06d24bbc7ac846f08e20162016c11d01a200ac08581390d4a023400b88c114c6299452e8a1d1c8228cc4bd8067014e00043b8820b0ede00ac3ef85fb008a143c0008139019e024c041880d003e00b43e582a106d101162f480a70ede1414015827306d2109c32a8020800b00140224011800a0042028c00504090136002806c808f001402d4043800a04b201ec00503ed00c60028030806f00140834033800a30ea015c005015d008630c861d0d3e02c40114017802e047404680a70a1e04240428021010600141c680af015204e4355808d01261f9445a8a63143a27d46a58f85068a035c033922f005603341d280a30256069c0dc402b8c7a123c00487f108a2047c72d852d0b0500862878005015e02a409c86ab01261f94053927b116a298c50e8d4b0f5a045c041801f800a00ca00bc017023a029c00f80830042009601e80cc80430014041836b023a02bc054801701a21ac405380cf095e042c46b8139006600041b48427117a298c52e89f5136a25ec26a80a3030e04c402d86990f0e1a0c2d9928b02aa0b94240401f800a047405780a9002e034435880a7011a) (ReplayFast.packedGroup 5 0xf40c8801106d2040c05480570d560344013842b14ba1bc43c340058a1e0006033810b000223fc0098707010602541d980148003019c041811d0062042c000813901260014009802714ca28cc40e8a69126e299c5098a5d12f626d4054800901a21a94066801f003a00641b480d70146005c21083af05fe2aec0e88457005e319a002c11d0062042c004813901a21a9400980cd000217a400280a3009e031c02883690096011a028c0311ab22582027c11d0062004c06680d103a2002402d810b02721a940498001003e01441b480d712c210845328a5d14d228cc4da897b126e207485382ff157605c4017c305029e0474017856b09a205440c183f701660a0a017c68507e21f32004c083023a042c00f8369001200640334009823a00c40a7810b0002024c04680d10026002405481390d4a22d45328a33103a299c5098a6313ea033441780a3002e0744134804f08ae088c09e89e9103e1bea004c08300ce04740188013019a042c00f836908420dac2fd80010272024c06886a5116a2994519881d14d224dc52e897b136a298c4b18a1d011a188c2f4802f01ae00243d0933501463e841d781d105fe2aec28281710e1e098c4af89d7012e18f430e835301621a1404d8118805f042c008c02b0caa0042009c0670216004c04140098012020a012c025005d012e02580f4800f01bc003405d8182001a02dc10d000d01661498006800b00140034057841a001a02ac15d000d014e070800680a318bc003404d861e001a01ac035000d012e1928006808f2314003404584f6001a021c219000d01069b78006807f4a54003403d99f6001a01dc3bb000d00de1978006806708ac003402d879e001a015c3bd000d005e08f80170209004600380d5065e1c6425587f126de08741c2400d801a0042012c007041a09da011c03b000d006e00383bb00aa022a008c00712060cbc1dd848f011633ec008809d00aa4a543908a01003608ac12c851f236e01fc17b8533244a23b2010c6670e0e33d42f4810321de238c8c8400d800e240c67d825700221c8403186cf0bc2199c0068dad0eb10076003862f00dd00660ce8006802f005c38388ff0095005e04a88ff0e0e005607482608027001c480848f011633ec0c08103087e374a008c00707760cbc02f845328ca455474c400f9d0a001a004c007001e2ba2003c08300ce047404980070a1e00ac004810f019a042c11381390022005c05488a314c626a40098707003200541c683a501c6197c05140198e0e01f40d38db9014500560038009023a00ac0858227019a04e400880a9114629945198e410126143c08780cf03b2007c0218117101a))) (q (q (ReplayFast.packedGroup 3 0x342005c11d0212002c033800d005600dc00c8011004a1284014400d893e0102005c06700620014000811d001202343f280850212006400880a9023e007c02e83688013020c000810b007a00ec004800b001e00d4006400f8012042c033803b007a002c01b8139027e006c071800f00b2148432a8c41026e0114029400b806e00cc0268055007d002603380830012042c01e80190206010c009865b0e0e002c43586328027047400280310002035c042808d012620340ec810b02720344352929719d21734282811480130014000811d010a0234049880d0216020c08e8001006200140a78023005a076409c8037003e) (ReplayFast.packedGroup 2 0x60338001023a00c4002800b01ae00340438109027202343f280850012033400c865b0092003c05486ab116a49ec53285051c8214042ae400f800200c4002811d0016035c0068109003202343f2808500120334049826700420da434f880d09610036002811d0062002406681090272024c04687e5057e)) (q (ReplayFast.packedGroup 1 0xc45a8a651c820004066809300ce001c06b807d0071002e0028031023a042c0008009019a024c02680d700fa0c2c0018081147a347c00f929d06d1) (ReplayFast.packedGroup 0 0x8300620474002810b0272002c05486ab0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464782 : (runProg 6 (evenMask 217) (s2464782,get4 s2464782 0) p2464782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z545 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z961 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1329 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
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
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h53 h58 h59 h64 h100 h115 h122
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2464782 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z2800 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z840,Z3735,Z840,Z840⟩,⟨Z1460,Z4133,Z1460,Z1460⟩,Z2132⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u59 (R u57 Z3011 57) 59),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z986,Z3903,Z986,Z986⟩,Z1559,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z516,Z3299,Z516,Z516⟩,⟨Z1170,Z3976,Z1170,Z1170⟩,(R u65 Z1685 65),Z2411⟩,⟨⟨(R u6 Z653 6),Z3489,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1365,Z4048,Z1365,Z1365⟩,(R u6 Z1912 6),Z2574⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2840,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z876,Z3782,Z876,Z876⟩,⟨Z1485,Z4152,Z1485,Z1485⟩,(R Z2169 u122 122)⟩,⟨⟨(R u65 Z402 65),(R (R Z3102 u122 122) u123 123),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u53 Z1019 53),Z3921,(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1579,Z2330⟩,⟨⟨Z553,Z3316,Z553,Z553⟩,⟨Z1204,Z3994,Z1204,Z1204⟩,(R u100 Z1733 100),Z2433⟩,⟨⟨(R u7 Z697 7),Z3546,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1385,Z4067,Z1385,Z1385⟩,(R u70 Z1949 70),Z2651⟩⟩,⟨⟨⟨Z141,(R Z2884 u64 64),Z141,Z141⟩,⟨Z907,Z3829,Z907,Z907⟩,Z1509,Z2226⟩,⟨⟨Z434,Z3192,Z434,Z434⟩,⟨Z1079,Z3940,Z1079,Z1079⟩,Z1616,Z2358⟩,⟨⟨Z575,Z3372,Z575,Z575⟩,⟨Z1263,Z4012,Z1263,Z1263⟩,(R u100 Z1833 100),Z2465⟩,⟨⟨(R u71 Z732 71),Z3613,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1405,Z4086,Z1405,Z1405⟩,(R u71 Z1999 71),(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2908,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z962,Z3875,Z962,Z962⟩,Z1529,(R u100 Z2257 100)⟩,⟨⟨Z471,Z3247,Z471,Z471⟩,⟨(R u7 Z1124 7),Z3958,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1636,Z2378⟩,⟨⟨Z616,Z3433,Z616,Z616⟩,⟨(R Z1317 u122 122),Z4030,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1854,Z2486⟩,⟨⟨Z784,Z3663,Z784,Z784⟩,⟨Z1421,Z4115,Z1421,Z1421⟩,(R u100 Z2048 100),(R u53 Z2761 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2804 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z850,Z3756,Z850,Z850⟩,⟨Z1468,Z4138,Z1468,Z1468⟩,(R (R Z2142 u41 41) u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u59 (R u57 Z3015 57) 59),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z995,Z3907,Z995,Z995⟩,Z1564,Z2305⟩,⟨⟨Z525,Z3303,Z525,Z525⟩,⟨Z1178,Z3980,Z1178,Z1178⟩,Z1699,Z2415⟩,⟨⟨(R u70 Z667 70),Z3501,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1373 u123 123),Z4053,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u6 Z1921 6),Z2586⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2855 u115 115) u117 117),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z884,Z3787,Z884,Z884⟩,⟨Z1490,(R Z4157 u115 115),Z1490,Z1490⟩,Z2200⟩,⟨⟨(R u65 Z409 65),(R u121 Z3138 121),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1032,Z3925,Z1032,Z1032⟩,Z1584,Z2334⟩,⟨⟨Z557,Z3320,Z557,Z557⟩,⟨Z1213,Z3998,Z1213,Z1213⟩,(R Z1768 u36 36),Z2440⟩,⟨⟨(R u7 Z704 7),Z3566,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1389,(R Z4071 u115 115),Z1389,Z1389⟩,Z1958,Z2658⟩⟩,⟨⟨⟨Z188,Z2889,Z188,Z188⟩,⟨Z924,Z3850,Z924,Z924⟩,Z1513,Z2233⟩,⟨⟨Z448,Z3200,Z448,Z448⟩,⟨(R u70 Z1093 70),Z3944,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1620,Z2362⟩,⟨⟨Z579,Z3378,Z579,Z579⟩,⟨(R (R Z1291 u25 25) u58 58),Z4016,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u100 Z1838 100),Z2469⟩,⟨⟨Z749,Z3617,Z749,Z749⟩,⟨Z1409,Z4091,Z1409,Z1409⟩,(R u71 Z2004 71),(R (R u53 (R Z2721 u49 49) 53) u61 61)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u121 Z2939 121),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z970,Z3879,Z970,Z970⟩,Z1533,Z2261⟩,⟨⟨Z478,(R Z3259 u123 123),Z478,Z478⟩,⟨(R u71 Z1142 71),Z3962,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1640,Z2382⟩,⟨⟨Z625,Z3439,Z625,Z625⟩,⟨(R Z1321 u122 122),Z4034,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u53 Z1866 53),(R (R Z2537 u115 115) u117 117)⟩,⟨⟨Z790,Z3689,Z790,Z790⟩,⟨Z1427,Z4120,Z1427,Z1427⟩,(R u121 Z2093 121),Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u53 Z2809 53),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z3761,Z860,Z860⟩,⟨Z1477,Z4143,Z1477,Z1477⟩,Z2154⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3078 u58 58) u64 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1000,Z3911,Z1000,Z1000⟩,Z1569,Z2318⟩,⟨⟨Z534,Z3307,Z534,Z534⟩,⟨Z1190,Z3984,Z1190,Z1190⟩,(R Z1716 u36 36),Z2420⟩,⟨⟨(R u70 Z674 70),Z3515,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1377,(R Z4057 u115 115),Z1377,Z1377⟩,Z1926,(R Z2592 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2869,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z894,Z3805,Z894,Z894⟩,⟨Z1494,Z4165,Z1494,Z1494⟩,Z2214⟩,⟨⟨Z421,Z3158,Z421,Z421⟩,⟨(R (R Z1054 u69 69) u117 117),Z3931,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1592,Z2341⟩,⟨⟨Z563,Z3333,Z563,Z563⟩,⟨(R u121 Z1249 121),Z4002,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1783,Z2453⟩,⟨⟨(R u71 Z717 71),Z3575,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1393,Z4076,Z1393,Z1393⟩,(R u7 Z1973 7),Z2684⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2893,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z935,Z3861,Z935,Z935⟩,Z1518,Z2242⟩,⟨⟨Z454,(R Z3207 u122 122),Z454,Z454⟩,⟨(R u70 Z1100 70),Z3948,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1625,Z2367⟩,⟨⟨Z590,Z3385,Z590,Z590⟩,⟨(R Z1295 u58 58),Z4021,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u100 Z1842 100),Z2474⟩,⟨⟨Z758,Z3627,Z758,Z758⟩,⟨Z1413,Z4095,Z1413,Z1413⟩,Z2019,Z2753⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u121 Z2943 121),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z975,Z3883,Z975,Z975⟩,Z1537,Z2265⟩,⟨⟨Z498,Z3291,Z498,Z498⟩,⟨(R u71 Z1150 71),Z3966,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u65 Z1670 65),Z2386⟩,⟨⟨(R Z631 u69 69),Z3454,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1339,Z4039,Z1339,Z1339⟩,Z1880,(R (R Z2563 u49 49) u58 58)⟩,⟨⟨(R u65 Z821 65),Z3707,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1442,Z4124,Z1442,Z1442⟩,(R u121 Z2102 121),Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2814,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z870,Z3775,Z870,Z870⟩,⟨Z1481,(R Z4147 u115 115),Z1481,Z1481⟩,(R Z2164 u122 122)⟩,⟨⟨(R u1 Z373 1),Z3098,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1004,Z3917,Z1004,Z1004⟩,Z1573,Z2326⟩,⟨⟨Z548,Z3312,Z548,Z548⟩,⟨Z1196,Z3988,Z1196,Z1196⟩,Z1725,Z2425⟩,⟨⟨Z682,Z3528,Z682,Z682⟩,⟨Z1381,Z4062,Z1381,Z1381⟩,(R u70 Z1941 70),(R Z2617 u49 49)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2880 u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z898,Z3823,Z898,Z898⟩,Z1500,(R Z2221 u123 123)⟩,⟨⟨Z427,(R (R (R Z3181 u58 58) u61 61) u64 64),Z427,Z427⟩,⟨(R u6 Z1069 6),Z3935,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R Z1611 u64 64),Z2346⟩,⟨⟨Z567,Z3341,Z567,Z567⟩,⟨(R u121 Z1257 121),Z4008,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R u100 Z1828 100),(R Z2460 u64 64)⟩,⟨⟨(R u71 Z726 71),Z3593,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1399,Z4081,Z1399,Z1399⟩,(R u71 Z1991 71),Z2688⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2899,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z951,Z3866,Z951,Z951⟩,Z1523,Z2253⟩,⟨⟨Z463,(R (R Z3235 u61 61) u64 64),Z463,Z463⟩,⟨Z1110,Z3952,Z1110,Z1110⟩,Z1632,Z2372⟩,⟨⟨(R Z601 u5 5),Z3415,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1306,Z4025,Z1306,Z1306⟩,(R u100 Z1849 100),Z2482⟩,⟨⟨Z772,Z3641,Z772,Z772⟩,⟨Z1417,Z4100,Z1417,Z1417⟩,(R u100 Z2038 100),(R u53 Z2757 53)⟩⟩,⟨⟨⟨(R u71 Z310 71),(R u59 (R u57 Z3001 57) 59),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z979,Z3898,Z979,Z979⟩,Z1541,(R u100 Z2269 100)⟩,⟨⟨Z506,Z3295,Z506,Z506⟩,⟨(R u71 Z1156 71),Z3972,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u65 Z1679 65),Z2394⟩,⟨⟨(R u6 Z638 6),Z3472,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1354,Z4044,Z1354,Z1354⟩,(R (R Z1902 u69 69) u117 117),Z2568⟩,⟨⟨(R u65 Z830 65),Z3713,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1455,Z4129,Z1455,Z1455⟩,(R u121 Z2109 121),Z2793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z2801 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3737,Z845,Z845⟩,⟨Z1462,(R Z4134 u115 115),Z1462,Z1462⟩,(R (R Z2138 u41 41) u58 58)⟩,⟨⟨Z315,(R u59 (R u57 Z3012 57) 59),Z315,Z315⟩,⟨Z988,Z3904,Z988,Z988⟩,Z1560,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z519,Z3300,Z519,Z519⟩,⟨Z1172,Z3977,Z1172,Z1172⟩,Z1687,Z2412⟩,⟨⟨Z656,Z3491,Z656,Z656⟩,⟨(R Z1370 u123 123),Z4049,(R Z1370 u123 123),(R Z1370 u123 123)⟩,(R u6 Z1915 6),Z2577⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2841,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z878,Z3783,Z878,Z878⟩,⟨Z1486,(R Z4154 u115 115),Z1486,Z1486⟩,Z2170⟩,⟨⟨(R u65 Z403 65),(R Z3103 u123 123),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u53 Z1022 53),Z3922,(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1581,Z2331⟩,⟨⟨Z554,Z3317,Z554,Z554⟩,⟨Z1207,Z3995,Z1207,Z1207⟩,Z1736,Z2434⟩,⟨⟨(R u7 Z700 7),Z3550,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1386,Z4068,Z1386,Z1386⟩,(R u70 Z1950 70),Z2652⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z2885 u64 64),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z911,Z3830,Z911,Z911⟩,Z1510,Z2227⟩,⟨⟨Z437,Z3193,Z437,Z437⟩,⟨(R u70 Z1086 70),Z3941,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1617,Z2359⟩,⟨⟨Z576,Z3373,Z576,Z576⟩,⟨Z1269,Z4013,Z1269,Z1269⟩,(R u100 Z1835 100),Z2466⟩,⟨⟨Z735,Z3614,Z735,Z735⟩,⟨Z1406,Z4087,Z1406,Z1406⟩,(R u71 Z2000 71),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2909,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z963,Z3876,Z963,Z963⟩,Z1530,(R u100 Z2258 100)⟩,⟨⟨Z472,Z3251,Z472,Z472⟩,⟨(R u7 Z1127 7),Z3959,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1637,Z2379⟩,⟨⟨Z618,Z3434,Z618,Z618⟩,⟨(R Z1318 u122 122),Z4031,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z1857,Z2487⟩,⟨⟨Z786,Z3668,Z786,Z786⟩,⟨Z1422,Z4116,Z1422,Z1422⟩,(R u100 Z2049 100),(R u53 Z2762 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z3758,Z854,Z854⟩,⟨Z1471,Z4139,Z1471,Z1471⟩,(R Z2143 u58 58)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u59 Z3024 59),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z997,Z3908,Z997,Z997⟩,Z1565,Z2306⟩,⟨⟨Z526,Z3304,Z526,Z526⟩,⟨Z1181,Z3981,Z1181,Z1181⟩,Z1701,Z2416⟩,⟨⟨(R u70 Z668 70),Z3509,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1374 u123 123),Z4054,(R Z1374 u123 123),(R Z1374 u123 123)⟩,(R u6 Z1923 6),(R Z2588 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2856 u117 117),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z886,Z3792,Z886,Z886⟩,⟨Z1491,Z4162,Z1491,Z1491⟩,Z2203⟩,⟨⟨(R u65 Z411 65),(R u121 Z3143 121),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1035,Z3926,Z1035,Z1035⟩,Z1585,Z2335⟩,⟨⟨Z559,Z3321,Z559,Z559⟩,⟨Z1214,Z3999,Z1214,Z1214⟩,(R u100 Z1773 100),Z2442⟩,⟨⟨(R u7 Z706 7),Z3568,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1390,Z4073,Z1390,Z1390⟩,(R u7 Z1962 7),Z2660⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2890,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z925,Z3854,Z925,Z925⟩,Z1514,Z2235⟩,⟨⟨Z450,Z3204,Z450,Z450⟩,⟨(R u70 Z1095 70),Z3945,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1621,Z2363⟩,⟨⟨Z580,Z3380,Z580,Z580⟩,⟨(R (R Z1292 u25 25) u58 58),Z4017,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,(R u100 Z1839 100),Z2470⟩,⟨⟨Z751,Z3618,Z751,Z751⟩,⟨Z1410,Z4092,Z1410,Z1410⟩,Z2005,(R (R u53 (R Z2722 u49 49) 53) u61 61)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u121 Z2940 121),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z972,Z3880,Z972,Z972⟩,Z1534,Z2262⟩,⟨⟨Z480,(R Z3260 u123 123),Z480,Z480⟩,⟨(R u71 Z1144 71),Z3963,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u1 Z1644 1),Z2383⟩,⟨⟨(R Z627 u69 69),Z3441,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1322,Z4035,Z1322,Z1322⟩,(R u53 Z1869 53),Z2541⟩,⟨⟨Z792,Z3690,Z792,Z792⟩,⟨Z1428,Z4121,Z1428,Z1428⟩,(R u121 Z2096 121),Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u53 Z2810 53),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z3762,Z863,Z863⟩,⟨Z1478,Z4144,Z1478,Z1478⟩,Z2156⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3095,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1001,Z3912,Z1001,Z1001⟩,Z1570,Z2323⟩,⟨⟨Z537,Z3308,Z537,Z537⟩,⟨Z1191,Z3985,Z1191,Z1191⟩,(R u100 Z1720 100),Z2421⟩,⟨⟨(R u70 Z676 70),Z3517,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1378,Z4059,Z1378,Z1378⟩,(R u70 Z1935 70),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2871,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,Z3806,Z895,Z895⟩,⟨Z1496,Z4166,Z1496,Z1496⟩,(R Z2217 u123 123)⟩,⟨⟨Z422,Z3178,Z422,Z422⟩,⟨Z1057,Z3932,Z1057,Z1057⟩,Z1599,Z2342⟩,⟨⟨Z564,Z3335,Z564,Z564⟩,⟨(R u121 Z1251 121),(R Z4003 u115 115),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R Z1798 u115 115),(R Z2456 u64 64)⟩,⟨⟨(R u71 Z720 71),Z3581,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1394,Z4077,Z1394,Z1394⟩,(R u7 Z1974 7),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2895,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z947 u115 115),Z3862,(R Z947 u115 115),(R Z947 u115 115)⟩,Z1519,Z2250⟩,⟨⟨Z457,(R Z3209 u122 122),Z457,Z457⟩,⟨(R u70 Z1102 70),Z3949,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1626,Z2368⟩,⟨⟨Z593,Z3386,Z593,Z593⟩,⟨Z1296,Z4022,Z1296,Z1296⟩,(R u100 Z1846 100),Z2475⟩,⟨⟨Z760,Z3632,Z760,Z760⟩,⟨Z1414,(R Z4096 u115 115),Z1414,Z1414⟩,Z2025,(R u53 Z2754 53)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u121 Z2944 121),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z976,Z3895,Z976,Z976⟩,Z1538,(R u100 Z2266 100)⟩,⟨⟨Z500,Z3292,Z500,Z500⟩,⟨(R u71 Z1152 71),(R Z3967 u115 115),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u65 Z1673 65),Z2388⟩,⟨⟨(R Z632 u69 69),Z3456,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1343 u25 25),Z4040,(R Z1343 u25 25),(R Z1343 u25 25)⟩,Z1883,(R (R Z2565 u49 49) u58 58)⟩,⟨⟨(R u65 Z824 65),Z3708,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨(R (R Z1450 u25 25) u61 61),Z4125,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,(R u121 Z2104 121),Z2790⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u53 Z2817 53),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z872,Z3776,Z872,Z872⟩,⟨Z1482,Z4149,Z1482,Z1482⟩,(R Z2166 u122 122)⟩,⟨⟨(R u1 Z379 1),(R (R Z3099 u122 122) u123 123),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u53 Z1008 53),Z3918,(R u53 Z1008 53),(R u53 Z1008 53)⟩,Z1575,Z2327⟩,⟨⟨Z550,Z3313,Z550,Z550⟩,⟨Z1198,Z3989,Z1198,Z1198⟩,Z1727,Z2427⟩,⟨⟨Z686,Z3530,Z686,Z686⟩,⟨Z1382,Z4063,Z1382,Z1382⟩,(R u70 Z1944 70),Z2647⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2881 u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z902,Z3826,Z902,Z902⟩,Z1502,(R Z2222 u123 123)⟩,⟨⟨Z428,(R (R Z3182 u61 61) u64 64),Z428,Z428⟩,⟨(R u6 Z1073 6),Z3936,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R Z1612 u64 64),Z2348⟩,⟨⟨Z568,Z3351,Z568,Z568⟩,⟨(R u121 Z1258 121),Z4009,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u100 Z1829 100),(R Z2461 u64 64)⟩,⟨⟨(R u71 Z727 71),Z3596,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1402,Z4082,Z1402,Z1402⟩,(R u71 Z1993 71),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2903,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z952,Z3868,Z952,Z952⟩,Z1525,(R u100 Z2254 100)⟩,⟨⟨Z466,Z3239,Z466,Z466⟩,⟨(R u7 Z1113 7),Z3953,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1633,Z2374⟩,⟨⟨(R Z602 u5 5),Z3417,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1307,(R Z4026 u115 115),Z1307,Z1307⟩,(R u100 Z1850 100),Z2483⟩,⟨⟨Z775,Z3642,Z775,Z775⟩,⟨Z1418,Z4101,Z1418,Z1418⟩,(R u100 Z2042 100),(R u53 Z2758 53)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R u59 (R u57 Z3002 57) 59),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z980,Z3900,Z980,Z980⟩,Z1547,Z2276⟩,⟨⟨Z507,Z3296,Z507,Z507⟩,⟨Z1158,Z3973,Z1158,Z1158⟩,(R u65 Z1681 65),Z2398⟩,⟨⟨(R u6 Z641 6),Z3477,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1356,Z4045,Z1356,Z1356⟩,(R (R Z1903 u69 69) u117 117),Z2570⟩,⟨⟨(R u65 Z832 65),Z3715,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1456,Z4130,Z1456,Z1456⟩,Z2117,Z2794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z2802 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3739,Z847,Z847⟩,⟨Z1465,Z4136,Z1465,Z1465⟩,(R (R Z2140 u41 41) u58 58)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u59 (R u57 Z3013 57) 59),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z991,Z3905,Z991,Z991⟩,Z1561,(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z521,Z3301,Z521,Z521⟩,⟨Z1174,Z3978,Z1174,Z1174⟩,Z1693,Z2413⟩,⟨⟨(R u70 Z661 70),Z3495,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1371 u123 123),Z4050,(R Z1371 u123 123),(R Z1371 u123 123)⟩,(R u6 Z1918 6),Z2580⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z2853 u115 115) u117 117),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z880,Z3784,Z880,Z880⟩,⟨Z1487,(R Z4155 u115 115),Z1487,Z1487⟩,(R u59 Z2180 59)⟩,⟨⟨(R u65 Z405 65),(R u121 Z3132 121),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1025 u5 5),Z3923,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1582,Z2332⟩,⟨⟨Z555,Z3318,Z555,Z555⟩,⟨Z1210,Z3996,Z1210,Z1210⟩,Z1744,Z2435⟩,⟨⟨(R u7 Z701 7),Z3563,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1387,Z4069,Z1387,Z1387⟩,(R u70 Z1951 70),Z2654⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2886,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z916,Z3831,Z916,Z916⟩,Z1511,Z2229⟩,⟨⟨Z440,Z3198,Z440,Z440⟩,⟨(R u70 Z1089 70),Z3942,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1618,Z2360⟩,⟨⟨Z577,Z3375,Z577,Z577⟩,⟨Z1283,Z4014,Z1283,Z1283⟩,(R u100 Z1836 100),Z2467⟩,⟨⟨Z739,Z3615,Z739,Z739⟩,⟨Z1407,Z4088,Z1407,Z1407⟩,(R u71 Z2002 71),(R Z2695 u115 115)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2910,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z964,Z3877,Z964,Z964⟩,Z1531,Z2259⟩,⟨⟨Z473,Z3257,Z473,Z473⟩,⟨(R u7 Z1130 7),Z3960,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1638,Z2380⟩,⟨⟨Z619,Z3436,Z619,Z619⟩,⟨(R Z1319 u122 122),Z4032,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u53 Z1860 53),(R u121 Z2522 121)⟩,⟨⟨Z787,Z3670,Z787,Z787⟩,⟨Z1423,(R Z4117 u115 115),Z1423,Z1423⟩,(R u100 Z2054 100),Z2764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u53 Z2807 53),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,Z3759,Z856,Z856⟩,⟨Z1475,Z4140,Z1475,Z1475⟩,Z2144⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3052,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z998,Z3909,Z998,Z998⟩,Z1566,Z2309⟩,⟨⟨Z527,Z3305,Z527,Z527⟩,⟨Z1184,Z3982,Z1184,Z1184⟩,Z1710,Z2418⟩,⟨⟨(R u70 Z670 70),Z3510,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1375,Z4055,Z1375,Z1375⟩,(R u6 Z1924 6),(R Z2589 u122 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z2858 u115 115) u117 117),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z889,Z3801,Z889,Z889⟩,⟨Z1492,Z4163,Z1492,Z1492⟩,Z2209⟩,⟨⟨(R u65 Z412 65),(R u121 Z3144 121),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1041,(R Z3927 u115 115),Z1041,Z1041⟩,Z1586,Z2336⟩,⟨⟨Z560,Z3328,Z560,Z560⟩,⟨Z1215,Z4000,Z1215,Z1215⟩,(R u100 Z1774 100),Z2444⟩,⟨⟨Z709,Z3569,Z709,Z709⟩,⟨Z1391,Z4074,Z1391,Z1391⟩,(R u7 Z1967 7),Z2662⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2891,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z926,Z3859,Z926,Z926⟩,Z1516,Z2236⟩,⟨⟨Z451,(R Z3205 u122 122),Z451,Z451⟩,⟨(R u70 Z1097 70),Z3946,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1623,Z2365⟩,⟨⟨Z583,Z3382,Z583,Z583⟩,⟨(R (R Z1293 u25 25) u58 58),Z4018,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u100 Z1840 100),Z2472⟩,⟨⟨Z752,Z3619,Z752,Z752⟩,⟨Z1411,Z4093,Z1411,Z1411⟩,Z2011,(R (R u53 (R Z2725 u49 49) 53) u61 61)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z2941 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z973,Z3881,Z973,Z973⟩,Z1535,(R u100 Z2263 100)⟩,⟨⟨Z481,(R Z3262 u123 123),Z481,Z481⟩,⟨(R u71 Z1146 71),Z3964,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u1 Z1647 1),Z2384⟩,⟨⟨(R Z628 u69 69),Z3445,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u59 Z1329 59),Z4037,(R u59 Z1329 59),(R u59 Z1329 59)⟩,(R Z1874 u5 5),Z2553⟩,⟨⟨(R u1 Z798 1),Z3692,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1430,Z4122,Z1430,Z1430⟩,(R u121 Z2098 121),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2811,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z3763,Z866,Z866⟩,⟨Z1479,Z4145,Z1479,Z1479⟩,Z2158⟩,⟨⟨Z368,Z3096,Z368,Z368⟩,⟨Z1002,Z3913,Z1002,Z1002⟩,Z1571,Z2324⟩,⟨⟨Z540,Z3309,Z540,Z540⟩,⟨Z1193,Z3986,Z1193,Z1193⟩,(R u100 Z1721 100),Z2422⟩,⟨⟨(R u70 Z677 70),Z3519,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1379,Z4060,Z1379,Z1379⟩,(R u70 Z1938 70),(R u59 Z2599 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z896,Z3808,Z896,Z896⟩,⟨Z1497,Z4167,Z1497,Z1497⟩,(R Z2219 u123 123)⟩,⟨⟨Z424,(R (R (R Z3179 u58 58) u61 61) u64 64),Z424,Z424⟩,⟨(R u6 Z1060 6),Z3933,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1609 u64 64),Z2343⟩,⟨⟨Z565,Z3337,Z565,Z565⟩,⟨(R u121 Z1252 121),(R Z4004 u115 115),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u100 Z1826 100),(R Z2458 u64 64)⟩,⟨⟨(R u71 Z721 71),Z3589,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1395,Z4079,Z1395,Z1395⟩,(R u7 Z1978 7),Z2686⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2896,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z949 u115 115),Z3863,(R Z949 u115 115),(R Z949 u115 115)⟩,Z1520,(R u100 Z2251 100)⟩,⟨⟨Z459,(R Z3210 u122 122),Z459,Z459⟩,⟨(R u70 Z1103 70),Z3950,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1627,Z2369⟩,⟨⟨Z596,Z3388,Z596,Z596⟩,⟨Z1297,Z4023,Z1297,Z1297⟩,(R u100 Z1847 100),Z2477⟩,⟨⟨Z769,Z3633,Z769,Z769⟩,⟨Z1415,Z4098,Z1415,Z1415⟩,(R Z2033 u36 36),(R u53 Z2755 53)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z977,Z3896,Z977,Z977⟩,Z1539,(R u100 Z2267 100)⟩,⟨⟨Z503,Z3293,Z503,Z503⟩,⟨(R u71 Z1153 71),(R Z3968 u115 115),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u65 Z1675 65),Z2389⟩,⟨⟨Z633,Z3458,Z633,Z633⟩,⟨Z1351,Z4041,Z1351,Z1351⟩,Z1889,(R (R Z2566 u49 49) u58 58)⟩,⟨⟨(R u65 Z826 65),Z3710,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨(R (R Z1451 u25 25) u61 61),(R Z4126 u115 115),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,(R u121 Z2106 121),Z2791⟩⟩⟩,⟨⟨⟨⟨Z35,(R u53 Z2818 53),Z35,Z35⟩,⟨Z873,Z3778,Z873,Z873⟩,⟨Z1483,Z4150,Z1483,Z1483⟩,(R Z2167 u122 122)⟩,⟨⟨(R u65 Z396 65),(R (R Z3100 u122 122) u123 123),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u53 Z1013 53),Z3919,(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1576,Z2328⟩,⟨⟨Z551,Z3314,Z551,Z551⟩,⟨Z1200,Z3990,Z1200,Z1200⟩,(R u100 Z1730 100),Z2430⟩,⟨⟨(R u7 Z688 7),Z3531,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1383,Z4064,Z1383,Z1383⟩,(R u70 Z1946 70),Z2648⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2882,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z903,Z3827,Z903,Z903⟩,Z1506,Z2223⟩,⟨⟨Z431,(R (R Z3183 u58 58) u61 61),Z431,Z431⟩,⟨(R u6 Z1074 6),Z3937,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R Z1613 u64 64),Z2356⟩,⟨⟨Z570,Z3352,Z570,Z570⟩,⟨(R u121 Z1260 121),Z4010,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u100 Z1830 100),Z2463⟩,⟨⟨(R u71 Z729 71),Z3602,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1403,Z4083,Z1403,Z1403⟩,(R u71 Z1994 71),(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2906,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z954,Z3873,Z954,Z954⟩,Z1526,Z2255⟩,⟨⟨Z468,Z3245,Z468,Z468⟩,⟨(R u7 Z1118 7),Z3954,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1634,Z2376⟩,⟨⟨Z610,Z3422,Z610,Z610⟩,⟨Z1309,Z4028,Z1309,Z1309⟩,(R u100 Z1851 100),Z2484⟩,⟨⟨Z777,Z3645,Z777,Z777⟩,⟨Z1419,Z4113,Z1419,Z1419⟩,(R u100 Z2043 100),(R u53 Z2759 53)⟩⟩,⟨⟨⟨(R u71 Z312 71),(R u59 (R u57 Z3003 57) 59),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z982,Z3901,Z982,Z982⟩,Z1549,Z2278⟩,⟨⟨Z510,Z3297,Z510,Z510⟩,⟨Z1163,Z3974,Z1163,Z1163⟩,(R u65 Z1682 65),Z2409⟩,⟨⟨(R u6 Z647 6),Z3486,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1360,Z4046,Z1360,Z1360⟩,(R (R Z1904 u69 69) u117 117),Z2571⟩,⟨⟨(R u65 Z834 65),Z3716,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1457,Z4131,Z1457,Z1457⟩,Z2128,Z2796⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z2803 u117 117),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3741,Z849,Z849⟩,⟨Z1466,Z4137,Z1466,Z1466⟩,(R (R Z2141 u41 41) u58 58)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u59 (R u57 Z3014 57) 59),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z992,Z3906,Z992,Z992⟩,Z1562,Z2303⟩,⟨⟨Z522,Z3302,Z522,Z522⟩,⟨Z1176,Z3979,Z1176,Z1176⟩,Z1698,Z2414⟩,⟨⟨(R u70 Z664 70),Z3496,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1372 u123 123),Z4052,(R Z1372 u123 123),(R Z1372 u123 123)⟩,(R u6 Z1920 6),Z2583⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2854 u115 115) u117 117),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z882,Z3786,Z882,Z882⟩,⟨Z1488,(R Z4156 u115 115),Z1488,Z1488⟩,(R Z2192 u41 41)⟩,⟨⟨(R u65 Z408 65),(R u121 Z3137 121),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1031,Z3924,Z1031,Z1031⟩,Z1583,Z2333⟩,⟨⟨Z556,Z3319,Z556,Z556⟩,⟨Z1212,Z3997,Z1212,Z1212⟩,Z1746,Z2437⟩,⟨⟨(R u7 Z703 7),Z3564,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1388,Z4070,Z1388,Z1388⟩,Z1952,Z2656⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2887,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z919,Z3832,Z919,Z919⟩,Z1512,Z2230⟩,⟨⟨Z442,Z3199,Z442,Z442⟩,⟨(R u70 Z1091 70),Z3943,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1619,Z2361⟩,⟨⟨Z578,Z3376,Z578,Z578⟩,⟨Z1286,Z4015,Z1286,Z1286⟩,(R u100 Z1837 100),Z2468⟩,⟨⟨Z746,Z3616,Z746,Z746⟩,⟨Z1408,Z4089,Z1408,Z1408⟩,(R u71 Z2003 71),(R u53 Z2703 53)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2911,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z967,Z3878,Z967,Z967⟩,Z1532,(R u100 Z2260 100)⟩,⟨⟨Z474,(R Z3258 u123 123),Z474,Z474⟩,⟨(R u71 Z1139 71),Z3961,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1639,Z2381⟩,⟨⟨Z622,Z3437,Z622,Z622⟩,⟨(R Z1320 u122 122),Z4033,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1863,(R u121 Z2523 121)⟩,⟨⟨Z789,Z3677,Z789,Z789⟩,⟨Z1426,Z4119,Z1426,Z1426⟩,Z2061,Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u53 Z2808 53),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,Z3760,Z858,Z858⟩,⟨Z1476,(R Z4141 u115 115),Z1476,Z1476⟩,Z2150⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u59 Z3061 59),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z999,Z3910,Z999,Z999⟩,Z1567,Z2315⟩,⟨⟨Z528,Z3306,Z528,Z528⟩,⟨Z1186,Z3983,Z1186,Z1186⟩,(R Z1715 u36 36),Z2419⟩,⟨⟨(R u70 Z673 70),Z3512,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1376,Z4056,Z1376,Z1376⟩,(R u6 Z1925 6),(R Z2591 u122 122)⟩⟩,⟨⟨⟨Z88,Z2859,Z88,Z88⟩,⟨Z892,Z3803,Z892,Z892⟩,⟨Z1493,Z4164,Z1493,Z1493⟩,Z2211⟩,⟨⟨Z417,(R u121 Z3150 121),Z417,Z417⟩,⟨(R (R Z1053 u69 69) u117 117),(R Z3928 u115 115),(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1587,Z2340⟩,⟨⟨Z561,Z3331,Z561,Z561⟩,⟨(R u121 Z1246 121),Z4001,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u100 Z1777 100),Z2450⟩,⟨⟨(R u71 Z714 71),Z3570,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1392,Z4075,Z1392,Z1392⟩,(R u7 Z1968 7),Z2665⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2892,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z929,Z3860,Z929,Z929⟩,Z1517,Z2239⟩,⟨⟨Z453,(R Z3206 u122 122),Z453,Z453⟩,⟨(R u70 Z1099 70),Z3947,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1624,Z2366⟩,⟨⟨Z584,Z3384,Z584,Z584⟩,⟨(R (R Z1294 u25 25) u58 58),Z4019,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u100 Z1841 100),Z2473⟩,⟨⟨Z755,Z3620,Z755,Z755⟩,⟨Z1412,Z4094,Z1412,Z1412⟩,Z2013,(R (R u53 (R Z2726 u49 49) 53) u61 61)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u121 Z2942 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z974,Z3882,Z974,Z974⟩,Z1536,(R u100 Z2264 100)⟩,⟨⟨Z484,(R Z3263 u123 123),Z484,Z484⟩,⟨(R u71 Z1148 71),Z3965,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R (R Z1661 u41 41) u49 49),Z2385⟩,⟨⟨(R Z630 u69 69),Z3446,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R u59 Z1332 59),Z4038,(R u59 Z1332 59),(R u59 Z1332 59)⟩,Z1879,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3696,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1431,Z4123,Z1431,Z1431⟩,(R u121 Z2100 121),Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z3764,Z868,Z868⟩,⟨Z1480,Z4146,Z1480,Z1480⟩,Z2161⟩,⟨⟨(R u1 Z370 1),Z3097,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1003,Z3914,Z1003,Z1003⟩,Z1572,Z2325⟩,⟨⟨Z545,Z3310,Z545,Z545⟩,⟨Z1194,Z3987,Z1194,Z1194⟩,(R u100 Z1722 100),Z2424⟩,⟨⟨(R u70 Z679 70),Z3524,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1380,Z4061,Z1380,Z1380⟩,(R u70 Z1940 70),(R u59 Z2611 59)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z897,Z3809,Z897,Z897⟩,Z1499,(R Z2220 u123 123)⟩,⟨⟨Z425,(R (R (R Z3180 u58 58) u61 61) u64 64),Z425,Z425⟩,⟨(R u6 Z1063 6),Z3934,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1610 u64 64),Z2345⟩,⟨⟨Z566,Z3339,Z566,Z566⟩,⟨(R u121 Z1255 121),Z4007,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u100 Z1827 100),(R Z2459 u64 64)⟩,⟨⟨(R u71 Z723 71),Z3591,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1398,Z4080,Z1398,Z1398⟩,(R u71 Z1988 71),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2897,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z950 u115 115),Z3864,(R Z950 u115 115),(R Z950 u115 115)⟩,Z1522,Z2252⟩,⟨⟨Z460,Z3211,Z460,Z460⟩,⟨Z1105,Z3951,Z1105,Z1105⟩,Z1629,Z2371⟩,⟨⟨Z599,Z3390,Z599,Z599⟩,⟨Z1298,Z4024,Z1298,Z1298⟩,(R u100 Z1848 100),Z2480⟩,⟨⟨Z771,Z3635,Z771,Z771⟩,⟨Z1416,Z4099,Z1416,Z1416⟩,(R Z2034 u36 36),(R u53 Z2756 53)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u59 (R u57 Z3000 57) 59),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z978,Z3897,Z978,Z978⟩,Z1540,Z2268⟩,⟨⟨Z504,Z3294,Z504,Z504⟩,⟨(R u71 Z1155 71),Z3971,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u65 Z1676 65),Z2392⟩,⟨⟨(R u6 Z635 6),Z3460,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1353,(R Z4042 u115 115),Z1353,Z1353⟩,(R (R Z1901 u69 69) u117 117),(R Z2567 u58 58)⟩,⟨⟨(R u65 Z828 65),Z3712,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨(R (R Z1453 u25 25) u61 61),Z4128,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,(R u121 Z2107 121),Z2792⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u53 Z2819 53),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z875,Z3780,Z875,Z875⟩,⟨Z1484,Z4151,Z1484,Z1484⟩,(R Z2168 u122 122)⟩,⟨⟨(R u65 Z399 65),(R (R Z3101 u122 122) u123 123),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u53 Z1017 53),Z3920,(R u53 Z1017 53),(R u53 Z1017 53)⟩,Z1578,Z2329⟩,⟨⟨Z552,Z3315,Z552,Z552⟩,⟨Z1202,Z3993,Z1202,Z1202⟩,(R u100 Z1731 100),Z2432⟩,⟨⟨(R u7 Z694 7),Z3545,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1384,Z4066,Z1384,Z1384⟩,(R u70 Z1947 70),Z2649⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2883 u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z905,Z3828,Z905,Z905⟩,Z1508,Z2224⟩,⟨⟨Z433,(R (R Z3184 u58 58) u64 64),Z433,Z433⟩,⟨(R u6 Z1077 6),Z3938,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1614,Z2357⟩,⟨⟨Z574,Z3353,Z574,Z574⟩,⟨(R u121 Z1261 121),Z4011,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u100 Z1831 100),Z2464⟩,⟨⟨(R u71 Z730 71),Z3611,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1404,(R Z4084 u115 115),Z1404,Z1404⟩,(R u71 Z1997 71),Z2691⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2907,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z961,Z3874,Z961,Z961⟩,Z1528,Z2256⟩,⟨⟨Z469,Z3246,Z469,Z469⟩,⟨(R u7 Z1120 7),Z3957,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1635,Z2377⟩,⟨⟨Z612,Z3425,Z612,Z612⟩,⟨Z1312,Z4029,Z1312,Z1312⟩,Z1852,Z2485⟩,⟨⟨Z781,Z3661,Z781,Z781⟩,⟨Z1420,Z4114,Z1420,Z1420⟩,Z2045,(R u53 Z2760 53)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u59 (R u57 Z3010 57) 59),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z984,Z3902,Z984,Z984⟩,Z1550,Z2291⟩,⟨⟨Z513,Z3298,Z513,Z513⟩,⟨Z1168,Z3975,Z1168,Z1168⟩,(R u65 Z1684 65),Z2410⟩,⟨⟨(R u6 Z650 6),Z3488,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1362,Z4047,Z1362,Z1362⟩,Z1905,Z2573⟩,⟨⟨(R u65 Z837 65),Z3733,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1458,Z4132,Z1458,Z1458⟩,Z2130,Z2797⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464782 ok2464782)
