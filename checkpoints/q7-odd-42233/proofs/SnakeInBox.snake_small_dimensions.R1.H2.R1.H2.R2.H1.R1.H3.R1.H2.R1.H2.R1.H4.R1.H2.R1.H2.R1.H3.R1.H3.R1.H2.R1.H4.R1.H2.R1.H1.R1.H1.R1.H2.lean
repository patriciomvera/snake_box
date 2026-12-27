import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2358505 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3473791) (lf 548869) (lf 548869)) (lf 11879702701) (lf 1728595) (lf 1974385)) (node (node (lf 5570256915) (lf 15704342545) (lf 5570256915) (lf 5570256915)) (lf 105015911211163) (lf 1810651) (lf 16712122600)) (node (node (lf 14832345237) (lf 138553901154406) (lf 14832345237) (lf 14832345237)) (lf 1597507) (lf 15637979301) (lf 3227907)) (node (lf 15637815433) (lf 12175256455500821782594) (lf 9224444023324234301610) (lf 3162443))) (node (node (node (lf 1351813) (lf 15704563818) (lf 1351813) (lf 1351813)) (lf 12550856883) (lf 14832787605) (lf 1085498367919390896)) (node (node (lf 12147990677) (lf 128654940913716) (lf 12147990677) (lf 12147990677)) (lf 12685107357) (lf 52232909938767) (lf 16980599003)) (node (lf 999903581552459926) (lf 13758931139) (lf 135805726957799) (lf 3244303)) (node (lf 129205167038635) (lf 6241787981) (lf 15906726093) (lf 3318163))) (node (node (node (lf 9887797121271134814212) (lf 12483354682) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 103366241058964) (lf 103367511432038389123694614) (lf 1859763)) (node (node (lf 1228948) (lf 117660227125306) (lf 1228948) (lf 1228948)) (lf 34638576148511) (lf 17114587295) (lf 139105067180221)) (node (lf 11611185315) (lf 98531217785703672605851654) (lf 15638257865) (lf 3162411)) (node (lf 11611234469) (lf 7449747535) (lf 69826572574823) (lf 3342703))) (node (node (node (lf 1695879) (lf 17046683655) (lf 1695879) (lf 1695879)) (lf 1107989974220161174) (lf 104576584825608357357895706) (lf 16712130775)) (node (node (lf 120407194820755) (lf 119861129461846) (lf 120407194820755) (lf 120407194820755)) (lf 17114325167) (lf 6913024067) (lf 140204310257855)) (node (lf 12282290339) (lf 99135754527527676485877828) (lf 59930565173323) (lf 3473719)) (node (lf 7449468967) (lf 8781650092566125297862) (lf 140203907735783) (lf 3449251)))) (node (node (node (node (lf 1204359) (lf 12080685108) (lf 1204359) (lf 1204359)) (lf 16174686381) (lf 6107586627) (lf 111225898279995991999184944)) (node (node (lf 12013707411) (lf 16643981329) (lf 12013707411) (lf 12013707411)) (lf 9224227824150619963546) (lf 16980353243) (lf 8523849851)) (node (node (lf 2080595991) (lf 138554169589866) (lf 2080595991) (lf 2080595991)) (lf 6644359235) (lf 127558517031076) (lf 3449251)) (node (lf 127555161342088) (lf 129206375243971) (lf 68727060930667) (lf 3178833))) (node (node (node (lf 319495) (lf 16644087928) (lf 319495) (lf 319495)) (lf 12550824083) (lf 14094467220) (lf 1007699)) (node (node (lf 10256777031044682629126) (lf 139650057355316) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 139100906021037) (lf 69825364451359) (lf 17114816699)) (node (lf 2886000675) (lf 13758963909) (lf 9076870068535266394278) (lf 3490067)) (node (lf 129205167022243) (lf 13758980293) (lf 16980517101) (lf 3342691))) (node (node (node (lf 918828892453732484) (lf 14362402902) (lf 918828892453732484) (lf 918828892453732484)) (lf 34638307680279) (lf 1108007568553951382) (lf 8523817079)) (node (node (lf 17044376608787) (lf 131953878499386) (lf 17044376608787) (lf 17044376608787)) (lf 69823216672815) (lf 140202699579599) (lf 1139548160517701820)) (node (lf 12148056227) (lf 127007486189767) (lf 15638257865) (lf 3178801)) (node (lf 12685025453) (lf 7449862223) (lf 69826572574767) (lf 3457393))) (node (node (node (lf 927837191354318982) (lf 12214255633) (lf 927837191354318982) (lf 927837191354318982)) (lf 66524279136309) (lf 122610245001371) (lf 17114783927)) (node (node (lf 981871590655615122) (lf 136353804124246) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200551866543) (lf 13060772241828601151522) (lf 1148555360443547838)) (node (lf 15503646887) (lf 99135754527527676485861384) (lf 109412288176133265261609002) (lf 3440955)) (node (lf 12819243183) (lf 12396576851988690042896) (lf 140203907735727) (lf 3219847)))) (node (node (node (node (lf 1597587) (lf 12483338298) (lf 1597587) (lf 1597587)) (lf 3959857203) (lf 1728707) (lf 132507192107217)) (node (node (lf 1220629) (lf 17046683665) (lf 1220629) (lf 1220629)) (lf 33539064504349) (lf 1810637) (lf 8523833451)) (node (node (lf 6375596055) (lf 139654083887216) (lf 6375596055) (lf 6375596055)) (lf 15235326147) (lf 61029942616103) (lf 3178765)) (node (lf 58827831894059) (lf 129207314768067) (lf 68727060930637) (lf 3408215))) (node (node (node (lf 1368199) (lf 17046741118) (lf 1368199) (lf 1368199)) (lf 11363464596172608782356) (lf 52232775721031) (lf 2056439)) (node (node (lf 12282224791) (lf 119858981978166) (lf 12282224791) (lf 12282224791)) (lf 16980091061) (lf 14967070935) (lf 9372081034554964132026)) (node (lf 11476967587) (lf 47833655337027) (lf 9076870067985174806694) (lf 3195163)) (node (lf 1417261) (lf 14832771277) (lf 139104396091565) (lf 3457383))) (node (node (node (lf 385055) (lf 15704342535) (lf 385055) (lf 385055)) (lf 93696104703966975552176150) (lf 66526426882121) (lf 8523800679)) (node (node (lf 50031738707987) (lf 117661166649416) (lf 50031738707987) (lf 50031738707987)) (lf 11732696719070832476190) (lf 14899970256) (lf 115457138711704186634747998)) (node (lf 12148121765) (lf 127008023109831) (lf 16712016073) (lf 3326257)) (node (lf 15906349229) (lf 14966989007) (lf 69826438324271) (lf 3424627))) (node (node (node (lf 1187977) (lf 13422362641) (lf 1187977) (lf 1187977)) (lf 94905178115550791936065562) (lf 9224371956933029675162) (lf 9372063017957162926262)) (node (node (lf 4093878299) (lf 128657491050586) (lf 4093878299) (lf 4093878299)) (lf 9371806279240076607646) (lf 1859747) (lf 70927023841401)) (node (lf 127005875364007) (lf 1044945627757707400) (lf 138004616011947) (lf 3211583)) (node (lf 16040452267) (lf 14027448521) (lf 140203773485263) (lf 3441021)))) (node (node (node (node (lf 172037) (lf 14630469637) (lf 172037) (lf 172037)) (lf 12282405043) (lf 14430134419) (lf 132507191877809)) (node (node (lf 10537312403) (lf 109963242962996) (lf 10537312403) (lf 10537312403)) (lf 68723570810925) (lf 16980353181) (lf 8255266875)) (node (lf 14966579355) (lf 8338874188302428700867) (lf 108203214782563847118798886) (lf 3293453)) (node (lf 102816082665643) (lf 1053962173398212802) (lf 139104396091627) (lf 3359067))) (node (node (node (lf 1646729) (lf 12080701492) (lf 1646729) (lf 1646729)) (lf 103366241173668) (lf 103367511432038939215151174) (lf 2056419)) (node (node (lf 118209782145171) (lf 136351656640566) (lf 118209782145171) (lf 118209782145171)) (lf 139100905971869) (lf 14967038159) (lf 14020102025499227553884)) (node (lf 15235113123) (lf 56630687899719) (lf 66527500755017) (lf 3227941)) (node (lf 7315234859) (lf 15906611405) (lf 1957999) (lf 3441003))) (node (node (node (lf 1302673) (lf 16643981319) (lf 1302673) (lf 1302673)) (lf 105015642742935) (lf 51133398278219) (lf 7986798647)) (node (node (lf 120407194837147) (lf 131954818023496) (lf 120407194837147) (lf 120407194837147)) (lf 17114325179) (lf 1818832) (lf 140204578824415)) (node (lf 56628540203047) (lf 1646665) (lf 1925227) (lf 3473717)) (node (lf 3288719399) (lf 16040714443) (lf 132507192090855) (lf 3252619))) (node (node (node (lf 1543675923) (lf 14630469649) (lf 1543675923) (lf 1543675923)) (lf 103916399648939) (lf 1810525) (lf 13872528070710259417144)) (node (node (lf 10537361557) (lf 139652607492186) (lf 10537361557) (lf 10537361557)) (lf 1556668) (lf 15772442819) (lf 3162371)) (node (lf 11879637129) (lf 50033081294923) (lf 131407411765419) (lf 3162439)) (node (lf 1450033) (lf 132505178579145) (lf 8855513644349823500462) (lf 3359103))))) (node (node (node (node (node (lf 286739) (lf 139269) (lf 286739) (lf 286739)) (lf 1450159) (lf 6107619411) (lf 70926084202577)) (node (node (lf 82814444134824463330082835) (lf 15704662122) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7010609527555859234970) (lf 14832853197) (lf 2040054)) (node (node (lf 14832607389) (lf 139653412798566) (lf 14832607389) (lf 14832607389)) (lf 5570601027) (lf 15906414757) (lf 3293443)) (node (lf 96768164659336) (lf 12175328513094859710530) (lf 9224435015574619766954) (lf 3195211))) (node (node (node (lf 1613957) (lf 16107044869) (lf 1613957) (lf 1613957)) (lf 12282388643) (lf 14832672917) (lf 1085498367650955440)) (node (node (lf 1237015) (lf 131953475846196) (lf 1237015) (lf 1237015)) (lf 16980091067) (lf 69825364451415) (lf 16980598971)) (node (lf 1335331) (lf 13758931139) (lf 131407277777095) (lf 3260687)) (node (lf 102816082649251) (lf 7315529805) (lf 15906726061) (lf 3342687))) (node (node (node (lf 1417373) (lf 13422362631) (lf 1417373) (lf 1417373)) (lf 1499191) (lf 122609976533143) (lf 1728691)) (node (node (lf 1228936) (lf 119859250413626) (lf 1228936) (lf 1228936)) (lf 69823216705591) (lf 122610245099727) (lf 139105000063196)) (node (lf 12148056227) (lf 113812943986883) (lf 1908967) (lf 3195179)) (node (lf 12684992683) (lf 5302214727) (lf 62129856897103) (lf 3375473))) (node (node (node (lf 1433759) (lf 17046757502) (lf 1433759) (lf 1433759)) (lf 1107986125593821334) (lf 104576584816600607743361050) (lf 16712130743)) (node (node (lf 120409073901723) (lf 126458199326806) (lf 120409073901723) (lf 120409073901723)) (lf 17114325151) (lf 6913024035) (lf 140203773386943)) (node (lf 15503515811) (lf 99135754491495030974873608) (lf 59930565173291) (lf 3522871)) (node (lf 7449600047) (lf 1712209) (lf 132507192058063) (lf 3473785)))) (node (node (node (node (lf 1335431) (lf 12214255621) (lf 1335431) (lf 1335431)) (lf 1974449) (lf 6107586579) (lf 111225898279995991998988336)) (node (node (lf 10403111059) (lf 16644186232) (lf 10403111059) (lf 10403111059)) (lf 9224218816401005428890) (lf 14832853149) (lf 8389615723)) (node (node (lf 4228112411) (lf 139653681234026) (lf 4228112411) (lf 4228112411)) (lf 6644392003) (lf 129757540286628) (lf 3514795)) (node (lf 127555161325704) (lf 129207314784459) (lf 62129722712141) (lf 3211601))) (node (node (node (lf 581639) (lf 16912449541) (lf 581639) (lf 581639)) (lf 6863008549520194945170) (lf 120960373522580) (lf 811091)) (node (node (lf 10671546515) (lf 102266795671606) (lf 10671546515) (lf 10671546515)) (lf 139100906021021) (lf 69825364418639) (lf 16846250203)) (node (lf 6644097059) (lf 1646789) (lf 8781695141208057757862) (lf 3277077)) (node (lf 837765199746654370) (lf 14832738507) (lf 16175177933) (lf 3359079))) (node (node (node (lf 253969) (lf 14630469639) (lf 253969) (lf 253969)) (lf 34638307581975) (lf 1108003719927611542) (lf 8121147495)) (node (node (lf 50031738724379) (lf 136351925076026) (lf 50031738724379) (lf 50031738724379)) (lf 69823216672799) (lf 140202699579551) (lf 139104060407996)) (node (lf 12148121765) (lf 127008023060679) (lf 16712081641) (lf 3211569)) (node (lf 15906250925) (lf 100949364644900102929465414) (lf 69826438324327) (lf 3482023))) (node (node (node (lf 139273) (lf 12215001142) (lf 139273) (lf 139273)) (lf 1531963) (lf 120410684874907) (lf 16577781975)) (node (node (lf 981886983952629915) (lf 138552827412566) (lf 981886983952629915) (lf 981886983952629915)) (lf 140200551866527) (lf 1892579) (lf 1148555359906676926)) (node (lf 100617059360931) (lf 114912455614661) (lf 109411845445267746617638954) (lf 3506491)) (node (lf 16040468655) (lf 12396716465226540220432) (lf 140203773485287) (lf 3375485)))) (node (node (node (node (lf 1597603) (lf 13422862408) (lf 1597603) (lf 1597603)) (lf 3557187619) (lf 1728659) (lf 132507192107185)) (node (node (lf 1243008891726479364) (lf 17046839422) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 68723570860085) (lf 2072797) (lf 8523833435)) (node (node (lf 6375858207) (lf 138555109113976) (lf 6375858207) (lf 6375858207)) (lf 13624729795) (lf 61029808365607) (lf 3195149)) (node (lf 58827831861283) (lf 981897982156300482) (lf 68727060930605) (lf 3424599))) (node (node (node (lf 1630343) (lf 139271) (lf 1630343) (lf 1630343)) (lf 11363446580124630417428) (lf 52232775720983) (lf 2023651)) (node (node (lf 14429708439) (lf 126456051843126) (lf 14429708439) (lf 14429708439)) (lf 16980091053) (lf 14967070927) (lf 2072701)) (node (lf 11476983971) (lf 56629748359235) (lf 1908841) (lf 3244315)) (node (lf 3288703019) (lf 15906513101) (lf 16980484301) (lf 3539303))) (node (node (node (lf 647199) (lf 15704580202) (lf 647199) (lf 647199)) (lf 93696104730989123407757334) (lf 1794139) (lf 8523800663)) (node (node (lf 10404224882845128286226) (lf 119860189937736) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12819325111) (lf 14899970256) (lf 115457138711704186634747966)) (node (lf 1368103) (lf 7896134315035445444742) (lf 2040041) (lf 3375413)) (node (lf 8707709976289488486564) (lf 16040730831) (lf 69826438291535) (lf 3473779))) (node (node (node (lf 1450129) (lf 13422960712) (lf 1450129) (lf 1450129)) (lf 94905178124557991190806554) (lf 9224371956933029609626) (lf 2039929)) (node (node (lf 6241361947) (lf 131956025983066) (lf 6241361947) (lf 6241361947)) (lf 12819341489) (lf 15772475619) (lf 70927023841393)) (node (lf 8486322024707295297670) (lf 1044949476249747592) (lf 130307900137643) (lf 3277119)) (node (lf 12819226791) (lf 132505178595529) (lf 140203773485231) (lf 3473789)))) (node (node (node (node (lf 303109) (lf 15435874309) (lf 303109) (lf 303109)) (lf 12550840499) (lf 14698569923) (lf 132507057660081)) (node (node (lf 12147925139) (lf 117659824472116) (lf 12147925139) (lf 12147925139)) (lf 68723570810909) (lf 16980353229) (lf 8255135803)) (node (lf 12819095703) (lf 1613893) (lf 108203214755541699262988326) (lf 3326221)) (node (lf 129204361732267) (lf 1679437) (lf 132507057873101) (lf 3391835))) (node (node (node (lf 237585) (lf 12214255623) (lf 237585) (lf 237585)) (lf 103366241173652) (lf 103367511432038939215151126) (lf 2056403)) (node (node (lf 118209782210711) (lf 138550679928886) (lf 118209782210711) (lf 118209782210711)) (lf 9298010295745849426076) (lf 17114587351) (lf 14020102025499227553852)) (node (lf 8338730055520019054755) (lf 56630687883331) (lf 66528037642313) (lf 3309861)) (node (lf 4094042157) (lf 8707854109071898132676) (lf 62129856929895) (lf 3457387))) (node (node (node (lf 1695889) (lf 16644104312) (lf 1695889) (lf 1695889)) (lf 135802505322663) (lf 51133398278171) (lf 7986667575)) (node (node (lf 102814874558611) (lf 136352864600136) (lf 102814874558611) (lf 102814874558611)) (lf 12819292335) (lf 1802448) (lf 140204578824383)) (node (lf 10846928735012479320070) (lf 48933703852103) (lf 61030211084387) (lf 3359031)) (node (lf 4228259887) (lf 14966972615) (lf 140203907735787) (lf 3375481))) (node (node (node (lf 1812111379) (lf 14630920282) (lf 1812111379) (lf 1812111379)) (lf 103916399583387) (lf 68725718605901) (lf 13872528070710259286072)) (node (node (lf 12684861595) (lf 128658296356966) (lf 12684861595) (lf 12684861595)) (lf 12752224432) (lf 15772442787) (lf 3187075)) (node (lf 15637815463) (lf 58829979623499) (lf 9224444023324234498250) (lf 3211591)) (node (lf 1369121227842879504) (lf 16174948557) (lf 9372026984762365821102) (lf 3383707))))) (node (node (node (node (node (lf 548883) (lf 1187973) (lf 548883) (lf 548883)) (lf 16174686383) (lf 5839151171) (lf 62129722695761)) (node (node (lf 10134659219) (lf 16107044881) (lf 10134659219) (lf 10134659219)) (lf 9224227824150620029098) (lf 14832853149) (lf 2040040)) (node (node (lf 990895282651873428) (lf 131957099724906) (lf 990895282651873428) (lf 990895282651873428)) (lf 6644342851) (lf 129757943185604) (lf 3350935)) (node (lf 127555161342116) (lf 113813212455107) (lf 9224444022773874507946) (lf 3342667))) (node (node (node (lf 73735) (lf 16107217008) (lf 73735) (lf 73735)) (lf 12282388627) (lf 14765670596) (lf 1085497268139327664)) (node (node (lf 47832446984211) (lf 136351522422836) (lf 47832446984211) (lf 47832446984211)) (lf 103916399665325) (lf 52232909938719) (lf 17114816747)) (node (lf 2885984291) (lf 1614019) (lf 131407143297191) (lf 3293455)) (node (lf 129204361715875) (lf 7315628109) (lf 139104127639757) (lf 3514795))) (node (node (node (lf 1679517) (lf 13422878792) (lf 1679517) (lf 1679517)) (lf 34638441930791) (lf 1108007568553951430) (lf 1126035161941164210)) (node (node (lf 1212552) (lf 126456320278586) (lf 1212552) (lf 1212552)) (lf 69823216705583) (lf 122610245099679) (lf 139105000063164)) (node (lf 1351843) (lf 118210990497987) (lf 132506789404873) (lf 3244331)) (node (lf 15906218155) (lf 6375989319) (lf 62129856897071) (lf 3408241))) (node (node (node (lf 1695903) (lf 12080021521) (lf 1695903) (lf 1695903)) (lf 1107989974220062870) (lf 104576584825607806998102042) (lf 17114783975)) (node (node (lf 120409073868947) (lf 128657222615126) (lf 120409073868947) (lf 120409073868947)) (lf 105015911309487) (lf 7181459523) (lf 1148555360443678942)) (node (lf 12282355879) (lf 99135754527523827993837576) (lf 58830516477995) (lf 3359035)) (node (lf 11879702699) (lf 62127843434569) (lf 132507192058031) (lf 3506553)))) (node (node (node (node (lf 1597575) (lf 12214902838) (lf 1597575) (lf 1597575)) (lf 1466419) (lf 1761491) (lf 111225898279995991730552880)) (node (node (lf 12013756563) (lf 16912449553) (lf 12013756563) (lf 12013756563)) (lf 9224227823600260169882) (lf 139103053766861) (lf 8389615707)) (node (node (lf 6375596059) (lf 136355548954736) (lf 6375596059) (lf 6375596059)) (lf 13356277955) (lf 129757942939812) (lf 3383707)) (node (lf 1400875) (lf 129206509461699) (lf 68726792478797) (lf 3342673))) (node (node (node (lf 1122439) (lf 16912523388) (lf 1122439) (lf 1122439)) (lf 1482805) (lf 14765555860) (lf 811059)) (node (node (lf 12282159251) (lf 109963377180726) (lf 12282159251) (lf 12282159251)) (lf 12685058221) (lf 69825364418591) (lf 16846250171)) (node (lf 6644129827) (lf 1679557) (lf 9076843046387410583718) (lf 3211543)) (node (lf 1053937981860438178) (lf 15906480331) (lf 16175177901) (lf 3408231))) (node (node (node (lf 385041) (lf 15435874311) (lf 385041) (lf 385041)) (lf 93696104730989123407855654) (lf 1108007568553853078) (lf 8121147479)) (node (node (lf 50029859659795) (lf 138550948364346) (lf 50029859659795) (lf 50029859659795)) (lf 11732412989545260630046) (lf 9371950412022486253726) (lf 2089087)) (node (lf 1417381) (lf 118211393151171) (lf 16175145161) (lf 3244337)) (node (lf 12684992677) (lf 14027448523) (lf 61030076833839) (lf 3359091))) (node (node (node (lf 401425) (lf 12482723857) (lf 401425) (lf 401425)) (lf 94905178124558541550665770) (lf 9224371956933029675210) (lf 16577781943)) (node (node (lf 1286173) (lf 139652339056726) (lf 1286173) (lf 1286173)) (lf 140200551833775) (lf 1925347) (lf 1148553160883421374)) (node (lf 127005338427555) (lf 128107132035271) (lf 109412288176133265261412394) (lf 3522875)) (node (lf 11745452199) (lf 14027448525) (lf 131407411994831) (lf 3391869)))) (node (node (node (node (lf 873787397950718084) (lf 14362001413) (lf 873787397950718084) (lf 873787397950718084)) (lf 3557187603) (lf 14698602707) (lf 132507192074449)) (node (node (lf 12147925139) (lf 100067638165556) (lf 12147925139) (lf 12147925139)) (lf 68723570860077) (lf 1810589) (lf 8523833403)) (node (node (lf 10671579287) (lf 139654620758136) (lf 10671579287) (lf 10671579287)) (lf 14161600707) (lf 61029808136231) (lf 3244301)) (node (lf 10994520702001000833058) (lf 1053955576194228418) (lf 13429734148749316948012) (lf 3473751))) (node (node (node (lf 1122313) (lf 1187975) (lf 1122313) (lf 1122313)) (lf 11363464594523139899412) (lf 52232641470487) (lf 2023635)) (node (node (lf 14429905047) (lf 128655075131446) (lf 14429905047) (lf 14429905047)) (lf 16980091037) (lf 17114587355) (lf 70926889492573)) (node (lf 12013854883) (lf 47834058006599) (lf 66528037642343) (lf 3277083)) (node (lf 3020251173) (lf 14832738501) (lf 16980484269) (lf 3359083))) (node (node (node (lf 647215) (lf 16107044871) (lf 647215) (lf 647215)) (lf 93696104730988573316399126) (lf 52233044189259) (lf 8523800631)) (node (node (lf 10404368998033204142098) (lf 126457259802696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819325103) (lf 1818844) (lf 115457138711704186634616894)) (node (lf 56628003266595) (lf 8486430125394151096454) (lf 1908937) (lf 3391797)) (node (lf 1433647) (lf 13893198023) (lf 69826438291503) (lf 3506547))) (node (node (node (lf 1712273) (lf 14362001425) (lf 1712273) (lf 1712273)) (lf 105016045559979) (lf 9224362949183415074970) (lf 70926621024313)) (node (node (lf 6241361941) (lf 136354072559706) (lf 6241361941) (lf 6241361941)) (lf 12752224432) (lf 15504007363) (lf 70927023808625)) (node (lf 11879637157) (lf 1044949476249731208) (lf 131407411962027) (lf 3350935)) (node (lf 16040452263) (lf 16174948559) (lf 140203773452495) (lf 3506557)))) (node (node (node (node (lf 1122437) (lf 15436128358) (lf 1122437) (lf 1122437)) (lf 12148170915) (lf 14698569875) (lf 1085498367919587536)) (node (node (lf 1286293) (lf 119858847760436) (lf 1286293) (lf 1286293)) (lf 12685107381) (lf 16980353181) (lf 17114833147)) (node (lf 14966579351) (lf 13490495683) (lf 108203214782563847118569510) (lf 3162383)) (node (lf 102815948431523) (lf 6241755211) (lf 132507057873069) (lf 3490139))) (node (node (node (lf 368657) (lf 12214919222) (lf 368657) (lf 368657)) (lf 99517749035156) (lf 103367511405016791359471638) (lf 2056371)) (node (node (lf 7896026205551422750854) (lf 139650191573046) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1564735) (lf 14967038111) (lf 14020102025499227422780)) (node (lf 1351717) (lf 56630687948871) (lf 16175145191) (lf 3227943)) (node (lf 7315267629) (lf 1695823) (lf 69826572574827) (lf 3178861))) (node (node (node (lf 1302663) (lf 16912449543) (lf 1302663) (lf 1302663)) (lf 855784546461073558) (lf 104576584825608357357961290) (lf 17114800375)) (node (node (lf 120409073885339) (lf 138551887888456) (lf 120409073885339) (lf 120409073885339)) (lf 12819292319) (lf 1859683) (lf 140204578693311)) (node (lf 10847144907794593103878) (lf 57729796874311) (lf 61030211084363) (lf 3408183)) (node (lf 4228243499) (lf 16040714439) (lf 132507192090831) (lf 3408249))) (node (node (node (lf 3422724115) (lf 15435874321) (lf 3422724115) (lf 3422724115)) (lf 105015911276715) (lf 68725718605853) (lf 13872496543862660726840)) (node (node (lf 14832345243) (lf 131956831289446) (lf 14832345243) (lf 14832345243)) (lf 1556656) (lf 15638225093) (lf 3195139)) (node (lf 11879620745) (lf 58829979639883) (lf 9224444023324234498218) (lf 3457353)) (node (lf 1369155862660481040) (lf 16174948553) (lf 9372026984762097385646) (lf 3408255))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080021509) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1450157) (lf 5839151123) (lf 111225898279995991999184976)) (node (node (lf 10403094675) (lf 16107315312) (lf 10403094675) (lf 10403094675)) (lf 9224227824150620029082) (lf 14832853197) (lf 2056315)) (node (node (lf 1302559) (lf 136355146301546) (lf 1302559) (lf 1302559)) (lf 5033746499) (lf 129757943185572) (lf 3416479)) (node (lf 127554490237064) (lf 129206509478091) (lf 1941613) (lf 3490127))) (node (node (node (lf 188423) (lf 16643981317) (lf 188423) (lf 188423)) (lf 12550824099) (lf 14765670548) (lf 1007715)) (node (node (lf 47832447049751) (lf 138550545711156) (lf 47832447049751) (lf 47832447049751)) (lf 103916399665309) (lf 69825364451407) (lf 17114816731)) (node (lf 6644080675) (lf 13758963909) (lf 9076870068535266394310) (lf 3326223)) (node (lf 129205167055019) (lf 14027432139) (lf 139104127639725) (lf 3228003))) (node (node (node (lf 1679533) (lf 14362001415) (lf 1679533) (lf 1679533)) (lf 34638441930775) (lf 999917328870719638) (lf 2023543)) (node (node (lf 1269787) (lf 128655343566906) (lf 1269787) (lf 1269787)) (lf 69823216705567) (lf 140202699612319) (lf 139104999932092)) (node (lf 11611185315) (lf 127007083520195) (lf 16175145191) (lf 3309867)) (node (lf 11879686309) (lf 7449731143) (lf 69826572574799) (lf 3441009))) (node (node (node (lf 1695919) (lf 12080783412) (lf 1695919) (lf 1695919)) (lf 9076653868811560468630) (lf 121510733373595) (lf 17114783959)) (node (node (lf 837756402579759250) (lf 131955757547606) (lf 837756402579759250) (lf 837756402579759250)) (lf 140200551866551) (lf 7181459491) (lf 1148555360443678910)) (node (lf 15503581351) (lf 99135754527527676485877768) (lf 109412288176133265261609034) (lf 3391803)) (node (lf 11879702695) (lf 62127843418185) (lf 140203907735759) (lf 3187075)))) (node (node (node (node (lf 1335443) (lf 12482723845) (lf 1335443) (lf 1335443)) (lf 3691421747) (lf 1794259) (lf 111225898279994892218925104)) (node (node (lf 7748434236364146507923) (lf 16912621692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1548349) (lf 139103053766813) (lf 8389615675)) (node (node (lf 4228112407) (lf 138554572243056) (lf 4228112407) (lf 4228112407)) (lf 13624713411) (lf 1892455) (lf 3178761)) (node (lf 58827831877675) (lf 129207314800843) (lf 68726792478765) (lf 3359063))) (node (node (node (lf 1237127) (lf 17046683653) (lf 1237127) (lf 1237127)) (lf 11363464596172608782372) (lf 1761367) (lf 13651140118577370775602)) (node (node (lf 14429642899) (lf 117659958689846) (lf 14429642899) (lf 14429642899)) (lf 12685058205) (lf 12913148743045081579550) (lf 16846119099)) (node (lf 11208532131) (lf 1630279) (lf 9076870068535266164902) (lf 3162395)) (node (lf 1053944579064430763) (lf 14027432133) (lf 139104396091597) (lf 3424615))) (node (node (node (lf 647185) (lf 15436144742) (lf 647185) (lf 647185)) (lf 93696104730989123407855638) (lf 9076798001593970114710) (lf 8121147447)) (node (node (lf 50031738740763) (lf 139650460008506) (lf 50031738740763) (lf 50031738740763)) (lf 11732696719070832541726) (lf 14967087313) (lf 69826438225983)) (node (lf 1482917) (lf 127008023044291) (lf 1974505) (lf 3309873)) (node (lf 15906218149) (lf 14027448519) (lf 69826438324303) (lf 3391859))) (node (node (node (lf 663569) (lf 12483436602) (lf 663569) (lf 663569)) (lf 94905178124558541550665754) (lf 8191345281055680184474) (lf 16577650871)) (node (node (lf 1946378261) (lf 126458467762266) (lf 1946378261) (lf 1946378261)) (lf 140200551833759) (lf 1859779) (lf 9408965512754617893054)) (node (lf 127005875298467) (lf 936859236700815496) (lf 138004750246123) (lf 3162431)) (node (lf 12819226795) (lf 132505178595533) (lf 131407411994799) (lf 3416479)))) (node (node (node (node (lf 73733) (lf 14362386518) (lf 73733) (lf 73733)) (lf 3959873587) (lf 14430134467) (lf 132507192074417)) (node (node (lf 1220755) (lf 102266661453876) (lf 1220755) (lf 1220755)) (lf 68723570860061) (lf 16980353229) (lf 8255266907)) (node (node (lf 12819095707) (lf 139654889193596) (lf 12819095707) (lf 12819095707)) (lf 15235342531) (lf 108203214782563847118798918) (lf 3260685)) (node (lf 10994736874783114616866) (lf 1053962173398221003) (lf 16175177963) (lf 3490135))) (node (node (node (lf 1188959098322862084) (lf 12080021511) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 11363464596172608667668) (lf 52232641372183) (lf 2023603)) (node (node (lf 118208171532435) (lf 131953610063926) (lf 118208171532435) (lf 118208171532435)) (lf 139100905971885) (lf 14967070879) (lf 68726792364093)) (node (lf 12013887651) (lf 56630151028807) (lf 62129454243913) (lf 3178789)) (node (lf 4094009387) (lf 15906480325) (lf 9298240007368015970476) (lf 3391851))) (node (node (node (lf 9961593105864873607174) (lf 16107233392) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 105015642841239) (lf 52233044189211) (lf 7986798679)) (node (node (lf 102815008792731) (lf 128656283091016) (lf 102815008792731) (lf 102815008792731)) (lf 12819325087) (lf 14899970256) (lf 115457101795695841518534718)) (node (lf 56628540137507) (lf 8486466157489704943750) (lf 16175145161) (lf 3424565)) (node (lf 3288719403) (lf 14966972619) (lf 110620845065368920025317422) (lf 3539315))) (node (node (node (lf 1204243) (lf 14362484822) (lf 1204243) (lf 1204243)) (lf 105016045559963) (lf 9224371956382669815962) (lf 13872528070710259417176)) (node (node (lf 6241624093) (lf 138553095848026) (lf 6241624093) (lf 6241624093)) (lf 12752224432) (lf 15504007331) (lf 70926889590897)) (node (lf 11208532105) (lf 1663051) (lf 138004750229707) (lf 3547567)) (node (lf 16040583343) (lf 14027432137) (lf 140203773452463) (lf 3539325)))) (node (node (node (node (lf 1220741) (lf 15704342533) (lf 1220741) (lf 1220741)) (lf 12148170899) (lf 14832787653) (lf 1085498367919587504)) (node (node (lf 1482901) (lf 126455917625396) (lf 1482901) (lf 1482901)) (lf 12685107373) (lf 1826911) (lf 16980599019)) (node (lf 14966841503) (lf 13490495683) (lf 108203214782563297027211302) (lf 3211535)) (node (lf 129204227498147) (lf 5436448837) (lf 16980484331) (lf 3277149))) (node (node (node (lf 630801) (lf 12482723847) (lf 630801) (lf 630801)) (lf 846776247694688404) (lf 103367511432038939215052822) (lf 1859795)) (node (node (lf 10134659209) (lf 109963645616186) (lf 10134659209) (lf 10134659209)) (lf 34638576148527) (lf 17114587343) (lf 14020088513050138345532)) (node (lf 1315075282931302404) (lf 98530627489893313900199942) (lf 16712016103) (lf 3309863)) (node (lf 7315234853) (lf 6376005711) (lf 62129856929871) (lf 3285391))) (node (node (node (lf 1433735) (lf 16912539772) (lf 1433735) (lf 1433735)) (lf 1107989974220161190) (lf 104576584825608357357961242) (lf 16712130791)) (node (node (lf 102815008776339) (lf 139651399532616) (lf 102815008776339) (lf 102815008776339)) (lf 17114325175) (lf 7181492323) (lf 140204310388927)) (node (lf 11745419427) (lf 57730333810761) (lf 61030211084331) (lf 3424567)) (node (lf 4228243495) (lf 16040845519) (lf 132507192090799) (lf 3424633))) (node (node (node (lf 1812127763) (lf 15436226662) (lf 1812127763) (lf 1812127763)) (lf 105015911276699) (lf 1567303803656044572) (lf 13872528070709319761976)) (node (node (lf 12684861589) (lf 136354877866086) (lf 12684861589) (lf 12684861589)) (lf 1540272) (lf 15906709701) (lf 3219847)) (node (lf 15637815461) (lf 58829979607107) (lf 8781713157805590528170) (lf 3490121)) (node (lf 11879702701) (lf 8855378520966094717072) (lf 9372022478413690945710) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p2358505 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c1e335870691271ec43ca488f92fa1b42445ca230da1221e0b1852891070af412f487f89da1ab4322487b8d3a1b9243bc60d0f931f2c3e448738cce1112437c40d088920d6275814f0a861422402c6670dc91fe62e0833913a61b42125c24b0a391c8639080568f6b0ce421e46ed8a761a044c886768dd71bac31886ec8ecb14f428247118b721882383c40d125d1a0634585890d7119763da85688a471f744904073864a1414291831880e3199c224405b8c5210ea02cc05900e2016c445407180e601c451f407390ce016423c8493111e197434087dd0e0e1fb4386886f05b201cc240887b05f61a3414786bc8e1b1a3c14986bc8d031a0443b865d00b21c44326807500e2266c33c84510a6621ca384c2e70dcd1976249888f00b21a0443b84790cba222c32686f7110e120443d84030d1a127c03a807305fa0bfc15e86e30dba0b6416f828f0c4221bc4358587042e1afc3f5870d0eca1e643e6826d08ba18bc0c6856506ee13742c288828cbb016402dc65d0d050166340805b00b2120426646818976224c249888f0e121bc4379888b110e198434047098e12222c33086828e1328c44358a330976124c4478893093e11e45208689100a221c206896f0e121c3433587f910fe170436848058d1201d403988050a6628dc33c48058d1201d40398a3a8e131a2403a8073106a20144b7870d0ff21b4436a85b9057a0b0c43782fb051e0a7435e88670fda1fc410787070e121f743ab8965046214cc04886230852221c192893d128125be344807500e601c43ed87eb12ca1ae429985870c4a221c29d887392de21ca522c7f914871fec3e14a4180e209a44338a3f813e031251ec9d90d7928ee31286230b0e16e435c8a3993b21b4251bc7db0fba1c3438387f90fda1b4435c85b90b0e188251ac28f05fd1a062a58680928328642e0888310fe1ab44a04a338976224c32a886b146301c45104a2f8b7628b626f8516945708841424a29857a1b9a513c0b512d115d62ba828c94331a4450c4a25849a1ffc3afc7e10ebd288e3ff87af8fc21eba510c0b50185287e2d48624943b273c3ed4a1b88f2135a50cc5bd0da1285e31c8631142b05bc2984a138b96145a508c6a90dcd283e2e585188dfb1fa437e471f8e3e015a505c20f049d1c46039826914151bee38880408df31bec37c4a0d867210e2505c86b14130b7c17e47818fce1e02503c40f08e1265650389810b5e2652503c6c70d8a12744d64a058d121af43f5870d0ff224c24dac3fb1369260615a898094032804501c4970b661b0a500c99713f927fe24c84d493fb1b0c3628499130127ee37286e905c625524f1c35113c527d603a84d8891b27d42d985b5091927e6275850893ef27d42d885af091b123402482b50d8d27d636186c505661232247c20f042222ac35488bc891b123c24649f385c217a437649f18bce0fcc31149ef85be1a7437449ed897213424f5c31f0a1127a60b0826293cf190c13049e58ffe269c33b477d8f961df24f1c5e30a4d27860b7826293bf054c12649dd839a01224edc6b913b325ec3f549d7904e27562a9868493a725b421c47938fc21e4a4e8c09f0181273e3fd878e939b015c16687230f7e1dca4e5c64d09be14d44e4c3390a2d0f061df83c0938f080c17a49c584360a7411c47a384160bd2393c7a30e0b015c382872693870a4c13749c1861a0d524dfc6510ba61b424dec20f046526ee2d580489373249c35e49b7865614124dac5ab0c4926b62d789ac931319a416f8988924f249c3ab499d85a626724d9c1690a5126c62fa86e4931b006c00c898c935f07cc03443c187821b423aac7ef0ea926b62d8804893570cac28449a98b96147a4d3c7090fbd1cbe3f3872e934b1b541e486d28e631fa439849a388720f1c36849a18b8e1b424cfc20b05f9267611082609337193433d4999884a18ec36149978b6a01224c3c667130d265624d86c293271af44c8c7dd131f1fbc3f6498d842208ca4c5c49f0891262610c8260930f103425d8448930b082c17f49838b7214a24c0c2b3009125fe369897d8fb625ee3fd87f892f3258c3ed49778c1a25d63ef87e10f8d25ce3be87cb0fc51cf63ec873c92e31c343b2496f86560dd229fc53f0d011dfe3f283650e171c2c3bf496d8f261f843ff496b8cae100c250833d087125a6206844a92a325443aa496784220a4c11749658de219e24b1c7fb0f55258608183b50091254e156804883af0eac4a9419583ae06524afc5090a0e0edc2d6804892ab0f744aa495d8bee0f74034495b835216124acc6f112af192436947b58fd61fec3da495583ee01a24a9c3ad0d8525463f787dc929f029c052894c8f631f2c3d8494d82ae0564495c92b000d252e1178949827a142a4a3c287023e11c24a2c0e508e1250e14386370dcd25062798644891b1234024493f8556169249ec2270452005249dc57d0b0a07441d680488e3f1c7c389c0410dff1bfc38949398b76146237cc6f9000d24de00380410df21f9c388475b8ff61d6a2d2c5a70b4a012249ac5350ced24ce3208637123d24c632a82c30da524be1a58444925b195c28b492b80ae1bf43f4871e92531c7c02b49278e121fc2188c311061e15ea492c1630a59248e05a844a924314d43258678923f05a42964143828608f248ec09f0851246e44f8535114524664568451115d) (q (ReplayFast.packedGroup 6 0x28c4c54add844608943df4adb82de0d4456b4305860a1e6a56cc4fb033e298256bc00d001200c256ac07b01a91226275859709112b4e27685a30a1528ce27584898a7a141a132c6a109121b1c36181d1081e28cc132859f0b66012407d80ff08ea10ac568c3d707292b3e271892a959b16f41f44acb8b820fa2564c0b501812b1e2058700924719bc4914ac590fa213438f492f881a24ba561c4e5158310243cd488f911e19e255fc019003608ca4b6c96d0da12af6161824e95770f741a94ab988220c9418c4ab5858e0b1438f49fd8cc61a0a2d2c0d1126d126e34f8ab5093a126c2d289fc955f2abc0694ab78d2a1a6c47c4ab58d3e1b0c36382b50b492ace3cd87fc956323942f588e2955f1cc44944aad880610ea555c6950d26230a554c21704992a9e26484cb00192a961e883db06e5295e0d4893a94ab0284157823a941f19dc324864f117927de08c80e8935326ec0248863865a142a42fc1f103ea04ea42dc16d0a61215e2cd857a90a7019c1eb884f8b0a1f9c0d548498d1e1a2c463484594b219da420c033005e112a41ec3db06ad20e6346868b11e120c626f8651141d20b641288b7143222d2414c5bb0acd209632a82c30da9207627d821d0c89205e3478689119d204e193836e902313d4293480d885204042124809817209823fdc68d0d1e230a3f7c22b005e00c412e47e9806600c429847e78af607142c247e1862213b419683930af51f663258a548ddb1bdc37647d78d4227da3eac6511351005641280148fa7205c3e947d1901a1f423e7c82d0f9d1f3641487cc8f7f20c43df47a990421ea23d3c8130f4d1e9640487a48f4320743d0477590221dd2034c66d14ad00b600e802c802f01ac0128016801b0034034400b801601a2004c00900d1005642b80148fa7212400a47d1907a00523e7c85f00291f3642d80148f7f218c00a47a990a600523d3c84500291e9641c80148f43213c00a47759082005202fc05f0029017602e8014806700cc00a403180620052016c02d002901860308014805f00bc00a40418eea01023a8c7750ea1015e3d08056800f1e8400347178f7e1c5a381c7bf0e051c6e3ec871a8e031f6438047398fb21ce23c1c7e90f051d0e3f487428edf1f9c3b747418fce1d02394c7e10e511e6e3f787ce8f331fbc3cd47678fde1d9a392c7fb0e491dde3fd87988edb1ddc3b643cb8f4a0f2a041c7a501051e763d2879c8f2f1e943cb462f8fae18ba3c3c7d50c5d1ca63e8862e8e4b1f3431747238fa618ba274c7a909d11c6e3d384e887971e1c1e540838e52020a02bc72500ad1c5e391805680831c6c02047158e2a0102381c7170081001e38180068e031c04003495b89f61ab44ad405b8ca6016a49dc6ad127529562288a548fbf195c3ef407389ea01ca4a7c027129d2536014894c93f700cc4fd4a538caa294a549c4ed152529463248a50939716ec4e549a989be26a24b2c64912c9250e354894294bf1a743634a578446295a524c66d154925763368a5e926300cc4ae40a9804e02a20fec06d03f9024e00c809287d31a5449841fb80da07ea09fc01b027d0576014815c82b700a40ad433f80560cfa1a0c02b068100de03783e8802f005c01b43eb80de0faa4acc68912b1270601989c093df19a44f7435780660d5a1a9c03306a50d56019835487ff01d41ff4195836606524aac03312a902f601780bc82e700c40b9439587520e52523ca49148d2a961108a5e954700e40614aa1871e11b254fc3510a612a761ef83d10c452a6e30f83d30c4929de3518a768f970e3c27985ed0af51eee3e587ba8fdb1fb433d4a99893e134a54bc0390189278e33589e28eaf1f843ab47b78fde1eda54ac66514212a4e2d0857b075214123f6c7ed0fb92a4608c82868b3b0fec26b459b8b3616740244a8f83420a1238ec71d00ad2a3633384bb0dd128b619c8a2c95170a6c35e41e183c607841264a8981ea08c238cc0410f421c62543c4a3150b100c21c4a838d162a062c486ba94cb29943034a7f943227643404a7d8d121aea37ec6fd000d1bfe0fd80410dfe1d2a53dc1db03b2093253cc1a7050929de15186c4826b04d40998284948b29143044a7580720dd23f6c7ef0fda1aea0e0c1c1050929ce2dc86ee80b7016c33b4a718cb2055c271851894df0fdc2694a6d8c7618c42244a6b8b961b42534c1a90509111e31a8446938b053c4e24a4392f219da3efc7df0a2d1eae52187aa8fbf18ac21e478f87fa188a02dc7db0ff61e3c3ef87e10ffe016c3684a678c12299635d8a63931e1f1249dc28d050a03ec49d49bb8b5a26ea3bcc7e70ef12986355857c94bf05a412f4a5d842e0b0c1374a5b94b6195432d88ec94b722bc32988bc94b3193432788ae94af05bc1334265881e12243638a0708da074407d81d700910976132863704b926ce33689b294ab14e419c8677143a10fa529c2cb095a1b52528c6f50cf1293e4a8822e949b125c24c804894970b74058826094931a9c35788ce948f23e435488c28f9f1f3c3174a41828a141a4d7c031135d0ba62f482e90dcd28fe108820f115528ee2068426946f046c227471d8fce1c721cac30f072928ce00f8023085528c6108822e93a71a2435c499b8bd61b924c8c09f0475026e04d823a8ec71ddc3b1496f8d221b4a046c08d01cd250610c8644927b19bc497c0b50891) (ReplayFast.packedGroup 6 0x343d047e980b20024006800b0fd130460b488fe935f01644d74ad780162b5a5bcc2a316f12aa61618aa8981f089c3224c0d92ea19fa5f9cbc517e5302e334822105ce097a604c09f0479301e14986ba980b199435486449307054c4c14c038626213a600c1a90af92ffe0b0825e97fb0b643734bfb841e09425fcc2df04bd2fde51e86d297eb0c4c1aa45998b321b0a5f9c5c90c192fc620184a314192fbe23e847b0e251f7e19c87de97db17f45304beb8daa043c21d4be98cd20b7c3744be78b920b244ac49a3939e25ec4d14be58baa25625f1c3bf0792181a5f0c6490dea14ec33b491f8a86247a18bc31706a9290e18b83569397192c2288a4313952f7e072828a96ff039423a4ab388062acc5c64629939e25ec5bf85c70c521b425eec41115cd2f6e04b842697b303140618085017914be319852e97af027c2134bd58b420c8c2bd83dd06312f4e105861e97a31bd43684bcf8ca225ba5e4c6ad0352160a153c23d047203fc5e442a5854a0a9c0244bcd843a13c45e5c23d0472141c28480ff076e2f260e88048978f18cc2be4bc583b620825e1c6b90d7a164414b86fa9617258c4e78b0a97830a3407d89f6977f0ee40818048958f10245634bbd977a1a8c24c8a4d135a0aa43624aaf88ca117408580f3155d2ef635186c70d860aac4d64bbb87fa13425dcc1670a512ede1498299059a1dbc37d4bb58d3a17dc17086e690d721ac0058009001a1f425d9c20b0c492ec62408a3a96af0ff426d4b53881e2d5c503495386ea2d4c1b8401d803a254a5a8c01d16a12c6600e8b189673007459c449b803a126a5aac01d16a92d1600e8b4493bb00744ee4961803a258256dc01d15b52b5e00e8ad6935300744d44a57803a295a02fc01d00bd215e00e885680bb007402e402f803a00ba3f7c01d0fdd018600e8060806300740184841803a2102019c01d00651fa600e87e8937700744dd4a4d803a293249dc01d1275166e00e859a935b00744d64995803a2652500c01d1401260600e89808faf00743eb495f803a257a024c01d009124fe00e893e975f1a4c25186d0975b0ea41c94ba7803a2e9a5d5c79b0fba19f25d4c69d0d460bc2527c2690c9e083c5278678967b0efc59e4ba78b7217043f487a0974b19ac2984ba3825205725d0c43d078a10ea5cfc2d314912e7616f8a8c924f249c4b34b5b8d5a13cc2f78b5a973704540744b99894628625cbc61109ad2e562a389b2972702ec1334b91895626fa5c7c403094610ea387c3f50c39005e3878016971b1a4c25186d4971711b41ef857a971302d44ce47ab8f5618325c3c66905be28425c2c68b16212e0e2a3852897031ce409f4b7f89560cd421c4b7d8b7a25ba5bdc6d5134a12ba5bcc6a30d8d2dde58286ba96eb173c38e41118caa0b2c12781110da92dce03d80d296130a645844b718c6a18ec3724b6f898e11b25b6c4c10dd12dae37b867916d31c943ed4b6785b20a8c1424b658c0e19dc1ad851696c70a741424b61896a1ba25afc16505b609725aec2c903c2255a5adc1a70af927ee31e86370c8612ec4fd401f8d121704533401d803e00740624b59867224b626f892c96af0f5c23a4a0d8cae2832496c5bb12592d562d185a10091224e32b843d1126146a5a9c315079e0d5a5a8c2b7057201224eec6c50d86141c08189dc969f03f41454b4d850e070c1464b4b8c0e25d433c4b49829e141a5a3c6a905ce0a125a2c14f0b46168411c823d01fe012259fc02b0e262cfa4fdc9fb08892d0e2fa86ee968313d427b87a8967f0f1459ec1131251101612781df04a10cc620283310879258621389610851254e52a89529677155401c83709273137c49c484f8c7a19044274b39801600340174b37894e26fa59ac47909b52cce2ec852893db0fd44f64765865a1d92598c06f00d60da44384b2f87f6136a4a8c95104612cb609281b5032d2c8659082349657049c09f4b2981e611fa593c47909a92c9623d847d15692c8e3b687f69643034406580928e4f103c2408426895f1c9c2574b1f86260f541a94b1d89321b1a58dc4d509b60f441ff465f8da228642e088fa8a7f197c29f4b19897a12e456b49f580de01b430649978d2a0b14410c5c90da5126e2d98996891b0f8c26b407589261352010c02111e22084246402380b2008624d84ed0b3e0084011850a80b327d403a805909b52c5e2498a3a962b0cb41ff4b138056009c21e448d8d421232588c4df0f352c3e306828f03f20bd2586c481081e2ba2585c5170c5610e214ac2951613164c35d4af58a822bd2583c40d08492bbe03c80a8878f1a7c1e3412d825a2bba493c9270e192c16493823096070cac2144b018f2611021a0c30b07050c26184834095f32be42364aff8b2e141257ec41d044a1912513c66f144d162e1f3858b0c0d2bee11184fb0c892be608c8474852308441484af78cd611224f3c66f016a279c49e43c78b3e1b22148c29115110f061e083c706cd2af610b8abc90cf219c004800d00161e9222bc7dd0fb61d9c4bd826f08ae1b5257ac4eb136d1e7e05a866f04c10426084807f01a911fe23f87030f3d2bce00587cc95e3172c47f4aef8ac6065a576c32b0a1924be337892e95d7103c2134ae986561092573c32508492b963d88722934712ac4d14ae39146170444f4ae1914216f44514adf8eba1ff412786d51317))) (q (q (ReplayFast.packedGroup 6 0x103420984110fa6103c321863b0c6a2d9c5398c8100920b6414282870346035c00585e7097e1bba5a1cb8311c5028632180a1047d29ce16c828f081a2ac45b381b90fc61ec43ee898f082610443e9840f11c2190c31d86350c7e29cc155810301f623ac146868d0d7604c42c385071422185426d4a738fa626ec0248b43028e070c4728507146604ec146853311c6054c4fb864b09be29cc28c4b67881a104c20887d3081e190c31d86350c7e011402387651352238c09e812f026205246218c7f11360a3c52788af05ce099c5cd828c956310340dc87dd131e104c20887d3081e2384321863b0c6a18fc6258b6711d61a340a28ab10b0e1aec1478c7d0a12320464180450b4231fc0d182d9050e03a44fb80650dde150c2fc4c838b6e06a416c82849903010c0ce8c7f850a0a2c17580e898fb103420984110fa6190c31d832d05b20a140d4819d0b6d2ac62078413081a10443e981b90fba312c5b388eb028a238431f850b065a2ac25a1c1a90afa2d1c2f883929563239c4c786430c7618d420082d91562238c32589c511362d0c63bc2a1053e01225a1c285026a06a412f88e5115e083c5c24ab185b21a34321863b0c6a18fc2878ab115020a3c1428b4303461ba4548800a956323945588c0096cf312c3218c7716cd31ee15582a9009131de206841308221f4c31d8131033a293463d49ab881a18fc4d54c4b881a239c0dc87db12f61f743db898f082610443e9840f11c223b434986491896239450c85bd12de31dc0c68131033a31fc63e88ea935714cc29d89aa98ff1a042c484550ad931f662d863b18f7218c15586c698f30dec38f48638c7e012424d886298ef0af4206840f11c21a4c321863b050a0a3414780fb150228044754c4b881a23b4324840f11c21a4c47381b90fb625ec20984110fa6190c31d86350c7e06a463b82bd0da616e42e0895b0afa238c2d08c4b02c614c263bc7d303520a14146893b051e03ec0748b5500ca018c08a8b470bfa2eb4034850b0a0a22bc09e81490a66293c44d4bc18c7626520dcc1b90a66103462188e30c7e18d4639852d082214a41ee835308262f043e94c75828a1422639c40d1886238c209841102c61f4a4d5c9ab11a1310e299840d082610443e9863f0a7223445e0c145135506e6639840d082610443e9840f0c8618ec31a86790c92192c52c88ed11c60b9c034816f03722f040588b38978318ec31a863f0bea1bbc1ed853083730b9c0d18c43178206e25a1c63b0c6a12fc5a14c73881a31cc4578269138a226a639c40d082610443e986430c6a0584169825e98e3103431d86f10dea23ac4ca88e6977f0ce425188d280b301645df42a780b20a9a5dec05917792f3602c8bcc803b016400e4b5180b22d4258cc0591631126e02c849a804301640104b5580b22d524fdc05913f52d1602c8b4493bb01644ee496180b2258256dc05915b526a602c89a894af016452b485780b2215a005c0590015002602c8008801b01640064aa780b22a9a4ddc0591375293602c8a4c9277016449d426580b209922cdc0590b3526b602c89ac932b01644ca4a0180b228024c0c05913011f5e02c87d692630164498495f80b2257a4aac05912a9012602c8048927f016449f45458a8a178c1a4852a89170164245848700911ed622887b498df2da44904c6d8d3a1a8447c4c6b839e08fa579c059001a2bca50bc3db07be285a634c6ab0af5319e02c8c67099613240044c6780b2132c264800b154e1f32632c059149a16da5e5c059029e2f2a631c62d04a1318631986351899317e26a84d907620ffa152c0590549305e02c866d04c614b460b852898bb298c30349358c9624d2548c11f1521316e02c8491092a012262ccc57122e1a3447c4c578d121a4c47b4c55921e1a244884c538b0615ec0f881aa98a301640058009001a1dd2627c6330dbe15ea626c05906562ba42828509101a0ee40e7804898970f541898392871b004c1c681ac989302e41334c47828a217a622c229044e1e92621c5f70ddd309608a8c24988316244504c3f8a8214a261ec1a10af930ee2e588a0980f155c6034b73914a226c228889900722f62086c46308ba04345b94c39897e179c3724c378aae1892433c2e305c2219a61ac20905fd30ce08f84d6816f02dc02e4c318ffa0fa2617c2c3042e0952055c0ab00b928e634489d30caa28e2616c16504bd30ae0b1818698531e6c3fe86d6984f225c10b8894984b022c0734c2380b21ba460b86e4967301640048b38984302cc2244c1f85da306a60ec4c90be21b9260dc5f30dcd306602c800b001a00243e74c178236255260ac0390315301e01c818897ab07d45094ad781761122509c05915ad0e1627c838490131944509452f844a2022295c52f0a552ede14d8bb688af1a5422b401f8de6007a416c69510592c2e32b8b0a870b0e145ea49a38ca6268a4e5c53913952b1640d8ac497a319245e847658b561d9214ac68f05292b0e34b8ac290a70f7c4294a1389be284a039c41100e52f3e3478c0696b314dc5ac4bc98b962f3a5b3c6a916cd2e363298b8c971f194c5c74b3d80de2cf259bc693166d216e27b885a904b1a5441248098cde202252ec69514b90ba635482e8968f13ec5e447cb8d561f2a0dcc221168d04b60dc812c957313bc55c4bf587aa2fd25a0c4f31681304e02c800b0012) (ReplayFast.packedGroup 6 0x1f4e006800900161f4a639c80516e218e422783510fd12b6e0b88adb089d31c60248c6f865a1092621c04517df0ffc2694bc389ee13d40174bc1879e0d4a5bccc5b084d2dd60b882ed04bd2db62fa85f716712d9e5538417089d2d4610f821d0f7d04e634f85810af604e40d54b438ba22dd2226c1690cda098a223c44708992cd615782ad00912aee04e80489357103c4d4ca0708da03741c5804891171a7454645138c96193c45944578d321a5c461442182c200c21f7c2ef0162048215cc5cb111620c20dcc6c70d8616bc5a841318a522aec296401d881a103c470813111820ae447581b911da192463883ef003a2de44d488af057a2cd422b89ab1135007620681b911da04c4460841308221f4c289801d05860584457401d881a104c20887d3081e238409888c1057223ac0dc88ed0c9231c41f787db12f6144c097814311ce1a6c32186d508ae127c44d8239047a0074210859c8a270fbc3ed875b12f61f74206814311ce06e44768c710c92103c470813111821a6c3218635080218fc5b385b9166a22bc10b82c3049a1e6c2898b42966b0fbc3ed897b081a050c47381b911da31c4324840f11c204c4460869b082610443e986430c6a097c15e82db05ba1b5459a800a88af1f744c782930422115c3864b6791da255c1f482bd04be22ba1f7c40d0286239c0dc88ed18e2192415c88eb081e238409888c10d36104431a863f07de25942998c4318e6238c294852d0b72178c1a98b670fd625ec368849f07fa13625b3c40d037223b415c88eb07de2594206814311ce310c471863f18e618d429985290bc610442968353037223b463882b911d604c446084130fa62bd419585870a122f3c0a4889a87df10345bc88af13520b6c20984110fa60b7400582bd0286239c0dc88ed18e2192420788e10262230434d83ef0fd625ec36a8b35893e2c961fa84d887df10345bc88af13520b6c20984110fa60b74005814311ce06e44768c71057223ac09888c107de226c386847907ea136a1f7c40d16f222bc4d482db082610443e982dd0016050c47381b911da31c415c88eb081e238409888c10d36190c4c8828f003a1af41f78b349357103420984110fa6190c0978c08935310345bc88af082610443e986430c6a2ffa0a1c40d037223b463882b911d604c4460840f11c221d4423881513561fdc0a18a508fef192434d87dd0fb6263c4bd89970fee26a42e384a717a126a616382950d362c9438e8bc28fef1f6c4bd89970fba263c14a869b0daa2694254871d12522fbc5e14143881a06e44768c710c920ae4475840f11c204c4460869b082610443e98875108e205432186350c7e2de445789a904be0af416e82db00160ef40a1889b052608443fb826d031a051409d47f78d361d9c3b687fd0fee265c36a82950d7a12a423d847d0e3d050e321840d082610440a187d2935310345bc88af082610440b087d28373103415c88eb082610443e986430c6a26a40dc87f1134e2db447389ab16ce2de445782df17fd2d9e33c892114b2238c16f816f04bd26a637b8b66837310344d48b6d11ce2de445782df03712de6206841308221f4c32182691136050e04f814296db1034209841114e61f4a4d4c40d082610443e989a916cf239c539c63b0c6a29cc2f485e700162ac61718b6c9353103420788e10262230434d841308221f4c20089a905c20b7c17188af0016085c53985f50be2238c20f88e4935326ac20682b911d6103c470813111821a6c20984110fa610040dc88af14b2085c5b5863b0c6a29cc37483df0982002c2f989a911ca137c47141b9881a0ae4475840f11c204c4460869b082610443e9864303721aec5e7828f1322226a0dcc58911ca18ec31a8a730dd2307c1ef81b89357103420984110fa605144d541a5834a002a539c63b0c6a2dc4373811f097e0b8400542b9881a104c20887d3028a0ae220fc64b09be31ba15cc63b0572107c2d485b30b6a167c63286c6883f18ec31f86c9083e142a508c5310a5215041a942b9856a0ae24d4c63b0c6a218e2fb86e685730acc43140a181420adc15c88628143190c31d823f0142108424d86c8826304c420689a911ce1bdc475849316f126a62068c7111da104c20887d30c7618d417482d914221ba42f381b98982002a098c40d081e238443a8847102a18ec31f81b90fba1f6c4c7897b156229cc47686930c922d9c1478131057a09d436989a50daa2f042dc84a911d61aec35e8587074a11f42be88e50b1e174438f413183721f743ed897b081a2ac453988ed0c922d9c147840f11c21a4c4c7841308221f4c321863b0c7e26a415580fb11d60a3435d81310b0e27de2a78506935306e43ee87db12f610345588a7311da19245b3828f081e2384349898f082610443e986430c7626a41468bc113ee23ac625cb270d7926a631f89a896cf1034476841308221f4c20786430c7618d431f8b6718960a144d4c131033a26a2625c8e10d260af436985b918960a2c08b80e896cf103420788e111da1a4c20984110fa6190c31d86350c7e010c5b382bd0da61b542dc849f18b6312c145811717360b540054c4b835204cc4728bc916852d9e206840f11c21a4c20984110fa6190c31d86350c7e0a141438135034606a407e80d711ca002c5cd83df16cd2e6e1fa84d296cf127c1ed86d10a62172c4714a739562)) (q (ReplayFast.packedGroup 6 0x1fa4357828105461b22140c0f90a021fa461786af050213f415e8533064a103c1958259196e039413f87cf0f521e9c322868b0c8e1b842a987d38f7e018424f87cd0b621b543ff89a70cee114425887d29977288c5e44cb78d5e0b0465d846c985f1abc03381ef03d206bc1ca8b7f08ea017c13b80dd064632fa609c00907ae2dfe357841d16fd1fa63f486a10d851fa61408cc306560cb43f4854b13fa0bc40338bdb87fe136a3f4c40f064a330c14080f90a9e1fa45ed48499196241c489890d185e22923f4cc8506560c94424828109fa0af429982db196e127c3f48c8d0962263465686d509661ffc0048c130fa61ebc00a87a90f4e0ce451747e985b619b425987e8995b242c46f89111206272c4764bdb85e22f6c02f4cab842232aa60cc14316a624522d8c4b30b6200340048cad18311fa62fd87e8990b321448b89130dea243a570cae11151330e14086a7081e32bc12c4cc191962294108826e997f074c024498d922a241c46d88e911fe2f2419c8a2310110a0603283950501203e4c6880e997b172c36b4cbb872a0c3c0304cb9843208f265bc117196b32cc1ca83cd09a532ce2078caf04b530ee61d889e996322f413488a8995f039c21344c3898619bc00680091081045e0328116995b1bc43e64ca1883610740304c2581f6309264ccc990d2a1a444634c99919e1a644854aeb82862bac48a4c8d828623fc3288914990b321448a86f31219039e04380e695d7194c47448499092233434c8908835f106c20e805e81f306bc08b800b01f213c42808aea81f306bc08b800b03de07dc4d784f10a02298407c4c858de2323208bc11f022e281c12d86ab072903e6207800f01f20964073842681f318e407c4c2f8b122f3a5a9c1430caa22e2575c22703e62a860d1813a88e72c742394a15902e1a54466466383ee07bc2be4473985e245a237c6510caa22ca140c11f022e096e237863b08e503e631e813a81cf03e407341af85022bac28084b3081e06bc3558aa0835f103c032806705e213c450a8223001e32145a9864501ce198c3378043035e096a642c40f00ca019c17884f10c62088c0b08c8504c602fc2134c858446058409d8c8503052856111806700ca003c3e5866d02de191409d8a17035e010c073846f07aa0f6450a4aeb8502019400786a716a6039c07c8aea938708444e14845913e226c4508b5911311dfe48688fd11b2239c19c877f1089325e26f851898e7050c63988e8992b1a844c086c899132cd411c4c738286195c47f4c2f8d121a444844af195e2241a12dc6450276096c3384ba7922223f415c8904968323f419c88d8963b1a24345890a85031abc2808b53065a0a0413b80dd0092296610381d293cb279436a4a0182c204ea4f9c1431172196c47449b18cca26c24a6cba70b8216f45a087a0928b19ac225486b8d12182430386bb13a60f9c07b81bb08fd1b6e1d0847e8c9f253412645818caa30ba2bfc5810c7215fa326c045008e0aea2a6c54d136d0b0620e8944857f0afc16089288c932c7450043178c7e13ac225844907b60c5a2d8c00b1911144e1d783b509b50bb610182db05f90ade15b85b10d8909662078b53072a11d20a1c2590c9e1b6c52c8649117a21ac17688b70a2619340a1864713e521ae26484cb10d52e4e320823c96eb13ac0b18c9495b713ac54fc5430a4d27ce439844906a202cc59c496982ce192a36dc6db0c92193c12c88bd0a2617dc52c84bb0dd51b6e324864f04b20b8445e464b89d632822d2c0cb0b490bb6327825914b2191c32488bd0a2617841768c8113e62dc4171886b05df0d4422242ed8c9e096452c8649097622f2133c4cb0992284a12cc64b0c9a0964323896904ce0bbc36d84bf0fa60bb437346db8c8e1b92177c2ef09821bba325c64d04b2099c32589690c8e17d42fb87d305de1b6c374485b89d6150462646db92d2193412c864b0bee17d426087d284cf096432589690c9a191c31e8267097e13045ba87d28a4b0c941a9426784b219344b4863d0c96191c13385f50bee292c3e94267995a1bac4b442598c9625a43238b9d0c7218ec31e885b04ce0bb417786db18e62a7c12c8b9284cf1bac64c82670a4a2b6a42dc6390996132436e86d90fd2132c2648caf02e2216c3208223193614c242dc17104ce325c221885a995f08940048171189132b616f896899570a4c5e78b2304dd329e111805c8c97192c653864d11c625a4654c0b514da111c546880505de2552653c64b0c9a238c25d8968994b02d412e4aa7816a24bc5538ca382ca0972650c5430a51327e2a4834712652e4e5c98c9705da1b6c63e8530993b02c412e4b838bc22e0a64dc34f0065326605d8b6c992f2e4c1338c4916da2f0c64b802e97270bbc5c9491f89d6247a64ac5430a592b7605d82dd04cd25a6324864b12061934476864715ba003c1128c9512d2292c63e49698c92193447680b90c8e25a256ec6490c96240c32688ed0c8e02d44b4834f15ba27843df4c97869e14c264ac22502e20b6c6244c9389720ffa648c2d3050d323e4c086ca991b1bdc4884c8b83d21882644c009001a1efa643c3df023e07dc0054c85840e06ba641c5ef0bda2ce25b3c7390e29149626580bb05de018c034852516ce113c20c805c990317843754c7f8432257263ec34f06a200240194a9f82de13dc00585f5153d) (ReplayFast.packedGroup 6 0x5413c84fd04f60ea463b42798d5e07043658259058226a43e687cf03421bc43f487be84b31abc0e0825916fe2be402f84b50b61096635781c108d20a1c1448229034e15e402e89430b6107061138a68802b1f4c3bf8543081e070404480f90a6613f4280827d0a9e096413d83a918f612d4357827b08d208fc13e849f04f20a340d081a7009203fc00a87ef1825005664687cd0f4a1e8400a87bf0f9e1dd42e0842084f308a413c805f17d9096635783c7103a12d424f86af191a096423482870c6e08a462287cd002a1efc3e787750d91207611381a9026a04ea13dc6af08ea09ec2c1423f844e08fa3f7c11d011d1fa62ed86ef0c6629823e9c77f01121abc20789a90342140452c86af0f530a7c4d447a78bd221123bfc089081e1dfc07c86af0f4e1ea4568847501ba1f4619680488f531abc23684710752037402447a7844e067414f82848eff150c20780890d5e070407c8533196e127c5688b7f15f21f343d2805f0f421ea43ba8143096a1efc2e58691111e1b0c2d84775805e00c4134825d0fa11b264a684208d1728642de8a448a97089c27b854b0d0705b4005465d833a04ea2a8c68b0b12197454042a58f6e15a211fc1a90519070604486af01f2086c2a883b50846122c15281c1047d15462078bd682d7002c0b5854b9542002a210c689111d09fe46a845111c50966634822b999617f20b8c17104bd0226240808883ff170428e4089865a02242a8854b09fa07fc207842701ce18c434141ff881e09f45ed40e7881e30bc12c839500ca039a044c48101121a84364832d130102262a7808881c3127c26a408d94262ce412e4089845602240708421011a2ec425880e7196609641ca83d50c6221ba0cdc5890c1102361958c19190a1404299840f065a150c0cd86df03fe250421380e704b218f46448cb5093e023466287ff04d21ebc13f408d905a023446344218456022407c840f084e039c21082588117022c01744c79882228a115c4b709a9066e642819a83ff232c4d5898c833732b448a40ad99921b42046ca19119102262a7854301c202b4046850109fa14cc195832d081e131c355877f140e12c433886450112103c35584b10ce2191413e87750456002c0cd8049013a07fa3bacc190d5620745a887750f4e017c3e88a1505861f4a3bfc40f195d131e20784c684fb1aac13e46a7813a2de213ec38f171502b6070850109fa03e42a1840f065a09f426380ad0d4e088c0b081a502751a9e017803104b907fe3558ccb08d20414024819b833607fc0e942ad843208e2046c543011906ae0e482ba811b06ac07084fd063614cc195832d166a103c355827d098e0d5415686710c8a0234044c089084d0236355808d140e127c207827d18320a3c6428453045630ec2dc86a7104e222446588db1226245448688b90d1e1b441618a050ffa20044c787670f920a544358cc1074a2ca2353c49f017a309c60c828f190a109c04880ff0576030c0d880350efe283c35387db119a245c3f488ba8eff24645b9826912a11a9e40b8c19190a283c3bf87dd0fc61f6c4c787550f9225ec35d86bd13ea1b441d2882f119e22a4658829108fd0ab625882ac811b03ec04642ad882a11c461284468357150c35580e10a0213f407c82ad0c9a103c13e84c7015a06ac31b82230fdd02b600480ad16bd131e13e86ab096e329c23842ad8d562cd4156821919720ea4617858318a618d4099825e84fb1aac1c784b308d906ae13e81a5038606aa13eca6117aa09f42fe410b84da042c06a41bd8c1a06f430340e1881e03820cbc27104de07740cb417b8d1e3142070c0f919aa131c66b86a70a0213f45b784710752038456c805d0af2336431b813b02f60bf266cccd5098e1a9c07c86e899af131c03286a7072a103c2364cd58d4e12d450380e70e4d250645688b7116622d44e588ae8fdf250411287ee99a703ec17c4cd181fe0bea0d5c05f0355333e10b88b892a3254433c4ccd810a00ba665c57b03e2160a664ccc90b8222dc41288c89993231441288b2998f05040c14cc5942a223a661c15f027532fe45b88a304d208c2653c0630bfa2b6264ac8c90e1a228a4fec225194d052e0a58238884318c431e89fd04be02142104c8b8286223a628c29304e121062258085108130ee27d81a514c12b6606c80e115b20122617c46d185e11d256ccad900b9309e51f8c26985f046407349fd8c6218f413049ab858622e2429c8cd058622ea422c2050c411b7e36f85c10b7a23ea36fc8fd0b96241230bc66b088914860d08582855719ac3228229044e210211fc21b047d0aa645a8589116d0a0644a8c3b07d103e624080f884eb019413a427f908a228a13ec13b00bd09de0fb8c8a84eb019c17840f9857a14cc07c82810d56214c27e85010cc609d4192811706560cb413e8277182601843e787a70f7e1a24661854b17b509de13e840f0d56198c16089ab140e01840d0827704fe29840e9887f0c2e14842fe427d881e1aac15486e30dc2298413e86448553103c35589ab140e068413f8a610dbe21fa13ac3c705520aac13a80490752160a11fc2a5047d214e1968c95064a03e4195811705021aac27e8663185e214c00487a718a20af429987cf0d1e32fc17889fd1987002457981430fa532fe08b8281096a30be20786ab195e281a261c41509851fa64bd88248503)))) (q (q (ReplayFast.packedGroup 6 0xf7c26c402f889202cc0174d0791862f3c44e4d0589da2d22681c1cb03a20bea4cdc665133529d61f88a749a03150c5a44cff890a122c0a6895e99fb19a417386e899f7114433b4cf9806e07ec3a8878c99ef0c4c1a9402f801200ba67acc15025e05ca679c8af04d2226a678c8b704d2228a5d0c7150df61c045d080a5080933be0b4864a97431c7437c80a5174133b63cd87dd0ced33ae4af814d009128462758a1099d3338446a853b11f931ae02c8c6a98eb155463a4c05829a06124bcc979124115b62758c04875b0eb42b64ce783f2066a672c8a111462a0c4534ce385c217cc37544b5896a2dba670c5350a72236266fc4f1028e141a66ec5350a7623522b5cc7d0a4d0eb6313856a872b13ac1ea83950a0a313c1d64cdb8fba19ea66cc29f04020bd266bcc77050933562768c4c9993161c13b427985c209e25dcc5ef177133162f78584947b1a2451e86d099830f6c1ef852690c7218c1464cbb91b216f446b4cb9996a26bc4aa8528911f07dc2fd40338d22159c447896e806300c4019852c805f0034005802e996f14b429381f50bf532d62968bd50a4d0f561ec83d50a4d32ce29483dd0a5932be1e784d89957137c2b447a58d5e29643d2822700bd32a61fa84b30c46082424584d693b31a2436a89d914f9329e31b8633034e24ea5fbc68917ed29161008a44994313b40d08b550b050eb60e78505075a0122379c6f30f431a243d04c918dbe1b4a0e7c509039e141240fc2d90dd11c7e40f885111021c7a62ec3b90b6d00be019802f089d198633080b518ba1e7a607c4f1181d296652c828a817702ec59c4c899376141263dccbb101131a60a6850693d302d44f44c65839a198a62ec9af04c5289651286d2960b2c1435e4c53871e328423a4c5187f21892627c045008616da00ac50b002a141a431cb4d03590cee32b833b10c530ee17586e8912700ac01380291125307636a86d1057a16e44d44c1b8d1e1a5448b4aff89da2bfa559c2e118351c8e103814d18290f263dd8722877f0f241df860a849714e412546298ca618a2262c6931565130e26284c285731a4415c40898722022257cc6a515f1280e3338c1c856f089461d41b9856e29340dc46498c92280c4c0464f8cae093c05380a50c9d2b7e32a8ade95cb195c572424b8cb6092a3fbc6f70fed1fe632987f88c5312ac3144ab38ca62aca5b5c14316d52d2e0a18b4a8843195c21041e585aa07924a8c14312a1310e0808c428573194415c47ed82861fb20aac4e302a928b632b8a2c8cc71ab433140e78846039a0b5c22302d5272632b89c88f6b050c3da46ed82861bb25b9c6ab16e5282e0a18a0a942b194450a408989f20222290c6ad0a4105c6336817082f708440bd49c38d1e270a1f7c4c107dd2e0e3328b828b331a7c2cc43178c660c5a61fc4eb187d312625d8ca897f319a45fc4add8cde2b72623c3b918c931162788c46983b1a9460e4c418d4a313a61dc66f18912af632a8abc8cfb050c33e467b828619ea33cc1430cf119de0a1867684f70b6c13d47a58d5e1e920e0c6ad038108fe356823e923f19b448f438d80ce0e325dac66517691d962758764975b0c3c5d6405983a201620aac5c502aa14622e1c5c3125117362e68159192d01ee03d8196985f08c434c8752985b2f340a7818b030e080c0b94bcd82922f32572cae5139107ce0f98172984b243c2e08916983f317435c4c13838e073417d4bff91921bdc4664bed920a1bdc4844bdf91fa1bdc4804bdb829a074a3bac2e105c61dd25d8c14f1971031e0c680c697170f741ec831900c12e2603280630bf12dfe46288c9117e23044e588c695a7053456940c7818e09ca414c4df10512dce1c787e696df120426a4b61840e0bd25a8c68f19552d162f48a5785c21baa3e9c68f0fa51a6634c8a56965316e43754a0f90fa283c4384af98cd2307a579c0af005d2b660e681c903052b4604e872695430f8c3064a8188f2200426987c907c6181a505c269141529e60d4813a94d725f45e8465d844e1972534c2270515298608f82fa94b307bc1434a5784221c92522cc77129128563488a6a9427088c5ff4a0f80de01ac43a833906cd05060a0819f03a5281e1c58b46935716e44ac49a989f6089c52b498d85aa0b5c3ba494d8cde2e224a4c2d505f5250e0d08048928300ac014851a911f1eec400486b829e13b45a2850a90c7138428b484597c60f143e387af101120b64be8956903b1d544c78bcf12ce161c4a4424b88a20ce412587de8fdf127c49747e9913209a4456439f8e0a1e341cf47d38526084413643eb867211443ef851d0146054c12e439f86ca0d9c1cf83ea8f9f0a4c50245b198ee1f320e2c29f038a0a122a9c55309fe16c23e6c22119211efe2458a068f53179c31047a584522f7a3d0c9db0da51dfe1978a2e8eeb002457946638cc629e2364c2d304b916c620784fc8aa7103c00a84fd89021092046ca4b011911a60a188ff0cb222e2210cc970a3a0ce446b43c798ee0a2200ac48100290b061ef85fa83cb0a140f282f681131aac044427b8c6218f461642798cca218a12ccc7705f50056192801481f30f441ef86208113106c57c827d1996003200ac553081e022435780f90efe005413c82590f521abc36184b51909096635786cb190a09645b086eb08da18dc2bc828484f303e4044840f0efe) (q (ReplayFast.packedGroup 6 0x2dc21380090922316c0cc8c770505051e31d861706a218c42248ba7084a109c1968c4300920ffc0a38c6b0a952e9e2488c5b18ee051c0ce8283022a152a5d0c6ad0d5218c431e86390a6605140b18d4f1a892abe0748644929f194c557465b8cb62e8249fc0a7129d191e228893e88df191c5d343c58ca20f12056c46f0159289632a8a2498ff1a4465e4baf8ca235622eac6950ba92e663298b9893d3088c4f448418832210220bc4171a9917363298bae882719642e64225993e036a074c4110449036e11180e880bb036c02e40df81be017205cc0b900b9025e04b805c812b025402e40e581ca0172112c41300b9021e043805c81d3089402e407780ee0172008c01101d1003e00780e8817b003c05e4c55990a2be657c86a5043d2bf65aa85970b422bf460dc09d092a0cac2164c15845221fa5e1cd5119a92bf624a8b1a86af004c1ab482d922e243c612882d12692bee355866d15fa2bec02e4b8b9836205c4664b89828a330a3dfc8a5122a232c45c82c3052627620d7cad116a904de3df84b709662d5406e85a3091600240d783910b4231dc09b41af8d5626240d78474931308fc643895a8f7f2d5406e86ab0b461efa114c22704510bde15182f884bf287433e408585ee2cd4334825f1312079c6b2821f18fe284c0ba86eb051218e431d86a517122f545c5808504790bde334825f05ee05d411c4b0180622d2251bc4d509b612fc1ff49e1921e1a3462a84b511e526e658087fe815f02bc5e14955937208ba330c34f1829191e0a1890d0c8e244432886530caa23f447388b7016a198432189e10831198649e892306a214bc08f89550c821982297c52f193525564918351127a047c33089550446089451b4c9b9936110c03444f5823e32e204dc641013613d427b805c9af70d3c4084d19907235ec484490b9a32242c34b88f8900b12ec4024d7f80ca12f462f4d7d8992179c4024d7b8d2e23da6bcc5f10be6002263cc37d18f135de24b89809aeb019403185fe811f023c02e445788ae231c34d88f0997b0b0c65e41f583ea079c30f4d738dd20b8c00441cb839629326b8c20505c20bf207ec3b900b203f26b5cd6b149935be2dc8bf69adb293426d4d6b856630d207cc6cb05e603e26b4c497165d087e3348be91562087a6b3c66905be1a744f78ab10dce12fc0f58008843f12fc004421d843a087c02e4d65897e130400447a58f3a1daa09bc6af0f4a296409b8229845201722efc01309ee04c22eec5dd0bbe00226b1c7f1134e19e26b0c63b0c7e357e2be83d90b05106620c841700b9357608f80089ab702740818426926724cc2264d598b822eba265c4cb001103f614381c501fa012204cc09900b929a635681a914d117562ea82c512ad33b60a18cec958313845604d5785c635561708008987318ec31a8c389aa7232c5ff8b7e9aa3104c208805d0c7e31d61958c749a9f13dc0b6885f0a51353627a834f0c2e12e460ac945182a185a638cc5b18e131ae25e84d2872f0f5c1cb4c47884e31ac62342c190be0b042fd83dd0c2d32d66608cb49a97058c09d4d498bda17bc0044ba585ae002251bcc9b174a28dc4d74d47922a23a440988f49a8b14a465985fa883b107420d805c9a872aac3684a37823e28da018c03100c20edc41a4c3398660be20a5c5bd1219017e2a3820b0309017602e805e80c3295459a814a8063150c31b821f043a190401883251069017e030805f001135061d3857a9a7f165c5e945e598ee0b5c17d45e38bca178c0044cd393020be2599c4f3166528f64898a3d122906ae17c82fd19a606aa69ec6310c76308269dc4bb09a934e64bd875b104a10d455e498b93162af269bc47b0d7d34d604f800a9a6700e42aa814f17962f3461689f90c6e087c18f803093fb19ac67780bb02d2247c4aa811b04c60d3c4fe4d31804e00a45fd883a83c71b440f186d495cb1d0c37e8a5b81a2065a4dbc555136d27762018ae48b3f22f44578a5b175d0ed6276859f0d3e1b0c28283b513b934be1db8424862b04c418a852c937f1a7432445d38b1e0a6453e43c5937e174c1e2851c96231a5c5884b698a8613ac29645a78b4e29da557c40309462abc21c8307070529ae26f8b6892db1bd4535493f92d614d42018143141a0ce43da84a5129d1e3e10585570f1d169e49f85a69027194c5c784a312d91fe6201869309461fe2016c3f7102500362498c6f1301002e24984268013002c0068009005a2ce40614d2d88a2345a61ec63b0c912b3e31886330b4630f24a7c0a5129e147428d85c5159d34ae45386f711450a261d783b509ad0a0e144863d050529be2488a6e9a5308645e54c158cd6110c08e8cb48a07330465a811d12890ade01c86110c260dd42818c148177247c1a781690a8619ac2758cb319de0adc018822300d2311405d4a6b8b8229ac49a4d278c6e18cc5e54d25803a109a4c9c9930cf110ae2088325085601642854d2390f212d4448481f8d52207a690c19104d9347e0b181309a3b12ec2684d1b82ca2fe268cc6910d2623c20a5c14b0091169e36385a7149924ae19983371255345e00e84249a2b13ac4d9891f05ba255267ac03919ea0622689c90d11fe24e4483434386860dba688c09f152d343e0b38203031134360338063040606244d782f49a1718f431c8c1792ba05a460b454189d615042824d0987a6) (ReplayFast.packedGroup 6 0x178c38782dc88af0b8c64042dd8bc6002416dc2050c3d02be33582db128a111405980af19690b6e335863f124a106208ac4ad17d5022e16d82dd001100466b286ea801f004408a800e8023022c08a8010889713643d38d64888709a410781108797083c134829b1512264a1cbc14316b90e562798afa86fb12ac4d043339a522ec45e684ef01290b962aa8c2c80e70a0c011807308ad0a0e4668b8b096a1fea0d1c20b07fa155c50f4199936a16a44c08a330d9605de0a68a4c814334d40508149829203a20a3c6090c1614ec01b40878a8634544ae4073896a3262034cd650dd1001e318853300d224540438073000e06340a3817714da319c36c896882ef18c431c819916da149c4b48c7c828f18f431c81451a9504ee62d8424800f24342998087028e01cc03489150d3a244c35289070b12001c31e8639130e04ec0b58bcb114905ae5e78b230fa504ee25d82bd1afe2db437540738a66243431d863900e623fa064c5bb1955021e03489150d3a1a94299800704d618e404388ff01922c0442440c9810e23fc29986310c7618e4064847915d2109c5ee8d1f012d03263f589710fea001c04388ff02d622e410b89f300d2245425a88f511d2100c34e89130d4a241c299882710b22434444863d0c7618e4343885b11b62f2c45282930e4a139427380c9019e034404784a107ca16fc19a837d079503263bb897102f61594231408f842e1c0437e8721057e3482043c90d0a6618ec31c80738a6e021a034c533121a032446d853711fe01a468586cd15d6001c135890d0c7a18e445c82c3011e0cbc03989070b7a25bc3fe898f02761a845e5884882771b3431d86b10017002c249809d17ba126c075cc7119be025a039c6cd15d623a4318863d0c721a7c355813b122623d420184a3171a1ffc3c9844101462f2c03987bf0c96161c28381770185023e00386cd0c6218f431c852d0a4e2dd40a985b907d21ffc3fe8bcb0ebe263c2c080a3011e01ce31d86390ade15dc2838073029a02ee04b8b78811f001c13586310c7a18ec31c8cb7109201941ea86a11572025c213808f093a03aa034c90d0192236c29b88ff0d9a14cc318863b0c72068c03488b90176140c43740bb921a241c2de800707d21ff44c786cd0c6218f431d8351069e02ec325896902c6002405b8a6d0232025c04740bb8c7a18ec31c85fb188a02ec5a48095188d02ee31e85fb188a001c135863b0c72212458b8099093631a46384069921a236c29b88ff0a6618e44d9806901760f7444741a38a6614dc47f813b0c7218c45dc863b0346112c53684bd18f9068e31886390332320c2b541998c7618e40328661016d04ee31e8639028a058c28385710275051e31d86391899001e31d8639028e14cc0038087989a236a003c147010e22e446586ad120e243435788f50d52245400388e917321ffc3d784a30d46244c2c485bd16b223fc5d089130c7628e423c8195884e2f7404b414791961ab4483890d0d5e23d43548915000e23a45cc88010f9216f431d81470d462bac251885b11b6162c4898589010e22e43fe898f0ffe1e4c201882710b22224318863d0c721a1c2a18395032a11040528bcb114a083c2e98a390e522b0c23e84e7126d065631d89130c620cbc5ba8ab9012e109c23c8a38828f232c3568907121a1abc47a86a9122a001c4748b990ffe1ebc31d863911fe24b419c819511b5021e46586ad120e243435788f50d52245400388e917321ff44c786a31226162431d8687010e236c57484790d71021e35689070d5e23d4354891511d22e6440087c90ffe1ebc3c984a308062bac35189130b1216f43188b5911fe051c043816b8a66342a043c60706b6021c22041478d5a241c35786a9122a16f431886871a8e021e051899c80d323fc31886390a66304429640079196001c034890d0192236c29b82e511fd01a60038243121a232c35189130d5a241c2c486a9122a16f435788f510b22224318863b0666236c03488ff191a0a0c304860703f20f9404384790332127c2548445065e31ec0ed89cc810f0b4c31d8425065a0962034c8cb0666001c35686af0c6218ec0d182d3010e05ac0348147084a12e45d342e58a1e1ab435486310c7230442a180bb05ca35120b7c3ff079e12e4437416b8c621ab435781a30d5218f431c82d3010e05bc0348147142e2b742218cb70a0205aa199c007121a232c35189130d5a241c35489150c76216c5748c8d08f21fbc0ccc5890d0e276c50c40078c7618e400381958aaa3132064c63b0c7214cc6264007921a236c003819911fd001e46586a9122a2d4c45c86a312261ab448385890b7a1abc47a882710b2222431886870a6e0a0c30486070b160f941cb8a1905721ffc3fe815902ae1ebc3cc87b7145e32ac199819503661d1c3a287410df6015c0038ac708fa032422f439791961ab448386a9122a1a8c48985890c621abc47a863b0d0e127c222832f10121eb44c787b71052115435c42838f8e1f0c3d7897b145e2864197849f10dd066646586310d5a1abc0d1863b0332185c1a8898d028e021a0ccc6310d5a1abc0d1863d0c7212e425e898d0012066404341a3869e2f7455c886f09220e5a0ccc1a31711021e31d854b097212f40048a45084a109c1968099010e31dc0248199050529162488a4518b5152e318863b0c2e11241a8808b199a))) (q (q (ReplayFast.packedGroup 6 0x3ac3b386b30fc22fb44828bcf0d7a2c241d2829113ef1c0c38c872b0e8e01ea3f0c2e100ce1d5414982110d1e263c30d81ab075e08c425a86a50be62acc31a809116f210a468187e0875f09a41d786f70d7a2c9c6b289db85c20fbe10182fc875f241457c88b68357186c4c782930d6608b4135842b075e09a445b82df05fa06ac17c82ed040e0fbc15d8d65001200444d0c1030e730f4c26b43af8526263c3aa868f0422259c11887390d7e186c23c8091027a263c3478293060a136c51b83af08591ce60a1861b0526263c215882310aa12d4479875512ce08441188091027a03ac347858d0e721e6c200840311ce0c142e247398d1e139c2c787388c371a3c444898f0526161c35f89a108f2186c5a286eb05c6276a30dc4db1aca0b841d9861b1a060124668842713c329cc07449db973600224d0c4790bd218446b284d6931b179c2f480090166261a444c8890bce17a400482e3133d18562f48d650c29207663988f5103a23a2444c8891ae23592444c6eb1aae15ac1fa820918b6135a372c6e70dca0b846b245038a060b72441c6a5057a0b843e98d65031a2f1c37246e98dd6185630a85070c6618e437446158c2a1362102c20505f920ce2a78bd2903b23fc2018b84811b19a416f8b4517d21bac31e85e701191ce63b38ac30ac61ce2401c45b158e04940bd47bd8d4a15fc2bd818d0c6628a413647398b4a09c22cac1bf16ce2caa22bccc109e90d4e0c68133110609b2075c0eb01cf27544444015812208d409e80150a1a18e427680e681d7263c347829306a6348c37886bd08f22f3c2c38879081e154c5738ad101d61c9a1a9c755131e1a3c149821106a6100c43a8457110a1bdc35e84791476024439c445786a6100c43a84010eaa263c14982110b2a1ce40488a3b085211e462d832b0e1a08243788891130e12ec333856b168a21bc59c845713811ce6200823104d21efc43445958b0e16b45e78c5b0de2135425d889086a7050c027804d009600fc01d803d0eaa263c347829304221e6c26e8595179e1afc37886f708f22244442852f12ce08c409e8091060a28ec39c85970e3e137c43e86650a7a178429389f9061a0d4c5e08cc109ad1ce6438887508a2141c51985330cfa1cce4b98a0e8b2b050c34782110f3613742c3859508f21ad439987390eaa0a4c10889670462207409e809106360cac2838a3b10e214cc43a867908a21f8c3be8b308e73013c026804b007e00ec01e826910d226dc5ee80db010e2b1443884d505da136c24f83d1111e00246bf88748e671ccc13488690a9e082c17e8a9b01151cce3aa8967027a27da2cac58702861a3c108879b1066013c026804b007e200c01d803d0ece1d544c782930e1a1bc437b8891110a14bc4b3813d024e28cc5628ac1162216543de874114b61be2297c26910d2082c504430182861a3c108879b131e348c3788bcf10f20134025803b0ece0c04399874501aa04b40bd430182861a3c108879b0b0e20cc401803d0eaa0a4c39c8b2b146209a443483010e02139c271888110fa022406d808686030c0427080db010e21f2182c32b085210b431f84790a5e142a181c303060925d66b186b892c3275448a4241884609024a5c677128f25d430749458a0a073c2db49378c8208344a541718cda05c404649338832132a496c0970851249600984fb08dd18662c68618909f073407f80488d070fdc1948374845708ac2bd46458d5a08a432245fd813e0902297c5870d7d130e04b842688df15f42c183d9072511360338063099910fe31f84190a4e14a41a88682887723cc2de88f0878323542dd88d686433094480426584ca2964238847507ae0022132c0e3128d00d64ea890d006a239c513892f07b6022c29788fd17ea3384513892f07b6022c65281530f3e036c111852f016a19bc4ce88c916be2a9c26185fd156e213c2374035864223cc25a8911081e23644ea890d08a2050c442885504ca12044f0843b0146030c01a843f0cee1f8c3ed877d12f61b440f186d507820af4087825d073e05a45a0443f93aa243467088fd15ce036c226443b93c22364486845102861f6447e866d123e0cbc21f87930ffe1b442dc8cee8643275448688d90806223c47e8453124a10ec3f887ff04322e7c190847909263254487432181b6190c3208b9f02d219b44ea890d02861fd42138321061a02740248531040e16e45048d431221249646c840308761ffc44788fd02d225745fc82bd171a2442447c45119c22834404ca1d0ced1fd632184248877236422881430f26269c21d84390cee028c1978b410a6624ca3f7c08b00122d840b28ad88f7f02d4265892f16be12e4004442b8dee2a0a034c66504f201a2120c23d047705444b0842904760c9410e423d847a10ac120407b8126000c03d47a7870611723bbc6930b8e129c645470f8a6e114437a833916161f6c33b456d845215b2215c6410856087237ec3250a151b66354828c8d63359461d80088d3f11f438a45c5897621cc6578c5e8b8717142e146618d522ff2265c66f097a2b5a264c4c90995179610585e48c33163c50a8bc9167e20222ffcc5b177517961fe8c368b7f11f4545457798b613522b8c143080611445d5456b87ea1ea22b2c6a905d2359437242ef8cd60bba296c61907f61792281c4c108ad14063298a86893b187c54d85fe85bb) (ReplayFast.packedGroup 6 0x22c43688171122005415886f10ffa22145e4854f04162a6c2cb88808447192431d87be8317190c0c58257154621c422887bf10e9062e111818b10ea02d44f38ca516be2c620c5c0db0c8611444388039063a1cdc54b880d18b612440c58b608563050c37a85c112fe248207cc555066500b60a1802d01f221a413488650822082c4cf82ff057a0a3c59a82b1053a0fec446852f11221bc429884d7093e047c4ec8cc905e114c623c83b90e222fda297c3fb1ae20b8c6b2800909ae0ee43d444119a2222142088891075e21c429d806d00de26fc446894b0cee16243f188810efa06ac1488a0e8823221420885bd0b82220443e803109e63402208c6f51a2221c429d806d00de18343e1897b07d22714436439585be346c00840f9805a03e41ca8885047619dc3f187c90efa27d42dc841111220b7c1768010882316e4035806f0b7a1704440887d02d219b4279853113660cbc2a4836710e10d0e27981690cda14c45cf895d1426300c06d423b8a7614d4438887d010f089404340f98292219411d88850416267c17f852f011622441fa86f1111a26042d78d6b01f2135a11dc6f50dee22444468d671411052610c823b0292302211dc21904750c9e29985430e6619da11dc09f04763022016c02d10ea0c9c43881b50f7e21a413485fd10c90c9e193886904d234444324327805a21d401c8a20805b10bc22888711a2200e45518865018a09a404e886901620c9c016841115ce316c3f783f1068500b61938ccd02c21d140248a6f07ee00b41ba854910791d161038cc6864f0c9c18e8049199a081c0b08cc68e6f036c18e87f48317012442782070aaa062a393c64911191a9e1d788848d3f0ebc44286f1111a1a3e24985a9191d0ebe37b86f5075e2232244c1b501110ebe4df8890874b0c6c59841c980d601bc0dfc36712e619f20dac4510039049636986d10226045c092892910f2173443a41259096173442341178956129c47040f3978a07ea06ac7dd0cf102264dd85ad0d4d017e0e4808100be244410589d5122a08b40448353196102260e4808100be24442a78293011204f43aa82110462024410580f3133d017e044801b027a02040e489d50ece1a3c1088015121a082c02f899f057a1f4c4e18125036a04fc2a7873702f606144d7811f022e03540688b6f11e903564cf820b0a9e06140bd89af020e1cbc42c86f90912035208bc0ed019626ec47a850d0902045a079c74502f626bc0c240158ece263c347829304221bc435e8015037e03cc137836b857a267a0dfc0890036263c3788bcf0d1e0a4c35e83a5037e03ac00a81430ece08442ca879b133e0af41d789c2802b1bc40a1808110aa0dac04088f304d6263c5e782930b0e1d541088553002a1c9a02fcc19191a05a402f448995822b0c47f8489120d0dae044898f179e06fc34782930d7a0e9400d80eb06d61a7a044c21105261d5411a80910112082c2a7899f02f61d144d78c05030a05140748b788e8b267c36ec11b018105ee0bd82fe875f116c23f439584160d4e4cf82ff0116153c0bdc3f51536188c54e8059172d022604082930eaa28c44ea890d04d222dc1088235131e1a3c0e486b3190a1af423c80910ece109c31f86350c8603a40a28353140102060e489d501d61d9c3aa898f0d1e0a4c35982110c0232145e786bd15062c241d2808108fa022411a801913ed02264c789d503921acc3008c85179e161c116826b027a02240a18c8d109213cc085c5430a0d02260408767131e0a4c4ea81c90d6618046428a830d1e2c2435e8bcf074a03ac23e801b0e321d1c1d7845b0e760844595879a81031b74135822d0d66263c4ea81c90c0232145e785870d1e0a4c35e847901122c24541876701010226642814315d6306464688f510921054044839481030204079817b075e04945c087448103006c4c789d503921acc3008c85179e1a3c14986bd074a2c2454180eb0ece084438187190b2a1cd439d87470f3604fc1d78081024a042a36ec98f0d1e0a4c4ea81c90d66180464286bd179e0e945848a8301d61d9c3aa8211046a006407a89f686d7263c34782930d7a11f45e783a501d61d9c108880306d50ebe3478293042209bc0bd81dd16590dae2ca879a857f2acc50b41c993aa186c03d890d0ece263c34782930d660844135836b057e241c0e482e10eea35942f888830b0e2c9c35f41c9845a0bf417c81c90576040c1bcc203024d0afe25a898f0d6608b42c4881d0d7e0afc23c863b09aa359436e842705fa0be404e820105750dae48684bb0522241c2c486bf08f210344398d1d084a0dac1e78b14852312ec6718290857f199403486e50bea1dd20d5c6a50cca17ac37241279aca135203dc61b096a03ac3cc87670eaa263c34782930422050c0d583af157e259c3f08d6513f21a945f4899b0522285c319807b10aa23cc45b88fd11ce2b04201879b024e0afc2f886eb057a220c3e989c30b0e06d469b85a4857f23cc2018855027a1a3c59386bf0b0e06fc2858ae5175a160c0c6826d04e20afc2d284a106f2117250bc6a50dca2ac42f8800885231a943338a031562002203dc68f0dee263c58482930d7a2f3c1d280eb0eaa084455f82910e321d1c381872b04621d9c03d49f98fc23594149868f131e186c0d586b317da312a3f0c75505260844347898f0c3606ac1d78231157e)) (q (ReplayFast.packedGroup 6 0x2b7a1a4c491165d0bde0d1887100e606d4025804d007a013c01d803f158a14e41938875005a01b4037836b110a1714388889080e7012c026803d009e00ec01f8ac505ee22141a4836b031621a407e82f7110a01cc448824910da085c19388750976068c438853900de01ac016867f0fc61df41b3832f0fb61d6c0a1824f0146267c2278c391aad01ce17b8885034621c429c802d0cfe1f6c4bd8143133e0af45e4888100e61b4c2dc8d3e80e71a2434a836900e50d26025804d007a013c01d803f158a0bdc2a7888485ef068c4388539005a19fc3f187c9064e21d44fa82f70b7622441488880862b18fc18a4327834621c4228842f01fa00b40a1806b009e0134025803f007601bc01e867b064e1f8c3ed877d12f60ccc1b385390a7621f444284eb0c962ccc5c185b90e3e22441b5896e86670cbc19c8b6910f9068e0d182d790fa0ade6a8885a8347068c353834906022242124c6a90aca0ba42f386b083af354457441a381fa00b4036806f034621b40eb88850a6a24843f187c90c1a16e42e086611121075e1058c068347068c44681d7110a08e62ab878f056e17920ebc02d00da01bc29a89210fba1f8c02f87c910ca183430785bb0b0e22042aa8d048347062c434802d03460a3c4c082b503ae1a1c34e86c111220b0c15888850aae0fe45d941d783ae08e44428557041626b46284239831621a410b802d00da01bc29a89210fba1f8c3b387c90c1e27d42c385b90b8216ec4488d2311021a6c3de41a380da01bc0d1823911221b142c382490fc61f2416b88850a6a183a16bc557041627c46ab82fa849300b449085a9110908e60c58869005a1a5416182b1132a22120d1c18b10d200b4343869d11220b0c15881a2843b15540a782390c8227ac10e40fd81fa21b412482d70bfa012c026803d009e00ec01f8ac50c6218dc31a8633074a21d43338891066621940c588690586141c4428539005a01844ca8a55111a25943ed897b07d22f242dc888110ae0ea448e43338a0e221429c802d0cf21f74075899511190b5e318833310e20e9443a866705ae22421d2c04b009a00f4027803b007e2b14080c45102010cce1a488910cce0ccc43a43498de21bd444681a383462212199c18b0ce610bc33883af110a0c06105855713e2355c4cf42498c621994448824905af1bc439342498cd621d407e886d0b5e21c422882490fb60cca124c6651122062c434866b10ea114420887ff05862e3443c802d0d2a050c36a86310c6601ac037875b1a722af4052843706661f743f1877d06ce14cc29d88851a4e192467f88650602223207ec143009e0134025803f007600f407e82bd0a2a0b5416b82d90012224429883a510e20924442850710fa15241a4852b082216e42f687ff12de1c7a124c0fd0a2a0e9443882bd05b2224416a82d70012013c026804b007e00ec01e8545158a0da4298802d0cf625f412443a5857a0b64448853105aa0b5c004818b0ce60e9443a867108221f1c3ff8b8d10f215cc1f088848ae7050c036806f0a76183c5be85870f9622021f0c5470bc632a21d2c5310c6218dc016806b009e0134025803f007601bc01e866b158a14e4283867f110a1f8c3ed820b0efa25ec1b38bc9065e22042ee84b907ea18841f083a50b3615cc63b8b4f09ad145628a866b0d8d1456025804d007a013c01d803f158a03f40c5867305aa0b5c16c8009112219c42988507110a12e45924507805a01b403785350e210926016868912b20ac42dc878f110903f612485af01f910464d3833286d32ef444642f7805a01b403785390cfe1f8c2e0887681fb21c4319818b10d200b40a1806d00d6013c026804b007e00ec037803d05ee03f444685070cf61f8c3ed87c90efa1d6c4cf8885082214ec30789f510ca0da41b38587041e0c6c282824d0a86145456245078dee141a17bc04f009a012c01f803b007a1c2c22888750cd62b1401680fd133e2234442868905610926016806d009e0134025803f007601bc01e82490e1616bc438845110ea19ac17b899f158a221467087118b8225dc490470b9122199c363c87508a217f643885af8aaa3182298c6f10dea22345de8884849309243f2853106650bde37882f71119017602e8048866700b433d4249809e0134025803f007600f438587970666224469184b50cce199443a8ac5049216bc4388539141d16be31989b68493100c319818b10d216bc107824910ca1ed469988708b5f161c016806d00de14c42d788850a6a303430745af805a050c027804d009600fc01d803d0b52165c38f8d1914d619ea298c3af0a0f267c44243a5808a2d52199c18b10d21c2c01680fd111a1bc4344867b0fba263c3aa8257051e0a7435d88650b0e083c117813d0c66141c28585330aaa0e9212bcb61047718d45bc81c9813a31c207ec6310c6e0a8c53b80fd0d8d062e12b818b10ea00b40588871020221f448f8543065e34540e4899f04762212080c02d0a720ce40e440b18aaa2a8c01c8a970e4602c4341804901fe0404686800907e22a942694257831621d422888710447306c6a885550e4631c20c5c04b009a00f4027803b007e27f4562814910ca00b4111888d04ae062c3cf863d04422e744368891002b00543788cda8317012c026803d009e00ec01f89fd158a088c446825703161e7a12bc14910ca00b415e82d305be) (ReplayFast.packedGroup 6 0xa40138d3104a220dc10b80e7107d025602788470a1e04ec41d8269012a20da09dc0b502ee0232097c6670d4a176c09d40ab80d6218442a804f108e02ac421812f0a6a050c014802b029e1f8c3d88a2f0a3a21442dc86a51009053e027884700d621840a78c49107505de5af84c8829f19e41348d11106d04be02788470cce1bdc42e84bb111621ec6848d568157215429a806b10c2050c02788470976312441d812f0156248437b807510b902ae0148027015504be42a8535009e211c03588610cce050c014802b04d220dc073883f042e04bc517851d10a216e4352813b9406355c373412f86b201ac4308143009e211c01480270f661d8c12a82bd151a18ec2e240e78cce1aa414e821b103e0794264406b8052009c073883b02762154035812f0f6609a43b188370b02271441f413b81ce20ec0a1850f0052009c015813b029e14cc29c8843007205dc1b582530ec21d7c3d887ff0faa21442cb83b50c3a26ac42e4177907609a41728836829f00a4013814f0ec21f8c2c0883f02ee09a441b829d130905de01380290b0220fc0a1896517f6217441b86a30371053e0a1802900561ec43ea851d10a216e42cb854f0c3904ee0738029004a00ac1f183fb07fa210c29c814f0efa1ec409d83630faa0c6c4288ad318b5053e41d8029004e1d842c0883f18ee261209dc539009e0094015877d06c60c6c68b412f8dea25e403541018cde27a2073c04f108e007449784cb0972013c4238009011632940f382fc812b053c105854f179a061404a82ad03e61e8a04ac54f029e2f34157895f09de02545c940ab8fc61f6c3d8875b18c62502035c143005200ac29a81fe809f275402781011096100c32b80270056216429a853910aa210c05585ad00d6110424f85fe80d7013c42c853510aa195c080884b00d62184073885d0156165c42884df0b56100c3c88b11041a04ec41b805f041e20fc41d86a90cd204ba09dc14f054d02ae0278539108602ac576832b1aa2053409d412f8202212c073885d0d1a01ac43084030cae00a401587910f2a1e6c02f87b1041e20fc28f883b0b721c22073c04f0a72210c29a885500d62184055869d0b521b0c0bb8aec80d7013c080884b0806195c01480270056128c22087950f621f5442880e710b214d429c8855108613b42cb854c809f01ac027406d93722eba035c06b0202212c20186570052009c015806d10c2128c37886f50882217442a8795092616643d887d510a101b603689bf10b901b603586f710aa01b4180884280db01ac37b88550202212c20180ab004a009c01584510f6a224c3ca84df0efa21441b2831b15fd01ae0978451108602ac195806b00da3132097c1011096100c32b80270056202421e410181ce216425a8861020221745868843025e1bd43eb88548203039c42c84b510c21bc4080812f8cae00a4013802b0a7233ec3f187db0f62273c28d862b0f690406586884281cf1a14055c04f0156154c42584030a66195c014802500562c4c3ca87970efa1ec43f2851d0cee153c2aa88551086180c1b340ab88a2155442140738a1601be31f806d89e213bc496406b8c7e14240a280e8809f275442c404d8b9631ec183803280971fec34d88f6807f189c346851711dd00f60d481a101be035c1c48048807702ac551402d81ce04bc01d888109da26dc016403b80e62214025804d007a013c01d803f03462b1429a83af00d6054c0a1806d00de16ec3d58938805b21c4016809f10c900b603988850096013401e804f007600fc0d18ac50a6a04bc1d7806b02a6062c434802d0286083c080892110ea1f8c3ed87c90f621d6c4fa8939049a16e42e08881057a224427686a50cce1bbc2be81ed04cd068e0978073110a0ebc0358153031621a4016814302ce058c2758d0110ca083c0d188710a7619e43ed875b04a2028c0df81b508a221d458c8af6837f01cc44283af034621c429d802d09d604bc33c87e30efa150c598831b0a09068e57a812f80e622140d1853b10e204bc16b41a38b0e01cc44283af005a01b403789470cf104be2c38073110a0ebc016806d00de14d44a38920813f053c04f823c81fb14d42dd8b4a80e7153c035818b041601cc44880fd0ad62f4c0fa8bd50bc20b8c0b9812f0c2903f6039889113c20222039c54f041626d4347888d005a1a7c34480730b0e16b462d8b5710e212243f680eb851e2612039c20b00d6054c0c58869005a2f4c54d86250b722f54296886d042e0b0c512406b81d601cc1d7888500d6224434f820b136901ae03983af110a068c43880fd00d614e443e85e10c9501ae0d1887101fa00b4035806f0492114419981be849301cc1d7888510ea092469d84931119092607e80730de22244124886d031621a44c389fb014634ec248806110ca186c3ae836b141503ae2a786a700e701cc2a18327003a21d403980fd0286105c1b487dd0fb625ec32584eb001616e4580888d10ca03ac43682290ada0aac3228891163a1b4c36882bd06d6127c2a5814505810da6039832710ea02bc1a881a310e203f401684eb0cf214ec442899f041613d417bcc050aed01ce17b81a310e201cc0da804b009a00f4027803b007e2b14193887501fa0da425d89870b8a13645a280b307ea00221b4c18b10d200b44488507110a082c17f8349130231dc59a888d171621b44328c2700be))))) (q (q (q (ReplayFast.packedGroup 6 0x31622b5c4e3037d100635282bf0c6e018210dc4b50802271444e4069896a1b3452388c305b22a3447080690aca0afc40f86e7107223c46b281f10436227420088b10442346a200c4b513aa23d437b89cb11a6162429a820f04d225d420f847908022ba22b2c903096a23ba2abc2d102ee1dca113c22714f1154e2788c748a9b05142a18c2a8993047426942a5854a24da047c69b104e229414986bf0fe21fac39489710812102c13787d3019e064c04742e98cce35f41748009099230ea1d5c6b318b220e42ed83aa8a971f74040820d1139151e17082e300120bcc02c87a88a8b18dc31e86e48a7f015c3a745319aca136228fc6ad1941146e1ea8cf68a2b01e412743298e6206d210ec21d106a0ca459a450786fe0dec0c781b889fb037c14344f5806e01043c6430f89de0c3c28244af8f8e1fc40cd858b0d022a0c0dd83648913298c35e447f81f6003a22ac6a919f9113e17182fc88231f743ed8ac10eb6099a1fcc3e704a50fce55b8aab119d08961128c1687c32b8c2e641c7830e071c0c443ab98b2346433083ab0787329c00843b58592208208bc11703310ebe31389c887571acc62c82d90ff5086e10d8b6282b7068c39e815a8753199403385f714210186435832d00c10b066b4868e832306440c782c0874b0cac1b88375079e290c4a98c4c873b0764129433f83260902152c3250451077631a812901d106de4ea89128253058c2ef408585be021417e404d98b610b2005cc3d0016124c212832d09fe323a019c09d020900ae27d8582800314d401984df0b821944015804d143200043dc87b70f5e269c3e28b64809b14d43ff88010f5e269c3e48b648067137c34885c10ca2211436887ff0ffa1ebc3db8517078620a2015c6910a6a1704328804d054a286400087bb0f6e1fcc3e286b90056181a000c53503ba00cc08981a30e7a062c3c281b50d2217044148cab00021fc43d789a710622594122812902b5000653e86b901ee06dc1ce8455025e00041c042a58a6a1ff4400898f0f6e1f2435c88290c0e0e7401b404d8a6a077434885c10ca21e243c6804d0ea21b4434587fd131e1edc0fd8a7d036e32aa019c53503ba137c34885c10ca21b4c3798c7b00661ffc3fe8801073a0f0c4d3898f0f6e1f2433b8a7d1956182430381b706b633e2026c4df0ca21de40cc8113095a31ec026833e83bb137c34885c10ca20e944008b7d178a0774152819a874b17043e487b10c120764418439f8b8219443f187db0f9225ec5e28608829727540a543698cda33ba1b3c0670116271a1b2c0f703c90d8e48388a104d222d21a5c1a1078d052e0a5890686671abc20e80e508e90c9e2c7858d02150a9615287c486372bcc22441b98372042a183c199021500b60168594860300b436d42e5805a1862006c00d005a2dea16bc00d005a170a047c00d005a023a160c02d001a31e2157c00d005a2732156c00d005a24aa153c02d001a191a14ec02d001a253a141c02d001a24fa139c00d005a196a133c02d0c9d094e01686fe84a300b400684ae849300b4006839e8483003401685a4847b00340168b42841b00b400687f683ff003456341f3805a2eda0f6c00d1679079e016800d15690796016847e837f003438041b9801a1be20dac00d005a24a20d1c00d005a1c820ccc02d001a1c720c5c00d005a1c120bbc00d005a1c5a02bc00d005a015a0a8c02d0e05053e0168718808300b4020413b805a1c52097c02d0e25042e01686fa81cf047c26a40b98d5a2d1c1d58924815f316c51d409b999e232a025c04b0505013e05980c080632bcc060402b874200da014c26d04e603c40844027897212f40044025971e091c5c6400d801a00a415b884c801b00a44268025001a00c441b400d804e2154014884d009e216401587650416003442e8143012a34c43ae805f107e31dc17f402b804e2154014884d009e216413480951075009e4218027106e013c42c800d10ba14ec37b8029109a00ac134812f1076211c5cf8cfb107e02043ee402b809e2164006885d028600a4426813b0cf1009e012802900622132012c843009e2164006885d02860094013802b015e1bdc29d809b108e114467d87e30fb61df44e78365087a0c6c200840309fa212a04dc843015e10340a78861017220dc5eb8843015e053c430840d017220dc014884d0922316c59a809b02a2090428540b9801a2174344804f10b21034014884d0cd614ec37b814301ce16e40978a5119161f6c24f875b089221bc698834f017200a442684eb028a042a073c177097a039a0bbc40d0052213433584490166039e014884d01ce19ac4b48008829f039c3008029109a261c25d8d7f16da3554375413b8fba1f6c02f875b107e2e7c698412f881a013c42c82690f7e20ea057c0af10a9039e2068029109a12e417740af8052213429e80af09d614141928a330eca0b740738049028a03a404c8b7881cf08240e68a6109a902be014884d146602bc0e68c5a815f30d462d400d8052213432484930c76216c00686cb0b5216cc58d400d8c9218ec00640ab8416151c0cc409589d6151c0b48b951a2a32742f1406b8a920d2c057404f805214fc426402993aa21640a1804f108e00a4015806b10c202ac097885109be025409d820b01ce1d843d8851f0a3616e429985390c46210c1f98d5705f9039e41d804f108e) (q (ReplayFast.packedGroup 6 0x10ac6838a47051e2a5414288ef031a0322077c8f113aa23d437b8085028603dc3ed897b01ab2a6450c4085810a23dc06a88f901de03da07cc3b31a8103de4ea88f50dee15b4300892101f103be04280d518b223e44ea88f511ee1bdc1f1860100c222740a187dd0fc61f6c4c787c912f62c2407788ef01ee23c421d858916fa2864303860b093e044c29d81db01e6234c38381170e9103de07788ef01aa23e44ea88f5010a23dc03088190a96230c07b89d511ea021447b86f701aa31643ee898f0d760a3c01082f881ef13cc35686010b0e15ec1e683a7175a15041ff40ef81aa23e44ea88f5010a23dc03088190a96230c3f187c90dee0f8c01085c10a6a181c30685870b1207e447886ad09da15ec1d3825881ab275447a808511ee1bdc2b683e30042018444e801101421f7403d88c3152a198465388ef11e2162407e40a193aa23d437b856d0c02248407b816711dd02164df88f9010a275447a86f500c22274458826900420bf466982f90406081c1fb83b3074e0a8c46988c3027214ec4788a5112fa2b32042c02113aa23d417e82f919a6359c15182b307da0fdc1d983a711f2234c37a8203001204e464e88f102d20584477893313962382010c9d511ea018444e8021011a09a447b88b10116124c26d83d109a9008615e8061113a275447a814301aa23e401088f718b21bc404280a111e60fd41fe808b0292234c45888c3147e017c3ae87dd0ffa110c1cb867b08a20032050c08507c6275447a80d511f2008447b86f118b20af4030889d0286206430082b111de03bc3ee87e30fb6152c3be897b0eb6230c4ac8b7d0daa269416981490b9222c41f8820f0222282c469824d0346003421b853b08a210d4676836102560c0c38d408581aa008462c88f711f20af44ea88f5014223cc158808501f323bc077c8f313aa23d40e58964810b23dc15e87db12f60212050c9d511ea035447c802111ee1bc462c80a1057a050c31086230b0e14cc4ba896508f21f6c4bd8a990da9008601080a105fe260424b84da8043035447c82bd13aa23d4030889d028603e404588b1041e052446183f300420a3c4c083fb07ee23cc46986f50a76254452887dd0fb61d9c4bd875b14ba04444cb89a5141603bc1948108804307a4010868f11e507a624b83b30d9500864ea88f50c020ac41ff802111dd052616a8ba48043275447a86f500c2227410780210b7a1a4451281530c9218c461f40f993aa23d40a183f507e223cc46986f50a7619e43ed897b16fa008206ac2d905c60b846b288c3001226fc4ea88f500c2227447b807b0fba035426c40f793aa23d447986f7124223bc332864a81ab275447a83f507e223cc46986f70a7619e2050c9d511ea018444e81e905e6028407b82d905c6230c00483f507e223cc469853b01f223dc37b808101a903e634e80f914bd03de15e89d511ea018444e814311f2082c47986f50292008c3248021121618c43518b7d056203dc461414991f2275447a80a1041623cc1f181f9057a018444e881911ee316415888ef06d222c40a481cb8a760adc4694149841e1bd40a18a510fba1f8c3ed898f0eaa1f244bd875b16120f2c3078be7134a04442c8830681f3072c36240a1841623cc15e89d511ea018444e8143014223dc0118649004226fc48586310d4631b42de88c30dea0ac44ab80f7842223bc3ff83690c961d7c4ef88b0814307a4298820b11e61acc0f482bd00c2227447c8c59040e028408f84d88143275447a82b111de0da445885430dee02143ff875f134e282c2cc80a30cd6009c21f8448810b275447a86f702861b5424f84d880c301841a188f280c317fc0a488b113aa23d4050808511f215b403088ef043a25943ed875b157a028c4e840618142021447c89d511ea1bdc2b688191242170429a89a701ee22c410c80f900c2234c25788f081ef275447a808511f202842b686f712421f6c4bd8acb0bfd021605085fd080223c404288b101ee230c2ca806911c2199410d88ee84f3199413c8ab1052a1b9207bc0851162028420088f10b1217f44ea88f50dee15b440c80f711de087433c87dd131e1aec14789910cca18f42a2827915620a562fa8008810b180410c8084843b275447a853b043a234a07bc5890dee248429a80fd0b761f743f18975131e1f243d883a10d760a54304841301ee094a2ffc9c5118517f64e287fa8143028447b456d813e02321a1c349166a261204ac2530c11023644e89d511ea09a445881430ada02342e188e1012a017c46182d31492267c47788f30a6a0d0c469833908a233ec4e587e30fb623c43d8897b15f223e41be85c112da25644e4851d095a138c0ef815a8687275447a8269016222c204ac08d0ada1f743fe809505da0d0a04ac5c311c202344ea88f5012a23bc2f380b111a5179e29c8cfa812b170c47089d511ea05a42ef88d30b96025447945df8072152460d8a6f038e01222e5c53b19f50d0e4ea88f50286127c6b288f90da21b542dc82bd133e23cc21d85c1068623ba2e1c40d0f7d16960ef851c811b275447a86f70de20bb4479808d11f1166e46982b711dd16664ea88f511c219ec22888d318b6075a174c26b11f2291c174436593aa23d437b89210fba263c29a88190b82274c5a583a106c9165633380688ae715545e143ab87561fea046cd65011915b6359883915f2) (ReplayFast.packedGroup 6 0x9920b0c69308c903464ea88271196241c06880cb02c1045e2768b55022d085625a8020832315a40c8856683d7027405741e9861606fa0edc3df0e71072e35682290aea19120dcc3b91a5d04d6251889a8157103c356814918a60e3c243848b08ee31dc0d080ab051619045b941338d5204cc09a847f0db1063627d822682e32754465416186fe0dec0dc414789f6300203ec07d0a29049627786fc821308540df40fd8cd6149a014cba3005103be34e8bb50cca26c46b9408d83be0aba040c2c917c901d60d48d6080d3020429140618b821f6c4bd87e30f620ebc2e0837d0672272402ec51d09c6056a00bc199002e092202ac1a709da24ea01fc47f05190086010803f0156017447989d511ea015447c86f5004200fc1ef849f0b72050c03088e1089a17ec03486d10ffe269c2e5857311a501a634383f30b4e3162030c03f0042009c0f582fc80ab008401f8d6503d61b8c17e403f80c222744ea88f500aa23e401f808d04d223dc4f788b0807f015447c805d13aa23d4479803f0dee26fc47b403f93aa23d4030889d00ba23cc03a88ef12421f6c3ad87e30f621f7429a805511f200842dc8143103226fc47b805f1186165422a88e111620cec10780ef0be217cc004810700d2189c01f8519067a05642ab826680d3008402a88f900c222744ea88f500ba23cc03a88ef12421f744df88f700be230c2ca88e101de17c42f98009020e20642dc845511621f8c3d8853514e2083c19d87db139e1d6c3e48755131e050c58483cb00d2234c22889c90fbe0ce43158439050609cc07bc59117c501a602a88f900c222744df88f700be017447985af00d103be02a88f908aa22c44df88f700ea23bc02e88f311e2346410d407580aa23e402e88f30042275447a8061113a17d413c85eb0d0e18ec6368a4711e223dc10882930b1215b437b8b7701222c0c62f405580ba23cc01085b913aa23d4030889d10321bd4077807511ee315c2b680550b12164c2c888f109da03f408480f702c205c447785ed028e22c4107818d025e04944ac87ff0ebe269c5058a51014614ec55188d2831b13b4076829b0092264c4aa85210a6604f45d6850c824b017403a88f711e601542c488f109da275447a80ef024a14ec4db88d2824b018401085b900ba01d447b88f300aa162447884ed01fa275447a8c570ada04242c9859101ee058463b817111de17bc0e086f50cf21f6c4bd812482e315b402e88f313aa23d437a80210b72018444e8143103214d415889211916264c3f187db05361f244bd812f0e9605c445882c903da03cc306417180ba23cc4ea88f50dea018444e856d12421f8c3d881130a6a00842dc81431032090c4a681f311c202c40ef8bbf0a390586077807511ee0154030802100ba23cc2c488f10b7213b409c80fc824b16e44ea88f5028617b4004814711620b240924147844205c2092c125083219ac6104139808e011462d813909a503de077807511ee015403080210b720174479858911e213b407e80f70b22164c40c847903ca134c5ee80ed022e011c09cc3a718e22d1c0744117928611ba084c9d511ea0af40a482b10bda23ba07ec56d11e6275447a86f5113a2064461805f0a961ff4528892107d214cc29d88ef1162089446940f78ada23cc4ea88f50dea227440c86ad1186017c2a587fd14a224841f4853311de342c45840ef8b0e015447b89ff0935032615e8b7c80ab017447989d511ea00842dc8061113a015429d85350b350156344856d13aa23d437a89750cf21f743f187db131e1f244bd8b090d760a6c02a40ab83ee021608f83df00110176010805d0c22184c26d8d0909b2016453082fb03ee002202ec05d0bca234a03dc59d191d017601085b913aa23d4030889d00ba14cc29c88ef0416178405585e30c4a23e447b852d1186017c3fe836b12b1017602e82c111ed017603d88f1004216e44ea88f500c222742b683ab010a23bc2f0853d05ba23e4378805c8143083c1cb40858ada00844ea88f5010a19f44b2845111f22634470408589be0eac2b680210b72275447a8061113a050c3ee87e30fb6017c3d8897b118628b464b851711c20cdc17486f1191625bc08981df04a101ee01085b913aa23d4030889d0046176c2ec85dd11ee23e462c88ef0ada1bc429c805d8cf2322c3ee849f00be230c29684d8804301744798021133d017602e88f7010a124c26d405d8042275447a8061113a206435986f7019201ec47c8c5901ee1f742a5898f0eaa230c4d480a116120172050c9d511ea1bdc2b680ed05361af435d80f50b0e08dc07482a5027a13b443f850b159e1f4203dc0c90042275447a8061113a004435282bf0142329c3ee807b1185017606489d511ea1bdc359802100c2206462b80f70fba152c4c788c30d5a26a4077858709da15ec2be80fd0d7a0a3c01e828704520c3c188850b02fe0bd201ec1a7034200f40048387071a017207ec8190b220792077c98f0d66315c4ea88f50dee1ae423c80e9032901563598c5713aa23d437b814310322f444ac80ef025e03f43c58055178a051a077c9d511ea1bdc2b683a106ca181c0e588ee8193275447a86f711e2032407b87dd131e1a0423c80ee81fb044c37b8143021604bc0cc874b01e60efa064c8f10b121acc68c89d511ea1bdc0108061113a23e42a2801101421f744c787b700f6))) (q (q (ReplayFast.packedGroup 6 0x1924647863b18dd01362c3809b009a011402383fb092231c426883bb17ba0dec1eb8398809b161c04d898500e60734427804c8137026c4c240cb98b6049a04dc1af065a1a3c0db858d0b1e004c20781ad13ae161c1478c77166a05c404d80bb00be1ff411380cb0c56137c27284e70ab6158c2b080ab048209bc13889610ed60fa43ce86b508c5089e196868f036e2cd405d8c7702e2017c3fe81af042a0dec1c78961084e213c51980ab01c20c42065c587019625841138d650bd220ca137c53d0a05089e225857707ea073411f86e881970cb434781b7166a02ec63b817100be1ff43ae809b051e06b44eb8587044e032c24f84a3022e103413780a30892111c33589c107ba20ca137c1ad0b02054c2a7820b05ed032e161858d0b1e09bc41286b50195103e2c3823906560d0c0db8493133110262788a40880313bc1928504872b08944fe8218867f13ac2a18c6883cf083c0b8800f0359033e1bb83be81971a442e7855f019e1e94138826d0196079a137c6910dae30a43fe84090ece09bc19f826c855713dc15540cf8d22173c2e8855d08c2033c0658306868706bc2c481328627111460a8bdd06260fb462d42b3838615f213dc403068503be13d80ee840b081400440ef872a267c1ca88a3080203bc4ed8a8d0566004468480088803228c05d81010a760adc44c439585c23594433839507ea135c2a38984872b219c1708d650802226405d88a30a7603bc6848b710b8903be05d89db1aca226c2078867072a100444f8899035603bc22888a1114e2c9c376440f93b6359417e82070aed0e5610a889b08060e5405d89db1aca225440382d910ce225c613869b0802226422885cb19da102e3ed84e1139e258c153440187e213621fec01d0b890e5630089bf052909ee176827b043d08b614782f8807f09ec3ee867904d21a7445d86cd091e1a9411687dd0cf2099413486a911561eb4149803e84f718c431e827b149600246848394807f08540a1863d0d0e162421584df0b7624e453387f10aa2054c0ec8729031e064c5fc8409081607ec405803e81ff0bfc07f80c087e7084461743a38c120e8c30641fd82862792079c0f303f90d2e009834a807b051c01e40018b120002177c4b905dd0fb6021851e87a3114c266439388a60e4a1ccc4530731008623a8020877f11b401043b988e20082072c0e500410ebe233802081b3036401040dd81ba0082071c0e300410eae25b8020874f12cc01043a1896200821cbc48500410e462418020871f1204010438b871e00821c3c39100410e161c5802086ff1074010437d882a00821bdc40f00410dae350802086cb1abc01043638d5600821b0c6b300261af214ec6930539064634b8190869720b40db40a184d2028208ac65302290d0e1ac888e867b2dfc0b84337997e04ca199ccad12c100f6356803c8653153c675431f8ca60df2000c6f700010c562e0870e8623196463f430f8d26204a0eec40d03b90c0e32a8aa8805b006c01642bf8d4a0afa17dc63506290bce2068c4c85df103417742eb80b20be2174c5550e450b9e2a18d1485ab0b5466c42e389e633120a3c6ad028d0ace25e8d3c854b19ac6bd42959a5602ea146ccf3022d0a2e5ff8170850b2f7c05542838fd2046213fccb112c1098e13f80aa82cb24640d64101923602ea06dc31f167502d605a8101083224f4491802702ca328c13181ef03ee190431e80db06261612131c66f016a098a13ec5350a3109ce34a86d481fb13cc07e426793aa2bc2047c9d5011d09964ea83628137275404d400793aa001a130c9d518a9096e4ea8a3c84b327546a9424993aa344a11fc9d50ee908de4ea8468844f27545a9422593aa306210ec9d51909086e4ea8c8c8433275457541f193aa27ca0e5c9d518e506be4ea8906835b275445c413393aa243208cc9d511b5045e4ea88e88177275445240b993aa19c2055c9d511fd012e28d8526807f06fc3a6400f8cd20884173826105ce088435484b5001e00fc142400f809612d4354822105ce003c0f88b86801f218c0d68043001d012e11084b505ce04cc60540138026346425a8472802702e4192801318b202ac0258d7905d606bc57e850b029a02e462d8bdc8173004c0258c59015635e417580b9047e08a43438b4d01d202ea05cc013009631640558d7915fa1a1c08c80d701be045c0d480b9168e0e9c26b41af8c6618fc27d84f901be072a09bc22909f900f62be803d0af502ae055801318b2012c16c86ea8157004c0258c590d0e2bf4276857d034e3592042c18b0f8100ae0a9818c80271a1c25a8b8b0056004c11480e5035213ec042858512760e3c0a44085805612d45c5801301ca08a407180dd035e04dc5a3846b09f6281c13e80490012319442f402b802612d45c58687045200ac1458a69034210742458264805700ac25a8b8b18ee0e2c4ad80aa805712d45c582290d0e00ac1c7857902920a32015c4b517161a1c042847704b610740d4802b00b229a2042c687096a2e2c11480851312122c199408583422d3414581f703a2160c31f808508ed06be25a8b8b0d0e06bc10c80e4835f119c25a8b8b0d0e06a40d7802a8027004c05584b517161a1c10cc0e301ba106c1c884f9026e32846658049070a0022055c4b517161a1c10c848b0156121c1a54219883a12d45c5868708ea0e2c1c8822918ee) (ReplayFast.packedGroup 6 0x12c02382e9040e301401e81630f4211e40ee81948097150c5aa849b02ca012462e83b714ea01162a181dd0849007e01d80bb02ca04cc112827f00ca161c0228043009607e4062821d0b6e06dc0038189022e2f640fc8039030205f40bc8119058a02ac2e08537003e182414987c302e225ec0c68baf05450b16276823b196501b62518403067201b20c4c0c5036e004c01d822504fe12e417780ab0b82062415e82c302e231dc0e0841903d5062636987a1100211e43e484d307c6182a003c1330b0e1ab41b1856f000e05c4161805f05261ff44ec801f171a127c0558187022d031603380650c922ea4669404b80960ad417f404b8076011405d827f007a010c076820f02ca04cc4eb82250b0e004c10e85b7036e012c29985550a86046405585c10da61ffc3fe88010ebe1ebc4c787c91612182430383e704a6056428e8255065e0ce405181170972111a025c03b008a02ec13f803d01da275c11280670312045c0258cf50156046429b85c106721b4c3ff87fd10021ebc4c787c90a3a2c24304860702b20fe2025c4ed0086012c11d8cc0809717b408b84ed008601945ec8039058a1ff45c6839706c60e2c062804a858b17b44c789d308f2134c1e7823b15b5062603384b902f617b40c3417b99ea02ac08c85370b821b4c54087a082cb082c2a7817a807b0af416182f518ee05c201dc03b116e082c2a7803d117a036e22782fd05c205ec00440c58c6a0efa061c4eb13c500f60d6803d11761bc401d88b70a9e082c44a8143133e0bfc1a482bd18ee0314455805f0ffa0384139403d8d9a00ec45b820b133e01ec17f403b835a00ec37b86f5117626fc45e403b835a00ec141853b0c02225401e88bd13b626fc00988bb018633ec1fe828c818735943ee87e3131e017c3e488ab05b20be417e801103f206242dc8aa0807b00f401d8283035a14ec0a188950186004c45d80db16fa256436a82650b72170424f84ed1166150c0b287dd00be22ac3568187051a128c0258635159e2a4c12e81c3809203741dc404b809604a43f3837f04ba0efa0c3c543054a19ac325816308320c6a0b2c03b050606b467d8677051a061c335896881b7030c45d81ad00760a0c29d88950ffe1ff44d3805f19f619dc455828d003a071c0f58b6105aa05240c3802711660004132831307da0f6456740c3835a00f401d82830a7618040a1802304ca2df43ff89a719f60a342498b0709aa136c1968c92807b00ec14181ad0a760af401e89bf0c92008c669827f06d6099417e84970dea16f410180c301b619dc4be859e807b06b445d86f700260af401d82830a76180444a803d02ca19dc3ee898f00be22ac0e182f885530a3400e81ea854709741bf827787160e9c1df41c3835a22ec37b80130c020a3c35d8587055213b40cbcc77038e0cb407481450a1505960d6803b050622540b28451003a17140f5827f008e2d8463b81d111560cfc02f87fd015900f60d688bb0dee004c15e803b050614ec3008895093e044c01e8cfb051a00742e2827f03d606c4023814d16c20a3c63b81d10386309c455833f024a0b14459800104ca2b4c13a8479071e108c38684a701821fc43f5805702ee2bcc3ab89710e761d1c3958123027e2c840cb427589a60ffc1e681db0afd07ae0f58c70838f0a7c1508c70807b044c0d688bb0dee004c15e889510161f744c7805f161222ac01e88bd059e08543b885bf05f204bc1cd8c76807b004c45d8895035a1bdc3ee898f16121f6c4bd805f0226050c01e8bc501e60b343b78748807b1b3c36688bb112a1f7402f88ab0fc61f24089849f035a1bdc15e803b050614ec30086090c1a161c15483e5055e07540ef803d02730bd409c8c76807b0f8c45d88950fba017c45587db12f61f8c3d8898f035a1bdc009803b050614ec0a182070312070401e88b30a3a0cbc19c828d083208ec222403d89da150c01e4189851e286c35e403d8d5a07040c480090bda00f42bd82870c6e0f520c4c137082e167c12e81cc830f059420681738cd6009c177802e82bf0e141df407b93020ad415189ad1aee0fec13a82771aba01ea06dc513160d031614781ad028611e46b580591176187c3788d6e8187059401384d4807700ec01c80c50186057c2aa80db030e0514666415f807206241fb80c506da071c55d403b83120fc401c80c302be0024059803b06de0d5c0b9403b8072030c0c483f102be0024188854902c60dc418e803a862300e4061837302bf00e40af41898072030c0c4831102bf018c0af8bd915e60d1406d43118072030c188811d004e2f62188c039018a0c441b783738aa605ca1b7c03900d6058c1a3803b17b1062601c80c50312081c2aa868306e6061c1ba8049028a0c3404c41898aaa0622188c03909a6108c1b742f7871e0dec57442dd894625b2034c90500d2231a16dc555056e00e41d2409b9176003c466404d8b0e013404d42719aa20dec08c85cd0a6e288c516426f8a9e0b6a102c36501ca0ee2026c20518b6082417e8205009a316c10485870116153c54d4205840a135212ec391072e0122102c54f009a161c138808b04ba09bc102427187ea0f7c30e426f898235d4419425d89d60b743368457023a09060b4825c844f0fd41d384d6839b0d9407183ab050e190c1dc41278a9e082c54d8149133d01362c3804d01370d0c0db80738926)) (q (ReplayFast.packedGroup 6 0xb0c02788a70de2004c010800700b2256441285b915c2127c2798187113600e45c6876906f60e3c1b183b9018e15f202cc03300420a3c3ff8039081a19ac177802f04060bd40fb89688073269c3af803b04d233c410b80ef11520b0c02788a70de200840a1889b0b960a0c01c8aa317b2028c08e825502a6177a027c033051e008e00382ff0d96081c5264021807609a407788a9009e33c437a8ae3113e019c01080490046004c60d809d050601643f187db0f6225ec4e7895704960aa202cc5e718b63492011c05900460992010c03b04d203bc454804f19e2227c039802104c901ce01184ed007609a407788a9009e33c437a8ae30202227c019828f100e050c00988a700e61f8c3ed87b112f629c456580810da2255c44b82bd048a0b2c0e0827d0a3a0f140d184e1065e06fc03b832307120c6420c813506fd01ce01d8269113e013c67880ef11521bd449a80670ae60cb41418c5b1a59019e01d826901de00cc1478007040e05340e9805904ca05040d08125012e0bd40f786dd05e1016601d826901de22a40278cf1113e00860008021114d013e0758032805f009c0174033806600ec13480ef1152013c2a7854315c5013e019803b04d203bc454800708021024074809700b2013c5714059800e00cc2dc8bd2809f0cfc5bc4033807609a40a18007006614cc33a8401081201cc0748097114e01642134033807609a407788a900661bd437888a30582229a019c0330fb625ec3f187c90fba263c01d826901de22a40a1800707d2225c53b8013114e1b444ab8059093e0af4269899f07c633c4672860d03f204e2019c021007609a407788a9114e1bc40a180590066075c14140338076050c1348021114e03bc45486f100b200cc678801306b233ec146801d00ce009c25e80af009d016607788a918b6081c02c4067800e134c1f18a65098e07ac5ee8a3b008e025c0cf827480b311e462d8a0517ee225c15e829f05e9013e01d826901de22a401088a70de2013c23c8c5b140a0b5444b404f807609a407788a90042229c3788cfb003a0a341ac80330026050c027804703d5013e0ea8067100e01241ff81b105aa134c6138897093e0e841618825140a276423e847b0ffa042c3b3874114ba09b4096845b185100ce010803b04d203bc45488a70de2050c0038239133e0a0c15e8cfb17ee0a3423c84d5004e07dc1374021800e01ca00fc0dd14d204141bf8099070e0082003c00704460a0a003c0070b5a26ec4cf8c5b01ce02ba003c3590076001c134803304ca007c678804f0b6a16cc1ff8d6c809f03bc45488a7189e000444f854309d60774638820703a230140e782f502c60c944d7811b012e0302019c01f0b2e16845aa85a3183602741ff8c5b015e13240604007800e16b401980070b5206dc05e827f003e02ec01d82250b56165c009820b007a26144cf814902e2017c3fe805916ae1b5c133854f03ba0222019c49f0aed001e0b281b7017a08740098133044a09fc05d801f0b0e001c0048203008a1ff402782f5057a2df40198b55035d013e2c380bb02ca004c05e821d036e00ec00f80070012080c02287fd0266089413f81d1009e05c415d82c30065013e05e8165043a09fc2c381b700b202ec009801f000e002410180450ffa04cc11282a118ee2d541d980d504c901164c7805f0d7605c4147894880671b54369849f0b7217040558543030e25a46878167022e18d431880390a56128c58f8397077d001e01d80bb02ca06dc05e821d002604cc112827f041e007c2c38107023e001c1478a7d0fe21fac3af897b006616845aa8c7701f605c4161816b04e6265c56589a5093e068c090873d01462e8c12a4033817a059410e827f0b0e06dc003828f14fa1fac4bd81d100b204cc11282650b6e28641d98a98800f00ec00f80bb017a09fc112813302ca004c10e81b7023e018c5b0800716aa01241328c5d076e088c022817a800f00ec05d801f017a09fc112813302ca004c10e81b7023e0bd40fc80630b0e313c00380330ffa035c01380c91886013a06bc11701b20fa42e68171072e0732019c0bb131e017c4e9817108f2035c01940d981da041c4eb85c10b92171c05581b501b21ff44c7805f1612274c0b8812f08f211ec0e640d98a8616e408b84ed01b20b0c367817101ae307414381370c6e204432583470a4a05d428440d98daa2e3424f839701b20ee4082812106fe02fc2a6411f820e083c2c382bd0292047c0b8805f05262f3c5a8816b0ffa27643f88b7d0da626944cb8acb0eae06bc2dc8177036a02ac5aa87350e86061c0768b2d022e08d42518ad482cb007c24d85b3056a059424c82ff04060024619811b15460ffa0b2c5b319a503260598aa2817b007c11f80bc818b17dc4b440bd85fa0bac1bc401f803e12fc2bb804b840e074417f401f844a09fc0b280650076007c1348cf10dea012c45380af16aa099411180010506227c2a182ef03ba226c63885cb040e07443ed82f512f60322057c043013a02bc5bc80c1017a03a2025c5b30189007e112827f02ca019c01d801f09362d5410e8265009605ee0558b550296126c0db80130266161c11181190a6e05f463881b9040e05ec27f803d084a11e43d0417d881a09c408b417b8156011c1038c05007a05ec0a9849f0571012e13f816516aa052c24d81b7043a00ec11285870a86) (ReplayFast.packedGroup 6 0x23e33f87db139e050c3bb88df11da0cd42508a8480fb24445c688e680e301c4611887280f701f4049403b8d2e156402689d70ace141c2b440318b9622fa011c38b077d008602f82c30ffa09ca003c03b071e008c00388330042008c4c2803b042a267c03d81b70176023c63b817100be1ff400982bd04fe00c40f885b901c21b5a047c3910c9a089c0a4403b8046082c010803b036e26144cf89810a5e01ea01dc0210076023c0b8403b804200c408b8007007602ec01181f10d1a222413f84a300be1ff416186d70b7220ca018c023000e153c018409989ee221a047c023000e049a039c05f1861008e1118022806706842908149075e0f1a011c033000e008c4c08d770a262662011c0230067008408c8133007602ec1078033042a01cc132808f05b21aa403a8279151a1eb411b80ab022e100c588408f804200cc0b8808f05f20bf43268207040601240088d65020602645f7408f804200cc11f808f013312fc1e984d8811f00840198099006600840db823f097e2dc41de82bd00e6099401d83cf09aa02ec02f87ad009a085408c8133041e11e42e2811703e22d6404780ab09ba199454f4099847e12fc26c4073804200cc00382bf00e6026411f8c410dc20f3426c409985f20bf43268207040601240088d65020617c45f74073857e18cc16c807280eb1aa416c8279151a02ac5ac811680e701cc03a8d6505fa0be40bf8c770512142a03ac4ed00e60b646b282f918ee0a2428240738d52069c2f9857c80a31aa416c8a8c807b29c401e84e1037d00f653885190a2e05641564033804204cc003827f006617040558543008a0cfc62d4033804204640998007006611e401e85330a6e02ac022c1dd084e0cfc0e4403d806611e410e822504fe00840db8013023204cc05d803d05322c242c987eb14ca25ec1f18a990da100f623c822504fe00840db8013007602ec10789d7000e01cc3ff87fd10021d7c02f87c902e200f405486070c1a01342c881f904a613b402c82c903b209540518bdd032e08ec06082f50c8a025c03a8148807b00840db80bb04fe089403987fd00be05c440087c90ffe1d7c23c8013000e00ec1f183e507ce00f404c8bdd09a608a4022804d09da016435681970cc608ec54880270c8a0f4407481db028d011624f89d702a21cd409d805f0f32083c30481f904a6011402882c903b2009c12a81170146100c05284c50182034c04b8161024607a204cc02113ae079201ec29b08fa026401e407388f200840db80130176001c01d83b50da21b4c1f4849f059605c4246849f057a02bc4eb80a900e502be23c839b08f631dc1b28b6104762f741bd8c0f040902a614d847d14ca0266027804c80e704bc0da84a703c9019e1da86d103da1b4a01ec6bb14ce1fac4bd83b50da603cc165853e8067008408c8033004200ec0db827f043a08940998007007a019c29985370c0a02ac51c840900e5019e010813304fe089410e803d07ce0f940db8013007602ec10789d7000e02643688a7f04b61ffc3fe81af05320a6c3d7879900ce04ec0208a7115821e140ff87a681330084099827f044a087401e83e3007602ec0db87cf02e2001c24f84d30132027602c8c5a80cf02ac2a18066813300840db81330076099402686810f421fc43f982450f5e1f2412486090a8601cc0fc807e807b0f9c1f28021007602ec0db87cf02e2004c0038365009e0994026868114fe1e843f887f3093e091c16482cb0f261ebc3e487bb0316015c12887850e9e2d6405585430132066c0fc81fb007a01fc0d9839106fe033c1d6409986be0d74198843d070218ac2b34033804200ec05d81b704fe08743e78171044a004c08c8133000e00cc2998537015613ac0338265009a1a043d087f3057a1f2430581f9032e0bd203fc14502c60612033c0ab036e1f3c0b88013041e275c2ac804f16b601dc03986d104b628e43ff87fd05320a6c2c8879902a2010439a806680ef05140b1818c80cf1e14055807300ce045c201845d08be1ca4185838309d2014c00180d280cf009c0334073893e128c08b80678832105c335831a80671f3c0b889d7183e0134027805900ce00cc3fe8801131e1f2458786bc80670ed436884a9094e00ca033cc1f009a13b43e781710d5a16242c98591041e275c15e81490da62fdc1de87ff0ffa200414d875f0f5e1e643e4812f02a204ec020860d0e5a1cd43c2825303b2014412a8d5f0352019c2bd85ed0156055456081ff037e0e0c03f846280cf0ddc1c6807701a602a4231843508c10166103829f03422f6a027c4ed00720524027829f16c1013e356825d009e0e1463b801f0091013e3568ccb168e00241bf83ab077d00e6356838b07da2d1c1514033983e164c2c88057036a1d3c09781fb0536122430640318802102404b8030804b127c1df402180b20a0c01d82690072225c02788a700260084019828f01de2614678806705ea080c012828d003a05ca012c033051e261401d826901de00840278013114e00e444b8059050633c40338b6118b60bd410188a90de211442e587db12f6273c0128365039a0024217806503b62f640c0817903ba14ac1978b1f07b614041df40678a7622a437882bd02920bbc44d84510b9607f43ed849f094625ec1bd8365071e25641df838b15c1016615b8020807300cc14789850076085c13480ef1152)))) (q (q (ReplayFast.packedGroup 6 0x4fa061c007009a227c44a88a3112e0b0c12a40b386721692050c4ed05a6088449d81a10d5a01242d08391065a0e1407c83ba809301242d8404d841601341a98006813708dc62481ca811708540b0818102e6100c26f809a80c714e4124404d809a082c2a780da809b013410c8063043502260508158809b013415b87650a7a13ac0ee89851ab60ca2032c4a30041018e29e80c30cd613ac20680630bc60024294808903e9018e206866b0a7a13ac25e84d50892316c155811b18250136093806502e205ec05d805f0f2202ac4b0804d00c60a1411c81190166045c2518403067211040518349041603fc04540b3897a018c074406f80be1f74141896480cb0134032890302d622a4467805f0fba08e446f85390cfa11441a488ed003a02cc0f5831700860ca2032c04d050a019444b81790de2227c11c88990a72097c4b2889b003a1f6c25e84cb12f60d2426a8281092a13b41944065809a0a140378063047201940b9816504be058425e80e98692135424a8c5b0412022e4dd854f065213b424e406584720194378801500be1f744b28533028e098c4cf853901d2022c4564147852608e410884bd09aa11e44938213027a0244151406f825a1bc411c82a90516259425e87dd09aa263c23c8c5b052a0d82026c1b102e20a1405d8239023205ec02f87910156258402681170946100c19c8441051a028c24a89bb0a9e0a240608401012d013614280bb04722584037840d02f60a4c10880ab147610945ee89ed01220cb41aa8393046206943ac87530eae06bc02682670f761fc426f8699028e116409c41b1850a08e40d8816b02e6059412f8161047a08e4037c54f18b6082424a89bb00dd06c611c823d08f206c440388a9113e225c44c86f10a72096c14785871142177441941b1847208f40d88903119e237c02f85390fba19f422888ed003a316c04482090a9e01be62d806f19be10043128a9b15e6133c4e08446836308e411e8479050a1bc414b828b04220054149870d124e098c11287eb027a14e424a853311a2257c20184dd03610a5e11c829704790aae24a895e8553231429c88be852f1bc423c829704220a4c4938213044a04f4048853305450a0e29c82828547103424a8c5b12be10a44dd82090c66189454d84cf138221ba14bc6f108f2231445f853918b6089414ac20914690a3e378896504b608943f187db052e1ec44bd85d505c908f6142823d0519097e29c845104be2fc2146c4db07ea0f4426a428b918a230445f8129143a179a0d2c00909da165c2ee8ccb0afe18c40d28840847b103411e400d80be1ff43ae8211058601cc08881e100190a262a78408850f303c0ca4285871e0dec11ec54f047a2f74638808919be130a11ecd5b13090286050824f047a0664253818c82b30c9c085847b02b101be206806f101a3222141c0e9115902365e48a15011a20c213fc2d31455069e35684f306f60e3c06c82771a9200240a48ca7034e09fa13bc36304ed09fe17183870c8909d629f80f281d3017c3ae80730a220c0a009c01301d1038600980e081bb004c06e40678026019a138c013076909be00985be8143004c050426d80260c7a132c013073d0986009841084b7004c4ba40f3802603ca12cc0130609095600982b08017002c4a2424f8026110a006c0130019045600981148493004c2b8424780160c82122c013079508fe0058260846b002c1a5422980262b02113c00b04b10896009899283c7004c0f1421d80160a5210bc01313b9084e0098b04815b004c0564205802632420fec013144907ee005828a83f3002c14241f7802620a20f8c00b043907be0098c8a83db002c42941e9801619320f3c013083d0436009810c83cb004c5e841db80262f120ecc01316ed0446009811083af004c58441d380262daa0e8c0131721073600987ec8393004c32f41b980261e1a0dbc0130e5106ce009862e8363004c39241a98026294a0cfc01312ad065e00585b68323002c415418d80261b420c4c0130da5061e0098462830b004c2324181801624220bfc00b117505ee00581b682f3002c45341758016243a0b9c00b120105ae005891682cb002c46e4161801623aa0aec00b0575056600986b8828f004c2b3414180261aea09cc0130d7d04b600588cc80471ab41c7813700460e1c1c281a7025904de1bd838f06c60efa09ac00b0422083c46688bb001f2be4007412d8452335a094c45117e1049e4c2834918ed026e009800b12121f743ed879b0d32083c04d412380262fca090c0130b2211ec4ba411f8eb625ec161898b04e503661b280d8810b004c4e7897b0806128c2e689a3022a078c04240b7816e048208ec9a10bf104260438006820b030456480a3049e06b2081c21103cd03ee00984ad03fa043c3ec40f580260a6c4c980f512a1004e005801281db0e5410d40298d2a2b2c1818abd042e0b0c014402380460ee4071800881d71bd45f0893501622352074c89b05ba227a06bc0d70605039e0528b8e81c30f242b440dd958215ac3cd40d981c60eac1dc408d8226023206bc12b02b903561d180d48093037402440d589ea1832042c0850bad033e1bf82048193150c09440c78426042205ec9d7009a06bc2dd8190815f19ac30b8449069e0aac579407d80fa2e3434982b111c502a645483e1113501c62068667097601c2049c3e71695) (q (ReplayFast.packedGroup 6 0x127c02480d501d61f744c781d700aa0a6c215837b004623ea024c2d304420d941cd8c77009209fc0a681c5071e067409280ce80ab206c097874b01b6159411082d300360d9410a814312ca1f8c3ed87c912f603cc0cd860911f6161c276803900b208ac1c28048808702540f7401b8b721b7c4d4805509da0dfc49d804303420972001c069009e09ac00b81430a6a24843ee87e30fb6263c3aa87990f621d6c4e781d700ce048413780a101b20064085813b01861e0403d84030676031c06e81e7019a000c00c813b018e0544395814f0e7604bc3b8826b028604fc11980790f6a006c16d88ac81f30b6c46f407b92421f744c781d70a6a04841378755003204ec13580a10fb61d6c3f187b111da22bc1078a7103fe079c07c88e51af2041c10781510e56053c39d812f0ee21cb40a1813f137a2bbc00dc07b080a0b4200cc019003626f440540c380ce013c034801704d602842dc85bb01f224843ee898f04de14d409081d7025e013400b82d7094a09ec2dc804f01860b643308011194e088c1e040f991da239416c83c3057d036613580a1001e036447640cd8806014c25280cd0706061206cc9210fba263c13781d70a6a0484007882f029e1cec09d812f08061f6c4e787e30f621d540a180c30676031c06e8003027e08cc03c80b10f6a237a061c04d05ae129413d822311bd028649087dd131e09bc29a812103ae1f6c4bd87e30f621e643aa81430002170412a8baf0eee06340898815025e042c0a7813b036a1cbc3c0873b04ca05540ef81ff04fa04fc31684e1045e08cc1c186b70219019e10a8069009e019c05c836506f60e3c1434067802e013c034806712421f6c29a82d3042a23b4026837b071e2ba419988df004602842288339093e16e4585406792421f744c781d70fb625ec3f187c90eaa14d40a185c104aa02741078081048a2afc033859104b60c04303409d8286000429a87db12f617040c68113093e0af43f187b106f60e3c0118ae911ca235c21081df00c101a600b80c3013a01a4459804f00a2240c04a80ad841e2594090877701ea1f743ed898f12f61d6c0eb8be7049e2b1204ec04f018601a400b89210fba263c13781d70fb61d6c3aa85350242013404e840d038e088c20681430196171415e882f117a053c0a8820f0e761cac126807b02ae04fc4de409d92421f744c7826f0fb625ec3f187c90a6a048413581430002170412a8777031a127c25480ad116a0abc13281230b0e0f8c04e84d2815b24843ee898f03ae1f6c4bd87e30f921d5405640cb881a2d840f5403386ca0a7c01981c1019d030e07f804e815b083c55f80f680d32534027c01702860134034880701de040444f88a90186225c4b28ae304aa08343f187db057a1ec44e7804f11360dec1c78ae907d62262027c069002e03bc454804d02022b8c0f7849f12ca201c44b820d009e030a034c069002e050c05680d91242032c3ee87e30fb6309c3aa805f0f62273c114880f118222ac1538223117d0366462805f0fba19ec11182628197090c0348017009a248406587dd15f2017c111833c815b01a400b814301b202b445988c50aca238c02f8015058600843ae8433141502b66138215028614d449080ad019603d43ee87e30fb6263c3aa805f0f9225ec3ad81d7101e233c0e8811101ee17045f382750745036610a8243019623142b2801501ab02c413140cb828614d449087dd0fc61f6c4c7875500be1f243d8897b03ae203c46088cf04da170412a81ef095a0abc0ed81df04fa1474316833901ea0352034c0170196036403488c500be1f7433c809584463372034cc27009a14d4490812101ea1f743f187db131e1d5402f87c90f6225ec0eb880f115603dc467829100d2104c2c485bb012903de29a81430b822f9c03340d98196005c06c88c500be1f7433c80db8162337206cc143009a14d449081210fba1f8c4c7875500be1f243d881d704de203c06c88cf15f20b7c25d86eb00d216e40cd839d127103660268001016a01a2065c42f002e050c10a808d015a240c459800d118902b661382150286013429a892101ea1f743f187db131e1d5402f87c912f61d6c0eb880f1156233c5f380ad049e170412880f700cd02361d0804f86fa24f2021c0d904ee002201ac26b03aa015415785b9033d005e021804d114623f400b800704d202c467488d90cee1f743f187db00be1ec44bd89cf1192003c4a6891111ce0744094808d003e241200bc04d1146010c33d87dd00be232400b891105b20be417e829f0406032a00fc365009e168c5aa825d0542007a00bc04d1146010c33d87dd00be23243ed89cf0eb625ec3f187b10efa1d5447e822319d2236401a88b7048a020412780db11ce07445a0801681b7013445188b7049e020407f840d166e07ac0e3805702ee2d8439d872b057a036a01ac8d91192090c4a682d3006a239c24f84ab17e202341bd80231209010e026804301f2001a08dc4ad058e09ca021c04d00de010c20682230b8a2442037c8e708a20b6c46c4043809a03e445188fd0286103411181eb19d201bc0238043040e25944648c7705ea1f6c15e897b040a2d5402c40ff86ca0df41d0838f03d6036426983bf05aa0f3400440f9816223642e1845111cd03a61be815e80cf04bc12980670c19036e02688b7041e001c0a1807b049a0cdc4de81570532) (ReplayFast.packedGroup 6 0x7741c78195019201fc103823a8017150c275804d0cda2e7c0b4836905ce247c64e813119660c346a48009001607a41b340118002143c0a1804d104601bc473867b002a1f743ed88c9131e25ec3ad8b9f116e006c04285d30021006e026800100de005446482b7003e150c27581dd071e00660ca8425008a058c0a2865d065a065a001c20f028619e407a87dd0fb6263c3aa897b0eb6075c00c800280270bbc0a48012800709c41278002802f000433582ef081a07ac01782010a86059c602401184de050c044400586ca0e841be80ae80071ddc09083068003013400181f1042a0004002816102f204d40ba817303220044003817f002e088c0b240178a6a1144031840b0cf900460088002800b013400181f109760134111800480070134000817502e605e40c88003002e08540078051026a001c0bf822302c224840b2840b00c5005e001804d000205d40b9853502f20644123816b002e058400d800702fe248412a81ef041e1f8c08982c90956128c3d881a3003e0cec53881bf0302101c0f3401b8002005c0b0816b000601340ba81730a6a02c40b285cb08a2272c07d87db0ff208d431480350301005e000816b009a000c0ba81730b86001c12a82bd002710340e380ca80070134000817502e605e40c88143025a08440018161002605ac10a8017000e05fc111892102ca1f743f187db04521ec44e782a6802f05840a180b115f2059404585ca80270004096800302c201340ba81730026001c0f682548027090c058802302c9000e026800102ea05cc2e1800702fe24843ed897b1596000c0b540058b8a317c6848b708003013400081f1042a1bdc00288e70806208c0fc821d0286004400388b7041e01bc1118ce911b219f43ee87e30fb6017c3d889cf03f625ac50682d904c2127c594824a802301340f8823f00210016026800103e2000e69d84bb09b20ec4333822302dd00060268003000e0004002890315f2004616f8a09001e0be417682071aca004408e815c800b00040018007113e170c4718243002e050c02680b101aa33a446a80eb0fba1f8c3ed898f00be1f244bd89cf0c52231411082d3000a128c2018b8d03c60152002c81b0286007c00d88fb039208140cd858b085612b40ed81f28003000c0038017000a03bc454800111420074018889b01de22a400f80b10026114444c401d800a03bc00b88a90006225c00e889b000e090c01180b11131008e29a81430b9611443ed80fb12f61754030401d800a005c07788a90002228400180b5000d001600b85350006001c0a1804d000a008c00e894d001e23b4201803901621f8c3ed833311be1ec44e783390f6a028c364899d02a614742dc8acf0475007600180070046001400b803700020b4c11080b1003a128c18a88d7007b13b4356803f0c6a00f201fca13155d007600088e5003a21fc01ec1c704ad00de0018031929a001a011c003002e14d400380230b8600dc3ee8031007323b40588cfb11bd00de003804d00be233c0588af9044d00c616f803f07de087a011c0050006005c29a80070486050c2e0802300621eb43e287dd0ffa19dc0f28baf166e12a446080b10baa23440cc8749006e0d6c01c4037837a03cc306403180be02c414540238b82000429a8243028619bc011805f0f5a1ff40f289590baa2cdc24f84a9057a284c20c8445065e00e2011c0b5118d00160018007009a08540028023129a007c05883328047000c003800505a6005c29a8243000225340188037093e00f467d837b0446008c46b403d8b821f6c04e897b033d00de1b282d3062a0dec1c78223038e2f7446b87cd03820392018c01f11c9001610a8003002e14d40038005119e017c3ee808d11da33ec07c40058006005c29a80070486050c00085c1000a00f402484ad0956013c33b843100621eb43fe851d0a2e25640ef80368063001c02f80b10061013e12181430fba1f8c3ed805f0f6225ec0588959117e02cc15740498b82050c0c687ff0ffa269c02f8223006100f6003804d11822394058805f0ffa079424f837b071e04dc2698277070a0ffa01cc51d0a2e00de095815a800b02340034003802e01340278003100e03bc080889f1152259457182550fba1f8c3ed81ef131e1f244bd8113007202a43bb894d112a01244b287db12f602040cc87890e9206d43c181a30fc61ec453881ff02421f243ee87990002050c07b80f308fa1834112803701e200f40c38005070501262c986090376050201cc003113e005c07788a90002228400f804e806b1ab427687db12f60af41358243044200d415782650b0e00e2021c4030286014c25280a7155a110422883088007000c02780431206003c45982d9009201a400b8095041e238c20186790242074c07a87dd131e08b4016ca4f005a0502021c04900d2000c47180170946010c001801700d20124026804f04d6019c11188b319d202b2033c5c70b921b344718403009a090c06a80eb0fb625ec4e7807d00ab04541574049802e000c02488b3041e01ec2b2806911c6013c0268055008612b4255806700f22b142c98299039a07641318091152d01ee07a82f719b901e6026859106f60e3c5748ce901262352033cbe705921ffc3af89a7141610cc33d40558aca007c36f4039807208ac004838501c616c2024c04d009e000c2b2822105a6006c03480170086))) (q (q (ReplayFast.packedGroup 5 0x40268961001a052c002804d03e200044b080bb02f605c403981ad13fa002e043800a801b004c0d38001001a045c009850f009a07c44b08133017605ec0b8821100be1d743fe811b132e09b402b81770e7e1cd400f81ad00422af406b8029086a06dc3b4401f86d20b9c0b48c9d1a910036009804d03e200044b080bb02f610bc00f817113fa00340d6401f874213b400f804707da168c1c3838b029200ca00fc6ad06fa0e8412e80e90385004e009801b8002045c011804d026607c405d8223023202ac29b811712c2170401281ad0172083c00d81af09be05f410b838f06ca0a1a00dc3390a6e170400f801b175e01b462d87ff01462f743d780c1012e14740a2802a804b14dc2e0817b05a600940d7817d16b2071c3d782f50f8e339a012c2d3044200f2011c961009a04cc05585c103e202ec0bd81710446017c03981190f5a1ff429b83391392046c4cb826d00b9004e0098001009a258409980ab0b8207c405d8223129a005e0d6820f002d006e2d18058802f25340d6840d038e07ac0658207029a0b5415e8149004e06240fe87ff02a61d7c0c18105017e0c5c223865d069a025a009c001009a258409980ab0b8207c405d817b02e201cc2e181ac800711e413c863b09aa06545ee8d6502da0ea2000c003000219940628d650aee0046025833e801309e431d84bb05de21cc6bf80091262295a001c001009a07c4001817502d6004c00880068027004c0018161000201340f8817502d600442a182b703ba05942e587db12f6006c5c68b9903da00740c04013809a07c40018175000201ac0b2853b0cf21f6c335816b002205fc0a1840d023e004c09640118a8613ac33689fd02d20da4173891f010e342c0b08cb305f616e41208b1f0a4a05940e780a30a761144187805b04ba0092001c003000e005c00081090015000e0008017009a07c40a182b70016000c40388a31152226c44a88990b96114429d87dd0fb618a43cc897b139e09c40d4818b0f0a0044090820d17322e34073829c8023000400b80148007000400b82b7001601340f8850f0286000c488882f11be22f4476853b041e172c22880f50fba1f8c3ed898f0f32017c3e4875b139e075c00a84030242023c124802d025e0104085877b0f0a1cbc02181b503c2101453d80a50c12066c06986b70682061a001c001002e0adc005804d03e2004400d800300020adc2a18143009a07740e3801d003211e462d833f16c2161c15e825b0f4214ec65d40198a86077400e84eb0031007603b819518b6168c19f40038286008c29d800310160072011c8ad11a2019445f401d8cf2000c10688aa8037000400ac2b70a86) (ReplayFast.packedGroup 4 0x34423c847d138602f401d832b085a043c0488082801b000c0038c490013086c00d80058006170c0034003800a0004026800d02f602ec13c86a902e20a4c0d581030686000c09c87f10eae08c404882790c7600445bc4003800a013400682b70012000a006c005013600040558005042a013409980bb02f6003408b84030026003c0d6820f002a06bc5c287ad00ea088c08c40158026001416c86a9057e18dc11d829f151d004e0028215000202ac00681170806013409980bb02f605c402f82930f5a004c0d784df07e61a645ac80910fd61d4c08c8967027a0962009c005009a004c62d85a309da1a94103844f05fe35e41594013857e18d4574823b008e28da006c04d000204cc05d817b00a205c402f87ad001a01c429985370c720bcc08c400d8cce12ec148886f0efe06ba002c0ed001a0014009804d03e200044b0813302f6005408b82b7003a17343fe898f0032005c23c8681035d0076026814b002f150c0ee801c802b00044b0804d03e2004c00680bb002a01ac5cf8016802b19ac2a185b902960a9407e809912d20d4463e80270292037c05b400d800a004c02681f10002258405d817b02e2017c3fe800d022e128c2e680210b720da40d6400d82f6017c3ae854309d619ac4fe81ad00e6260c1814005800a005400940058026)) (q (ReplayFast.packedGroup 1 0x2ac004821515f2003c1a181af020605c426f85bb00be0a4c3d6800d0396045c2018b590d3206cc0db81b901c204643f5876d0f72063c0c9813903ee) (ReplayFast.packedGroup 0 0x9f000a0004001800b000d00060018007009a000409980bb02f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2358505 : (runProg 6 (evenMask 217) (s2358505,get4 s2358505 0) p2358505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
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
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h58 h76 h84 h96 h106 h112 h114 h128
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u80 := (R u112 (R u96 (R u76 Z784 76) 96) 112)
  have u20 := (R u84 Z951 84)
  have u92 := (R u96 (R u84 (R u76 Z1418 76) 84) 96)
  have u32 := (R u96 Z1587 96)
  have u42 := (R u106 Z2117 106)
  have u108 := (R u112 (R u106 (R u76 Z2262 76) 106) 112)
  have u48 := (R u112 Z2435 112)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2358505 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3884,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u96 Z1191 96),Z2064,Z2859⟩,⟨⟨(R u1 Z386 1),Z4005,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1468,(R u112 (R u106 Z2356 106) 112),(R (R (R Z3099 u108 108) u122 122) u128 128)⟩,⟨⟨(R u70 Z677 70),Z4156,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1640,(R u114 Z2583 114),Z3321⟩,⟨(R u84 Z996 84),(R Z1874 u5 5),Z2750,Z3661⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3930,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u121 Z1255 121),(R u106 Z2150 106),(R Z2909 u128 128)⟩,⟨⟨(R u106 Z466 106),Z4058,(R u106 Z466 106),(R u106 Z466 106)⟩,(R u96 Z1510 96),Z2393,(R u121 Z3137 121)⟩,⟨(R Z735 u80 80),(R u106 Z1724 106),Z2625,Z3385⟩,⟨Z1039,(R u6 Z1920 6),(R u114 Z2785 114),Z3756⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3952,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1321 u92 92) u122 122),Z2196,(R u121 Z2943 121)⟩,⟨⟨(R (R (R (R u76 Z576 76) u80 80) u92 92) u108 108),Z4080,(R (R (R (R u76 Z576 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z576 76) u80 80) u92 92) u108 108)⟩,Z1546,(R u112 Z2418 112),Z3193⟩,⟨(R u84 Z872 84),Z1769,(R u114 Z2676 114),Z3517⟩,⟨(R u70 Z1089 70),(R u7 Z1968 7),Z2811,Z3825⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3977,(R u71 Z310 71),(R u71 Z310 71)⟩,(R Z1371 u92 92),Z2300,(R u121 Z3028 121)⟩,⟨⟨Z619,Z4123,Z619,Z619⟩,(R u96 Z1569 96),(R u57 Z2502 57),Z3256⟩,⟨(R u84 Z926 84),Z1820,Z2706,Z3577⟩,⟨(R u7 Z1129 7),Z2005,Z2837,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3908,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 Z1204 96),(R u57 Z2081 57),Z2881⟩,⟨⟨(R u65 Z402 65),Z4009,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1478,(R u106 Z2361 106),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z697 7),Z4160,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u1 Z1656 1),(R (R u114 Z2591 114) u122 122),Z3333⟩,⟨(R (R u84 Z1002 84) u92 92),Z1884,Z2755,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3934,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 Z1261 121),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z2924 57)⟩,⟨⟨(R Z496 u12 12),Z4062,(R Z496 u12 12),(R Z496 u12 12)⟩,Z1516,Z2398,(R u121 Z3144 121)⟩,⟨(R u1 Z804 1),(R u114 Z1731 114),Z2642,Z3408⟩,⟨Z1048,(R u70 Z1938 70),(R u114 Z2790 114),Z3774⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3960,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1334,(R Z2219 u108 108),(R u57 Z3000 57)⟩,⟨⟨Z581,Z4086,Z581,Z581⟩,Z1552,Z2425,(R Z3209 u122 122)⟩,⟨(R u114 Z880 114),Z1778,(R u84 Z2683 84),Z3545⟩,⟨(R u70 Z1097 70),(R u7 Z1978 7),Z2815,Z3829⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3985,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1379,Z2317,(R u121 Z3038 121)⟩,⟨⟨(R Z628 u69 69),Z4129,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1575,(R Z2511 u50 50),(R Z3260 u128 128)⟩,⟨(R u84 Z933 84),Z1825,Z2722,Z3593⟩,⟨(R u71 Z1144 71),(R Z2033 u48 48),Z2841,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3912,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1223 57),(R u121 (R u106 Z2098 106) 121),Z2888⟩,⟨⟨Z421,Z4013,Z421,Z421⟩,Z1487,(R u112 (R u106 Z2366 106) 112),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z704 7),Z4164,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u65 Z1676 65),Z2601,Z3372⟩,⟨Z1019,Z1895,Z2767,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3938,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1292 u58 58),Z2175,(R u121 Z2935 121)⟩,⟨⟨(R u76 Z506 76),Z4068,(R u76 Z506 76),(R u76 Z506 76)⟩,(R u96 Z1520 96),(R u112 Z2409 112),Z3155⟩,⟨(R u65 Z824 65),Z1748,Z2646,Z3443⟩,⟨Z1057,(R u70 Z1946 70),Z2794,Z3789⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3969,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1346,Z2231,(R u57 Z3010 57)⟩,⟨⟨Z599,Z4103,Z599,Z599⟩,(R Z1558 u32 32),(R (R u112 (R Z2482 u108 108) 112) u128 128),Z3232⟩,⟨(R u114 Z889 114),Z1789,(R u114 Z2687 114),Z3551⟩,⟨(R u70 Z1103 70),(R u71 Z1993 71),Z2821,Z3837⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3991,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1453,Z2325,Z3050⟩,⟨⟨(R u6 Z641 6),Z4135,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1586,(R u121 (R u114 Z2523 114) 121),Z3265⟩,⟨Z942,(R Z1849 u108 108),Z2735,Z3608⟩,⟨(R u71 Z1152 71),(R u112 Z2042 112),Z2846,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3921,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u121 Z1246 121),(R u121 Z2106 121),Z2895⟩,⟨⟨(R u106 Z454 106),Z4051,(R u106 Z454 106),(R u106 Z454 106)⟩,Z1499,(R u112 Z2371 112),(R u57 Z3123 57)⟩,⟨(R u71 Z727 71),Z1687,Z2616,Z3378⟩,⟨Z1032,(R Z1904 u69 69),Z2781,Z3733⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3948,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,(R (R Z1317 u92 92) u122 122),Z2191,(R u121 Z2939 121)⟩,⟨⟨Z516,Z4074,Z516,Z516⟩,Z1526,(R u112 Z2413 112),(R Z3179 u58 58)⟩,⟨(R u65 Z837 65),Z1754,Z2655,Z3491⟩,⟨(R u6 Z1067 6),(R u70 Z1951 70),Z2806,Z3805⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3973,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1365,Z2281,(R u57 Z3014 57)⟩,⟨⟨Z610,Z4109,Z610,Z610⟩,(R u96 Z1564 96),(R (R u112 (R (R Z2486 u80 80) u108 108) 112) u128 128),Z3251⟩,⟨Z916,Z1799,Z2700,Z3568⟩,⟨(R u7 Z1116 7),(R u71 Z2000 71),Z2833,Z3854⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3997,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1459,Z2329,(R Z3074 u58 58)⟩,⟨⟨(R u70 Z664 70),Z4139,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R u96 (R (R Z1636 u80 80) u92 92) 96) u128 128),(R u121 Z2531 121),Z3317⟩,⟨(R u84 Z983 84),Z1854,Z2742,Z3642⟩,⟨Z1163,Z2049,Z2855,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3899,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u96 (R u84 Z1194 84) 96),(R u57 Z2076 57),Z2867⟩,⟨⟨Z391,Z4006,Z391,Z391⟩,Z1475,(R u112 Z2357 112),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨(R u70 Z679 70),Z4157,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u1 Z1649 1),(R u114 Z2586 114),Z3325⟩,⟨(R (R u84 Z998 84) u92 92),(R Z1875 u5 5),Z2751,Z3663⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3931,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u121 Z1257 121),(R u106 Z2161 106),(R Z2910 u128 128)⟩,⟨⟨Z474,Z4059,Z474,Z474⟩,(R u96 Z1511 96),Z2394,(R u121 Z3138 121)⟩,⟨Z792,(R u114 Z1725 114),Z2626,Z3386⟩,⟨Z1041,(R u6 Z1921 6),(R u114 Z2786 114),Z3757⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3955,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1322,Z2214,(R u121 Z2944 121)⟩,⟨⟨(R (R (R (R u76 Z578 76) u80 80) u92 92) u108 108),Z4081,(R (R (R (R u76 Z578 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z578 76) u80 80) u92 92) u108 108)⟩,Z1547,Z2419,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u84 Z873 84),Z1773,(R u114 (R u84 Z2677 84) 114),Z3519⟩,⟨(R u70 Z1091 70),(R u7 Z1971 7),Z2812,Z3826⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3978,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1372 u92 92),Z2301,(R u121 Z3029 121)⟩,⟨⟨Z622,Z4126,Z622,Z622⟩,(R u96 Z1570 96),(R u57 Z2503 57),Z3257⟩,⟨(R u84 Z928 84),Z1822,Z2707,Z3579⟩,⟨(R u7 Z1130 7),Z2011,Z2838,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3909,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 (R u84 Z1207 84) 96),(R u57 Z2083 57),Z2883⟩,⟨⟨(R u65 Z405 65),Z4010,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1479,(R u106 Z2362 106),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z700 7),Z4161,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u1 Z1659 1),(R (R u114 Z2592 114) u122 122),Z3337⟩,⟨(R (R u84 Z1003 84) u92 92),Z1886,Z2756,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3935,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1263,(R (R u106 Z2168 106) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R u76 Z501 76),Z4063,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1517,Z2399,(R u121 Z3148 121)⟩,⟨(R u1 Z808 1),(R u114 (R u106 Z1733 106) 114),Z2643,Z3417⟩,⟨(R Z1051 u69 69),(R u70 Z1940 70),(R u114 Z2791 114),Z3784⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3961,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1339,(R Z2220 u108 108),(R u57 Z3001 57)⟩,⟨⟨Z590,Z4087,Z590,Z590⟩,Z1553,Z2427,(R (R Z3210 u122 122) u128 128)⟩,⟨(R u84 Z882 84),Z1780,(R u114 Z2684 114),Z3546⟩,⟨(R u70 Z1099 70),Z1979,Z2817,Z3830⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3986,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1428,Z2320,(R u121 Z3039 121)⟩,⟨⟨(R Z630 u69 69),Z4130,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1576,(R u121 (R u114 Z2516 114) 121),(R Z3261 u128 128)⟩,⟨Z935,Z1826,Z2723,Z3595⟩,⟨(R u71 Z1146 71),(R Z2035 u48 48),Z2843,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3916,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1225 57),(R u121 (R u106 Z2100 106) 121),Z2889⟩,⟨⟨(R (R Z443 u12 12) u42 42),Z4014,(R (R Z443 u12 12) u42 42),(R (R Z443 u12 12) u42 42)⟩,Z1488,(R u112 (R u106 Z2367 106) 112),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z706 7),Z4165,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u65 Z1679 65),Z2607,Z3373⟩,⟨Z1022,(R Z1900 u69 69),Z2768,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3939,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1293 u58 58),Z2177,(R u121 Z2936 121)⟩,⟨⟨(R u76 Z507 76),Z4071,(R u76 Z507 76),(R u76 Z507 76)⟩,(R u96 Z1522 96),(R u112 Z2410 112),Z3158⟩,⟨(R u65 Z830 65),Z1749,Z2647,Z3445⟩,⟨(R u6 Z1060 6),(R u70 Z1947 70),(R u114 Z2796 114),Z3792⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3970,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1347,Z2276,(R u57 Z3011 57)⟩,⟨⟨(R Z601 u5 5),Z4104,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u96 Z1561 96),(R u112 (R (R Z2483 u80 80) u108 108) 112),Z3233⟩,⟨Z898,Z1794,(R u114 (R u84 Z2688 84) 114),Z3563⟩,⟨Z1105,(R u71 Z1994 71),Z2823,Z3839⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3992,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1454,Z2326,Z3052⟩,⟨⟨(R u6 Z642 6),Z4136,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1615 96),(R u121 Z2525 121),Z3266⟩,⟨Z950,(R Z1850 u108 108),Z2736,Z3610⟩,⟨(R u71 Z1153 71),Z2043,Z2847,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3927,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u121 Z1249 121),(R u121 Z2107 121),Z2901⟩,⟨⟨(R u106 Z457 106),Z4053,(R u106 Z457 106),(R u106 Z457 106)⟩,Z1500,(R u106 Z2372 106),(R u57 Z3124 57)⟩,⟨(R u71 Z729 71),Z1693,Z2618,Z3380⟩,⟨Z1034,Z1905,Z2782,Z3735⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3949,(R u6 Z255 6),(R u6 Z255 6)⟩,(R (R Z1318 u92 92) u122 122),Z2193,(R u121 Z2940 121)⟩,⟨⟨Z519,Z4075,Z519,Z519⟩,Z1532,(R u112 Z2414 112),(R Z3180 u58 58)⟩,⟨Z840,Z1760,Z2664,Z3495⟩,⟨(R u6 Z1071 6),Z1952,Z2807,Z3806⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3974,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1366,Z2283,(R u57 Z3015 57)⟩,⟨⟨Z612,Z4110,Z612,Z612⟩,(R u96 Z1565 96),(R (R u112 (R (R Z2487 u80 80) u108 108) 112) u128 128),Z3252⟩,⟨(R Z919 u20 20),Z1804,Z2701,Z3572⟩,⟨(R u7 Z1118 7),(R u71 Z2002 71),Z2834,Z3858⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3998,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1462,Z2337,(R Z3075 u58 58)⟩,⟨⟨(R u70 Z667 70),Z4153,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R u96 (R Z1637 u80 80) 96) u128 128),(R u121 Z2532 121),Z3318⟩,⟨(R u84 Z984 84),Z1860,Z2747,Z3644⟩,⟨(R (R Z1184 u20 20) u32 32),(R u112 Z2051 112),Z2856,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3902,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u96 Z1198 96),(R u57 Z2078 57),Z2871⟩,⟨⟨(R u65 Z396 65),Z4007,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1476,(R u112 Z2359 112),(R (R (R (R Z3104 u92 92) u108 108) u122 122) u128 128)⟩,⟨⟨(R Z682 u80 80),Z4158,(R Z682 u80 80),(R Z682 u80 80)⟩,(R u1 Z1650 1),(R (R u114 Z2588 114) u122 122),Z3328⟩,⟨(R (R u84 Z999 84) u92 92),Z1879,Z2752,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3932,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 Z1258 121),(R (R (R u106 Z2164 106) u108 108) u122 122),(R Z2911 u128 128)⟩,⟨⟨Z490,Z4060,Z490,Z490⟩,Z1512,Z2395,(R u121 Z3142 121)⟩,⟨(R u1 Z798 1),(R u114 (R u106 Z1727 106) 114),Z2639,Z3388⟩,⟨Z1043,(R u6 Z1925 6),Z2787,Z3763⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3956,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1327,(R Z2217 u108 108),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R (R (R (R u76 Z579 76) u80 80) u92 92) u108 108),Z4084,(R (R (R (R u76 Z579 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z579 76) u80 80) u92 92) u108 108)⟩,Z1549,Z2421,(R (R Z3206 u122 122) u128 128)⟩,⟨(R u114 (R u84 Z875 84) 114),Z1774,Z2679,Z3521⟩,⟨(R u70 Z1093 70),(R u7 Z1976 7),Z2813,Z3827⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3983,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1373 u92 92),Z2302,(R u121 Z3036 121)⟩,⟨⟨Z625,Z4127,Z625,Z625⟩,Z1571,(R u57 Z2505 57),(R Z3258 u128 128)⟩,⟨(R u84 Z929 84),Z1823,Z2719,Z3589⟩,⟨(R u71 Z1139 71),Z2017,Z2839,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3910,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1216,(R u121 (R u106 Z2093 106) 121),Z2884⟩,⟨⟨(R u65 Z411 65),Z4011,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1480,Z2363,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z701 7),Z4162,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u65 Z1670 65),(R (R u114 Z2593 114) u122 122),Z3341⟩,⟨Z1004,Z1890,Z2761,Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3936,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1269,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z503 76),Z4065,(R u76 Z503 76),(R u76 Z503 76)⟩,(R u96 Z1518 96),Z2401,(R u121 Z3149 121)⟩,⟨(R u1 Z811 1),(R u114 (R u106 Z1736 106) 114),Z2644,Z3424⟩,⟨(R Z1053 u69 69),(R u70 Z1941 70),(R u114 Z2792 114),Z3786⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3967,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1344,(R Z2221 u108 108),(R u57 Z3002 57)⟩,⟨⟨Z593,Z4088,Z593,Z593⟩,(R Z1555 u32 32),Z2434,Z3211⟩,⟨(R u114 (R u84 Z884 84) 114),Z1783,(R u114 Z2685 114),Z3547⟩,⟨(R u70 Z1100 70),(R u71 Z1988 71),Z2819,Z3833⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3987,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1450,Z2323,(R u121 Z3040 121)⟩,⟨⟨Z633,Z4131,Z633,Z633⟩,Z1578,(R u121 (R u114 Z2519 114) 121),(R Z3262 u128 128)⟩,⟨Z937,Z1831,Z2724,Z3596⟩,⟨(R u71 Z1148 71),(R u112 Z2039 112),Z2844,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3919,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u57 Z1226 57),(R u121 Z2102 121),Z2891⟩,⟨⟨(R u76 Z450 76),Z4048,(R u76 Z450 76),(R u76 Z450 76)⟩,Z1490,(R u112 (R u106 Z2368 106) 112),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z723 71),Z4166,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u65 Z1681 65),Z2613,Z3375⟩,⟨(R Z1025 u5 5),(R Z1901 u69 69),(R Z2776 u50 50),Z3721⟩⟩,⟨⟨⟨Z141,Z3942,Z141,Z141⟩,(R Z1294 u58 58),Z2183,(R u121 Z2937 121)⟩,⟨⟨(R u76 Z510 76),Z4072,(R u76 Z510 76),(R u76 Z510 76)⟩,(R u96 Z1523 96),(R u112 Z2411 112),Z3172⟩,⟨(R u65 Z832 65),Z1751,Z2652,Z3446⟩,⟨(R u6 Z1063 6),(R u70 Z1949 70),(R u114 Z2797 114),Z3801⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3971,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1348,Z2278,(R u57 Z3012 57)⟩,⟨⟨(R Z602 u5 5),Z4107,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u96 Z1562 96),(R (R u112 (R (R Z2484 u80 80) u108 108) 112) u128 128),Z3234⟩,⟨Z911,Z1795,(R u114 (R u84 Z2689 84) 114),Z3564⟩,⟨Z1110,(R u71 Z1997 71),Z2824,Z3840⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3995,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1456,Z2327,Z3070⟩,⟨⟨(R u6 Z651 6),Z4137,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u96 (R (R Z1634 u80 80) u92 92) 96),(R u121 Z2528 121),Z3269⟩,⟨(R u84 Z978 84),(R Z1851 u108 108),Z2739,Z3613⟩,⟨(R u71 Z1155 71),(R u112 Z2045 112),Z2849,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3928,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u121 Z1251 121),(R u121 Z2109 121),(R Z2906 u128 128)⟩,⟨⟨(R u106 (R u76 Z460 76) 106),Z4054,(R u106 (R u76 Z460 76) 106),(R u106 (R u76 Z460 76) 106)⟩,(R u96 Z1508 96),(R u106 Z2374 106),(R u121 Z3132 121)⟩,⟨(R u71 Z730 71),(R u106 Z1721 106),Z2619,Z3382⟩,⟨Z1035,(R u6 Z1914 6),Z2783,Z3739⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3950,(R u6 Z256 6),(R u6 Z256 6)⟩,(R (R Z1319 u92 92) u122 122),Z2194,(R u121 Z2941 121)⟩,⟨⟨Z526,Z4076,Z526,Z526⟩,Z1534,(R u112 Z2415 112),(R Z3181 u58 58)⟩,⟨Z845,Z1763,(R u114 Z2674 114),Z3501⟩,⟨(R u6 Z1073 6),Z1958,Z2808,Z3810⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3975,(R u71 Z308 71),(R u71 Z308 71)⟩,(R Z1369 u92 92),Z2297,(R u121 Z3026 121)⟩,⟨⟨Z616,Z4111,Z616,Z616⟩,(R u96 Z1566 96),Z2488,Z3253⟩,⟨(R Z921 u20 20),Z1805,Z2703,Z3574⟩,⟨(R u7 Z1124 7),(R u71 Z2003 71),Z2835,Z3859⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4003,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1465,Z2339,(R Z3076 u58 58)⟩,⟨⟨(R u70 Z668 70),Z4154,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R u96 (R (R Z1638 u80 80) u92 92) 96) u128 128),(R u114 Z2570 114),Z3319⟩,⟨(R u84 Z989 84),Z1866,Z2748,Z3656⟩,⟨(R (R Z1189 u20 20) u32 32),(R u112 Z2054 112),Z2857,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3907,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u96 (R u84 Z1200 84) 96),(R u57 Z2080 57),Z2880⟩,⟨⟨(R u65 Z399 65),Z4008,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1477,(R u106 Z2360 106),Z3105⟩,⟨⟨Z686,Z4159,Z686,Z686⟩,(R u1 Z1653 1),(R (R u114 Z2589 114) u122 122),Z3331⟩,⟨(R (R u84 Z1001 84) u92 92),Z1881,Z2753,Z3686⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3933,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 Z1260 121),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u57 Z2923 57)⟩,⟨⟨Z493,Z4061,Z493,Z493⟩,Z1513,Z2396,(R u121 Z3143 121)⟩,⟨(R u1 Z802 1),(R u106 Z1730 106),Z2641,Z3390⟩,⟨Z1045,(R u70 Z1935 70),Z2788,Z3769⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3959,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1328,(R Z2218 u108 108),Z2999⟩,⟨⟨Z580,Z4085,Z580,Z580⟩,Z1550,Z2424,(R (R Z3207 u122 122) u128 128)⟩,⟨(R u114 Z878 114),Z1775,(R u84 Z2680 84),Z3524⟩,⟨(R u70 Z1095 70),(R u7 Z1977 7),Z2814,Z3828⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3984,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1374,Z2311,(R u121 Z3037 121)⟩,⟨⟨(R Z627 u69 69),Z4128,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1573,(R u57 Z2506 57),(R Z3259 u128 128)⟩,⟨(R u84 Z931 84),Z1824,Z2721,Z3591⟩,⟨(R u71 Z1142 71),Z2023,Z2840,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3911,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1220 57),(R u121 (R u106 Z2096 106) 121),Z2885⟩,⟨⟨Z417,Z4012,Z417,Z417⟩,Z1481,Z2365,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z703 7),Z4163,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u65 Z1673 65),Z2594,Z3351⟩,⟨Z1013,Z1892,Z2762,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3937,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1291 u58 58),Z2170,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u76 Z504 76),Z4067,(R u76 Z504 76),(R u76 Z504 76)⟩,(R u96 Z1519 96),(R Z2404 u48 48),(R u121 Z3150 121)⟩,⟨(R u65 Z821 65),Z1746,Z2645,Z3441⟩,⟨(R Z1054 u69 69),(R u70 Z1944 70),Z2793,Z3787⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3968,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1345,Z2222,(R u57 Z3003 57)⟩,⟨⟨Z596,Z4089,Z596,Z596⟩,(R Z1557 u32 32),(R u112 Z2463 112),Z3231⟩,⟨(R u114 (R u84 Z886 84) 114),Z1786,(R u114 (R u84 Z2686 84) 114),Z3550⟩,⟨(R u70 Z1102 70),(R u71 Z1991 71),Z2820,Z3835⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3988,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1451,Z2324,(R u121 Z3041 121)⟩,⟨⟨(R u6 Z638 6),Z4134,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1579,(R u121 (R u114 Z2522 114) 121),Z3263⟩,⟨Z939,(R Z1847 u108 108),Z2728,Z3606⟩,⟨(R u71 Z1150 71),Z2040,Z2845,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3920,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u57 Z1229 57),(R u121 Z2104 121),Z2892⟩,⟨⟨(R u106 (R u76 Z451 76) 106),Z4049,(R u106 (R u76 Z451 76) 106),(R u106 (R u76 Z451 76) 106)⟩,Z1491,(R u112 Z2369 112),(R u57 Z3122 57)⟩,⟨⟨(R u71 Z726 71),Z4167,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u65 Z1682 65),Z2615,Z3376⟩,⟨(R Z1027 u5 5),(R Z1902 u69 69),(R u114 Z2780 114),Z3722⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3947,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R Z1295 u58 58),Z2188,(R u121 Z2938 121)⟩,⟨⟨Z513,Z4073,Z513,Z513⟩,Z1525,(R u112 Z2412 112),Z3178⟩,⟨(R u65 Z835 65),Z1752,Z2653,Z3488⟩,⟨(R u6 Z1065 6),(R u70 Z1950 70),Z2803,Z3803⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3972,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1360,Z2280,(R u57 Z3013 57)⟩,⟨⟨Z609,Z4108,Z609,Z609⟩,(R u96 Z1563 96),(R (R u112 (R Z2485 u80 80) 112) u128 128),Z3237⟩,⟨Z913,Z1798,(R u84 Z2692 84),Z3566⟩,⟨(R u7 Z1113 7),(R u71 Z1999 71),Z2829,Z3841⟩⟩,⟨⟨⟨Z368,Z3996,Z368,Z368⟩,Z1457,Z2328,(R Z3073 u58 58)⟩,⟨⟨(R u6 Z653 6),Z4138,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R u96 (R Z1635 u92 92) 96) u128 128),(R u121 Z2529 121),Z3275⟩,⟨(R u84 Z980 84),Z1852,Z2740,Z3620⟩,⟨(R u71 Z1156 71),(R u112 Z2048 112),Z2850,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3929,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u121 Z1252 121),(R u106 Z2148 106),(R Z2907 u128 128)⟩,⟨⟨(R u106 (R u76 Z463 76) 106),Z4057,(R u106 (R u76 Z463 76) 106),(R u106 (R u76 Z463 76) 106)⟩,(R u96 Z1509 96),Z2382,(R u121 Z3136 121)⟩,⟨(R u71 Z732 71),(R u114 Z1722 114),Z2620,Z3384⟩,⟨Z1037,(R u6 Z1918 6),(R u114 Z2784 114),Z3746⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3951,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z1320 u122 122),Z2195,(R u121 Z2942 121)⟩,⟨⟨(R u76 Z555 76),Z4078,(R u76 Z555 76),(R u76 Z555 76)⟩,Z1545,(R u112 Z2416 112),(R Z3183 u58 58)⟩,⟨(R (R Z868 u20 20) u50 50),Z1768,(R u114 Z2675 114),Z3505⟩,⟨(R u6 Z1076 6),(R u7 Z1967 7),Z2809,Z3823⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3976,(R u71 Z309 71),(R u71 Z309 71)⟩,(R Z1370 u92 92),Z2299,(R u121 Z3027 121)⟩,⟨⟨Z618,Z4112,Z618,Z618⟩,(R u96 Z1567 96),(R u57 Z2499 57),Z3255⟩,⟨(R u84 Z925 84),Z1816,Z2704,Z3575⟩,⟨(R u7 Z1127 7),(R u71 Z2004 71),Z2836,Z3860⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4004,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1466,(R (R Z2351 u42 42) u48 48),(R Z3078 u58 58)⟩,⟨⟨(R u70 Z676 70),Z4155,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R u96 (R (R Z1639 u80 80) u92 92) 96) u128 128),(R u114 Z2579 114),Z3320⟩,⟨(R u84 Z990 84),Z1869,Z2749,Z3658⟩,⟨(R u84 Z1190 84),Z2060,Z2858,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2358505 ok2358505)
