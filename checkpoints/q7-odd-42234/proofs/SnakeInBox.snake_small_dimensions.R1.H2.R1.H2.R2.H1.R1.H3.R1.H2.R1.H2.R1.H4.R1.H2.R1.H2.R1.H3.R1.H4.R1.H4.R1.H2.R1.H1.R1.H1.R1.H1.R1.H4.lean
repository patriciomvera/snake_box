import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2469673 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 69826572574799) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 3490139) (lf 99517145063587) (lf 99517145063587)) (node (lf 9298023808194401632412) (lf 125358956118106) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 66526426882073)) (node (node (lf 1695879) (lf 712759) (lf 1695879) (lf 1695879)) (node (lf 25841543503907) (lf 15033475168) (lf 25841543503907) (lf 25841543503907)) (lf 1450199766641705027) (lf 53332555767837)) (node (node (lf 1253401) (lf 9482761497348356702400) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 14228267092) (lf 62126769446953) (lf 62126769446953)) (lf 128107132035269) (lf 12986944728738600517712)) (node (node (lf 14832345237) (lf 3506473) (lf 14832345237) (lf 14832345237)) (node (lf 106115288719529) (lf 102266795671606) (lf 106115288719529) (lf 106115288719529)) (lf 14966972615) (lf 66528037642313))) (node (node (node (lf 565253) (lf 17114718415) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 3424615) (lf 56628003266595) (lf 56628003266595)) (node (lf 96114251522628260181950494) (lf 139653278580836) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 136904298930391)) (node (node (lf 1812111379) (lf 208915598770268) (lf 1812111379) (lf 1812111379)) (node (lf 3020251173) (lf 10201653272) (lf 3020251173) (lf 3020251173)) (lf 97926681079912863791333380) (lf 139103322218709)) (node (node (lf 101715631349897) (lf 3383707) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 16912621692) (lf 1482805) (lf 1482805)) (lf 1486237360156401730) (lf 9445746397716005126304)) (node (node (lf 12819095707) (lf 3359031) (lf 12819095707) (lf 12819095707)) (node (lf 9150449853405433594024) (lf 117660227125306) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 132505178595529) (lf 132506789388457))) (node (node (node (lf 79791760533807327459983364) (lf 132507192074449) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8486285992611741450374) (lf 3539321) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200551833759) (lf 9150593986187843240088)) (node (node (lf 83418980840616371454885892) (lf 1720444884026638398) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12684992677) (lf 14362402902) (lf 12684992677) (lf 12684992677)) (lf 56630687899719) (lf 53332690001951)) (node (node (lf 87421711769747) (lf 3391763) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015777091735) (lf 136349643374616) (lf 105015777091735) (lf 105015777091735)) (lf 7315529805) (lf 15369543845)) (node (node (lf 87046201075363972919820304) (lf 3522881) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1548349) (lf 131954281152576) (lf 1548349) (lf 1548349)) (lf 1531274456747122708) (lf 16040681643))) (node (node (node (lf 1417373) (lf 2072805) (lf 1417373) (lf 1417373)) (node (lf 101716705222823) (lf 1187845) (lf 101716705222823) (lf 101716705222823)) (lf 141300197744801) (lf 999920078253801626)) (node (node (lf 47830433718291) (lf 141304358969537) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040468655) (lf 17046757502) (lf 16040468655) (lf 16040468655)) (lf 8486466157489704943750) (lf 122610245099727)) (node (node (lf 4093878299) (lf 3178785) (lf 4093878299) (lf 4093878299)) (node (lf 66524279136297) (lf 138549740404776) (lf 66524279136297) (lf 66524279136297)) (lf 1695823) (lf 62129454243941)) (node (node (lf 11476967587) (lf 3539279) (lf 11476967587) (lf 11476967587)) (node (lf 95509714816837451367415836) (lf 123159530176596) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 119311441649815) (lf 16175177957)))) (node (node (node (node (lf 1597573) (lf 16175194343) (lf 1597573) (lf 1597573)) (node (lf 125905692598437) (lf 3375457) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356244535) (lf 138553095848026) (lf 35738356244535) (lf 35738356244535)) (lf 66526426865737)) (node (node (lf 927837191354318982) (lf 17249018089) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082665643) (lf 15436128358) (lf 102816082665643) (lf 102816082665643)) (lf 111063963566275) (lf 68725718556701)) (node (node (lf 84628054252196339615170568) (lf 3219847) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 132503030849709) (lf 14630920282) (lf 132503030849709) (lf 132503030849709)) (lf 128107132035209) (lf 12986944727638820388896)) (node (node (lf 2214846491) (lf 3260715) (lf 2214846491) (lf 2214846491)) (node (lf 136901614297257) (lf 117659958689846) (lf 136901614297257) (lf 136901614297257)) (lf 1712209) (lf 132506789404901))) (node (node (node (lf 1613957) (lf 9372026984762097385646) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 3285391) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140200686117051) (lf 139653412798566) (lf 140200686117051) (lf 140200686117051)) (lf 136903762043033)) (node (node (lf 10403094675) (lf 1711436585126035516) (lf 10403094675) (lf 10403094675)) (node (lf 7315267629) (lf 12080701492) (lf 7315267629) (lf 7315267629)) (lf 125907571876035) (lf 9298167940976811344076)) (node (node (lf 7969822190145161576596) (lf 3178765) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538661720085) (lf 98966247473176) (lf 33538661720085) (lf 33538661720085)) (lf 13758980291) (lf 59930430971973)) (node (node (lf 14966841503) (lf 3440955) (lf 14966841503) (lf 14966841503)) (node (lf 11584834534455803985946) (lf 126456320278586) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 132506252353741) (lf 136905372803273))) (node (node (node (lf 7379382255801213173892) (lf 141303419314385) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26940786663461) (lf 3391869) (lf 26940786663461) (lf 26940786663461)) (lf 9371810785588751483038) (lf 1794139)) (node (node (lf 117108525670547) (lf 140203773386943) (lf 117108525670547) (lf 117108525670547)) (node (lf 1433647) (lf 15033491552) (lf 1433647) (lf 1433647)) (lf 98531217821735768159698950) (lf 69825364451415)) (node (node (lf 120407060603027) (lf 3211543) (lf 120407060603027) (lf 120407060603027)) (node (lf 104465954168982) (lf 100066832859176) (lf 104465954168982) (lf 104465954168982)) (lf 100344827939109294114947140) (lf 13208364209916567142438)) (node (node (lf 106113677893785) (lf 3227973) (lf 106113677893785) (lf 106113677893785)) (node (lf 33539064504365) (lf 116561655005256) (lf 33539064504365) (lf 33539064504365)) (lf 121510599237829) (lf 15839346858))) (node (node (node (lf 253969) (lf 1876149) (lf 253969) (lf 253969)) (node (lf 128104447402121) (lf 11275378728) (lf 128104447402121) (lf 128104447402121)) (lf 141300197728433) (lf 122060489179290)) (node (node (lf 118207768879251) (lf 141304224751841) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226791) (lf 11275477032) (lf 12819226791) (lf 12819226791)) (lf 57729259970569) (lf 140202699612319)) (node (node (lf 6241394717) (lf 3391779) (lf 6241394717) (lf 6241394717)) (node (lf 66524816023605) (lf 105565196386356) (lf 66524816023605) (lf 66524816023605)) (lf 7449747535) (lf 66528037642343)) (node (node (lf 29139809902627) (lf 3375445) (lf 29139809902627) (lf 29139809902627)) (node (lf 139101174472891) (lf 136353669906516) (lf 139101174472891) (lf 139101174472891)) (lf 118761685827734) (lf 16980484325)))) (node (node (node (node (lf 1335443) (lf 140203907735783) (lf 1335443) (lf 1335443)) (node (lf 8412526037914533249156) (lf 3490145) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356211759) (lf 131956428636256) (lf 35738356211759) (lf 35738356211759)) (lf 53332287234073)) (node (node (lf 401425) (lf 16712016057) (lf 401425) (lf 401425)) (node (lf 12550774955) (lf 16912449541) (lf 12550774955) (lf 12550774955)) (lf 46734412128323) (lf 139103322218715)) (node (node (lf 84122774184073) (lf 3293443) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751766697) (lf 15302008932) (lf 106114751766697) (lf 106114751766697)) (lf 8560262138234951729288) (lf 123710025113761)) (node (node (lf 2080595991) (lf 3211569) (lf 2080595991) (lf 2080595991)) (node (lf 101716973658265) (lf 126456051843126) (lf 101716973658265) (lf 101716973658265)) (lf 62127843418185) (lf 136905372803303))) (node (node (node (lf 581639) (lf 62129454063665) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 3457393) (lf 100617059377319) (lf 100617059377319)) (node (lf 140200686117039) (lf 138555109113976) (lf 140200686117039) (lf 140200686117039)) (lf 119311307448473)) (node (node (lf 29138736029715) (lf 17249050813) (lf 29138736029715) (lf 29138736029715)) (node (lf 90673421238059478307651620) (lf 12483354682) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 125908377215173) (lf 9298154428528259072156)) (node (node (lf 1269787) (lf 3293453) (lf 1269787) (lf 1269787)) (node (lf 1387141674136010772) (lf 109961363914776) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 14698537163) (lf 1603338648727093284)) (node (node (lf 53328528793625) (lf 3277119) (lf 53328528793625) (lf 53328528793625)) (node (lf 1414164371814563866) (lf 139650460008506) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 8855446076609906966672) (lf 9150666052579048063176))) (node (node (node (lf 630801) (lf 8892402629997261095088) (lf 630801) (lf 630801)) (node (lf 89462576903014139050622984) (lf 3506557) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 96716463925156082222497824) (lf 12765570287955624935450)) (node (node (lf 117110136316053) (lf 1153061708313116862) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449485359) (lf 15436144742) (lf 7449485359) (lf 7449485359)) (lf 127007486189767) (lf 123710025195727)) (node (node (lf 120409073901723) (lf 3408153) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515577) (lf 116559507521576) (lf 1515577) (lf 1515577)) (lf 15906480331) (lf 131407143297191)) (node (node (lf 8264866511433774596240) (lf 3375433) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 68723570860061) (lf 125357748158536) (lf 68723570860061) (lf 68723570860061)) (lf 14832804037) (lf 62129722662989))) (node (node (node (lf 647199) (lf 991335) (lf 647199) (lf 647199)) (node (lf 128105521225897) (lf 12214902838) (lf 128105521225897) (lf 128105521225897)) (lf 9445602264933595545760) (lf 68725987057755)) (node (node (lf 100615985488019) (lf 141303956250849) (lf 100615985488019) (lf 100615985488019)) (node (lf 1450033) (lf 12215001142) (lf 1450033) (lf 1450033)) (lf 99135754527527676485877768) (lf 9371954918371161129118)) (node (node (lf 10805813403) (lf 3162407) (lf 10805813403) (lf 10805813403)) (node (lf 35737953443865) (lf 119858847760436) (lf 35737953443865) (lf 35737953443865)) (lf 100949364644900102929465414) (lf 66527500754985)) (node (node (lf 55528894275619) (lf 3490133) (lf 55528894275619) (lf 55528894275619)) (node (lf 139100906021037) (lf 123159664394326) (lf 139100906021037) (lf 139100906021037)) (lf 53332287348821) (lf 16980484269)))) (node (node (node (node (lf 1089541) (lf 140203907735727) (lf 1089541) (lf 1089541)) (node (lf 25841275035683) (lf 3457381) (lf 25841275035683) (lf 25841275035683)) (node (lf 69823216705591) (lf 126459138850916) (lf 69823216705591) (lf 69823216705591)) (lf 119311441764553)) (node (node (lf 1450129) (lf 136904835801273) (lf 1450129) (lf 1450129)) (node (lf 12550758563) (lf 1187847) (lf 12550758563) (lf 12550758563)) (lf 55530505183301) (lf 121510733455517)) (node (node (lf 119307280507017) (lf 3449251) (lf 119307280507017) (lf 119307280507017)) (node (lf 7084346957107568115856) (lf 16107315312) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 50033081294923) (lf 141302345375905)) (node (node (lf 10805829783) (lf 3424565) (lf 10805829783) (lf 10805829783)) (node (lf 136902151184553) (lf 139650191573046) (lf 136902151184553) (lf 136902151184553)) (lf 101553901283135817486237712) (lf 136904835915945))) (node (node (node (lf 1630343) (lf 13577312605488510795824) (lf 1630343) (lf 1630343)) (node (lf 127005338427555) (lf 3424633) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866551) (lf 136904298930329)) (node (node (lf 46731190542357) (lf 8523735135) (lf 46731190542357) (lf 46731190542357)) (node (lf 15906218155) (lf 13422878792) (lf 15906218155) (lf 15906218155)) (lf 8412670172895966150788) (lf 53332690034767)) (node (node (lf 50031738740763) (lf 3244303) (lf 50031738740763) (lf 50031738740763)) (node (lf 846777897163456660) (lf 123155503644696) (lf 846777897163456660) (lf 846777897163456660)) (lf 5436448843) (lf 130307766132901)) (node (node (lf 53330676293661) (lf 3408193) (lf 53330676293661) (lf 53330676293661)) (node (lf 104466222637210) (lf 119859653066816) (lf 104466222637210) (lf 104466222637210)) (lf 51133264076821) (lf 9150666052578913616040))) (node (node (node (lf 1679505) (lf 2072825) (lf 1679505) (lf 1679505)) (node (lf 89464347826477860678582280) (lf 3441023) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 11806208975238511067168) (lf 122610379350171)) (node (node (lf 7822230220957683957892) (lf 141304359002337) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449600047) (lf 16644104312) (lf 7449600047) (lf 7449600047)) (lf 127008023044291) (lf 140202833862871)) (node (node (lf 981886983952629915) (lf 3522841) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 66524279136309) (lf 125355600674856) (lf 66524279136309) (lf 66524279136309)) (lf 14832738501) (lf 127558852591782)) (node (node (lf 2617548835) (lf 3490121) (lf 2617548835) (lf 2617548835)) (node (lf 68723839311917) (lf 138551887888456) (lf 68723839311917) (lf 68723839311917)) (lf 1761367) (lf 68726792429645))) (node (node (node (lf 1433745) (lf 1040471) (lf 1433745) (lf 1433745)) (node (lf 8560118005452542083208) (lf 14228168788) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1597507) (lf 51133398294557)) (node (node (lf 6715326495144419672198) (lf 9482770506747171700960) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 62126769446959) (lf 12886089792) (lf 62126769446959) (lf 62126769446959)) (lf 119311039013063) (lf 53332690051153)) (node (node (lf 10805813397) (lf 3375401) (lf 10805813397) (lf 10805813397)) (node (lf 106115288719541) (lf 131953475846196) (lf 106115288719541) (lf 106115288719541)) (lf 16040730831) (lf 62129454227497)) (node (node (lf 55528894341157) (lf 3490135) (lf 55528894341157) (lf 55528894341157)) (node (lf 139101174472877) (lf 136353804124246) (lf 139101174472877) (lf 139101174472877)) (lf 53332287348809) (lf 1957999))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 69826572574767) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 3277149) (lf 125905424130211) (lf 125905424130211)) (node (lf 9298010295745849426076) (lf 126458467762266) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 53332287332425)) (node (node (lf 1433759) (lf 2039929) (lf 1433759) (lf 1433759)) (node (lf 32438747504683) (lf 15301640197) (lf 32438747504683) (lf 32438747504683)) (lf 13356277955) (lf 68725987057741)) (node (node (lf 18143619768341) (lf 3162371) (lf 18143619768341) (lf 18143619768341)) (node (lf 91880723694654925561987088) (lf 14362001425) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 114912455598217) (lf 12986944728738600517664)) (node (node (lf 14832607389) (lf 3522857) (lf 14832607389) (lf 14832607389)) (node (lf 106115288719513) (lf 105565330604086) (lf 106115288719513) (lf 106115288719513)) (lf 16040714439) (lf 66528037642281))) (node (node (node (lf 1122437) (lf 17114718383) (lf 1122437) (lf 1122437)) (node (lf 88858040197222780681601030) (lf 3309933) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 106115691405495) (lf 131956831289446) (lf 106115691405495) (lf 106115691405495)) (lf 123709622509721)) (node (node (lf 1812127763) (lf 208915598770236) (lf 1812127763) (lf 1812127763)) (node (lf 7315234859) (lf 11274616839) (lf 7315234859) (lf 7315234859)) (lf 97926681115943859833552900) (lf 123709890928797)) (node (node (lf 119307817394313) (lf 3178761) (lf 119307817394313) (lf 119307817394313)) (node (lf 33538930286629) (lf 17046683665) (lf 33538930286629) (lf 33538930286629)) (lf 113813212455107) (lf 9445746397715736690848)) (node (node (lf 14966579355) (lf 3424567) (lf 14966579355) (lf 14966579355)) (node (lf 9150449853405433594008) (lf 119859250413626) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 132506252353743) (lf 136904835899593))) (node (node (node (lf 79791760605864921497911300) (lf 141303419347177) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8486322024707362447494) (lf 3187075) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 7084410014100092207262) (lf 9150562459341049888920)) (node (node (lf 86321931657363) (lf 141304358887647) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 14630469639) (lf 15906218149) (lf 15906218149)) (lf 98530627489893313900199942) (lf 69825498701903)) (node (node (lf 102815008792731) (lf 3227925) (lf 102815008792731) (lf 102815008792731)) (node (lf 101717107859607) (lf 138548666662936) (lf 101717107859607) (lf 101717107859607)) (lf 6241755205) (lf 1062977070777794724)) (node (node (lf 106113677910169) (lf 3547567) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222026805) (lf 136352327729216) (lf 35738222026805) (lf 35738222026805)) (lf 1531272257522401300) (lf 15973843146))) (node (node (node (lf 1679517) (lf 2072789) (lf 1679517) (lf 1679517)) (node (lf 97318121824393) (lf 1089553) (lf 97318121824393) (lf 97318121824393)) (lf 106115557171377) (lf 122060556427418)) (node (node (lf 84022336846697872777953286) (lf 141304358904033) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11745452199) (lf 10200743953) (lf 11745452199) (lf 11745452199)) (lf 1646665) (lf 140202699612375)) (node (node (lf 6241361947) (lf 3211553) (lf 6241361947) (lf 6241361947)) (node (lf 66524279136281) (lf 139649252048936) (lf 66524279136281) (lf 66524279136281)) (lf 5436465227) (lf 66527500755045)) (node (node (lf 11476983971) (lf 3178833) (lf 11476983971) (lf 11476983971)) (node (lf 106115557187765) (lf 125358553464916) (lf 106115557187765) (lf 106115557187765)) (lf 122609976533143) (lf 16980517101)))) (node (node (node (node (lf 1204359) (lf 17114734831) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 3408225) (lf 125906229469349) (lf 125906229469349)) (node (lf 35738356244527) (lf 139652607492186) (lf 35738356244527) (lf 35738356244527)) (lf 48933972287513)) (node (node (lf 1187857) (lf 17249018073) (lf 1187857) (lf 1187857)) (node (lf 11745468587) (lf 16107217008) (lf 11745468587) (lf 11745468587)) (lf 1613893) (lf 105180088500219139439820828)) (node (node (lf 84628054252200188107210760) (lf 3227907) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 106114751783081) (lf 15033171985) (lf 106114751783081) (lf 106114751783081)) (lf 8560262142083443769540) (lf 141302345490653)) (node (node (lf 2214846487) (lf 3309867) (lf 2214846487) (lf 2214846487)) (node (lf 136901614297241) (lf 119858981978166) (lf 136901614297241) (lf 136901614297241)) (lf 53331750412361) (lf 136904835916005))) (node (node (node (lf 73735) (lf 1974385) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 3342703) (lf 96218610196643) (lf 96218610196643)) (node (lf 106115691372719) (lf 136355548954736) (lf 106115691372719) (lf 106115691372719)) (lf 123709622493385)) (node (node (lf 10403111059) (lf 1711436585126035516) (lf 10403111059) (lf 10403111059)) (node (lf 4094009381) (lf 12214255623) (lf 4094009381) (lf 4094009381)) (lf 125907840311491) (lf 8265136760400524181660)) (node (node (lf 7969822186296669536392) (lf 3195149) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1387141674337476644) (lf 100065759117336) (lf 1387141674337476644) (lf 1387141674337476644)) (lf 14698520779) (lf 59930162274341)) (node (node (lf 8191210140627843104918) (lf 3522875) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1414164371881812010) (lf 131953878499386) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 132506252353737) (lf 136905372803241))) (node (node (node (lf 7379454313395251101828) (lf 132506789224625) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26940786647049) (lf 3416479) (lf 26940786647049) (lf 26940786647049)) (lf 9371810785588483047582) (lf 52233044189211)) (node (node (lf 117110136283283) (lf 140754603065566) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719403) (lf 15301640199) (lf 3288719403) (lf 3288719403)) (lf 118210990497987) (lf 69825364451407)) (node (node (lf 120409073885339) (lf 3227927) (lf 120409073885339) (lf 120409073885339)) (node (lf 101167352037526) (lf 102265856147496) (lf 101167352037526) (lf 101167352037526)) (lf 14027432139) (lf 131407277777095)) (node (node (lf 123708011454621) (lf 3342661) (lf 123708011454621) (lf 123708011454621)) (node (lf 33539064504349) (lf 117661166649416) (lf 33539064504349) (lf 33539064504349)) (lf 14832836821) (lf 15973564586))) (node (node (node (lf 385041) (lf 1745077) (lf 385041) (lf 385041)) (node (lf 101716168319113) (lf 12080021509) (lf 101716168319113) (lf 101716168319113)) (lf 141300197630113) (lf 1810525)) (node (node (lf 100615985504407) (lf 141304224686305) (lf 100615985504407) (lf 100615985504407)) (node (lf 16040452263) (lf 12080021521) (lf 16040452263) (lf 16040452263)) (lf 99135754527527676485877828) (lf 140202699579599)) (node (node (lf 4093878293) (lf 3457315) (lf 4093878293) (lf 4093878293)) (node (lf 31339638497305) (lf 109963242962996) (lf 31339638497305) (lf 31339638497305)) (lf 7449731147) (lf 62129454243913)) (node (node (lf 55528088969251) (lf 3391829) (lf 55528088969251) (lf 55528088969251)) (node (lf 103916399665325) (lf 138552693194836) (lf 103916399665325) (lf 103916399665325)) (lf 999917878962077846) (lf 15906676941)))) (node (node (node (node (lf 1597587) (lf 132507192058063) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 3514795) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 69823350956087) (lf 136354475212896) (lf 69823350956087) (lf 69823350956087)) (lf 66526963769369)) (node (node (lf 663569) (lf 16711884985) (lf 663569) (lf 663569)) (node (lf 102816082649251) (lf 16912523388) (lf 102816082649251) (lf 102816082649251)) (lf 55530505150531) (lf 123709890977949)) (node (node (lf 119307280507029) (lf 3326211) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030833321) (lf 15435874321) (lf 132503030833321) (lf 132503030833321)) (lf 8560262142083443769480) (lf 141302345474265)) (node (node (lf 6375596059) (lf 3309873) (lf 6375596059) (lf 6375596059)) (node (lf 136901614280873) (lf 131953610063926) (lf 136901614280873) (lf 136901614280873)) (lf 62128917192781) (lf 132506789404873))) (node (node (node (lf 1122439) (lf 13577312605488510992464) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 3482023) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200686117023) (lf 139654620758136) (lf 140200686117023) (lf 140200686117023)) (lf 136903762026649)) (node (node (lf 46730922074131) (lf 141304224653533) (lf 46730922074131) (lf 46730922074131)) (node (lf 11879686315) (lf 12885426183) (lf 11879686315) (lf 11879686315)) (lf 7822338331541218279556) (lf 9298167940976408625308)) (node (node (lf 50029859676187) (lf 3326221) (lf 50029859676187) (lf 50029859676187)) (node (lf 11363464596172608667668) (lf 116558433779736) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14698504387) (lf 13134568226422339960868)) (node (node (lf 53330676293663) (lf 3309887) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399583387) (lf 109964048269376) (lf 103916399583387) (lf 103916399583387)) (lf 8855446076609906933904) (lf 9150666052579048063144))) (node (node (node (lf 9887797121271134814212) (lf 9445818464107209818288) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 89464347826477860678582308) (lf 3539325) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 11806208975238779568176) (lf 1558296054712582170)) (node (node (lf 6641530511650192507012) (lf 140203706269886) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228243499) (lf 16107044871) (lf 4228243499) (lf 4228243499)) (lf 127008023060679) (lf 140202833862875)) (node (node (lf 120409073868947) (lf 3424537) (lf 120409073868947) (lf 120409073868947)) (node (lf 35737953558581) (lf 117659019165736) (lf 35737953558581) (lf 35737953558581)) (lf 14027432133) (lf 130857454854342)) (node (node (lf 8265006124671624773776) (lf 3408201) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738221977645) (lf 126457259802696) (lf 35738221977645) (lf 35738221977645)) (lf 14832803989) (lf 62129722662957))) (node (node (node (lf 647215) (lf 991319) (lf 647215) (lf 647215)) (node (lf 6789194545579406164104) (lf 12483338298) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 9445602264933595480224) (lf 53332555816989)) (node (node (lf 118208171532435) (lf 141303956250817) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737416622125) (lf 12482723857) (lf 35737416622125) (lf 35737416622125)) (lf 99135754527527676485861384) (lf 9371954918370892693662)) (node (node (lf 10537361557) (lf 3211559) (lf 10537361557) (lf 10537361557)) (node (lf 66524816023593) (lf 123157382692916) (lf 66524816023593) (lf 66524816023593)) (lf 14027448523) (lf 57731273269289)) (node (node (lf 29140078370853) (lf 3539285) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021021) (lf 125358687682646) (lf 139100906021021) (lf 139100906021021)) (lf 48934106603593) (lf 132507057823949)))) (node (node (node (node (lf 73733) (lf 17114718439) (lf 73733) (lf 73733)) (node (lf 30239321546787) (lf 3506533) (lf 30239321546787) (lf 30239321546787)) (node (lf 69823216705583) (lf 131956697071716) (lf 69823216705583) (lf 69823216705583)) (lf 136903762043093)) (node (node (lf 1712273) (lf 1153058409375531192) (lf 1712273) (lf 1712273)) (node (lf 837765199746654370) (lf 1105937) (lf 837765199746654370) (lf 837765199746654370)) (lf 55531042054213) (lf 139103053766861)) (node (node (lf 119309428007063) (lf 3482023) (lf 119309428007063) (lf 119309428007063)) (node (lf 8855234388183685070992) (lf 16643981329) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 50032947060803) (lf 9445746397716005191888)) (node (node (lf 12819112095) (lf 3473717) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184537) (lf 105565599039546) (lf 136902151184537) (lf 136902151184537)) (lf 101553901350691461298487312) (lf 128108608430249))) (node (node (node (lf 1122313) (lf 13577312605488242360368) (lf 1122313) (lf 1122313)) (node (lf 127005875298467) (lf 3449251) (lf 127005875298467) (lf 127005875298467)) (lf 140200551866543) (lf 136903761928345)) (node (node (lf 46732801155093) (lf 8523735103) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879686309) (lf 14227767303) (lf 11879686309) (lf 11879686309)) (lf 8412670172896167501956) (lf 69825498701915)) (node (node (lf 50031738707987) (lf 3260687) (lf 50031738707987) (lf 50031738707987)) (node (lf 1499191) (lf 125354526933016) (lf 1499191) (lf 1499191)) (lf 5167996997) (lf 15638241477)) (node (node (lf 53330676293657) (lf 3440961) (lf 53330676293657) (lf 53330676293657)) (node (lf 855787295844155546) (lf 123158187999296) (lf 855787295844155546) (lf 855787295844155546)) (lf 48933972254741) (lf 16040960203))) (node (node (node (lf 1286277) (lf 2040037) (lf 1286277) (lf 1286277)) (node (lf 89464347826477860678565896) (lf 1105925) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 11806208974138999439392) (lf 121510733373595)) (node (node (lf 7822230220957885309060) (lf 141304359002305) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702699) (lf 16912449543) (lf 11879702699) (lf 11879702699)) (lf 127008023109831) (lf 123710025162911)) (node (node (lf 1286173) (lf 3162395) (lf 1286173) (lf 1286173)) (node (lf 35737953558569) (lf 126455112319016) (lf 35737953558569) (lf 35737953558569)) (lf 15906480325) (lf 1071984270166769830)) (node (node (lf 2885984291) (lf 3162443) (lf 2885984291) (lf 2885984291)) (node (lf 68723839311901) (lf 139651399532616) (lf 68723839311901) (lf 68723839311901)) (lf 12617996333166656798742) (lf 68726792429613))) (node (node (node (lf 1695889) (lf 1040439) (lf 1695889) (lf 1695889)) (node (lf 8560118009301034123400) (lf 14362001413) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 4765294659) (lf 68725718605853)) (node (node (lf 7895918115861830975622) (lf 9482770506747171700928) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416605737) (lf 13422362641) (lf 35737416605737) (lf 35737416605737)) (lf 114912455614601) (lf 53332690051105)) (node (node (lf 12684894365) (lf 3408169) (lf 12684894365) (lf 12684894365)) (node (lf 101717107974313) (lf 136351522422836) (lf 101717107974313) (lf 101717107974313)) (lf 13893198023) (lf 66527500738633)) (node (node (lf 88255274378863047984037892) (lf 3359067) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472861) (lf 138552827412566) (lf 139101174472861) (lf 139101174472861)) (lf 66526963769431) (lf 69826572574823))))) (node (node (node (node (node (lf 1204357) (lf 13503521126143398363182) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 3277151) (lf 125905692565667) (lf 125905692565667)) (node (lf 9298023808193998979228) (lf 131956025983066) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 66526963769429)) (node (node (lf 1695903) (lf 8120901689) (lf 1695903) (lf 1695903)) (node (lf 32438613270563) (lf 15301910628) (lf 32438613270563) (lf 32438613270563)) (lf 13624713411) (lf 68725987057693)) (node (node (lf 48930482233365) (lf 3187075) (lf 48930482233365) (lf 48930482233365)) (node (lf 91882494582086001678942224) (lf 14362484822) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 128107668906181) (lf 12986944728738600452128)) (node (node (lf 8117414157133615939732) (lf 3162411) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 136902151184567) (lf 109963377180726) (lf 136902151184567) (lf 136902151184567)) (lf 16040845519) (lf 62129453998121))) (node (node (node (lf 1220741) (lf 140203773452495) (lf 1220741) (lf 1220741)) (node (lf 88859811084653856798556166) (lf 3162479) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 106115691405487) (lf 136354877866086) (lf 106115691405487) (lf 106115691405487)) (lf 136903762043081)) (node (node (lf 1234000593027235859) (lf 208915598639164) (lf 1234000593027235859) (lf 1234000593027235859)) (node (lf 3288703013) (lf 11275395112) (lf 3288703013) (lf 3288703013)) (lf 112713432342723) (lf 139103322218701)) (node (node (lf 6789122479188201341064) (lf 3211529) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538930286613) (lf 17046839422) (lf 33538930286613) (lf 33538930286613)) (lf 120410416455883) (lf 9445746396616225063072)) (node (node (lf 12819095703) (lf 3359035) (lf 12819095703) (lf 12819095703)) (node (lf 9150449853405299277976) (lf 123157785346106) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 123709085556937) (lf 136904835899561))) (node (node (node (lf 110512261243017) (lf 132507057856689) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486322024707295297670) (lf 3219847) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588751548590) (lf 9150593986187843141784)) (node (node (lf 99516071190675) (lf 141304358887615) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906349229) (lf 14630838362) (lf 15906349229) (lf 15906349229)) (lf 98531217785703672605851654) (lf 69825498701855)) (node (node (lf 120407194837147) (lf 3277077) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642742935) (lf 139648178307096) (lf 105015642742935) (lf 105015642742935)) (lf 7315497029) (lf 1892455)) (node (node (lf 123705863954585) (lf 3490115) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738222026781) (lf 138551351017536) (lf 35738222026781) (lf 35738222026781)) (lf 1531274456545656852) (lf 15973843114))) (node (node (node (lf 1679533) (lf 2072757) (lf 1679533) (lf 1679533)) (node (lf 128104984289447) (lf 1187973) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728441) (lf 999920078253801626)) (node (node (lf 84023517546408279781031942) (lf 141304358904001) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819226795) (lf 10201735192) (lf 12819226795) (lf 12819226795)) (lf 48933703852101) (lf 122610245099679)) (node (node (lf 2214830101) (lf 3277089) (lf 2214830101) (lf 2214830101)) (node (lf 35737953542185) (lf 100067638165556) (lf 35737953542185) (lf 35737953542185)) (lf 5436465223) (lf 57731273498697)) (node (node (lf 93469629776035) (lf 3211601) (lf 93469629776035) (lf 93469629776035)) (node (lf 106115557187757) (lf 126458065109076) (lf 106115557187757) (lf 106115557187757)) (lf 122060287959238) (lf 16175177933)))) (node (node (node (node (lf 1335431) (lf 16175194319) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 3440993) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 35738356244511) (lf 125359358771296) (lf 35738356244511) (lf 35738356244511)) (lf 66526426865689)) (node (node (lf 139273) (lf 17249018041) (lf 139273) (lf 139273)) (node (lf 102815948431523) (lf 16643981317) (lf 102815948431523) (lf 102815948431523)) (lf 46734143692867) (lf 123709890978005)) (node (node (lf 84628054252200188107194376) (lf 3260675) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 132503030849705) (lf 15033573472) (lf 132503030849705) (lf 132503030849705)) (lf 7969930299079227113608) (lf 141302345490649)) (node (node (lf 4228128799) (lf 3457325) (lf 4228128799) (lf 4228128799)) (node (lf 106115288703129) (lf 123157516910646) (lf 106115288703129) (lf 106115288703129)) (lf 62128917192783) (lf 128108608659657))) (node (node (node (lf 188423) (lf 62129856946257) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 3408241) (lf 100616656707747) (lf 100616656707747)) (node (lf 106115691372703) (lf 138554572243056) (lf 106115691372703) (lf 106115691372703)) (lf 136904298930389)) (node (node (lf 84672462880915) (lf 17249050861) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315234853) (lf 12214919222) (lf 7315234853) (lf 7315234853)) (lf 125908377182403) (lf 9298167940976811344028)) (node (node (lf 7969822190145161576584) (lf 3244301) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1387141674337476628) (lf 102264782405656) (lf 1387141674337476628) (lf 1387141674337476628)) (lf 120410416439491) (lf 1603340847951945796)) (node (node (lf 1318945) (lf 3277117) (lf 1318945) (lf 1318945)) (node (lf 1414164371881811994) (lf 136351925076026) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 8265082710607389065360) (lf 132506789159081))) (node (node (node (lf 237585) (lf 9445818464107210014928) (lf 237585) (lf 237585)) (node (lf 57727649128485) (lf 3441021) (lf 57727649128485) (lf 57727649128485)) (lf 9371806279240076607646) (lf 1558297154291458122)) (node (node (lf 99516339658901) (lf 140754603065534) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719399) (lf 15301927012) (lf 3288719399) (lf 3288719399)) (lf 127007083520195) (lf 105784551419033653416149022)) (node (node (lf 102815008776339) (lf 3277079) (lf 102815008776339) (lf 102815008776339)) (node (lf 855785096552431766) (lf 105564391079976) (lf 855785096552431766) (lf 855785096552431766)) (lf 13758980293) (lf 131407277777063)) (node (node (lf 123708011454617) (lf 3211591) (lf 123708011454617) (lf 123708011454617)) (node (lf 68723570860085) (lf 119860189937736) (lf 68723570860085) (lf 68723570860085)) (lf 14564368581) (lf 1941613))) (node (node (node (lf 647185) (lf 1135043460841767092) (lf 647185) (lf 647185)) (node (lf 128105521160357) (lf 12080685108) (lf 128105521160357) (lf 128105521160357)) (lf 7121298999747529801888) (lf 53332555817045)) (node (node (lf 118208171548823) (lf 141304224686273) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040583343) (lf 12080783412) (lf 16040583343) (lf 16040583343)) (lf 99135754491495030974873608) (lf 140202699579551)) (node (node (lf 6241361941) (lf 3227941) (lf 6241361941) (lf 6241361941)) (node (lf 66524279119913) (lf 116560312827956) (lf 66524279119913) (lf 66524279119913)) (lf 6375989319) (lf 62129454243881)) (node (node (lf 29140078338083) (lf 3424597) (lf 29140078338083) (lf 29140078338083)) (node (lf 103916399665309) (lf 139652204838996) (lf 103916399665309) (lf 103916399665309)) (lf 122060220711062) (lf 15906676909)))) (node (node (node (node (lf 1597603) (lf 132507192058031) (lf 1597603) (lf 1597603)) (node (lf 8412526040113757855876) (lf 3391845) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 69823350956079) (lf 138553498501216) (lf 69823350956079) (lf 69823350956079)) (lf 66526426767385)) (node (node (lf 1187977) (lf 141303956185305) (lf 1187977) (lf 1187977)) (node (lf 11745452195) (lf 17046683653) (lf 11745452195) (lf 11745452195)) (lf 55531042021443) (lf 121510733455565)) (node (node (lf 88520954929289) (lf 3350935) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607917) (lf 15436226662) (lf 132504104607917) (lf 132504104607917)) (lf 8560262142083443753096) (lf 123709622460577)) (node (node (lf 6375858207) (lf 3375413) (lf 6375858207) (lf 6375858207)) (node (lf 136901614280857) (lf 136351656640566) (lf 136901614280857) (lf 136901614280857)) (lf 62128917192777) (lf 132506789404841))) (node (node (node (lf 1237127) (lf 13577312605488510992432) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 3252619) (lf 127005875314855) (lf 127005875314855)) (node (lf 105015911309487) (lf 139654889193596) (lf 105015911309487) (lf 105015911309487)) (lf 136904298930377)) (node (node (lf 46732801122323) (lf 1153060608667254972) (lf 46732801122323) (lf 46732801122323)) (node (lf 11611234469) (lf 12886007872) (lf 11611234469) (lf 11611234469)) (lf 8412634141899923931268) (lf 1826911)) (node (node (lf 50029725442067) (lf 3162383) (lf 50029725442067) (lf 50029725442067)) (node (lf 12685090997) (lf 117657945423896) (lf 12685090997) (lf 12685090997)) (lf 981897982156300482) (lf 15906709733)) (node (node (lf 35736342732825) (lf 3350935) (lf 35736342732825) (lf 35736342732825)) (node (lf 105015911211163) (lf 116561118134336) (lf 105015911211163) (lf 105015911211163)) (lf 1744981) (lf 9150634525732254580904))) (node (node (node (lf 1286289) (lf 9445818464106941382832) (lf 1286289) (lf 1286289)) (node (lf 89464347790445215167578120) (lf 3359103) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 11806208975238779568160) (lf 1558297154224209946)) (node (node (lf 7822122132367603810436) (lf 141304359002361) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449468971) (lf 16107233392) (lf 7449468971) (lf 7449468971)) (lf 118211393151171) (lf 123710025195679)) (node (node (lf 837756402579759250) (lf 3473689) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 31339772813353) (lf 119858042454056) (lf 31339772813353) (lf 31339772813353)) (lf 14832771277) (lf 130857454854310)) (node (node (lf 8265006124671624741008) (lf 3424585) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738221977629) (lf 131954818023496) (lf 35738221977629) (lf 35738221977629)) (lf 14295802005) (lf 68727060930637))) (node (node (node (lf 9961593105864873607174) (lf 991287) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123428) (lf 12885991488) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 9445602264933327044768) (lf 51133398294605)) (node (node (lf 118209782145171) (lf 141303956119745) (lf 118209782145171) (lf 118209782145171)) (node (lf 62125695688749) (lf 12483436602) (lf 62125695688749) (lf 62125695688749)) (lf 114912455614661) (lf 9371950412022486253726)) (node (node (lf 12684861595) (lf 3227943) (lf 12684861595) (lf 12684861595)) (node (lf 66524816023577) (lf 125356405981236) (lf 66524816023577) (lf 66524816023577)) (lf 14027448519) (lf 66528037642341)) (node (node (lf 55528357437477) (lf 3359063) (lf 55528357437477) (lf 55528357437477)) (node (lf 106115557138605) (lf 126458199326806) (lf 106115557138605) (lf 106115557138605)) (lf 66526426882133) (lf 132507057823917)))) (node (node (node (node (lf 172037) (lf 16040911055) (lf 172037) (lf 172037)) (node (lf 56627600613411) (lf 3539301) (lf 56627600613411) (lf 56627600613411)) (node (lf 69823216705567) (lf 136354743648356) (lf 69823216705567) (lf 69823216705567)) (lf 119311441764505)) (node (node (lf 1204243) (lf 2072701) (lf 1204243) (lf 1204243)) (node (lf 1417261) (lf 1187975) (lf 1417261) (lf 1417261)) (lf 55531042086981) (lf 139103053766813)) (node (node (lf 119307817394325) (lf 3514795) (lf 119307817394325) (lf 119307817394325)) (node (lf 8855301943827497320592) (lf 16644186232) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 50033081278531) (lf 8302034753247350751392)) (node (node (lf 14966595743) (lf 3506485) (lf 14966595743) (lf 14966595743)) (node (lf 136901614182553) (lf 109963645616186) (lf 136901614182553) (lf 136901614182553)) (lf 101553901350691461164236816) (lf 136905372803301))) (node (node (node (lf 40134926082057) (lf 13577312604388730732592) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005875364007) (lf 3473785) (lf 127005875364007) (lf 127005875364007)) (lf 140200551866527) (lf 9150593986187843240136)) (node (node (lf 46732801187861) (lf 8523604031) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685025453) (lf 14228185172) (lf 12685025453) (lf 12685025453)) (lf 1630279) (lf 53332690034719)) (node (node (lf 10404224882845128286226) (lf 3293455) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579666835849238) (lf 126454038577176) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 5436448837) (lf 15638241445)) (node (node (lf 87045020344130017658339344) (lf 3473729) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 103366643761306) (lf 125357211287616) (lf 103366643761306) (lf 103366643761306)) (lf 51132995510293) (lf 16040960171))) (node (node (node (lf 1417349) (lf 2040021) (lf 1417349) (lf 1417349)) (node (lf 101716168335525) (lf 1089543) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421873) (lf 122610245001371)) (node (node (lf 1237015) (lf 141304358969585) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 16912539772) (lf 11879702695) (lf 11879702695)) (lf 7896134315035445444742) (lf 140202833862863)) (node (node (lf 2214830107) (lf 3195163) (lf 2214830107) (lf 2214830107)) (node (lf 35737953558553) (lf 131952670539816) (lf 35737953558553) (lf 35737953558553)) (lf 15906611405) (lf 130857387475110)) (node (node (lf 1306066984232058915) (lf 3342667) (lf 1306066984232058915) (lf 1306066984232058915)) (node (lf 68723570810925) (lf 117661971955796) (lf 68723570810925) (lf 68723570810925)) (lf 122610110881991) (lf 13429734148748914294828))) (node (node (node (lf 1302663) (lf 843863) (lf 1302663) (lf 1302663)) (node (lf 8560118009301034107016) (lf 14362386518) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 5033730115) (lf 53332555767885)) (node (node (lf 7896026205551489900678) (lf 9482770506747171569856) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 62125695672361) (lf 13422960712) (lf 62125695672361) (lf 62125695672361)) (lf 128107668906183) (lf 53332689952801)) (node (node (lf 14832378013) (lf 3424553) (lf 14832378013) (lf 14832378013)) (node (lf 101717107974297) (lf 138550545711156) (lf 101717107974297) (lf 101717107974297)) (lf 14966972619) (lf 66527500738601)) (node (node (lf 88255274414894044026257412) (lf 3391835) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9298023808194401697964) (lf 139652339056726) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 53332287348761) (lf 62129856897103))))) (node (node (node (node (node (lf 1335429) (lf 13503584176538181550126) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 3318163) (lf 125906229436579) (lf 125906229436579)) (node (lf 1564735) (lf 136354072559706) (lf 1564735) (lf 1564735)) (lf 53332287332377)) (node (node (lf 1695919) (lf 1693419987324829752) (lf 1695919) (lf 1695919)) (node (lf 1342097980676988962) (lf 15435874309) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 13624729795) (lf 68725718556749)) (node (node (lf 84628054252200188107210772) (lf 3195139) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 91882494649641645491191824) (lf 14630469649) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 128106595131529) (lf 12986944728738332016672)) (node (node (lf 1302559) (lf 3195179) (lf 1302559) (lf 1302559)) (node (lf 101717107875993) (lf 116560447045686) (lf 101717107875993) (lf 101717107875993)) (lf 8781650092566125297862) (lf 66527500509225))) (node (node (node (lf 1351813) (lf 140203773452463) (lf 1351813) (lf 1351813)) (node (lf 88859811120685952419553286) (lf 3211631) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 106115691405471) (lf 138553901154406) (lf 106115691405471) (lf 106115691405471)) (lf 119311441666201)) (node (node (lf 10134659219) (lf 1711436585126035516) (lf 10134659219) (lf 10134659219)) (node (lf 4094042157) (lf 12080021511) (lf 4094042157) (lf 4094042157)) (lf 117111478853827) (lf 139103322218653)) (node (node (lf 7969714099905612644488) (lf 3227913) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339638464533) (lf 92369177608216) (lf 31339638464533) (lf 31339638464533)) (lf 13893214411) (lf 1876069)) (node (node (lf 14966579351) (lf 3391803) (lf 14966579351) (lf 14966579351)) (node (lf 1531963) (lf 125356808634426) (lf 1531963) (lf 1531963)) (lf 132505178579145) (lf 128108474212521))) (node (node (node (lf 6198790635083801870468) (lf 141303419347153) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1384489) (lf 3375485) (lf 1384489) (lf 1384489)) (lf 9371810785588751548574) (lf 9150593986187708924056)) (node (node (lf 117108257235091) (lf 141304358756543) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709976289488486564) (lf 15033171975) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98531217821732469624815622) (lf 52232909938767)) (node (node (lf 102814874558611) (lf 3162391) (lf 102814874558611) (lf 102814874558611)) (node (lf 104465954168998) (lf 98967321215016) (lf 104465954168998) (lf 104465954168998)) (lf 7315628109) (lf 7449927751)) (node (node (lf 123708011454623) (lf 3178821) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311931) (lf 139650862661696) (lf 68723839311931) (lf 68723839311931)) (lf 12544200349672429617172) (lf 130857723052202))) (node (node (node (lf 918828892453732484) (lf 1876181) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160359) (lf 10201636888) (lf 128105521160359) (lf 128105521160359)) (lf 106115557105825) (lf 120960977551514)) (node (node (lf 100615582834835) (lf 141304358772929) (lf 100615582834835) (lf 100615582834835)) (node (lf 16040452267) (lf 11274616849) (lf 16040452267) (lf 16040452267)) (lf 44535120437257) (lf 140202699612367)) (node (node (lf 4093911069) (lf 3359011) (lf 4093911069) (lf 4093911069)) (node (lf 35737953542169) (lf 102266661453876) (lf 35737953542169) (lf 35737953542169)) (lf 6376005711) (lf 57731273498665)) (node (node (lf 1351717) (lf 3342673) (lf 1351717) (lf 1351717)) (node (lf 106115557187741) (lf 131955623329876) (lf 106115557187741) (lf 106115557187741)) (lf 122060287959190) (lf 16175177901)))) (node (node (node (node (lf 1597575) (lf 16175194287) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 3473761) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 69823350956091) (lf 126458870415456) (lf 69823350956091) (lf 69823350956091)) (lf 66526963769417)) (node (node (lf 270353) (lf 16712016089) (lf 270353) (lf 270353)) (node (lf 11611234467) (lf 16644087928) (lf 11611234467) (lf 11611234467)) (lf 55530236715075) (lf 123709890977997)) (node (node (lf 88520954929301) (lf 3285391) (lf 88520954929301) (lf 88520954929301)) (node (lf 132504104607919) (lf 15301640209) (lf 132504104607919) (lf 132504104607919)) (lf 8560226109437932765320) (lf 141302345490641)) (node (node (lf 6375612447) (lf 3178801) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184565) (lf 125356540198966) (lf 136902151184565) (lf 136902151184565)) (lf 53331750395977) (lf 128108608659625))) (node (node (node (lf 319495) (lf 62129722499121) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 3441009) (lf 127004935774371) (lf 127004935774371)) (node (lf 140200686117047) (lf 139654083887216) (lf 140200686117047) (lf 140200686117047)) (lf 123709622493337)) (node (node (lf 1220629) (lf 17249050845) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 12482723847) (lf 7315365933) (lf 7315365933)) (lf 117111747322053) (lf 9298167940976811278492)) (node (node (lf 7969822190145161560200) (lf 3260685) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1387139475112755220) (lf 105563317338136) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 13893198019) (lf 1603340847951945764)) (node (node (lf 35736342749209) (lf 3244351) (lf 35736342749209) (lf 35736342749209)) (node (lf 1414163272302936090) (lf 138550948364346) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 8855378520966094717072) (lf 136904835670185))) (node (node (node (lf 368657) (lf 9445818464107210014896) (lf 368657) (lf 368657)) (node (lf 57727649128457) (lf 3473789) (lf 57727649128457) (lf 57727649128457)) (lf 1581121) (lf 1558297154291458074)) (node (node (lf 117108525703317) (lf 140754602934462) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228259887) (lf 15435874311) (lf 4228259887) (lf 4228259887)) (lf 118211393167559) (lf 123710025195735)) (node (node (lf 120407194820755) (lf 3375385) (lf 120407194820755) (lf 120407194820755)) (node (lf 104465886920854) (lf 109962437656616) (lf 104465886920854) (lf 104465886920854)) (lf 14832738507) (lf 128108608413863)) (node (node (lf 7084274890716363292816) (lf 3227975) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723570860077) (lf 123158724870216) (lf 68723570860077) (lf 68723570860077)) (lf 14564368533) (lf 68727060930661))) (node (node (node (lf 385055) (lf 1040505) (lf 385055) (lf 385055)) (node (lf 101716705222793) (lf 12214255621) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933595545776) (lf 53332555817037)) (node (node (lf 118209782161559) (lf 141304224555201) (lf 118209782161559) (lf 118209782161559)) (node (lf 8781505959783715651750) (lf 12214255633) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 99135754527523827993837576) (lf 8265145767599913156766)) (node (node (lf 6241624093) (lf 3309861) (lf 6241624093) (lf 6241624093)) (node (lf 66524279119897) (lf 117659824472116) (lf 66524279119897) (lf 66524279119897)) (lf 7449862223) (lf 66527500755017)) (node (node (lf 55528357404707) (lf 3473749) (lf 55528357404707) (lf 55528357404707)) (node (lf 139100906021045) (lf 119861129461846) (lf 139100906021045) (lf 139100906021045)) (lf 1777753) (lf 16980484301)))) (node (node (node (node (lf 873787397950718084) (lf 140203907735759) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 3424613) (lf 1368103) (lf 1368103)) (node (lf 69823350956063) (lf 139653010145376) (lf 69823350956063) (lf 69823350956063)) (lf 123709622509781)) (node (node (lf 1319057) (lf 141303956185273) (lf 1319057) (lf 1319057)) (node (lf 12550791339) (lf 17046741118) (lf 12550791339) (lf 12550791339)) (lf 46734412161093) (lf 139103053766869)) (node (node (lf 119307817394327) (lf 3416479) (lf 119307817394327) (lf 119307817394327)) (node (lf 132504104607913) (lf 16107044881) (lf 132504104607913) (lf 132504104607913)) (lf 1663051) (lf 141302345441441)) (node (node (lf 10805829787) (lf 3391797) (lf 10805829787) (lf 10805829787)) (node (lf 106115288604825) (lf 138550679928886) (lf 106115288604825) (lf 106115288604825)) (lf 101553310987325458780586000) (lf 136904835915977))) (node (node (node (lf 1368199) (lf 111225344864161882050265136) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 3408249) (lf 100617059360931) (lf 100617059360931)) (lf 105015911309471) (lf 123709622395033)) (node (node (lf 29139004497941) (lf 2089087) (lf 29139004497941) (lf 29139004497941)) (node (lf 12684992683) (lf 13422362631) (lf 12684992683) (lf 12684992683)) (lf 8412670170696942895236) (lf 53332690034775)) (node (node (lf 50031738724379) (lf 3211535) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622757) (lf 119856968712216) (lf 12416622757) (lf 12416622757)) (lf 1679437) (lf 130307766132933)) (node (node (lf 53328528777241) (lf 3375425) (lf 53328528777241) (lf 53328528777241)) (node (lf 104466222637226) (lf 117660629778496) (lf 104466222637226) (lf 104466222637226)) (lf 51133264076869) (lf 9150666052579047833768))) (node (node (node (lf 1417361) (lf 9445818463007429755056) (lf 1417361) (lf 1417361)) (node (lf 89464347826474012186542088) (lf 3383707) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11806208975238779502624) (lf 122610379350219)) (node (node (lf 7822230218758660702340) (lf 141304359002353) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228243495) (lf 16643981319) (lf 4228243495) (lf 4228243495)) (lf 127007486173379) (lf 123710025162959)) (node (node (lf 981871590655615122) (lf 3490073) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 31339772813337) (lf 123156577386536) (lf 31339772813337) (lf 31339772813337)) (lf 15906513101) (lf 1071984270166769830)) (node (node (lf 1335331) (lf 3457353) (lf 1335331) (lf 1335331)) (node (lf 68723839311925) (lf 136352864600136) (lf 68723839311925) (lf 68723839311925)) (lf 990910679573102740) (lf 68727060930605))) (node (node (node (lf 1302673) (lf 1040487) (lf 1302673) (lf 1302673)) (node (lf 8560081976655523119240) (lf 13422862408) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9445602263833815416992) (lf 68725718605909)) (node (node (lf 118209782210711) (lf 141303419248833) (lf 118209782210711) (lf 118209782210711)) (node (lf 62125695688745) (lf 12885426193) (lf 62125695688745) (lf 62125695688745)) (lf 128106595147973) (lf 1843297)) (node (node (lf 14832345243) (lf 3309863) (lf 14832345243) (lf 14832345243)) (node (lf 66524279021593) (lf 126455917625396) (lf 66524279021593) (lf 66524279021593)) (lf 14966989007) (lf 62129454227529)) (node (node (lf 55528894308389) (lf 3424599) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557138589) (lf 131955757547606) (lf 106115557138589) (lf 106115557138589)) (lf 48934106603545) (lf 9298240007367613317292)))) (node (node (node (node (lf 303109) (lf 16040911023) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 3359079) (lf 56628540153895) (lf 56628540153895)) (node (lf 96114251527134608588390430) (lf 138553766936676) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 123709622509769)) (node (node (lf 1543675923) (lf 68726792364093) (lf 1543675923) (lf 1543675923)) (node (lf 3288703019) (lf 10200743943) (lf 3288703019) (lf 3288703019)) (lf 97926090784102505085681668) (lf 123709890928845)) (node (node (lf 119309428007061) (lf 3547567) (lf 119309428007061) (lf 119309428007061)) (node (lf 8855301943827497287824) (lf 16912449553) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 1486230763086635074) (lf 9445746397716005191840)) (node (node (lf 10671579287) (lf 3522869) (lf 10671579287) (lf 10671579287)) (node (lf 7084382990303170461848) (lf 116560715481146) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 123709085573321) (lf 132506789388489))) (node (node (node (lf 79790579942186610048679940) (lf 141303419363561) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6715398561535624495238) (lf 3506553) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200551833775) (lf 8265118743802991411352)) (node (node (lf 83418980732527781374738436) (lf 69826438225983) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906250925) (lf 14362001415) (lf 15906250925) (lf 15906250925)) (lf 56629748359235) (lf 69825498701911)) (node (node (lf 10404368998033204142098) (lf 3326223) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 105015777091751) (lf 131951596797976) (lf 105015777091751) (lf 105015777091751)) (lf 6241787981) (lf 130307497435301)) (node (node (lf 87046200935750735069642768) (lf 3506497) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 104466155389082) (lf 126456722931776) (lf 104466155389082) (lf 104466155389082)) (lf 1531274456747122756) (lf 15906463915))) (node (node (node (lf 1679493) (lf 2039989) (lf 1679493) (lf 1679493)) (node (lf 92919941079177) (lf 1106053) (lf 92919941079177) (lf 92919941079177)) (lf 141300197744825) (lf 122060556427466)) (node (node (lf 30238247673875) (lf 141304358969569) (lf 30238247673875) (lf 30238247673875)) (node (lf 12819243183) (lf 17046683655) (lf 12819243183) (lf 12819243183)) (lf 8486430125394151096454) (lf 140202833862815)) (node (node (lf 1946378261) (lf 3277083) (lf 1946378261) (lf 1946378261)) (node (lf 66524816023607) (lf 136350717116456) (lf 66524816023607) (lf 66524816023607)) (lf 8707854109071898132676) (lf 1908841)) (node (node (lf 11208532131) (lf 3440973) (lf 11208532131) (lf 11208532131)) (node (lf 68723570810909) (lf 119860995244116) (lf 68723570810909) (lf 68723570810909)) (lf 122610110881943) (lf 13429788191944442740780))) (node (node (node (lf 1433735) (lf 843831) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 14630821978) (lf 1400875) (lf 1400875)) (lf 5033746499) (lf 68725987057749)) (node (node (lf 7896026205551422750854) (lf 9482770506746634698944) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 62126769446957) (lf 14227767313) (lf 62126769446957) (lf 62126769446957)) (lf 128106595147913) (lf 53332555735073)) (node (node (lf 12684861589) (lf 3457321) (lf 12684861589) (lf 12684861589)) (node (lf 136901614297269) (lf 139650057355316) (lf 136901614297269) (lf 136901614297269)) (lf 16040714443) (lf 57731139051561)) (node (node (lf 95119098552483) (lf 3440987) (lf 95119098552483) (lf 95119098552483)) (node (lf 9298023808194401697948) (lf 123159932829786) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 66526426882121) (lf 62129856897071))))))
set_option maxRecDepth 524288 in
private def p2469673 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21e45924df5878222926f9c85910b62c8458883d703ee0cca6f8c1f70e6137be0dd87029bdb21cc58e4deb8136026440587e310a537a618088349bcf126c2df4de58da61c826f1c099012a0e246c24de187120d2a6efc1b10e0d36be04c809506a20d8c6d74ddd84761d726edc23b0eb127063bd8afc923f247c4e04dd98cfe170469888a898ab315450b4dd78b2a20ca6eac5951079374e04c8095071209f26e8c87515e221c458a835106e62ba46e7c099012a08d41394dcd8492114a6e5c4990e5937260da80b7020d241e5228906926f24dc03a4dc785560a9422d4da18132025c1b483591b422be26e2c0b70659370e05d85c29b830f0c22a4dbf86d20f0c1954c918136026446b8c909b7b1e6c3a94dbb846a0d3a6dcc92900a536de4358aed10ce2c4442e8b1d0bde36b43bd8afd1b6b18646d9c8731609315e62b8a389b6310a42394daf84f608d45784dad910e0da41ac836d10de21c457c8af115d22c9458a8dab885e36a611a8d7e9b4f02ec2e04da58ef6368e24d872c920b333c3964903920a240a6d0cd9d15e1367e51f891d0b81367621784749b370f5c4524d9981760cb26cbc49b1b2b1cb450c85be9b2707dc6c68d9199821cba6c7c40f1181363605d81f706d60cba6c5ca4313b50ffe242854d09710ff61ff806107f936261e084769b0f0e046c2c23504f5335e1fd8cd69b0720546c0c2390ea935fe1c083469afb232c46784331935355e26d8d569af713646bd87530bda205440980f7011135ee00a84d90ea61d6440a823e9af3189431a8bf09aef156425c4d6b9ad635dc5a7877917a135de3c2877716b135d640a88549ae7025c04d8b05161a18843914d7197e61d845fa4d6f97b61dfc6104d6b9ad6306a6b6c36b007a04326b5cbd50efe2d7227cc5e709f217b263fc69d18fd35a621788ce9acf18dc3914d6589a21d4a6b1c61d0bd1358640487529abf1e4c3aa4d5d90ae0b844264d5b922e282c3814d59845a0d2a4ebca3313ad355e40987529aab085c3ae4d459a8a221a6a9c23b0695354625e875c9a9f331451b4d4d84fa0b7413c4d4b914229545234d49901632626a3ca4d114127de51d89f693eb295c4fa4d45946e24fe48b89eb0b85245603a8915127d334648b8cd09a870f341d64d418d6e193a69fc9eb1496282a69ec153077d34ee3f980669a73290412b8983923e260a4beca3b12f934de69988a49a6b10bc6754d3398aa2662698cc5513d934be21183489a5b08d43aa4d2b88720ee2694c731142a25ea693c6eb1a4b20944654d2389a61d4a690c3cd1975347e11a8cd29a3b0ba404449199232283268dc9b9132f292c4cb4d198d9e179a50aca4b1429345e51f897f9426255a48dc97f1236116268ac4d30bd5344e48c8a3892b7290c4ad4d11947228ec4dd4d0f8dc6198a4aeca4512b931d646688cf0dda31d2686c3e90771342e3e787610e5d34261a484650771341e1f783b89237246c4de4d058dba3402681c5a310a5340641088ca99ff0f1c4524cfd9336095c67dc91b12fd33e63708cf78a6219a267ac381069933ce40888cc99e313642f64cef946e33b65258a4898d710a46354ceb86f20d22674c38119cf10bc1a64ce58c2e1b642f34ce38dca17b2670c6170bcd337e40588ca99bb14cc3344cdb8d1a198a4cfc91f133d33661cc831704f5335e1fc806699ab292c4cb832e99a70dec1a5491d923a27c2668ca150e61333e2e18a19943228cc4f74ccd865e332e4f88cc994262672663c9d3198b292c4f54cc38e623306642899a94ab295c52a4cbf947228ec5174cbd8dc617b2487c90f027d32ee33888a4997328f44434975946a25d24d2c8090ea9248649089a48eb720443ad4cb7803e00741974cb589a632b2659c4b10a2932c651f84ef13b324744ec4caf89a61d624e7ca35139d32b630c85e89923204442a49899922265a487c95f121e26241434cab86fe0d2a654c4d30f2e1d62653c3cd0655287e4ca8a57143d329624d87309937160c64d4ca3904e160c0444ca185321f2a64fc22f0f321d6264ec8090f95326e1768088993323744654c978aa2199a64ac8171927235c4654c91949628da647cb3901762dca646c43d19171bb44694c8982a6198a643c4270771321648d8a18990722b43e14c81922e27ac2e049a1800607e44d04c7f8d36019a63ec3f30fdd31ee3e287cb058a15440334c7985d2079263bc8d5119d31d64118821011124de49b892b80a62426484892a9207240c0014c738a661f22638c0031343014c4818a4312511fc652b89a08fdf1fc43f7806698df14c4636c6e70cbd31ae1f183b898d31f3c633c3d71145319626985e498a321945b9886317c2216460988db18a20da45dd4c6389362f3a630c52d0911317e46588d3115e0ed43314c5d800601d44838a45126d316e49b807498b304c405780ac98af228462ac9191499314e24287c298a3236446b8c1110e2303c4398bf110c230343ba888710ea17bc304860d171a2f3c59c84d3189f03bc2f44c4d846a1d62625c04504f131261b48b82988f2e0c622c373169117fe2ff8bf10c1e2f2a2ffc5fb0bfe2f3a621cc4117060da45b24c4186b20d7c5b44c3f987a30746128761185530f661e8c190ed2306a61ec7630eea308a61ccc3918762f742fd8be0987718142fa8bf098732fa45fc85f1182530de0aa800500cd) (q (ReplayFast.packedGroup 6 0x1aac7008dd31bed398e3e7849b1c4722846f9cd310b7d27b651d89ec9ba7237c6ff49179066245c5164d9f91aa37fa6b9c7771142285e62a872e92af28ec50b46ab92ae2c7442c86aa92a728ec4a946ab8d56255c58e8b0500aa016430d86210d651aae4ab8b1d10ba38044ab8b1d0d562bc404d809700aa0164359872311be388a355cb21160a255c58e86ab1c0219ac6cf86f70d1a18846b98b011c6e23d45728af91112217c57683d701760d9c6cd8a4d147626641998df303ce374c5744e2b86ce381e6cd8dcf949a28ec7314d9f92ae2c7402a805919bf21743594cb38ece37c24eaca3b13a9255e58289571c15270630c8c6492af255c58c8deb1382255c58c8e0111c6337a4e0c9571632202c700895716322c84586805500b21acc4e08d9f146e292c524866b11a6232c4728af919fe2bd421c8e5c9383255c58c809b01321d7c6598b15102221443a987e109a627045884cb38ec61dbc5888afd0c3232ca6cfc87510e22bc458a881111a610bc57c8e2b110e17bc3078c6515f932460778af092af382c4388b150d56255c34b868d1056220c700881b1bfe234c4808a39885e39724abce5f12ae22bc7008e7092af255c700805500b21acc3898e729463367c44349eb8f9e368a4abce5f1cba380435585e701de2b9407a80dd0bca28e45908c911056220c02b8a65153a016433584d309b22bf400b86150476373c4438a37147a28fc5258a33142627ac5248a3112ae381c5768e3315ea0a640f28e6b10ce1a3458887f7161a1f3c3e285950ff220ca735caed160221b405d8203021200f45744e0790d221ac5888de71601373e1a88e0706ee2bb457482011b9d38fe24d85c69c3f0e5c2364a3999221aac700866b0d221a5c5868b010c0a387c51c8a3b141a38fa734c0ab077138fe437887510e2179c2f28b2515e22c542698e6b01de2bf457c8ae50b2a06ec3844e1f8c0a221c43788750bce2c945788e6b01de39a2648c7811c3e2bf2355ce010136025c02a8059192238fc35586b11b6a39fc74bce2516493a264388b1c9d0b235c40888ca9c8b397c58e4e3f90c638fa70ac5f91c2938fe71f8e010136324404b805500b21abc3918e451d0a2c147158af911ce382a742cc9100aa01643578e010136025c74187229c8b380404d8c91012e015402c86af0e463a245888e851c8a2c743ba8b1910de238c5924e45962223c47418b19160a1ddc3b08e449d2b026c04c87cd1d2720244284e859c02026c648809700aa016435787231d0a380404d8c91012e015402c86af0e462c847448b1110ba21ac2f285e7163a2bb4437887510e22c945788b1511c6239c07784d316322be45728afd1d2331a430a8cee9d1f344c4434e8d845e1d52745ccff19df33bc4434e8980aa016443088670d6132ce3af876f19653a1e30a88869d0b2c14741c87310f22c7446f8b24996732cc57e4e1f813602543af87691c3e144a659c09b012a32ca740ca33146139fe47487229cfb16542754e7b9a9e16fa6dac8d90e4532467008c910dee1c4c6da8d73163a1c4c7008e729cf328dc4434e77817633262e089f193e233241964e75891616fa739c871162a39c64378dff164936d664887131c0236d46fb4e6d87860cb249cc93900e939a6572837515f124a6029892913b7290c4ed851e9bff206c4654c919612015402c86ab0d5e324430e86331bf132467008c91163a186c5828df70c362c1446a8db59bfe232a648c86f164a2b945868e010cd639a458c8c910bde28e46da8a3b160a283430c8afd0b2a1c240dd8e6c9cd321bc5928e011c87235c66f4db5947228ec50686b711021c0c57881bb1cd132466da88830bde2bf43228c911c86221a737c879160939b657c8e6b9cce397248cc1bb0e0624644434e439c8638ac5788e699cce2be26d7c3771b5e2ba2648c75f0ede1e0458a8c911631399e46d8d689423284c5084e659016234a731c9990659398640d8e5f90e22c5272ec87515e1396e14c83be9cb319a43e083be9caf21d458e4e5590162402729c8e10132025c2178e51870a11d2719c3cd114938067198b051c0221cc71f4e4d813602647264e4f8f9a202c4294917922e29244504e4d90162152725c8a503ee3926529899f0655391e41487c29c8b2c5470e8afc9c87025c04a835106b20d8c5768ae50c3a03440974e339c662c947008e4190de38fe42e8b1c9c7b0f5c71dc703114a38e66768a0a9c6f025c04a80ef1c6b0e2c0964e339c02016402a86d90dc6218c3574e318f322ba26cec099012e236c6ce4e2f8b2a183c3804e2d906a1fe44664e2b812e02541a8835f06ea2bc457280ef0c3a04b26f5c8d71bd538a60778d629c0707dc3974e0180b201547008e030db21b8c3554e278f222152712c86f1639388e43d8b249c431e2c4144e1f89a62c5270ec09b012a134c3cb86250a25386e3038dee9c3302ec1974e178c0638562ca87009c07380c7058e1390b22c724d1ca3b1345288651d8a209c2307dc1958cc11949383e19785bb0e61383607783830259381e04b809506a20dbc7034e0b90de2c92704c0ef15c9381e5728e0581de04b2701ce0100b2015435986cf0d6138065828df700b2015470086b30da61ac2700cb0510b237b26ffc81b1bf537f63c58dfa8237047c08d80ac9bf721f458a4d5b9ab627aa6fccdb31639246648c8a389bef) (ReplayFast.packedGroup 6 0xce0118032934f00644d34a5b804e3c0252bc2db1e79012e011804a808f008c023404980460122020c08d008100fe046803e8087023402140418056010201fc02b007d010e01580428113297c044400f801e0222006c00d0111002e0058088802f2b5400b4a4b9582005a522cabd002d290e55a8016946b2ab400b4a3395ba005a514cac9002d284e56c8016940f2b8400b4a019572005a4fecaa9002d27ee550801693f32b4400b49e1959a005a4efcaa5002d2716558801693872b1400b49b5953a005a4d5ca9b002d01fe03f801680fb01f400b40398072005a01bc037002d00ce0198016934f296c00b40818102005a01ac035002d014e4da8052800726d40014075940e01d2488ca07122124be514892e922728a4489490d94522432485ca35121525b651a896c929728d44a54943946a250a493ca35124d261e5228986930b290c4c24971948625c24a3ca43128d24ee525893a814b292c052498d949627f24b5ca4b134d24ce52b893292d3295c4fd4967938626aa4acc9c312b1120650984809283284c500493d942627e2158ca330561077651981dc8ae327842b8454993be1522240c9c509010ac64c682b083bb25ac0ee493b92d20772499c96703b902964a080a480eb24f403a492f927601d2029c93300a524b64968052922724bc02940039226000a488c9110005243648680029217242c0014e118efe38426b9c7cf1ae5365e3b28d969af7003c6bd4ebb80723aea4f5c76b13d535f601c8d7c9b930d9c6e44d0988723422782c39d1e091a9e01c86a69e870e0c75a4f418ece380a6d0c3511b41328e01c8ca2860f0244183430581220c120dec08f0379070604781c0837f023c0df4c5191b2314205fc01d017d030600e80c08607024418141fd803e07f20fdc01f03f5039601680e481c700b40714225805e0892111c02f0445089e0178226845300bc11444c38062130a264c0310991131e01884c6898b00c426244a18042128224fc021093d165e04985968083006c020403f803600fa2cdc0930b35166604985988b3b024c2ce40438036010a780c2b51e013cf604c8f3c9d67026c7594e378c5238da6f1c7991bc535de0148d768b67026c2d944e18072138226ec03909b9137e01c84de896f00a425b404b8066012a2d6c09b0b5916c604d85b08b5f026c2d740d3804a034a06bc02501ad035601280d481b3009406c431b81320c6a18cc09906310c7e04c831e839f025c0e741d5812e0752023c033008d0126019804883a3025c0e84c9b8072326a07cc03501f103ee01a80fa81fb00d407e4243806e090a11fc037047d03fe01a80fe896700a425940db804a036a18ec09906390856013821483a7025c0e94245806e0912120c037048112e601484b8896b00a425a44bb805212ea109c0270425083e013820e8423009c108420d804e0832773c0971dcd3c0e0128f0287ff00a41ff4f3f8c42179279ec2b306393cee0dd836708a93ce60c186b31e6f01942024f358a62197a799c5310f913cc626d875c9e5f14c43e14f2d8b0a15dc42a4f2b909e15e442b4f2990f22f72779c531103a1f0a63acc7508462e1c2148ef29e4f01140974f2590fe2f9251dc1510771266651d89989e4705c42384a49949228da790c1a307713c7e3f287e700cd3bc614883b6926b24d403a4ed58db2233a63aced5170e31d47784f1d835a1c22251c4f109e611ec2514f1b8d0a0f7c4524f19816e0f7c1964f1784120a441634f1582da0cb2498c053140e24c2789c67117bd1c5638a88569e23213c2ab885498eb3b545c38c751e1f22045ee4c759daa2e1c7798f0f157a2c0463a4ed19da220ca787ced5170e23847794dbd89a636f2483c90700053c36335865e9e170c0c484c053121226424e4ca3513913c2614b83b69e0f206c4664f058f5e18ec44d4f03815205cc06c4f0183c2084a77fc04502493bf640d87549df7078c1db4ef98ce22282524ca4b1492228a77bc81b11a53bd63fc88d29de721ec5f64ef190ea2fa2777c7af0c4a226a776c299076d3bae2ab850c9dd31b8c4694ee7832e05c40e84ee58782228a771c87717c93b5e3e78ed29dab2af458083811a5e0d1c11a8be51daa2fa41188ed71db53b8643e8bdc9dbf23d476ec7af11353b5e4708ed69db721dc5f64ed98a5e122276bc8cd119e16140d380889dab0e041a3823510e22f92769c8351da3228c767cced14593b361df83b702ea31ea69dc7cd0f891fd63fa8d3a9d9708d41a34ec98ef237a2763cec710f622045fe4ec7971221e45cc4ec597023b0e4408ba09d8321cc43a8b889d7f30a443c8bf4888f08ec1a74445888e020c2224ebd949a283434288a502ce1c0a75dc4dd0aea160c42846a7886e326a352c6a50d4e019a135c26d04d6145275cc1a908913ade2f885be9d6b10b407583489d67155c2d64d958c063652663c03d0b7e331c2774d1d806e3472758c81908762332757c30d10322152756c6031bcd3aae22086ed119d3aa60fb8ea31c053a9e56c80889d4b06942f64935948624d2751ccc106553a864088b189d3f234c4658429120128965218a249d3b1aac66f8dec929b01d4071893b1452253274dc5bf14321cc274cc439069d39fe3b0849b09d639ce66385be9ce323544654e6b860220f26fdc7610e59337e3558dfb00aa0164735885919bd37de40d8df69cd7))) (q (q (ReplayFast.packedGroup 6 0x25c04d86ab0e41402e80581f7161d429e0c581c09c03429c04b809b1c021c92706c1cd0c463832854c5351589429e04b809b0e450c1e12d8257059a0c1a2cbc597214b014c4f3502587964092851c49d0fa23faa33ac6750b7d42861b683651785427e1e18fc8a13b3e4c600509b8c3e319284cc3cf212e36e434187d51141425e34283d111493af65068ebd0b1e36e21e7c3cf212b1f5c451509389163ada848c29505dd423e1b881bb08b142363138e6ca11712142a684b4a11338e43825087a06638ca842c7d32107249c496418f8e02063c38450818b261514419507f837205b4381507d925a2724251505fa0be06fa83dc7d5106541e66998e32a0ef0dac6cc42fd85fa1f5c41a50759c6638e43804f8581263e12839c93103ee1f7651187dc9ffb0d9c7fe50718f2e348a71ac0ef0c5238d2837c62518c928264b48a08a0db103c7ddc3c31f7541ae2ba85b0a0c7418c32f50678ce6419a834c3c31e75419e09b864ea0cb00f427750638346199a830c1bd20bf24bc4b2505d8e0e14fc381505b847a1d7282cce6d1679415e28b87c2a0ab08dc1a3505382e602a4069505192d626e27d7c03100563ebc55b504f8f1a348a78ac3cb1e2941360f4832e9b8b0f2c6e2504b8bde181461c8e6d16810a8e1e788a305460eaa7d9c8031f652a6e3ed8a9aa09303240c25047909a1f0c822c54b0b59410e24685bea0830f1c0dd8454a07f2bb4005800f001a27f2789c67f1e2540f628b87caa0772cec5c78bf317a2405460c4a038ece1cc2143c2d3050d1a2e3458913140540e600689dea06f028405f5035801a284a819ca5120632844381458f8d06163a817c1db05420a1a816cc55114540ae077812aa0530cac1e4902783d231c2812c0bd0661408e3148e6ca04302d42e0501f8172043280ec7931a45028e05180e4a03726744bf891d1336275c05d8607007a126c6f38d6d0dfe13ca80cc1e30535087605e80b51b7224b44818927043a010412b4ffd87863ff280bcbc708122e6280ac0ef2021404e807823b0bda1b847f850118c4e134c2f4500f8476136c7f8500d8936170a805c08d0122096a804c1310cc5401e13f87c4a00b24d462d8db91fd212742e34491892216fa71bcaf115ca38dc58250038be21702800c49b0e653ffe31285149ffb02ec79d8ffb9a360cb27fcc28f0f893fde1e181b308a93fd61e58ff3817a0cb27f8c00f001600da7f7c03d09e53fb63e8859310653fae0fb87329253158c4944fe98d0219f44954fe786d63f9605d8ccd1fb53f8e33e858e9fc31dfc6524fdf9c2e2cfa7eec5950c221c027edc6071b4d3f6605d8b269faf03bc65a4fd596262b3c49b4fd38b023d0c3784fd18c3a39b607785e6938f02bc73641b1836224d44e34fcf83ce36fa7e6c66f0b1f163c3804fcb938232d46918585034e1bc27e4c30108a53f1e1c18fc581de0d221e4c3c91f8707cc1954fc186022a8262ec18918b93efe69f85be9f7b3ef45f085f3179d3ef62f885f917913eee180836508a53ee64408b929f6f1e2c3a94fb58aea16b27d9c2f71075107620e841b126d3ec609d8c709f5f16542784fad8126023c3834fab981a2fcc35b8c0096132c24007800b001a270a4e5c4a10006272a4edc9db138d3ea643c8b6e9e533ca45f64fa798423e9643c8bf29f4706f448989649f4312742df4f9f96e21adc5b74f9d90362fd27cdc66d0b813e664f689fe9f2f3e5c1b98369168d3e5e5a6836d16d13e567ca836106da2d927cacb4706b22d227c9c3c315693e467c88f9317fe1b245f84f938d761afc5f74f91982e2ff435b8c0a9f1f0a2c3e34f8d982619c46034f8b8dd61bb40074f898aee16042894f8785323b327c2c5930b1a24da7c1cf8316920ddc5954f8386c60d845934f818346055a7bfc377007a096a7becc210efa2d8a7bdc2e705d607927bcc2390eb93dde14c8f1f0f893dd678f87c29ee7021c2be87cb154a0a6a7b8c7930ea53dbe2c0857d09113db601c80350bd103f60d380fc9ed721ec5954f6983761c127b3c0f90bd13d9643d8f6390ee2e427b0c40f08322e0a7afc1a302a93d7643d8b809eb730a47acc87f17313d5e2c288291eab020c3794f53810201f43794f51907e210c3e14f4f834e03ea7a6cf4d1e9e183c30a8b389e9f2f3c3098b309e9b304c5a0861117ad3d2e253850c95b33aa456c4f498ef21e0c60e404b812a012a7a3cf4716920d745934f4786e20d6c5954ea99d522fc43008b389573380434a8ab89e8b03d41a44f3d86360afc780c2b30f893aa62fd86131669376651485fb149534364e1867114512b8671988a10f9e2dd256ec7550eba13f43dc4ad998262fe42fe8b4095ab0f343e78abd15a334cc4514acd80c60552564c039006e1d72562c7c3154a1fda54ec1e115392b06594838b16c92af60fb8ca69573195c34c8aa500cd2ad61b281f706552ac6204835b08a52ab62568aa98a661222552c7c305721f2a550c1bb06e2116a54ec2b504192a6e0fa872e95271d9c7544a7f8be2376200bca8b002d292e53e8a4a948b29e45224a4394ea290a51aca71146928ce5498a3294532a045144a13951e284a503ca97140d280653b8a0093fb29b44fe49fb94ce27ea4fcca8913f1278654289e093bf29a44ef49c594e627124e1ca7f1385297e2118d0c8113299404449b594ca26d24d5ca631355) (ReplayFast.packedGroup 6 0x2292357c6af14da29c443a9184a33f1b646ff51778dba45da8c2c85f151d45ae33b88a4a22f19dc2e046af94e21abc88b5163860245062ca883a9f870f4c7e1512187a60cac88cc2a508a5381e33f8e328d5f381c5338a710012001c00291850d5e381c53380ed00460094093805b233e448488c513380b60094011861d024e446688c85e68d5f29c435791409c971e543aa46af9c0e299c8cf91212266001400480070dc6270c5408a7114ea0d4c3578a790cda45ac547862910b2216c8b18a33150a0e741eb8e4b13bd1abe02d8029004a017c30e88630d5e175a8b0c871142544ce899916114e14776841803ea2c321d443f8a8f151246247385133a33e448402d81d31c0e299c538832100ba00240038005146610148999161230b18a48c251db925625228b0d19f2242381c5338a71004a008c0048007000a458c09380dd230a467c53a83d722422a047038a6714e20024003800510ba0e7453c89df0cfe366c1a98a4d14a626644d1891f0656373419e5121a2c22a5c0028009000e448452586d91c0e299c8ed8a7110ea21fc5478a8911be232c8c4c825231144ce8cf8a7514e200240038005080e10244e283b72266234a8edc623004a008c0e280ed024d47664dc8ced1b35475e17187c4a3ab0bb422551d3852e10ec1df51d187ae114a813c1f3204d3fce1ea8ff2a39f238c4654dc186a610246e0513385ce44ca8bcc02900461eb48bc51cd805200942eb4e0794e2002400380051c0e46128e5c029004a185c2eb51c984f229a28e3c1d918e1471620283b8a3870a5c1df4e0794e2467c53a83530012001c0028e071502216451991bf2383217452251bf87ae454605d867f0c0e3322703ca711c0e445a4f8c0bb0bee27c46d34e078202002400380050c42217453c8e070cd62164519867722a2270a703d19f14ea0014003800910b228cc1eb8a7106a602ec70351bd949a366a8ddc7cf115538fe3058e3ea33f29c48cf9140a03702ec80d51b98af617b28d5c6392355452643b9148a36f23cc3d4889aa36b07dc7f051698f5645a284ac3dd212946ce24c853f09d546c61cb90d0a35f00a401185ab0c3e14528d6c709021a165402149ad922626b28d5c39b21a146a60048007000a188431c863514fa27ec53b849b2211469634388a0a1a3009401190d0a34318e4868519f94e246948cf8431086602243759116a33f00140038009233e29c48d088cca34f0a5c04451a5a33e29c44658007000a00248d0c8e12309467e5388009000e00148cf91a1230939660a88e58a347010c08451a18866238446786ed222d439e05d90e6a33f208c899519d87c60eda8cdc009000e0014335865f1a194666170831aa32f1ad44694ff7881a3fda6a7cd4f0cd617028cac45902ce114a8c9c8d91195464631385e6a31f0bc42c4883ca31b1b4c467518b8d6e38528c4c8270111461e118842b0699461643a8a12a30714c40445181852e1f128bfc809203945f64378a96a2f710bc67951698046009c8b451798b5614528bbc6df011145d64398a12a2e721cc53e5171a2a6292a8b7c86f142545b60d68124a2d721d45385169862e09f28b3c819102e02228b2c75505ba0c628b1c05b004a008c097812b01da074a8b0c87b14e1406e0fb901b065d457e02e8023004e09e413e82dd063932ce0048007000a1e443d589f91966277a8aec1f71949456e67d830104a545663af8009000e001447a88df11e229d454b801710ee1f3c6338a89149a1e648abd0f913bd45564f685c0a2a70094011902aa2a31b3c33190df1a31453e1eb8e1095a32b44196514d949a228a8a5cc851fd544ae3ce912b15092ac61808ab0a2931e5c54451478ea61d6440f823ea28b21dc4fc4905893624128a1c1f70ef20c0487989bb08a5450643d8a96a27f04bc095819903a541ae014802300be14448358514a27b17c489dc1bb1ab6369a89cc49b226f07dc74d51358f2e1372899c821011144c61eb87091c7222aa897c49b1d3544b63e78016a257002400380050f561ea44ef8e1114ed44a624e849518e1449e43c8a7ca24b15f43335123804a008c0e180eb024944864408a70a23f0684221511d9046233288dc125223306740e95117910229f288ac7db07b222aa889c7ed0fd6019a888c7a90a29443e3368fdaa21b17dc6e1510b8fc22132884c5f70176441e4f885c2a20b16ac289510389061382880c5ab0e4943fe2fb8da6a1fb0ee415b83bea1f70c043c1883aa1f307dc87950f7942a28b287ac3db036a116a2cbc8a311420f6c1ec853f0b2d43ce4ab872ea1e306740e750ef88720eda24fc53b093d43b6586800d001628a2875c6630cd2060c2a78066934307c44d050e987ba1f6c45150dd806224ac86e4d7d9afa1792873c3cd0cee3322872c6eb21c7209446950e191ce3b5286fc19f01f143762b6819518b5436e11a838904f14366058832ca1af0f5c1b38999065543563d380450a21434e006800f006943460e6812ea19f293471950cd812602342798afaa19716a439250c9839a0e0c09750c7862a214a862c9890659430e3ba8b58a183217485fc85b17c542f615e831aa1771f3c41947dd92621f7285cca4712d219324b3c96714a542de17c8452a16b073438f4d9986ce3662859c4f7090612d2858c4870af61372857c6db0dae3fc2856c02b005e2b2c0fb8256a157)) (q (ReplayFast.packedGroup 6 0x33b445187cf1516229433f84bf95020024003800510e221cc4378a8914962a5c248c6d911c637fa10ed1230012001c002811714261d7c4438a3d13ae33ec51b8997198a28549088a850d4229e453a8a5d003244ac545821d14d21eb43ca8a7713f2126c3968ca5055a07c449f80b5017602f425f85410a8e12442798903124600fa25fca6314ba00644958db9124a240c01f84bf09dd08763af9211150a0024003800503ee4564500879313f2280c24e849524222a140fb8a6314ba00641978fc3017608728acd21122ba2a12895d1230012001c002811714261d7c4438a3d19f628dc4cb9211150a29d4357912b13be07dc1808f9304a6271410b8347087245f2895c82b0012001c0028117142647a4357805d0046009c91141178012001c0029245022e2a0400380050012217c4fe86a114f229d48919211150a45dc54b912b11e2456400b915f22ae1de44ef512ba24629d43508a79022e2a048bb8a97000e0014004885f13fa0f5c9088a852352001c002800910be27f41eb889b0ebe455c8958a8aa2af48445428009000e001443b87cf18d22a24526923122ad45de00380050012217c4fe83d724222a1446f913f14e646a444d912b002e2b546348a69149a48c44ab89f913d648da89fc6af087223341a388cf05d645da08bc007000a002442f89fd0d5e484454286a114f229d401280230dee472c54b924f14ce48d489f863b022e29f453b8125093603ac42c8a3307ae19fc75b89ed149a46ec7198a8b138a23748b38d0ca49f001c002800910be27f43508a7914ea448c926d1bf2489492e7a788cea397001c00280092396491642c8a32a27f016c0128023227d472e00380050012217c4fe86a114f229d48918879149648d48df89fa8d4321743504d0d88722332350d211150a001c002800910d627f453a91231426343492291cb0cd61a845198d9b149a344c443887110de1d7c3ba8a89152e322c54552458012001400391c9a2e6284a686c009000a001c509924513f629d45408d0d000e0014004886b13fa448c9088a850d5e0d241a5840710c628cc1eb8f3b1376344c44388710efa2a2411a8a689a1b2a040048005000e49144fd886b13fa29d48919211150a1abc01180271a1a101c1a2886314660f5c79d89bb1a26221c3af877d2391343635780050012001c435924510e6292c07b89fb248e3434924c8631465466e46b88ce9a1b28dc6768007000a00244fe8a7500ba016c44e8405233634346cd5247a246484454286af110e21c43be8a891d9629a28cdc3d7150200240038005146e2904676891f1e76491c4e283b7052e022429886e12336366a923c05b000a0e9c2078cff02aa2a5c3358d0ea48b491430e9172822f1abc02d811703a6066c1a452458d5e454c8b9523b91c248ba91ad23b0d5d48be43b8a96a24700240038005245e2a3c42f89fd22462a5c92289fb06d648d2922d123152e48bc54783510d5e0024003800510f2292c91dc62922a548d65349145a4624512891c007000a00241a8922f151e217c4fe912314ea0d941b38a6914ce48c44fc923523ed48de3d78a00a46b1abc02d80250046110491a8345024a48ec095523580ba008c013827304f21eac90451f78d5e0d240779238a2470d449178a8f0d5e10bc470834923ee448c077923514f947de357842f000e0014004885f13fa27ec1b5923714d14626003918923ed490e3579123085e0d24470805d1136045c466847522ce4662920c585011148fe24d923d8cfe16fa91dc63903a548de0048005000e0d443578ecb13f248dc91cc87d14f947ce46e91f2a46f1abc1a8834704620d2400380050012217c4fe80ef01ee27ec04483670dd6290c47088cea46b21f45449189119948ce35a88cea4631abc011802721b71e6486d522f86a21abc02e8023004e21c4544922f246229a411a827304f20b7c3ca922b063948c691786af0012001c0028373244a290a917c6af10e22a241a88009000e0014765834913be0ddc533887301de292a8d3d21b234d48b6534922b8d5e21c44378a89152e48a62178eca94e30f04538516d8d5e00940118407068a45b422b52278d5e4896217917ca44708d4765920904e5488632f921f8b0a1f0a90ec0892437208437388d2a42f206c3ae5211a4220024003800510b6284c357887110e621bc5448a4b152e485c1a780f7231248663ae85e311a5485e0028009000e216c5098873149621c4544921110de2a5c87286af047a0224376921581ee234c909c7510bd948460048007000a216c50986af10e221cc4378a8914962a5c21f844101124624907c4db0dd648363ae920b868a17b2904c2df0639475e12082eb23ad481e469883f119d48161c1920381de34ba900c0ef0c463462645c6af10221d5411e8d5701121104645517b91ca45ea8ffc43f088202228fec2e9048147ee0dd80bb020d47e608b80fb0c4207428fbc2eb048147d618083d71da547ce470915ea3e30c0422988a323df33b44dc51ed84820d3a6e6c3211482247c51b899714ea0024003800513be220c357821723d6101c6e651eb8d5e0d1c1a780ef0749373621c8a73078637346df51e791ca479a8f4c87113f1479e21788cca36317bc0048007000a29f46ec86012362299a8f2c2d7059a114a8f1c5650b35478638485670b31477e3e78da4a30b12346384a718cfe) (ReplayFast.packedGroup 6 0x20c07b91ec843b03dc1a7411787be02dc1994027822e1abc0048007000a009c1948a97085e0d241a384bf0982284c10e8a71119a233c0d3918894e31abc2178009000e001447288e723d241ac014802300be29c44698751104a16c42874a718bbe45ca10ec1170d5e0ca454b842f0012001c0028027097e13045098349068e484410e88e50f6608f43a688d3034e02248729172843b045c3578329152e10bc0048007000a009c10e84bf0982284c9238a3719da29c4545879323d129c6357842f068e4844542805d10561f3c3d9823d06363b9423744c1800e1abc217834711c213043cb824105d62332260c8e10d5e10bc1a480052486226c312924a897f1abc08b8329152e10bc1a48027000a12fc54787af23e63c14777924a897f48ac08b43298012001c002832922de0024003800522890ca610e9211150a009c08b91230d5e01740048007000a277c25f801710ee2a244378a8f10be45244fe8ad5138a108c6978347047a0c6c71688f5065241aa25fc027022e0024003800522de46dc194c625224d087608b8009000e0014519821d152e21648b7421d8d5e10bc733821d034e0d2210ec6af085e399c46d8347119a0bac92040278012001c0028329142645cc53b84bf14f2448c10e875f0012001c00283291426221c51b81170d5e13048a9917d0012001400389fb0d5e016c2178349068e03dc8ac8a8103a2009c51988db119a11d41329188804f33b46629211150a00940048007000a009c33f8a711c7e0ce405d89fca2b31abc6f8c42f21c1130625f8009000e00141948a13022e1abc260834901de191c43790e1152d13060048007000a284c9138116897f448c10e875f0012001c00283291426221c51b8ced022e1abc26092251be20024002800714261abc1a485df22fa1abc1a39211097d37c60038005001221ac4fe86af239a19ac4318a331c6627142118d2f068e03dc00280070012218c51991cd0cd6016c45288a107821f341dc83b702ae196432d82e30bca1f0c2c18088996737c435744c18012001c0028329239112fe46788d311ca1d343d84329843a29dc08b8009000e001425f91c1150248445428007000a002442f89fd0ebe126c19489df0982286c48e85bf0cfe4912260d211236a2a12194d211150a2a040038005001248c48b489f9002e16541949211150a126c00380050012217c4fe8a1b123a276427584c1149648d46e189fa897f48445428007000a002442f89fd14ee46ac4fd885d14f2126c05d8ccf00120014003885f13fa217453c9211150a126c6598017236a29a491889f9065327ac922421d94ee045c9088a850012001c002821d151e217c4fe84bf13be1dfc42e8a790936456454091ab13f602ec19485c2a2b34844542811710ba29e424d8005000e002442c8a3310be27f425f89df03ee1dfc33f8e9a865327bc6428328a25719fc7314e2d80b6001444d8475033247e225fd211150a1abc0118009000e0014013923122d209f44fc801705e21d9491d885910ba28cc53c87cf10ee27ac54b8a15085e28b4716421d822e48b48919211150a29dc3bd8887146e33b40128009000e0014013821d225629b4432833910d628cc53c8a71097d44ae53b821d22464844542877b110e28f467d8a37142a07dc194872f24222a140fb87cd000a00240039211150a29dc24d8a450ef647a453b86af001220246b08755042e094c12b82f1007a3aec5338df18c3a454a194d2111be22a1210ed211150a00240038005002e087452283290f9e4922350c48f0e610ca60048007000a4844542877b002e448c4438a37142a0874522886b1c0627f210ed12324222a143bd8887146e28546d29211150a002400380050f9e28cc432915d13f9045e8919211150a002400380050d4229e408b8a132256005c3ba8887146e285410e8a77065229b443291df1465087653a8009000e001408b8a13043a44ac00b915f13be448c9088a850eea221c51e8e811482247c8d48a9722e600240038005002e0c04014802300be456428785110b12187c31390fb150216c44fd87f9211e15dc20388d2a2b30024003800509a647a2895d12b14e629d40038005001245b44fe83c3022e284c9088a850d4229e489186af065228048ac91af248e0d241a38a37132e3e4c1968a69017608c48bb8a66a35f001c0028009022e284c8be91ff0d5d45b602e805b004a009c19c88650801456610e8009000e001408b8a130052008c2d0850f099e45ca895c21d005200940118009000e0014013912b067227f48fd8a4b065228048d78a8122da45642d084cf0a1d45b60048007000a045c50986a114f229d489186af248e0d2451f897f239545663578437086a0222194c21d0012001c002811714261a8453c8a752246484454286af0046009c3bd849b110e28dc5208a15123e45645348279046a09f44fc82f1194a24fc05d832914ce45b48fb51fb8012001c002811722e944ae357912b23522a5c21c88d70692233446781a722cd472e3578009000e001406e80ef23f627ea8ddc1bb020d44ae89591a9152d44ae0028007001228cc08b8a130d4229e435784392256491c5408a370cfe33b46fa51a980120014003811722dd45de0758088a257238c89f421d8012001c00281171426009c012821d14da0ce41e0886514661a8453c9211150a448c3af8887146e)))) (q (q (ReplayFast.packedGroup 6 0x8f451d80888b2f48445428a63003216742cb85691d91227e2b280e114da21ac53c8005000e002401386af22460dfc5099211150a0dec4ef877d110e28dc50a8da48acb0384536824b10d629e40028007001228cc01386af22460dfc5099211150a0dec4ef877d110e28dc662889f1bce1594500424b800a001c0048a3314ba448c01386af01c229b41bf8a1324222a141bd89df0efa221c520891f147a275c51b8ced06f229d4531801922b2092c87a8aa111461f3c3ec872b0aca24ac53b915d93ca00f47f791e309dd159602f8a890d5e009c0708a6d06f60de49088a8500ba1f343e78a8b10121e4c8b2915c8497002400380051466009c35780e114da0de453a912306fe284c9088a8506f6277c3be8887146e33b402f8a8905e20c04545880911461f34125915d1401092e0048007000a28cc01386af01c229b41bc8a7522460dfc5099211150a0dec4ef877d110e0c048ac824b147a275c3958fef09de159425f9211150a1f6452e91230012001c00280270d5e0384536837f14260dec4ef877d110e28dc6768a63003222942608689214a166a8acc05f1512002400380051466009c35780e114da448c1bf8a1324222a141bd89df0efa221c51b8ced147a33ec50a88a30f9a1f3c545880922b20bc4398915d14ee126c25f515da24600240038005004e1abc0708a6d06fe284c9088a8506f6277c3be8887147e28441bc8a7500be2a243c988510b1216ac54081bb09821c228acd211150a1df40048007000a3dfc1298a01042e357a52ed1230012001c00280270d5e0384536837f14264844542837b13be1df44438a3719da0de453a865314661f6c1ec88a28ca703844328a6c81c30014004800701c22914080865314ba4922645c19f01f52976227832100be2a240138a5d191629346334c8b804e017c5448321089e29740048007000a4564545885d14260e94439879510de292c6458a96a2b3344c02f8a89224648445428009000e001466a8a8f2462277c8a9c77921f133563ba888694bb484454286af0f9e2a2c4048a5d199b1e546964a5d90ba0e92329c0050012001c9088a850d5e009c8918a43070a0e0450989df0efa07dc4438a37132e0cac0048007000a03845228009000e00145219249224600240038005004e1abc1c28a1324222a141c089df0efa221c51b898d132e28540fb805f15122af44e284230e5e0014004800724222a1455e89c507821f3444f87cf15160ee41db880902620a5c3e185170ca6270c0a8918281c34844542802722461abc0048007000a038452183850702284c4ef877d0eb7221c51b89971b19038605d9211150a0c84080805f1512009c8918029004600240038005089e03841e991531336265c7408cfb137228dc3ad89df074a0bec5508ccf1502280431a87970a2a16242d58a5d002d038605d9211150a448c07081f7199a02ec66a85c2999f126c66791b499ab038422780270642040412383a5112602ec9088a85224603840fb805f1512113c01383210202091c1d28009000a001c24d8a010f2e3354516897b0052008c28a858914ba2a2c2d5924d150129769088a8503ee017c544912306021de441d82530ff2085c3aa493f8f2e00a401184d30c4a1442070c05f1512448c534875b146e28fc4bf80e08eb7002400380050d5e009c1c48a1300be2a2411a912324222a1444388730ebe1dd43bd8a4b10de2a2c50084d30eb62a5a070ca69017648445428a630052008c0048007003200144cb832f1fe607c449f849d093612544958a0101c224943cd8a4b0086134c08685110376187c54040e194c6297400c8db91256240c49280e12345454e1e981f90665017e0048007000a1abc013805f071245828a2c6e50bcd449e26f85ec9c5b366c86b8a4c80bf017c91c4c3785f607d41294a65a4222a140fb87670052008c0048007000a21644498a3307ae0ccc4cd8c851e8232943e78a01151616ac88844c18012001c002867f097f21ac522405f80be48ba194c1f719a9017e260805f0d5e48445428009000e00144ef8767097e29d43a2912308721b8c19488cf11a61fe48b39189002e0d3c07789fb186e2a047168a65078243bc173921c9c5b448c9088a850012001c00289bb137a344c74088871d922a3c3e788d5146530de0048007000a237c8b0405f89821abc0048007000a277c013805f1c5929ce389866294cb0024003800513be06ec55084550602101c545832922ce234a02fc4bf14ea29cc83586af24222a143b380272246299402e805b0012001c02f80051f2626744cb891d146e221c547838b10ba27ec53c80bb1c22280431288770b822a5c33586e30cc6179c0cf8c36898300240038005004e448c4e184c1224d41ae1e1906b14d9449e53986af0012001c0028871151e0dfc1c5885d13fa27ec53c90e7248941ae0048007000a0f1c4328a329dcb0f0c54944c18d5e130421c922e9c5b38b453644c1800a016c3a2832902ae002400389c324222a144ef8767004e448c3578ee513fa13044ce8997123a28dc4438a8f071621744fd8a790176445c9224ee5800a002400380270d5e38b61bf916089830024003800513be009c8919211150a1abc19081f709820e2c42e89fb14f202ec1998a7187820ee2260c4bf0e8a001c8f5824105c60efa25fc0270d5e00240038005070a4582194c6af000e) (q (ReplayFast.packedGroup 6 0x3a5c59088e323be2c62862c6ab160a026c04b90c50c3e47f438e50c595fa2b948fb91fb0c1a3a5c590807900ee01ec4378b2511c6239c58c8af910d21e0481f888701760f5c86251fd8db2382a8fdd0ab1c1547e61e388a2a3ef2b941b7886915d947ce1ec8452a3d7159c2b788329d2f47ac47488d91d2d47b6299865e989b1e3c62651eb9c26382c43990aaa3d31d743a982670f71478e6968ae8a39b40643e251cb83ee40fa8e4c66d161147061548452a36306bc22a51af82a60ef28d5c49b15f946a63e78b18a14b42942cc51a793ca16628d1c07900ee01ec33f8677161a1b4c58451898f9e45bc39651838cee22828bed1ef08a945e646f8877164945de0a98666a2e7165424d883321ee1cb28b8c67f0c06365a727c09b0132393a8b7cc85149e22826d8c099012e36c28b6c6211c0142ae58286d9215545a623a84290805459e04c8095046a0e1c13d5165812e025403c807700f604b40938391015e40fc1eb8ad0a2c304bc09680a701fd457e3f48b2098e307c463851038a26440c28a51598fd612ac3e185830911455e18b884e9dbf1e3c76f514987f61aba6c8c77f03ee36447c9513f87de0eda899c34b23fa0d22892c2990f910fb61f583ed00cd28ae48a8a2a98f31eec1618c791341448e21d91139046234a875d0eb0cbe198c29881511e3e43d614b83b705da1f12875d0eb052e43d432e8531077206a478f50f58f86199c2c281511e3d43ae1de865d0f91434e45088a50faa0f446dc50d18dca42be0a78662a0f315740c18066a0d705c40aa502b92ae1cc2809c5ab0c561c6a807c7951fe308cc3aa4f878fb2372a0b3c58f0e021c0c2c58167126d3e0646d8d271eda3c7c7bbc6ed1eeb10cc4674f6d91b63d4e413843111993d3e84b8683079e3c2a78fcaf1001a002c0078a349dbf1e543fb4ecd8b5623dc3924de58042007c3994dcd8eaa37343a94dd98f2620246b087551b9b133411d80389aab1fe46aa4cd7a24a198a659c5f1017a31ec63fcd3f0b8131f6572800d001e002c4fd4c7b83721a043814c5797ee2e847dd8bb69593233c7a7834e957322045474a9796ee21fc5b24a8f90fe2fd2545c61306ea3354520891f20d221945764a8985fe24da542c81b0ea5001600290ea950300148574a7d800a434a53cc005222529de002900e94eb00147f84a6d800a404a534c0051eed299e0028f8680ff001403f4a65800a3d4a531c0051ee929760028ab880fb001403e4035800a00d2040c005010100de0028036947700147b64039800a00e24e1c00515911fd600287f48d4b001435249a1800a3b3249fc0051e3d22ae0028cd6913f001463f4067800a019a3f7c00518f51abe00287ee8ca7001463e459d8136025c6f245978c62049a2b2c54d0a6913063e7872e897f0ad414d424b87ae22aa070c49d092a268202fc1f503d631c202dc38108463b2a014c1f1065d009605d8cce804718d48db401981ee0d22004c389000f1eac44d40058d5e00240038005003200a4536802306fe0df450989fb0c1a12fa011c02914da00642f786af004a008c0048007000a217c4358a1314f218342fa8a672056292a014c0190bde0024003800500520d4402d8a8f00be299c42e8a79049603845008a8121a229d41b28a6922f21ebc8af405f80be29f402d8a8f0012001c00285f72381017e02d8a8f06a217bc0048007000a217491a8a7913f6092c070836b06ce28045408a691dbe290a02dc3510bde1abc01280230012001c002836906da0dbc5218a6914ce40ac8d84029803217bc3578029004a008c0048007000a016c02f8a130c12183430285f51402299c5408a4b01de049c2608a8909a617ac388850c89830024003800522c2017e02d80190bde1abc0048007000a0384540805f14d248c41c489f9049628048bc87af22be48ec44d40e18d5e002400380050c0e17c45338a4b071648d202fc05b24222a1400c85ef0012001c002805f10b228cc070889b049628043d49149002e2a5c56a913f1389092e2f786af0012001c002860b0be645c453340e1a4222a140048007000a23d446f88f114ea2a5c00b877922ad017e02d80190d5e0024003800507160e144fd8a750c1617dc05d8a01149624fc53289f880b700240038005148a016c002800700120064522805f0d5e21bc4388a9710e62a2452586d91fa227044fd861514ed017e3578009000e0014540885d142637643098a67196603bc1c1913280bb41e4653405b90ba2a3a013c81f230100660028009000e1abc013801914ce0e2c509917d000a00240039211150a1abc013801914ce0df44fe838713be07dc1c18a750716284c891877d110e28dc4cb8dbf138a017c544805d00b610e40708a8b102233cc46988d7080a43bc6958f8103461abc21c91a681c30014004800724222a1435780270032299c1be89fd070e277c0fb838314ea0e2c50991230efa221c51e8cfb0602094c6e691728033194c00c408991ae233200cc0190aca03845368005000e002451980270d5e448c1bf8a1324222a141bd89df0efa315c443401980120014003889f140215940708a6d04960f044358a79004e1abc1bc8a7520d6271451983db14ba448c1bf8a1324222a141bd89df0efa221c51e8e81146e33b402f8a8914c6006426086770d0e270c49589e50b2e39ac54588090f263dc43aa84d1067e) (ReplayFast.packedGroup 6 0x2c342ca8a99011629844cd89951332321474087f1149a3754419833d1142425c16880df0d063d3c397872d091e017a513ce1312e332e4513897115f1289e7378b25197216745868a2b163216542b7861100f201dc03d81bb06ea3a1c51f8a110e121c1c35a8a270f9a206c3e288d3080e2a2c57a886318be47245804a279cba16745868a2b163216540dd86110ade0dd47438a3f142239bc51e8e8110661fe441e82f91cd62ba43848a41123e275c11a875d097a46cc5134cb98b3a2c345158b19110616542b786111cde2c9459087cf19722be448081bb06ea3a1c51e8a3f1d02284441987070ff21ad44654cb98e4e220c2718a2b19721ee47378b251b56397265cca2b16322c843e7872700ae01643fb859d161a16542b784e31d3a39bc592807b1b5e3a1c51e8e8110661fe43a987c50f86121c29a84dd0dc638043314a2b9cde2c944088249163a28ac57487951a5a3972515c56f145639bc5928249163a239457c83751d0e28f467d8a37198a235c5908227007a095c0fb8aed197238c64358b009b63244c4a280c0997316745868611247d28ae7378b2504922c74408856f0b3a2c34308809b013221543ca8ae906ee32e404c809b1cde2c9440888550f2a2ba442987cd04922c742b7872f1b4a28ac5804cb9990a32e266fc9d3142a1cb2515c1f710d62bb22b7ce6f164a1dec3bb8b1d1632092646e8cde844f39bc5928217245a2bf4113875f0eee3a843aa4227844e2bc410b856f0eaa09243c88e568493089c57882491cad07660ec872e900f28ac4034a27907a2c943a2859d161a022c53081bb05fe1c1c38486b523d6234c4038407144e478c22a49719cde2c9446d8a391e0d092658c8971145e1674586922d15fa165410b856f0eba12f43aa86110f322ba401e84f113a6285412489af9d06159a124c2170eaa1e64574859d161a2bf42ca883d0492400491149718b3a2c349168afd0b2a085c2b7875d097a1d541138af1244a18444ea8d1309e2489c01e8e31163915be737881b1649159e42c8b20844f39bc592881b245a2bf41138b1d1bc62ba401e877f1cde2c947298af90b3a2c3430882170eba1d5425e8791163216548ff84f10d6a27547388a2f16421f3c73542279cde2c949168afd24521dec2ce8b0d0c2239e4113807b00f201dc2b38af9042e39bc592842f068e0de481f81f7048e48a49168afd0ef6220c0808a15132e15b457a856f08ca0fa46798b2123521cba2b7ce6f164a10bc1a787271d3a01dc02a8db121de0ee473488e502ae03ec3dc86e30cbe1f043aa456d8b3a2c3455e901b1642218c5804567a45a2bf4113803d048e39bc59292290ef6220c2ce8b0d0c22085c080844f03763a1c51f8a4112fe247c08580dd069e0d2c2038439074a115457a83c7245d089e57482171cde2c941138af909cf10bc6bf422780f601e403b8ae9246240fc7378b25245248b457e877b067616745868611042e1d1454c808b14c206ec7438a37147a28fc5208a15132e3a044eb897f1422247c91a834f01ba041c0858dc901762c0491b82d7044e25cc4bb897112ea263c4d784e7032a108403a83c31b7e15bc2b6856708b6371c2758305210224aa273c77b0b3a2c340458a610e0e4174273892d03f21cc291bc59d161a06ec22a83d710c62c8291ac59d161a101c21c906915e948c67378b25245216745868217013202541bd827b068e1e542038439085e2c6457a8af9244e290448f9041245f2194590522986a20ddc1ba8ae924522be2916c2171dfb3bf458e922b1cde485c592522b89a636ca913c61319a948961ab836315da217c58e4e1d910221d45828e1d16393bf67378b250f2e3bf26afc8111abd39be7128e6f244721745804e6f8b3a2c3443b8b1510b22c84741867f114229344f6922315fa387473752238b3a3ab4586521d8cfe22828ffc77f007a0dc40dd83010b2a1c1c5068a0f12fa2754740825b1fde1cac6ea42a985520abc22d51fd8a8e15043844fd78b3a2c3430286130c1e2c045728fd715f9478e0b7892aa37f24ac4928040a1571d7c3be91e29d2b0d9c8df4e838f9e2c643c88e949c83026404a827d03be09ea700c07700aa3804008829902a9380603c8057136a054c14d4909890e137a316c909060916763168e010b3a39045804e01964a3a0c2ce8b01160a185c8554df980220552316c59d1602380431686171bf1468e1ed8e978d12229271bc687092e16fa2cece97164a389474b8b250b3a040431c8e0110f63a0c71b50c5812e025402a812f025a029c06c4e978b3a3a5c74190c495130be454450c5960a188c855c09b012e2c1435586d90e393a5e2ce8e01215618e46f64e278c9a228428b8da78f9a1f0a66fc09b01322044713459da18a2b9474b8b210136025c03c807700f647f48ff8b2510e6220458e8af119be394c390859d15f21ad48d18b091b4e27a44f68969149a193c8b58cff02620f046958af49b4f17dc6d3921190be2bb28ffc879218947f674190c4a2db02ec19950c595ca3a5c590809b012e01e403b807b160a1aac8628b1d0c421c743678b090cee45b48fdc85b162147de6cd91799a62445a8b6ce97164245b44788b1922f22c5470e8afd0c16398a862cae5218a2c448fb837515f2382c47390aaa3ef2c148fe860d23f61aac582809b012e1c7430f8afd0ef6221c51b8a151c16))) (q (q (ReplayFast.packedGroup 6 0x265c67d8dbf04a62bd410b8e9887c3037c5728b1d10ea2bc44398b0501de00fc7378b2500aa22b403c805706920d2c46284392399089e0f0820e812f26b41f04055807e2c7406f8ae50b3a089c4158901144e00fc2ce82271056240458e80df15ca015443a887315e2480c58240558bf600fc2ce82271056240458e8e6f164a026404b805700aa100c51c846c8bf700fc2ce82271056240458e80df15ca39bc592887510e62bc458280ef1a69089e01f8b1d1cde2c9458c88e515f2089c1a8837306be343c5744227963a17ec6ce8b191642022c4438a371922292401f8e6f164a239457c822701be2b9458e8d9d0116221c51b8da119da20fc42187c50e4e015c4528cff07822bd414c820f06720df472e4da1998a037c572859d161a02bc0688b010cfe1702648cced198a285406f8ae5163a17ec6ce8b211632089c04587ad07222bf452488a5078221ac5808ca50936079c2e380af067117ee01f8b191642089c7378b2511ca2be458e807900ee01ec81f836907ae17ec64881f715d21e5472f4c9181162c744438a37132e0caa2fdc03f16322c7441f859d161a17ec3078b0515fa407472f430585321f12113ce6f164a00fc4728af901162c7406f8ae5044e21d4438887315e22c5458291671fae2ba41b98c5f110e324457642279cde2c9404d80990f9a202c428408b963a037c572875f0ec61df458a8ae922ce397201fcb1d007e1d7c3ba8226807f2c7406f8ae51cde2c9404c8097007e2c84182808b071a28e423a408b9b3a15bc57c808b15d20dcc64888869b3b167458686051c6129262ce8a491619022e06f8ae50722022c1af8d0f95e2037c572887110e62c545828cd1846a32e6077834a8117037c572808b1972221a045c59d161a183c0458afc997315bc648ca3719da167458688a1149319fc7184305964215bc7378b2500f201dc03d903f1b420c1457c83d71492317c57480df15ca221c43985ef10ea2c14648916498bf0f5c87c914c860b39bc59280df15ca0c14513c3831cb90c1604c809700ae01548b48476807f2c7401f8afd10ca0c1457488631602289c72e80df15ca39bc59283831b39289e03d807900ee40fc5138b190b3a2c347378b251b42181466a8a37132e2be443a8f9315e22bd421c8f071cbd0c1606f8ae5060a0e1c72e4a61998a16fa182c865060a39744318a60953308b41a34a6181be2b948628113069608d472f44c180220362182c0df15ca025c04a812f0c4e36ca045c3910b3a2c3404b85ef0c0a3c9c0688b00807f2c742ce8b0d0c1e289c58c859501be022c03c807714c201ec4318865160240fc24d8dad146e28f450a8cc513ae13cc6d287d3194a07dc01f89251fd216fa113c9711631037e2608227164215bc2ce8b0d01be2c541828c8510e22c7452788a10cfe488a2b7ce6f164a1f3c7278b188983037c58a8e6f164a130446a8e8889830c146428a4f01be2c547378b2500f201dc03d8b2110e22c7446e88e116322be442f8c69207d0c162b784c0859f115422d82cf060928ae21488cc944f39bc6f58b2489832c042608b191cde2c9451388dd1c9e25c43af87a923561cb24b8ce6f1c9a2c92260c4c10adf217451344c1844e2c8406f8b150ec213040f387cf0b3a2c3404c809500f201dc03d8b0122e22bf44b88a2710be224c2b7903f04fa3d045744a2781be39124b8c59d161a089c59080df162a1d843e7917115fa1cb424584c10136025428a8e890adf01e403b807b0f5e217c8e58ae88adb1ebc28a42279c26397c06fc22715da48bc2ce8b0d12e22c7406f8afd0ade1e6c57483770f262c649138a3719da15b4580867f135f1f3c450456f92e215b406f8afd1cde2c940808727103615ba4b8d211044f037c57e8971163a26bc5748de3044d26be7378b2512e22c741248b19135e15b458087791b2525c67378b25103615b4580859d161a037c57e81010e4e220c1b7856f0f361e4c5748b1903ee489c51b89971c3115be2ce809b012a01643a98d23099a190425c85148adb217458e80df15fa39bc592807900ee01ec40d886b207e15b424582270b3a2c3430980df15fa3bf485582351b5a2ba451b81f719a115b642e8b1d01be2bf4915856d10c62c847378b2510361c9c04d809500f2015c03d80590ea63dc43ae850d0f362c6456287f71b6e1f3c29a87c5146e380480c81e319da08fc45183c11a5515b64318b210b3a2c3404d809500f201dc03d84a7099a3d2c24485330c3236dc28b8b09160a28dc35b8671131a1932113ce1d15e1037e11387271d3a39bc592805700b2138c2b78a2b163225c458e80df15f215b45748799144e1fdc3f84a8b893626d633f91888fe301e402b807b00b2206c3e287c30eaa1d4c243822f203213744da853502a6343a2b6c59d161a06ec2ca8611011629841b8803d060247fc12c898119f625f44bf89d9137a28bc0868fef09e22a84847883d107605ac24c82af05b2437206fc971163a15b406f8e83144e2c822b6ce6f164a238478340df92e22c745458ae91cde2c947298af1244a23842278a2b163215bc1138099012e101c2148af5144e2c8406f856d15da0e3c23b83c1114629344ea881b0fe12a2e3938099012a015c3cc83991c8209f442f82128fe3289c3938057145601643fb859d161a2c642ca856f0c2201e401e84f1097a47343ae40df8b3a) (ReplayFast.packedGroup 6 0x322a4d6c03f1eda10bc46d8e6706920d1c46681a7147120fe01f8873186221945bd886317d2218460e887d184a1d0444086ab107e07dc3bf8ca5143a260c4cf8d8d168226b47a18f6d085e236c1a388cd147308ec4128a74935b218460e886516f607dc5e190a11f262eb421c8d0f1e0e085c46b8253060230aa41fc03f10e630c44318be910c2307424d886516f621f4612874111021aac5af859d1d960d2c6878441085e10fc5d68bc3078620fc5a080e714fa20943ae85810af6320c465483f86ce44223a0c87311021aac43e85d9107e3094618886110c6219460e8be916f61d045eb85f3135a0f0451c8b5f0b3a08341c08bc307862eb421c83b9069e067c73480fa9473218460e886317d22f5c24d886516f607dc51c877f194a0e0c50d8c85142a2f0c4ec8a3d145a0f0c5d684391e0e235c6288c2b0b2a0c04275883b097a1fe48f4474190e621945bd886317d2218460e8a8d10fa309458d835109c61d040fb8a3902020e0c5e188b1080e10e419f8bad1abe0f0c7c98c2b133626544cb8f490602321467d89211372114439790a304b60eb40ae87d3237d22c64398861183a21945bd81f710c621f461285d91e0e236446b88ad116230e46158f49060229244cd899519f627d4129821710360d3c3ae88d301ba12f435a85da94933e4c5d683b9004e206c46987c3034615f44b84a39848e21941d2842f11b63c1a3a0c03f10e621945bd886317d221f461283510bb22d7c2ce820d07021e6c5a08bc30eb21d5465184410e820d3c46c88c3115e22c40cf8c130772198c5d68c07078619b44f849ad86a221cc2ec849b1c2244241068b4092e300fc005800f001a270a41fc03f10e62204355887d10b6217442c837f111a0e2444988910716307c5f58c2716fa2d845a180470bee363405d899d199e24745ec85c3091614443a08441067e328c3aa4741807e233c4668ca30ea2069c1a746ab972e21645ca459d96be08d4612420d87160e1c5a9887316bd026e01f8d1c8133003453a40959106218c5e48871012901ee44183650dee138c020825b12f633ec4cb8a3d10e6221c302832b07ae01ec04a8863184e40545fd409597ca405461c407b9666218c5a140799cf6221a03bcc3500af21e45fd403f80f601dc03c859d161a00fc5888c91207e015c430886716422c0433f89712379022e4ac89f280af015c58e803f23f5016633f8fe480af2be402b8ae910ea21c4578883f1629015e03d807900ee324481f8af90b3a2c3404d809906da2bd45248b21135a1f340458b010c0a015c6d687830d55015e2ce8b0d135a1f340458b010cfe091c01f8b11146e331402b8e750e85015e4d687cd01162c04648805915fa00fc588809b012a015c03d81e70e82083454e850f002a1f146a38ae514722c146fb84e09a8f265c03d807900ee324470c903e997f19fc75b4c91807e21a45884b258cfe298257ac03f1622016457e878d1cbd082e1a9832a80b30164592803f1622216c7124059807e2c446488af51cbe082c271803f1622016440d8c5310ce12ca58cc6bb0ce21c023f8ccbf110d1aae58c885711ca382a105c03f1622216c58e8e5f007e2c4442d8b1d10c22c844d687cd1a8e1aac10584e31b3a1fc47054d9d807e2c4442d8b1d10c22c8443489ad04161f343a18a9d0f8a206c7054d87807a0dc412d4d47807e2c4442d8dec841700fc588820b160a351c6fe8b1c9a8f082c6d94af5807e2bd45884d0f88720d1a105c20b163200fc588879d163a1e2472f4cfd81de0df41a5420b807e2c441058c9190b62c7257ac7cd135a457a576c03d19fa3862105c75f007e2c442ce8b0d00f201dc03d860f15ea344c443820b207e0db457488710f1e2c52105c59d161a183c1058af9110e21c44378875162a2c9457892291c1234d2105c887007e2c441b4837304162bb257ace0b007e2c44430859d161a2bd45068883105600fc5888b2112023244717867f10ce2c02648c6b51bfe397a57aca4916422934506859d161a00fc588807900ee01ec4338869160240fc33f8e171c661ad457a8e0b085239844694a49807e21845884a3981360254513c6270a2926b62ce8b0d01162c0433f8d4712e31674586803f1622216c58e860500f601e403b8869207e19fc4f68d131b5a21cc43a875f160a21c45788fdb162a2b948b3901515d21e1c57e420b95d2082c6e8483f807e2c4404c80950f1e361a319c9ed1a8d17ee1e68ad08adf02ec1ab832c8acf0f1c55843e187ae3922124c3cd1145037e057897f0219022e01f8867162100fe01f885d007e217c7378b25007e092446a8b210b3a2c34580867f11ba2c642b788e115f2022c06f8ae500f201dc03d903f218a092c1ce8a4d22a62ba2124ce6f164a00fc2b38249162a0f844b887a915fa2c84045859d161a17ec8b88b008bf7217401f4567807e21741f08b21163200fc2b7807b00f201dc2b3903f0116037c572859d161a2c04862867f07360e7457c8ae9049607dc3bc8a168adf00fc06f8ae50b3a2c342f786330c762c048958afc8acf217c01f43e190b200fa045c03f011615bc2b3408b807e39bc59288d511ba46a45904055a3de2ac201fc0df15ca2c7443a8af110e62c140778871162a3f5c7378b25007e015446d8af911ae2c64045807900ee01ec1f0835106fa0e1c443903f15d228dc51e81f70602)) (q (ReplayFast.packedGroup 6 0x3686564888b111a222446e88e111be21fc42e885b10b2217c44187f9118636846e88347171e2d945c68b930d562e1c78f8b830ec21f3c54591f505c23a545c28b491656011413d4dd185d602626d0cda117f62e5c6dbc0f70bcd36866d085e701ee03b45b28b8d170e2e0c6d6ce95165536865c48bdd16de2fc45db834901d63a5459a4ac990fe217442d885910be23344678dad17e62e245ee8bfb16de2b241758db30132069c1a4838907162d4c6d08b34813300fc04c4db38f9e202c5fb4ac9807e36b443f8b89119e23341a3834f0716069c5648823001536b646788cd10fe208c6a64da18ece364a6a6c03f0dda3e2c006800b1e3e00dc01a834e95f31d045fa8af91a9a233c376882314d5353657c885b18322164613874117ea21745f2885f16ee237c47088dd1116230c6d08c0f177e308c2f385e517222a2c63483d71d2a2f4c5268b3d0996266407680e913f2082c53581e71ef52be642d8c1910b2309c3a08bf510ba2f9442f8b77119a234c46f88e111ba222444686ed181e2efc6118a6b151631a41eb8e9517a6293459e89991f8a2e4410581e703ee2d6c0228d4c8e83216c42f888110fa1d0457c8b77172230646d688cd11a6238446e888d177e308c1a3834918d21f3c0d38a4d14d608c48a98b5a9b5b220443e8b9110ba2f9442f8b7715f21d046d088cf1b5a308c40c8a6b0dbe069c607834907160e146d7cb3d1d2a2efa6d6c87d0e822be44408b911b42233c3fc885b183221745f2885f16ee1f3c6d68c0f0dbe29ac175834707120e145ad8bbf0ef247d26d6c7cf10fa2c4c567888117222a2c33f85f117a62284526895713da17048108fdb1d6e02f459e80e10c760e2c397875f1135368642e8be510be2ddc46f88e1111a303c5df834706923a541758b3d01d629aa6b2c36b1ac9351e2da8d469233184c48c46ad807e05cc03346a98d52018c3564d9d8eee45ca6b5c36522852a2e3bb8a8a9acb1dfc80d405f803e017a070c01f01c1351e303904a9a3b148c8ac4c91811e4182645ca871fa924661ba891899070d947724c5186ca3f0a590c77921452c763018fe2962b16147b94b118f0e3dfa54dc76715352c3640a900e893f0e048c3419188fa127a051c191014524261719018897f15ec48441e183c212fa582c0ab21bd2be64108af89603122c2854af990fa217c5bb885b183221745f289ad0e82233446988df11c2222446e888b0b0215dc6078bbf184619fc2f88c691cc629345e989ed2126142a4d6c85f10ba216c3a0887d1102101c4d68b9117ca30645bb8441085e10fc21c8bbf175229ac57c8b011846326446e86dd181e19fc7038ffd149a2cf44f689991d6e3e4c24d8b5b1e0a2f4a580c87d0e8226b44408b9115f2110421f8a6b10be2ddc2178bbf07ae10e45d4885b1832101c6348a4712420eac13f8b01119615f43e54b0190fa26b442f8b7710b630644408b91085e2efc21c8ba90e8231a452689991f262d6c4f68441087e29ac42e8be5080e237c444888b181e19fc2f88ffd1cc63adc59e8bd315fb122c02285110aea145257cc441087e2ba64108a6b807e0034005800f13f126b640d885f110226b45b2885d170e216c5c784070e8217645358ae9086610f40cd81a9034a2e0c76288cb19320f5c46f888d11162e4c5c687cf1ffa29fc59580af02512ba64b8809b08621d545c187990f2e0f5c5a48b8514eb0d947084a6b90ba22045c3885b171e1d045748b9314d6232c46f8889171a1d4c33f85f109a2290a535c881170e1b742c086e7171a1d4c78985f10f2e290e7318b84935b101c42f8741088210bc21f8439116226b45358a4316d129ae4b88ae90ac2217c42e885b14ea2db45bc8b4714d62a9c5758b7516ce1f3c3bc8301078e47e47698a4d148e294c4ab8921123e1cb439783ad0756115c24e81f505aa05740c48936935b00fc21f8441104a26b4005809b112229f41a54a7587ae216c4b88ae915ea29d45ac8ba718363eec4dc8ced1c0e45ac6068c010da2374a57ac85d21822d445cf8be715e30d9456a4ae999321e442c0875294eb216c53a8af10ea6160426888cb19322d3c6b588df15d22d72578c75f0f2222243cb8b5d11962d3c36e8ae995162d5a53ac3d703ee0d94708832b133229346348a750ea61e443cb8bd494eb16042688c9917a9290e42e885b0e822ed45de8b4d03ee20fc4128a430ea6160426888cb193235ac5d988df17822a2c5dd4a43904a216c5de885d176a1d043af88890f2e232c5d986dd0dce126c2f98bbb1e263a6a41fc03f001a002c0078a428e8321f444088730d561d0441f885b10ba216442f8c1f17d6309c5be8a75085e2ba45e24a7586920d1c11e823b103600fc46688d31112069c3a9858114e92ba6220843f08722ebc1e188b116c20d947088bd90f2e26b4524cd6512e126b601f88251946026c3ac48b1807e08d43cc8af0907f00fc3a0887311021aac43e8c25186221844328c1d16f620fc5eb89ad178622c4203844108722eb45248d5f18562ba45af879b15e334b4651875895d30f0c60e81f71f263d244cd8995190a248439783ab0f9a09fc572c81b0f8929264398439175a11045e1887d184a085c04d859d104a13440fb90a11f261d4c7b8899b0ebe456c61548b190e62204355874110fa309461889ad178621945bd83470b3a42844584a398156) (ReplayFast.packedGroup 6 0x19dc74e8b710d9e2dba7e1c1a90eaa1d4c2c0809a9eff2dac5289071142224f27b9c85f10b22df442e8b6d0cd619dc32f8b709e9f00fc0a9814b02a214c42958533207e019c4fe82951dfa1f141768f7b05820eda77ec03f0a6614ac0a5815300ce31e403f4e9d90ba217c5b6885916fa1ad474e887916fe237c36e86df0da6233481f8b7108760b94218867716ce2da467f8a4712d240f43264ea18472079274ec85f1d3a3a84772c87916fd3a862c286df104e40fa74ec85f10fa2dda74cc53309b93a2601f87a90b5618d48db871b07360e6402391110a26120c6bb4e258be6365a542c6b510be216442e885b0dee1afc35b8b7f16e2384c42e885f16da21645be885b16ea35245bc8e250f9e3a24444888b0a162dac8b88a8516ed3a2646788cb10360bb442f8e89104240fa744c441152d24f642f885b16ea21745b6885916fa19fc5b7891d1d6e126c5b585f10b8224f425e8e990e06176c74481030c762ca274cc85f10f22dfc35a885f0e8226b444088cf11a62d944468751068d3a2605787030bb606b4081888101ba2ca456081289c4b217c42c8b7d16f221745b6867f0dee216c5ba87cf0b1238945b88ef91c7239f2741cc650e8139f62f886b70e0139e642f84d3135a2dba73acba910fe2e02737cba703ee2d2a734c35306ca2d22730c1a508852bd642e8af49cbf19a432f817702a9397603086b29caf2eac3e78ba69ca702ac0aa4e4f807e233c62588ca9c9322847248e4d8f9e2dd46cd8bbc9c932de46cd8bc09c8b1ddc24d86031cf9390601f800b14f936be5f28b771b5e303a57acaf5176938c67898be10cee2ffa712ce1d0cd2197c0bb85550d6538762b9854b0b61384e1ff86690cbe05dc2ac86b29c17181c89d4e0984620d1a700c0bb06ce46ea6fec1d303aa05e4022812a9bef00fc14b89a09bdb05fc2024deb87120efc0f182409b67069c6e84dad887e4472680c6eb1a0136861cd84709b3b1bac6bec4cf0bc935ae01f800d001e002c5194b018a22144c2a984b89593237c6ce8ed48e8321643a08407135a2b245fd8c2710fe2e5c217843915fa2f145d78b01182a237c6ce4b018dd6217c42c8b7d10ba2fac6b58e6d160135ae42f885916fa21745f5862916033ff45a14ac98e822b2458086eb1ad621fc68086eb080e217442d885f11be238446e88c5111617942bd84cf1b4e35f45f08c0d16e62eec6088bcf18ce31544f54d7d9afa2f8c5f38b8716da2ed46348e6d07ae294c599891f1e7535f66be917116ea2ef45c78e951cda2cea6becbb3170a2dac74a8e6d166135ae5648b010dd6217442d8be5183235ac46f88dd1116303c61185e51516133c5e94d6b9ad62efc42e8be510be2ddc5648b010dd61d046ce88cb181e160c74a85e50c522cf26b5c03f10b6306442e8be515922c04375874111c235f46ce88cb0c4a303c40b8bd31516308a580cac90e822c046b58bbf086610c45354d6b90b61d045648b01183221745f2885f16ee101c1eb8da111be23744638889111a222c6078c230bce3a543e78d6b1516069459e8b5b17a6026c535804505be09ea6d0c85f0e822b245808b7715fa2e441a983d710b630645898acf10ba2f946ce8c0f0cfe3a546cd8b3d149a27b44cc820b065a3fcc0fb80b516b603841ce8eef0b7e180c5e94d9d807e188436c85e711961794625c1a519352c0657e885d10be21fc5b28b871896026c78f843105da0b7c21d8b8317022c045c686d91ae3237c4654b0190be2d9442e8b871602216c5c78e951c0e2cac526895713323e4c5a4839d1ae223744448b9304ea079c6854d7191363bbc3d58b8513d62e4a625c433034a1bb45c185e7160318843148dad17192bf601f8441087e026c006800f001628ec53e889306952b2601f8741135a2fd443f8b89088210fc564800d001e002c5254ac990421d044d6885d17ba217c5b78bf510fe2e242178bb708722e84564885b17e6232c64c88df1112222c5fb8a9317e235c4545867f1d2a46245e58afd16692b261eb84070dba23242be8bf11c0e291c49083ab04fe1f2a3a0c85d10b621643a08ac915f22fcc5ee8bfb18961b742c085850aee2fc4466867f11ba22244458bf71ae22a2c5804c4b8e8221645648af917f621745ee885b17e6233c46988df11ba222444587f90b0615e46d98bf117ee367433f8d7116032f2c580918895f31bac46788d31116160c2f24ac98e82217442d885910be220c57c887f1592237c47088dd111222346d088d3189637ac60f8bfb182a2fac5be8b97178a1b8c6a68fc5181208c45a1866d16c20dc40fb8fe49bd700fc441885f10b6217457c87411592237c47088dd111222346258da111a6222c6f58349034e026411b82311bfa37b45b78b7916e62dd45b68fc50bc61d84545867f008e46245b5848b0a2137b642e885b15263f146f68b4d165e2f045de8bb50ec2364a6f6c85d1bee37b45a84df798ce29344ab885b1e8237dc8604dfd8f9a475a6fbc3d718ce29344ab89991e8241dc59d4ded96ae3a545934a9397e62edc5fb8b5307ae1f3c1b28a929bd721fc5c78b6517122e345c98b871706353433f87610f9e2a2c74a824b05ba2e145958a4d12ae43e46858b4903ce378e022827c989721fc1a38b8f16ca2e345c986ab170e2e0c33f87610f9e2a2c74a824b170a2cac526895721f2342c5a481e71895))))) (q (q (q (ReplayFast.packedGroup 6 0x488e4668dd1069d486638f87230aaa16ba1f6c03f07d948460c18400a4070b141618338a14b1c0483f90a4a3ff00fc3cb850f0a1618ec02351fb807e1abc3e25039807e003c81c4c4b807e0d2c3ac8c4b0ea9478e2f7861f0c462f4c59e878106ea221a8e6c669197a197c8e5c1771ca53c8621d83b705ce234a251c1a91e4106c625181b10e0d1a8e01f869f0d46019a8e4c6950ccd46fe2699216a3771f243e182e70535271601f800d0016003c4e251b385ca0a6a003c39911e6001a8d5c57b090e14d28d4c03f0a56019c34981450cc5461e3cc8754995f1e6c657517381ea0d3a8b4c2031ef5459e41388d2a2cb24f45bd8f7310ea21cc4378b6516de2dfc11a834f21ca03dc81f88272431394e0cf8e52a2bf0bb417287c4a2b706a484050df8f121d52855c6090ef6126c27550978f1a1d52840c1a10cc541ae0a583bca0c30a443e24f73927a2dec7b9886f16fd411e06380e902513f561b18b649ee724f45bd8f731faa1bac4398b6e9fab24f45bd8fd52037110421f903e9ee7406c220843f207e411c4128f72a08f24f45bd887116ed406e49e8fd516f50f661ec82ff08a53f8e0e687229fab21d45b24f73927a2dec43a887110e62d945bb8b6f1e9f136c9064ee5902e232a73cc7ad10ad374e079807c95830694056493d90be24f45bc90ab0f2220246e98b6f1aae407456086211116411c42f885916fa24f45bc90ab1012374c5b78e79158218845b9885d16da19fc42d8b75203a2dac24d87cd1c452b06772885f1ba62dbc49e8b79158235245bf85e701ee4202772d0ab10be24f45bc87911ba62dbc6ab8809158235245bf901b207d39e642f893d16f242ac404901d16d61e446b084d91aae1d54560885d16da17bc30585e7165203a40768a3b047240fa6e9c85f158224f45bc8d491dc909be01f826f008d35c61ce8f269a972134542c573208924f6560885f10b22df442e8b6d10b62dd43e7893d16de2a145bb887716fe2b245b98e8322e22daa542ca8510be24f45b78ac11ba631946a58d7116d5374e42f885916fa24f45b7885d16da18843128b7316d619fc6b84a85a156217c49e8b6f10562b0442c8b7d10ba2db48388b6b1ae219ac33b8f73150a2dc47a786629ae3216c42f8b750eee21745b6849b10b246245be4a859582217c42c8b7d10ba2db4335867f0cee3dcc5b98b710a6214ac2998e78927b217c49e8a851dc9352e42f8a8516fe2b047b9885d16da21645be867716e214c47ea8fe3207e437c8404a8590be21745b6885916fa19fc5b98ac111be232c7f188ce927b217c772885f1a9621645be885b16ea1f3c4508a51127a2dcc56090971ae124f650885d9127a2a126a5c85f10b22df442d8b75158221745b68d4b2156374c4698b7f20d641828acc5f31cc541ae42f885916fa352c5608dd311a62dfc855882b10ba2db4335867f0cee3dcc5b98b710a6214ac33185331e9e39e48388fa89cf3198c2d78e790ea613743108d190e3a067c055906a9cf3223c444871a9ba742ac6a5882b1582217c42c8b7d10ba2db473c8dd30cd619fc33b8f7316e62dc4298852b0cc6068404d8755111e1e5c8a1c5af0e35374e42f885916fa374c5bf90ab1a96216c5ba885d16da418643c8b6f20e22dac7bfc49b20c139e642f8dd316fe42ac6a58ac11112222c3aa887b16ca0d142f38fa89ba742ac6a5885f10b22df442d8b75158221745b688cb1ba622245b987530cfe39e47bf50ab90be2ddc43b874116fd352e42f8d4b2155392624591889a97217c42c8b7d1c922da442d8b751faa1fe43e78ac110ee2ddc40e903f10f62d948a184071fc6352c460514390be21645be885b16ea21dc5bb87cf21be22845278e811d922d1c89dc3891d95437e560885f10b22df442e8b6d0cd619dc7b98b710cc614cc0cf814f088e01f2724c85f1faa39245bf887716ee207481f90df22760e14840513b90be420442f834901ee3ea286fc85f1c922dfc21690809c93217c7ea8ac1104223847ba903e9583217c56085851faa40fc72490c516ca21ec5bf881b0dda2ddc43e8b6ea18b0e148514e4990be2b047248b6510f642ae5bf909790361d027eac81f10463f5a724c85f16d22b042c287f91faa21645be885b16ea425c5bc87cf1c92293c7408ec9168e0e248518dd1207e0bb41a350a3834e06a41a450979582217c40588091faf3f5c5bf509385660c62840c87b16c9412e1188d7e9faf21dc5bb4f7f96d63a7624d86031f7e385a663c1b31f092b067ea885f10b22df442e8b6d10b62dd48258ac116fe3f5c3a088cd16e623744448b790ea61f3c5458f7f11412b068258fd510be21645be885d16da216c5ba887710f221ec5bb8b6f16ca41c45b5849b20c22de43c8901b0ea634b474e84bd0bc62d1c5b983490efe180c6638ac0a0c31ddc8c4504b9faa217c42c8b7d10ba2db442d8b7520962dfc43b887916ee2dbc7e190710ebe1e445b58b7909364622825c85f10b22df442e8b6d10b62dd47eb874116e63f0c3c8879716f22a2c5b5503d8c4a12fa807c0f3029e02b274ec85f1d3a403c5b786d7207d406e42f887710f62ddc5b28791203308f43aa4fd590be21645be885d16da19fc7ea500f90be3a7436d8b6e9fc70bb442f885916fa21745b6866b0cee3dcc5b8857f0cc6068481f4e838c4a3a0a7ebc85f15923a745b74fd596e6) (q (ReplayFast.packedGroup 6 0x30e45f7866d110e28dc66285bf09163dba08ec26904be49f403c837d10e6220c69a834b069249c410b823d0476101c22080370136135c41287530ebe480c5d08bb716a60dcc08e886b17ba1c5c36e86e717e230e45f7866d110e28dc432926317f51c5e44187170e323dc4432891b9202232a38cc04b0c7a04aa38bcb53176e220c38c871711951c661b987530ebe3dc431b8bf7025604a4180803b035a246c12c450790e62f744418bf1187219b4518411da4fa09a41be834b04760d24220809b00f22c5443980d124fa09a41be834b047a097c11d80370692110404d84d724062f7406680af1a6a2edc9388b5306e620943a985070bde047438c8f710c6e49442828bf717e22fcc2448cd50a5a28dc5f78cc51f351c662f7887317ba2d4c1b9875f110618f438c85730a5a148c43487b9192a238c35887208e3312242458d448a0f49f4134837d24e20d2c11e83490882097c11d80370136135c69a80d10a0e03344128753110604b40e9927f2502161c38c88caa50315cc2968523250221a43dc5281992a238c358871aa4ff49442cf858707fe1432283c82509ae1d4c02585071db1480e7c585eca0a33444443426990e221cc5fa927d06fa3f14220843f14d61bac7e88be5085e2efc0778cfd04be01e473685ed0bde189c31184d5097e2f4c6078037045a077c5ad804b06e61e1c4438a37198a09a405780cd0b820554335866d0cc2300a134c339024a05ec0e9425fa4fa01e41be887110e6220c00880e7018a34d41a583490882026c8288bf522661bac0568e6d0bda188c2ba8583250209a412f8263067205d443288cb120210049018850a0a30df4073834b069249f4220809b087e34d403c8873046a49fc5db8b5306e6414238bc04b0256049438b863ca0a30df4073834b0692110404d8825046a34d40628011015a4a0c940905109a2012a941c4410dce21a40ac806102ea083c19c5051818a039c05681311a6a0df41a58349087e110404d927f176e2e844128235080e4a040258b5310ca3dc45fd8bf7078e0c041d6905108a54a06095812502e2074c38b88caa4ff29dc37585eca4fb01e41be887110de21cc5fe8c2917623f1467e80ef047a08d411d8739006e031480a80ad009606840928a6d0892446e0e481588e7321bc4388c29046a2d8c11e887317fa03bc56f8b2308f213646b190150bd217b45f68bdb0bde188c35a81a90f0e305c04d8a6d0b0a3dbc6058753091619b42df89e913de33144b48c851416193c8338e2f027630bc3c48c2109761cc429b805e80f30df4438886f10e6220c39c8bfd18523f1467e80ef047a08d411d8437013629b453b927d16c6302c6b18bed2236281c80a85e90bda2f6c2f786231ede1e1c60b848b0cda01e288dccfd06fa3f1421b823d14ee108c11a80ef018a40542f485ed015a012c311814722351ce61be84391a1e0d247e280eb01ce2fd411e8ecb0476026401a84d7104a49e446687530dce1b742be873907c60fbc7a889008e730df4695815700c2033419c87c30e72083a93ec35117fa2d8c7e2837308462f1a93dcb8d0c2e3b0293cc43911a546a636a91a8a4ef0b7418d5275870634ba939ceb1119a205c7205271846a0d2a937c3f707ea019a936c6630cbe052c2958066a4d71f2c55289089a37114c68d832aa4d30e2c1c480469de3186c2f243f187e23bc2933c8d91da94846438887517210d8e1b18b2f06be2caa1b1c37506c62e0a878c72521e21c6a458c3c1078634ac5d441198cda126c7df8e7c82230d44932834b1c821d7426b8a4b01f613445e587550ebe15d42bd8347085e2edc6878ba1119604445f8811917f223744588e7117ee2d4c5fd83011b4e375476791f882332edc441836906e62dbc5a98795022b21944804111976e0d4446f88e311b22fe41b4837316de2d4c10081e514ae09cc08c811502221c7419c82b72421499621f9166a4c733b467f526199da32ea847c301211d497e14a800ca4bb09fc0f2525b83ce08046df8b6ea4b31e3426e5257904e233292acbf510ee2ff2424c8490e3d494e1f383e500cd49463c68a48a49f0fcc1f88066a49b21c47ce524b88460d1a8e0c2af238144661559118a4930ed48d94771a4922d643b88c18a4931d8c3be8b5aa293304c3368c06807f00fc8a44c79807e31e283cc03f20f1001601f8004950300fc5404a7d807e29f253cc03f14f129de01f8a7694db00fc5364a69807e29a2533c03f14cd298e01f8a62801b00fc006400b807e002a007c03f001d3e2e01f8f8a8feb00fc3fa46a7807e1a9a352c03f0d49268601f89a0927f00fc49f4d7b807e35ea455c03f1155227e01f889e994700fc6514047807e011a024c03f0091326e01f8c9a80cf00fc03347ef807e1fba357c03f0d5d194e01f8652a48f491c60f88591839491e430885b1861491649e8b7b10d23072921c03f076e0ee4148814b00cd4906195832f0e6205ac2a2892ca47f13443ab523b807e0264005800f001a00e43ab4e05870e381291cc2f905aa20e291bc03f0d321a54033422990e221d411452358582084a918c03f04e632bc024522f99ca1b6430b80f501ee234c2f285831c823c8417383bf02ea055a916c3871f8948ae4718ed4a06b00fc00790349d4f00fc37386e91d4d489601f92250dda1bac005522998a224aa912c03f0dda1bac0068f8b1425) (ReplayFast.packedGroup 6 0x25e35a8217110608f404c8561104a1bac3738b3514f62c0c55f8bb716a62b645f88bef037623346ce889d11ae2fdc93f87830602221c48c8a3d148219cc3378cfb123e094c22d8dc7012e24ac206840b18b536765f88bb7110624045fd867112970aa448c425f821e0d241bd8351069e34d403c825f047a438c04c43c5847a29dc2f642a98ebe1e1c6ab8a491795097e4388883167a2efc607811504bd093e338861303762c4c5678ba9078e498465d840d081629345288a5312a6344c508891f110e1c0c22d86b9049e24e4085810d1296027c072425f919e234c48088171ba1045630981bb16b62b3c543919b11a6308c3fc82eb24fe1e0c1808241110e078c51e8a41227e3a0448f8ba9106a43ec22d840d08160aa41e28f84821f01e44388883021e03d412f8b3d1b3a303c309927d206242645df81bb24c6233c93c8e8b0229498e35a86e318060fbc1dc8131250a19c493152858e06282432743ef87820fbc8198c26a13303d41bc83e3068e0edc77d82e3006a29f47c58db4a06321c412f927d00f22cf408780f520620ddc94245238a46161c2a98488a06349f46ce825f021e03d403c887120622efc1bc83472132239474588d10dd6390416e846f08ea0fdc0e8509984be21c403c8d9d24fa40c45df837910ca309c1a38b3d181e184c0878c232132221c4348c3ca1332ea45898a8701ea28dc51f8ced131a284484c8d8b25061ad437586e31c82300c11b86711df2193401a87010faa158c23c851ea507234c940cdb51ba140c6438825f24fa01e459e8d9d181e043c07a8883089e4a0c8188c030dc64a02818c87104be36746078079167a184c0dd810f01ea49f4941886520614a165ad8d3914fa1bac6da5031889e21c45d48c0f1106309c48083c7197619c44678a510d6a40c2941c1bb10e2184c7458ee918062ea446988cd0d6a235c61383c7206732ec3389032a503219448088cea4ff184c3c19051211d49f6438825f1b3a303c03c8b3d021e03d42038439087e10bc5d48a7d177e1bac1ba927d24fe325461383c7208249844dc8c0319da25ac804ccff075a19ac804527f9106045293ec871177e0dd453e86eb1752393c465857f239a300c930926390ca309a930c3c7208249844dc4d9d821e03d436c8d9d11c6232c745c819102e29f26cec07910e2097c59e810f184636742f7861f0c2e2f4c5f287811d16499c613926316b60ddc7438a37142a21a48ef8c18a4c721c412f810f00f203d46ce85ef0c3e3a2c36c8d391b6a29f2745c04917a6308c59e80dd1106101c21f842f06820d145df8e8b16b6392443487b09d171e041ba8e871482247c51e8cfb007a0c0466a825b08a602bc0f383c1067136760878e8b1b3a043c36c8e4122f710fc8894e8f9c8210fc6e888d29d1721c412f8c2300f22cf4087888317a601243c0886918321ec47458e41087e499c69c8c2716b61f3c1bb8e87146e28546d2886b17c93a2e36c8e8b0bca160c4694e8b810e21c4611878100f22cf42038439085e0d041a28ba9177e0dd47438a41123e39245ad830110ca114c1e38c269c9309ec13c82bb063936d641088d29a730dec704425f821e1c6469c875d09b6178c12f4d4f8802018c0bd81830b5e1c726a2ce31114934e608780f5068a08f48728a7c9a2f33b477c4cd586ee00f44438d170211141e1bb803d1a72221a087c87110e62fd438c810f0ebe09a45e5811d8eaa08f4524410f821e21cc4388bf50e32047421f83451c8216043ae411d80f221cc59a811d176e0dd408780fb014e21c45fa871910ca2fec66a8bf11a8a2334434870d11c61c2c5f98bf723121f3c24588a10bae141a6a2c6d317de19dc0894cd58d6a246433f8112823b043c35a807901f6029c439887117ea2cd4441842f1b520de44328b5314622fec1bb8e410dba1b9c56c8bf117de19c44438a37147e33b450888a50e060f040d6833908da45ec15d831a821f21cc4388bf50e3204740878bb7085e234a08ec2691796499408e84d11c8109a63bd886917e5043e03c80fb0026043c66a857b04d2137266ac87310e204745fa47178f361d5a08ec7190eba0d14469410f90e621c45fa8719023a2f2c08782690b0e097a134c87310e209a45fa450797ba29343068e8e84d3134412fd2651c81043e439811d179621c45fa871900f22cd41ba9279174203ec055888324ca39042cf8ad9021e221a08ec87310e22fd438c8079166a0dd493c8ba101f602ac743810f946e33b408741118aea1372087c86b10ca19a45ee8bfb17de034633b8cfe80f321cc1be807924fa097c134811d01d603bc38c8a3114fa1c5c040823b0eaa0d1c3ae875f085e13442ba85810af62edc5e5811101a221a45f9810f022721ac5ee410f8c12221c51b8a1519da32940f3833910ca397c1e08bfb22d62fba068c873174202bc06680d10226043c0aa8bdd0c12141c6da871d17f619ac745450790e62f742838bef110e353c3324717823a03ac12f837d24fa09a45188a7d09ae1c5a518c23d087e0d1a38bc26924fa047407587190eba08d438b4719904a209c720471784d2047493e875d068a234c93e8269023a03ac07787530eba0d1411e825f14fa1c5c439886b0dce2fbc36e8bf110ca2fec3af8bdd0cda45ec4348f6f17ee39245f947178ebe21cc5a98bb710d6234c4398bdd06e6220c36e86e717e2))) (q (q (ReplayFast.packedGroup 6 0x8ec05184d30eba030422381a704bd03062c281a905da0032051c86f10e2025c614887317fa01e419a8efb09b6134c5ed82fd1e1a2d8c3c3809710de21c4614887317fa3bec2698bdb00f22d1419a84db05fa3c345b1803d0476075c6ce8bc706ea185425e840716462a5443a8887146e28f4520896b19f6275c48f80c109de13c46c380dd0a7a0d2c80f8187086e2ec411481e504fe0ec41d580a302c2476a114c615110e28f467d803d03ae21bc56f8b2310e62ff40f382070a0e096c61082cd0452126c4bb8bed00ea33842c58c16a03f21bc4388c2910e62ff426d8337801a0b9419b81e49e1b08ec1bd8d1f0402069472082df246103061ba8615110e290448f8a3f12fe28f44eb8cfb15be2c8c54a8321007a335427784f1021614f40da8d871b72244c4a280c1016621ac5f640c1920612340604d87a2320bec12d42fd90de01e404b8b45066a21cc5fe887118523bec26d8d9d178e0dd42698bdb0c2a136425e8a0701ea347c17e8b6293cf06d480f459b807a166c22982591b0e0aac8e3459b86020bec6dc8053128e279c07280710b353bee19a886f10e2025c614887317fa17b40d2834507e93b4e07a85ec9b3b10b404d8379085639041a54cb1801a252a56cc23b140d0cd64378871012e30a44398bfd00f22d140878b63066a17b406e80f701ea21a42f28f7d10d621945f68c3507ea085c11e823b1c82281c23c85ef012e21bc6108079168a0ddc56f8b2310e230a44398bfd110e28dc676896d17b6187c60b867f11422074538c52f1b4d25b61bb8887146e285466a85071f0e02e4059805e87eb097c3ae42fd8f0e00f417e4335821e2d8c2698bdb007a1e1c30a84bd06ee0bf64348c2110d62fb424d8cb11d0d097e40f881d1c81093e40988151c8107f642a884d057e0c6208accfb13ae096427882f10b12215204bc871012e110412f80f70dda34d41a78115242a2efa08ac0970882097c07b834906f60d441a782171a6a1bb40418079064221c4441824f022a0cd446788d312021fe41348ce5167a2a1c5898b5b0482308c5f287830602075c3068887146e28f46768e8119f6468c17e883504a61f543e781fd12da24b219ac4410dda48546134115888203dc1a4837b06a20d3c376926711a609a459e8115181d09a637680f72425093e04b844104be1bb407b834906f621c4127826916b5093e04b844104be48ac04b844104be1bb44388335049e09a46074335812e110412f86ed01ee0d241bd834f010649e44088241066a3bea127c0970882097c376807910e2093c1348b3c849f21c404b844104be29c412783f494e3202c77443f588821bb41348c02849f025c220825f0dda466c07b834906a221c41fa887110ea21cc134824e87eb309c134c81111a5097e439825f10ca2fea12fc097088221cc4388bf5021e01e412f8bb719d60de40d380f103320d1c11d803504d20f041fa83e314e2204447288d094e321cc59a8b5306ee220c5fb92770f0611d44738ad917e2221c51b8ced114632ec3e68bef0cc314cc8dd426988e211b4472927700c20aec19c886b01a9097e4398097088201e459a888304d2097c35a81a30dbe1ba456c8bf117de06ec3388703141633b467f88a514e22e82134c8732499097e04b81138882234a087c37b1d95025e03c887110e6043c69a8097080e10e421f825f0cc22cd453d8bf516062afc5db8ba114660dd42b088250dba464c5fd8cd3022613445e582691d0d044e41281130ebe1d4a089c8870c1a044a66bce871795334e1e38a37148233b44b5891f19fe47e415183ab08a611540b48547059606bc49b466184be025c21f8439021e34d403c86d90cc219bc4a585ec96130c04769494b89b2136c00580388cdf08ec00688251e61198667286d910e22cf45df8ba914d62f941ba860d07df17b42038c9b0aea15ec43886d92326309c6728be50bce1b6443883c707de26e451b8453110e478c178875f1846238c42a43ef878e33b44b58cff22d60eb43358c030262198212fc097087e10e4203810f1a6a01e4438887304be2cf45fa8bbf181e2ea453583750dd62194613904124c226e46018ced197a33fc2bd8f0c84bf025c21f8439080e043c69a807910e6220c12f8b35176e2b645f883751a3e2d4c93f8bf707de204446586b50cde2fec4318bdd14661b9c5f7866d129528ce007800b001a292a337c3751742410493089bb17de344c37388870ebe48ea1f7c37510e62e8420388c5118e3a145fd83c7208249844dd89b917de344c676896b110e33fc1d6875f0cd604c466b923a84bf025c21f810f04be2314463897109b617b212fc10f1a6a025c21f840700f2097c1a58cd306a20fbc4658c9b104a204490190ed001620fc81c800d18fa49fc00b43ef821e025c12f834b06a234d421f8439080e01e435a88c90dd61b8c7c5923b21da002c4e2883f001a31f4584875f24c22464519866d10c6291212fc09b0dd60f1204bc10f069e025c12f823d01321b746da425f90e221cc5fa86d92505025e087834906f60d441a782171a6a01e4190887110e6097c35a8097167a2fd45df8b5b181e1bac37180991ba2300c16482e30376184c438887510e623343378c27049e0fbc1db466f8376184c5678a8711ae44fc6118ba924fe1e0c180840d110e246451e8a3f148219cc67d8a11123e094c3838dc71f09) (ReplayFast.packedGroup 6 0x275c6dc89cd0b22132427842ab90de21c4614887317fa03dc0b7823b10de21c41fa8c2882df01e44378b7f10e62ff44388c29014a05645a2836f185e12f426d84d909a6281c5ed823b0c2a1e044438a37147a33b44eb816f1afe0d3c5b180dd0bc200f466a84ef015e122c2eb886710c619ac61089af186905be216842b193625c20acc0ef1ac60e0c47740a590de30bc5f680a50762113c4378871185221cc5fe815901de03dc5a2816f16c608d46d4842b14fa136c0e0c2cd0eb905be3c1816e82b3113c4378871185221cc5fe892916c61e0c0b78b45070649d41a58fc502b22ec20b7c07910de2dfc1b68b2310e230a454a887317fa02ec3068887146e28fc662899712fe17042e190771b1a38642a1816f05563084496892b1392258c2508bdb19aa35b40c581c10cfe218461a44a19842138c269878d0942376c23c8a06876321bc56f8b2300f22dfc4388c29152a21cc5fe809d01ea24a45b1836d0f060ec45a28047017618344438a37198a265c2e085c301ae41dc6c68e19209a150c0b7848b182e0aac6108db9120612345ed84d30c3e1e3428843b181ea24a44bb80ad0026004480a838324ea3d0c02583b1024a29b488d40d795be2c8c06b40a590de2fb46178adf164601e45bf8871185221cc5fe80af0b36305c30280a5013a03d44948b6306da1e0c4438a37198a265c06bc5c10b860cbc196867f02de038405140a5815e21bc5f68871185221cc5fe807901ae036407790150706056c5ed87810b2a02942f688ef89b2354c50340a590de21cc5fe80ef24ea2ec40808605089e2b7c591807916fe21c46148a950d6a23bc5b1836d110e28dc51f8cc5132e28442e085c3209a0f2458e87071fd212346dc8963120606f40c58189014923be1c18cd08b7b13643ae459b90de30bc4388c2910e62ff403c896d11de30d42de80d701de166a2decf03015e2fb45bf80f50b7a24a45a280db16c60dbc30681810f06221c51b8cc5222e302c367866292db25b400880f50b7a24a406d806102f205fc4bb831b08e610b4005894b0dae3b4a4bbc23d085645ca4b6c0d701b203bc80a8623039a018c0c085e70e4a1b5c2d74929870249c239cc423077116f607a859ba02a0e0c7069271009512a611a83810f2a0bda1d8c34b01ea281a19acd57066a269219bd0a702110cd611e823b01322a046db42f7989636a2166c0f704bd06c64e086190aee3d2a0b0c48b095a30840fb8d2904ad056639c8ad881bf0b7c42940a3986a025e4308c2080f321c4437887300f2025c5a28bfd1852028c35a8161036212f426d85dd0bc613642698a3b1a3e2f6c5b18787007a0ddc06f8407035236744a58bc7086a0b3460b86cf10de302c1bb803d0f0e185404e8adf16462a5443a88731d0e28dc51e8a3f1482263467d89d712fe247c27784f11b0e14f40ac80ad015e032c66a810d17da06d4246859a82b314f409881590caa056c23e8928859b18540dd89191d0e19ac51e8a3f13ae25fc277810d091602bc2de85d717d9037e2f18d1f16c60ddc2698bdb007a1e1c30a84d90bba28ec1a78ceb047a2a045e38a77182e06ec0d18e87015a037c51f41b190de025c4398bfd02c2028c35a8871185201e45a283210362043c5b182f7140e03d48b985e919d6085c11e8a810bde2f1c60b81bb059a32d45f683350016068c37280ad181602bc3368d5b0b810cd635a86e10b0a302c827866d1efa246217bc09710de21c461481b1021e2d8c0518adf164601e45a2847905ee03740d3833717b618543c383351c8216143ae821710d23084435886517da25b461a4335866a30a219bc0a305ee069c4378871012e30a44398bfd07621b5c19b43b1814621cc437809717fa0bdc2ef81a710e230a403c8b450362043c5b18377008e305c17e8337801e0cd611e83f485fb184c4378871185221cc5fe85770dc216147b78f4b18164074827848b17da30bc610866d1cf6489a17bc86f10e2025c614887317fa05840d8810f16c6028c35a8079168a0c841a785e919d6085c11e85ef178e2a0460b81bb05ee1d4c2c2800f0dca302c1668cb517da19b448c87031efa282c254898d0912145c32642cd968a305c0dd85ef06ee2f6c3c3803d1d0e141c51f8a4112fe247c086810b1b8e0b3217bcb45182e06ec2f7821706ee1ad43af874d1232221c51e8a3f19f625fc17b8bdb007a141c12c810d02160a94166c09f05990bde65a850517da3dbc33689710dca302a0d8c86f00f2025c4398bfd014606a417e809b068a21c4614823d14da302c11a8161045217a43a9886f168a21cc5fe86d7182e184c5b183770ac2085c35a88711852220c3af8335110e28dc51e8a3f198a263467d89d7142206c465a850517da3dbc3368a070b82316432741b1985e1d7c60b8b6315be2c8c54a8b4517b61ee4323803d0b2a3f3439385b504b20bdc0d843358f2621ac32342fd90de025c0518161045221c43ae8c28859b2f6c5a28e87147e28444bf85ef16462a544418c170c8e06ec48c85b5021a41740b68db0845306a42c282ed040f002c0078a0682c3028c4378871012e30a44398bfd0476058468f810f0bc603043ae416190de21c404b8c290476028c4398bfd1106058410384db0bc60d3c1a581a9066d081e11d8ddb0eba16140608447034e39041278f7b040e1ee20b0c86f012e21cc5fe88711852)) (q (ReplayFast.packedGroup 6 0x29dc04c8b63008e281c2f285850dc21b5c3a98f6f0d6a302c60b875f12320bf43368bdb17da00f40b0411590de21c4614887317fa04545ed84d302350456051886f10e230a44398bfd01ea03bc5a280f7012e01e45bf80a5178e220c30a81150236136c26c8e41140e0d1c1d281c10453097c3aa41c18e9609c4848411b90de21c4614887317fa0704051411581ea03dc1b4834118961d7c4438a37132e04541d885e4822b136c26c811b140d028e04b807910de2dfc0528bc706d22b7c4388c29152a21cc5fe85e90bce136c26c84d317b6028c1a5834f080e06a41148115133626544cb8c85124226e451b82a7110e3a1c304860f168a2fb460b838724022d8c6058497018e281c0eb800d0eaa10d41728bb103ca0f0c84f81e7075a11546178137031204ec3c481bf184225843508902892f06c443181ad186a0fd61eb8454854f1d7c3aa411590e621bc5fe80970bce21c461485e909b2028c1a781a9080e0d2c2698bdb09b601e45bf80a5178e0da4441811b1296281c21a82df022a2ec44d4896b078636fc68989b9065a079c22a80af035a06c45a28049074a3a1c3af827683630e1c02581268237003421a82e517623f3c0f24115880e002c21a8bb10786035e1968c590759028e4378871185221cc5fe80970bd2134c5ed84d90bce01e45bf80a5178e0da4441823d046a08ec53b8a8116c6281c0d481a3182e1e1c04e8349015a183c44383a5015e28dc0638cc5132e035c5f6409780f221bc5bf80a5178e0da44388c2910e62ff444185ef012e136426985e117b604545b18787110e28dc6768997036208f411d8a77140e0a9c1a483a50c3a188c08d8bed182e05340518bb0854f042c0d08bb1138e02b20d8c5ef16fe2f1c1b484d317b62d8c3c38887146e265c67685e111060d2c1a783a5021618743118bb117da305c051cf931c0e028a08ac86f10e230a44398bfd012e134c5ed84d90bc217bc03c8b7f014a2f1c1b48b23152a091c11a9271069e0e1c2038b4502162ec41e1811508a641a422a8c17036a185c5f680bb065a26544ce89971242247451b83ab0b86221c14f82cb092e1e04316411587860da443789bb137226644b58dbf065a0eb41d581e7015e04c413f80ad03ca281a085c4db0d4e10d421b8970812f01e44378b7f014a2f1c4388c2910e62ff408a80dd01de03dc2ef8b45012e2d8c11a83f4812f17bc1b4887310de2ff404b8bdb0f0e00f44438cd5147e02ec4bf8bed0216185c0dd8c16812f17bc4378871185221cc5fe89c10c3e2fb460b8e951c0230d44a889971b1a025a08ac5ef00f221bc5bf80a5178e0da44388c2910e62ff42f68115184206c45ed8627196a2d145f682a716c63df43ad44a19312221a153c79b054d06c64378871185217bc08a8c2103622d8c4398bfd0bda08d41a783b18eba08a60608228854f08d46ed875704520d3a0d8c07910de2dfc0528bc706d21dec4438a37142a21cc5fe8883048e07dc1538ca5042e2fb46b183a506950456439886f17fa17b435a85ef00f22dfc0528bc706d22c8c4388c29152a1c9c6268b63022a40546b1862317b62fb460b8787110e28dc51e8a3f132e3a045088c511fe62c744988a23036230bc3c48d60855737443ac41b1963a1e1c1808e2f1baa19fc3ef411590de21c46148c4d16c621cc5fe85ed0bde01e45bf80a5178e0da44418115185e0e943c18887147a33ec0d88bdb0f1a348c3ac8585214637420d8cb45178e2d8c1d28301007a096410b834a822b1e246ab87590ea608d46e883a52145029643788711852029408a8d6110de21c461481b1046a2d8c10b80a5022a21cc5fe875f0f261e245ed8c21054e17bc30a85e901de2d12153c07910de2dfc0fb836d10e62ff44438507146e2d1450a80ef1ac632945f641b1814a04544378871185221cc5fe816f03620a9c10388150eb90a9e437887118520454409875c83631d744098815001905be07b842d069d04564378871185221cc5fe84db09b205646d48b63022a0d3c8b980f714fa281c127830f2121056626d842d085632c208ac86f10e230a44398bfd09a62f6c3c3807916fe0db426c84bd15be2c8c54a8217047a08ec53b874f0ea2281c7a1809d168a1854743803d0a0e28dc51e811503d207cc0fb8ced13ae23b447b8c2109de13c461a8c170a7a3c6c6dc8867120612345f640a580f221bc5bf8871185221cc5fe8c2f014a056400880f512ee32d44948bdb16c61e040b7894b1e8610b45a2834f0c2a085c28381f710ce30820b7c07910de2dfc5b1836d185e21cc5fe8871185203d465a8bdb0f0200442da8b23152a220c7698d630bd21ad45a285ef0c2e3a1c01e8c17147a28fc2ca89d7142213cc3838701036e150c1558507042e45cc114886715b9056603c886f16fe21cc5fe8871185202940ac8b4506de16d46178adf16462a540b781b1196a17a42f6892917b617bc30b86b516c61e04743803d182e28dc51e8a3f0b2a265c67d89d714223fbc27887070e0211ec0db85430556141c195832f1622085c15380b1069e36e41d881d712050ec6114875c855707cc0fb907c836305bc03c886f16fe21cc5fe8871185202940ac8b4506de30bc56f8b23152a037407b82ab140e11e40e08217047a08d404c8b63008e15840d8878317b6185466a8e87007a141c05b80b1147a07a40f98903120e) (ReplayFast.packedGroup 6 0x2cf4133801300f22ddc4418c2707ae0fbc35a86d90dc6303c6018613037640ca1f7c5ed11a6233c2f280f70c2e3a2c480426788f221c406b816117ca2c4c5678a8710e62fd403c8b77012e13542658bd304ba087459e836f10ce218c60c8c270ef63a1c1368a371752285467689971f0e43a478c8db907de234c24b8bbf07ae4364133832a892f0e046bf8d2f01ee37421f7c4d504ba178c2838f8a84db0f343bd836f1d0e28dc50a8ced132e3e1c8748dc5194e4364638426783e2240a12ec43f0882003a10ec0ef1fa20e1c7c5820d84620d320e0c387092d05864398097038208d42738161176d080e36e919282c3025c06b8161038221cc5ee886317f608d41d88bf70406091c438825d1d96083459a821d06d21d7c3c7879b17e63a445e5425d82c20f5c1b48097038221cc11a83b117ee2afc5818a7b080e10e421f8441174228cc2b088250eba1d5426b84d10ebe1e3c4e18bcb17e602743e78c69149a293c5238a5312ae344c8798e811242247c396888703e20eac1d6845509ca123c91c8c5c840721cc06b809703822f7455f8b0314f608d4123820310c62fec12e834b19d20d3c1a8820d176e101c21c8441166a2e845198561104a334c3ae875509a21d7c66b425d812e035c0b081c110e62f744318bfb046a0ec45fb825d080e10e4217834117422edc62583c30f1e2fcc6348a4d148e2664490925b24ba0eaa12ec097046a485c00880970382091c765820d01f60214439801510e213743cd821d9f3a34b2101c011010610fc5188447041a03ea0e0c235014609b411a81c082c301e48b240d780f2035c438916516ed035e04b887301ae0d441b4836f02c208d410184e7176d080e11a8dab19722cba0b0c0d706de0da404b887110e62fd45df8b3d020f10bc91640d7812e21c4439821d17ea035c06e80ef01ee2cf4306810701ca309c1018c0f1d2a2efc217838102c1080e4388097043a21cc5fa80d701de2cf430680dd01ee041c0728c27017603d46f88bbf07ae0cb4568899d132e1f3448e897f146e17042e191170212221c335848b0e52300c3af84e91832197c5e987430c3e080c2f284870069058605d860d0cfe17047f289f3198a079c4ac8a370212221c01d875f11a64a0413c410781761b6437586e3181e29ac60182310cda17047f289f303ce25647008109177e00ec1c0830b04e50396438887317ea03bc59e80bb0c1a03dc06e80971cce2efc0728ba907860cb44ce891d12fe170470081070cd6303c0d692672326236421f87210af23902072c871012e399c5df860d10e62fd421c92672336303c700897f147e221c4308c3c81af21cc438821d17ea025c0728bd30c120974009859102c2137c13386eb0b06309c93c8e67192a2ea44698bbf1846101c1e18781110e28dc4cb896b01ad058676986ed02c1099e438821d012e21cc5fa80e517a6182412e8267181e19fc00985b51106137c2b086eb0b06179c93c8647175248b41e68e33080e10bc5268a4714a62efc4f689991242247c71b8ff522420eac7fb84530596322a133c0130db23b4c2f384df097e188c2c18b3d232649e46138ba921ce300c32f871311950976438821d01ca2f4c304887317ea16d404b888307de1104376849f13f217b424185e701460d24916825d0702099c59e8647177e02ec9338c2707ae2b4419687cd132e1d0c51b8c190ef6221a24fc22d01450fbe438821d01ca2f4c304887317ea025c24f86d90eb627e41168ce9069e2efc21c843f17520fbc006482f840630623adc87310e208745fa80970b3618b621f850784620d3a24fc87310e22fd42da80971106303c28389f90b3610fc118849f069a2efc1c38b3d0c8e179c35a86e31c1619b4601459b801e13549014507845a33a41a7834b177e101c21c838717523ff459e40e590e621c410e8bf5012e141c07289f9045a33a4051834f06962efc21c843f070e2ea40068b3d07861bac267860d01760cb42f58cbd133a187c601891d1f36303a072c87310e208745fa80970b22166c37685e70c3e303c220887310e208745fa80970dda061c04e824710ea48b47a28b3d070218345df81bb1d2a309c8cd8c2301ca19ac33690d11805039605d8fdb13e633144ac8a0b020e46b407289471245166e00584cf02c1164621f823122e5141e439887117ea025c26585e90bda480c65e86270c3e1ad424f8c03167a303c5df866d1c15087604b8873043a0bf49268235043a1e6c3aa44c9904a48fa17ec235195d087611a809710e608745e5860905fa2edc2648441069e067c0758b350176141a264c21d10e62f2c17e8bb70c1208d4123809709920d3c1a3820d166a03ec05d80ab0a0f0ec45fb8781110e28dc4cb832d07820f0c6958ba089df160446944c990e60bf45db8235012e101c21c843f174228cc1e188250c1221cc1d8875d0eaa2fdc25e875f0f1e221c5f98a37147a290424d8a1513ae247c39684eb105e114a24bc44101d60d321d8c8111c950bf66d58096843b025c10e8235014609b633788270eaa28c4136829503c90a9e26c803884e303dc38c421d846a025c0e0c0a3023610fc4a5921682c33b4c375800a8237028c1a791730e3204562de8034814b18343048b308147110410e409780f221bc5bf8871185221cc5fe80a5178e0da404b80a301de03dc07a8b45022a085c11e82350476)))) (q (q (ReplayFast.packedGroup 6 0xb3c1268c0e859f025c43883ef1806087403c8b7701ae2d6c4398bf5240237c459e8bbf09d2309c1eb8d9b149a266455a9077059d13a693386912326456c21f865f0afe29aa1f7c87107de303c10e807916ee035c5ad836d10e62fd404b8579184e499c46c8e67080e10e421f851b177e2ea42c88b3d0786308c84f89bb10c613a22bcc87107de303c4398bf500f22ddc04b8579146e33b46cd8df1177d15e643883ef181e087403c8b7701ae2d6c1b6887317ea025c2bc8c230f06221c2f786fd167a03bc28d88e7177e0f5c6cd8301149a294c4be8999123e0cb4229845b015e101c0d6834f024e085c01d82588dfb2ddc5ad836d110e17bc44181010c1a3a1c5f28bd319ca179426780f714d63a3c21f83471be20e922bcc21d00f221c45bb80d716b621cc5fa809711c637c45df83d71b3629344cc8ab51832146c59e907704cd146e07786230bd63b544658441193513a64cc907717c90fbe10e807910e22ddc06b8b5b06da21cc5fa80970a0e0fbc35e82d709d22efc217851b146e221c3c1875b1845146e4388097043a0fbc35e82d709d22efc217887317ea01e45bb8fc7167a3314676910f1df22f946b488e5184614663e78867183113a6438821d049b21cc5fa850700f22ddc06b8b5b06da0f5c6cd8a4d14a62664689891f0656221c1268aa10a322cf216bc871012e08744398bf50a0e01e45bb80d716b60db45678a87184e399c5df82d7059210fc8cd88d318461fe43c18301110e28dc51e8a41132e3a0448f8c5121f63e1437e83d508b50b5e438821d012e309c7338bbf10e62fd4283807916ee035c5ad836d0b22308c3c188871482247c16b88d324f2101c7dd8ba885af0db44388c230f06221c51b899718a2290448f8a3d19f63a041808b13159e2a1c3fc90fb106a164c37e845b08b20f547c2893105ae288c12981f70fbd0fbe438887317ea0874283807916ee035c5ad836d012e0fbc28d8b3d0af2221c3c18c230b22309c2748a0b0e0606ec5df842f0eb723944674591a33632542208a6a8af328dc51f84e91422309c3818e6703762efa28dc87110e62fd410e850700f22ddc06b8b5b06da2c4c5678a87012e3f445f28519110e28dc51f8cc5132e26342748a110b8240842df864f0c9a309c381870102be14f4098818908fa399c5df88b118a240a46dc895b027914665ad8787211a2f4a283c5ef0c2641621f7c21d22f6025a10ec07910e22ddc06b8b5b06da21cc5fa80970d6a1b6437686eb0dc6303c5358c03059210fc10e8c270ce213a44dc8a0b146e141c59e80ef1f8e2efc1eb8d9b149a291c4cc896918a20cb4195864f0c9a02840af81e9026214645d483ef077d14665898acf150e3fdc28d851d0a3240a228dcb13159e2a1c49c8c8b0a36242a283c6130e061c0444381bb0b121d7c3c18bbf18462064472830f10a913a6676898d114a38cc32783c11752125e0988d2a843b025c438887317ea1bac3768a6b043a236c6d6434187060d3210ec871012e21cc5fa86e318061b64607821d06810fbe171834e81132064044434190e221cc5fa80970db2303c5df86eb0dda29ac16486e318061ad403c8b7701ae2d6c1b6886317ca18141a0888710c21dc21a0ca37147e33144cb898d142216fc6288ff30c9e193438187010a7606242b18c8a859f3064133c86717c90876336816190c62f9206bc09700f221c4439824701ae05845bb8bf5150e2c4c5f2821d0d6a1b6437686eb0dc6303c5358c03087e08c491684e7167a2efc24b83d70ce20b3c452421d90e621c406b816117ca2fd404b8267043a2f4c30c84e50bce03dc8898a6a843b0874439887102c22fd42718341010a03dc893434190e2058406b8be509c6087404b834109be29ac11884e710c60584438887317ea035c5f28ed304ce025c44183ee8683099c6da809684cf01e4438816116ee21cc5fa80d717ca3f4459e836f048e025c2038439087e10bc2208ba914d62efc1e184e517a618541a08617181e06ec83489bb137226fc4cc8d1319da25ac508832b1b8a221c1d581db04cd0d060b0887110e62fd406b8be51fa22cf404b8441087e29ac2728bd30c2a01242b0842f177e10e45d4840700f22ddc1b7821d16262b3c54382470bca179c64d80dd01ea0d041a289f903ae13a46078203184e334c443875f0ef620bc13c44e98c2a0f0c1b781bb20d226ec4dc89bf12a626646898ced12d628446e4832b110e0eac133c2a104cd139630c8d7c84cf21c45898a870f021dec61181fb192a25bc613893123fa319a10ec87101ae05845f2887317ea01e45bb809704ce08742038439087e10bc5d48f8b24062efc1e18fd10bca0d041a28369167a17bc30b8619181e012483489bb1332344c195888703ce1d7c13c421d90e2058406b8be5043a125e4318c26843b21c40b0809710e62fd424b8bbf043a3e2c24fc23109cd0876438809702c221cc5fa807916ee035c5f28497177e127c6f88c0f043a2cf41b78267002617b446985e501ee3a2c30c8c2317a61e047438a3719da229445186710f9e300c5568c18893f0e044318c27079a2ea46878d2f046203dc7c58db5001d125e438816101ae2f944318496859f06ec309836f149a294452989991a26284448f832d0656221c82e87071b8e116c05b89311062264c1674497889e0584438809710e62fd406b8be5043a) (q (ReplayFast.packedGroup 6 0x3a145cb83c70ea613643aa822f146a0cb405788d301e60684056407990e601e404b80d700f603945b78a7b16062d4c1b680951056204408286b523ce2edc0b588cd11ae238c5fd8bf107ae08745f987890eaa1d4c11e858114661ba45f786711b3629345238a511332344c4b48a1118a20cb4326824d110e1c043c385390ac64292126c88310ce30e210ec87300f203945b78097012a01ec40891e7176e035c5a9810502d6233446b8bfb07ae238c1b688830efa07dc55a899b132e26646428a37149a1cc444388a5091617bc2ff8ea9187219ac6ec80c70bad05ae408836d087210fc2208ba11466160436e82a90ea63dc43c485ff043a2fca082c87301ca025c03d80951022234c21f84411466232c4718bf111ca2edc93c8ba11d0a2fec06b8b5300f22dbc1b682a9020a2fcc0fb8c5f00ba1f343388ef317dd041643980d701ca2d4c03d8097012a2044469843f088228cc154807916de49e45d08e8517f60f3446588e5176e101c471836d0f1249443a985ff09ae221c51b8a4119da247c63384530f9a0bc475d409590e6025c03d80e501ae2d4c03c8b6f06da2fdc3c1824d020a02544699279080e10fc21784411742315c5db83c313760c0468d8d1303ee221c5f992510bfd0256082824d01ca21cc5fb807b01ae025c03c8883012a1f341f78bf30f9e2fec3e287c30afa05ac3778a330a6608f421f8f6d052a01fc1a7834701ce0e920b5c0e510e602545fb83ef17e609343e78bfb00f22dbc06b8b5303ee1e0c1b6809708821ba40d388cd17de236c5db830102d6094c10b834e82d70394439809517ee0fbc5f9824d0f9a1f0c28b87d300f22dbc06b8b5303ee1ad40828bf10f060db45818a7b12f633ec50a8997131a28f4398832f065649043268655110e489c2db816b128640da1f7c0950f9a1ad443980e5020a2fc41268bf7012e01ec03c8b6f110621845fd87c30a2e15f4250823d0132110437481a7034623345f789010ce234243268ba112822944719409581ca21cc03c8b6f01ae2d4c5fb878306da0fbc5fd8095110e28dc50a8e0310c22fca1f7c507149a21cc072810517e2025c03c8b6f07de13a204ac87301ca04145f88c3b1d52183c04a4507820a21cc06b80e516a62fdc3c1807916de0db444189571a26221c61c88671c062fca274c24911463be45d083c117de128c3738a3287df2274082824d10e6035c0728b5317ee1e0c04b807b00f22dbc1b68883010e020c11e843f0dde233448083ef110e28dc676824911462e841e08d0f1a560d3c1c1815301f50fbe754838314610416126887301ae03945a98bf70f06025c03d807916de0db455f8b030dee09c41f786dd14660b2411e843f119a23644738bfb176e0f5c18084a118ce47d45688a4d149e294c6898e81123e221c735845308b615a40b28105031a417a250c7cd0f9e2fcc90b87c30eaa121c92c43ef9196234c93c919311ce101c5d08bfb176e3eec1e689b919da25ac63382d787561f34803427188821b7c469424d90e60394926809681cb025c43a807901ae01ec07286eb049a231c4618d4d04bb08f41a7811b0bc63de2126c0e50dd61bb440d88cd087e25c210ec4a11f250396126821d11962044072424d80223b4c126843f0882252a126ced311a61d448b9421d843a234c1388447054e17b210ec43f08822314337894b12e202042cd8161868a1d72072cd271ad2233c465825d1f2e101c21c843f0882406c1388c9b138a19bc005883f0bd6277c00b909f0bde1e0c828407b843a0394438809700f6309c0b0824d18450b3e1e6824904cf259c1d6424d8cd6202c46988cb087e11044718a6b181e19c46378c0282c321c403d8c2701ca19ac10e807916ee035c5ad836d10e62fd404b878302c209345df8df1181e141c338867f110e300c5f28a370cbe3ba4676826707820f345d487c121dd099e28c88a2849b21c404b807916ee035c5ad836d00f6309c0b0882b01ca08745898a8710e62fd4441844f07ae0c0412689bb149a114c22d8c67212a06340b485471b6a24ac46988cf12c6208c4808a6b0dee03dc0df834902020e92126c07910e22ddc03d8c2707ae035c5ad878301ca0db44cc8d13065a2ad44438c190b72099a0b0c407087210fc217844117522efc53583cd1f7626e4676896b18ce0eac3e6827f10421f1203dc0e5043a01e44388b7701ae2d6c1b680971cce2efc1678c230f0601ec203843917520f0c7dd89bb1332344c19688870b72058203dc871043a025c7338bbf01ae2d6c1678c2306021e0c072807916ee0db45898a8710e62fd493388d3181e1fe42838887146e28f452089971d02247c62890fb0a7e1bfc2ca845b17a60f54431892b10c22f944928c1903ee363403d40e5843a025c438824d184e039461182cfa33610fc2c840e581ca21c410e8097049a309c7338bbf059e303c4398bf50a0e01e45bb80d716b60db43c18301110e28fc5208a11123e2a84229845b167a063473682d70c4e38bc5e940e590e2087404b824d184e399c5df887317ea0fbc601807916ee035c5ad836d078222c41e18ba924f23c840a88a6b0b0615fc2f6865f01ca1a5c5f2424d90e2025c10e82cf181e21cc5fa850707de300c03c8b7701ae2d6c1b6824d177e10bc6b488e518461e0c4438a3719da38cc4528ba907820ee47908db502a229aa126c871043a) (ReplayFast.packedGroup 6 0x28fc50891971c5d059e43a80791d8221bc5cc92111f022e5c03d8b9316921e0c5c787cf1df229344ab872f1c0607d40f58b6502ce01e443a8b8f00f62e4c760886f173248447c08b970f9e3be452689570e5e079c52389211a2619c48c48aab15de29bc302849d092a455444380af06a20ce41e083e3170212841d6421d90de21d403c8b9924223b0403d8b9316921e0c1b983010a36120446c8b8d0a1e087428c853f170915e666384588a7f209c269875d05c622b43e2421d904e1f343e282e30eba134c10e44818902146e43a8079012a21bc5cc8f072421143e43a80791d8221bc5cc9211104e01ec04a850e8a33183c3f88dd4890321d403c807b089e02544378b992422209c76088830901143e227888310c2120648081058db2234a04ac86f10ea01e45cc9211104e01ec760840705d210c421d82e517062e0404a8b49237e087408282a190c22e5a082c87500f201ec5c983c7092226e46768104843b220c3dc8754812b0ba4437887500f22e6490888271d82025403c887510de2e649088827043a231c20382e9086210ec5c084e9171e0a845cb9193171a01ec5c982e50b2a183c287887500f201ec5c987752422120450d89d91aa213aa240c87500f201ec5c987750901143e43a80790936141e4318b86849b2e0c1b4824d16c90a8643a807900f62e4c3ba8b831d824844441889d078e24043e791f9149a291c4ab872d195e24845c283ab05420eb2274c78f0ea90a8643a807900f62e4c3c0813115562bbc53787cf0936126424791f9170e29344ab872f0542076c2508cdb1715128609b8fb0843b21d403c886f173210c421d8b8105ca0ba42039211104e3b043aa875d043a467c5c6449186e63f2210ec87500f2484476084d3170a12f43af8b8300f62e4c2ca860f043a0da41b98b6516921e3c5c7824d09d6274c50a84819a761cb2126c49b02cd087643a807924223b042698b850c1e01ec5c9875f110e28dc51e8a4119da275c48f821d171e1e3c5a48fbb012d087643a807900f62e4c9088ec109a62e142ca84bd21562e1c4318b97020b34ec8fc4095970a0226269871680f721d403c886f1732484403d8b8311ca37fc43a80791d8221bc5cc921100f62e0c47286ed0dd63d4c78f407b90de21d403c8b99242220447608095043a124403d86d90dda1bac37180d7171a026c5c582e301122e5c80e8d3b170a041477c40e585d208fa03dc0e510ea01e4908886f17320874408807b047e0ba446941058c1e33ba03dc87500f23b044378b992422204408280e516923a145cb8491043a025403d8b8f0472078c0068d3b09b6317c5b2826d149a228446588e3049a2e32136c0791d82344c44385ef0bc9041603c887501ca2d24908886f17323a145cb8491043a01ec5c78ec11022020c646823f1702078c80e8b851a76317c8fc8b65149a255c6d2816681cb21d403c921110de2e647428b970922087404a807b171e3b044088aab15de29bc3ca822f094232345c083c709d203cc2f685e7097a134c08285ef170a2d9444380e5146e28fc5958ced04da228c24787cd20ae1202274c2a70ea5128610e8079242208bc11987951d82252c6b0449180f221d403d8b8f24223b043af877b170a134c6b043ef87fe143a06bc6ed01ad0aa64e08cb50dda1bac720421d90ea01e410e8b65012a01ec5c792111d8221bc5cc8811203a0ec43aa8b8516921d7c0fb8491171a183c4438a37142a265c652832b170e0f5c0b5421d90de21d403c8b992422204476082a9043a2e3436c91ce855301e49088ec110de21d45cc8811012a01ec154849117190aa603c92110eba01e443a8b8f1d8248442698b850ef6183c4438a37198a379c0b3421d843a2e2c3718e85172e093633f8166843b19b43388b8702d7218c5cb410580f23b0404a887500f62e3c908886f1732134c5c2877b020a1ad436c86e30bc62e345c5860f110e28dc4c6816b1232193c5958131018a02b20b5c66d02cf21ac5c3410580f221d403d8b8f0ef60254908886f17323a145cb80e5165618547438a37198a21ac5c3849b0b7e37fc33f88e3171903963bd80791d8221d407485e70bde18743118887170e2e3451b849b16490256437887500f22e64908881106e62d243ca80950ea9035e3758098812b01e443a83731692484411782330f2a0da45b2844f06c6221403d8b8f1d8221bc5cc8811203a1d4c5c2894b054e1bb464680ed018a3a145c085e7015a2e5c1e3861d0c46053c5c38e311a8a126c6f9407b90ea01e403d8369012d01ee03c92111d821e246ab886f10ea2e644088755209e2e145558aef14de01ec04a86b50db21bb43718b8d12e2026c5c5860f059202244438b97146e28fc3388ced14221c0c45088a503660abc0b3409580f2484476087891aae21bc43a8b9910221d5404a809b11a5025603c8875012a025e4348b64812b01e4760886f10ea2e649088811209e32345c08e85172e01ec4338b85170e182444388cb146e238c6768e07171901ee03c8ec1242221bc43a8b9910221e246ab904f170a1e1c5a48b0d1e3e1bb44348b6500f6473c5c6407b90ea01e44378b992422204476087891aae2c3478f8c8d17021bb47428b97078e1d4c26c8755045e28d403d8999149a2294690866b215e2e2a03dc87500f221bc5cc921110223b043c48d57161a3c7c6468b810dda))) (q (q (ReplayFast.packedGroup 6 0x305c5f685f117f9183e5fe8c17197e2fb2304c87d1d7d17865fc86bf182516e635f8c0c8b6f19fc606459b8b3616dc59985fd17c116de2f885f71671166e5f88bdd0c0e2cd22c8cab9171221f45c8453f98ce22845da867f1775146e01d8b9511022fe228cc5530965141e03f807d0102120601d903486d315743e1436380ce14ac53142a18f8a1f9449f83ed20d509b6174844a81ff067c05580fe84b3018c0328402849b07dc1b28256843b23dc7f142078db61b5c0b3c00d040d041647b90ca81af154c2ac872480f310ac23a403b80f221d401d4097901a203c720408990a6213416d82b30f420c6203dc5ab1acd00ee044886f24223b045cc80d700f6025c01d84331ded025e0448ec110de2e6406b8097170e01ec9088b8d043a339203dc07b17263b04044886f1732035c9088097170e27045c287811e3e136c12685e50bda00ec30e8f8116562c142408b97171e1f3c2e5886b0cc62d945c5836f1df209b452640d78dd61bb478f409781123b0490880d709b63c7c4378b99020a10cc01d8b8d00f62e4c5c1843d1702068404b84d3170a18243c085e70c460d8c4438a37142a33b40b38b8f05420da467f4105a42221bc77b8b98812f0224760921101ae136c78f886f1732069404b8b9724ce3e0401d8b8c812f0224760921101ae136c78f80ed165603cc26c85e11476067c06e84d3170a182403d8b930f0221bc5cc83691cc62e3c04b8cd5169208bc40d84e8812f2cac05d809681af3b042f2807b17263b044378b99242204147c08b9704b22e3c28380d70bd9141e3118627171a107e5458b8481af3b0403d8b9310de2e6490881051f022e5c12c8b8f0f9e1dd42f78b0506d2398c4508b85149a344c44380d71f050da633586770cc62e2a12ccec110de2e6490881051f022e5c2da808911060da420f84810866206c827825911a1120607c871900221d4c3ae878f047d107e90885ef00f62e4c4378b991d8202245558aef14de03b431186270e322e345c287530eba19fc3c0878f047e075c4348b651f2a221c51b8cc519da16fc71b90211e3642548c243698bda3b0212cc8e70c8d0416760803b020a2e341b4861f170a09645c785ed00f62e4c01d8b8d1d82187c5c287810c460d8c5958e87146e33b44378b9901f22c140d29267172e107c5c58a73119d107e5c186771b36025a1b4c5e51d81096643a8079007609345c3860900f62e4c3c08ec110de2e645c686d902ce321451e888706c6188c2f2424d80f23b04437887517322e3436c927b0bc9059e03c8ec110de21d45cc86d900f62e4c9088da50f9e206c8c98b96820b01e4760886f10ea2e6401d8b8d0db201ec5c98089242200440b385ed0bca3c7c38c80e90c3e49ec1018b2b06c62e145c38b970f023a1c51b8a150eba1d4c11f878f23be2e3a01dc87500f221bc5cc8ec1242204145c2803b01af1e6c06b416781e617b206bc81b1a4500ee43a807924223b044378b99011204145c284d3049a08fc0f1803b0f9a2b9201dc87500f201ec5c98b490f062e0c9088ec110de2e640448105170a0aa45c3860506e6221c51e8cfb0602134c7408167171e093410b82590076035c51b8a151cd620d439685890ff2122c469850d080e189c93f8b2a849b21d403c886f1732485c90841679036413a082c07910ea04145c7807b0dee02244378b991d824844441816709b63c7c3768861120237fa0b3c6f71106059c78f86ed0bda08760d28ef682cf209437588d30bda39844308e9e820b01e443a8b8300f62e4c082836916ca21ac5c38a8b10ca2e5a082c60f10ea01e403d8b930f022e0c4438a3719da041424d8167170d05ae2f285e709b603b4720416782ce21ac4318b6518ce2e5a0b3c7cf02d5041643a807900f62e4c3c08b830c1e221c520891f147e284451e89d7146e2854393859509c602245778a6f10de2e64760921111061cb427584f30f9a1f3c3e887d3097a2e5c40d92170ea6035c3dc88d3048e101c04a84550e120f043358481171643ac8ad8442812b06e40dd91dc811321d403c807b172621bc5cc8ec12422209c04a8ee91716059c11984e9171e1dd40448b85043a04145c685950c1e234c35a824d172e107c4438a3f14221c04240c66d0a0d107e5c1836910ca2d92126c87500f24844760886f1732209c0b3823301122e140828b8d0c1e01ec5c9821d09d22e3c3ba80951dd22e2c338848123120934443421d90ea01e403d8b93242221bc5cc882702ce08cc2748b8f1d823e045cb87cf01122e1404a8ee91716234c87086b5171a19c477c8e391c5d059e437887500f22e64908882700f62e4c7608105171a08745c18f81172e059c3e78519171d059e03c887510de2e647609211104e02547748b8b020a2e3410e8b831f022e5c338807b1726059c5a4878305922aac5778ef9149e291c5288e8112d2284420f864d1c5e145c5c284d3242e0b8c3e5441f832a47ac03a89b3083d041643a8079012a21bc5cc9211104e04147604167812a21bc43a8079173248444138ec1043a2e0c0b386d911ce23420b3c87500f23b044378b99242208745c18f81172e209c04a8ee917162e340b38519a09e2e1403c887510de2e647609211104e02547748b8b0ce201ec5c988d30d6a38bc505850f99da2634713448180f221d44378b991d82484441380951dd22e2c338807b1726) (ReplayFast.packedGroup 6 0x2f743008b32850f0ebc14383ac9f5b002c0a48f9d9de2019a7cdc3d717353c8e0ba8f229dc33b845f24f979f5a2c2a7c1cc2510fe2e527c0cbf10cfe2f727b7cf6f170d251e4a38b589efb25c47bc89c29edf10245da4f658cfe303a7a5c6cf13253d1e3e182e70f910dbe1ac836f16553cd643d8b8e9d77208c7c74cd39c5e01fa25acebb096a334c4df4f3383fe07926ecc0831051334e6698ebb096a37643d84f0d83863c9a77dcbab1c662de2778c82305170a2c3e24ed3829e01f2754c7cf049112d63cd8ef31d52422c25a8d130f864724031881f034633da766ced31ded3aee66987b90f66141427b8ea91d76030476689931da73bcc78386e91186485c3e282e312e13b3666987b90f66141427b8ea91d76030477b89929d773bcc2f28cb50dca390412f87c50eba0a2c4844ea99de635dc25c83ff00ca1f24831925f23753a4662a82489d1f209c119875c9d1717446bb4e8792d60ea273dcb9b08262e026c3c1c71d99334e6c38cd31cdf1e544df4e4b879a0eba717d25f0f89334e6c38cd31c4136fe0a2814f1b7e019a713c87b1e3d358e32f8d630ccd388684587b510121f0a6dfcff900f9361e0608d871b7e376628284f71b93335443a4dbf8182361c6898db18dc621d26d2cbfb10fa309a6c3c7931e0e422c7a84d6786920d1c01a82371c81358e0d188ac9ab708f41a74d5398262d043038be89aa3185c68c4d29974e103c5de4d21829e002a689d08b096a156432f4d11975e103c5e24cf780160552670c68d1aed30f661e8166940f3bc467085e8895b1e743d484b4818312b406084850f92457c62983b50cd206a45034cef971e0d645ba4ce985221f223d0c7a10f5a12d2670c6e11c81334e3c989be8183334c2e880c099af2fec4408b9699ab1b8c2f24cd381821cec6bb4cc7a2be0a4465cc7c50f9214c44144cb1834a3902657c4390b2112b639d84ac995b195c3e18585105131266208c48992b2eb47198b7a98e333dc005444d802614cc2264c5d8d26019a51fc2ed119528de0f2807e8beb18342fa8b349217239c7f144ad818228dc0d48657121612b46298a078b0a003a256c0c1146e195c48581a918e248dc62e868d095a1564245875f096a281c51f86f31de6182251fc697035219ac3738a3e940f1ea45034c719aee005458a800e98bb0a3c799800c98b306940d080ad00f928de06085d1146d315e1e68c499c66259c1d54c41879a0f1c5b44a3f9ad6002c00b918913c128de1ff8d7700261132503c79310e922c67cb8f47178521be5d38cff177912b60608559216612b40d486570dc2242c0078e41097232b425a44ad8182156485984ad0a0a1792256c559097617242f240df85da037a226c44d0cd112068ba8a4a889b05dc0d0815481831cec503848122b6113425688b1164a030451b8505094e28fc4378a4a947f2c9451d4a37a116199c1da87c8940f456c22684ad116210e437186e71e3e28dc04d9217119321fc53548b1889a10ec21a802712ed12b622680c123da322432f80350072422c28285eb149612b4437c879140d12b6060844d191247b401c80350a0a17ac01b8439242e1642240c44d01820ffc45891770cbe12b43e188c90b0a003c25b8081090212ce3d48797105112b61768c5300fd113622684b3095a03048ad915f10de2c540058a3f140e30ec3c58c3d90ee29aa51fc4b322b611348af80c1095a21bc58a800b0072026c3718a3e90df457c331865f138e0554298806123661f1461e8a0710de284c3ce8e20987b271c01a80370072197c2988cbd147f485c61e8a4a896711348af80c1147e06a458a800f09661e8c0d48c3b8016120251fc44d22be03048f684b30f4642044e385068923344424849c79e6a002a259cae5187612ca226d15f0182271c8ad8c4110ba17342268c49162a002a226c44d147e264a624d15f0182271c8ad8c41189214142538a6d0102281c628c87914653126845866702aa01848dd4c41a2be03048ad8c6f0136003c0058e41007232f490b8a33187b21f453549c787fe22c448589c7162a197a4e3c3ff138e199a61dc06523752c96005857d22ed2c4e2f685e50c522c12588c03b125230ca54aca9517d92b962a6848509652b667298664959b00ec6184a8f951e2e22556c3ad17592a565ed85f317f92a1e1e183ac94fb30d443b8c2694f7021c2214a6f9cde2d9a536c6e11483003c0058a3a947f179c2f28e4101ea28f626a8038946f13dc24184dc946b002c00b4a238c062fc24e4c9c9172a0d4c5e149c9988231224e3c00f00162b3425c49938076264c61949bf807626ce6128877186522b605488ac932721e45fc455390ee2f945ad8c1917a62ddc6078d651679140628085530975262627b8483096d25fe5de83d716e925de7b28f5a818303048ad915f001925b65c9888117ed25662ee84dc928f0c045de4929807621ec5ca42938526079248cc43b087a0032485c2ed0f8523be47b8852916306a40d08664818314c43e180c10cbd22b60b981548bff15f490f45f98bfe2f5c5fc85f918252216095812d02f2036243ac03b0fbe2fe2418c42f123520be37e8bfc8fe3141427b85e48fbf00ec3c3c87d184916de2db8be28f071b9c33246098c1249523b8c03b18651d6e613871790fe2e5a2dcc5b917e51bfe6178bf70d7e304237ec87d185119be43b8ebe8cab)) (q (ReplayFast.packedGroup 6 0x19fc5e75035887610f48524f578dce3b927aac437086a003272ec53309121f0c2c190909b93449414c81e50a621f14175882899ab132c2444c7782a6322487e83b90cd248dc57681830a9e1aca002d0fd000a0ee262ec00b20692bb63478c5c94cb17b407686468e77457c2e445ff897e17b22e4c80f1bed14160078e41224d1406298880d0f850d062118340895b14b4007448180ca3972146c355043e2bb2144c2c1080907463348153051a0a2401c84d5096903061ff80c1090215642e885fe81830ffc0e880c11dee12b225ac00f02a219a2256c4810a02141425a84830d3a074424286691ca6004c25645058902140434b889f21c61204280889f0d2e0ffc3c68f568a03074424085590e7642cc28284b50026121433481770a01141624085590e7642cc0e885050b9217944c945058e7612042ac90ea8a03394c256c15519c6264a1ffc1d1018214042828c770a0214140e88f550902156439d84b9095a0ffc334869d0026335453245059eaa1cec2408559097614148598dc9137d33567aa873b07fe12042808ce9113d14067aa873b03a2030466a85012066384a66acf550e7612042ac90b303a20304709850119aa21d2280c4810ab23d5439d84b903a2384c34983ff0cd2004c25d85050a0243ec0aa8085032e1c8c7a89090a1f712042ac8f550e7643ae0e88e130d26019c871c3ff19d142565e183d716f53d867b08ff4a0fb00ec7c14ed597c216545e44cd59daa1c4c66a4f5795ca33a27aac5d1090129960aa80852121281e01c80350bd517fe3c58797097512b63ce87a9097507462ff84810cae12b40e886e30dc2281c3cb9090940f41f40e886e10dc617fc25684810cae156425d878b2121196692983ba83a3281c37486e70902195c2ac81d10cb2299425c465990b617fa0e8ca07090248dc37486e70182196432b90fd03a23aec0074a07895a17fc2408559140e3d5c7aa907d09761e5c656507d90ba17fa7abca070902195c6708f47215d281e25685ff0902195c3c58a071eae1f0a503c5ff0f1612b42408657212912b62ff84810cae1564060879d0f5212b485984bb0b9241f487186e51e8e281a83ec8dd20f9438e2ff87910c11434617382e30eb935de87c8a4c8bff35dc24086571e8e432c2ff800f0dd2264a6bbc481018212d432c83bf0e760a4491b8d76a1971b84372800ea15f1b4436a800ea1571e5c02550a7971a19fc5c3507d8dce1ba44668819001d40b65e88be30c162cea424c8490e393f361d28348890312042428db09d9b2db40fb8b509c433a3c3dc4413972a104c5e14c4784620bba1b0cc4706be0d845a64db1a0c63f34532cf47001d27e651d8a64890312044fc44b7a05a1cb2240c4b5096e1cec240885d07fd27e625a80c113f2197c2a6924293f3030425a8eed1b623b3437187a113f136c606084b51dda12046d8917720fa3ef26d8c65d07711806892865d1cb5120630084811b6226fa25bc4b70ccd1e86374815323a62c92300c481096a030432f866324da153429882911c421e841db829102a23224160860102a2448c852d0351ccb21c45354e218e76120406087b31cca26fa240c4b501823bcc013873b1c42120414c800d211705441df4e218f263882240c73b096a12043cd908b22ee141a240c73b096a009c3dc850509ee1204283815322ee2c941ff81a70baa02b2240cc890bca1202766cef301823b3440d84f71dd2137284fc5810b0a1d72149c2930472003281bd03717cd38863ca8e209497003411b829293f327e443e8a4a85270a4c006509990160d8a84ac6d121231f0c7a38828896f0ecc3e444b5896a216425b508d92121f127aac0871ea93ef603f808100fa30f27b2c87b172d12de25a885d096d26d611e83468fe32d8c5bf8fbd178d12de39d81d1096a122c3af84b70f521e5c3f889b514fa21dc6118c1917ca3d948c447f1896a1cec25b879703a21fc430449b5984230d46178bed136a305a840cb9316923eec5c14e479e8e3f34723505f879a41da56ccad90bcd074625a905f03a241f63c5879710ba12da82fc8590969074625a885d03a141760fb805ca0b330645ad8bbf1f262dda75bcc550e59330e43e8bfa95e321fc5c74989975221f45d0431f863e0b1a0e8c0c1096a40cc245875f0e7612e425b898900c6019428287a90f5e335457888e110be233c46682590dd24664237847307360742578d0331986217c5788ba714de2e945cf905717412bc65788be317d646245f34af195e23adc60f8b6117f62df40fb90569d6f40c452689ed1d6e2fcc8c48bf695e32bc460850578be23a6a661d0331fe6217c6618be317d62f945f38b51176a2db47dec7cf1905330e81b8af10cfe307c5b08bc516fa07dc6618f9295e330546068b5716e62bc45dd4a239f7a2f2c5118bdca0a33d945f24f819f022fea826c87f171940de616867f18213d967b28c26a067237c8c65031914a31045b38d9b173540a666a8ee90b06137a80fcc411f362d9a80dc0eb1c81405e367865ea00f2e742078bb2869b0264720834c8fe31b3c3f840ab815600d27fad01717613fce5d78ba50cfe2e7a7f1cba9081e2efa2f0c5e118653f3e3c489be9f9b14c49104fc9a4be07927d8c035006e33d251bc2bd080518063e28dd1146e20a225ac73b09690ea61d4892113a117d62fa8bf917d217dc5a045f58bea) (ReplayFast.packedGroup 6 0x237c4658897888210fc43e88211465044e07981132242189407a80f70bca133c2658e4f1c82281c44b843f20a9044e0798113112a233c6d68d01088214123e0c7c119861ebc549c87d15262dba532cbab16ba40dc5bc8bc103ee0d9402e47c18f82330a2dbc0f3251e1ebc53280f3251e1ebc39e85b7111e044a956c6630cbe12fc58945b7a55a330c848903710ee16dc5f68a8b182d1fc643b8a7d185e2ec43f88c20a56330b43fd8c349bb302146ec4d11975e2fac61a8c1516862f145be8d111ff94abe2ae87f6a55b330c43b8c2f17da308494ccbdb22b22ff2947c9770f6e1cf4079875f14fa21dc3048c2f17da30845b18b7f20461f3c6c98b44a45700e4040922a946b003451a52878a9616ba93fc8771841498e0898895119e232c9318d0105da141293dc49b17b54976295868f0cbd472e43b8bb08f831f0493d5057801649fa3e0c87d17ee2fc45e58bdd0f9e45c23cec8e11ad11cf607987a91a921cf43e080f30f3a352461487ab0f521edc30483ff022618a42a94f2f9a9218223e0c0f31a921ea43e0873d8e7a18223e0c0f31a921ea43e08a6587fe18223e0c0f30f3a352443b8c210f522f6c5f6849b186a2ec43d58b630ebe305c33f87b716fe0f340fb8d651c22415c5a2835517fa408c5cc47b790be03ca39ec61b0227044c2f343ff8c423464089c5e5097e044a18fc35516f5099680b8f2f0227197c8e5866881e7044c4308113240e26fc18f82650f6e21d4411882107fe1cf4079426584ca26fc01d831f1042208c62e8433022621d44df88670f4e4384532431f822609944df887525324a3a132c1130076481c4df925d1042208c62e928723da198c32f814f028a14ac3dd87c11426019c102886907fa099418f5287937e00ec92e88211046317443a803b240e26fc93188cf12021c4c68c80f71f05497601d8bc318622eb490389bf24ba47b463786630cbe4a84098852b172a099c3e69286a4bb044c01d920710ea26fc465925d12022bb43f692971de23172089c03b240e044c4df8821104631743d8887522424aae07b907ca5533b4c33152a788123ff2951c5c1247f02f491f4113807626fc9518c6f02254a1e6df929b18b9044e83e8113250d4a8e95189bf115e232a951c03b183a481c6158c310f9e2eb44df88d3254631bc33192a1026206845ca826718ba10c45e152a3858e4a4c95152a5886210cc62e52a3a54241f2133c3c723f2102413352a1a52a09c4943d28711a54a7e17c87ff1dad29ee0428a7aa53b10fc469525da4c63ba2487c17500cd09960a2814f00ce099403e418988a611541658189121d448e46d88caa053160c2bf848901013dd64738f749e5f1c4c68c424390423cba079ccd5224239040cf80f301ee00d433482430f820792330c4810cc1299653285050902197c331819f24b929964df850524c6198426f8a652051198629991ed2246198294dce2f1f5a01fa94cc5310e6a1f0a947cee9251e498c21891210a094a5e2988aa4a52b20c446952938a622b12200c7ef056e1002896c19b034a04b2437c86f1142229472b87cf078e2f024d7c00b001a44b44f043699846306482889ae858f14ac1b4426583fe079413282c6a52310c42198d6aa51f10c49318e40915b22b42eb528d8aba197a945c87d17f14a2621e8c7700f9446e2989271223631ba910c531244149c649f8500a40f00ec4df907d10ea1b8c9039271088210fc62e88430a010b5e1e38ced12d60b5c8fc5287887e3172942cf93250721ac5bd5273887249cc911527f801a003c4f052718dc649fc93852819f262d4293fd24d22423d5c9038819196149f660c927b90fa2fca938c6e3249a3d5c903881924c61412933c43f1199498e37181a5034219a492ed1210bfd496e369869303961c8292cc43b14ce01fa620cc41114536c62998db0a49b1b8c4654f8197f63e045db8cff174149260748034a483231c9248668831f1ffc416818f18b548fe05a80e08c271cbc070872c8c1b184c3068be0a47314c47205231852246ba916c153010148ae2d8850ca44f39b467e8fc50dc21b9404d5221954a465a90fcf4515323ef28cfc7e5233d485616d8852a0d741ac0a5921185ca0ee2876c00f21d93e3e49f880f1f1d47ce929842508e5478e00880d4a3bf0e0454c8f451f6147769299242a3b7101c3e682cea39322841248ff2a38f14048e3800c8cc3005433051c7901e38ba163c1ff051e0b1a8dfc397039a11da8ddc533154946b65d48cff177d467e2959124958331dc560800a93cb052c334459993ca16628cdc15318ee33e41df86e5052e002a8ccc437086a31722cccc5b0b3206cc3825197a46e49b266ac53319a946363f2852b0b4e12bc34a855ea073002c81c51858522019a74bc89f24d90bee17d91f2856b0f7c74b4227856a089a8bbc49d0fb21cb28bac1b90e1145960cb901382e2073a6cec68d2025185607a84cb007102960528b330c2a2f221bacd9d06910dce1b98375164d44fe9008b56a24f1a243438db8a24719a40bb8a7896130f1c58450fb81ce00d265cd1d721f608dc65c51218bda13f42f3511b82ee19a288ccb6d06b22e1a87dc1e323ad1cde1e683aa86ef0db41bb8b2887ff1cdc1ff4a1f943e0cb2875d2530e71438e1f282b9076d104e2098c32a14b48dc3315091a1222f6281ac43d0876002c81a50919792)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ace759884ea23b10c488e52b9873618ec8db52b791022e6293fc00b001e49fa95ac7410c114ace46e929f90322332947c00b001e0034500527f801a291293ec7e122bd498e1e18d991f262c9a92dc2bd10a5184e8108612a4b3155c2d8524d8c6e071438f523d881a2a1a91cc0bd0d021702917c0bd0b8148ae3e981f90e5d434e1e790d2823317c408c4fad829e3eb2624c32118912ba60088ae894db1b945364095811e025212ec43f04b9473640d924d1e0e349c46586ed2399489e40d88df11961b4c36e88cd0352473604d875d12e20b943e5915f0aa246aa38ac8f70e292b060a98ac0a35b00cc9154fad84863eb277ec761253d025600d809484bb209c12e47bf8f7e3bf2744c8f31d112bd657a893c9a9b1bac6a64c79853231e2659c681196526be00789aea2371b9c88d4d7f885a35fa012c60b004906c60d881289c03181c7004e7d8cda39f28c9c6e3239944ce21c922e9a8f1bdc6a3512191ce496a888c37d244d3e3e0308f8ea0f3208c92c4f758dbe3dd23d0c7a119112c965928c88889b11348f650478c3a411a53bc23d14ed3d861d38f6094cb113c53243ff8d9e0ffa4e4c6d32325256619089c88cdf16044ac42078db2081a2b2c8b70cdd121624285649bc70b1483c4397872e378a82ac08f0122116a360c6c1207b06cc38150138ffa316a280c7e10a01401e0508286822721640894fe390ee308a797d007179e2ecc5b58ffd16613cae2f3903d0bd9185631285e70c2a179275fcb4516fe3ff45e34e7590ae3cac2d6411390b6044a54bcbed178e2dfc54b8c349c9f374413d4da39c6634c487f4d718c7635c2670c63916eb0e7444d4a6595e20d7459447c190fa2fc238ec881170513ee53d88d2846f05f40d54113822608dc27d83ff14f901ee47885ab00f6226a27dcda5046f044c07987c10c420ffc11b88f502e6226a11bc1130f820ffc79f86210bce13ec11b8a6487ff18842f383ff1e7d13ee5d491cb07ff237c72742378f82044c1ff87c102262dd4079823718462f945df87cf078e47e4526899909f6237c4bb9023167a366449e44fb8c4239d45648976846f1f040898f3f0996133c31085e716ea03cc6d188df12ee408c67080f501ee281c61e8d6710be08dc16f82e50fe209ec79984fb15da1c7480986629b471f04089862116ea03cc44d8ac919c225da549c8f50c720e6c44d4989879a0d5c88447c18f8216443ce86088f8349f44c48ee116ea2a4c3e08c23177e2f4c3e7877709362e4675b91f88f83044c2c88da30c121f040894a93822618d45ba80f31526308c5df8bf50f9e0f1c4518a4d133222045c88da31ceb226c42f838920b12a4e08986350b222a4c6d1c8df0c1133861c4837f0fe12a4e5ba80f31136217c1c48a9296eb044c4788b7519c20e1474483ff0b2133865ba811311e203cc79786210bce0ffc2d5807b80f61c8c38d817d0332073a03dc8f10b5601ec38d81212222144c2418ce08e2b0c5c13d827d03be48d4109847705861c525bac11301e623c444d86211e5d2bc61a98357165d2b863148ee086d32dd474a8b3a82271d04661811315c2309c5f2905106d229344f6885f16ee18244bb8fdb15e12b86089860914fa25dc43b885f2396408c5f68c2f16fe2d1433f8fdb1a622b82089c1131987303c43b8c168227044c42f86091986309c5f28bbf16ee3a5473a4cc38c12217c0898a7d12ee21dc8118bed178e154c5bf4113822605ce1c289768227044c30480f311e6226c31286630cbe4ab425f85ed01ee394c791842b24710356054817301a9044e335811311e6182453e89772046217c8188a4d13da36bc43b8bed182e2d147ed8b7e8227217c49e81130c1229f44bb90231b5e21dc5f68bc7152f305c2a9ce951689044e49e885f01e618244bb9023070a226c0898625062e154c5f68c17152e30822aacba9184e30a46078bbf1fc62cf48d691ef2081044e089818302fa11da089c93f0d66155442b40f381e621640894ae981ea44ca54bcbdb16c635945a24a65a4fe30623dbcb7f17b644e45b1473d90f62e32089c0f310ba03cc42d81131752309c3db8b77079a29940798be50e7a306454b903311be232c57487af17a6330c24d8bf51042237c46582ed14d611047ba819b17222efc90c83530c72442459e4ae994ca03cc54b903311be232c17687f90226309c39e8c2318321f3c3db8b770ebe2d6c8fa8bbf1eea2ba254bc11318321edc5bb8a65184e2ea439e8c2301e641447198a4d1332368c3d78bd319862a5c5fa4da398322ddc5ad905915aa1e741aa8b90952f2f94613905122b129960898be50f6e2ddc532811301e62a5c60c87a307fe3afa54bc113184e2ea439e8c2301e61d7c3e78249149a255c54b87af1b462f4a54bcc230f9e09245268957152d29960898ba9184e1edc5bb83cd0e7a2f9461180f320a238cc526895713da26645328c190f4a2d6c30490771ceb25dc578d02316792996607875f0f9e29945bb8a979c062d6a532c7af17a6126c301923c912f0d541b58b2a8f83232c44b90328eb721f451945b79c82002c442411381e6216c079885d022506260f8818882271edc39e80f30b6e044c3e08cc30f5e448431285e51c9e237c470875b15e22a5c73a8a650f9e310452689571e8221fc5a44cc3a4c603ca3e0c591022716dc07987b70e7a1e7408987c12066) (q (ReplayFast.packedGroup 6 0xe246f0809b06913d8e47a81cd0c721c7a727c39b039a18e40944d6790ee2cf2688caed24d932b629991ed15da378c6744c3d8f9e365a54bcf63173129b61a98eda945312d40a88c771cb601f225ac083010a12d20b9c74102e50d3621488ce83a723cc1cc8007062e1eac31488550092393a0b9d2c5069a044c37286e103a605cc61e897708563d141a38d6705c60bac96b4a0191923c7a4fec0bb066127ee03180610fed24de5418acb161e24da4efc039006a17b22aac9f90c5229144ef8a0113c228a44fd8d6513f90d361a689768a5b0d5c70c434d83a6108c96283851a5e03dc1a3852d0dc20d346e88df68a5b074c211852d070a0d1c8ee80650a5649b42ae912523ad14b696281d3070a34bc07b84231e8a0d1c6568829153202647d8852d09aa19a432f814b10b21acc2ac8aa883a725dc42c885f258a074c08986e50dc229b42e48a9710ee15522e4c0ef07161722536c85910be4b140e981130dca1b841c48a6d152e49046884f2b861a08c413d4a6d81de17269708fc48aab2efc5ad8b3d20a20dc42aa41d392ee216442f81d31e564b1431285c914da41aa865d21107793cae4bb81d310be21649628f2b0dc21b942e48a6d2196003400588932511172621a85c8a0d741ac6be85e7259a390251ec625071232b451e88291afa48d607b8e409e5741ac91a4a3d995a0e246f085ed1e560d241168669086e026c0a98a3c995b0e244148cad14d948d64f292cd0a0932b61c48829195944460f382769fef3fdc5e4860716613fde3018611166509ae2f285e7097e09aa0e9c1d312ed3cbe5d88ff517da3afc60b4daf974a2f845dd8b3916e60f0c6cc4c7b9e0a216447f4b1d976a2ccc1ae8b868fe33cbc5ce44ff8786180c4dd8a0d1fee114c58e8c7b1511074e0e992c510b223fc91a92ad10be29f427f8daf10b61fc227fc62501de0e2c88885e909fe226a956d2c525c618a442c885f25594b8e91a804b10b24b1442f9111255b2a5c53e924190ee36ba91ac85911fe4b140e981130dca1b841c4885b197230f4118834b01de01241a382e505be0bb48af87cb04e60b0c32e8c96a2234444077838b15d222128d7c0991c91467e43b8c0ea1eb21dc5df4cb987123bba656c6e10dca177c04c8de094db1b84372800d14d920a621a8e0888b308243a1426b960a19a20e9c85f03a6216c920889d258a20a4312845904d63ef44bb92c50c4a4b8c96990f50bce35f432f866301ee1efc720482983a6216c920889d258a467c65691af1f7a224c41486e10dca25dc7aa8d6690534b1465c8dc91052085424092ac99734b4c331865f02a214c43df850490530a6465c91250f8a0d1c29882ed105146be9629241233e22748cd815319f2224c9758976a33f216c0e99241113a4b1413592e725ca4b4c4bb860121eb1b843728a4b1ecf0b0c10a46018bca12fc32f426b90b6490465692c483a7490444e88ff10b64b140e986251e0a3bbc1c48cad08b228ec14c8f670dc21b94006822b1e66079430087f70aae156c1354601a2be18027b3c5e71afa4b3407c4459a336054c67c84590dca467c005445982a633e42f38c89259a3ce496990f51c81091622c8bc683a7490442d889d258a074c0248cad048a3d9c449888f235e25da90fc2e104f546be90f822d086a39227b3c011258a4b9496991af255a1b8437284df1ecd46be14c8389243e08b47aa8f330dc249b2122cfbd25ce466c0a98cf91126223c975824514b648d48d752eb81ea10d421b8099069532b644e8533195a4b4c8f686672196052c14b87cb05da0edc974c2c508094b9e7de919b02a633e426f85e50bd21b94720919f852e457c8d78d59858a325a0e9d241113a216c9628629073a074c8cf8d5912ed4b9614c91250f8a14c425f882905da18042f24d5981de35620e9c533195a4b4c8f6866720c6432c78181d30252178c554855b0975467e8cf8fbca5c74b1465692e30532372489287c5042a14c441482c121e94b8e3128fbd0c2a29b421a919aa5c3026c1a55289806a00dc1a5524190b229f28cfc0e902a617a467c84dea28345046744edb9b9e2292150c2991db60a84406800d02a20ef48cf83ec9db7203c14b82a09cbb41e400689192511391e76d8be4992f1fdc9578c96995b14cc7238e5d1e8e32b470951418cb60eea7e0c76b2281154e92087ca88b3154c61a441187ae3f0217cc41105f2116296fc595151220ea491c9231b7201040f9825aa5bb052c1df41b7836e1c0a8bad17512554b6e17c8834a5b310f49445079a0f2054c8e9528982a2396c04186e9251212d629984b4a0f3208c14b907925af14cc3e552d58dce486c298882118da19a424092af076a1f1a969c481255d4b4621d88231bed4b3e25190fd1bda02b26f5c3491bd60d3a32acbed0caa305c33f8cc916462b7c4f689990c1e48fc19549e58a622794938506b8e761f9c49f926d1e7241aa0e9c1d302f641aa966c08302a2198c334854f1e721acc1de818115824b2e299829900f94a7e31c91609eaf23949658f571d4e4a9494f52cb91ca233c7ab92a4848b09f413c82dd04893aee32b889f11663aea964c85f16dd4b1e21f92b2a58b4ad443a420d870e0832961c3991db94b063d58b74a20318d488052bf808e440a38ac3990e2a001a95ecbc71b322d126aec8f10f5216ac6ae52bb977a366459d485590aa) (ReplayFast.packedGroup 6 0x1e2c8198d59205205447de807d0a66418c96987c301821d2c55450298016003c814503380f63d9c3c587990ebe217c14481e520663566013881f052e1f2c32e8d59219540ce36a90af001640a641f903f12e235ac81c80170ff226bc8fa4f679ece0a240f2807b20521bcc135861523360a9a814cf6700f6217c0f281511e7306a47de80370a66418c79c83b89f7b069c0d492ce9f6f1bcc4a5826a9ecf01ec14481e50daa09ac30a8f3f93f22c9640f82970f9634f4299803893f31b54857800b006d0b8617082dd0ea90b0617182e70ea90a2642c807b1eaa01ec0f285810b0a3edc3a9857d0da2021c042888f1de62b14969855b164a1efc4fc41e580f60a2416081e49e6f04840234e4f98362cfc5ae802517a9292e26d8f3e947b2a4c47a86350a264b0c02344b5a5762f8a160c531103a4a5c576865e83cb0a2403d81e510123444149c2910fce1f120f2c07b051212d40f2879710b20b046888889111e48640cd800d05260b0c01342c1945218020f2c4b505320a2442c807b1a22018451e8615086e05441de87ef058207943a88f3f1d8d28f65148a4b05860a4a25ac07b147a1e5c3c587990ebe0a2442c92e11a22217c2d78061096a3d9c06c8c771e6e207c12f8e4f24213d9e64492310016378c0134f3798ee1fe440f903f1ad620fc0079039135e47d400b4c77938614cc56244b59a22018442f8859010612d494f807d1582066c06d88890c721c8a51ec28910b201ec9708d1110be018463b8083096a4a7c03e8ac1034a109c06d8a3d0c52346263bc61518ee292c01b87ed0a66003c40f8ac4947b01ec144885925c2217c68880611d8e28f430a8a4b25d2490a51ec437253d160e7b38bea8967018c79b42898966160c42c807b0f220a2440482991eaa1d543e28615045e1f842138a3c9ecf30542f88bfa8967160c144885900f61e444f2807b0c2a109c2594f558a6220746504cc78afe15ec6ee45838b06216403d885b195b3bcc29892d30cbd160e1448583195a109c212800c995b01ec656878b0f32160c42c8a3d80f6217c51e800d05263d9c0134cad8512216403d8615084e28f642f92cc8b070a2403d8a3d084e160c30a4a3d947a160e03d87970f1621641448cad02a2054c1da858323da4b4c6394cad80f61e5c3c58859051219a4331854f0a664b4c359915f03022b0403e858393be160a51ec859051201ec30a84b382a212ca30ac26b0136326c3aa44b380f6217c33186691e72153c29986b3006e0ffe0c090cb15810a26144885918ee01ec3c883ff10261d4c26b8a3c87ff01ec3c883ff101214121ffc85900f61e441ff4037806e00e43ac43ff98ee292c404893f1386052c66e428980f60a2442c8c7707fe12cc04284db0bca17b431480f9070a0d1c42d888f0476384c8148752896721641ff885b18ee01ec66392d30cbe47b43dd8a6713bd0ffe03d885918ee0ffc25986151ea93186444846e8f7f135c6304615903a299c7db84d7138512ce1ff807b0512216463b8a2909664b4c52580270f2e1efa259c8590f16292c3f591dc87ff01ec656866302a20a2442c8c8900f647b493683e51dda00dc01c89c300fe1d64259878b0b050a2603d885b0c2a0a241ff92d31de601ec30a83ff10b60a249698cc798ee28a401384ad801e00344ef43ff80f618541ff82899912197c331828909b612b42bf8b131bba277a144c85f10b2198c0a581510cbe32248f6852b13be490c14482928c2b185442d807b198e3d5677983ff25a5331e30a8cad00f512b60438085095a197a657cbed17b62dfc5b18b45004a3082656cc89103a47b451eca670101185642d807b10b228f43cb861525a6292a51ec85910b628f430ac8590c29292e63b8a29004e003c155c00d00720aaa51ed2d318ee216c03d8a29004e1efe00785828c2b31dc42d807b145247b42c18797055600e4300ca67103e0032155c2ab1ef9160e51184dd1efa207c006927f251e43b46b590572256005a282c7550472078c845923a87ff1a6c927889f0d3a1abc148914084d71d646e8875283a3207452441138afe15ec3a940978eaa160c3ac407b82e601ec369811307fe32bc819407b82e601ec95a86cf022501ee0b986090d9e188479f85e7147a01ec47a80971afa39042128fbc812f1b3c2f38a3d0c0212fc3478aed24a607441db8423084a09ac28281cd0aea1c8a03dc1730c121b3c31085e710b6025c30a87a900f5185630481730c421b3c04b8d7d0bce28f4720861510b6217c42c8a4b23aa4b846888cc7158a018497487be94971b3c6564a3d82a20694002461590be216430a8a3d01ee3d545258a9d255a0eda04bc1730c121b3c79f84bf0cd20544310860115da074434985e7012e05cc30486cf1e7e12fc33481510c42180457692e319362a92971c8590d9e217c6564fbda5c247726f0cdc91bc13a6e2f98e9a9bc339046f04ce191e21eac6704dc9871220a23dfc7bf219532b6970800518ee052c9218cad25d20a246e48fbca5c30194347926c812f025c49f87c6a5bb23d431a92c315264afa96bc76d1bd1286650c8dfaa55b2a7496e8288a53f1b54514471591e21eac38a8ce1009149065f58c1f17b22df45b080251685484663e903920ae4a3c93f8025207d475e18c82b3057a0eda835c2c304251cee3f0873aa0a30e6c0e6929e9f630a4453c87c89bc3))) (q (q (ReplayFast.packedGroup 6 0x14f438046458f363fc227ecd630bae0c4c24cc07f1efa08e41d7c4fd0ea90c4e266848882bb031c31885d681ff03fc0ae880b18e2473a07fc86710ba00ec638815d1c8630c4405905d175a03fc0798c1d075e0214822886b0cd61a6491b869516f6325449f85ad149a2134428899911ca0c4c5e183d19f262d7a1d7c85d007631c40ae8e431862202c82e8bad01fe03cc1d7866b0d3248dc34a893f07a214c443587c716f609fc7ab921b080e31221e8c8b118b90ebe42e803b18e205747218c31101641745d680ff01e631bc3318c5d026221ac68988d323b62dea0aecc7102ba1a3463783af10ba03fc7108874875f0574638905d24ba1a3463785af10ba00ec4318c3119b604c48f68bad18ba208c9508b95075e4a6c3e68a7904ce44845e143af90ba00ec0ae868d18de31c443192a1172a30c466d8131185641745d68c1d0f9e232c13388e7178505764338645030e217401d8bd71856304c2ca80ff184a1dac82e8bad16362b5c5468c71183a446c33592370d2e0a7461887cf231235cc45089170932291c52887f90ffa1ffc4908a111ebe316c2fc898712561c2481783d102ba0eba88dc0ff10ba00ec6128645010a31c4710928a8c8b19146378821252e48da322c0ff10ba00ec62e864510e942d648d843111a5417601d885d20f23de44319047a5b23172822d1ed0cbe198c2958145127e36fa81ad03511a53d7e77488cb08662402710d1ed0cc6137c0cf8cbc8c8b31c4411885d0c8a3ba248dc863123535463e382b310a1344e7a387c5208a0b6c4284c7190ba1b8c07f887487b30f3c8f783d8946f18bc85a48b186124772456c471146e11d2106c43f041903fe43380ff239a22b4472911b11c61b8c7218ef718e2113440d885d1a2619ac34c92370d2a24fc2d687c51ff2457c15989df12e22144435844103361e541d09047116200ec60e8c3116be2eb482e8b7a9a27446c77b844d1036197c331926d0a560684421929b12e122b643380ff0dc63bdc638844d1a2626bc3468d5119b6185c0d288ac98e3206c3718601244232344b840ff81fe1a343698cdb18de47b477b81a109ba026c90b40ff90ce206c8fa80ff1dee232c22689af2236137490b875301360ba43ca8843034211043e290a5051e08fa4d7c9af13f3206c4658ef710ba48dc34b9297248624042198970935f3bdc40d8c6f0cc627e40d0897081ff206c8fa885d0dce1ba48f98a5d135e487c5868c7701fe31c263bc81b18ee14cc26e921701360b8c78388430f8931de48c8f5105ca3c1a4d7c6e70dd226bc40d8a5d23e647d442e8e2109ba218c009853318ee199c0318f5e9c43388413547818f022f426b9cbd7185630746b98c30a4db197c089926ca5271ddc60e526d8cc6068430a5243904e459c918c8cb086224024fcc85d104e459c322c8cb0862218c48040ff8096004c4fc87530eaa358c3338483047a175c0aa80ff10d60e8432281710249487e4728f52a4232ecc5c28ab1169d47d640d907923e6488477b843d12e147ce37386e912e1387e0e18e1ea3bb16b442851af846613a2638c6e70dd231c28cdc2330ead13ee41284faa2830d5c2fd512b90223262857c43f24ad422e1b28b26a0531b9c374800e9f7b0f5c5364dcf87ae092c1a98dce9f6f255c6854f798dce20849104f3fa09a303a79ec7cf171d3ce63bc91889e2346bc6e8921e9b071b9c6924d6b885e0e141a447bf8f221efa656c07b206632b26acc81f1fe134f640e929298e313741354c61846a0e246258eca93f3044c243826a9233207c3e544bb80f6074c25d86e9087a3bda3dfc8112475141647084291e0d12ee0e9807b09761b8c37385050f2e26bc48c87be935f005400684dd104e3de23dfc1d3097601ec3739079001e026401c92168a0b074c25d86e700f614143df8919a0f2002a282c00d1232209c28247bf83a612ec373807b20f2003c01b4555904e01fc26687528977074c03d860113f215544d7807b0f1612ec4fc807b03a618043df8b25903625c23dfc1d300f6209404087bf1ce2384a4fcc07b03a618040a98c708c0310ec8b345558aaa00347aa807a8aab074c03d80370aaa18548b3800e8aab209426b87528977074c1a0d22700f507965458b8e83a7079425d807b03ca0d043c8903303a60a266c1800c83a70a2403d83410f2223cc0f2903304d61804379885b09a6074c26c861510be3edc69e85548c0340cc300800d13f1180640a830f1aea3c4438891f2868307941a084bb8dca0a248628ec68767156425d4341851221640f2807b068218043c58d59076626be7aa800c876701ec0f2828910b20d04300878b1ab21e5c3af83b321da25c493f8d6b001e002c94787f90cfe26bc00b8595122d0ece42c878b1ab21e6484f857d0b0a3bcc94b823f0f963cf464b8423070a0ecc6304601a066185413586f309b217748cd8a3b10b63ef21a0c07b10be216436786d10c021e643c587971ab2012c04c8e4124220d0482846018da2185413586010da23cfa144c1e500f60a243c89033164a360c814800c964b01ec0f282890f2240cc42c885f10123584149836302962c9436a8f38964b1854592923a9a7b0b0469e50338b0216143a9428990b20a227b3cc2f18421ddc5ed428980f607941448f6710b63ef4814c1510352396a7decd5900193d9e03d885f051207947b3875f0f32) (ReplayFast.packedGroup 6 0x2c6c6098bf917d230ac618867f061a0cec82d84bd0456293452889ed13ee28442e085db0e021c0c04f818b020616344a6422b975a38cc45081b18f9e49120aac8db223903fe37188750dc6208c37486e701fe146c1b7823d18ee1d5207fc6e301fe24040aa40ff904600ec61580ff0ebe35641608b5f0f8a1fa47a440ff814e00ec5f486e317f230ac83c8bad1786304c58d8a8d10461b9c35a830d1b5a08f43ae8ebb0eaa08ac60e81b116be1ee418084e310ca2dec65983c321423e4c0fb899b132e321467d89b91642096c5508041210a03fa0d8c23d10461d7425e8755087e41e45d680a717d21b8c5fc8c1318721b9c35a810f06121e6c5bd89d313a2275c31e8bd709ba0f0c4cb89f5141e16542998d990bb61c1c6b18b4101ba06b40d8430d8dc6146a184cd59046613a43cd8c1d1c8a2f5a115c7e9212e36c426e417b88de11d4929926f058a05ec20141d5904e36042aa41858cfe40c20aecba50be22e820a7c37f146103fe4138e030c8a2d7a07dc79b233503ce76a8be681831f0460740a781fe029c06086d311c63672060c0a7101603fc42e84af03aa1a6491b893f0182239407940c183aa48dc053880b0d3224fc7fc91bb018203fc8c680fb030a01f46df80cb015a069446940fb83aa48dc053880b0d3224fc7fc91bb0cd603ec060885d01fe12bc431814f030a01f401d88d3080e066c2208e6109ee18c4063815c830b217407f80a7095e030407d81d5101648dc34c893f04563fe48dd8c5d0016277c0c2422b8b4214c46a8414f814e202c431885d1ef24b640a741d598de217407d80c1014e202c8228c5d138e47b40068e41007232f40c2c8731465053e91d903481f70304053880b253a217407f84af20fa033e04180870c2a3bda060c85d0182033c06940f3862a213a067c0a711ca4472060c86b014e033c06092370cae3e3a067c85d01a503060538863130e0ff407f885d095e463440580c11b5a053c07980cf119a101c1728f730f96256432e8185035a00ec5d68c3117860b5c4dc83f481e7029c40580ff231a217425780c1029e36b4431898707fa03ec25384b10dd207541d1850b01e601fc8e387cd09323abc186822b0a0609ea0a7c93f00ce0c2442740c1814e218c4c383fd01fe03ec25386e90dce463440585d5029e03040ea850b030a01fc32e925f0f95030605380ff01f6173443189870962217437386e3095e202c01d8b7b175a30746188bc309fa030443a44fd8f9a211c8fc8a4d13323e4c5af8d590b9503ee42e80a701f648dc32b8f8f01a505566d6851a81f7217406980a701fe463407d814f927e3e7207dc6e909fa075405380ff10c6261c1fe86e310ba142c07d814f02aa41f2285c1492091126601d849889fb029c07f86310bae033c49f8ef1213113de6098b7b175a30c45e18b41192a47bc83444c9846a1322257c793240d12665bd8bad183a2f0c6128c8316bd0dbe11e8d5e82ab10fc0aa415d8252165c02283a082ab18b47e6414f9abe1e4c11c855481fb2bac8058ae681530c3462340a7814e1b4c346865f0a56217407f886710c6336c637862b01fa05243d080a9029e175c67b886b0916208c25788d30f9a13f427b40fd814e1b4c66d886710c61a3463780fd10ba30ec0d0819f1dee339443a40fd8106208c07e8154814f21ac053885d02ba0dbc2e8849918de348433144af9f5a3bc4852436f82ba03fc05384af0962217437186e70dd216c400590791046218c2e685d5158a1974056850b0b9e039c1b787b3257d173e24584b110c63b0427045cb808a440a285c4fd01821fdc15f82b905de08f428d45078efa2d72060c0c105821f1227ec09b0c2a42cc3ae415d81fe029c25384b1091621740ae84fd0a16218c24c850725b200ec2704507801a141a285cf79116113866158c1d18621f3c27044fd81fe12bc25384b113f23bdc40d8c6f22b618548598f7c89ef00ec270cc2b16f62eb460e8c31184a3a446fd415d90ba1b8c07f80a7094e21d4079c6e90dce206c7be91f3138613dc6c040a7814e05744fc86970d2a48dc07f84fd0b96174c2e7801314ba03cc48d88210b62002c285900f09c1246e42e891b11a64a5c219800a8b9f2174053815d13f2172c27e86970d2a03fc2e788b1135e335450385e72556003252ecf7925b2002a4d7c85d014e05744fc8874916302142988e5e8b9f03fc7bc8e5d25b222c227ec69710ba208c273d23111a50576435815c82ab020c83c815482bb03fc053866302ba414c2eb861910ba26bc43a415d81fe198c431865f1c3a14ac8f68c6f0c6205742eb91ad019e397472989af0bce03cc270850a8933208c85a40a790ba029c069882314b90ebe4ac8c4316f50dbe1188dad09ce240207ec06300c22b143fb853319a5034e01d8ea6814f1b8c053885d10e903261b78fd51651029e43580ff103647cc638898710c61ba437386e310ba219c27e8add0cba14ac07e85d7015e034c06480a700ce3bc43e683af00762dec5d68c31172a45045a043af887e356a069c0d31386018464b8e2e81fb173c24c80ad01fa416c11e83ae95bb358c3e585d705c60b043cd8adc98e314cc18944fd8c6205742eb84fd019e14cc29589c300ce497c71782c31d41261e43186e90dce217483c8e5d1d4e40a404c800b0072485c73248b1801e46b22a1cc2d16f20f345d5453d8a86)) (q (ReplayFast.packedGroup 6 0x13a48af875f0f3630740ae87cd096d16c601d9079208d160e3f38f01109d099602a86d304c9090e8fc87cd048515e6298882100aa1b4c6508d110cd246ec91644e7801e28d2240c0550da645ec26f848101ee12b226fcef7087e139a240c0550da6346465e861f0e2647b426f444d8b1239aa1d4cb2d0ade2d9a186c0550da60c32051c439119d02763ea91a480ab028c42d80a300aa029c03d881b1196238477b912b075212ec04e84e1223e398422686630bce120444a8754889b029c05184bb013a015403d8ef71036232c47083a92256138488f844d0f2e1d54331848189024b4c84644e189ce14c4779928d1a79113605380a300aa01ec40d88cb09763bdc22684e109ba22243a944fb878e159c8f788a689c3029c25d807b1b06238427d44af890e13721dacbeb17ce2f8c0798bc90eee245a1d4c0a7014601ec02a8d9e814712bc02a80a3013a00ec1da84e118ba0ea465e81a501ee3bdc83e44e1814e20842988cf918de22c40a486b3251a1f0a1d4c3a90076304c0538be9014630c433f83b5175a12bc04e805518ba160c07b84410a0634d45bd83cd09c215e45a080bb1db60d441a444e18076304c0538be9014630c433f83b50b06027462e84af01ee015422085031a6a325452689ed12ae2dec774880b1856351c1d48c2516362b5c60e84e12546342a2c1c3a920f9126605d8eda875300ec60980a717d2028c618867f076a2eb425780551dee206c8e684db09a6101c9528bd7178624043018cff078e293452389ed12420eac13f87c50fc2379c60e40a380760ed45d680a717d2304c2578055113a390c61580a3243620842988d0119f231bc43284072246464c09888b316f62f0c25e84cf0f8e0f0c9238bd704fe0ea472240a3876a00ec60984af013a015462e849909ce21842208ee90ff203dc65e84bd184a399c5e18e43175a029c5f48c1d187e160c2a98b4110ca028c1a48b7b042e0d441e180bb143e1d222c1c0f7197a12f46128c13014e2fa46a38e4318562f5c71085950cd639fa24cd07d18ba390c61580a717d23bdc0d2915b0a1632f42f3866b0e4e12f426985ef02ba2f5c7398e4484d309a405143b58076027402a8499076a16c482343b5893200ec257809d014e411c410853119f2486c96a8ca10296054c1da85831425126601d809d00aa12622d8c8210a023a7a2cbc7890ea5160e49f8c728af34b6405380ed0aa632f4710866109bd15563068b330c0a2ce22a9c0ed232108ae1158baa895b002c25644af80aa12bc01d8c13258a3bdc40d88cb0aa614c477992970a0e1f2c61589090eba12f42688bd70aaa20c428d45558a621f2c13f8407175a029c5f491230a1621944598bc31c8a2dec3c189d3078604c4743455380aa4b1404e84e70a35142e44e92468a0f14c464e92971ea224243aa43cf879e449c869450391a6395446744fd83c608fa27bcbe1176a2db48348b3289cf3bdc40d844112e112662738c5d087a396424c44e79042139c46544af80aa0274257887489cf14c46368e9711660a443e344af9dee206c21e88cb12e214c47aa92970aa5129e8ca8578893310f446941c1989a08d41fe81c119450ff611a84e887df0254279437f86de30ac2838c1a86df3d248618b5e861307546158c1b0ef62f520eac1d525262f5a0aecbd70936307207fcbe118c6303204ec055014e03fc03d84bb22ce209c1728c991ce2232c04e80cf22be1f2c3c5889525a615443fb85e70cc60184729409d80aa020c05380ff00f6209c25d916705d2027404380cf226a485a07fc05501fe10c488940ff81fe01540ae843f01fe01540ae82ed09ce232c184907c82bb233c4698819120103fe02a917b01fe00ec5fc88231dd205743f4915e82bb01540ae803b182603fc5fc8c2b20fa307405388231dd20ba45f480cf242e457c3af84bd09a61f345eb849b19be39121afc4bd1c890c36676896b05ad0c26067884322bd0b5e1e3900884572e7c5d28ba71c8a2e720eac7750f01062e1af8c4482bb2064649414f9c3a0fba07fc7df0bb201548b3843f0a350276009875d090e397a02ac0a70dce1ba402a90290132002c0068039013a485c03d40d38f1609aa04fc80b2215027606980558dc6029c83c8823013e01ec07f92b31e0e238446a8155029e027402a8a2302ba160c3cb82c10f8a217c3e68c4114a6247c0c585f1176e2e245fb856716a5062e5dd818b18210276053807b01fe3c1c411823d11121d5202ac09f014e01ec0aa80ff1e0e235447092b320f21b8c1158ec5013a2edc7c08b8917ee2d4c1e38054813b08ac05386b50dc641e404f807b01fe4acc78388e1029e3b1438e8fb9078e029c03d815510460b240c5867f19fe29345288a5313da27dc508891f197e3e5c3608e150e021c0c24592110b1216348ff81bb0f2e12f40ea85db013a2204016894c83172e345ab84090316159a115c09f014e01ec07f8f0711aa1b8c66b414f813e029c03d815501fe3c1c46a88e12566208c83c8b9f17ce2ed45f58b51045608f40a7875516da1e2c1b28ad517c508ae053809f00f603fc78388e1176a4acc5f3815516a241e45cf88d517d60f1c4118b871ede2ac40c5c2d7137105563cc8d5881ff029c03d88230dd21b9c37182e905ca185490b87cb0f2e3a6204fc6e3258a029c07f81550dc630e4411907905921ad490f803b15ae) (ReplayFast.packedGroup 6 0x34520403380663c7c1ca87bf119112c63d58cd8872b059c713803390ba00ca069c61b147500ce006800f001629142db83950712390404c8cab207e12c463e80bb007200cc3068a3301a601ec27386050c4a1bc42f244e7801a003c0058a452072390404c8cab207e087c9478ccf09cd034e81c903f18fa0034007800b148a02ec10f80390132034c65489e1199e4a3a306c5b70c19181631a86048b6f1efc3a044b1801e0034005838b25110e56007800d00164a2210fcc3b10ba30ec2f7800d001e002c0198a45096228cc2fb8c7d043e217c2db42ab90f6059a10fc00d0016003c01980390bde30ec52284b1146617c487685f3251e181400b85f718fa0aac1a8839b07160e541ce883f1e3e40fc81c83010ec61e8c3cb89e114d607dc10f825312f61da650a89971c1d1d8e61d800d001e002c52284b1146600cc01c85ef0be64a3c42d8b008c0b1ea488244b1801e17bc005800d14750aae2f7800d001e002c01c80330ebe0aac535860518ba1d8c3b7876909611816302928f0bde0034007800b007200cc3af885b10ba2c02302c2ab14d61d94273c85b20ad0aae3af800f00160aaa258c4e720ae4a3c2888513096216ac522860521d9281e030829123f527e63f6906093e3187c68a49eb83061ac24efcbed0cfe30d24e8c71d0b7d21ce42a887303f903a607680e9051200d23f8cbb316d616d437b8b310fe2015446a8bcd17b242448878d311b350b8637482e1102a3aca4e4c5e3034e09aa4e3c6251387134c3cb89af8bca40cc13581a70bd11fc65ed8b6b176616d437b8b310fe2074c5e6866d0d76382a4c3c87b170925c61e0916a929b2f7c5ff8a8b1811093e808901d01da093a01bcc4d09b208d43c7809707fa45cc01b844722d248d20e7c71b0e4605f40e7491b91ea18d496148c380aa2e2c5dc8c051016479a459cb0700aa2c8a458c6bf0d6e2e6402a8b8a914f228462a8fea912b43cc8a648738b5a019418c484791022caa418c1bb1f7e1c0a40cd1ab0f851f7e2be862c8fab22045f847a190f22fc23c1cb8b11022fba3c0c87b17151df6404884e8ef70ef41db81a123a91c4e26e8111010e1c4a3bacff51ec239ea38ecbd90936307a389c81303f91bce59a8bf11bde2eda377cbc50cee2ed2374c2e11ae9034e2cb881301a5043636d86210bcd022e045810c8dcf17ec7cd8ad08dc743f46f683b88da72e3435d8b8a8d333d9461a469787863fec6e044ad8ee227b45f684e3019e12b434b8c170b7e19fc27046978da6138c0678c2106421a6434b8bc718521c543c88a93195d1b4e27180cf1842255c6178f670e5a1b063e784e0895b138c4ab86c110b23d9c2568c348d832fb43058b450c06305c27180cf18421a6434b8bc718521e4454944ad97da182c5a28603182e17bc27180cf184230bc4f587cf18523fac5b18799031212b234cc69907ae138234cc4e317da308422789570d3233845b181f71ade329234cc99925791a5e5f689ed12ae1d9465281f716c633845a280bb0c16170a230ce3508c23f12339c1f70ef21f3c87946618f2e1e8c6148c2103ee342a32ec9991b322fb20dbc673036d195e8a48be88cab38c46048c150cda2faa322cff7179e182c59c463d9cda0d2c1a486db0dae026a318c79918c118b60d385d28c5734b4626842d1935183643c81668bab236c21984708ba71bbc02a86f28ba301544df45cf8076304a2e6cecb046a312a2e5c321127916c618c82db05be0eda2bcc9ef198a275c50584f3012a1c2208ac0e9022912b66108c2f1816216461a867722b22ff40aa820714960f662f380ed09590626274889b17da192403d81d310b62ec442c893d1842318461a8b99079a15e447a88f1178e3fd4617835307b231a43e785fb149a291c5298267016a02f44cc8921123e082c0c487368af313a403d893d03a62ec442c8c35079a31845cc885b1842226c5f68c170cfe38cc52689ed133215bc5a28579000e30bc3e785b117fa183c53f8155195a033c0578f0d02cd16c6274889b00f6074c5d88859127a216c6108c61173215e40038c2f186a0f345f68c170cfe38cc52689990ade2d144ea85b10b9603b40aa8e408b9740442f4835f17b516c642c8cac8af330d41e68bed182e19fc7198a4d133215bc5a28a53123e2f1c47f835314da37045868655015e06b46ab812901da059a274c39d07320e241c984e903a63cbc1c4839909d2074c5e3839316fe2e645f6839d168a2ec41e18d9911022ff44ce891d00f602ec367909b17b6182c2e1885b019d13a61c98b7f17da0e245cc839d168a02ec1cc8bc71816216461a83d70cee29b2270c8591869137e01d8bac896f0f5c18091d908a512061b383d70cee27c21a0cbad0bf62dea186c8c3118a06aa132c055137e090e42e807a819f2fb493d8c20814f05745f44055814e01541a080550da6033c41085310af2232c13288750076033c2bc8bad00aa20844e48c310da6021c46588e71786090c529891f11a6021422188e31856101c27083fd16be3eec4348b7a819f00ec06780550da637fc46588cf104631742208f82819f015436980cf09be120443a40cfa0fa033c02a88d90b62239c3698ef7223e398428d8a731a31033e01d8b9520fa00ec02a88d90b622eb44738bc31862238c61580a70812208c18689b90ace2d7c36988d30106026c1e38be9019e)))) (q (q (ReplayFast.packedGroup 6 0x19473a4a6594ca2cac5b28367170522c65c688b117113abe31480ed2289385670a8d229d57001c38a863e9c7b21ec71e8b8e9d4f13643a94ea5887a003a750c1f70c0644ba0f2c87b170a2e4c0f28b969d3f30bc61a8bdb1842180c73148a78f0a126c4534e9d8db2232a74ccc690ce62932453c7cf114d3a5e7018b509d2338c48fb4e8796ae00946064e7f973e2cb45ce8b4b004a2e9a73dcff71fb616fc2738b3a990302140e386db24312da60cd9218968f26e483649e793ce19e4640895096532d1c597908b16512d1e5a3836b06ce2d325a3cb6906e22d1a732cb3d10ee2d1272fc6eb1dc938e671c916a9cbb2ed45dd8fdb165d2df65e28b43172e2df460a8beb254e2eba69fc8211046003a146cb3718062f7c5e68b7117160a345aa4d059a0a2fb2578cd3f01a529965328af116d12dde59e8c03181e443c5bb4e5997462e7c596910f16cd06165e28bb5030a2eea58ac2e520b612bc48c453d9e0e206c6ff81a90ba614f458a85811bb918363068b269cab3ad400748c991922f1a729c8771831390e43e8c029c7b2d945a48b87165600945c24a6b94d62dba71ac1f7002d389e5978b69004a2ed2710cbb9081e2e8a056c0ad00f90ea65c083a9173d03c65978b4d004a2eca01ac0f10069387617582dd109d3856312879709a641bc707c585046538164708a2a9bfb4864031817d228537be0e688f708ed11a642884691099328e2ae8de31945360e6c188cc80f30c3c03c4dc39ad23dd46e14ded994a2e72273c4e71665370e36e800e9b7f34046d68eab001d36c65b78f9f0d7e01545bf4d9f90fe300a443c1a90ba5146618c88508923124444344f589ea146236fc6dd0dbd36763c291629b0716142e9431b88e211dc16f831a8dbf1b7c0074d758b02069c007480f96421822406c80d101e003a194c365065135ce85c88a089e302142784493920e124c495457f8f8a15fc3e44d53903a3cc26a8c7c50f96154429a4d479196233475881a9001d34f61eb916c9a430e046974d15886a470a689c3010ef2094a688c085010e1122682c66d181533e642e8bec99ef1894763494d980a25346004cdf90ee300a5e9cc2317a63a7460c4cdb90ee2f4a66ccbd51d5a306a66ac3bd076e06842254cd390fa303a309ca15198a184a667c43d0876003a660cd27119e495c376800e997b208c4aa4cad9042003a069c59501a532ae2df885b01fd32a65088fdc99470ee4871817700cd32261f483b6963347b4644807c8dc73c0c37140f397da2f845ef80f31631326e8bc918295830a641de43638a021f8439d82930f861f1400783632596322474b81811581325e33890b91df131de2198431001d07fe72480831e2100ce0ff80331e6531c6007823924be207c17749af89b217d62f286d7046717a44e485e481f315542fa8c710bde17a42f281a70d9e1b5c119800f01f2207c82d45558aaa354a119c0a5135e1e6c2fa85ef18e217a407a85e5034e31dc119801118fa434412f87c498fb003c11f909e935f17bc63889af0be931de3c9826a8a1b1e3413542338bea17bc63885e90bca069c0528233008e09ac3c6850d0ab63baa286c013034e12e4432850d0aee097c8544a818586083a135d03304d508ce00885f50bde31c42f485e5034e097c3a9875d0f3608cc5408f4c98e721e459a4a019036280490b4c718bea134c052c0a516822fa43058bd6988f15448d58c4698df21e45f74c6d9a621712631c81d103e003a628c427001d09d62f685e709a6191a040c1a91d4901fe3ca831704e901f603e808100fe003a623c7bb0ea53116067860e9887202403187e510a2152c5314c3b8fca16a44264b25a4a6109c2394b21846a1e544d24b0183ee0d5470c8cc123692b761cd862911352ac631480ef0bd23f4c2f34aa18b6a227460b89df0c1e27b486741118f221f3495c88091ac21f0c4268487022129fe5f48677180d205640a8813001d190e390871f0b56190a53dca810bd929ce67c85310dc2197c0bb881d1de62a9493886af255d29b62688f7094d72cd45a98bcb17ba00945f94a5d8f2a08fa522cb3b0ef22c9a520cc010ef22d5251dcc1f0ef22d8251acc0517ee2de459f8c11185a17f435b81bb0ce238f207dc6eb0dda134c07d800e94670acc18d4a1f86fa3f12509c8e30db22342507cbc700aa2ee2264c43f088213240074a0192121f2a4f0c969148d26ae0228e6d01de38140ce8dfc934f0ff401b8235189a326c0d2834a92ab1bb4375800e919321e45db483f8b2a19c448b47a39a0a003a1c7c38f0edf23d444d4763919a30ca3adcd990ade2e0a306c60b0936370a2dbc441001d12d619083c3065612d49318ecc8adb2ee484e8b548a7b29ec4668585119d13c6043844a89cf126c59841198b2a04621cacbdf20062fba16cc0450ad90aae470911d1a023ddc005421f8f9e3be2069c1bb0c221c2204cc53d0b7d00e615f831c80670acc13b40178cda3f92007cc3b0017003c535800b0eb5003e592816718a2002e006800b001e00e404c80171e3e00cc90b82aa8067280400bc00d001e002c94483950c5231f4006800f0016034c5228e41013232ac81f80bb0c4243b401980170c4a4a3c2ca821f1356269c1c28389107e40e40dd8301007a1e146b6895512a63a044eb89bb141a37548b184f11542423c38391fd055e0b641ea90dc872b) (q (ReplayFast.packedGroup 6 0x2be47758349112622342f386ed24453bae02a8ba301de03dc72c89c513da4b1c526821f17551bc642e838b0eb218a40778fc500f617a4736858103521bc2774c0f70bda111c26c8ed29dbf1e3c3158da89dab078c3e24ec1893644324d5c3870c4e26aa197c0b5065d3aee46c8eb58f4636b436f88ce9d672ebc42c84de9c831cbc39681f1092506560c981951559259e12489670e6d373630f85f49b4f188c7364d9591aa2332045c08b0b812a5660a859518591ede54a87b6900b1d6440249e78172279a25ac44f0969141e4048506896f0d9425b469786a61a5a500c81b140134f61b38d3c831301540c44d7f9036292269bc7612455054e02a91328197206c3e1407d819601f20a3c14700f905060a0807c829b053403e40f581ea01f2061c0c300f9031e063807c818b031403e40d982a601f2009c01301b1055e0098156802300440ab4d1d8882026a66ccb33166e45ac5a14ccb96aa19dc5a84b778dde2ee22f5c4cf0c4e17aa58cc66d20792bb604380830ba645ea574c8e71b5a370a4efc88513bd2b064428b3e84cb2cc459c82651fbd29e65bb8be48c8b3fdc3228be088673e2c2f2400b91c2447446588cf104210cc0054a35835a116a4efca3517811e8e6d684410f451fa646f88cf119a208c36f43ff97d62f7c5cf8b33176a49845f0426596721aec59b405793be305a006c86704ca1fa400683ff0fda1fac3e6803b00ae216c6188bad18262dec5f48b41079a3a5433f80bb1b462b445e18bf906d60d5c5af8b951dbe18ac01b441b8cfe3f6a02bc03b04ca0154006841b00ae305c609887b10f22e343ac8bf08837216c02a8993202a2c4202bc057007601543f487e107fe1f3442d8c31185630cc5d68b7b17d22d7c5eb867f0f0a180c2ca8917117241d202bc03b04ca01543f487bb083630d461882dd00ad106e02a841b10b630ca20dc00d0836304c16e87a08837015420d8be905ba3ca220dc7cd0fd20ffc00687e1239229445088a471242293c7408a4d13da1fac3f68edf048e04043a2864914f2056c42d8c2b15ae2c6c5d6841b17ae011443d8b95070e16746ac81d11afe39224aecd5903a1106e33f86030b2a385c81087090d8a1b0c4ae8803083620e4165873692bb316c648895d081e04fc54347bb927a2dea3a6cf45153201f211cc0550c1105260a4807c801b216c2e8874d158214c43dd8ae9001a08e439a875495d32b043f691a89583015442d87ed15da405c4c9474d80aa216c3f68aed0e9a01f47a591ec8e9b1fb45768a790292198c42d8ac087ff0ffc43384ba87ff0ffc3a68ac180aa3d2a3a6c7e100aa0ffc35a886914f2052c3f587cd0e9a219c01d8c2b18262dec5f4921d0cfe29445088e1717ae2b048758bc31d2a2d044c99015137d2b0602a8b108e9b1fa456643ff94f2052c1ff8ac10306198a1ffca79029633743f687e916321d3403e8de307fd1d3658c85310cd205dc0a980671a3a01f20e8c1d1001d0afe2ae847108de05f415f80668dff176437b86b70e9a1bfa500caa514012216075874101cd2016077838b00962ba442f88848c7b03bc31e474d80aa30121f0c39b11c210bc1a388cf119a3d0c2c28dd0829f0d6c1f0407180de01c440240eb81ce053c91380ea89df18e41cd8a93039a1e5c3cc8f531eea012c6e1916081d703ac3a68bc109de10bc783474d98221d342774c7b8c76308e3cb889a8e9b0154602867110ba2f9c3a6863b10b6336442f89ed237a2de23a6c0eb10ba2f9c1c58055180a19c442f885b11362de43cb8d9b1a623362075c055180a31ec47088d511be2f046168c110ce2308c277838b1a1e10e4075885b0e9a08d41a4875f1836234c5ae885f0c5a2de42be8d9b1b4e35da277cc7b12d903ae6878439047a0d2407587191c8213bc3a94c239846015460288d5185a23845e088df182219c45d58ccb1b3629344cc8c7b1f262d74318896c9997217c5bc43e183ee0f8263dc85901ce473442f8b79185a271c0738055180a238446f8bc1182219c46cd8a4d13da216c42e8cd917cd308e42d8c1a94e734dc19543e187c2366a073c03b185630bc43b887910f6308c5fb8b9301ce1d661c586291cda313c3ac82a79e8a0a9a3acc629189e136c73681a90b910f160ac842d0eb209ac1a283c481cf00ec615885f18f600ec6158c2f01ce2de45398be710f62e4c43b8c230c62393a63dc03b10b630aa539c03b10ba30aa153c2a70bc6111a2a1c1a90c29039e0738543185d039e01d8c2b01ce1d0252bc6710f930f5c6cd8d331569039e073803b18561e5c3188e1512d9039e01d8c2b0f2e01546028b5d10b2216c42e893d1c2a30b460d8be717ee25b433b89ad01ce2cfc6c68ccb21fd039e3cb838b0692039c07587191b99150e01d8c2b10ee21e461189c717ed1186336849b0efe36520e9cc2f08c2074c3cc8fe288c31bdc1ce85430f5e31ec777804508c238544bb454397ce30bc7f1885b0c6221640f242dd90b601ec7578a7302aa003a0e9c32117ce30bc37b8b3f01760b7442c8c2d206e1f240248a57180a01ec0e985431df6293476d899906ae27f45c98e7583ce436a52bc321221e27b45268efb10ee21ec611805b17251f266178e151fc50b765f38b3f17823a540a7c859185900e613e827914ae0b7418e803900ca1f248d5814e8cc31ebc6178fd70cc22d8a109d06b0426) (ReplayFast.packedGroup 6 0x1b7c6684e9b842e485a73fcc051582443c5bc4e7990ee3a645ad4e2d986a2f1c6108e2d185d39d66b1887b1e79396661a8c21019e302c72bc677231138b674c8b629c4f1e8c4bb4b698ffe404a564c08516d1237e1e083cd076e08a23d1cac911be1e8c7134cb185da32c2713d2270b21383e3e791f89bfb232c93386de9bdb389c5d94dcd80762dea6e1cd63045222dc03b8fa51f521f3c1248879149a454c5a94db78f3234b26b1c8b701cd334675288ce89cb1b5c2724c658db636da625d17d1149308e03185a90ab243c25d7c91b0e292eae0d68704975323dc18b85ab1cf128de3518a36974f238c7588ba38dbe232a5d0c5810af6197a5cfcddd1d4e03d45cf47578f2a08d43ab4b9f8eae08f453d4b9d83021aca5cdc6e50dc2003a3dfc79111ba42bc408912b19e6213422085770f7d2e061c38cd096cf17a42f280ed04d503a626c84db01d12d2e215842d001d28ae47b926f08e211bc0e5831500cd055e4728811145502ae055819f002102ae055819f02ad2cb630b8892831f1ff44169175031d2c06625834694df188c53744df8452137a57ec8e51016233446587c30afa31da57cc80915b326942c18908955f1e5418b915710a223dc5424a6f870618f2530c3d722d527ce63b8955119d1e7669184d31c1e319220dc4d31b9908ae2d588f70dd22054524422995f208ac1148797083629ba1d4c0bb1d2108a642d8b9d07522eac42e8b9f04522e9c24d877710b21e724e2d1cd1e0e10bc29e476f870a1dba443c57d110d08ae1158af90f2e2e743cc8b4b0f162e9c1d48bab10ba2e7c114885f16ce229c759479da3122eba115cec315f2271c42d8ba704562cb41d4885d173e08a45ce885f16ce02ec71f89ed149a21643ce8bae845724f46b1833b07522eac44e885b174e395c4e28b9b1d322d2c7628b9b174e0c8457c89c704562e949138ba8938b0ea442d8ba7175621745cf8af915262e9476189c715162e721d4c85b0752217c5b343a993e62be43c883a9165a27145d38b9b10b22ebc42e8b9f04522bcc55783d706a6053c6cd8fbd14e62d2c526923f19c227b45d28cbf14c229be70a8ba0938b2be45c0875918450ea64f98b9b075221645d78af90f2208a44e2885f11e22d9c44d8ad917020e245378e2c95b321745cf89f31736217c5b380bb10b22ebc1148fbc93e70ea457c879110ba2e7c114885f11e6001c5b3889b10b62d2c537839b070a2e9c5968b810a5a2c044ce8b9d123a271c87f8ba087530ea431289f287530ea431489f39742220420d43a990b22ebc42e8b9f04522be4596804915b2217c3108b67174243fc4f9899f10b639fc38a8b9b203e34f473a83a895b32cb45ce89c517362bf4526885d173e2be43c8885f16ce02ec4798859175e47243e68ad913de321442d8ba71012455c8da8b4a95b321745cf822915b12bf642e8b9f10be2d9c05d822913da2b6671f885b174d27165d28859175e21745cf885f1d2a2d9a3f4c217134913be6bb88a084532714114867f1d6508a642f8ba50b6a19ac57c8b6704521e443c587990f2e2eac5d38b4b00962b6473f87e90c7223d47b181cd073613bc096872515fa069c2bb86f495b32be411487970f162e9c3c88bab0f322e9433586211b8623d442c8baf0cee2e8c3678a4b0e3637f42d7854b15b1370e5a58b670fd32e6c74c8d6284532e9457c87e9174218845648859135e2ec45d78677174634647ae8af901ea03dc11d82289ac721645d747e990b22ebc33b8ba300aa1fa264cc4d30d9e1792611c41b17412ea643d8bb0900b18a440247e990f22ec23d1c7a30fd12be65d48741239508ae5ce8b67175e319c526803b175a27541eb86f70e4e1e645308bab0b2a1ddc76887f90ea612f442e822a94c32e7457c8a6117452be602a8bb116423d72530ca4d00762eb44f686711d5a271642e8b9e935b07341c184749127136c2f242ff8c061ddc24d87d305fe29845168dd48837106c5c0885910b6217449e8baf174e2e7c449805511be2e8c33b89ad15f24b1c36f88cf1932110440b89c495f32e6c5d78bab1d3245645a58b9d071218d476e49ad91be0e146e1842f24ce0bac1a3489390ba2e7c42c8baf127a216c20d8b81112619ac33b8ba300f618c457c89ad17360e1447a8afd1cfe18d46114afd91ea217403d86391ec631ec0e686d1009604bc39292871ac52be65c0885d173e21645d78677174601ec318866b083623c43c88af9071618e444d4af98f2223c449e885d10b6011c73f86050c6a16ac88084d10e361ba40ce89c49127176442e8b9f10b22ebc49e885b10be106c5c08893165a43fc4f68a4d1b361e745cd838500463aac73f489390b22ebc42e8b9f10b62e9c49e885f08362e041c5863911262e6c6cd8a4d12ae26b44788ce1113629bc3af87a91bd926b642c8baf10b62e9c49e8bab23963a645d486311695224e5d388f511262eac8e59159175231ec5ce489395261d7c5d392b919c22e74537849b1d351e7672b88a088372e04759803b175a227442e8ff3173e216c5d3893d174a1e745d0889317621bc443b8b2d1752106c31889f31696267c6c6479d90b62e9c49e887910fa2ec45d48055135a18c45d18b4b14ae2e6c470879d070a233486287190691224e02a893d10ba217c449842f15fa2e6c3758d9b149a27b48118e589127216c5d3885d10be))) (q (q (ReplayFast.packedGroup 6 0x310601d885d16352ec64408b02974721dc5914aa1a23a2e8a34bcced1c6616d44cb867f0cee2c2c583803b163601ec34b80af01762b8c5508b6390b62c3a550c639132e33b419080eb15ce2af47c9835106aa2bdc57791a121561dba075c79919c22a4c07587cf18811a5e2da807b00da01ac0348051011e013402783cd065a0cc45508ae310b624dc0fb8ae70f3218c45498aef0d2e2bda550c5b500f60dac7788ae70c622bba4c4c05515851ac603280610d61083e19c8869041d1cee42e8055154230bc5b18b9900b21cec6108bed00f612ec3cc8bb1031232bc5a28cf910b230d44c48c17151633dc5ed498997da016448d862110be033c5fe898916fd33e6657805500b201ec3cc818909762ec45f68aa1185e2d8c39d8c210cd61dd467c86910c6a188494c8c3499f32fb460b885f1d7d32be02a805916c60b747634aa180aa2d8c5cc80590e7619ac42c87ab186a21745f6885f097606245bf8bb1195e18e431d8629019e2a82657c05516fe216461a84bb17da2d1405d83570b49308e590824296c7217402a8059164b18c403d4b19a492346239dc0550e7528a6013800e8027036c00990fb06911cee42d87708a03140439d800f084e128c5144a3b8b1a1ae4380494780ae366a40cc6bd16311ede4b781fa8dcf03bc1a7823d0dce003a3bdc9b520360d22373c62318c913be3ec916f22ed0e3e31a838e80b3216c02c40d78ef6087a02ccb631842217c5bf80d700b22f1c42c8c3510ba015c3e440598dce2d8c610885f16fe035c02c92b910b221746178c3500ae1de43e784ee80b32d8c610885f16fe07dc06b8c17168a0dac42c885d186a01645f6477b9f6e29323b9cec504511c7e5f68c1710b2015c42d8e9e8dcf33e442d86e68ddf03bc4bb46e796c635bc2da80d710b2015c0678c21182e2f6c301885f226e2dfa330c4ad1499169611484b9879a3b6a06bc85d16c612e461788f10cc2169449e885b18421e4444d835101ae217c5f68859186a2f6c6578a93229e2f1a2d2cbed10b230d406b8c2900f6302c33b885f0dce16945ed8b630ee61edc5f646e790be198406b885b195e25dc1c5863c8cc3035c31c885f10b632ba25cc4b90b4b216c6104509815e3b6a25cc4e10f9e12e442e822901ae2f6c42f893d0e3e293412444b981ae2f6c5b18785113a1c9c42e8bed0976396215cc0ed021908ae0e38b2481af216c06b88f111d223d478f40d781ae081e42f8b7e81af216c06b87a9040e2164716420790b6308419080d70f5230bc115863510b230d433082b90f9e321442e8385149e01ec5f68c0b0cee22a41e083cd040e08a40e58d2f01561ce215cc22b1eb5035e1158c290c6a035c3b78f588457216c0c186350f2e216449e822b0ede38b2115c9c71d8d060e3cb86350c0a16ac95c885b147a011c11584cd0a2a3a2c6c3417f95260e6c0e6847508e2096415e8067030605fc39291a10a12012a090ce791ca5035e09080d70b4a162431a86050f46217442f885910b624f461182b90f3a12e47628f2f0dce039c43c8fa717f62fbc5a987790f9e3b4448b83d70ddd1b9e3fc88190ea50ae642c893d10b62174441807b1c8e399405d8e2d21ea0ae46168b611e16491c51d830110760ca451642b987ae0ae45ae8c1b180a07dc8b58d331a790ae61eb8e7918322d644a38c010ff61db48b58ecf1075048631a889b0f46048415c455d876e1dec66a82e90ea90ae63e680d70b3e169431a889b06a218143d1885d10be216442d893d073e1fdc15c82c50aba399472380bb1c4e1b9c53e4e27876e10dc21a800e8abb216c42c885f01ae167c30286350f461e7425c83b7086e185225ccdc31e5d035e31a80d71c4e157461180470971308e31a889b0f4604861c581210c6a308c44d4e278c6a226c3928f370a2a156c2ac40d781ae18d444d87a30ab249a40908e268ab318d425cc5150a26120c25c40d78c6a226c3d180d70a2a49a44bb87a30c6a04863ce8ec681af018c31a889b0ab2153406b871b21e204840e28f891e8e003a302c7a911e216ac30286e9101207f2302c7a911e218d444d860518470e2c71346058b5623c43d48635008e181428a8483184612e642d885d09711c7e38f8b7e920b2f6c38fc85b095911de31d879d0de225da18dc60b1209081e23b847106360b7c03280610d621c7c39282070352167c37a44c9899244ea7a5c0870106174c3004e719e7a4064524888d0882428c4694d959ce2150c6ca4f4997962fec5ee8e6317e53d164708f3d919a3f0c4654f338b0239c2798c75309b6179c46981a50c293cbe42d8f1f9c5a24f2482c0bb12093c4635a87049e1b105c0d783f4995319c445086bb19522942785d2b1184d3bc61e6856e9dd3216c59d4b9b949a29444f68a110b8203ca2eec89d0c42186c71880570cd63bc430d862102e6223c2ee881d103e2e6c007866303423ba22eec7551d4e1d4c11d85dd255229da780c79902aa355c5cd800f1012411277dc89d1c62015c0b986311de321ec8534eeb90121f126c2c79b1b0926b62178383039a26b423882bd24ee0d1a419c833107a0a941688f0a941f1adc35f8a0e800302fc00090069bdb0c8445b88c910f62e0c3188b4d0eb2271c42e8dec9dbb1e6c6964ec590ba12ea761c2c121262142286d0110c4e03b428685e49d67232c466843b12a93aae49e8dcc9d4b) (ReplayFast.packedGroup 6 0x2f6c60b8059184205b45458c2e82db0e6447983170f5612c442f827d03be084a0b1c93d178e24145268859128e30d209fc61f19310006121800103b61dc2039c48b0bad000601d81db05a630ac676824300022c444df80731826381c5f4867b16422d7a039c07303b60b4c6158243137e205458889930ba22e7c53b875480e7000467681db048605b412483cd114a151c4b58bc3081e0ab434b801f1a86058c489895f132e061c0398b4106ce43646cc813f17d2192443c8f8d17f2185c6328b1080e7000467681db048601cc6098e0717d221ec33d8b9516be264c5c089be80e704040c3800119da076c0b68249079a22942a3896b1786103c39b82ad0d2e007c6a181631262244c4b28a0513161bdc0df902f081e01cc16582d508ae26dc52a88c110f2192c366416d85a600ec0b68001003e1a5c67683cd049222941568547075a41cc00081db05a630ac0f3824312b50eb60ed82d3185625ac4cb83cd113a0c841d3815b0d0a058c78a8c13075a0d4447b81cd080e22b20b6c2d30486039c01d8ced03b605b400081e70486304c7038be90cf6256e5af807f962226fc1c0823500fd19ee0fb8ad882db00040ed8997079a00ec5a0816d03ee41dc60e841990ce2fa20b6c1db007619ec20c889d06420e9c5af895b11ee0e040b6495b83b624a233dc03b0ba3076c00082430ba239bc5af45d183ee3f3c60e441991ee168c01d81db010a000400f82d30d2e33b41e68249114a1f342a382ad0832301c33d87dd101a07dc429831716bd10663e68ef30ba10f3e09281290c6e012a0b6c317169611d44ad81c71752003c0248f2a8003265c1e68331003a0b4c34b8ced049222942a3816d00021c9c3ee803b132e0f344b58ced0546101c19583510486076c6198419172a0f3c5a08fc513250f3e1e78ced03b625ac1518243186610645ca8997079a0cac1b58b5f164226fa4a2c0f5015900066768249132e0f3419888a502da151c1e7801d0656090c0ed869712d6285401d8993162226fc60e8b2122fe43a45af8bd7122624c41b5877f128a262c6528000879f0b4c12180e685a70b4c67681db04921f3c01d8ad885a733b41e681db04862294335869712d6265c53f803b151a30cc6038be91c0e0f3c6098985132624a436792010cc62d0409882d313f929fe67683cd03b62294324803b14fd090e01d824285a70f341d68e4b05a640ba121cced079a090c0ed88a500aa29fc1248c2b0f9e2b664338c1c8e77239c88e873a92df239c40d8aa08e77239c5508f751959090e12188e3101637f474e873a92b711bc12c817a8f6f2f8c33b8c008e77076c28d466f90161f122b7c03b180d090e02a81db19da0f34452803b1f19076e42e816782ce01bc67683cd03b6302c8b58bec83f71eac274889a83b7059c676889d0f46076a0b3c85b00de265c67683cd00aa0164121879910ba06245f6816703f630820b3c05500b205543cc873b164220246b08b99174215bc0b38b4520c6411431d85330cdd07ee7548c2e81d740cc2a140bf919a35ac410862c80df217467680eb0f6e01bc70380d080df03ac0378ced1d5207ec4798ced01d63aa405f81fb913a40dc71940bf879a265c05f807b0f6e33b475481fb12870e9c12487cd0adb20242b647b780de02fc03d8ced074e09243e690c11d522f9c40488f30f2215b656c87c481d703ac86080eb00de02fc03d899719da0c843938ea917ce1e445498baf030b2ccc2b6836b16a103ae03788f5017e01ec4cb8ced079a03ac0c28ea903f62a4c44d862118e6265c07588f5079a07ec44d86350bde216c662832101763bc483b87b718c21c545c947b7a01a2d3a0fdc7910f322b0483b8b5c830b01bc05f807b132e03ac42d8ced079a06143c8879916b241dc1248fa51676480473a418591ea216c1e68a9311362cec31a8ef113fa41dc0248b8f03ce436c5ac40eb879a0d441cc839b065a15b405d8ee880df02fc03d806f132e33b466283cd113a0c841d38185176a07ec7548bc10f2223c43db889b06a20cb455e80bb169a03ac59747b78c6a188431c8bb3176e3b0459741fb90b62ef205fc06f19da227405f8b771c6502fe67680bf03f515b61e6832d194e0c8455e8fd91d9902fe67680bf0ada23d41e683a710b61edc7548d630f2220246b08af90f9630ec8d547b799da45ac5f1456d932e33b42b68a9310b61e446008ea9180915b65ef83cd166e3bc483b8b8b0c622d520fdc89d03b7195471940bf99da0f3443b8be522d6300a037c96b19da319c20787cd0e6e09fc03780bf0e4e076c775885d1dc5076e227899719da0f342da8e071b3245ac0ed8eeb00f5076e4cb8ced079a22742b68bff19c2336205fc06f105633b46cd896b081e350c0b18c670a8e0a8c34b8997017e32dc3ee40bf80de4304227899719da0f3470380bf03b6216c95d41db99c2034642d8c0c817f0d9442d8b5880df33b46cd896b081e350c0b18c670a8e1cdc151844f116e1a5c4cb83cd06421edc00e80a1126224b46dc896f1316250c4ad885d195e31a4037832b06ca0d9c05f80d11c0e21e40ed8ccb1cd22ca489f8b5283b7076c42d8fa683b7216c59d82dd180101be0ed806f03f532be5f38d99158101be6cd8163081e358c7dd902f136e01bc4018a55027e192c6c747b7865a0cc41b28367003e076c560893118d21eda34bc69715fe)) (q (ReplayFast.packedGroup 6 0x14464581df00762c6c42e80fd1616081c57b818900762c6c57f807b160e023c57d808d16c5023e57f803b1636062403d8b0701fa2c2c336820715ee023c0498859127a2c7c1eb8d9b02c629445918a111e223a0a07ec03b163601a4035804f00da0134028818901fa322a046c49b00d201ac027806d009a01440c48c8b0eca0234049866d0c0615e4756420780d201ac027806d009a01440c48c8b00762c6c0468ae70732081c59188b30f46216c4708b0b126e3bbc57d876510ba2bfc24d866d0c0639cc866420780d201ac027806d009a01441038189831200ec58d808d15ce18c4109418980762c6c0c48b2300762c6c0468ae70f320944152c8dd04ab204479e425180762c6c591808d15ce1e6440d825115f613246918bb115dd094601d8b1b16461e8c5858b1718822bfc5458b628487134c28641058d3e041210ac8e3174e3ac440b8ea48423051c0334163811e024c35d867121122292046c08d163601a4035804f00da0134028816310e2322a103c87719150236046818990b22c7a046c08d10be2baa07ec7a31745024605d860b1ad902360468b1716c601a4035804f00da0134028816319161db4048809303ee1f3c68590f710790236034806b009e01b4026805102c6322c123808d011e062457b885b127a217c42e893715fe01ec0fb8767160e19dc1038afb25722b8c1b580bb01fa022c4bd85ef132e46dc296838515dd081e034806b009e01b4026805102c6322c3b381f7048e138c24d8025194a44e40258ae31436180c1cd891d1616171405791a083bf21f45814189927a01a4035804f00da013402881631916091c190836507ae41544dd897d10b624dc3b380fc82c7058c42f8207163e0244036806b00d201440268093009e062458b8243126e1f3c3bc883d040e2c7c5758189162e013c028806900d601b40268243126e1de43e782a48313077c1038189048e20241088251042a2c3c3f0874310ce437c6b082c10f86314c0f1854d09ea46ac4288ec30a020c5414d421584a208445758207163e062412389a50582085c0f1823f042a0b4c57b83d704a90b4e1038b1f0312269410b821512f61a5c57984230e7200ec58d8ec5070a23cc69782cb9e4602aa12accfb137a0d9482a42518422077c5758189048e01b4035806900a20134027825504a224da12ac8090fc21d0c4338d6118a613d42348ec284a30adc0c489a5121206241038b1f0782269410b821512f633b401d8b1b1d8a2c1c8b5885d15fd08464048aeb040e2c7c0c4806d00d601a4028804d009e091449b821104a21fa410a425187820244047897b19f61a5c4de8af313421fbc20383e715ee0d942284211809e0144034806b00da01340c48245126e20245758207163e084410b821512f61a5c57983bd193a1f1449f814b188d08560fb8091011a094412a836506da0dac3bf8af716362b8c95c8afa842306244d241df95d6091c036806b00d20144026804f153a090c49b8211042a077c16182cb1dd62c5a165c207163e062404880930f9e1de43aa87f9106e0a9687c8a2e848b1f8477542438076216c58d421390f62bba103c03b10b22c6a0fdc8090fc61f143e1884f109a160c16d85730a960c6400788ab00ce22d40bb8c8715f10626027805100d201ac036804d031224dc0b1875f01220234049893d0f221e5c42c885d03ee2c5c57d8b1f15fe1f3c24d8feb1436287450a89d9130628b42768255106e12f46aa41898f16058e01d8b1a826747843814123871a37ba067c291077901663b88007819e016442e800712362f1c42c8c35040e0f5c31a813317da048c605916b149a19745a28045149e3a044ab8c2f0f5e13a442d8c210f9e058c61487611bf6342c24581e705b2463c13e4163800e033c31a885d00b2246c5e38859186a081c1eb8bed0246302c8b58a4d0cba2d143d7867702aa18c40e88b99038a3ef40578d70819f216c02c816310ba033c5f6800710b230d40c48c2f19c2217c0998b21168a2dfc38a862117320d5c5e38bfd07ae44220c4c85f16fe21745f68bdb186a30843e78189168a1ddc18d418980b2058c3cc885d17b6001c549885f178e2dfc3308c6682c7308442e8bed17b6001c61487650dfa2ff43108133185e058c42c893d186a1f3c18d8b450c7a25da0b1c85d17da2f6c02c8393073a2dfc5a286c1063504ce003805911e207ea088c6311d8d001e42e800680af0a944198303131e362c49a851f02661af4328400790b2001c61781631852044402c80570312216c610876102462fb472c87af08ed0626417816380b204440918c171a0a2fb400387990c62216c42c8e9f1c2a3b1a02bc0571689048e03d87990311015e02b820717da001c6178111182e01640c48c0b10b6443c610885913da30d4526821e80af081c0038c2f182e01643d287af0f3230845ed807b095a302c526821f09c1001e0888c1700b22164003885d17da015c122820680af081c42e811100b21eac42c8057000e2f1c61a8d9b149a048c42d84ad08ee2f6a091ca51142229344f6811100b21eac42e818918162fb442c8c35182e2ff43078e7d0916162416c885b1889044642e81110c4a01645fe86090c624ada088c85b042618a45fe805902c60e6438f885911e60c5c61a8057188a21f44f68c29149a04440b688a902463622109c8590092058c5f6885b186a) (ReplayFast.packedGroup 6 0x8dc563885b159603f430d86290c4a2a7c55b8adb15762a2c56988f310be2acc74a8aa681fb2b6c0e88acf04662b4c46e8adf01fa08bc55140fd90b62b2c0e88acf0f2203f43bf826481fb23cc559885b1596217c5538237005e00ac12680fd12f508ce0e88acf04662a8c3cc825104cb1e7455b425195b608dc563885b15962a2c132423390b62b2c0e88acf0ef2094455989c305362a7c0e88acf0eb22aac470823285372adc56d885b15961f3c11b8ac70c223ebc4e98ced243a099642e8aba84a3216c565877915b61f3c4158237158e0744567844f060223fc02a8ac31df2293c7408de91baa1fe48388ab6846f1e8c47888e911ea2b7c5698adb1566094411b8aa284a30744567822f8c6208ba11bc85b15963a6442f8aa6846721ec56f422f90f62aaa109c8cd1196457c4aa42079016340463b88cc83f71b5c6d341d183a2077e01d8ad683a307440e9c7450e81074643b8ade83331b2435b80070f462b1a0c4c623121505ae688844905da2c5208cc03b0231058e6d88b72823310f41dc83b702aa3bb40a681430d5e1f0c25188cf11b22354405829100ce067c77b8055010602146158c07184a304c457886110c630745f48163090612949018bd702322fe20b1c55f0b6613e4945415585320a440a681430a52019a0a0c15511da1f8c0a088090f86058c45a854f02d63bcc44f86910b5a431a0b5c7e310121f0c4768163116a153c42c8141155e2d7c3e28bd70a1621945bd886317d246ac3ae802503c60b8c5a0823f1e863174297857321f6431c93a890882c7050440487e30f862abc025885916be1f145eb850b11da21945bd886317d20fa445583f907f6242429485270a96214c3ae830f08c6119c01284dd0536003c5a084c101da04920aac85902a90506404814082ab26fc3f18afc828323b43c987e322ae07ea047c859180d01ae01c86311d8e00cc1cc885900722174318885f10b6001c0aa87991c2a01ac56e8a930c5223cc0798b6705ba136426d8655001e03b40e185e7025a04a435a85430282013405781870caa1fe440188010eaa08bc13180c31c3e1fbc1e082b70806019c63a85371eca22945268a47173627b44b485c501fe180c5e68ab717a2193448a849513ba147a035c7991c2a00cc318885d10be216442d8039000e0554024806b09b2136c007817902c61b940b58189011e1fe43aa822f1da619a433180ad0a562e72047c8591eca03cc42e885b1df6023c39e887b083e3cd20c4c03910b6217c01987991c2a01240bc806b09b6055400780070c62058c372816b01e6216426c8b051ba6198c117866b230e1fe40a0416b838e05aa0bcc71502d9058e0b181c70db605ae31088f52431058e42c885d10b603cc0b18b3317d62f845ef8bc921821f3c65441638caa191443d809381262e5a0a0c08f10f607945c6408f90ba216442d8beb21821f3c1da406b8f323854019885900722174318893d10b6001c0aa8c9f1ac21d4c40e800f046602042f7862100d61954079808f18ea05041e081631cf632aa0b1c9ed149a22947b2414189462c4c1dc408f8452023c1e68f6481e7217449e81d31821023e32a808f14a2284443d8b2b170a2e343698fdc811f35147b2406b99c61b945828cdd1ba500ce42c803910ba18c442f893d10b6001c0aa879900d635843a980e7103a003c0478e150466188431480f300661b947098aa8811f18c401c8ec680d700e43188ec700d605543cc84d909b638540078049011e00cc36d8621021a374c0cc822f2432223472440338c6200e442c885f10ba039c3cc8e150092299449e885b000e055407984bb02822df480f822f00663bec539831d222103ce32286550d3202345288b9b142203cc05d82648283374c53284bb1da62df480f80ad1df61422047c155001e18c442e885900721e6440489a5045e374c086808f09761b947808ed3088a0b1c11b86b2811f21646e9810d1012385442f8a6510ba24f432a8699011e179c44581630282298c49f8d4a82c7215417880ad01b6018c0bc85ad0356213420387cd0a7e293452989ed123e474472e408f90ba217c49e88591f86068c05680af0dc61692035c631007205543cc839d011e1d54117806b1d8e3a9c4a586291d5e03b42f381a3033a02b409680c304c6298c62191aa81fb217449e8ced03b6366c1148ec51c6101ae763806b1295023e404881d001e01ac763408d9c9a2282035c8590c5203b444d810d11fd00e60aa879900aa1e8c40d8f451b6e1d54117806b00da0234080885d073a023c560885b10be03f401c8a5b20d61f1207ec0550f4619545118cd71e92034e4408b870127290c5c7408f91ba3cf2046c799103601b40aa8db700d6335c3cc881b1b6e055403580550f0602343d1879910363d146db815500d6023c4588b83171a2e2433881bb0bfa1c0c5058ced131a193428b8ef90f9a032a047c799103605547a2806b011e22045db408f8f461e640aa806b0faa02341ae87a30f32206c7a2815500d619c4440808f01261bcc35a8ef72256101c5fb80d31796074421e92610451024e3388881141633b46cd92c8811f21742cd408d8f32206c6db815500d6211c59a406d8ea63ccc6ca406b903625548e6888b1e6101a64aa816a8073011401c405190f6001a027c6871f41010e026801b2106010a026c18900d201ac027806d009a))))) (q (q (q (ReplayFast.packedGroup 6 0x494c1178bff11ea217c5b8800704560414231802318761e4466f402381e6008c0258bcd16aa216c600880d038a217459b802517bd04163f285a9072a23d40798b5510b630045b881f711de1acc42b880d0f52071c728847507362264082828c8457494c3f28427084a1174406822a88ef16c423b422b91de168c2d4822b001d16c61178bff0d160e5447880f316aa216c600885f16e2216460482cb1772317c3e685b1086e10d4406800f0b460a4c06f45b191e23bb41db83b905220a5c2d886b304820d3c0cf880d1a06003a359c7910ef91a2e42f8b7110b230241178bff01e62d5442d8c01180a3a645dc88f508ee0b2e1c28d2f08460b2c39c460791ea07346d045c78f9e47c223bc781000d0e660798b5510b630040fb885d0f222f7c5498b3706d638621cac0f316aa216c600877f0ece2f340c18c02849720041ae422f845e001c3c0800701e62d5442d8c010d16092c59b893d1aca2f3431289c319bd092e003875919bd03ce42c80f28223217c5b840f38496300c42e80f30caa1e8c088424b90ba03cc32a87a30d3d03ce079822f90ba2f7a088c0070c621e02079c39917fe03cc59b81111e0a2f3430186911812216c600824b0c524b0411785c68497092c0038bef0072390a125c85b01e62cdc0888f05179a0e6434885b5129a4b043148c6e822303cc59b824b180a23741ca8c0308ee2f34016811088ef1a44604824b180a23cc5dc885f16e2366c52689ed07322ffc42d8ead18010e561258c0511ba1a7a125c69118120e645ff80f3166e216c60085b50f9e01ac601887722e2001c5e688e1177224f41258a4d12ae27b46858dfb08ee373c1ca89ab171503ce079893c8b8f301461e8c0281e703cc3038bff07331e8c003887b171618c466f40f390b2302435986c107820f3411480f3149a0e64604885b180222843e687cf180a1eac18b88f322ae11bc213880c81e7216460486c107be1acc1cc80bb10b630044ab89ed21fe40842e38e3f17de03845e687af1c2a3bbc48d8c0311c223cc68580f28d83216460486b30176216c6008e7706ae2e2c3188c03114a29344f690ff1c7e2fbc5e68cb911c21a7a359c0bb177245548de469f90ee001a34bc87f17151a46441808e83ff01240ff468b97de19ee43c80068cc310e44668585258e49cc0d381a31bd5192e0518d490c95197646688870f8502fe15587a3085e02fa325cdad119617c4467461b810e020c2e946139bfe3c1c21492a50afa16045004223863a25d411141b7a0ce28240db460fa03a270465a8793102627222fec079001d17c62f888210b3117de2cc88c5118e161a2f8cdd90891146604388170a31178640e87ca8ba31bfc5fb45b78c3a01a22d6c5d3001e28fc46745a5a3821432234c1bb1ed21c0c29c85630c220bb42344343868602b22ccc43f0b6d153e6ab88152032003a248c1b309050dbe4418b5906de12422a3c5e509b648622a1c3ed21950836077820d244914fe3ff92da8a5b304c5fc85e10d6e0154603431f9f2a2d7c18f8b9480af11d40e883be809b0c6c16e402b8056013402b450d809a1f72284c04d1f45063e026802b031d1406015804d16d113fe026802b1c8113e6015804d0c25124e026802b092513d6026802b204d13b6026802b100d13a6015804d2251129e01584a689c300ac02684fe896300ac02692de895b00ac4e544a1809a248a241c02b009a2a2223bc04d005648fa234c02b009a1662230c02b009a1282228c04d2451017e015804d00bd0386015804d01c1107e0268ebc883b01347f443fb809a00ac80243f9809a00ac20e43e9809a1a2a1dac02b19210eb60158f84872700ac48840038056000a1c7c02b12190e36015890686db00ac481435d8056013462d431d8056013449c431b809a00ac49a43038056013449740758056013403a4053809a014a177c04d12590bb6026892a85bb01346dc42d990ee2d6a16acbbb141e2eda169cce1257218120e2c1c511e218e4096889b1082069c39140df90a6037c18c42c7908a0bba14dc80b1bf909465c58b8f171a2d242308b84849b1f2c2be8d50846f1e6c4ae4233884a0eea0efc6270bc9074616d8a3283331b5c36d800e81fb0e044d340319e8600be40a811c805700ac0ef402d8f36134c3138b66805700b401880fd157e00ac4fa802f158e217455d85f1033100be07e8237157d00ae0e88acf04a22adc3cb80fd157e00ac016894f005e2acc119891b071e18d442e8a9315462a9c3b78abb153e225c05d85f7021108ce0178ab313d207445678251156e2b1c119805510be23845618aa710ba2aec8878a9f073631ea119c0fd04662afa017c0fd157e0b1c2278a4703a22b3c1288ab7005e216442f863115b62a9c302885b18ce2b4c3e78aca805f2b1c49e885d157625e452389e901fa2afc0e88acf005e00ac42d8acb0c6221645518adb049a19fc65f87290495094642e80fd157e094455d885b1596126c07e8abf0be600b4018885915b632fc4f489f50333176c43c819905350b1e4408aaa8537262456f426594161c02128cac7046f1e8c119c87915bd03f60e88acf00d62a8c0e88acf138e2adc42d8acb0efe03f454f885f154e0dac11940fd83a22b3c07e89c7156e216c56587590c52217c5558aa7045e2a8c1aa877f046742b40fb897b10ba28546528aba845f1e645ba40fd90b2) (q (ReplayFast.packedGroup 6 0x5b4047c0ff02e60aac405808f018103fe2da885b01fe30340b98bcf18221ddc3e782e1004638c417b8c17055624f451180c10b7e00e44f7914b16ad0b8606885b506520b845f8432980aa001c03d87590e790b8602a867a82db1e8400340d1927a05cc068885b02d9034660882e101a10c7670288e1070a028c9258d2f0b0a36ca068cb39179e001c8cf887b171a18c45ab802501a105b60248b39179e05b474341738b6a2eec42f8b7302e61914647831d097636bc4ce891d10b603fc2e1431d8b6a3a4401141738b6a217c18e8c1106520d5446e87c102e6303a1aac8dd030a18a496088051e7d0ca600387a110f61bc45c6431d97762f3c2da8b7310b6303407f877718d21f3c75b42f790be22dc33b8bcf16e6216c6618c0d114e01ac5ab42e180aa16d43228e31179e398c06842d58cda2bc475642bb8f461822146c7a31d8d09e63068b4e83fb216400541839236060a03bc6d71af9002e03b800b138e07f2135c4bb164a217c6e14247940616ec1944239829a0ee20c7c49d0ce9002e0c7800b00ee1d640fe400b90ba002c0c7885b10be49043188a7c844716041a581a9013507f60058a7c827f04fc03d418f80161a6203bc07700171d0401c800b031e206c73881db80aa206c3aa875309a213346a881d385c613f20c7c00b0f2e1d02005c18f00160a943a0418f831e002c3c88da4831f002c405800b030a309c46e8e5f119a166438b418591ba05ce3c8825482c7355c3aa82e110aa0984439400b83a6309c42e800a80eb42f4238400b985a2f64005885b183e1ddc3d18c151686184454a80550caa2fac4e8871d13de275c7f78162801730b45ec87a3182a015403a8bc511c2217432a8beb0c06074c613885b183e27444f789d71c8a12f4005881b1e0e38140fe929080eb30b45ec87a3182a01545488075184e217432a8beb0c0605cc42d8c1f13a2365c17f8cc50fa2282c0c7417380ea309c5ec87a3182a30b402a885d17d6195454a885b17b2180c3b58c1f13a21c746cb82ff13de1f447408d9d0af101d642e807502c700e45b0407597b21e8c60a8beb0c06015432a8c2d152a008c123878500ea462c3808bfb0d6a1d6442d89d10e3a27bc74089d71cd6367427587cd0ff212f490b8ef71daa039203aca0d13da216c4e8400d90ba1ad4006800b1f22001c0b984bb045201d4479885f0f2220246b089a502c6160c4848245193a16e44a185330a62293426e8999257201ac13c818510f2363459a407590b6003435a800b000e3e4425d885f02e6227415d400d90b6076c7d581db00ea09e40068f9111ba088c16a8e9910be058a111c5d1182101d60ed807510b63eaa03ac239051a091c0ed8023001a3e4446e82d5113a217c4ef81630f9e1d8463483d7149a293c5238efd12ae288474089211bf6342c8f581f110fa2fc435e831d139e0bdc43f807513160a3435a88b104461d243fc902f04d50bde23d84c30e8e20fa135d27911a608a420383aa8473076c01c8f9083b7015476382d500aa001c0ed8229081e003444e88ff0d6a09ac13c82390f22217c283880902c6406400790450cd631243e4827f048a16e2135c00d113a015440788fe83b70154006889d11fe12ec02a86b5232e1f9c1488eeb0c11003635a826b1a923e443b9826b0d6a352416a8ec70d6a3524003840f1f22217c0b181db1372308c13c836510f218241fa91d117e20bc437d87c90d6600342dc42bd9dca1664467428d981e0a345fa427996ae0a345a9426b8d6a09e41358dff1f2109ae13c826b113a0154003885b10be0aee0358dc284f30aec146925505760a3435a8278857709ac35a8bf10f42001c46788cb1bfe208c2f88881116109ae76286b504d50a3635f86b7000e0154011426b84d63e4213cc64b151d09ae46788cb087a20842d6422f8f2e2922115c4d51db107164e084d30dca09aa0cfc381046a0bda039c0af00e5065e3d685a70a2905d60cb819f0259044613c82bb04f503ce7c4862d0ba6067409640bf8ade008e115811100461e8c44e885d0caa2f7c0e282ab17de05d460280f316aa216c60080bf04522b546d18355166e0f845c540bf8046071400588e11c0a206c60180bf0d2d07f62be8a00838b03cc5aa885b18022ee40ba8c051d3224f20bac0f316aa217c5b881751772216c60088591812008c46e87a317fe202c6a488cd038a08a47588d47087215dc5c581fd0f22367a0e2c36503ee017442e8f1282eb008c415844f02ea2fbc44088c282eb0aac011408f8f223d12011c0f310b608bc5ff802314820e546024023804608a41178bff000e03cc5aa885b1802220c0ba8c05011e23c4604828d177238841e3885f16e207dc62f83651a361f3417881c4851b04440ba885d17be30141178bff01e62d5442d8c010d3e300c1cc818313362f3464291b482eb217c5b8817504571a446044175804608a40798b5510b6300452080df8f9e35dc7544023845e2ffc00380f316aa216c60088591812217c5b8847700462ee43c08e99180a23c41ca8c5f0f9a05d421b8435101a003c2d1925b01bd05d642c8c09000e008c5dc80f316aa216c600822f17fe217c5b88e99180a23c41ca8c5f0f9a11dc3c08175038b1acc66f4175857a475c202810582ea3452011c477078203cc5aa885b1802217c5b881f710b230240118c0514821f3c44a402388ee) (ReplayFast.packedGroup 6 0x3572060c00d138e1e8c4bb86350f5223c444d8cb9070a1812055c00d0c6a1e8c00380ab138e01dc43d8a9718ca3782055c00d0c6a270c49e85b50976008c33b800d0f46001c05590f50242306c3e48b5c815700342da84bb0f4623d44bb80a1870a108c1658349068e0f9c0558e5b1a2a090200ec021003a1712049c5630ad6245a046c9690c9d0036046800d0e81023e7588e5f12aa3342006c00d014202340b6800d10b60304050808d011e0a94049896c801b217c42d80ff001a16d4060859b0142023c33f87910f2e25b40698a6a81ff00e404640c1811a00e404682ab011a4734046800d138e0614047885f10b624f43f880c11c9e2a2c1b4400d811a00343cb80a102d9003600680a1011a023c42d80ff02be024c442415f91ba33ca049c67f012503fe006808d00aa18a466090e500d2222441382c11d4e3542006c08d00aa00343148069010e209c17482e50b7a3542006c0ff10b60284046808f0cfe003446e809311090036046803901fe16d4511800d127a216c050808d011e19fc025815f0f222244447912d0b5a458441281ad210e38ec11483d71c0a03020afc0eb1bfd03fe050808d0f2e05b2049c5b51446227404988811e91028604680ff02be028421c88c7138902860af80a1071603fc0ed888920661dea0edc08d1e0e03fa0afc0ff011a206c07f808d03b61664692808d03b610bc93c80ff24ca023c33f88dd0c62057c5288a110142023446e8885011e03fc3ac800d0cfe385c220842f080e08bc5d98b4f096e217c5b541db91a60232050c0ff011a02840ed825184ba25520edc08d01fe02840b8c1db02e2234a0edc825104e09a400741719e9e16620afc85b10dd02862e5808f0cfe023407f81710142057c02a802322d622744ef821f10b625fa0afc8a10f9a1efa050c08d02e2216c047867f001a294450880ff011a02840c281da8143023c33f8a51142216d42cd800d0de61c042c48703011a01540118a4d13da170452389690c9e057c32685bf08fa14ec24580a113ee255c07f859504d606ec0818bb304a2176a135cb3b16621f3c3cb84c9148a2c9c02fc05f0e5d094625e8797099247fa0f2c67f1c72385a0edcac11c362f020b8c42f070a23840b1c8cf2146360a07fc741011903065e08bbd15162eca051c38b0c5203bc7368fc506961bac68e409d91ba1984051408d8b6a05c411484bb004624f404680c1011e001c33f887701fe027474a910f177e27b44798a4d1bea0b2a07fc00710f224f442d808d0182023c33f863102c61bc47d38b530f9237b447980ff02e71dfc7504163818218c400388790b6a05c411484bb004624f442d808f02c63e9c59a8b5306d638d20b1c08d0f2205c411480c10a9e385407b8437069222341c2880902c505c649e885b011a030404780070cfe16d47038a4d13da3f6c43c809d0f2205c473d8e15166905c6060808f0cfe24f40038e07149a27b47ed85b5011a0274318887910b61bc47d38b530f9237b447992b901fe288c6f3409d800e21dc2b286f11679023604e808f0182023452689ed127a216c33f85b5113a3f6c0b886f11cca271c73d417190b6217c00386090c62370a04ec5b5011e03040468a4712d2001c25d80230d7619fc32781310c9a145c5288a11149a27b442f8e7f1c2e24f4887885b10f202741c28d2f2496108c87583bf03c605c437890fb0c122f2c252831282e3001c43b88790046443c2da8a791cf6271c59a409d8676001c43c885b10ee40ec011893d10be227447f809d14ae03fc53c8631164d03fe00388790de20e2c3048c7b1795027659786f11191023600380e70b6a24f470382290976008c35d885b0cfe22941ee83c11e36228442f808d043e02741c28d2f08461ce416588df02623c0c055888b0c9e05c44ff898d08da27b450581d1221e03fc7938b3a827b1f3c70140d18142057c09e40c190b625dc047800702e6008c35d80d1018219fc0ed81e5148e25a43268517000e01ac40487c30f9a21ec12841e591e61e4445087cd00d620244d2884d1c3a2a1411f81e30f8d076e003889d03c905ce42f85b500f60344060808f113a01ac2da807b000e07947638e3d0f2223cc56e40d1811e0304003867f1e6a261c75689ed149a001c33f887b10be034207fcbd11506385c28640d196ca366c5c140c19d8e271c4bb408f90b6217c2da808f01a21e5c03d8c0d181e38c466180c12099034660685b501a201ec6078cc3209a16d4718885f0183030460887cf011e16d45b987c101fe293463488a917760f340b940ff96e6255c4cc8f4116ae32e474188e1135625546e48dae81a303046088c0d0f9e023c2da80d11c6203fc6bc863b1672217c5b9863321fd05ce18e822881ff03fc5f8867b181a0304608808f02e6217c2648b7316ae3a645dd838511c2226a0b9c08f02db00e40ed40ff938e023a068c08f138e030444e8055000e16d4135873c8183023c06086250f521e74607904d10be023c06085b50f5218943ce807b01a2323c59c8e31127a03fc4798bbb07ae38aa07fc08f018216d43d486250f3a01ec718885b181a24f465c889b16ae0e143e48bba81a31ea4312879d181e21fc5c6838b0de2237444d40c197e2334c04787a90f420a9460b408f8b6a05cc06880ff11e6023c00380c100f61e4456e87a08183023c003817301a20304558873c8183))) (q (q (ReplayFast.packedGroup 6 0x213c387885083070e0c3bd4155852e0a440aa800f0a4e14bc108417f884a31420bec7d905d905866ee816114f505d60258e0c82db1cbc19188a282cf1b7c480413f83b20892090d07f024104f641d8835055a1504176412d871e2592095c055017d049e40a90de82430eb43834117821200ec5ca4115801a07f2084c85d11062e1c00686aa81e3360c6b440e79d0a204467987570b021662069c8a1114a468c15785450a190286229818d08b5015e30f80568037006c00f825a80af134c3c98ddb135e03d42f44023804607f2014c3790b52168c5a58a2a804721743d18007003b00347714013822612ba006c85f014216d4006885b003a18e4014804b002623c4011805701a61e4444d838b01e21d543a980e705c61c4c24387ca81e3004c40480d281cf1d543a9823f002a1c4a069c00d00460aea055c7c52126214a02bc8f10c722a4c0e6839b025a015c055912d034e11d4425821c81570e6c0e688f10bfa414202bc639039a0e6c09691a111e202142d19051043a1c942be85810766060424484c121f5008e006801d0f46008c3778023001a007415c86390f46179c36b85c912ed008e006801d0572004c47880a10052012c31c893d0b6a22743c88d57102a2a4c44d85f50c2a003c3aa835101d21ba470e85e70e221f3409380af0dc617ec1144013801a007431c80d300ae0ae407f800f002622444d782c1103e360458c8d508027003400e80570572034c07f800f00260284014804b0c7224f43d185b5113a02ac07380f104fe0b8c1738109022a04ac68c86e3004608a43ba867718ad0426006801d00ae0ae406980ff001e03c41718029153a3f2207fc6d7149503c649e80e711be034c40f8d3b001a1e8c003889d0b6a028449e801d0052034c00980570156207c07388a314a6247c6fb82290eea21ec84040e7913a16d400680a1003a00a406980570156004c02586390f4644b427891d504da111422585bd09760b946a840ab809618e447a81cd190246842a3812d1e061b5c2f1800f21a202ac658809b0eb902ae47a8639077e05fa02bc013003a221405080290096003431c885b0f462274055818320a223d40e6839b225a05d402b401381a6007444280a10052012c006863910b61e8c00385b5113a0e2c31e8dc30306492c2118607234208ec1f3801281a700744428029127a216c05085b5001a1e8c003807b05b2336c0118677114e394a014c00d003a02842da87a3000e03fc6708023110a19dc014806b1efe336a014c00d10b61e8c0698006803b216c00687a3000e007401480d380d6394a014c5b5003a03fc01180a1001a1e8c003802901a6039c64d860b00d6336a073c5b510b603fc0118677127a028400687cf01ce29344f689991c7e17145ea872b0e2a34f45d940e790b601ac3e785b501fe008c49e80a1001a29843d1800701ce1c5487a40d3805216d442d801d01fe008c33b893d0142003427385c513da29345309183165e1f3c38a8b3e805324f405d801d001a1e8c0b68006803b24f442d80a10b6a00343d1800701e204240118677003a29348c187cf1c9e23c40698e3c803b255c4f68999003a09e40fb812101760dac2e2802906660cbc08b83dd09d104860fb8fe116610426078893d01420484526895702122cc48da8b26821303c40908109149904862da84bb045201ec49e800d0f46001c75482491ac61f3447887910ad9042649e85b5097608a41e680f1014227b44cc907704f103c649e885b014216d459d902d16b202ec07889ed1332445c01184bb20be08a2078c85b16b224f459d836b01422f4401e85b5205a00343d18007149a042447a80f11c7904262da800d0f4624f452682b5137626a442d8a83000e2ef45308d9b18ce008c34384bb045234a483682a30a1903c649e80bb10b616d41c280f10f6e01ec25d822902ce17ec4a887cd02123bcc06e8b4b069103c649e85b51c66229411483c109760b2a069c0230cee02847198d9b22d608a41e082cb01e103063d180508143216c00686350f4616d405088f10f52226c06986050712030476340ff80d601ea060c0c10141034e3d485ab05a6246c74480ff008e1b5c36d80d31ffd02860508229001a16d43d18007024204fc011817d1236271c49e83cd22d6358c526887705b2255c60c8779027905f600685b5024204fc01187a310be02841148007203e45ac526899902fa21dc4e3905882fb028449e800d0b6a048409f80230f4618d442f901f000e45ac526899902fa43d46cc8d6710f60e7431e8a9682fb1e8c003802d0c621d6c7b54121913a00343d1885f014205f4055cdc3000d028600685b5097602ac0908185123623d431a876f0f2e02820c2c28d0019048600687a3015604840bec06b0c1105b643d8d670c622caa090c00d113a16d4055812110be12ec011867702fa060c5bc816d1781060e00687a3000e21e40c18b6e82fb003444e85b501560484442817d127a060e5f98b531d322eda0bec00d0f4619ea0b6cd9b149a27b44cc816d21fe34f45f981f716a505b65608b270ce62cea090c4bb0c6a0b4c2d588f110be03fc090871b0e46073c358916502fa066c8e241218c6a0b4c47887a91136048442f84bb0f461bd4251819d096627ac88041218b5602140e78f2d04de3e2207fc7a90b56060c7448a3d0b024b72055c0c10155034e2ac800f0ab6) (ReplayFast.packedGroup 6 0x2f0c45b8a8d0d6a2554463820d0592287c5af8b7b212a229471d8365014629340dc81b31372282c4cc858f0e02162c18d830305ba26c41e4842105f50276003880b23ce2f0c0cd8c130bde02742fc8bd71b7e03bc30185e917d23f444aa8251118e083461284bf143e2d7c7a38b7b0f9a1f846418c1c813b17bc4058055013a03bc2f484cf09961664469834f12aa0b8c126409d800e17bc02a80bf1016479c5e1819b182614b461c809d1926234c4658c310b323e341e38cbb0b42291c4b4864d0a2e17dc2688874813b001c0cd809d10ce0e9c40591e71786304c054805110e902a60038b5f183a015405f88d718620f1c65d8a4d13324a1204ec3870f5a01140794009800e2dec46b880b23ce30c484a805503363e344528a4712d229344cc80a3141626e45e18c13151a20ac05f8b41013a00241b381bb1b8a1ad42058a731b8e11a432640a3800e0154676800104f208547c688a4813b001c8f38055017e234c93c88cb080e2eb4471800880d7055c8eb885080731f140aa87c2806710a419d92791a1a2ba46848d4d0fbd008e00388cd02ce234a00ec0071e0e059c77b400d852e10d4054400b800e2b32004c00718262f0c5a08b7b18620d9c930400790be001c42e8023006600741148859127a002c0068be721821f3c3bb8249149a255c0358e96800f2174011800910b223cc3c8800b001a00e412a800715ba3ca201cc85b10ba2164005800d0012008c3c88a93166600cc01c8b51007a2db41b5801d045200044bd8be31d9a1dfc3f48256807300cc271800900461e44549804910b605e2003c85d10b2002c0068023001223cc5b680070072216c5f187911136007411483cd0066138c0248b3302f218fc2ee8ecd16a20dac53940398072002203ac07508e901ee134825c80730e1404e4023822a21747708be500461a7a019c85d006604545e44033801200cc3d188e1007204241c2806d885e058c46780a3068e0bac4aa403990ba00cc03680390f2e2ae2036c023006500e601c89c70e8100e601c800b067601b42c84039801a3c3a019c85d10b2002c0068f2910b20ab2011c2ab001300240118859001600340b8402380460302004c023021221fc42e81fd001200e4019807b17ca02fc336885b0e820a8c5e94033821a00cc42e8055017e473446a800b001a2ed40118109003a08a4204800910be00e4006867117ce2db425b8b5083fb008c08489c710b2002c006885d1e4904360868023822a008a051c8cb24ce2552011c02310ba07f45f240238012008c42e8be68047217c42e8b6d176a00e415282af09c61a7c0518b3303763fdc2ca805510b62f8c42c80390046002c32a87cf22610abe3a282a50012007442e88591792002c7238af51d060e2465c88c71c122552152c85d03fa045477041fd8012007431888590016003457a400980121e441528023000e002442c800b001a217c00e822910f6042442e8b6d176a3ca4000840f0eb226e427b400990ba2164005800d10be008c00e822911062db403d865517ca2ed467f8a4d133221dc13788dd055e07f45998367056a216c00484b4856b2164005800d176a00e4011885f16da01ec32a801d045233fc526899911062f9443b826f055e2ccc0dd81fd11ba407c2f78e3b0d6a0af2157c8590016003457088dd10b2002c006801d0452216c960928117c507f600581fd001a2c72151c6bb000d097e0dc849083fb002c0068023003a08a47b783fe82e321745ee40c191020422037c25102e100e642c803880a3473429e40398046002c006885d17c1008e01c806b004500e600e82290f46001c0fe800d10ba2ed45a8885f16da008c03789b920da2f9c478879100722ccc31c889b0716027201cc1fd001a217400e8229176a2d4442f8b6d0f46001c03789b920da2f9c01181011e521e44478862111360cd41cf401d81820074084887f10b2002c006885d007200740848be50a0a014207fc297004e311c48c403990be217442c800b001a03fc5da84bb0caa00740848b6d07ae0d4c5398f2500723b3485f415f83a603941dd40c1803a0304084410d813a001a07fc007003a027643d8108803b217425d88590016003404e8bb5063a24f41518b512182217c766801d070a34bc21189b52496085c11d8f290016003405f8759138e03dc07a8b33179249fc1b5803d0efe03fc12b8be112f633b477c825f14e1027600e885f05462164005800d21823b345a884bb127a3a645f3815f0f22027459982af0a9e03dc86b810d149a19546cd42af80160034794409d801600343ac8f28803b2164005800d013a00745da409d90b2002c006831d1c8d007642c800b001a43041518b51127a220c74c8be7003a0274137401d803a002a0afc43902be0272156c00b001a271c723406d903601b2151c8590016003415186311c8d0a8e21c913b0e810a6e0d9841708a90a36241835308b60be41e9804c84f308a45d6426f800e30ca08fc2ed234d042e0778e6d0bda13640858fc5069e111c08f8343029a29da136ca1f0b3203bc37585ea84d710a477b42699eda25520b2c1650659097646d8dfe845f08d46a98225969636a210ec8db1a0244744f942118b2641ea103c8e5040d076e1bc834683b343bc93c829712a9073e21788db19ce069c07840c781ee17b203ec0c700fa0e920cdc8e3053506360fb8d12830b)) (q (ReplayFast.packedGroup 6 0x27b44908a4d05ae366c450827916f61f344f282a1007246640024081800e00244df88091bce3074122878906c62be2035c00717d219fc2278009137e20248bf8bd700d622945268a5113da28446f38701183a16243f08089048901ae0038009162226fc5908b5f22fe2f5c404867f089e0f5c1e38279248a126c3bf8de713de33146428a0b0e5a1c043e68589004e02aa02ac00713260026003806b001221d2027c7d91a2e325c50585390e01003688a8c551535002601d8007010201ac08680a9022a027c02a80bf105630c460e8f8d011e058c6df800d175a02e4004804f013a028a006c081101649e400689548173001c047808100d62eb40b18dbf001208347e8408f800e0154054810d18623e3404f8c1d182602040358115017e20ac0478bad19fe29344f680b917ae3ab40b840b9800e30c47c6886b009f001c2718c13175a33fc5288a11149a27b45238c25151a113c5f4907d135615545a08819009e16fc88b81bb1c36125405c80b302661c2435c89e3023e0c6c1b6828303de0884499408f800e202c04786b524f201ac83e408f800e202c082808f00aa02a40868c311f1a01ac0ab80fe82b7133c0ef415780aa02fc4aa814f052e474c1e087c70262229428b89e10ca10206405808102ae37dc00380a90b9e001c0ab880b013e043408a806b11a61ad40b1815b02ce287c466803b18622eb467f8a51142205e20b3c0071b9a001c227800b206229344cc803b183a0f445d6415b800e015405f80a9021a07643388acc82af0204082915e810301ac405895511a602040ab859902c5055e003806b020a0454227809f1016133c2bd85750f6a1f1c42882b30a310206003880b12aa01ac04080ffa4f241f2040c80b12aa234c08a844f0102202c469810d0152045402a80bf0bda101c077803b000e2d7c5a0837102cd0206040844280d70414405805502ae0c14013806b191a25544a580ff24f2297490b406b800e04144058157060a00e401380cb0a2e0434054805500d6004c8588795242e08fc69583c1007630c47c6810913c22292035c007020a055c013880b060a032c08a844f021a02a402a8a6d1abe1e4c7b88d7f099a333c24291ab0472234c62184b30a9601ac6ba819d04c6098443581970c82031477f401380261d4a0abc1050196145c40587c5021a02a408a805502ae242417181e300ca46ac6b08795047e056c01d800700aa30c45d68f8d0212278467f415b92aa482c4694157800e04340548115013e01546af83b10076304c6188c1d175a3e345eb8b5f19fe29344f689991d5a3e4c9418be8820b045422780a900aa1f9c082815700a2210c62389a5121232720abc00710ea001c0ab803b184a41f40038105175a027c60e87e70fca1f3408a844f0152202c0ad809d16f6028c64189ab16bd066e2678599069d056e0778dbf00aa287c67e88c712121f2c8d585ec82af001c0868acd000e015405f809f015204543e6810503b2066c0b18dbf127e056c41581570ce229345288a5313da284448f803b151a30745d68c25168200241e381bb08ae21ac2aa8be90e061c248b88819009e1ae4099811f13c60bcc18d41d9800e173a0cdc10509be001c203810d0f9a058c6df8acd1016234c35a8055017e19c468b8a0b007605e600381151682002470d817190d62fa20b3c007182630c45d692611681058e003907c82af47e477c8ba4820b00ec08240ff81fe355c0074105800e04346188055017e027c3e680a9022a304c77c8a4712d229344cc8f8d183a1f94082851b10ea055c59083c107da2d7c55a8b7a820b001c49f880b00aa32340478105108641f46ab80ff2475055e0038055017e14b428d84970c9d053e4aa88c71e11041693c81d9020a255208ac007101600ec5e191e7040e146a086c7e311ae02a44058c9304261972054c007015103ce02a8dff03521b7c04d82e5242e24642438d5081a7001c28d40c1800e2fe45eb8be91c4a307204fc007013e02a6471880b1d3a066c28d409f8076001c40580a9040e2f0c04f87e10426001c46b8c3116821c9c02a80bf10ce15545f483a9248902a6003809f1682304c40587e10f86145c393805510ce195c5f48861248a04247cc8fda813f001c546880b0fc21f0c28b80a90e4e015441580c10f3e219c32b8be901e630e408a810d013e30c408488e513fe25045e189ed14a2034c2df4115800e202c3f080a90f8603040798bf910ce2fa4609851700aa02fc2c48861021226345058e7c81e71e7c02a82070c4e03cc2a585732356121486a874310d22a72079c62710a20b6c1598319008a144c28a84cf090903060038c1310161f843e18bd701e60304301841881e7001c5fc80f30f0d043605487e11016235c0a080888213001c02a80bf0a5a30c47c6864c81e7165c3c480128183001c40587e1182602a402a80a30426235c6188f8d0182255417190df20f9030640587e10f86234c060927d04f210f4182800f0a5e15ec92485ec8183001c40588d3040e0e9c6498c3117860f1c5ca840717ae22945268a4713da24841d5827f015230747568be90c3a21ac2f38b7b1cc221fc0a78c25161a2d7a054c7e10cdd028e00382071786202c02a8bd7182603bc6df88d718623e3405188d324f23f442cc8bad17d20f1c4528a4d13da16fc05387e123721f0a051c0071b7e235c618833b040e) (ReplayFast.packedGroup 6 0xc96889800e85eb070c70f80ed058a243c0d542bf904e46ba022c0450f4e289a13dc17906a20bac1738087022e1eec1ab80a3055e06240fe80d3119e047c3e6812b1df229445088671055e1ad44aa86ed061611bc23a817b035a09643828eb30b2a374408680450f4e09ea0c4c1cd11ce11d415f830b001e1b7c92687210aae16ba043c7cd022e0b9c17587e1054604ac755835906ae028c430811f010e1b7447382f5146e0c7433b882111a2101c2148279079a22a45238921075609fc192818901a50c962b987ca85eb0c4416291be810f045c7558359023e0d5c0bc81ef05d604ac2b0844f03fa021c08682810563219c05442818b2a19c477c8a51142229344f68a4f0c06385c91c91170b7e408471b87090d7a0c9c192848d076a06f4284896105ea0db414082b0810f021c0428163104a494225ac78f09b62d9a259c3990f8512be033814b079112b623484a587320e8c1e844a1a1d207e450b449785c60f42249c14b017d108633c8137084216fa1a4c9b5069112462f6834f047a06621a4d2350691122606c83c8890b003c40a905a88f71dfc832447789b21222238c7890a9d11a61ce839f00cd11962d183a30e41118e0a883b888bb05340d5444b86ae028a106c20d1fa1110e0fe8e1b03bd10ae43e8104877f1934504870286c707f430181df055608a46cd8cc914e6293405e80b513da410c1b142c1815207f4165860301fe090c0864289801e0a2416083be83c7078c6bd83a70a9d0cbe3c7826305460cbc11a854f01ee33d2213c1df116e07f42138279056a00dc1314427881e3ff443c80a317020412153c2a304c60e0c7148fd102b20a9a1dfc0d9077d108604689e8883317bc73680fe882f042c0778d5b067d0dbe0b982a2849f16d40fe82cb0c06093c08640dd8b6a07f4051827501ba380219fc3a7072a003a189c66d18fe386a15bc0f704e905ce5c0820702e64054086429583fa077c7fe8f9301462e04103407f83ce07dc03f820683730dac05141b390f6065a026c1b9036601320f0c7bb054208a4666820683631664412920e82371f34755800910361f140f0823d22f610fc6d682950236186c46c800b007606c40bc41e18f9a032c40d800903c20c4c68684390072341c15b43139036032c00489c510ca0ade08a82b31a6a25543ef41e18f9a206c3e280cb001225bc07982710dbe00740079279080e15ec2978cc7236607843ae886b056e08d419f8339018a21a426f80f900160c4c1b78373807605e21b7c7cf177a023c1b9836e86270f1c18944139ab20072101c6d907ce3234300800e81e7206c46c820301e63c1a1adc6770a1d062e0c5819706b6081a093c09b024d10163c98b0087ff08ec580407780ee003a174ccfd05d2287a1fac39907a1007e00f883c80730c1401c40e791ae039a1f3c6d716590f860308fb08023192400843dd8c921aa21ebc6490a6902fe33380be87a3197c05f43c98cc602fa1ddced3017d036606c80be8293052405f43b38d2a02fa1d8c69d017d0ebe32d80be828b051405f414b829602fa0a8c151017d0ea634d80be874f1b9405f43a58daa02fa1d1c6d1017d0e8636780be873f1a4c05f439d8d1e02fa1cdc68d017d0e6629880be872b1b8405f438f8a4a02fa1c5c533017d0b8e29580be83c7005426c9146805734bc39c8465085234841a783bf03c60b8c7838240803f007c015404f8d06013a00dc01b094104f600f813c87131dfc89c43859bca13fa06fc77901bd03c621780f0838b07147e540318f2600c21bfc3671e190dd61c18e54835306a4564436991ce26b2010c02109250d8e00f84f486ab00842744353804212b21a3c42b2095056e375815a83072d2c0c1419f8f36067a1a1c37906e90afe6f182be8683204c53643358c4618f2199c66d1d590cbe3c7862a80ef187c03b415585320552194c8e715410c8e01d81ee863f33bc047431da23202a2189c03b03bd0c2601d820685f320546664111808a1e6c08842f78cca02fa179c669017d044611a8d850222482476542319b4e066411880ef070e0d2a03ec17903fa027c7e0810c800f001c03e42eb800e0eba173c007063d0b96003837e85c3001c29642d9800e184a106c007041901fe003807e84eb001c13a4195800e065216bc0070c850b4e003830881f3001c07c40a5800e0292165c0070aa90af600383408577001c3b140a7800e029a0aec00702b9075600381d48573001c28142b5800e4662159c00725290abe00392a4855b001c20942ab800e4252152c00712510a8e0038b108543001c4ac4283800e26fa134c0071365098e003899284c3001c556425d800e325212bc0071f05095600385f884a3001c2ce424d800e47a2114c007214108860038f4c842b001c1d24213800e23ea103c00716bd07f60038c1283df001c54641df800e2f0a0ecc0070745067600383a0832f001c5ca4179800e30aa0b8c00711f1059e00388fc8267001c436411f800e30c208ac007120104360038bd6820b001c5fc40ff800e30e205cc0070c8d02a60038be88147001c5a0409f800e309204ec0070f61023e0038c1c8113001c3dc4081800e1eca035c007187d0016003800918262fa402a80050c062f5c8bf89be800b001c02a8c1318622fa4004844f11fa01ac003800904de1aec05f86b50cfe26fc58888bd101245fc5eb808113d2)))) (q (q (q (ReplayFast.packedGroup 6 0x5e406d81fd03be098c14a81c9103e318c19f817301b90a563dd81df00b209e42078295054505ce07685530bda0d7c0864161807621943dd82df011e077c06d805910c605844608d8f080e0ab413c80a903fa098c0b981c9103e207419f800f082e0ada0b0c8650076023c06d81df00b2218c0b080db007607f402c86bb05c21ad40ef8863055a103c160827882c307f435d82e10d6a02a4152816105830b040e441618f7609e47fe80a3170240540b0810c85bf00ec047817900b21fec43282df0f76027c0ef803f04520d9c10382e781462e0413142df80b200ec3dd88b9007605e402c87fb013e20043fc88bb0076077c06d805910f6065c43180a903fa098c16f81738cda382c0b980a285bf218c01d80a902f2036c0fe81df03de072413c8ffd052a028c4cc901509c20432160c10b103e207491a82748393281c0e483b107e6052c1e490cb067d0a4e3af8d2d05c9036e06d803b04de0a0c43081df052609e420782c0858b19e491742c1811e21943dd87e310c602a40ef88eb10120a4c3e2827904fe2be41e183ab0ebe1e4c3ca89a902ba081c0fb902a852720243f188eb004e0a4c35288b5249e16a461d879501550a860a883a50791036e06d826305460664141424d874217920ccc24d0542207c0cc42a989a61d72150c24d059a27c2126c4d320b6066484d424783ee091a116c79b0b99050e0ef8367054208a40518111040d036e430828304c600ec04788630152057408681df01b609e443287bb0786050c0b0c2790f760f0c53a82068287050c05282310545050e3dd82a30462028c05d8367220d036e131803b10ca0a8c431814702860aa40138305007206641dc810b249e0fcc06d822d1289051e21a82b5103a136c0b08d5282871abc3298eed07720edc0a181470f7a0a5c00784d70ea6093476580888553207c40e8349001e1b9c10a80f71b750a061d2800e82d7043c68f81a502d5072635781c882cb0f2c0b2427d827248f213dc40b216d09ce7558351007e0d941288d0e84b31f446e5422d8a521f0a0d7c2e3017e05360a68151101904461c381108313114c22a81af0311080666385e083f708040fd409d8092027413e41fb845a2a641a58273034a0b7c224418b83160d840ef4189836a120a07dc9c10552209c07d416d83f60ad43734015802a29a4650806307ad055e1f18265004e05fc231800e829b052c0648a6901b100fe08b803e81930e2c3e1403f85ce03240b6803e80d30a44674817f075e196201fc2a3007e00ec12b82eb11b600ec16c403f854600ec08f8179007e0bac0348429029a0c7c0ea87cf0e7604ac08f810d02f207f40228671107e1fe475988d30d6a055a0a6c2a300d20bac01d803f01920b9c0c482c5013e10ac0a68955197a46020a6c42921c204ac1a688d31b6a34fc2d981c301da0c340a180670bfe44940a6886709560f742af418985d60a8c0348429007e0b9c15f878f1036032c77b8955002501a615182eb0e7600ec0bc811f054601a4047816305d606540c487d705ce0afc3dd82790002282c095810d03de0324080844f03fa011433885b7063a0b0451d8280832b047c3dd8279079a04ac65d896f03f9062601d87bb04f20f3412c82e7057e0bac0c4803b0f7609e40008a0b02560434064810105d6113c338918b020a16dc18e86710b2a291c4908a4d133227b43dd82790002282c1e681ef0c06409471b81e50e120654284425985ce1e3c095803b0f7600fc17581e7064e1d0c433848b12de0c740fe867f18da45aa034c1630076047c0bc87cf021a1ddc151812b05d601a441f818880d300ec151803f01920b9c17583510ff21eec13c811f02f21f3c1248a4d13da04343bb8001145a282c095896f01961f140fe804504fe165433883331baa259c05482f1080e187413d90e500d20964747848707ad0b3e13f896682f7188c0bd42c586220f9478b42b1804e0c143e1839907160b8c0bf800f053f494c11c424b9006092a132c81d096507260e487c2843b1f0c14981c985c6019a0bdc19907b104de6f9921c807f032401f811780120a8a064c1170192112c3dd40c18dae224a01fc2a3007605ec3e682eb025604dc01f873b008b047c086817903fa0b8412a85950ce2345c132403f90c60bac46d8137025601140bd803b0f9a0d4418e86af007e0b640e485d5013e34fc06083290cda07f209bc04502f60b4c01d810d063e0bac1a88137063a08740bc811f0e762a2c0fe4137826e062639d81fc826f1874431811f025605e43dd87cd0b2a087c338883f149a293c52887f912ae3a045088dd505e2062413d8407085210c413c8069059e259c09b809f027604e414f83850a0109ee469846d0d6a2eaa0c4c9fb058a100c21488d325a225520bdc2e702db034c0168162810f2854676816c808b00ec151886105d6021c15782e706a2011418b87f311ca05ea022c11f05d6021c157812b022e1eec1ab80a30f9a0b9c1a88179031207f492c86711df2294450880d304f61ad44aa830b056204343d383970e7e0112158ce17056109ee13d87cd02f20d4417582e7010e045c3dd835701460abc0c481fd01a6047c0958ef9149e3a0492c82f505e20c44185846b001e03b40d583590ab6011408685951dea20e21acc6ad1dee3bfc46987f900f90bd617582e7010e045c3dd835701460abc06987eb05ea) (ReplayFast.packedGroup 6 0x1b644e041ab84ca28a2055c7cd10121f143e181ab0f262a1490a80aa83571f142c1884f05b60c620c6c809031a1f120cdc38b0f95063e3e68e931012310c7da8752831b16ac3c98ec2829b0eec0d54141802e047c09586771dba01bc0869159020904ce00b813281e707e487940f180120a0a073c68709dd02f61ef8689017a3b6a04ac14b127e053203dc3a10bcd01d61e8838b091101b61d0909a804b22040cb401b91ee0c5c1c0811905f1005e432886100761eec0368207011e07dc00b80a3004a050401d806d00360a0c0b1836901e5009601d801701460504036801b004a236c4b7807b1eda034c1c1842f01e2070c03a40258282098c04a82a30076005c051826314de006a00bc03b002e218c054401780761eec0368207011e07dc012810d002e039c0c68282802f00ec3dd806d040e0dac0a081fd002e04ac04a8262831b039c151819904c5050601d8141003505863b3877f013e183c086415593220c1a088c5ef0596106462780ef0706088c7e340f38036399c46d842f119a161409581fd00da081c6d6886306ea02a4051866d1fcd01b600d806d01a6098c962896f01e501b600d81550222006c036807b02c5055600d815500f6057611782a282ab006c1418df102c504660e3842d08e9010e30f8042812b218408c803b0f760a8c43182830076081c04782e50bb2006c3a28095202a02241e28fc6812b00ec05481f704de07f40bc81ef01460b2c6c980bb06d6359400b8e191fca1f443e98095133626544ce899f0d02107416e8279190a3a0452a891d142227346c58731092a131c29081550d8a1b0c37c8fb307f505560aa88c107f216342b84155905a377c125411980360446151822f050501b600d88db070201b2079c01b0702399c03d8235039d039e39d801a81c72d2c1a440dd81ba03865a5877a81bb089c2bf82011501025600d842314be0fc4644829702aa05440a5800f0d5e019c3e1858502c101f619f807c81170e2c179407d87ea0f240a8800e80b31e6c0e2404398ca01da020cb9f059a1242016c54d07ad006e430805910ca218c079803b003600240fe80a90c06043407f82cb0bde023c0ef8eab02f200b4035804112f6058c4d580ef040e08a40fb830104a6085c0cd85e88083027c0fe80a90c06043407f82cb03be3aac50a81631356091c103402d82f2180c086808f03be050c01684d3040e0b940fb8301008225ec74d8252808307dc3b4401b80b2002401d808f0036027c02c812b01e607f443180a90cda077c4328eab02f201ac12b80dd008208a41b383090146010c4e98a0b258a26ac086859502ba1c22021c03b00b2219475581df00820d9c05182290612218c095808f01e607f400d825701523314199810d13564b12020c86300b204ac4328eab0076077c04780f303fa006c0358257015219b404a897b1372282c51692c5039207f40bc812b0cda28ec0ef8819013e03740f784830116010c17782ed0146249c28084b100fa01044d5820703ee096a06ec7d1093a28640c7408b9a6e07e41e98ea2808719b40dd80bb002e0b540458dc703ee010a04ac05910c604ac4328eab0076077c04780f303fa006c0358257015219b46628997058a40842df84f901c21f3419583c1078609e469590ef0232055469f87c280370164431803b015203cc0fe81df10ca3aac3a2801b04e600fc11483670612028c07381110129006e02c80f30076218c4328eab001204ac0fe80a90cda023c0ef817901c625444bd89b913a6282c51680dd00de04141708cb3231644f400d810d01460444172401b83fa05e43368a3b03be20640f7810505c2462c89e8e7d0e060434051859304be044410381f704b6006c12980410636479449283d305d903760bc812b03fa02a433681df039206340ea82e501a600b405180dd0d6a110a0e4c0bd07aa33220c6c19703fa05e409580a90cda28ec40c8745011e22dc069881b031a164c3e88fed107a0b44276418d83de0a340dd80a302ba0434154802d042e0634103415d89360e242ca82ff07dd038e0bc8745025607f4336808f03be07bc6628997058a063c8878333204216fc051810d01c212540ae833b0222081c172830108a224944a489cd00de010408282e104b625e44c089f51422206451d80e3098a176a0aec08f01c2265c50a819701b6082c1aa83c10786075c13c815d0e5e1d7c172881b046e1d4c21e84cd047105763e6881b0f8a09fc49d821704361d543cd820681e7016475d805901e6058a06dc1f907a6082a04ac00902f204ac336808f021a057416983330b2a0bfc4f78cc513da275c5058e4509e61c2425e809514021f4428b854880b3218c06d805910ca00ec0ef80a90a161eec13781fd0d7619b470580a305060dbc131405990c20164431803b03be02a404782a310ca1eec15b81c904f20f0c141829504c645fc08642b78452081c5908282852b2c84708820683931f8c0a681c9075206ba0e4cd15249e0ee41de84370522003c03383990762124a04cc67d013105ce0fe80a90cda077c0dd8313088620c41df80af1416122c0538517131a11dc3c984d30c9e376c098894480b3016414141618752125a02cc86102c229644f6803b10ca1eec04788630152036c0fe805902e60ccc8878263021a028c43d9015032d05ce0b08a5913aa26644a9803b10ca1eec04788630152)) (q (ReplayFast.packedGroup 6 0x1ce14e81f90d460cc40398732824f188c25a817a824303f480a817482273be4450867717c103ce1d08da680d30f940348eed091102e615084a5001d023624f843281070e04414842f02aa25546da40318cee22840468a46805b0ddc0dc87ba800f03c4003802d007620240f0402d801200ec00380f1007e12a418487bb06d6028c04180f10f12001c01f84a91012091401689a50fc22a7448488670e862a940188ae4810700ec00380f1007e12a418487bb06d6028c15381328037132c2678b4b23bd001e0048007017200ec13182a30506047c3dd826f08e203dc00d81df055603cc43380a9010619dc24c80a281e71e240f7811f0e4e20ac090807b01e609e42f786170146000420780a9017626e405e85fb220e15142d2401b8172098c1418007054611c436d878900ae00ec197811310ce006c0e3842d1af605340934151823e09e4061c7bb0146439c054401b803623dc0e6838300f2030c042818281871e2440a800f0eaa165c2d1823b09ae213487d87f501860f3a093c7bb024e09e2041c0830f12355c0bd414d81ee111c22e41278152047c05180a521cd04863c48d570242078c09382a1073e20243f0821c824f1e24093828882431e244338d57074201b4586800f02a20a84179839f08d22b943fa845881e7188c07941138f12355c1d0801b08e22d2c0f181c701ee111c0a640f38bea03a403d40b9800e00ec05c81df10ce001205cc03b03fa09bc05c86bb0546098c141800708e2061c3dd811f089e0cbc10380f3015202f4127802d0133047c33887bb03de09e412e800100ba439c8438a4d141607cc28489ed013103ce433800681730a8c1318283000e11c407b8085007607f413787bb023e0e9c2f685e709a617bc08680b903be219c054867f084e366c1038a4d06c627b471b40b985460a0c131847101ee0e9c2f684d30bce3d0c43380b8805b1e2440482450fc20ac43e18a9d02261d0c629802c800f002401d808f0f7607bc08f801f0dee04cc2da8263054609bc141861707ce015c632810d102a003c11e85bd01e6077c155812104f2000420789b923a2115417881ad02ba081c0fb8f931b221dfc17d8a73133626543ec866b02d2321449089a50eba21241f487310d422a1c2f1848b08c20d2c2eb81d7000d0576099861718ca20541f3800f047a16f402b879517023a3402480f504ee179c835818481e70a0c131803b01e609ba090c61707ce05b463282b50692003c586821481e704cc00f83e70c2e00ec0d98c651696121400784d914ee0c3c1a78c7101e902de1d28484803f0054099801f0163002417282d300d603ec40d829301a5007e01d81fd023e005409587bb011e007c0ef8a57040e04ac08f800902f204543e7807f258a005c0e2805080ff47346df8162803f00ec0fe8015011e04cc227811f025619c43dd800902f21f3c10f9189149a293c5238957133203cc740892112d2380c397820703e202ac00f810d00fe4b140cf80d280ff03ec03f401f8f9e087c52689570e5e291c4b48a4f1d0219c48c48dd71baa0b4400f40ab8ce247ac0498c9680ff122c0048179023e04ac33887bb03de027c0b1820d085e477c051847904563c640aa8279057a0f34058836d071a0e4c16e898b042214ec14385010326193202cc53b08fa276c0c840459a023acc6678cbd046d007e2ca8259091e007a00ac03b03fa1eec047811f03de09bc00a81df055601140bc82690f9e31a474c8a4d149e2944529820713323a04508891f05360a8c1318ad106562e040fc80a303763cec05b88bb117a10541d68121217617bc110875f0f39011601d826f011e04cc022826305061d143af89a502c209440d94045802a059c01d87bb05060a8c59081df011e047c10380ab18bd0056131803b02660054134804505ca016416940458076023c00a82690f76057408f81790f9e081c0fe804504f235dc03f418f8846481439c83b71dce0744239407f80fe207c2128df682bb023c134804504f2016c151407f91423be4335807c808b047c0bc8ad502ba081a00ac03b0266023c03f81c9013e09bc022818f04f21d7c4048d61035e355c0b08ea702fe005410383171ab2310c14f894a831f00ec3dd808f023e09245268999157a081c25481b2808b023c8bf8161008a081a0aacd21068e48d203fc03b0266023c0e4809f03fa1eec08f8155035e063c77c8a4d12ae01fc397418f83fa047c338880922fe023c3e68045060a009c01c820703ee057c1e08a7282bf1ce40af875d1aa616f44a5817f0471055601d808f0392027c8bf87bb023e09e41e6815500fe22520aac03b023e1eec13c800112f60434099808f0392027c415844f03fa1f6c022820703ee0a9c05181cf02a9011618b8795031d005e00b8044832b005c0ca4005802e0012084c0170211008e00b8022803b005c00e4247802e27ea11bc0170571089e00b92d28447005c159421b802e1002005c0170015084e00b8d4e8417005c5624201802e084a0b8c01702e1059e00b8166823f005c08f4115802e04520eac0170fed072643b826e835f06bc04a817f072a07220e7c017023e1eec13c83cd03de073c0be88a3057a225452680b103f2255c1c2417d8fb605f20e7c3cd0d0a02dc76d41af835e025492983b8835f0ecc3f281ae83930e641794155807a05520e2c0170f3608dc21e84128387) (ReplayFast.packedGroup 6 0x3ad477b870d0e16175a010c06f0055006e45b8263054a00ec003801500421d7c0bc81df0f76047c0158033006e081c3c28043021a09e480a801b014626e4208841b03f900ce015800705ca0bf41694021854a001c01d8179023e005415581df0f76008401b82070602010c13c801b10ce26e451680a923a2028422d80bd080e22ec45e8415006620ec8b586770082158c85c4043800e00ec0bc801503be1eec08f8001168d00de0158007002a22dc100803b03be1eec08f823517020ff43c7803700860bf40518c63080e03ac13c8049034200044dc904123a207f417881a904ee17bc30b8209018611a41e44041800e005401d811f055645ac5238969149a266433b817903be1eec181835d12be2594020864f0d7622fc0df813d1a79010601d811f002a0aac3dd80d11db500ce00a802b003626e401d8207000e05e40ef87bb023e00cc051821508220d240fe84db04ca1cd4020401b802a00ec0ef87bb023e33b44338d9b0152006c33f81fc8043001c01d8179023e005415581df0f7600ac099801f011e185c1f387cf1d3231a444a84a118ca2b441038a4d14a607c400780af1702255c4cc891f0592028c396837f1e32436424580210bae0d74335839b0d96024c6b940238872206c011404387fa313435380368067042c20b8435067d00ae0158162805b0454022402b80564b12011c015000e37dc011402b8076027c0038179002a077c1418eab00561b64019802d06ce369c05140338db21dac086917b008500b6141802b0db21bdc00380150076047c75581df025600b40548a6114a6247c5278e81149a266433b8179055602f46cc8a73014608c41038301096e116c0508407037e234c4b187f9027900b600a803b03be0a0c755802d04520d9c103820d014500b601d800702f2047c00a82ab03be07bc1418eab0056054c36c82791fa2000405189b90db2185c2f28ce501ee001c8bd8d3f001e234c2b0857b080e219c0c48537041500ae1418007002a04546df401b8152047c00a81df0f76366c530866b0742006c1c583d080370e84092807d091227e41028f7a802b001c01d8015007e006c019802b1b56081c1b4802c8057098c019801b002a00fc01d8059024203f40154059802a00fc019801b06a204cc1f380e2806700ec00d8015007e2ba4134401b802a00fc01d87bb000e006c02c805b00d200cc76f8065005500ce17081fd023e04ac3388179021a095400b85950f9a41d4065881b15da09e401c803280cb006c02d806900b2005401f878d00ca3d2c7a18d7e80cb113c01d87bb000e05e402c872700b604ac00d80690202138c43380ff0152005401f81c1040e041417081fd023e19c40f78279032a41d48438a4d149e291c2c9858d13da25a465f9239222e4084327864d08fa0c9c09c8353076a142410c828503b9016e131803b04de016400d81fd000e005401f81790f76047c22780fd040e00b41b59015240a016c08682790152165430187850002381c33f8a0b145a293483a87091f6627b436286c324720ed202cc01b007607f40038015007e05e408f808f00ca04ac338821f149a291c528895712d2284403481050212462c6d5811f000e05e404787cf026616d43dd820705ca3fac049805880d30054037803e80cb098c01d81330036005401f805b005a057202dc2a7003500ae016820680374b1400a803f050600ec00d80a900ca00ec0fe811f025619c400a803f0f76028c016910f040e27b40418a4d04b9006e433803b03fa047c1418007002a05e43dd808f00d61f3c0438a2d258a00ec3dd808f000e05e4095811f013e035c0fb820703ce1f3c0358133002a00fc1a881070036043402d809c8037005401f842f06a21d3430c801b0119005600a807f12de01fc00f8015025600ec08f81fd0ce2001c0bc881b00d202a4048826b0d6a0d6c5058e17021a1e34827903301a618b42e981a30055024601d811f000e1eec03480a9017a01fc00a881b003e04ac0fe86710e8a05e40f7844f04f2065400083cd00ba12e45268a0b22a202d44f68091021a1e34827909701a60b8407f811d04a2061c04c40918ce216543018e171c6e1c242df86bd0a1206f424681ed025901fe00a873b007607f400a8163085e4b1409587bb023e01fc03280a300d202a4165915102a20f040418eed029e3c846da824102de003a034c867003d01962178fc680b70bc46ea401580761eec00a826305460a0c02d809101fa01940cc806918c603dc36d814c812300ec141801504c60a8c02d8121014603f410386f7000e05e43dd81ef023e113c13c800112a2037c05480bd017612e415e86770d0e1f5c03682ed021a02944b1803d066e024206fc86700b70a0c1518263002a001c01d81790f76047c099808f0c2e0f9c3e78c651696003c06f827900b6081c17281f7112a0f0478440df811e05e408f80df02bb08bc103414da42605ba034c11f10ce02a433b81210846028c0528a670176326c2e087cd13da00e4526897102a901961d0812500ca0f843f6838b073205fc0344125874211a424b84ae802b001c01d81790f76047c0fe801502e20a0c13182a301fa049413c92050146219c0a680a8824b098c15180fd03fa047c00083cd1416219c054867f22a212e405180af070603bc80a810d009616543018f1d024905560af8297046505368a883c1031d))) (q (q (ReplayFast.packedGroup 6 0x98c01d800b064600540788033014e04345908207000e09bc404808f0fb21f6c3e680ad089e02a400f86770e8a20ac06680e3007207f42b0827906661aec30189e913de33144f68421083e29544b489d7141605f41fc8d8b144a2304326870312c601c428f81bd08fe11ea00fc03b00a20414012803b006a028c00f81df0052014406a8207002a03c4063808f010e00bc13c810d014e1dfc01b87cd01a100de01d810d01e220243e18265216202dc01b4051804200ec00a802901e201b4053810d074200d406380a3003e077c04780378076002c37b812b04de03c45908087040e09e43bf83c7081e034400583230efe0dc4078880901060b8c1cc882b0f9a1f643e28051079219ac45280bb149a05f44ea915c806b04ac1318029003e03c40798623049a01ec26d84d901da03a4924817b0e9e03c440a812b010e38bc92f8445058d00a601d801f03be0054002402182560a8a00fc12b0546005407880ad006a23dc043801f00ba00a42548021023200da01ac03b0016005405480f103fa19fc06b810d014e180c05080350f9a04da050c0ad01e212a4021893f01ba0284052809c81af00cc07840d5964203c205dc00b07b602ea068cb91001502ee0da8c4a813702ec1dc83b70296461204acdf70039018e03681250112026c14880631c4e1572043c08701360252067c02d000202e4651846900c605fa04ac095019e021a01cc09900720c140aa40cd815a0172016c425052e0332004c009005900060ab8000800f001c08d402980520002066d19d0001032e6358000818b031400040c9943e0002063c0f90001030e69c8000817f347c00040bd821e000205dc3ed000102d669a8000816333ac00040ad86f20002052c3f7000102860668000813b0ce4000409b87d6000204cc3e30001024e1bd800081230df4000408d87220002043c469010e0002045c7cd0319021e04a80bf01720b8c2a14045808a000203cc4ad00c720741cc8aa4808b3f141748d111d7203bc678804480bb0004071881309b61b5c6ee806300ba03d42918a2a806f203449f88528043000403c801f11ee0c3c18a808508d2019c16b803708ce003c1c782f7004203541074079800200a447b81cd00f20214390839d08d249bc18a8122810b0e8c140408385e60f440bb8a6280ff000491a834280e7016c1178088809300041bd82351a3e2e042de804903f603d2034c4d3074e031a032c8110362284a031c00106f20d2c67585ed085a29da02ec1592419016e000837907fe0f14675834901ea2074753405982d60002028c0c900a2019c145828f0776003a028c0c9028a38bc0a440458002287c67e823b0136031462c404380020de401a826501c10106000837b045900d6000837904ca2d2c1a181db136a0d2451c823b001e00d40d3808a805f1e4c4d2823b005e35842668035007e0e941dd818d079202b40c0893e807f000411a837b080900de47b81c7074a0b5a019c0010f260de41ff8d61068200bc2668035068500ae1368000804710348d84021810a0e8c6fc82f6803f000447b837900c6072c1cf8a2b08ca2d2a00dc8690001005e1cc8586802b21ac00040078642000600a802b0e8a00ec3dd81df000200fc1148367040e028c5c0800704e6098a003c03b002a1eec0008229040e00fc01581df06ce028c5c08007028604341a88179023e0aac0f78279003604ac0e08133011e0b4c3e78c69002e2934523862f12ae266449080730e5e1cb47c381f1091e118413084071d95006e01d87bb002a00041148207007e00ac0ef836705cd000601080d3006600ec01180a90f76001c00a8021032e047c0ef801b04de04ac33b8fbd0176028c05782ab22d6294c48f8001003e05e401586d90486188c3008127040e06740258301146a04ba019c02101a600ec0fe8015000e045401180a90f7600840cb811f03be006c137812b0cee3ef405d80a30002007c0bc82ab0056090c693810d199e48cc0f24001803e00ec01081970056006c137812b000e05e400a81df0f76047c13c8001081226e47dd8207057e008c05486771f7a02ec0518033024e034a011c867003f0084069803b004609e400a81df0f76001c0bc811f011e3a64103801f0266008400d826f005633940e186170db20f9c10187190bca03b43a5875103b207fa011c03b023e008400a81df0f76001c0bc808f1d32081c099801b04de00ac01182d301f6034a011c03b003609bc095811f000e05e404787cf002a077c010819704ce04ec3dd8c69149a2664529891f1b820594155827b148e248413e840901b6268c4ab8ad11d32007c37b802b0e8a0e144b18973037e04fc081833c804300ec00d826f0256001c0bc811f002a0aac0ef87bb03de00ac010802304f200044dc806f04f6041443380a922d619dc05e8481148e12e402e80a3124225a405a81c104fa081c18081e908b600cc37b81bf12c20c6c1b686c70a3a1932011c023005500ce015803b003609bc00a8007022a0142010c03b003609bc09980b10076047c00a82ab0f76023c0ef800702f231a45268999065a02bc4ab87cf003e04cc00d826f00561cb42458021087200ca010c0150076077c00381790f76047c0478c69149a255c3e7872d0916006c137801f0556266419680af004200ac3a28e9904a2081c09982791036485c0198edd2162101c16787ca8067) (ReplayFast.packedGroup 6 0x1bc6868105022a350409880ca80070014003800b00760034000881b011e00941038279000602243aa800f12de077c7078a53123e159c0cb806f002649aa007c007001600ec00b4003800a0034005803b000e007c13c8001116e023c3e7802505ca081c001896f03be383c1e38b09149e294c740891f1cd6159c2c48569032e003c0518371004609ec276400f800e00ec002800d103609c4012820712de077c1808637012228c400e86df001e101c26885870a5e115c90b8ddd035a0d1406281288007001c01d800b000204ac04781fd043e291c4b4800301a6001c0058005001a00ec000808f0f9e04ac0fe867104f20094103821f148e25a4001819709f6077c16c80151036134c1548a0103a6145c3e28c97048e154435a80670fde3bdc16182af08be039404e815b23c5000e01d8005001a206c0378223138a2bb408488c7022a145c0588d75140100061518007001600ec002800d0032000c0fe802500020224086808f002a02a433b91591cc60414063805b00510066002800d0076001c0058001021a00640478025040e008406781df00c600ac0828407002a02a48ac866b00660ad40c580b90b8e0f0401340218076001c0058001002f043404781fd151600540544001801a00ec1378001000607f413181990365000e002803b000e002c191826f011e1f3c01282e5040e087c33886bb1a2e29345168957002a02a40188c9701563ce4073872f092a147c0f581f513ba000c09a8052800300ec003800b0032023c0128207002a00040ef80210056101c00b818b0b8e0f04013808519aa0a4414c846900e9009e006881f001a001401382972196066c3e580d905c631e40ea40178076003421a82b5010a134440e859f002d00ae002803b001a001c0058025040e0c04172808f00561fe46318ed70782118a015c09b073a268414b80b880430014005800d00760c8c0038025040e005400081df060202a400c826f011e1f3c17281fd243a29345278a5312fa3a0448f8ec91cd6098c3fc88030552085c01082ad031630dc2534021801a0014269806920b606ac113807c800300340028019019e00b4000822700fa098a00cc005004a0b9400a802b003200ec00a802b04de098c003800b007602a4047810d151607f40128279040e00840ef840f078e171c1a8818b06e20cd40514021800a003403980208057098c01d826f002a00bc015827905460014006803b000e002c054808f0f9e460c52689ed12ae19dc01282e5040e066480a81fd0222028c35d8c9b0b7e013c0db80b3092a017a017c007001a00ec005827904de023c012820703be103c1e385c703160dc4051901504c500ae01d801504de098c006803b00da06cc0068005015a010c0718227072a0fd2012c01b0016001c01d800d005604ac0478025002a02a433b802f021a2a2c731915903fa17bc08280c10db2333c77b402f80760054054802f011d0096005800700760034002808f0056206c0958025002a02a433b88a1149a255c4f6802f021a0b4c0538a8b1cc6456480085c503fa17bc063810503ce02bc4b780c1011a1b6404e821b00c2084a017c00d0076001c015881b028236f4069402b803600ec005802b011e005405486770546001c005803b001a02a4020810d22b2398c0828b81018d00ae003803b0016023c015810d005e00540548a8b03fa00cc151800d00760ad405e403380f20032017c2a3000e002c01d800d005604340478015017e02f405481a51516318c0fe802f00920162017c00d00f20892015c00d00820a8a012c007001600ec3e7801b011d007e3a2800d82c6006c002803b00d609a4095800d002a006601d800b000e023c05480a71cad003696280050076002c0038019040e003404082690256023c3e7806b003e077c015861f008e0094054867711424624527848b1d02113428a402580760064103800d04d21b6430f84e518ca1664192400d800a001c191803b0016007c0ef830104d204ac04f808f10ee1f3c03581fd022a19c410f800d149e294c740891f25ae14fc73587f90ffa164c15d8d0d009a101c13c83c708ad006601d8269004a4b14017809300ee110400c402f887e030a012d2c5000a00ec00f81151b7e09a200fc1630036001c002803b00160a0c0958ae903fa19c421780b5011e01ac10f8a5123122844245801f01024b140058007007604ac33880ef01ee028c0238d3f11a61ad42f185df1fba1444086401f800e002c002803b00d6023c141812b15d207f43389189091602d421780ad093e2a6496280f5045601fa003c373000b006c08b800b00760054054801f0cee0014003810d014e009408285f31c450096005803b002a023c00f8025000a001c086802f014e02a433b80f100ca228452689ed0b7e00a4063402f8076002c05481fd022634c4199400780aa00ec01280f1007e1e4c00f8015202a015c26980a3018e376c0b986b504ea35ec07a4005807600940ef801501e2001c5908005040e022c08680a7005e00a4131402f8076002c191808f0efe005400286f70fb202a400f867701e220ac05180c706e200f42df89e713de05f44eb915c805300ec04880c9028e0112012c00b0076009400a80a9003e19dc4508a4d13da002c01d80150152007c33b808f01e22c84019804b021a029c19985bf0b8a07f42f780c7015e4322012c0f1000e)) (q (ReplayFast.packedGroup 2 0x101c00184390316171c1e0843d0876206c09581d3047e1f141de82470021003e002800d000200244b7800310360252004c00d0076001c005808f0f9e00040958003002a02a433b88a1148e25a440d800f002600240694013801a000c0008025013200b4214826b09463bb463e400f801a00ec00281fd0256) (ReplayFast.packedGroup 1 0xd800d000a00940008003001e333c0039217012e134404440078016001c006803b000a023c000800912de077c0128207001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469673 : (runProg 6 (evenMask 217) (s2469673,get4 s2469673 0) p2469673).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z970 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1310 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h58 h59 h64 h117 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2469673 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2814,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z873,Z3739,Z873,Z873⟩,⟨Z1531,Z4133,Z1531,Z1531⟩,Z2233⟩,⟨⟨(R u71 Z310 71),(R u59 (R u57 Z3015 57) 59),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1005,Z3924,Z1005,Z1005⟩,(R (R Z1661 u41 41) u49 49),Z2342⟩,⟨⟨Z527,Z3316,Z527,Z527⟩,⟨Z1181,Z3994,Z1181,Z1181⟩,Z1837,(R Z2456 u64 64)⟩,⟨⟨(R u70 Z677 70),Z3514,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1406,Z4063,Z1406,Z1406⟩,(R u71 Z2002 71),Z2664⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u117 Z2846 117),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,Z3787,Z911,Z911⟩,⟨Z1560,Z4152,Z1560,Z1560⟩,Z2255⟩,⟨⟨(R u1 Z373 1),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1063 6),Z3944,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1716,Z2367⟩,⟨⟨Z570,Z3341,Z570,Z570⟩,⟨Z1269,Z4012,Z1269,Z1269⟩,(R (R Z1877 u5 5) u53 53),Z2485⟩,⟨⟨(R u71 Z726 71),Z3572,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1423,Z4080,Z1423,Z1423⟩,Z2043,Z2686⟩⟩,⟨⟨⟨Z163,Z2891,Z163,Z163⟩,⟨Z947,Z3864,Z947,Z947⟩,Z1579,Z2272⟩,⟨⟨Z446,(R (R Z3235 u61 61) u64 64),Z446,Z446⟩,⟨(R u70 Z1100 70),Z3960,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1754,Z2389⟩,⟨⟨Z607,Z3403,Z607,Z607⟩,⟨Z1354,Z4029,Z1354,Z1354⟩,(R u6 Z1921 6),(R u122 Z2587 122)⟩,⟨⟨Z763,Z3619,Z763,Z763⟩,⟨Z1481,Z4098,Z1481,Z1481⟩,(R (R Z2140 u41 41) u58 58),(R u117 Z2742 117)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 (R u121 Z2977 121) 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z982,Z3900,Z982,Z982⟩,Z1623,(R Z2324 u105 105)⟩,⟨⟨Z478,Z3297,Z478,Z478⟩,⟨(R u71 Z1146 71),Z3978,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1798,Z2419⟩,⟨⟨(R u6 Z641 6),Z3469,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1384,Z4046,Z1384,Z1384⟩,Z1958,Z2648⟩,⟨⟨(R u65 Z824 65),Z3688,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1506,Z4115,Z1506,Z1506⟩,Z2205,(R u117 Z2780 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u117 Z2833 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z884,Z3758,Z884,Z884⟩,⟨Z1535,Z4138,Z1535,Z1535⟩,Z2237⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u122 Z3089 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1032,Z3928,Z1032,Z1032⟩,(R (R Z1687 u105 105) u113 113),Z2348⟩,⟨⟨Z551,Z3320,Z551,Z551⟩,⟨Z1193,Z3998,Z1193,Z1193⟩,Z1844,(R Z2461 u64 64)⟩,⟨⟨(R u7 Z688 7),Z3522,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1410,Z4067,Z1410,Z1410⟩,Z2011,Z2674⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2857,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,Z3823,Z924,Z924⟩,⟨Z1564,Z4157,Z1564,Z1564⟩,Z2259⟩,⟨⟨(R u65 Z399 65),(R (R Z3183 u58 58) u61 61),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1073 6),Z3948,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1722,Z2376⟩,⟨⟨Z576,Z3372,Z576,Z576⟩,⟨Z1286,Z4016,Z1286,Z1286⟩,(R u117 Z1884 117),Z2553⟩,⟨⟨(R u71 Z732 71),Z3593,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1449 u25 25),Z4084,(R Z1449 u25 25),(R Z1449 u25 25)⟩,Z2051,Z2690⟩⟩,⟨⟨⟨Z189,Z2902,Z189,Z189⟩,⟨Z952,Z3874,Z952,Z952⟩,Z1584,Z2276⟩,⟨⟨Z454,Z3257,Z454,Z454⟩,⟨Z1110,Z3964,Z1110,Z1110⟩,Z1772,Z2394⟩,⟨⟨Z613,Z3424,Z613,Z613⟩,⟨(R (R Z1371 u89 89) u123 123),Z4033,(R (R Z1371 u89 89) u123 123),(R (R Z1371 u89 89) u123 123)⟩,Z1926,(R Z2617 u49 49)⟩,⟨⟨Z777,Z3635,Z777,Z777⟩,⟨Z1486,Z4102,Z1486,Z1486⟩,Z2154,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u122 (R u121 Z2981 121) 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z987,Z3906,Z987,Z987⟩,Z1628,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z504,Z3302,Z504,Z504⟩,⟨(R u71 Z1153 71),Z3982,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1815,Z2424⟩,⟨⟨(R u6 Z648 6),Z3479,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1388,Z4050,Z1388,Z1388⟩,(R u7 Z1968 7),Z2652⟩,⟨⟨Z847,Z3707,Z847,Z847⟩,⟨Z1511,Z4120,Z1511,Z1511⟩,(R (R Z2220 u105 105) u123 123),(R u117 Z2784 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2837,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z895,Z3762,Z895,Z895⟩,⟨Z1539,Z4143,Z1539,Z1539⟩,Z2241⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u122 Z3093 122),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u117 Z1039 117),Z3935,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1698,Z2358⟩,⟨⟨Z555,Z3325,Z555,Z555⟩,⟨Z1200,Z4002,Z1200,Z1200⟩,Z1849,Z2470⟩,⟨⟨(R u7 Z697 7),Z3546,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1415,Z4071,Z1415,Z1415⟩,Z2023,Z2678⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z929,Z3829,Z929,Z929⟩,⟨Z1569,Z4165,Z1569,Z1569⟩,Z2264⟩,⟨⟨Z424,(R u122 Z3197 122),Z424,Z424⟩,⟨Z1079,Z3952,Z1079,Z1079⟩,Z1733,Z2380⟩,⟨⟨Z580,Z3378,Z580,Z580⟩,⟨(R (R Z1294 u25 25) u58 58),Z4020,(R (R Z1294 u25 25) u58 58),(R (R Z1294 u25 25) u58 58)⟩,(R u117 Z1892 117),(R (R Z2565 u49 49) u58 58)⟩,⟨⟨Z746,Z3610,Z746,Z746⟩,⟨(R (R Z1454 u25 25) u61 61),Z4089,(R (R Z1454 u25 25) u61 61),(R (R Z1454 u25 25) u61 61)⟩,Z2061,Z2694⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2908,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z972,Z3878,Z972,Z972⟩,Z1608,(R Z2300 u61 61)⟩,⟨⟨Z463,(R Z3262 u123 123),Z463,Z463⟩,⟨(R u7 Z1120 7),Z3968,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1778,Z2410⟩,⟨⟨Z622,Z3433,Z622,Z622⟩,⟨Z1375,Z4037,Z1375,Z1375⟩,(R u70 Z1941 70),Z2639⟩,⟨⟨Z787,Z3652,Z787,Z787⟩,⟨Z1491,Z4106,Z1491,Z1491⟩,(R u122 Z2160 122),Z2765⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u59 (R u57 Z3001 57) 59),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z995,Z3910,Z995,Z995⟩,Z1636,Z2332⟩,⟨⟨Z512,Z3307,Z512,Z512⟩,⟨Z1163,Z3986,Z1163,Z1163⟩,Z1824,Z2432⟩,⟨⟨(R u70 Z661 70),Z3498,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1392,Z4054,Z1392,Z1392⟩,Z1979,Z2656⟩,⟨⟨Z854,Z3713,Z854,Z854⟩,⟨Z1516,Z4124,Z1516,Z1516⟩,Z2224,(R u117 Z2788 117)⟩⟩⟩,⟨⟨⟨⟨Z35,Z2841,Z35,Z35⟩,⟨Z899,Z3780,Z899,Z899⟩,⟨Z1547,Z4147,Z1547,Z1547⟩,Z2251⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3098,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u117 Z1048 117),Z3940,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1705,Z2362⟩,⟨⟨Z562,Z3333,Z562,Z562⟩,⟨Z1210,Z4008,Z1210,Z1210⟩,Z1854,Z2481⟩,⟨⟨(R u71 Z717 71),Z3566,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1419,Z4076,Z1419,Z1419⟩,Z2034,Z2682⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2883 u64 64),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z937,Z3860,Z937,Z937⟩,Z1573,Z2268⟩,⟨⟨Z434,(R u59 Z3228 59),Z434,Z434⟩,⟨(R u70 Z1093 70),Z3956,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1744,Z2384⟩,⟨⟨Z596,Z3385,Z596,Z596⟩,⟨(R Z1316 u89 89),Z4024,(R Z1316 u89 89),(R Z1316 u89 89)⟩,(R u6 Z1909 6),Z2580⟩,⟨⟨Z755,Z3615,Z755,Z755⟩,⟨(R (R Z1477 u89 89) u125 125),Z4093,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2130,Z2699⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u122 (R u121 Z2973 121) 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z976,Z3883,Z976,Z976⟩,(R Z1612 u64 64),Z2306⟩,⟨⟨Z472,Z3293,Z472,Z472⟩,⟨(R u7 Z1130 7),Z3974,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1786,Z2414⟩,⟨⟨(R Z630 u69 69),Z3439,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1379,Z4041,Z1379,Z1379⟩,(R u70 Z1949 70),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R u1 Z795 1),Z3658,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1496,Z4111,Z1496,Z1496⟩,Z2170,Z2770⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u59 (R u57 Z3011 57) 59),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1001,Z3918,Z1001,Z1001⟩,Z1640,Z2336⟩,⟨⟨Z521,Z3311,Z521,Z521⟩,⟨Z1172,Z3990,Z1172,Z1172⟩,Z1830,Z2437⟩,⟨⟨(R u70 Z670 70),Z3508,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1402,Z4059,Z1402,Z1402⟩,(R u71 Z1994 71),Z2660⟩,⟨⟨Z863,Z3722,Z863,Z863⟩,⟨Z1522,Z4129,Z1522,Z1522⟩,Z2228,Z2806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2815,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3746,Z875,Z875⟩,⟨Z1532,Z4134,Z1532,Z1532⟩,Z2234⟩,⟨⟨(R u71 Z311 71),Z3052,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1006,Z3925,Z1006,Z1006⟩,(R u65 Z1670 65),Z2343⟩,⟨⟨Z528,Z3317,Z528,Z528⟩,⟨Z1184,Z3995,Z1184,Z1184⟩,Z1838,(R Z2458 u64 64)⟩,⟨⟨(R u70 Z679 70),Z3515,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1407,Z4064,Z1407,Z1407⟩,(R u71 Z2003 71),Z2665⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u117 Z2847 117),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z919,Z3816,Z919,Z919⟩,⟨Z1561,Z4154,Z1561,Z1561⟩,Z2256⟩,⟨⟨(R u1 Z379 1),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1067 6),Z3945,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1718,Z2368⟩,⟨⟨Z571,Z3351,Z571,Z571⟩,⟨Z1280,Z4013,Z1280,Z1280⟩,Z1879,Z2486⟩,⟨⟨(R u71 Z727 71),Z3575,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1424,Z4081,Z1424,Z1424⟩,Z2045,Z2687⟩⟩,⟨⟨⟨Z164,Z2896,Z164,Z164⟩,⟨Z949,Z3866,Z949,Z949⟩,Z1581,Z2273⟩,⟨⟨Z448,Z3245,Z448,Z448⟩,⟨(R u70 Z1102 70),Z3961,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1768,Z2390⟩,⟨⟨Z609,Z3415,Z609,Z609⟩,⟨Z1356,Z4030,Z1356,Z1356⟩,(R u6 Z1923 6),(R Z2590 u113 113)⟩,⟨⟨Z771,Z3620,Z771,Z771⟩,⟨Z1482,Z4099,Z1482,Z1482⟩,(R (R Z2141 u41 41) u58 58),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R u122 (R u121 Z2978 121) 122),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z983,Z3901,Z983,Z983⟩,Z1624,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z495,Z3298,Z495,Z495⟩,⟨(R u71 Z1148 71),Z3979,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1799,Z2420⟩,⟨⟨(R u6 Z642 6),Z3470,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1385,Z4047,Z1385,Z1385⟩,(R u7 Z1962 7),Z2649⟩,⟨⟨(R u65 Z830 65),Z3689,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1508,Z4116,Z1508,Z1508⟩,Z2214,(R u117 Z2781 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u117 Z2834 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z886,Z3759,Z886,Z886⟩,⟨Z1536,Z4139,Z1536,Z1536⟩,Z2238⟩,⟨⟨Z315,(R u122 Z3090 122),Z315,Z315⟩,⟨(R u117 Z1034 117),Z3932,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1693,Z2351⟩,⟨⟨Z552,Z3321,Z552,Z552⟩,⟨Z1194,Z3999,Z1194,Z1194⟩,Z1846,Z2464⟩,⟨⟨(R u7 Z691 7),Z3524,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1411,Z4068,Z1411,Z1411⟩,Z2016,Z2675⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2859,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z925,Z3825,Z925,Z925⟩,⟨Z1565,Z4162,Z1565,Z1565⟩,Z2260⟩,⟨⟨(R u65 Z405 65),(R (R Z3184 u58 58) u64 64),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1074 6),Z3949,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1725,Z2377⟩,⟨⟨Z577,Z3373,Z577,Z577⟩,⟨(R (R Z1291 u25 25) u58 58),Z4017,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,(R u117 Z1886 117),Z2560⟩,⟨⟨Z735,Z3596,Z735,Z735⟩,⟨(R (R Z1450 u25 25) u61 61),Z4086,(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩,Z2054,Z2691⟩⟩,⟨⟨⟨Z190,Z2904,Z190,Z190⟩,⟨Z963,Z3875,Z963,Z963⟩,Z1585,Z2280⟩,⟨⟨Z457,(R (R Z3258 u123 123) u125 125),Z457,Z457⟩,⟨(R u7 Z1113 7),Z3965,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1774,Z2396⟩,⟨⟨Z616,Z3425,Z616,Z616⟩,⟨(R (R Z1372 u89 89) u123 123),Z4034,(R (R Z1372 u89 89) u123 123),(R (R Z1372 u89 89) u123 123)⟩,(R u70 Z1935 70),Z2626⟩,⟨⟨Z781,Z3641,Z781,Z781⟩,⟨Z1487,Z4103,Z1487,Z1487⟩,(R u122 Z2155 122),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u122 (R u121 Z2982 121) 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z991,Z3907,Z991,Z991⟩,Z1633,Z2329⟩,⟨⟨Z506,Z3304,Z506,Z506⟩,⟨(R u71 Z1155 71),Z3983,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1820,Z2425⟩,⟨⟨(R u6 Z650 6),Z3483,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1389,Z4051,Z1389,Z1389⟩,(R u7 Z1974 7),Z2653⟩,⟨⟨Z849,Z3708,Z849,Z849⟩,⟨Z1512,Z4121,Z1512,Z1512⟩,(R Z2221 u123 123),(R u117 Z2785 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2838,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z896,Z3763,Z896,Z896⟩,⟨Z1541,Z4144,Z1541,Z1541⟩,Z2242⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u122 Z3094 122),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1041,Z3936,Z1041,Z1041⟩,Z1699,Z2359⟩,⟨⟨Z557,Z3327,Z557,Z557⟩,⟨Z1202,Z4003,Z1202,Z1202⟩,Z1850,Z2473⟩,⟨⟨(R u7 Z701 7),Z3550,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1416,Z4073,Z1416,Z1416⟩,Z2025,Z2679⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2880 u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z931,Z3830,Z931,Z931⟩,⟨Z1570,Z4166,Z1570,Z1570⟩,Z2265⟩,⟨⟨Z425,Z3198,Z425,Z425⟩,⟨(R u70 Z1086 70),Z3953,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1741,Z2381⟩,⟨⟨Z584,Z3380,Z584,Z584⟩,⟨(R Z1295 u58 58),Z4021,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u117 Z1895 117),(R Z2567 u58 58)⟩,⟨⟨Z749,Z3611,Z749,Z749⟩,⟨Z1462,Z4090,Z1462,Z1462⟩,Z2062,Z2695⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2909,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z973,Z3879,Z973,Z973⟩,(R Z1609 u64 64),(R (R Z2301 u41 41) u61 61)⟩,⟨⟨Z468,(R (R Z3263 u123 123) u125 125),Z468,Z468⟩,⟨(R u7 Z1124 7),Z3971,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1780,Z2411⟩,⟨⟨Z625,Z3434,Z625,Z625⟩,⟨Z1376,Z4038,Z1376,Z1376⟩,(R u70 Z1944 70),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z789,Z3653,Z789,Z789⟩,⟨Z1492,Z4107,Z1492,Z1492⟩,(R u122 Z2162 122),Z2766⟩⟩,⟨⟨⟨(R u7 Z297 7),(R u59 (R u57 Z3002 57) 59),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z998,Z3912,Z998,Z998⟩,Z1637,Z2333⟩,⟨⟨Z513,Z3308,Z513,Z513⟩,⟨Z1165,Z3987,Z1165,Z1165⟩,Z1825,Z2433⟩,⟨⟨(R u70 Z664 70),Z3500,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1393,Z4055,Z1393,Z1393⟩,(R u71 Z1988 71),Z2657⟩,⟨⟨Z856,Z3715,Z856,Z856⟩,⟨Z1517,Z4125,Z1517,Z1517⟩,Z2225,Z2791⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u117 Z2843 117),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z900,Z3782,Z900,Z900⟩,⟨Z1549,Z4149,Z1549,Z1549⟩,Z2252⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3103 u123 123),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R Z1051 u69 69),Z3941,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1707,Z2363⟩,⟨⟨Z563,Z3335,Z563,Z563⟩,⟨Z1212,Z4009,Z1212,Z1212⟩,Z1857,Z2482⟩,⟨⟨(R u71 Z720 71),Z3568,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1420,Z4077,Z1420,Z1420⟩,Z2035,Z2683⟩⟩,⟨⟨⟨Z141,(R Z2884 u64 64),Z141,Z141⟩,⟨Z939,Z3861,Z939,Z939⟩,Z1575,Z2269⟩,⟨⟨Z437,(R u59 Z3229 59),Z437,Z437⟩,⟨(R u70 Z1095 70),Z3957,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1745,Z2385⟩,⟨⟨Z599,Z3386,Z599,Z599⟩,⟨Z1322,Z4025,Z1322,Z1322⟩,(R u6 Z1912 6),(R u122 Z2581 122)⟩,⟨⟨Z758,Z3616,Z758,Z758⟩,⟨(R Z1478 u125 125),Z4094,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2132,(R u117 Z2729 117)⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u122 (R u121 Z2974 121) 122),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z977,Z3896,Z977,Z977⟩,(R Z1613 u64 64),Z2311⟩,⟨⟨Z473,Z3294,Z473,Z473⟩,⟨(R u71 Z1139 71),Z3975,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1789,Z2415⟩,⟨⟨Z633,Z3441,Z633,Z633⟩,⟨Z1380,Z4042,Z1380,Z1380⟩,(R u70 Z1950 70),(R Z2645 u123 123)⟩,⟨⟨(R u1 Z798 1),Z3661,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1497,Z4112,Z1497,Z1497⟩,(R Z2192 u41 41),Z2771⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u59 (R u57 Z3012 57) 59),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1002,Z3919,Z1002,Z1002⟩,(R u1 Z1644 1),Z2339⟩,⟨⟨Z522,Z3312,Z522,Z522⟩,⟨Z1174,Z3991,Z1174,Z1174⟩,Z1832,Z2439⟩,⟨⟨(R u70 Z673 70),Z3509,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1403,Z4060,Z1403,Z1403⟩,(R u71 Z1997 71),Z2661⟩,⟨⟨Z868,Z3733,Z868,Z868⟩,⟨Z1523,Z4130,Z1523,Z1523⟩,Z2229,Z2811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z2829 u53 53),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3754,Z878,Z878⟩,⟨Z1533,Z4136,Z1533,Z1533⟩,Z2235⟩,⟨⟨(R u71 Z312 71),(R u59 Z3062 59),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1009,Z3926,Z1009,Z1009⟩,(R u65 Z1673 65),Z2345⟩,⟨⟨Z540,Z3318,Z540,Z540⟩,⟨Z1186,Z3996,Z1186,Z1186⟩,Z1839,(R Z2459 u64 64)⟩,⟨⟨Z682,Z3517,Z682,Z682⟩,⟨Z1408,Z4065,Z1408,Z1408⟩,(R u71 Z2004 71),Z2666⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2849,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z921,Z3818,Z921,Z921⟩,⟨Z1562,Z4155,Z1562,Z1562⟩,Z2257⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R (R (R Z3181 u58 58) u61 61) u64 64),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,⟨(R u6 Z1069 6),Z3946,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1720,Z2369⟩,⟨⟨Z574,Z3352,Z574,Z574⟩,⟨Z1281,Z4014,Z1281,Z1281⟩,Z1880,Z2487⟩,⟨⟨(R u71 Z729 71),Z3589,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1427,Z4082,Z1427,Z1427⟩,Z2048,Z2688⟩⟩,⟨⟨⟨Z187,Z2898,Z187,Z187⟩,⟨Z950,Z3868,Z950,Z950⟩,Z1582,Z2274⟩,⟨⟨Z450,Z3246,Z450,Z450⟩,⟨(R u70 Z1103 70),Z3962,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1769,Z2392⟩,⟨⟨Z610,Z3417,Z610,Z610⟩,⟨Z1365,Z4031,Z1365,Z1365⟩,(R u6 Z1924 6),Z2594⟩,⟨⟨Z772,Z3629,Z772,Z772⟩,⟨Z1484,Z4100,Z1484,Z1484⟩,(R (R Z2142 u41 41) u58 58),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u122 (R u121 Z2979 121) 122),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z984,Z3902,Z984,Z984⟩,Z1626,(R Z2326 u125 125)⟩,⟨⟨Z500,Z3299,Z500,Z500⟩,⟨(R u71 Z1150 71),Z3980,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1810,Z2421⟩,⟨⟨(R u6 Z644 6),Z3472,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1386,Z4048,Z1386,Z1386⟩,(R u7 Z1965 7),Z2650⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3690,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,⟨Z1509,Z4117,Z1509,Z1509⟩,(R (R Z2217 u105 105) u123 123),(R u117 Z2782 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u117 Z2835 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z892,Z3760,Z892,Z892⟩,⟨Z1537,Z4140,Z1537,Z1537⟩,Z2239⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u122 Z3091 122),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1035,Z3933,Z1035,Z1035⟩,Z1695,Z2356⟩,⟨⟨Z553,Z3323,Z553,Z553⟩,⟨Z1196,Z4000,Z1196,Z1196⟩,Z1847,Z2467⟩,⟨⟨(R u7 Z694 7),Z3531,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1413,Z4069,Z1413,Z1413⟩,Z2019,Z2676⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z926,Z3827,Z926,Z926⟩,⟨Z1566,Z4163,Z1566,Z1566⟩,Z2261⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R u122 Z3195 122),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1076 6),Z3950,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1727,Z2378⟩,⟨⟨Z578,Z3375,Z578,Z578⟩,⟨(R (R Z1292 u25 25) u58 58),Z4018,(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,Z1889,(R (R Z2562 u49 49) u58 58)⟩,⟨⟨Z739,Z3602,Z739,Z739⟩,⟨(R (R Z1451 u25 25) u61 61),Z4087,(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩,Z2059,Z2692⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2906,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z964,Z3876,Z964,Z964⟩,Z1586,(R (R Z2297 u41 41) u61 61)⟩,⟨⟨Z459,(R (R Z3259 u123 123) u125 125),Z459,Z459⟩,⟨(R u7 Z1116 7),Z3966,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1775,Z2404⟩,⟨⟨Z618,Z3427,Z618,Z618⟩,⟨(R Z1373 u123 123),Z4035,(R Z1373 u123 123),(R Z1373 u123 123)⟩,(R u70 Z1938 70),Z2627⟩,⟨⟨Z784,Z3644,Z784,Z784⟩,⟨Z1488,Z4104,Z1488,Z1488⟩,(R u122 Z2157 122),Z2753⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u122 Z2998 122),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z992,Z3908,Z992,Z992⟩,Z1634,Z2330⟩,⟨⟨Z507,Z3305,Z507,Z507⟩,⟨(R u71 Z1156 71),Z3984,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1822,Z2427⟩,⟨⟨(R u6 Z651 6),Z3491,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1390,Z4052,Z1390,Z1390⟩,(R u7 Z1976 7),Z2654⟩,⟨⟨Z850,Z3710,Z850,Z850⟩,⟨Z1513,Z4122,Z1513,Z1513⟩,(R (R Z2222 u105 105) u123 123),(R u117 Z2786 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2839,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z897,Z3776,Z897,Z897⟩,⟨Z1543,Z4145,Z1543,Z1543⟩,Z2243⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3095,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u117 Z1043 117),Z3937,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1701,Z2360⟩,⟨⟨Z558,Z3328,Z558,Z558⟩,⟨Z1204,Z4004,Z1204,Z1204⟩,Z1851,Z2479⟩,⟨⟨(R u7 Z706 7),Z3563,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1417,Z4074,Z1417,Z1417⟩,Z2028,Z2680⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2881 u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z933,Z3854,Z933,Z933⟩,⟨Z1571,Z4167,Z1571,Z1571⟩,Z2266⟩,⟨⟨Z431,(R Z3208 u125 125),Z431,Z431⟩,⟨(R u70 Z1089 70),Z3954,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1742,Z2382⟩,⟨⟨Z587,Z3382,Z587,Z587⟩,⟨(R u122 Z1308 122),Z4022,(R u122 Z1308 122),(R u122 Z1308 122)⟩,(R Z1900 u69 69),(R u122 Z2578 122)⟩,⟨⟨Z751,Z3613,Z751,Z751⟩,⟨Z1468,Z4091,Z1468,Z1468⟩,Z2117,Z2697⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2910,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z974,Z3880,Z974,Z974⟩,(R Z1610 u64 64),(R (R Z2302 u41 41) u61 61)⟩,⟨⟨Z469,Z3291,Z469,Z469⟩,⟨(R u7 Z1126 7),Z3972,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1783,Z2412⟩,⟨⟨(R Z627 u69 69),Z3436,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1377,Z4039,Z1377,Z1377⟩,(R u70 Z1946 70),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z790,Z3654,Z790,Z790⟩,⟨Z1493,Z4109,Z1493,Z1493⟩,(R u122 Z2163 122),Z2767⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u59 (R u57 Z3003 57) 59),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z999,Z3914,Z999,Z999⟩,Z1638,Z2334⟩,⟨⟨Z516,Z3309,Z516,Z516⟩,⟨Z1167,Z3988,Z1167,Z1167⟩,Z1826,Z2434⟩,⟨⟨(R u70 Z667 70),Z3501,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1394,Z4056,Z1394,Z1394⟩,(R u71 Z1991 71),Z2658⟩,⟨⟨Z858,Z3716,Z858,Z858⟩,⟨Z1518,Z4126,Z1518,Z1518⟩,Z2226,Z2792⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u117 Z2844 117),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z902,Z3783,Z902,Z902⟩,⟨Z1550,Z4150,Z1550,Z1550⟩,Z2253⟩,⟨⟨Z368,Z3158,Z368,Z368⟩,⟨Z1057,Z3942,Z1057,Z1057⟩,Z1710,Z2365⟩,⟨⟨Z566,Z3337,Z566,Z566⟩,⟨Z1213,Z4010,Z1213,Z1213⟩,Z1863,Z2483⟩,⟨⟨(R u71 Z721 71),Z3569,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1421,Z4078,Z1421,Z1421⟩,Z2037,Z2684⟩⟩,⟨⟨⟨Z161,(R Z2885 u64 64),Z161,Z161⟩,⟨Z942,Z3862,Z942,Z942⟩,Z1576,Z2270⟩,⟨⟨Z440,(R u59 Z3230 59),Z440,Z440⟩,⟨(R u70 Z1097 70),Z3958,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1746,Z2386⟩,⟨⟨(R Z601 u5 5),Z3388,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1343 u25 25),Z4026,(R Z1343 u25 25),(R Z1343 u25 25)⟩,(R u6 Z1918 6),(R u122 Z2582 122)⟩,⟨⟨Z760,Z3617,Z760,Z760⟩,⟨(R (R Z1479 u89 89) u125 125),Z4095,(R (R Z1479 u89 89) u125 125),(R (R Z1479 u89 89) u125 125)⟩,Z2135,(R u117 Z2730 117)⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u122 (R u121 Z2975 121) 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z979,Z3897,Z979,Z979⟩,Z1615,Z2317⟩,⟨⟨Z474,Z3295,Z474,Z474⟩,⟨(R u71 Z1142 71),Z3976,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1794,Z2416⟩,⟨⟨(R u6 Z635 6),Z3443,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1381,Z4044,Z1381,Z1381⟩,(R u70 Z1951 70),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z3670,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,⟨Z1499,Z4113,Z1499,Z1499⟩,Z2201,(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u59 (R u57 Z3013 57) 59),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1003,Z3920,Z1003,Z1003⟩,(R u1 Z1647 1),Z2340⟩,⟨⟨Z525,Z3313,Z525,Z525⟩,⟨Z1176,Z3992,Z1176,Z1176⟩,Z1833,Z2444⟩,⟨⟨(R u70 Z674 70),Z3510,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1404,Z4061,Z1404,Z1404⟩,(R u71 Z1999 71),Z2662⟩,⟨⟨Z870,Z3735,Z870,Z870⟩,⟨Z1529,Z4131,Z1529,Z1529⟩,Z2230,Z2812⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z2832 u53 53),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z3756,Z880,Z880⟩,⟨Z1534,Z4137,Z1534,Z1534⟩,Z2236⟩,⟨⟨(R u71 Z313 71),(R (R Z3078 u58 58) u64 64),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3927,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u65 Z1679 65),Z2346⟩,⟨⟨Z550,Z3319,Z550,Z550⟩,⟨Z1187,Z3997,Z1187,Z1187⟩,Z1841,(R Z2460 u64 64)⟩,⟨⟨Z686,Z3519,Z686,Z686⟩,⟨Z1409,Z4066,Z1409,Z1409⟩,Z2005,Z2667⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2850,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z923,Z3820,Z923,Z923⟩,⟨Z1563,Z4156,Z1563,Z1563⟩,Z2258⟩,⟨⟨(R u65 Z396 65),(R (R Z3182 u61 61) u64 64),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1071 6),Z3947,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1721,Z2371⟩,⟨⟨Z575,Z3353,Z575,Z575⟩,⟨Z1283,Z4015,Z1283,Z1283⟩,(R u117 Z1881 117),Z2541⟩,⟨⟨(R u71 Z730 71),Z3591,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1428,Z4083,Z1428,Z1428⟩,Z2049,Z2689⟩⟩,⟨⟨⟨Z188,Z2899,Z188,Z188⟩,⟨Z951,Z3873,Z951,Z951⟩,Z1583,Z2275⟩,⟨⟨Z451,Z3247,Z451,Z451⟩,⟨Z1105,Z3963,Z1105,Z1105⟩,Z1770,Z2393⟩,⟨⟨Z612,Z3422,Z612,Z612⟩,⟨(R (R Z1370 u89 89) u123 123),Z4032,(R (R Z1370 u89 89) u123 123),(R (R Z1370 u89 89) u123 123)⟩,(R u6 Z1925 6),(R u59 Z2611 59)⟩,⟨⟨Z775,Z3632,Z775,Z775⟩,⟨Z1485,Z4101,Z1485,Z1485⟩,(R Z2143 u58 58),(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u122 (R u121 Z2980 121) 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z986,Z3904,Z986,Z986⟩,Z1627,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z503,Z3300,Z503,Z503⟩,⟨(R u71 Z1152 71),Z3981,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1812,Z2422⟩,⟨⟨(R u6 Z647 6),Z3477,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1387,Z4049,Z1387,Z1387⟩,(R u7 Z1967 7),Z2651⟩,⟨⟨Z845,Z3696,Z845,Z845⟩,⟨Z1510,Z4119,Z1510,Z1510⟩,(R (R Z2219 u105 105) u123 123),(R u117 Z2783 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u117 Z2836 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z3761,Z894,Z894⟩,⟨Z1538,Z4141,Z1538,Z1538⟩,Z2240⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u122 Z3092 122),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u117 Z1037 117),Z3934,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1696,Z2357⟩,⟨⟨Z554,Z3324,Z554,Z554⟩,⟨Z1198,Z4001,Z1198,Z1198⟩,Z1848,Z2469⟩,⟨⟨(R u7 Z695 7),Z3545,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1414,Z4070,Z1414,Z1414⟩,Z2022,Z2677⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z928,Z3828,Z928,Z928⟩,⟨Z1567,Z4164,Z1567,Z1567⟩,Z2262⟩,⟨⟨Z421,(R u122 Z3196 122),Z421,Z421⟩,⟨(R u6 Z1077 6),Z3951,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1730,Z2379⟩,⟨⟨Z579,Z3376,Z579,Z579⟩,⟨(R (R Z1293 u25 25) u58 58),Z4019,(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,(R u117 Z1890 117),(R (R Z2563 u49 49) u58 58)⟩,⟨⟨Z745,Z3609,Z745,Z745⟩,⟨(R (R Z1453 u25 25) u61 61),Z4088,(R (R Z1453 u25 25) u61 61),(R (R Z1453 u25 25) u61 61)⟩,Z2060,Z2693⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2907,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z970,Z3877,Z970,Z970⟩,Z1587,(R (R Z2299 u41 41) u61 61)⟩,⟨⟨Z460,(R (R Z3260 u123 123) u125 125),Z460,Z460⟩,⟨(R u7 Z1118 7),Z3967,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1777,Z2409⟩,⟨⟨Z619,Z3432,Z619,Z619⟩,⟨(R (R Z1374 u89 89) u123 123),Z4036,(R (R Z1374 u89 89) u123 123),(R (R Z1374 u89 89) u123 123)⟩,(R u70 Z1940 70),Z2630⟩,⟨⟨Z786,Z3645,Z786,Z786⟩,⟨Z1490,Z4105,Z1490,Z1490⟩,(R u122 Z2159 122),Z2764⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u59 (R u57 Z3000 57) 59),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z994,Z3909,Z994,Z994⟩,Z1635,Z2331⟩,⟨⟨Z510,Z3306,Z510,Z510⟩,⟨Z1158,Z3985,Z1158,Z1158⟩,Z1823,Z2430⟩,⟨⟨(R u6 Z653 6),Z3495,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1391,Z4053,Z1391,Z1391⟩,(R u7 Z1978 7),Z2655⟩,⟨⟨Z852,Z3712,Z852,Z852⟩,⟨Z1514,Z4123,Z1514,Z1514⟩,Z2223,(R u117 Z2787 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2840,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z3778,Z898,Z898⟩,⟨Z1544,Z4146,Z1544,Z1544⟩,Z2250⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3096,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u117 Z1045 117),Z3938,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1704,Z2361⟩,⟨⟨Z560,Z3331,Z560,Z560⟩,⟨Z1207,Z4007,Z1207,Z1207⟩,Z1852,Z2480⟩,⟨⟨(R u71 Z714 71),Z3564,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1418,Z4075,Z1418,Z1418⟩,Z2033,Z2681⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2882,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z935,Z3859,Z935,Z935⟩,Z1572,Z2267⟩,⟨⟨Z433,Z3211,Z433,Z433⟩,⟨(R u70 Z1091 70),Z3955,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1743,Z2383⟩,⟨⟨Z590,Z3384,Z590,Z590⟩,⟨(R u122 Z1310 122),Z4023,(R u122 Z1310 122),(R u122 Z1310 122)⟩,Z1905,Z2579⟩,⟨⟨Z752,Z3614,Z752,Z752⟩,⟨(R (R Z1476 u89 89) u125 125),Z4092,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2128,Z2698⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2911,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z975,Z3881,Z975,Z975⟩,(R Z1611 u64 64),Z2304⟩,⟨⟨Z471,Z3292,Z471,Z471⟩,⟨(R u7 Z1127 7),Z3973,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1784,Z2413⟩,⟨⟨(R Z628 u69 69),Z3437,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1378,Z4040,Z1378,Z1378⟩,(R u70 Z1947 70),(R Z2643 u113 113)⟩,⟨⟨Z792,Z3656,Z792,Z792⟩,⟨Z1494,Z4110,Z1494,Z1494⟩,(R Z2165 u105 105),Z2768⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u59 (R u57 Z3010 57) 59),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1000,Z3916,Z1000,Z1000⟩,Z1639,Z2335⟩,⟨⟨Z519,Z3310,Z519,Z519⟩,⟨Z1170,Z3989,Z1170,Z1170⟩,Z1828,Z2435⟩,⟨⟨(R u70 Z668 70),Z3505,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1395,Z4057,Z1395,Z1395⟩,(R u71 Z1993 71),Z2659⟩,⟨⟨Z860,Z3719,Z860,Z860⟩,⟨Z1519,Z4128,Z1519,Z1519⟩,Z2227,Z2805⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u117 Z2845 117),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z3784,Z907,Z907⟩,⟨Z1559,Z4151,Z1559,Z1559⟩,Z2254⟩,⟨⟨(R u1 Z370 1),Z3178,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1060 6),Z3943,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1715,Z2366⟩,⟨⟨Z569,Z3339,Z569,Z569⟩,⟨Z1214,Z4011,Z1214,Z1214⟩,(R (R Z1875 u5 5) u53 53),Z2484⟩,⟨⟨(R u71 Z723 71),Z3570,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1422,Z4079,Z1422,Z1422⟩,Z2042,Z2685⟩⟩,⟨⟨⟨Z162,Z2890,Z162,Z162⟩,⟨Z945,Z3863,Z945,Z945⟩,Z1578,Z2271⟩,⟨⟨Z443,Z3231,Z443,Z443⟩,⟨(R u70 Z1099 70),Z3959,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1749,Z2388⟩,⟨⟨(R Z602 u5 5),Z3390,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1353,Z4028,Z1353,Z1353⟩,(R u6 Z1920 6),Z2586⟩,⟨⟨Z761,Z3618,Z761,Z761⟩,⟨(R (R Z1480 u89 89) u125 125),Z4096,(R (R Z1480 u89 89) u125 125),(R (R Z1480 u89 89) u125 125)⟩,(R (R Z2138 u41 41) u58 58),(R u117 Z2736 117)⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 (R u121 Z2976 121) 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z980,Z3898,Z980,Z980⟩,Z1620,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z477,Z3296,Z477,Z477⟩,⟨(R u71 Z1144 71),Z3977,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1795,Z2418⟩,⟨⟨(R u6 Z638 6),Z3446,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1382,Z4045,Z1382,Z1382⟩,Z1952,Z2647⟩,⟨⟨(R u65 Z821 65),Z3674,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1500,Z4114,Z1500,Z1500⟩,Z2203,(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u71 Z309 71),(R u59 (R u57 Z3014 57) 59),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1004,Z3922,Z1004,Z1004⟩,(R u1 Z1653 1),Z2341⟩,⟨⟨Z526,Z3314,Z526,Z526⟩,⟨Z1178,Z3993,Z1178,Z1178⟩,Z1835,Z2450⟩,⟨⟨(R u70 Z676 70),Z3512,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1405,Z4062,Z1405,Z1405⟩,(R u71 Z2000 71),Z2663⟩,⟨⟨Z872,Z3737,Z872,Z872⟩,⟨Z1530,Z4132,Z1530,Z1530⟩,Z2231,Z2813⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469673 ok2469673)
