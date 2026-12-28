import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s1095578 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12080685108) (lf 155653) (lf 155653)) (lf 128104984289417) (lf 57729259986953) (lf 132506789388489)) (node (node (lf 1187977) (lf 14362001425) (lf 1187977) (lf 1187977)) (lf 103916265447573) (lf 981902380672499858) (lf 2056379)) (node (node (lf 101715094462601) (lf 126456051843126) (lf 101715094462601) (lf 101715094462601)) (lf 105016045559987) (lf 9224371956933029675162) (lf 3211535)) (node (node (lf 106113677893785) (lf 131956831289446) (lf 106113677893785) (lf 106113677893785)) (lf 9371810785588483047582) (lf 15504007363) (lf 3473749))) (node (node (node (lf 565253) (lf 15033475168) (lf 565253) (lf 565253)) (lf 11879686309) (lf 119310502109321) (lf 1080994217999302828)) (node (node (lf 14161240211) (lf 100065759117336) (lf 14161240211) (lf 14161240211)) (lf 101717107859607) (lf 999917878962176198) (lf 210015244501054)) (node (node (lf 87421711769747) (lf 12885590080) (lf 87421711769747) (lf 87421711769747)) (lf 11658630518499183001628) (lf 1008927827197264028) (lf 3244315)) (node (lf 125905424130211) (lf 4765294659) (lf 1062977070778040484) (lf 3473761))) (node (node (node (lf 79791760533807327459983364) (lf 12080021511) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1450033) (lf 14832771277) (lf 202317723467824)) (node (node (lf 30238247673875) (lf 105564391079976) (lf 30238247673875) (lf 30238247673875)) (lf 35737953542185) (lf 53332287332425) (lf 2040001)) (node (node (lf 10537361557) (lf 136352864600136) (lf 10537361557) (lf 10537361557)) (lf 12685058205) (lf 69825364418591) (lf 3408183)) (node (lf 56628003282983) (lf 1026930679425286276) (lf 1071984270166999206) (lf 3506545))) (node (node (node (lf 9961593105864873607174) (lf 16107233392) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282405043) (lf 1712209) (lf 991333)) (node (node (lf 100615985488019) (lf 117659824472116) (lf 100615985488019) (lf 100615985488019)) (lf 106115288703145) (lf 136904298930329) (lf 3416479)) (node (node (lf 12819112095) (lf 139652339056726) (lf 12819112095) (lf 12819112095)) (lf 106115691405495) (lf 53332555735073) (lf 3522881)) (node (lf 8486322021408760414342) (lf 118210990497987) (lf 62129454227529) (lf 3408255)))) (node (node (node (node (lf 1597573) (lf 12483338298) (lf 1597573) (lf 1597573)) (lf 8560118009301034123400) (lf 99135754527523827993837576) (lf 128108474212521)) (node (node (lf 1204243) (lf 15033573472) (lf 1204243) (lf 1204243)) (lf 846777897163571348) (lf 12544200349672429617172) (lf 2056429)) (node (node (lf 6789122479188201341064) (lf 105565599039546) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1126004373065261234) (lf 1810525) (lf 3326223)) (node (node (lf 2617548835) (lf 139654083887216) (lf 2617548835) (lf 2617548835)) (lf 35738356162593) (lf 1603338648727093284) (lf 3424599))) (node (node (node (lf 1613957) (lf 15436128358) (lf 1613957) (lf 1613957)) (lf 15906218149) (lf 8560226109437932765320) (lf 140203907735759)) (node (node (lf 46731190542357) (lf 10201235480) (lf 46731190542357) (lf 46731190542357)) (lf 828762948696850582) (lf 999917328870719638) (lf 17114718399)) (node (node (lf 120409073885339) (lf 125357211287616) (lf 120409073885339) (lf 120409073885339)) (lf 12953559227) (lf 69825498701915) (lf 3227941)) (node (lf 99517413531813) (lf 15235326147) (lf 1892455) (lf 3391845))) (node (node (node (lf 7379382255801213173892) (lf 12886007872) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62125695672361) (lf 1062970472298815684) (lf 16175194321)) (node (node (lf 47832447000599) (lf 119858042454056) (lf 47832447000599) (lf 47832447000599)) (lf 66524279119913) (lf 48933972287513) (lf 16712081633)) (node (node (lf 12684894365) (lf 15033172052) (lf 12684894365) (lf 12684894365)) (lf 35738356244527) (lf 140202833862871) (lf 3522871)) (node (lf 88858040197222780681601030) (lf 47833655337027) (lf 1908841) (lf 3375481))) (node (node (node (lf 1302663) (lf 17046757502) (lf 1302663) (lf 1302663)) (lf 12550856883) (lf 62128917192781) (lf 827445)) (node (node (lf 6715326495144419672198) (lf 126455917625396) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 136901614280873) (lf 1117015867454570648) (lf 3547567)) (node (node (lf 14966579355) (lf 131956025983066) (lf 14966579355) (lf 14966579355)) (lf 140200686117047) (lf 12986944728738332016672) (lf 3342663)) (node (lf 89464347826477860678582308) (lf 127008023060679) (lf 66528037642281) (lf 3539327)))) (node (node (node (node (lf 1335443) (lf 13422862408) (lf 1335443) (lf 1335443)) (lf 483375) (lf 128106595147973) (lf 9150666052579048063144)) (node (node (lf 10134659219) (lf 15436226662) (lf 10134659219) (lf 10134659219)) (lf 1499191) (lf 1540279456911376406) (lf 1941725)) (node (node (lf 7969822190145161560200) (lf 119859250413626) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1126004372998078618) (lf 53332555767885) (lf 3211543)) (node (lf 15235063971) (lf 11806208975238779568160) (lf 130307497681093) (lf 3359067))) (node (node (node (lf 581639) (lf 16644087928) (lf 581639) (lf 581639)) (lf 385063) (lf 745549) (lf 1144046262788341934)) (node (node (lf 99516339626131) (lf 125354526933016) (lf 99516339626131) (lf 99516339626131)) (lf 35737953558581) (lf 66526426882133) (lf 2089201)) (node (node (lf 837756402579759250) (lf 139650862661696) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685107373) (lf 53332690001951) (lf 3457321)) (node (lf 6641602578041397330052) (lf 1613893) (lf 1612345848116068390) (lf 3506535))) (node (node (node (lf 1417361) (lf 14362001415) (lf 1417361) (lf 1417361)) (lf 97318524526761) (lf 647239) (lf 8892402629997261095088)) (node (node (lf 47832447049751) (lf 131952670539816) (lf 47832447049751) (lf 47832447049751)) (lf 66524279021593) (lf 66526963769369) (lf 3162371)) (node (node (lf 8117414157133615939732) (lf 16643981396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35738356211743) (lf 140202699612367) (lf 3277117)) (node (lf 100617059377319) (lf 56630687899719) (lf 57731273498665) (lf 3473785))) (node (node (node (lf 1695903) (lf 12080783412) (lf 1695903) (lf 1695903)) (lf 12550824083) (lf 132506252353737) (lf 8121032793)) (node (node (lf 18143619768341) (lf 102266795671606) (lf 18143619768341) (lf 18143619768341)) (lf 136901614182553) (lf 1558297154291458074) (lf 3227913)) (node (node (lf 8191210140627843104918) (lf 126458870415456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551866543) (lf 15101321425) (lf 3490121)) (node (lf 92919941079177) (lf 127008023109831) (lf 136904835916005) (lf 1187845)))) (node (node (node (node (lf 1089541) (lf 14362386518) (lf 1089541) (lf 1089541)) (lf 401453) (lf 128106595147913) (lf 132507057823917)) (node (node (lf 10403111059) (lf 17046683665) (lf 10403111059) (lf 10403111059)) (lf 11437260579666835849238) (lf 122610110881991) (lf 2089087)) (node (node (lf 50031738740763) (lf 131953878499386) (lf 50031738740763) (lf 50031738740763)) (lf 35738222026781) (lf 14832853197) (lf 3424537)) (node (lf 1351717) (lf 12953575613) (lf 130307766132901) (lf 3318163))) (node (node (node (lf 1630343) (lf 1105937) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 1679437) (lf 1974385)) (node (node (lf 810733704834072708) (lf 139648178307096) (lf 810733704834072708) (lf 810733704834072708)) (lf 35737953558553) (lf 53332287348761) (lf 17114800353)) (node (node (lf 2214830107) (lf 123158724870216) (lf 2214830107) (lf 2214830107)) (lf 12953559221) (lf 52232909938719) (lf 3326251)) (node (lf 1368103) (lf 125907571876035) (lf 131407277777063) (lf 3408241))) (node (node (node (lf 1679517) (lf 15301640199) (lf 1679517) (lf 1679517)) (lf 132503030833321) (lf 14966972615) (lf 1859795)) (node (node (lf 118207768879251) (lf 102266661453876) (lf 118207768879251) (lf 118207768879251)) (lf 136901614297269) (lf 119311441666201) (lf 3227907)) (node (node (lf 4228128799) (lf 125358687682646) (lf 4228128799) (lf 4228128799)) (lf 69823216705591) (lf 9371954918371161129118) (lf 3408193)) (node (lf 127005338427555) (lf 56630687948871) (lf 66527500755017) (lf 3219847))) (node (node (node (lf 139273) (lf 13422362641) (lf 139273) (lf 139273)) (lf 101716973740181) (lf 14430134467) (lf 16711884985)) (node (node (lf 84628054252200188107210760) (lf 117659958689846) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 9150449853405299277976) (lf 121510733439131) (lf 3260685)) (node (node (lf 53330676293663) (lf 126459138850916) (lf 53330676293663) (lf 53330676293663)) (lf 7084410014100092207262) (lf 15101272225) (lf 3342673)) (node (lf 128105521160359) (lf 8486466157489704943750) (lf 136904835915977) (lf 10201636888))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12214255621) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123428) (lf 48933703852041) (lf 132506789388457)) (node (node (lf 1319057) (lf 14362484822) (lf 1319057) (lf 1319057)) (lf 101716973625493) (lf 5973385285) (lf 17114816731)) (node (node (lf 119307280507017) (lf 131953610063926) (lf 119307280507017) (lf 119307280507017)) (lf 105016045559963) (lf 1126021967399051418) (lf 3244303)) (node (node (lf 123708011454617) (lf 136354877866086) (lf 123708011454617) (lf 123708011454617)) (lf 9371806279240076607646) (lf 15504007331) (lf 3539285))) (node (node (node (lf 1122437) (lf 15301640197) (lf 1122437) (lf 1122437)) (lf 12685025453) (lf 128106595131529) (lf 140203907735783)) (node (node (lf 7748434236364146507923) (lf 102264782405656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105015642841239) (lf 999917878962176150) (lf 210015244501054)) (node (node (lf 120407194837147) (lf 117660629778496) (lf 120407194837147) (lf 120407194837147)) (lf 106115557187765) (lf 1826911) (lf 3277083)) (node (lf 99517413499043) (lf 581699) (lf 1044961022799544484) (lf 3490145))) (node (node (node (lf 79791760605864921497911300) (lf 12080701492) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35737416622121) (lf 15906513101) (lf 1657386792259289136)) (node (node (lf 47830433718291) (lf 109962437656616) (lf 47830433718291) (lf 47830433718291)) (lf 35737953542169) (lf 66526963769429) (lf 1974497)) (node (node (lf 12684861595) (lf 139651399532616) (lf 12684861595) (lf 12684861595)) (lf 7084401006900703232156) (lf 123710025195735) (lf 3424567)) (node (lf 56628540153895) (lf 1026932878448541828) (lf 1044962122311188646) (lf 3539313))) (node (node (node (lf 1302673) (lf 16643981319) (lf 1302673) (lf 1302673)) (lf 12550840499) (lf 62128917192783) (lf 991317)) (node (node (lf 118208171532435) (lf 119858847760436) (lf 118208171532435) (lf 118208171532435)) (lf 106115288703129) (lf 136903761928345) (lf 3449251)) (node (node (lf 14966595743) (lf 123159932829786) (lf 14966595743) (lf 14966595743)) (lf 106115691405487) (lf 53332287299617) (lf 3547567)) (node (lf 8486322024707295297670) (lf 127007083520195) (lf 62129454227497) (lf 3441023)))) (node (node (node (node (lf 1204359) (lf 12885426181) (lf 1204359) (lf 1204359)) (lf 8560118009301034107016) (lf 99135754527527676485877768) (lf 136905372803273)) (node (node (lf 1543675923) (lf 15301640209) (lf 1543675923) (lf 1543675923)) (lf 828761849185206420) (lf 1761367) (lf 2056413)) (node (node (lf 7969714099905612644488) (lf 109963645616186) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9224227824150620029082) (lf 53332555817045) (lf 3391763)) (node (node (lf 319523) (lf 139654620758136) (lf 319523) (lf 319523)) (lf 35738222010401) (lf 130307766132963) (lf 3473751))) (node (node (node (lf 73735) (lf 16107044869) (lf 73735) (lf 73735)) (lf 15906349229) (lf 8560262138234951729288) (lf 140203773452495)) (node (node (lf 46732801155093) (lf 117657945423896) (lf 46732801155093) (lf 46732801155093)) (lf 855785096552431766) (lf 1777753) (lf 17114587327)) (node (node (lf 120407194820755) (lf 126456722931776) (lf 120407194820755) (lf 120407194820755)) (lf 103916399665325) (lf 53332690034719) (lf 3227943)) (node (lf 125905692598437) (lf 14161600707) (lf 57731273252903) (lf 3359079))) (node (node (node (lf 7379454313395251101828) (lf 13422878792) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62126769446957) (lf 1695823) (lf 16175177961)) (node (node (lf 30238650327059) (lf 123156577386536) (lf 30238650327059) (lf 30238650327059)) (lf 35737953443865) (lf 66526426865689) (lf 16712081601)) (node (node (lf 12684861589) (lf 15301640276) (lf 12684861589) (lf 12684861589)) (lf 35738356244511) (lf 122610245099727) (lf 3391803)) (node (lf 96218610196643) (lf 56629748359235) (lf 62129454243941) (lf 3408249))) (node (node (node (lf 1433735) (lf 10201735192) (lf 1433735) (lf 1433735)) (lf 12282388643) (lf 62128917192777) (lf 696373)) (node (node (lf 7895918115861830975622) (lf 131953475846196) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136901614280857) (lf 1117015867454455960) (lf 3383707)) (node (node (lf 12819095703) (lf 136354072559706) (lf 12819095703) (lf 12819095703)) (lf 105015911309487) (lf 12986944727638820388896) (lf 3375433)) (node (lf 89464347826474012186542088) (lf 118211393151171) (lf 62129453998121) (lf 57349)))) (node (node (node (node (lf 1597587) (lf 688133) (lf 1597587) (lf 1597587)) (lf 483363) (lf 110514274869385) (lf 8855486620552901755048)) (node (node (lf 10403094675) (lf 16107315312) (lf 10403094675) (lf 10403094675)) (lf 1396149973103861798) (lf 12617996333166656798742) (lf 1941693)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (lf 1548349) (lf 53332555767837) (lf 3227927)) (node (lf 12013854883) (lf 11806208975238779502624) (lf 130307497681061) (lf 3391835))) (node (node (node (lf 1122439) (lf 17046683653) (lf 1122439) (lf 1122439)) (lf 11879702695) (lf 745551) (lf 1080995317645164718)) (node (node (lf 99516339658901) (lf 126454038577176) (lf 99516339658901) (lf 99516339658901)) (lf 31339772813337) (lf 48934106603545) (lf 2089185)) (node (node (lf 981871590655615122) (lf 13422461000) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685107357) (lf 69825498701903) (lf 3506473)) (node (lf 8412490009117514285188) (lf 46734143692867) (lf 196819494158374) (lf 3539303))) (node (node (node (lf 1679505) (lf 14362402902) (lf 1679505) (lf 1679505)) (lf 106114751783085) (lf 14027448519) (lf 2056419)) (node (node (lf 84022336846697872777953286) (lf 136350717116456) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 106115288719541) (lf 66526426767385) (lf 3187075)) (node (node (lf 1302559) (lf 17046683732) (lf 1302559) (lf 1302559)) (lf 69823350956087) (lf 140202699612319) (lf 3309885)) (node (lf 127005338443943) (lf 47834057990211) (lf 66528037642343) (lf 3506553))) (node (node (node (lf 1695919) (lf 12215001142) (lf 1695919) (lf 1695919)) (lf 6863008549520194945170) (lf 8855446076609906966672) (lf 1693419987324829752)) (node (node (lf 31338296188951) (lf 105565330604086) (lf 31338296188951) (lf 31338296188951)) (lf 7084382990303170461848) (lf 122610379350227) (lf 3178765)) (node (node (lf 1318945) (lf 131956428636256) (lf 1318945) (lf 1318945)) (lf 140200551866527) (lf 15101321377) (lf 3244363)) (node (lf 128104447402149) (lf 7896134315035445444742) (lf 128108608659657) (lf 1089553)))) (node (node (node (node (lf 73733) (lf 14630469637) (lf 73733) (lf 73733)) (lf 499757) (lf 119311039013061) (lf 16175177933)) (node (node (lf 12013723795) (lf 17046839422) (lf 12013723795) (lf 12013723795)) (lf 1396149973036613654) (lf 122610110881943) (lf 25636626526)) (node (node (lf 50031738707987) (lf 136351925076026) (lf 50031738707987) (lf 50031738707987)) (lf 35738221977645) (lf 14832853149) (lf 3473689)) (node (lf 55528894308389) (lf 12953575609) (lf 128108474179749) (lf 3375457))) (node (node (node (lf 1122313) (lf 1187975) (lf 1122313) (lf 1122313)) (lf 16040452263) (lf 663629) (lf 62129454063665)) (node (node (lf 810733705035423876) (lf 98967321215016) (lf 810733705035423876) (lf 810733705035423876)) (lf 66524816023607) (lf 66526426882121) (lf 17114800321)) (node (node (lf 4093911069) (lf 125357748158536) (lf 4093911069) (lf 4093911069)) (lf 12953559213) (lf 69825364451407) (lf 3211569)) (node (lf 30239321546787) (lf 125907840311491) (lf 128108608413863) (lf 3441009))) (node (node (node (lf 1679533) (lf 15301927012) (lf 1679533) (lf 1679533)) (lf 8855301943827497320592) (lf 16040714439) (lf 1859763)) (node (node (lf 100615985504407) (lf 105565196386356) (lf 100615985504407) (lf 100615985504407)) (lf 101717107875993) (lf 136903762043033) (lf 3252619)) (node (node (lf 2080595991) (lf 126458199326806) (lf 2080595991) (lf 2080595991)) (lf 69823216705583) (lf 9371954918370892693662) (lf 3440961)) (node (lf 127005875298467) (lf 98530627489893313900199942) (lf 66527500754985) (lf 3416479))) (node (node (node (lf 270353) (lf 13422960712) (lf 270353) (lf 270353)) (lf 103915996995749) (lf 14430134419) (lf 136904768684216)) (node (node (lf 84628054252200188107194376) (lf 119858981978166) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1531963) (lf 122610245066907) (lf 3293453)) (node (node (lf 53330676293661) (lf 131956697071716) (lf 53330676293661) (lf 53330676293661)) (lf 9371810785588751548590) (lf 15504023779) (lf 3375445)) (node (lf 128104447402121) (lf 1646665) (lf 136904835915945) (lf 11274616837))))) (node (node (node (node (node (lf 1204357) (lf 12214902838) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 99135754527527676485877828) (lf 136904835899593)) (node (node (lf 1450129) (lf 14630920282) (lf 1450129) (lf 1450129)) (lf 103915996881045) (lf 51132995510293) (lf 17114816699)) (node (node (lf 119309428007063) (lf 136351656640566) (lf 119309428007063) (lf 119309428007063)) (lf 103916399648923) (lf 1126020867820241050) (lf 3260687)) (node (node (lf 8265006124671624773776) (lf 139653412798566) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 1581121) (lf 1035953273856082082) (lf 3359063))) (node (node (node (lf 1220741) (lf 15301910628) (lf 1220741) (lf 1220741)) (lf 15906250925) (lf 8560262142083443769540) (lf 132507192058063)) (node (node (lf 1220629) (lf 105563317338136) (lf 1220629) (lf 1220629)) (lf 855785096552530086) (lf 972895731106496662) (lf 210015244501054)) (node (node (lf 102814874558611) (lf 119859653066816) (lf 102814874558611) (lf 102814874558611)) (lf 106115557187757) (lf 53332690034775) (lf 3211553)) (node (lf 125905692565667) (lf 13356277955) (lf 1062975421309026468) (lf 3514795))) (node (node (node (lf 110512261243017) (lf 12214919222) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446959) (lf 14832738501) (lf 1657386792259289136)) (node (node (lf 30238650343447) (lf 11274977320) (lf 30238650343447) (lf 30238650343447)) (lf 66524816023605) (lf 53332287332377) (lf 1974465)) (node (node (lf 14832345243) (lf 14362001492) (lf 14832345243) (lf 14832345243)) (lf 1564735) (lf 123710025195727) (lf 3473719)) (node (lf 56628540137507) (lf 1026932878649892996) (lf 1071984270166769830) (lf 3342709))) (node (node (node (lf 1433745) (lf 16644104312) (lf 1433745) (lf 1433745)) (lf 12148170915) (lf 53331750395977) (lf 991285)) (node (node (lf 118209782145171) (lf 123157382692916) (lf 118209782145171) (lf 118209782145171)) (lf 136902151184565) (lf 1117015867454570696) (lf 3482023)) (node (node (lf 10671579287) (lf 125358956118106) (lf 10671579287) (lf 10671579287)) (lf 106115691405471) (lf 12986944728738600517712) (lf 3211591)) (node (lf 1384489) (lf 118211393167559) (lf 57731139051561) (lf 3473791)))) (node (node (node (node (lf 1335431) (lf 12885991488) (lf 1335431) (lf 1335431)) (lf 3959791651) (lf 99135754527527676485861384) (lf 132506789159081)) (node (node (lf 1812127763) (lf 15302008932) (lf 1812127763) (lf 1812127763)) (lf 846776247694688404) (lf 1540282755513507910) (lf 2056381)) (node (node (lf 7969822186296669536392) (lf 12482936890) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1126004373065261210) (lf 53332555817037) (lf 3424531)) (node (lf 11208532131) (lf 35737953509409) (lf 128108474425541) (lf 3490135))) (node (node (node (lf 188423) (lf 16107217008) (lf 188423) (lf 188423)) (lf 1062952877965025444) (lf 8560262142083443769480) (lf 140203773452463)) (node (node (lf 83417800140907063963435012) (lf 119856968712216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 855784546461073558) (lf 53332287348821) (lf 1148555359906676926)) (node (node (lf 120409073901723) (lf 131954281152576) (lf 120409073901723) (lf 120409073901723)) (lf 103916399665309) (lf 53332690001999) (lf 3375401)) (node (lf 125906229469349) (lf 15235342531) (lf 196819561537606) (lf 3424615))) (node (node (node (lf 9887797121271134814212) (lf 688135) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62126769446953) (lf 663631) (lf 16175145169)) (node (node (lf 47830836371475) (lf 125355600674856) (lf 47830836371475) (lf 47830836371475)) (lf 66524816023593) (lf 66526963769417) (lf 16711950529)) (node (node (lf 14832345237) (lf 15435874388) (lf 14832345237) (lf 14832345237)) (lf 69823350956091) (lf 140202699612375) (lf 3440955)) (node (lf 100616656707747) (lf 47834058006599) (lf 66527500755045) (lf 3424633))) (node (node (node (lf 1695879) (lf 11275477032) (lf 1695879) (lf 1695879)) (lf 12282388627) (lf 101553310987325458780586000) (lf 1675405038791065652)) (node (node (lf 7896026205551422750854) (lf 136351522422836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115288604825) (lf 1794139) (lf 3178761)) (node (node (lf 14966579351) (lf 139652607492186) (lf 14966579351) (lf 14966579351)) (lf 105015911309471) (lf 15101321437) (lf 3424585)) (node (lf 89464347826477860678582280) (lf 127007486173379) (lf 66527500509225) (lf 1105925)))) (node (node (node (node (lf 1597603) (lf 1089620) (lf 1597603) (lf 1597603)) (lf 1342104577880981538) (lf 128107668906183) (lf 9150666052579047833768)) (node (node (lf 12013707411) (lf 16643981329) (lf 12013707411) (lf 12013707411)) (lf 1396149973103861782) (lf 1540282755446259734) (lf 1810621)) (node (node (lf 32437673631771) (lf 125356808634426) (lf 32437673631771) (lf 32437673631771)) (lf 35738222026805) (lf 15101305051) (lf 3375385)) (node (lf 15235080355) (lf 11806208975238511067168) (lf 125909316706469) (lf 3473755))) (node (node (node (lf 1237127) (lf 17046741118) (lf 1237127) (lf 1237127)) (lf 12819243183) (lf 745539) (lf 1144046262788145326)) (node (node (lf 702645114753925252) (lf 131951596797976) (lf 702645114753925252) (lf 702645114753925252)) (lf 66524279136309) (lf 53332287348809) (lf 2089153)) (node (node (lf 981886983952629915) (lf 117661166649416) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557138605) (lf 69825498701855) (lf 3522857)) (node (lf 8412526037914533249156) (lf 46734412161093) (lf 128108608643271) (lf 3285391))) (node (node (node (lf 1417349) (lf 14630838362) (lf 1417349) (lf 1417349)) (lf 106114751783081) (lf 14966989007) (lf 2056403)) (node (node (lf 84023517546408279781031942) (lf 139649252048936) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 101717107974313) (lf 136904298930391) (lf 3195139)) (node (node (lf 2214846491) (lf 119861129461846) (lf 2214846491) (lf 2214846491)) (lf 69823350956079) (lf 140202699579599) (lf 3350935)) (node (lf 127005875314855) (lf 56630151012419) (lf 62129454243913) (lf 3539321))) (node (node (node (lf 927837191354318982) (lf 12482723857) (lf 927837191354318982) (lf 927837191354318982)) (lf 1482805) (lf 8855446076609772716176) (lf 16712016089)) (node (node (lf 84628054252200188107210772) (lf 109963377180726) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 9150449853405433594024) (lf 138003676373211) (lf 3195149)) (node (node (lf 35736342749209) (lf 136354475212896) (lf 35736342749209) (lf 35736342749209)) (lf 140200551833775) (lf 15101305049) (lf 3342667)) (node (lf 128104984289447) (lf 8486430125394151096454) (lf 128108608659625) (lf 1187973)))) (node (node (node (node (lf 172037) (lf 14630821978) (lf 172037) (lf 172037)) (lf 3288703013) (lf 128107132035269) (lf 15906676941)) (node (node (lf 14161207443) (lf 92369177608216) (lf 14161207443) (lf 14161207443)) (lf 105015777091751) (lf 119311441649815) (lf 25636626494)) (node (node (lf 10404224882845128286226) (lf 139650460008506) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738221977629) (lf 15101305037) (lf 3490073)) (node (lf 88255274414894044026257412) (lf 12953575601) (lf 130307497435301) (lf 3408225))) (node (node (node (lf 40134926082057) (lf 10201653272) (lf 40134926082057) (lf 40134926082057)) (lf 16040583343) (lf 6241787981) (lf 202317723664464)) (node (node (lf 1237015) (lf 100066832859176) (lf 1237015) (lf 1237015)) (lf 66524279136297) (lf 48934106505241) (lf 2040049)) (node (node (lf 6241394717) (lf 126457259802696) (lf 6241394717) (lf 6241394717)) (lf 12953559197) (lf 69825364451359) (lf 3375413)) (node (lf 56627600613411) (lf 125907840344261) (lf 131407143297191) (lf 3457393))) (node (node (node (lf 918828892453732484) (lf 15435874311) (lf 918828892453732484) (lf 918828892453732484)) (lf 8855301943827497287824) (lf 16040845519) (lf 1728691)) (node (node (lf 118208171548823) (lf 109963242962996) (lf 118208171548823) (lf 118208171548823)) (lf 136901614297257) (lf 136904298930377) (lf 3326211)) (node (node (lf 4228112407) (lf 131955757547606) (lf 4228112407) (lf 4228112407)) (lf 69823216705567) (lf 1843297) (lf 3473729)) (node (lf 6715398561535624495238) (lf 98531217785703672605851654) (lf 57731273269289) (lf 3359103))) (node (node (node (lf 401425) (lf 688145) (lf 401425) (lf 401425)) (lf 99517816152213) (lf 14698569923) (lf 2089211)) (node (node (lf 84122774184073) (lf 123157516910646) (lf 84122774184073) (lf 84122774184073)) (lf 34638710399003) (lf 1126021967399051474) (lf 3326221)) (node (node (lf 53330676293657) (lf 136354743648356) (lf 53330676293657) (lf 53330676293657)) (lf 9371810785588751548574) (lf 15369789635) (lf 3391829)) (node (lf 128104447385737) (lf 40136939708425) (lf 128108608430249) (lf 11275378728))))) (node (node (node (node (node (lf 1335429) (lf 12482723845) (lf 1335429) (lf 1335429)) (lf 8560118005452542083208) (lf 99135164195684672269221896) (lf 136904835899561)) (node (node (lf 1712273) (lf 15033171985) (lf 1712273) (lf 1712273)) (lf 846777897163571364) (lf 6241820693) (lf 16846119099)) (node (node (lf 119307280490633) (lf 139650191573046) (lf 119307280490633) (lf 119307280490633)) (lf 105015911276699) (lf 1126021967331868826) (lf 3293455)) (node (node (lf 8265006124671624741008) (lf 136355548954736) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 35738356260913) (lf 1876069) (lf 3408215))) (node (node (node (lf 1351813) (lf 15435874309) (lf 1351813) (lf 1351813)) (lf 12684992677) (lf 7969930299079227113608) (lf 132507192058031)) (node (node (lf 46730922074131) (lf 109961363914776) (lf 46730922074131) (lf 46730922074131)) (lf 855785096552530070) (lf 999917878962077846) (lf 17114718431)) (node (node (lf 120407060603027) (lf 123158187999296) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187741) (lf 53332690034767) (lf 3277089)) (node (lf 125906229436579) (lf 14161584323) (lf 1062977070777794724) (lf 3539297))) (node (node (node (lf 6198790635083801870468) (lf 12483354682) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 35737416605737) (lf 15906480325) (lf 16175194345)) (node (node (lf 47830836387863) (lf 117659019165736) (lf 47830836387863) (lf 47830836387863)) (lf 31339638497305) (lf 66526426865737) (lf 1843393)) (node (node (lf 10805813397) (lf 14630469716) (lf 10805813397) (lf 10805813397)) (lf 35738356244535) (lf 123710025195679) (lf 3506487)) (node (lf 56628540203047) (lf 1630279) (lf 1071983720075411622) (lf 3252619))) (node (node (node (lf 1695889) (lf 17046683655) (lf 1695889) (lf 1695889)) (lf 12148170899) (lf 62127843418185) (lf 827477)) (node (node (lf 118209782210711) (lf 125356405981236) (lf 118209782210711) (lf 118209782210711)) (lf 101716973658265) (lf 1008925627905540248) (lf 3514795)) (node (node (lf 12819095707) (lf 126458467762266) (lf 12819095707) (lf 12819095707)) (lf 140200686117051) (lf 12986944728738600517664) (lf 3227975)) (node (lf 89462576903014139050622984) (lf 127007486189767) (lf 66528037642313) (lf 3506559)))) (node (node (node (node (lf 1597575) (lf 13422362629) (lf 1597575) (lf 1597575)) (lf 483373) (lf 119310502125765) (lf 136904835670185)) (node (node (lf 1234000593027235859) (lf 15435874321) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 846777897163456660) (lf 1540282755513507862) (lf 16846135485)) (node (node (lf 7969822190145161576584) (lf 117660227125306) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1126003273486450842) (lf 53332555816989) (lf 3195157)) (node (lf 12013838499) (lf 11806208975238779568176) (lf 128108474425509) (lf 3539287))) (node (node (node (lf 319495) (lf 16643981317) (lf 319495) (lf 319495)) (lf 1433647) (lf 8560262142083443753096) (lf 1144046262788341966)) (node (node (lf 99516071190675) (lf 123155503644696) (lf 99516071190675) (lf 99516071190675)) (lf 1515577) (lf 48934106603593) (lf 2089209)) (node (node (lf 120409073868947) (lf 136352327729216) (lf 120409073868947) (lf 120409073868947)) (lf 12685107381) (lf 69825498701911) (lf 3424553)) (node (lf 125906229502117) (lf 1017928977795809475) (lf 196819561537574) (lf 3457383))) (node (node (node (lf 1286289) (lf 1106004) (lf 1286289) (lf 1286289)) (lf 91880723694654925561987088) (lf 5436465223) (lf 16175145137)) (node (node (lf 47832446984211) (lf 126455112319016) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023577) (lf 53332287234073) (lf 1144050660901912768)) (node (node (lf 14832607389) (lf 16107044948) (lf 14832607389) (lf 14832607389)) (lf 35738356211759) (lf 122610245099679) (lf 3473723)) (node (lf 127004935774371) (lf 56630151028807) (lf 57731273498697) (lf 3449251))) (node (node (node (lf 1433759) (lf 12080021521) (lf 1433759) (lf 1433759)) (lf 12550824099) (lf 123709085556937) (lf 2039929)) (node (node (lf 1253401) (lf 139650057355316) (lf 1253401) (lf 1253401)) (lf 136902151184537) (lf 6241869851) (lf 3211529)) (node (node (lf 14966841503) (lf 125359358771296) (lf 14966841503) (lf 14966841503)) (lf 140200551866551) (lf 15101321433) (lf 3457353)) (node (lf 89464347826477860678565896) (lf 127008023044291) (lf 132506789404901) (lf 139269)))) (node (node (node (node (lf 873787397950718084) (lf 14362001413) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417261) (lf 119310502125705) (lf 16175177957)) (node (node (lf 14161191059) (lf 16644186232) (lf 14161191059) (lf 14161191059)) (lf 1396146674501730326) (lf 119311441748119) (lf 137454792966332)) (node (node (lf 50031738724379) (lf 126456320278586) (lf 50031738724379) (lf 50031738724379)) (lf 35738222026797) (lf 123709890977949) (lf 3408153)) (node (lf 1017911383462019235) (lf 11806208974138999439392) (lf 130307766132933) (lf 3490139))) (node (node (node (lf 1368199) (lf 1187847) (lf 1368199) (lf 1368199)) (lf 16040468655) (lf 1486237360290627650) (lf 1144045712428351662)) (node (node (lf 810731505810817156) (lf 136349643374616) (lf 810731505810817156) (lf 810731505810817156)) (lf 35737953558569) (lf 66526963769431) (lf 17114800369)) (node (node (lf 1286173) (lf 119860189937736) (lf 1286173) (lf 1286173)) (lf 106115557138589) (lf 69825364451415) (lf 3309867)) (node (lf 8412526040113757855876) (lf 55531042054213) (lf 131407277777095) (lf 3375473))) (node (node (node (lf 1417373) (lf 15033491552) (lf 1417373) (lf 1417373)) (lf 106114751766697) (lf 16040730831) (lf 2056371)) (node (node (lf 100615582834835) (lf 100067638165556) (lf 100615582834835) (lf 100615582834835)) (lf 101717107974297) (lf 136903762043081) (lf 3219847)) (node (node (lf 2214846487) (lf 123159664394326) (lf 2214846487) (lf 2214846487)) (lf 69823350956063) (lf 140202699579551) (lf 3375425)) (node (lf 100617059360931) (lf 56630687883331) (lf 62129454243881) (lf 3187075))) (node (node (node (lf 1187857) (lf 12886089792) (lf 1187857) (lf 1187857)) (lf 11363464596172608667668) (lf 14698602707) (lf 16712016057)) (node (node (lf 84628054252196339615170568) (lf 12214501430) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 9150449853405433495704) (lf 122610379350171) (lf 3244301)) (node (node (lf 53328528793625) (lf 139653010145376) (lf 53328528793625) (lf 53328528793625)) (lf 140200551833759) (lf 15101305041) (lf 3211601)) (node (lf 101716168335497) (lf 8486466154191170060422) (lf 132506789404873) (lf 10200743941)))) (node (node (node (node (lf 303109) (lf 15033171973) (lf 303109) (lf 303109)) (lf 4094009381) (lf 128107668906181) (lf 15906676909)) (node (node (lf 12013756563) (lf 98966247473176) (lf 12013756563) (lf 12013756563)) (lf 105015777091735) (lf 122609976533143) (lf 210015244501054)) (node (node (lf 10404368998033204142098) (lf 109964048269376) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11658617006051033448476) (lf 15101304989) (lf 3522841)) (node (lf 99517145063587) (lf 1597507) (lf 1062977070778040516) (lf 3440993))) (node (node (node (lf 79790579942186610048679940) (lf 11275395112) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1071961176731410598) (lf 14027432133) (lf 202317723664432)) (node (node (lf 17044108140563) (lf 102265856147496) (lf 17044108140563) (lf 17044108140563)) (lf 66524279136281) (lf 66526426882073) (lf 2040033)) (node (node (lf 10805813403) (lf 131954818023496) (lf 10805813403) (lf 10805813403)) (lf 12685058221) (lf 69825364418639) (lf 3359031)) (node (lf 30239724216359) (lf 918844288368394372) (lf 1071984270166999238) (lf 3482023))) (node (node (node (lf 647215) (lf 15436144742) (lf 647215) (lf 647215)) (lf 8855301943827363070096) (lf 1071978771065200838) (lf 137454121795762)) (node (node (lf 118209782161559) (lf 12080283700) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297241) (lf 123709622395033) (lf 3350935)) (node (node (lf 10805829787) (lf 136353804124246) (lf 10805829787) (lf 10805829787)) (lf 69823216672799) (lf 53332555800657) (lf 3506497)) (node (lf 8486285992611741450374) (lf 113812943986883) (lf 66528037642341) (lf 3383707))) (node (node (node (lf 663569) (lf 1187924) (lf 663569) (lf 663569)) (lf 103916265447589) (lf 14698569875) (lf 2056411)) (node (node (lf 119307280507029) (lf 125356540198966) (lf 119307280507029) (lf 119307280507029)) (lf 1414164371881811994) (lf 999920078253867162) (lf 3162383)) (node (node (lf 87046200935750735069642768) (lf 139653278580836) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 9371810785588751483038) (lf 15369789603) (lf 3424597)) (node (lf 128105521225897) (lf 48933703852103) (lf 136905372803301) (lf 12080021509))))))
set_option maxRecDepth 524288 in
private def p1095578 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x297438bc9ed0919101e3e7878880431c5c00087f7017a008400d881b0fde138c27086751026203c40f866710461af435786c1105620cc405846b0a5e1fac34f82770fba1f8c41386eb0dc615ec3b58743081a101c2f583c70ff6170c0dc81d514691fbe52d8717103600043fb80bd1352204c33388230d7a1abc36086050be220ac41987ef101526a6175867a9037204c2568a5a90071f7c3c2471780021fdc17580bd102e136c33d87170d7a1abc35f86c1105620cc40f880b1026199c41186050be21fbe407882704ee1fae1a283531446200a39ec24d03dd1c5e40b80010fee0bac26d867b0d7e207c40984c10cce203c30288228e1306b430185a08c370d0419f861a8dc3174c533461b8c36017236fc263065e0c22365c26306460a1a000c00113cd03ce03086df0e11000600080c910061cf405e86e101e61b2c38b477d88d615a2365c6cb144627944f881b9055e0b2c3fd81d5104e296c1a286750d7a1abc41588330a5e297413b87dd0fc6203c37586e30eae1e6c3d688130ad216bc333863b10460e4c18989fa8d971b2c38bc7ff058627c2365c2af0cf617243f680210036288c4f28261068a08e438b87fb0596202c36686bb0d960e6440f883310560a1c52e818d0fba077c37585f90ed629ba38bc5c90042006c51c85fb101e299441347138f561f7c3b546e180021cf452d8a1b0036007407d87150dd61f7435788330a7714bc34d415d825e141a000c8170e7a02f400086c110160ae4161815d10061ffc1a28a2282bb057426a881f09ae203c357883305720b2c40187fb136214ec41346db949e122229dc2770d7a20aa13bc021003611ac2ea8a0c82bb27c43f887ed00320ae416182cb10061ffc3fd8a2313ca07440e689a9094a128c22c816f00e903561d283f4800302f437080010cf227c41a286af10660d341a98807144e200a000c9f114e21b840ae8345102e02f43f780010fd60d341a98355100e200c06a826914460a9c38982ad0ffe0b7436d81b90ff61c0c13b853b00c11b864f888170e7a02f4010801d003628ec26a84d7103e204c407817d01f61c5c38c871b0dc21b8c372877d0f3e1dbc244850b10361af423b882b08d615a42038523078e12a251dca3b14e31abc4194a6f901e11ac2064a3b902e1cf405e88131476296a535c2d90cf528ee010801d003605f407d87150e2e1bac37087dd0efa1224285881b08ee128c291869e946f04bc18847358e6a1f5239eca3b146d1cd60f586e90e691cbe3e7872e8a771bac3ee869b0a4614ec53584a284ef007c00e801b0e5a1cf40f3838704ed29b60b7823906fd28ee51d8a5a94d711dc40d4a6986720a1a532ca6507a21dc63b887b094cf0f442d64a658b9206e40ea860f104e203c531c3d10b6129862e585ae94bf0f442464a3384d20dbc5194a5d8a5e1a7a52dc6bf103d29661f485be94af159c52ac69b14a727f43cd4a51847201d2527c77f0ad62936371879e94970f1c2d647a98fb61ea2524c7d30e3b1e9438e4a37946e20ba523c69d148b1f8c37187430525290e39f8a418fbe1d5a51fc6e30f9928f63e687cf0eb528ee26288129473183c5054a378996204a51ac293100528ce342830a94630d4c1494a2f86a61a72516c655094528ae1348329061528a6197830a944f09a41534a258fa2271c2d74a2384c20b6415347318dca1cc2510c5430a01287e30f805c943b15ec2f885be943705f44f8c6c1101526c616e81d50bf60aa44f883ef136128662f8867a942f19fc2804a158a521a7a509c26105a60a9a19dc33b00b9284613082d50551283e3ed877c941b103434e89fd0ed5282e174867a94131bac3ee869c940f0b84502c1ad0405280e3398a018d3a27fe3e489fd8fbe1f724fdc7ed003206b4143865b04ce09942d183b9002d26ce37589b293f31f343e787ba93ef196c14349f58a9a12a24f9c7d10ce527c63f6801913df09b413580168e571f1c395477188121b9e37387708d4b1a944f6c7890f9e1f8a4f5c3e90b851d9e3e3876693d31ffc335881293cf20bc331881293cb098416c82a893c70fa42fc84d70b86196425249e187b216b24efc7df0f5518662d185a1088e186402e49dd8b46168422383be93b3116c4ec49db8c5a116c03a49d9847a01d24ebc1b9032d27562d789d383d21eac3ef872c93a315fc32f49cf81a2033c4e249cd8526272e2d789c98e8a271e3df87ae938b07140e389ad935a000a4e1c12f0a0127061e3845e937f032414a49bd83860a4a4ddc51900b926e626c84a48e031c0437ac04d0daf1b5c37a46d18da2000a4dbc003009a1b443eb86f2936b1f7c39f49b38f5616b24d8c65b134d26be1ac869c87bf0f7c1d749ad80c21b543ec870093571c0403049a988f211ec00b49a783aa170a4d0c9a1134b198c49049a19342240c15d86731347198c4cd49a193420aec33188f6934319cc4cfc5d3132b198c4a64993932a264a4ccc2c511e526564ca8999035a23cc4cec2cd1179266e4a685d3129d26664ca82bd057606b44604997932e255c2668934932f12dc25d8938932b0abc1438993856a23cc16288d6856b0ad415d88da8b9b17344be89830b96261a2e6c5cd12f2174c4bd45cd8b9a177c4c049919322264c4a284b71291264e26184b112ad26464a8895f095a25d24c7c6610cc6252a4c6c02501260504098806300b9) (ReplayFast.packedGroup 6 0x1445848515111221fc35e84ad0d5e226c297869b0fba1f7c3cd898d0ace21ec271886b02fa2afa544c24d0c8927be302842f085a0ee41fc47f18fea20ec3f8477f8f9e1dfa4c6c893113614bc55845498a9217c459445b584d2197a2a4c54900a22c2404380810a121454444887f095a1abc35e889b112614bc34d87e30fba1f3c3ef87890f36123455783c7151915262a4857b1651152635e8051161221fc5538515111212ac03280670d5e226c31a852f0b7e1a6c1e3871680a32c2443f8883154a225c02884db0cfe11dc4c6865f107615242da84a900c60cf41308a88931b220c2a48aa5112e2c242da805110fe26342be8a96931b11dc33f84a909b621fc031883b166e03a44f78a968b6b220c552889700a2135c43f883b00ce16d41d683f50af62a5a2dacb090cfe220c23b85490cbe141c59a826301372a544384051954a225c35788830a922a9444b8b0908ee128c02880e50cfe16d432f8515111221fc563886b098a2a8c44d80bd0d2a1b0443b817d01360d1414f8289152221c4161869d01ea1f8c38cc7cf0e3116d659885068137018c027865b0a0e0c240984051913615245848883154a225c23b84a1078e128c33f80830102018c028804f0fea20ec02988730d8221dc1a98b170cf6172404d865f0b6a1a7444887af8f5e1f9204dc09b067a044405c8263131a141a58bc89b10e602f41578b168edb1f3c3b647498ec61d2259cc0bd095127be3fa883b002e27bc4e84b378132141a59ac063009e2cce04f813093df1fd441d89ee9663018c027826904da04c2597c57b16552cb600983ef01d212a2595c2610cbd2ca639f888c964f271c3c54b2584e6197a3aecb0b0eb92c8e34d8b2195ba1f8258fcaab0d3d2abe25a8aae963b16b458dcaab0d352c6651f8672962f0a5458ac7490ec61fa434e4b1389a619ca588c58f0cbd2c265848afe961f0f1c2464b0d8d3609343f2864316171efc3de4b09809e014c35f8520960f17545334b0587a211ac2024b0395a61232580c2670cbd2bfe552889695fb15ec0d685f50b452bee1a6869c95f30f4457bc7170d352bd606482b9151e0d4c550829495e7004400a848095e30a544e782928e071c0c0304aef8bde167a576c3d115d712343c587af8f7e1ebc2d64ae98bda19ca573c7e30d352b96294869a95c71e343d287e70d352b86529856695bf1e7c2b547cd82fa159c3e6867295bb1f6c3c98a3a95b70cbc18747a38f4a1e8a56cc65f060e141a56bc26906de1a141844ad582fa2a3c2b38ad390061e6a568c69b159f18f4566c7dd15971f7c3db4ac984c60c2a563c0830102037c562c2df021d2a6623584cd0ac9293605e84a48dd7098c18446e5953e197a371c5b10f5e1b943a282928a93014c0278a4d0dc615242a685208dc721fc37188930cc61af444b46e38ada2934444889b10fe148c28486eb10e62b0443d8a8b113621fc29184d7157a224434d87e30dc61eb454c8087010210b433d83c705ba2b0e2d685d710d92b0652a8ab08dd7226c43f85230dd52ad64ef877a8dd72a2c55a8891157a21ec558879b0dd61f7440d8abf8d8221da55ec08701022ae61f485f909ae10b255ac69b0fba1f8c37586e30f361eb4558887b1572198c44b8ab51577135c33d4ab98d361f74375879b0cd621c454582eb05ca21ac43b84c5156f05f42b34ab58b92183c4368ab3838616ba558c4c1155f11ac2b24a4586a6291440d4aad8fc61d0e3e7874295571f8c554c7cf0f592a9e2f88a96954b198c43f4aa3809e1fd406f80e501692a863c687a50e8d2a7e00880130b09293643f8a9f15151f3652687cc953f019c031856d0d5e156a54ec5c90be217fc448889303862a6e12681ec9533181454bc66711192a56335887e95271acc2904a91814a02ac1448870951f03242474a8d885a21ea545c663112d2a263358870950f093431f4a8585ba0aa2541c1db0b852a061a68a148ec31fa41c886e98dd21d8253fc46b0c7929f6235864494f70b443394a79819220de1a382948fe3099413380168e7f199c43f40a78e7e1f7c38a4077906e1fc403b80a7015226da53bc67f09f91b563ec86d48e031c040304a7587a211ac2d78a738e261012538c63d13661eda537c17906a20e52532c2e90415296e18a8390949f06e42d746f38de60132369c5230a5213f444246d18da61b4251dc20f042613c408b811b086a10c44db49b98caa037c4dc46a1869a1a8251ac18d05420a2a19ec09b01d10cee19e833a944f11141df4a1b888a0f0a4f8c9f11436230c2f1893a943717ac2f088cc941b25642e5895a93e327c44bd45e58b92009c01488110bba1794414882513f715ec2d142c7858e00f407d49f1927e179446849e98cfa19fc4c5852912d5279e23b850709fa12a404c851b026126ee28d89ba90570ce4144481f87ce16fa407c3b90b45202e0e682a88edf1efc3b747fb878e171a3f5c34703720a4a3b8c7710b5909de0dc82a88043008441789e704ee1ffc33488230c0e1b043fd82c1101509de05e88130cce208c35e86af0d7e1b0430285f1105620cc40f880b101e209c3f584c104ed279e15780010fee02f433d84ab09c6138426d8813101e207c40b866b0ffe1af435786c1105620cc405846b0fd614bc52e87dd0dd61e6c3db8569071a1902010c82f004227a24d8c52f10370d4c34f47ef8a5e)) (q (ReplayFast.packedGroup 6 0xe3a5d5c5f10c0a24f25d4c35905292e9e22d83f2936f2a3c4814885823626da41fc07f00f615a23c6c885001e002c006878c8ed3093441f470d8e1a28ea001c03108a20f740018768974b238c29288e0974714944a242c597460b3416288ba9747230416488da97432e845d189630a6e255a5d1c5290a5e25525d0c97712c214944b649e993d225d22aac5550aae003a22ac45508b210b25cfcb8d075a12925cec46908c61c025cdc16902652e6611d8196972f07642e34b958bee16fa5c9c459075d2e3601c803509492d265a48b8c97230d341ac88f296931a7c5c58b48971f05a40984b8d9212206c4784b17804e2c5a5c5c3590d3d2e26037855a965b009c012828a953b099432f4a2980da01a42ad4a0382da03aa4edc9db1406133426988ae940724e426888a693b725d445b84cf128121a62c085be90cb099432f8191050d0126040804890c3218445e82b91139218616582b71141217e07282a690b709cc01a80370555215e02c813090ab009c012828e90a700e401b85c6909f227c16f88d690970a2c1448227036521262fc867a908f0d1c15b838e908b181433d484382fa0b2c1cb483f868e0adc0e1829314860e3a41ec2b7038607b401584b9151d20ee3de86449073174c501481d88f22cb240cc68716dd1fe62e585ac802f20b400b47f3903220ea3f6c81510711f7e40687ec8fb720143ef47d990421f6a3e7c8310fb11f1e41a87ce8f8b20443e347b590021f123d2c7f90f691e6641487a48f2f20943cc47938ffa1e5a3c8c8090f251e3640e87908ec71a04514475586c2276a03ac7f50f19012e3f987628067008c019401980321d52024c0230095011e01180468087008c024402b80f200aa01fc079007d010603c8042805700ac020403f805600fa021c02b0085003e0078074801b003403a400b801601d200bc861002d20ee42980169073213c00b47ed9092005a3efc845002d1f6e42b80168fb3219400b47cf90d2005a3e3c84b002d1f1642180168f6b20f400b47a590be005a3ccc85b002d1e5e41f80168f27211c00b479190aa005a3c6c83b002d1d8e41c801680d701ac00b406980d2005a01cc039002d00de01b8016806700cc00b47558fda005a036c06d002d00d601a8016809b1d5402640038eaa000a39cc7550e7101863cc80608df31ed437c46dd8f6a1b7236cc7c70db11ca63e387288de31f1c378470f8fb21c3a37ec7cf0df9023e3ed808e8e971f6c3c9471f8fb61d2a386c7df0f211c2e3b1871e8e0f1e943cb47058f4a1e32336c7c50cd9023e385808e8dfb1c3404740618e0e018237cc70500c1013637e804c8def1bdc02646dd8df20132001c6dd00051b6636c800293cf0adc54e49cf8cfe279a4e2c02d139d1b9601789c4813f027c3724b3788fe2cda596c00f16592dbe23f815c8c37185c30d4a3584d628d2520c26b148128ae1788b6e9453098c51449db8d0228aa0cec03913b505fe03d817e803f007c0ce40d3805a034a0e4c02f03910f6e01883da87bb00c41ee446d80fe11b2020c01b008100fe00d803e8087006c02140ad803a02b255dc60515752d561708b54958f136c56340d580720352513c029144d286e0148a1a867b00d419e43f980720fe21f9c03907e50fde01c83f687eb00e41fa43c180520f02025c033009511d6043847488e7021c23940b7804a02da05ac025016902e601280b884bb021412e425f810a097a0c3c083030d011e0198046809300cc02449d980722762074c03501d103ae01a80ea83bb00dc0ee40ed806a03b21dfc029077d02ee01280ba84b7021412d41b7804e06da0c2c0830309078601b81e083c700dc0f141df806e077a1e1c02907850f1601483c48367009c0d941b5804e06d20d8c02703612dd60128b74970f181c33d4b8582fa0b0c1c84b83929619844a84a0994121eda5c0c3a50b852dfe0dc83c70b852df626888a896f70ef42d34b7982d20c2a37fc6ff00c11bee02687990df52dde29b848c8f7f00ec120820a8f7b1ef43df87a096af2b3c29d473b81920acc14b8aa109251b5636a80028daf2d5c2b4424f849e013436b873a96eb024c0a080b896e7064c1844b71959a18fa5b7c04509c6043a5b6c0c911512dae4f68a8e96d3138c33d4b678d8225425b2c1c50b5d2d8e2a686ac96c311dc32f4b5f951a237a3c4c7cf0f12123a565c63d0f572b2c3d54b5d963616ba5adc60f15752d66307867a96af11842164b55835a1b2a5a9c3bd0b3d1bb603086ff0dd91b9605086e496a307541524b4f8bc62a1a5a6c35905fd2d2e4d7869d16930d344794a4183b60ab21bec05900ae18821bdc37d00de0dea3c2c2b902fa2a3c1c88a410f092d1e56789ae9507160c5414b45819212f424847af8f5e1a723d6c7ad0f9e1f8c34e4b4381ee03d40be88cb007a24e25a0c51d0a3e017259fc52d0ad2113c2464b3d80b2016c1a14b3b82de0dfa598c46b0baa18f2594c28b050e052c05a49dd93ba2c5e01485a296130adc581c34705252a9e333894c8dc7070c3714a51806e2942551c1670a0d2a462ff85a6951b19ac334894a93df219403a47d784221c0237fc7d70dfd186e412861b11cd2636473866b12951f761b782ac8a9321fc54b87dd0d7a0144584887f0a2a222425685491122122c04380811076019c28489ef10f60f44357889b131a14bc58147dd8a12) (ReplayFast.packedGroup 6 0x27e431f4c7f897a2bb263ec873001a002c00787da98f7195c32e86ad095205ac0744c7990d60034007800b0f4931de158829298eb11a4288882498e705ec289856698e3197415282a902d603aa229c42f08a610aa634c8dd11d631a44704c6f917623a446b88eb11b61da446c4c6d883e289a635c28b012e2ca2618c24b0e0100160028c3095ef001457b4779800a1de25e9c00517a501ae002806a945300145144069800a01a201ac0050069216e002885a80db00140364037800a00da5c6c005171900e6002803890a700144294b9f800a2e7a5a0c00516812ca60028b288677001419d49bb800a26ea30cc0050c310176002805c98d317545764c6787a229cc2d64c658446096a631c14302613186360885498bf02d41464c418cae0a2261fc6670f2d2fae0a28132965b1e5c33387ec906319843cb482d85120a3417481b290530e6c3b148258a5e1592237c46f089120860e085ae902b032407a481182ca03aa406c5370d3520261fa84a88a73031c29c848e900b039c156480188c219123fec1b9040d1fd629b848e8f2305f407a473382f21c02389c0bd068a0a9a163c5370d3d00a6292848e804708d412d40098c8e1ab2003c23903bd00160048005000e1ff40118830804f1c4c2d6402380463102012c2c70e3a1cca011c0290046009401382d90515186e1a2869c8a7f0b541524029987e200429f880d100a008c0128009000e00140138029068e1e44242c32f051900a624280288bcb12cc5474485987e200401182af165900a661f88010a7e203401180250012001c0028027090a1d0c3ad87fd10620a2c14682e906261e4c1c7824d105a20040118025004e0a343fa8029102a199c412861b152112160048007000a20245f58805052606e414a80bd187e200429f880d004600940048007000a009c14582e905d61e4c3d281c3019220a43f989e31022179440a86bf007a13243af87a30eb61db438c8009000e0014410817d01f61af400b846b17a212142b54beb987e200429f880d004600940048007000a009c3fe883118be0a2c146882105d60c4c5f587a498bf30fc400853f101a008c0128009000e0014013828b051a0ba41898793071e0934364882c98bb093453e4c5b86e20c2210ec21d071d3026604803e98b305cc0854a5b85620d1c52d4c578bf619ea39dc1c307a21cea1afc35f18ab031414a4c538a521a7c278834502260c2a628c6dd0ea130d661a87ce989f03442474c4d936a0a5a625c4b10fd914fe0048005000e14fc624c7b50cd61fb229fc023004a009c19c828c82770e5409d838e879b14fc1e64c478a4a2aba61ac6650f6921563e788358cc61fb2011c009000e001401188098f9e1ff6331881480ab05bc0b4830c80471af461f880100aa21540048007000a008c19c87de804701541c28009000e001400b881510121ff401186071869202661f880104c2201402a885504c61abc41a8809068e0c4c15b824d071e1d5c4fe89ae962f170c31381dc80ab19dc58b8814804701540118027188b081c105823304b5211e1268846988712cc57a4ad394be2b4c5584b178cb62c5c61a4c418f6a30fe3358814987b17e41f94c3b8cae19740c2815f186e140261ccc07072130de0b18184986b199c4124b458a5e2d22389c71308150e260e180c907a2177401e8b450f161e3c398870b0e9207b407c83890531114e1d5845307f130ce1eb83d9135930c619f834100b930be1a2830a985b04a42824c2b88e210b2614c3a507f10856118818b0429309e0d685a0984b09342f4864298470b644f282a501220db40754c219112003400587d8983f0b641524c1d85c61b2a60dc16501d1306630480450855305e2cc859b08912bde006800f00690f361e68af6982b2aa45334a1f80fe01f432147798c3a287a026c46d009a1de25f6c57b17d90b2616482c1125d304e165817d072930461ac8838981f11dc26c8bc0981b06f42d74c0b869a2faa202c3d10809302637886f6980f1ba43d3476b8ed610121e4c3c909191be637c817e980b138c4224c038b42169430283be97cb2f944a34b1d879e2c72600c2490c7d2e7603f8b9c8ed7200c3b54bff821a043c0a381849093138c4244ac581be136c5624bfd869a2eb618a8bac961f2c3c2e14b8f971e14125fdc04902211c9e39384fc97f30fbc3e74bf788fe2fd6136865e97e3143c5f84bf3869a2e1618a8b84827b12d42358aaf027a15a2233c4670c792fc608b84f08ff706e43fd4bef82d2028a393c1690a091be637c8726887b15a421e856697db17cc52c435d88ee2f021adc35d06b626aa5f5c17d07212fa6438800b001e00343da4be7801a1e4a045c00d0f9d0076045848e8003007400d800101ed2f9647b88a917c225125f1c08d091d2f8623b84db17812f7e29f8af697bb14bc2474bdb92620d1c4834bd9876216925ebc87310d62b1c4414bd582f20e425e9c00f001600da5e8c03d08192f3e2bd85ef0b412f360e18a44979717cc4fd4bc98a26144437a44658a2211925e3c9290be224aa5e2c46b099e15925e1c88f10ba1c025e0c0df09452efe0e081bd135911962328564977b168c2cf822903612eee126838e9773037c1534bb7849a210a5d5c5f10bfe2eac2358980976b1e8c2b24bb3976625242578938976712b425a893297631ba43f44baf86b226f25d6c24d0582))) (q (q (ReplayFast.packedGroup 6 0x21fc3f18a3f11362aa4203805110f61cfc44685490dc227e44498873112201d426b84e311062224435887703d62a3a03acac70dc221cc042886d0386014443d8087010210b41e385b0809f2b1c43f87e3147e226c203873f111a014443d8637009e2a9444b89f915160ee43f886d31576197c1758075034e16843498ca68da72a9444b89f9158e1b84028887b0a9221fc3f18a3f1136101c043808111062b4421684e30da52a2e028887b0a92021c040842f0852135c568489393f22244042889310d927e656386e10e7e2234028887b157a2cd2449c5d70d7a224a44dc05110f61cfc44685c90c0a19cc44b487f90fe2a2c4fc873f111a014443d889b166b220c4448c050da5222644182eb0da721ac43f8873194a222436986a5819214bc3528bdc91371cfc446805110f618144fc8873194a222431b808701020194031806709ae10bc1dc87f10e261abc3c68caf11352b1e028887b0e7e223465288891996225c43f84ad098a220c43582eb157527e6028887b0e7e22344fc84ab1996225c16c8844952b19f43674a73849a2c2c31f49f98dc22bfa389c67f16c11b86130873f111a014443d8ca51112152404282d910fe21b455d8c05110621ac0be88770dc21e7c3d384070dd21af43578893113609345ee8713182521de00881a716511b8665288890c6e0194031806703d6159c285878d0cfe32ca0f5cca5111214bc0f5889a876b14a42b3405180a21af457f438d871a15a204dc26f0cbd014e2f386e107a229ca028caff00a63294444889308d601441fd873f111a019403385490d5e18d41df83a7074a287444885d51529020e31e807793f219ca028caff194a222431b873f111a01dc2cf8083112611ac2d183b500a2220c43b88910baa1abc54a8075034e026a54ac893194a2224032806300ce226c31e87b713fa1a6c2918529192121de43f806500c6019c65086370e7e223403b859f0106224c2d18199076a220c652888915fa1b0443688770bd6093453e87bb0e5e279c43589a989b626a24f3c03d059607ba1dac0770e7e223465288890c6e0ed4448859f0106224c2358aff01362bf443685eb0d5e279a538ca9517d1279e4498ca511122d5c44d43b580ee1cfc4468ca5111218dc2cf808311260ece23585d504932b2c53341eb994a2224032806300ce148c292878d0d0632c459a4077954a225c2e4807711061cfc44685ff112617c444883d1194a22242358a7080ef01dc449873f111a17fc57f41bd84c2037c16b82a881071cfc30b888c80ef172439f888d154a225c30380770f7621b4652888908d62a2455f4077954a225c39f888d0c0e21b403b8083056e2afa041c86d09162f5c1658abe80ef172455288970e7e223430385f10916026c3b687430e5e1c64652888910fe1304448886d08d6020c4398bd704c20b64563803d17a20ed41d982970332069c0f781eb000e09240de80bd00ee03da14bc26116523274008800681071cfc446860710da020c435803d13ce2afa041c73f111a181c43685f11122070c041808105d6136c08780bd052d334e23b84fc94cb17ac53f40858e7e2234303808501022992668c2e7051529960d68a64999f1a1432f4c7786a631da666c19303b931461978696863f314418f403f8dda00fa665cca51112130c43f4cc9817a27d623b89f4998f07341524cc5859a19ca568c3c7194a2224032806300ce220c1fc848d07562b4203ac47b08f201d2661c6ef005533060db8196997f098460f4cbd8d0216d265dc4770b692f762568bdc997306340d94cb7856e174465ac1c30b5e1ecc3a48a30996732c432f46eb8d0e1baa504ca09169d32c623f847d00e932be294881a8d4b0d4c3524c15982a1f8a618c245186132b61c08310995711f432f4541818e15042474ca988fe04bc34385008e7b00f4165873c966b18dc280865f04c62cd2653c65d08f6317a652c6bf15fd328e1a989be934f17d44d34ca18cd62fa264fc3a70cbd32761458091165132661d683f483f30ab40fc82a68c6f18dc57f4871825e0c3a328c4bb15d918de64c873f111a15ec328887b0c0a021c040857d00ce21c426b83f90852164431b88930b2a152426e888909c621ac32980850d5e1a5c44d86790d820c4c34d820b10ee1fa443686e9176d3266438865110f6137444484d71106019c2a486590ca601940318ad18a46149464e46518ca21b4e357889a8ca31af44498651111211ac39f888d0af622442ea85490da62b42328c73f111a15ec44886bd1126175403388710956152432c865300ca018c26a888307a22bac2b786b909fa326444d4637810e021403280670ca21adc31b487190e221fa54bc17d15c121c64388a9695870ea41e148718a9219ac43886bd0d7e1abc449888911361b4c34d87e30fca2aa4585857b11222b0c598887a958715ec4488087010218142168a39078e2b0a369c6590ca61b4a64ec4fd0f19326e097850498ff175463f4c998a6e1e3264bcb7303b9325614185a099270444087809101d91a7e1a2869e992329dc3c64c29885a30a42174c8f956623c2003c2a9000e0a9a645c14d144e004c05a414b85160a1c0a58c8a865b098c143832b86560cb402e4c8d84ca15fc14582870b42168c0a58447191708ac02e4c8984de09c43ed4c8785d20bac0234c8582520542641c66b11ad1c1e38387e69903) (ReplayFast.packedGroup 6 0xf4449f4c7f928626244c28c7f1171358e6ab8d4104de1a1c00a83450b920f0c1e0805b087e10442fc860f1ac6148c6b5865918a206dc0cb81b91ada35bc6b88d7396ba25e26b8caf1111935be58f89809adb25fc33488ee9ad71a1c6a2cd450a0935a64bb8953095a25826b3c22d04ae18526b2c94f0cc6261a6b1c62f08bd35866ae859b0afe35041378d430c5e357e2dc81969abb1a1c6694d5b92be14bc4ba4d598b06197a6abcd410d0e35242a28d558d2e0ca43674d538a5e25ba6a8c287051a0b9c05a4d4f9a9e354445484b91291354625684b3115d353e4ab8945098a22aa6a6c97b1a97199c4a74d498d0e140c6a2c3030d2d35066a28d409a8f198c46f4d458afe154413786870d52197c23b8d430822107422f4d438b3615fc1378015077e10fc22f83f70b76065a69eca8d1a7a23b26a0c551002a1aa469fc3c3078210fc208845e9a7b1984473441b883610fc1df4d3b8dca0a4a552c32b154934e60888b87009134de3408271062134d626184b112ee150c4b049c388fe270a699c1ad05c20a3a698c6590af6129425184591931091e0068246890b098c2424cfb80ba0cd467d44b78a4a12dc2464d2f8cbe099413380389a5b196c1454d1d8af6073c68e4d2b8af616fc2e385f503b930262bd85f50342277203bc5e7059a093403b417b82f605f46044d298cfa1ab203bc4cd00ee29f2693c57b0bea1702442c11711092eee1668bba810315ec0404d2581ae0be2691c1d1055903861bb80e1055934861f780389a0b039c6824d1f8996131c453480586ee20124d3c57b134d34762fa85c29a3719844bf4d198cce254a123c00b001e1f1a10ec21d048e07ba68bc0e508f612a22aac55701ce0ddc0378a410b7a1554254847b00d1345613082d516a105d60ba87009a27003c005800d0fe5193e13082d50c9d2d8e3418b629a2313442f48d0119d9343e10482070442096a686c26105aa21fa685c14d016934265948a49816a015c0d940f785a200f43398a4901ed1cd6168803d0e6a19ca683c1a705153416315862d1121340e02484e5021915562aa84790951340651e86728af3012408681090af2139267fc10d021204fc2bc81848d0b0dbc34286ac99fb099c13287c699f702cc144464f83aa0aa219bc64f0c9608b219ac337066a017267cc47d08fe1e6267bc2df05ba011a67ac2d504c2052a3c2c95f116e25ac497891b120a25d41a385250f0933ce63881cd006d33c6340865e99df16bc4ad4ced849a304a675c19f050d2e9e2e08ba70b8533a6023842699cf19740d1833f051933962e385c10be60fca193c1db039a1852099c30f02ce04ca192c327064a0172040c5f30101338e34b821f86660cc402e421d843e0872670c2b7037628c266fc7e10e3e2d3266ec3310611321e4ba850b12d5013e0278c868297013c0a5432d809e0cb2646c04f19190016027800495ef013c57b4779809e1de2006c04f0019002e027800a801f013c0074555809e15525a0c04f16810cee027833a9377013c4dd419d809e067230cc04f0c31011e02780468087013c02149d9809e276202ec04f00b9336e187830917d7059c5f54cd9809e018c005800f001a00e42e24cd78a4a297a66ac2cf097e19ca665c67d0cfe25b208ac6f7022a1c0a659c57d0afe1f3a658c2290519022e027800f011527be02785510aa627ba652c04f035a309c2d184470295328e4c483531259324647e81c312e130ce1a98294984717543d74c1b88f603a2195c04f065508ae1158229051d109602785f908521094271804697cf128425484d901d12f5e027847d137613f25e9c04f001e2f9a5e1c04f000a185c5a9485f809e0aa42e1885f0b812efe23b8b9f8a0e27d427e8b97828a225a5bcc66312092d5e0b78b78968b196c2e18869166b08ec0ee4b27896a297a58fc6a3155616ba578cb1f14c11c462978af48e1f092c31f40d3868e0aec57840ad81a602b43878710897b1ec438284b50a5e297a249c3d1097a2c1c593849295ff196c32c816d17dd27ae2cf85a7085e15fc02281b08bfb17f44f54ad181ca0ab2563c27104de1ed255fc62d0d59225e0b28896957b17cc2e04aa582520c3a545c0890da129c625685250ac92946158883693f30ac416088bc9137141c27e81450261225e04c81309127173c2e5893e9123013c0058af6911b2534444c66b11d117462d685d10b962342441c173145521fe0e882a48f2302ac161879090f706140c38147008a04323b5ca2b008a06140a3810c876f12b42e583d1076e11ac3b58a5e90e708f431940f5856212b406480ab02fa26fc05380f490db10ac216843f078521ae11a820890bf05ac4ec481f8476018e0278062871312f41c44811870a2d123f8c2b919451b4e26886d28f9b09b442f4631809e050402e462f8c5e01cc318478589721e121c4c2b707111cfe0188c32805f00bc5df40538976014a328c5d90ca11b861348c228dbf209c5e146d3859e1f3229cc4b30a711196260846480070e8c00146378cb22e7a2d8c583172d152634086de83d7026460d4087809e0034005800f0f310216027800d0016003c3ef4081903e019a03ac0991021019e027800b001e00344294065809e2942031c00d17a5014616f8c04809f019c032806314e22bfc55f808510da013c56386e1056e21ca027caff157e2bfc0278657158e)) (q (ReplayFast.packedGroup 6 0xddc1b48375030a0dec32e847f1b7202e405a800505ae0a1a6dcc3451b72373c673c9510f9e339c6a14dcf8cc6253c4a488c511522484688c2cf1a2136ce6c585069b1f0b5c6da437b86f632ec32f4d49912e141a65dc26b04da01b21bdcaa3001628f428342a3813e11146c78a1b15860f14009847d083e28f433f85150a0e05bc3558b830546156c03986c106fd0a8e252865f05461b041bd4b25800a2c9251ec14502ce04c232ac4771b650c0e51e8bba85f3059c034847f0a0106de4fe8b8a813f06dc04f859b0caa0be434383030d2e0cc41998301065201741de83bb0f32352401b80350a461aac1c082a90cee32ea181c687046a368c3cc850500d60c0c09483bb1b9d32ee2c683990f321f3c03686510bde374a64dc2690d0e32aa3ccc68708fe326a328c7f30f8a19443cc43998d0e32ea17cc39905f11dc64a0898311a6257c45b83d1007a1dc26eac4a90942136c0f54c8f922e323c45f4dd38c6a019a6e6cdcd12a536be2518daf070537464b888fd1566232a5fac33505190be632a809f0b1a06dc17c837b06fe368c33f86970a0a050c5fa81309b9f08b402e4dcd928612bc4b04dcb92a624cc4a78945129a37261e88c229b8f250c4b08aed1309371605880a29b87098464e82a88fef262c4a0895f1306305434e400180021fda6e0c68309f90be635582f88927251447b8933129a22a4249894e9b7f248c48f892b160e24b26dec31505fd36ee331898a9b73042c14f811085f306dc34182f909fa11f423f8da300d20de26dbc07306f10be6341809f0b3616340db837709fa197423e847f006e00cc01a82a909fe362c0988059028604fc1df8c03051a107c304810b05f136d6130828a9b67152c007800b171936be07283eb007135162088857874a0fca418c09901d5027e0db809f0d0e352435588310d7e3512418c09f0d0e215c0db8daf10620ca434b48319a921aac32a86cf0a8a20c26d7c09f1a921aac34381b70d8635166d7847d1a8936c6576895e9b5f0f0420f8daf08ee11fc5144daf8d0e14140978dad971a28a26d5c00b002d36a62608956933300d40034831801e002c418808a90af027c34381b71b46351215ac2b5120a0ac449742b5856a266204fc655036e027c33f885706fe1b045c14d9784c220aa42bc6551b4e215c6cb4da78aa2368627e8d4188fa11fc0364857801e002c42b83c2813f19fc0db8da30a0a01bc6d08b830bf2027c6a04b8397063696333866312f9362e0498d8a9b4711f423f806a9b430f041e2801310ad363e20883a507811cee4c088d1127e240c45a873b12b9124e06484929983093449446118ca6363a0dbc1b70c2233042bf859b1b420034096816f09fd36861378239032d367e1b8837300193306308826f0d0e06dc00a83c30782016c6a4816f00ca36843078c511b3e33026d0c68718a234f26cfc6870cb235126cec8cd12f223fc6cdc69d1a7f2aac5594b8f91ee24844a5894d196e2312308c0150022184432986590b1a0f0c02c8b8f09f918460db86110b3634fa6ccc6651b2319ac4a84d8d8cd6243269fcd8d1b2205bc03281970cba195c69f85049b2313fc0918065032e197432b84fc8c2306dc6c88411002a0f0c32a80591b1a00440068131047a13fc6cc867f0a0a11dc2d8855b0d7e1a5c36186c70c22067c59e4d359a6a254a6ccc0110262365e35584fe9b2b1ba46764d93917a33b44504d91802a0f041df857f0b3601646c6cd8d0cab05bc0b384ff89fe19542814d8d80ca36346c7c657032d363600880650262141432e81969b1705040984d8991d2238447288ef11d6237425e8d88932f265c4a0895f096a25d2531c961130a298c4a1405388d6014a6c4c8e911c22c1c46e4d6b919e245c4958bad11d10436086810f028e02e26a1c66b11d932464b88917125623a45c288b28c1b3244465438388ee12820dbc1b700e601c4306837f0d820e0a68dcb5d12990e0e0db8d1b00e201cc306838306fe166c2bf8d431ad60ef46c3c67f06761a5a6c2c3351b030b4c1434d6b84d6357619381969a8701c40db80730c1a1b141bf460d836e01c400886830c1a35060988d3f82861a5a68dc1b700e601c4008801507860164098860d06fe0e6633f83990d2d183634185510a0517de4ac897914ce24ea0dbcd41002a06dc30585ff078106de6a0826f0b9206dc2bf859b0bde17dc3068523032e06e44c78b5d1b0d0b161628672931f262c314c66312a518366a081b70bee005430083bf00b217bc2cd857f04de1a1c00883450b92140c1818d808bef18042a886291aba350a0dbcd410d0e00542e483c30782016c2fb860d1ad6196469f8d49131e31440db498f8a4609bc0cb81b91a36263c5ae89829b0336040cb81b91b0a36244e385af1b0d36263f2869c9a7f15443148d3e9a37346c4c54d87932a260a6c2c98b1b0719944774d8180e601c4143828d016a307416b83809aff070c5ae4ceb85d233aa6b1c2e9050d354e6a989589ac325c4297895a9aaf26244ae852f12e535066ab8d4104de1a1c00a8011068a17246b1857f0c0a166c2f88607077e358402480590a46152c2a286c118a230dc05c86750cee04440cb8d4f037235dc6be8b1f18ff31fc4b04d7d930a24ac4b8895b119e22cc29d8d7b976233b26bcc4bd160d35de4ae8d75930235bc5754d7193122d744c04d6f9302) (ReplayFast.packedGroup 6 0x28f46f68287055e0b8c05a8091094e31bc2918d350d361f8c554866316fa3742637cc6f0ce530462588991156a198c4a9894d129e231460888f698cf2e0c0a18a270c1217cc28a851b1376166c2c683b10b921ad46ed899118ce246c4c188d312a224bc4e589051a860cfc4d04c678d6a146c4dd8509134a2ad47138ce7067e268463380a51c49389e66283269c4b1f2c3e48a0f136a12244a688c5161223da633cc670519272e0e189cb161138364ba89411316265c4af8e0b14ba27b452f4ded947a2fd2691c65d14792c260e18b0899bf099c3e74c6784ca099c41a4c4d989a1dea4d0c68304c22cac23f8dd6864f198c46241439706268433f8697028617bc19386cf06723612193cb830286268433f86971c1a027c36385f50bde0c4c2cd83bf167a319c48d898b130e234c497824d069a2bec3f486e9108e0e3c48282af04c20a9c6da82a5064e37da633cab50c52198c490894f118a0d340fccbbb17622bea0a1c9a1170619fc34b8e0d013e17240fc8ded12ea262c4a0867f0b1a0ec42e483bf12a201642608c670d8a385423b85050e4e050c3894c679306250448d83130b9218544c3846b18ce257c23b850509fa1c9c08988970a46152c0a181b51a461a6c66f89049bdb262c33f86c71c4638520fcc9a1170619fc34b81f91c1a17246f686030d8a18a4331890d126623144a48921069a0b342668e171bb137b6367833919cd07e64d08b830cfe1a5c706809f0d861b1c30a862f0b360efc21f8b3d1c460fdc6f381f90cc6243457b8dca83f309846e782d5193611fc6f681f901b633ca711c4770a8613f2710c34d1775387e57d88da9c3b244c57d89269c3709845dc82969c3338544c54e1796321f8a1b3c91b06ce366a5edcbdb1239385648d87f7069a24ba709c917069a24aa0b2c16d02c938461a989089c17356c4c5416582ca13fa09fc13f1665094e129822c98230af46084db18a5e243a6afc26105aa0a1a0a1c143166526865c1858d013e1a0c34b86b11342357c6d881431666197a6d8c6830a092ede4b88a6712712c1646e88e5160a23a24d0c68317061acc35886970d6a163404f85c90cba11dc23f8991176e318c70585230aa21a9c6a288531c1a0efc30a8b3d1bda26844a08db1130526864d087c91006198c7014e0f92b62a3c4594e0d877a00146c24e0b8d06140a5dbcb830d62027c6af44bf915223145db892086f70dec4af8951096622da1bdc37b128a12fc4544a75932e25044ba898312be29d44c34d5f8aa601bc03886830b36163427e865d08fe1ab40348d5f0c65101647a88fd11f211ac2024e0985ea0422703c8f514be2402202c8f5080a2402702c08b001a20d2701c94d128a252459389329c0316bc4b84dff8cba2e646d14dfd81622fd2443c83f110d37ee6c688d895ef2bdc47b4cc1998223326f6c2d51bd937e66d2895090a7019c2d888529bef024401a4af7868e2482418c1cb032d0b6e57b81d1054a0ab416d88309beb24241a988f09be712940488b8c9a4b0ab41528d250069326e27e8c9b0a0937c66c5828c9bdb0a9c152803503ae22426f2c35911ed326e0b48d8a95ef002c57b806305590e764ba88b7098a25421b3c35912090a8e48a834d125106d60058130813f027c151868706ce0e7423e83a91bca06d42cd85b5193626ec6f686c1070137be34e8aab0d3a1f945858643130224fc533895c9bdb0cc411a4deb8a46141a0dac2a30d0e0e7423e8de507520d9c04f8445078a183c23e8c9b13761a1c0da4de78a8a117a0dac5b50d820cc41c08235036a197a64dc47d0d0e379c56c439d813e11141b3839d0b1a166c601439d9436027a0dac26303690d9e1518687013e11141b3847d074a37945c1859b077226ec28a8331046a003c64d8475073a379c354845e99370d9c151868708fa37945c1859b013e26ec198823507521b143588c9b070108d611a822c9bd309a41874de786e215440074de582de2a8a0dac26f03690d9e04f82a30b92286c513859b0be6182430083670a2a379c1a28de519ce366e4c588d31306366c4824de7888a0cb41cd86ce9bcb0d843674367813e286c51386010c12166c1b382a286030c04116436786e20d9c12e89bb066208b26edc54d1bb5378e131865e9b9323bc47588e911ba37244704de188d6319a521ca4319d9377e143828f04ce02d26edca2718da10441c14db9978a22a26ccc95306d319ac47742a39bb60a8c1b4816f013e166c2228db9137614542ad80731b320dfa6dcc2a31b720da40b7809f0b36152c007823513761a541164ddd82de152c032800f047a171a6edc6ab06d136e61b4809f0546166c2c68445144e300c30086ab1b710e761ce86ce947b09941338b8c86d3027c1b4801308fa28f433f85069bb31a744a94dd7851a0a1c16b80b4829f05340a7828c9b9f0b546da4335866a34ca1b4c2a30b36163404f84450b92289c6368c03084610442f986090c020da46dcc9bb0a2a1b3c6ccc33b073b0e741164d8599ce351e6a1895099cf19946a34ab58cc62432258c2611b090dee26584b111550da62228c030a120ec43418383137614544c883690d6a0dec0528d9912a2234c4c1890509122ad4559437b93220dec23f8ce71b332684637c6630fa2253446288f7138e2aca1bdcaa306f208d41168313000a366463743698a2a146c4dd8683088a)))) (q (q (q (ReplayFast.packedGroup 6 0x9f413081110b72307c4e5c93111aa24744e58906951b2a3446f8de78cce239a6f0c5c906221d8c13486c10c8d328e0b2851513762e2442a80530a4611142e4859b0be2181c30283c10d361f8c20386c104ba08b40028d890cd6380a58ec16509ee13d404f81431bb60c441388a2890ab014c0b284450e6717fc30583c484a7242c461893d11ea2c2448f405380a615340b289bb10aa37343998515088a2e0c2cd8d85000a094c36747719582262a12bc663129d014e5c1873302ca14544dd885507520e9429185090762166c1dc82570aa2154c00780530c5a171c34a8b3c80a72644029897512a2257c4c1898715a62502029c663129e24cc4a4894500a6253212bc1650a2a1ccc367873302ca14545c48dc7088a215400a83a50772166c4dd84f509e60cec11682570c2a36145978d2a8e672e0c3588165137621543b88dcd045e085c28a85230a1217241dc85ef0d8a328c4178863112a25d44a8898b13062504497869b09822c743f387a308ca31cc399856699471b1430188550772059428a85230b92328c34d87e30cc628fc4628933129224842668cc499471ac43144a1b86620c323b8c6b102ca145428d89bb10aa13dc27a809f0ee22e0a4d2c2611bad1dc64c880130a460ec42e483b90c0617bc36284e5186e1dc465187c91c32389c4d2477180920cc41888ac904d202e417a8ce702221dc242ac16509ee13d4279809f0286286c6f68ddb04e221526edc26f062105960b2801308fa0ea41824dd38262362c631805710590c1633f86970a0a1c9c32f830518c537362a5854f001d371e22e86349b530c94129805c9afb098c6ff4d6d98c637c269ec933099a2522651c9fd10061a6c4a18961130a373452f4c3592a2257c60ec3d1095e2baa5b8c66712a12cf6119822c94eb24141a9892e8f63131c49c41f383e608b2373c8eb0cd6253a1e0cdcd1b8d05960b281430d0e13f43d886e702ca050c3438da9013e1e6428283050d821abc33a86770d7e197c6f68dad1ab2065415285c90782183c32345f792b224ec4bf85f7097a25ba418c4bd14cd1ec60a186870d2d072e0e5823e8dcf1b9c6d48d3c8dcf050c34381650b1a026c0a18da90f3230d2202cb710d350ca622c845d0b8d075e137841a82cb0ca41e18da903ae0f043078423083e01646ed847f08ee197404f85c9080a1b0433b86bf0f62059437347b18172061408880eb0dcf0a9c323cd6d171e199c6ce45b98c8e2612202c6af03ad0ca632c81d70b36300c02c84771bb6181430385ff08fe19740a18da9013e0ec42e486c10d5e19d433b86bf0b7236245d980b900920ca4096816509fe043415385230712191c34d8e2d0fc50ca65d981851a7203ac15383890c8e38b43f1869d0652065c0dc85af0f621b9c20283530cd62482323c9810b7635f21c4c98511aa250c4b0890712620e2445c45b988ee2ecc23f87c519f21fcc00b8de10fb107ce0f9823e83af36a40eb8d3c883701ac03680691ba5075e2dc81d68653328c48141d78286075c20f847709ca106c2cd8da9065116ee495835312010ca623b83f7183a11fc36186b30651075e0eb85b988fe21540a186870be60efc21f85ef0b3611fc32e8659013e191c6aa8c1d167a065c2dd85b91bcd191e32e86590d0e0c440cb84fb0b721ab20ebce01077e10fc23b83f70b3611fc0a18da903ae1b0c3598c1d065318543178de7186a197432c883083af11fc42a81430d0e1a5c1948da91c020efc02c843f0b36197404f83b10b9229d430186471972075a70dce0711f1075e0248477132211fc05c83f70cba1964343850308be04b40eb818501da042c673877094eb11dc6d4865d0cb20ec42e481970372339c53a4e0182861a1c671c3bd19c5367647f892906a636726d4c14304c61a1c04f8da9088a37fe19583089b53050c3438c50906320c40064d45825a0c420ebc00d03ae065a65cc4fb0621317e65b88f6983b04b42a384fe967b11dc2cd858d1a8a214c6ff8dd28ca319443e74a3d920a24bc1a987f68647098c1918c1d18bd050e0a183430cfe286c34b86c1147a2cf41e14a3d8cfe0d0c50d81430d2e0d0419f83130d821afc35e86771b52027c2e483c10c1e17e451e85f90c1e38ac2e48c1f971e199c1518d9c947b28f45118c1f017a225c0dc8cb909fe386c2918e2f1a361a6c3f18407155216bc7008bdd12b538be68c897e971301cc5c44cef9bee001a1a1c67f0286181430385f10bfe166c2c68da9013e0ec42e48c03144e016402d86c10d2e28f435f831306861c4c5d98cef1c5638bc4858913122e323c25e890e9c5f2d2c3f187e90dd238b44c088cf1256211c4804e2d955216b42d78e2d1ade2572716caa90eda101463781c307a2231a715c91d130a262446a89310ed2241a677ca23183e02f444b81b909fe148c6e3869b0fc6101c554848f19dd38a645d8ab311ad389645d88db1612235a6f6c58d0cbd376e2f885f9078136a635781428cd319a44744d3584c20b646da865f0322212a39dc93f12e6257447584b50e7531be55988c298db09741164c67922a199c4864c119bfe18ca5d9cbb3126a36a44a24b7d851a0a1c17580b4947b197428287271665050e2e48b830b36050c6368a27082217cc304860118ce28f44a88d431316145422286cf09620d9a51ecd850a2a146c4dd8445067e1b3c2588c1108ee) (ReplayFast.packedGroup 6 0x25421b0c26108ee2cac2be857f0b1e33bc69643378f9227f43e889c71216245c2d68a670d360f1c487852308ee1fcc59542c98b2e0cda162c263061d06c653a898a82cb263c16285c902ca196c2be857f0362260c65982c90c1225041b08d5513760cc411043618a2a270c291854318290b26097898306c2145462882c886c30c441b086ce859323b4469851513861b1c29185450a8e24bc1648b5d001632d40dc890506d634920d8c1650b1e15fc2be865b058a06c43678ce718c21b2c097839b062106c628a8c5119cd059616280090b921694438898302ca18240d081ab128226ec6aa8697066601740d887cf1386148c2a18c3482cb21c400485a503c20b14317861506ca35544dd8227034a088436781650f9d0d9628a869706660cc4237805c86c70db41b5800c836311f427e8571182d05960d88227044211f41ef816506ca0d8c00742c5931e32242c7857f0afa196c32c86c30d8a180430185c9058a32cc09783c3090a1d8c6fb80af068a13ac69887f6878724bc469898311da0b2465a89050786148c5ae81b91a4a0d141b6836b0fee152c00543c3825e0f0c3fb834506210b16644858f0cb61b0c30085c9058a314419782870f620abc33987c913fa191c29184f70d3e1d8a162cc890b1e15fc2be865b0d861b1430086030012172432382c50ca21a5c326833306621122328c9bb09ee0cc41888b57046a002c62442c580da152c097899706220b141a28a008c8f15fc2be865902ba326432c88190c8e19420aec15d00d93226644898b001216940f08d82991300242d281e10d861b1430086030b9221c44c188d3128224bc47682c9196a24141cc8d5b182b257c60a869a8893112402e4c6d84de0c4411f812d001921c600485a503c2339a110c27110e1078662881af137505960d8822704420c240b28269025a078260fc47d09f907860f0823f001d0f7e1ef806c86c30d141b08d9a82cb05940d84b3d85c633ea045c00b01152c161348c8895870d141864809801e224440443c3873215f42bf83c30fe7345c32347b19a7a130c3d846518afa15fc32887f30a5e1f62399c14f1bad191e0a184a8883b32cc32f85a508fa069c3e743c584d20c221e1c15d00710596113830c828715f42bf8034813f16b44c1400982ca111419b84f50011014e6a9897e80132e0c0a18053013e1a0c19b86b502ca1a544dd8009157e166c2fa8c6c864704b428341439706059419b832302860e9428d867f08fa014c2838013026201bc03880150bde361459786351a550c8e5c181650a2a146c19b84450b3617bc2f983bf0d9e004c1918d848687250c4bb8a7d13110cde1a186af06861b040298165088a0cdc1e283c308fa183c33f85070a36027c2e4841d112e2a345118c1e883b05942228337078a0f0c23e83430d82183c33f8ac30b9216d432f82630c8d0d0e5c18337866e1abc0b28515083a0d0c1dc805308fa0e9419b851b0cfe141c44b84a9088a1ccc3608607002604c4037825d1376166c28483b1045a00146c48d99160a19ac4a4852f12890cee59e81de866f10741a1847d0026014c0b2809f0cfe146c283813100e201bc19b86b10c661ab219bc41d0686059428a89bb0772166c222833b0d9e059420e83430772359c222859b002a26ec009847d0cfe0cec2cd858d0b920cdc5958ce71c310cde2228b25066d35c60028dd69acf059420e83430a3611f4029867f0a0e225c1d284a886771b1419d8d669a372e445ed4cdd923a242451788f0980701247044adf918e256c55988f8883b10743578ade89f31a1c32e84f906212b9e035863295bf05944dd8687013e33741318d848e7725242358932883b346c343859b0b1a014c0b284450a120ec42e4841d0c0e18146018049002611f41d285b50a0e05140968d710a2a1b040c286750cee37546498bb31b1216e439d8adf07122b9c335894895cf38b42978ae695bf16e44ab8935124622ac716846b02fa2b7a39dcd570e7535c6195826316f9107668d859b00a60594222809f0a3614543678da91b72104420e862f08be0ee434388191ae136e634383bf08ea11f41d2862f0a0e117c096800e9ae338140968ddb00d1346e343859b00a605942228601077e11f4283814500ba0cc419b4ca3918a070c47b4c6980e201bc31943f78c5e0fdc22f8247001a021c6108d1310621f1242ac039006a129a27ac5f10bf20f12279c66b11b509f633588e480a7014c0b284f709ea111404f85c904fa153427986050c1e17e456188550d821c4c5468261183f307c4e54855943626ea279c27d0a9a150c029885502ca13dc27a84f30a461114284809f0b920f142c685f10c0e01244dd851b0d82286c61b8c6916562b146cc869b0fce1e8c3738ca30cd6239446e8bc5113d328e4a48db9126531a663489cb93962612634cc690d361f8c3f3874315521e8c1298dd1156223144a688f70386346a634c8d11302240c0e18d70864b0c94186427d80a61abc13e4b1d8cce25ea582c5c90c0e18145d98b1d160a380c3358bb798d223a2582cbb31aea1e2c203876f138e1e7c5828bb70cd62abc4994b1d92ba25144ab8935118e248c558842388d6093441d441f8db2045213ec85500a6059427b84f509e6111404f85c91376146c28a8b1d17120ea465183c5083e108c30785f91bc21b0461b825d151a001433b865f045a)) (q (ReplayFast.packedGroup 6 0x260c482887913922aca17ccb830592196423e81ff08fe1f3c1bc89bb12a2197404f8b790d0631a417c8c351a850be663482c906f226ec3198b990b321a5c631850283ff2de45c182c903fe196417c8c6915ce0de44dd8ce7186a069c60843798c3e06942d242f983fe197432c809f17061ad416486830d5a339c6368cc7191211fc23e865d0cb21a5c2d281a704fe0be46d18035000e0de2663c65918da1a0c32e81ad0b4a32263498a750a0531b64dd8691035e16920ffca7716f2027c3418b83059207fc63489bb0c3e339c0d7833f0b4a196c6d9828c982b13cc4904bd59b82027a0ffc1ff14ed29d634b87790b3229d25e0c981162324b44818b0911a129d60a0828c8fe706b46e741ff96f2027c5c186b505921a0c4dd861f03fe06d4673833f035e169432d857d0afe2f54356828d05ee31b40578068836b26ec30f851b0d6a1a0c6638cdd036a097434a8c89045a32ec58841ff9376187c16481ab0b4a1a5411681ff17aa339a0fac09f0d0613f404f86830a3607d45e0861483eb1a5434889bb0d6a0b2430481ab0b4a29d432d857f182a1fcc1168daf03fe07d424e82a895cf11fc23e8d4115cd29d64dd8b6314ea1a446364ce980e236da66ec3751a5129d653a8b62998f0ddc6944c8980e2004c098850698db08d41bc4c4993761a540d48d5e986b11fc32e8d4109fe069c6b64c2188b60ebc0364c178d06116c5df4c158d0632645df4c0f89d233a25eac65b0b1e0a1a5e9c3d713892f066a4851690f321e44c1415d8afa15fc0ae4b798d62027a5abcca3052623da43ccb09120901e6447807910f12d36006800f0f2d2b0e49d897914be2562552c917121e297c4854aa3929a25145338932836b06d42834a758a9a29a63418aa2853326d414c4a4b829628f614680b305ed288651982f68ec31d8434e44d1889e0132265c4d1099625221aac3551739280623b887093b706a46ef49c39b6238724cbc3450a91263e23b8261178206f45dc854b0a9e0192438c47d08fe33ca0a4c14702920a22325c64b0d2d1dce0078c208e572a7c138865e881709ac663407f91b21a8446d407980fe01e444083d108151b2e1318aa500b90db61b6836b011501f603d807d072919460058bd288df001434b44158a46249c47988a50a5e303c491436781ca105468b435d8dea0c7c5ea89aa864b1a1c636409f813e2e0a145c0bd01f1087607283e10071059668f88a909a624ca08ac5af1301027e33f898f05160c9404f83671a8d027e1458165123608744c38983064a0a442e4892f069a2bec3f187e10fca1fa4554871f16161ba404f85af03720454476826106ba18240d687f71b9e11dc1e189d1142215f46fb435d925e261c2e481c9950e234a08ac89510c620bc2e48dbd175a234c118818b041e18240e489410e56119c1e7811485170c940b282c919ce09841b3835d05aa06b41458d5f068200143bc85190b4a196464d436784c20b4c19c82870b320d860d789bb0d2d0d761928ce704c217241ae87e30fd228fc37483610b1618742cc871302960abc16b837b0ce50d8610e816506c20c4c33188c5129e2434710892086bb0c9467382610d36148c1ae87790b32146c1a0828d028213fa1aec21d0c2a339c1648361000a146423786ce866b387c46c4325843a059416485c9064a260c4c3891b06ce24141ac8609135e25043fb87e30fc21f943a18aa90e3e2c2c04f85af16ca119c1e583cf066a0d743bc8b470a3611ac326ce2312e90d760d68863105e13b42d28cb301121b643b98436866b246c44a882f11da0cd449786c714fe25d219acdbd14a2056c04686e4864b08740b282c90b92339c1ae8609035a19343bc861d0a360c9419a86c705c205040a5865d0a02148c34d82570fca2c2c33183ff8e7618f2192c3250fc62aa4331894d129e243449988f712422bdc2d68b4705760ffc41c464d835a169432d864d05c229a2326c1ad0b4a15fc2be83250fc61f843a18aa90e3e0d841898663129a16b42d78663121a24cc47b892110fa204c3f68b4d07960f3c15d8c330112056c37243618d2e1454367435d82ca1724331890d11ee23144a68d3f135e2de447b4337923226bc4814325969633720b2c1650ef204a419982c502ca1de4199851b025208742e483250c1237a4673898712820cdc363897508d618f43db89fd15861a7219bc6cf147a11dc510432582ca1de419981290c3a17246738de91b360d1419281b0843b3614361861702ca1b1430086030b920874331894d06c20d742e486030c021b1419b86c30c2e0b243658673055e1a7c0d789bb0d2e193460b800488931a6c57d8e1d0a5e248a19bc8bf12120cdc662436188922d2c3f18aa9194616ba10ecd850d86185c0b286c50c02180c16485c9105e218c44a89831236234c4a0892f12ea38541a6869d0fc61f9c3f4872f0e862aa43d186e91612027c2d78c0d120a0f2c0dc826106ba0d8432881bd083a0abc29188b7011200f4605817d0db2087418c843d0ded0d761ae89968d971f443e489c713fa2bec34d89270a4614bc32889228893323c5558cdc86bb12ac23b83c306ba1124698857d0afe03946d6469f84c21694145857d0afe33ba328c4770786292c3f9464781660a3a28bc4a9082b105425144498a860d76255847706ba128c4ed84fd0a0e145c44b43c388ee2caa1b2c95f095e) (ReplayFast.packedGroup 6 0x245c6eb8baa834b270c5ea4025951a1c4414886911376142435f86c10d7a1abc33f811509da37c424584771bd206640d281ab1b3208ac48b890d1226242446c8919114622fc262817d015609342eb821d121600944f3421d89ae128c10e84a084571b9c115866b11ca227c46d833511760d346bd4df19a9e36646f88d8d1a9e36646f8866b1b3537c647088e5113e236c19a852f152d1c464dd86910a321b0435e86af022a1c445468ded1b3237be3738d6b9bf6346c5a587e30fd21d0c3748d6b13f219ac71249f99242237c4fc8b569bdb0bc40d585a10b4e15f460283be9923136c33d47118d5e1a444dd86bf0d821af433f8115151a1c446f481ab05e6366455d8c91122e242447888bf1bae218465a4c919b32346c5a587e30fd22aa43748c911bae16bc714866b194537a623b85a10b4e15f451384d705f11c466a78ddb1b3626646cc866b11ca227c46d871111ad37961a687609bc3199c4bf41f5929a254c4a5889303e90cde4c48337130133ee333892919f623326efcb8f12a5376e4868913121e242448e88a30d4a23c25b6cb6d1289375e6eb85dd0baa23426ebc93f0bae230a6e7cc8d035a082c103825503c5370647e8b09119536e61fa89f49b6f06b46af4db3918a36c62eb8ab2991b069c6464b978baa2e5a159c2b30572227a6d6c7450e6207a26d5c34d0fdd3046608894e9b53069c4ee4d9b92922514490895311be22a41a68bf3176229726c1c2eb180935d65ce856a9adb33a43564d6794f222ba6aac2f11809352e0d3819694f30ae453c42b385620acc4524c718baa24ea594c26108fe11f4638887316513496049814101691f3616c867b09ae1f3268cc2f10cf533be46a8ba911791f361308289029a02d40098d1701ca1f341fa89e5047201c41bf4be58cce23fa5eac66b12992d361e8846b007a009a098c47f0a0d045608a86af0261045609886bf0cfe04c408a8b4d0b7517fe07280068b771b042ff86070c0a17242dd86e7111a2eae6cc89c3121e22fc485891312120f44235824d13661edc32149c397661a7c43b899991c219ac4a2487795f20f442978c23069a249a34fcaa3126516ee30286c10bfe181c2e482c917aa272c11685bb119e25c44958bab049a37ba116c22d0fc61a6c5a589c28593181c164867f05b20984677847f08fa266413081a710ee341c34f8b1f81661de2551c66b11b908ae48688df129224845f28afb17622fca0fac933128a252425e8aa2822b2a3409885c90d7e07d408a860f0456276c2fbc6c10bed045608a89da83eb07d44edc94d0f13199c4bc45f78bee3464224890f121620c448944498f122d2a115c13105d219fc669841d0a32146c4dd84db000a276a0fac131022a183c2e486c1045607d435f83b78bee346422483b715f61e263f18aa90cce2a8a1dbc90f121a242c489852f076d112648f89231062249a0fac1310d7a07d44bd422b84c211dc3898a77153e146428d89bb035235c20fac1310d7a352a08ac1310d7a19fc30981150d821afc0fa8b1e812b08a41158095050d045609886bf0892105408a444982621af4309867f03e9105635e86c10c2617246aa8d2501de105471785c915f61f8c3f2840715522c2c2d781b913ca02f422488c511962f7446344498b922a1a20ac2911262248c4908927082a112425687ad0fc602f43c44d259a4a3556487891d117e244c484852f1a9309342024d259a7e34946a4897f054625bc4588d7b15f5352668c834d141134fe4948d3d8cce248208ac1310d821af430985c9123226244a7892d15f61f8c2038aa9022a16b40dc83c713ca34f423b84d7094134f605e895d17ba32de35f8972963f2c7c48e8c5f922a22fc4788cb712112c7e68f85c9163e317c692c8c50cce233262fccfb0cce317c4a94d1f92de25dc46588fd196e249a67dc97f1aa623fc0e18cf3856e291258fc931124623cc4608b910a5e070c58f4cef8c0e0b642c58b2a812b025405a4cdd9122002c0864cc78efe1222644c23903c508b6554822d15bd2a762bf8a9c8b17163c2c5869e982330444994c63801a36aa608c949076625125a3c8f70e762d1a19bc8d1120634fc19b47ad93ca288c0dc83450f5a16ba5eacbb312ba355c6ba4b9984ca21da5cbcaa914ce25125bccbb31232257449f890312e60d643f74b4d8cea1072599cdf71095225e0058b4c90e7063401b47ef87a21fba20ec47705f306d4251429d9bca2432116c7431552299c12941ff835e08b20fac4770a2e06d627e8b970a0d04c60ff8b8316f2261c04f85c90d6625d40988609128211ac0da81f50492305c319823717aa26ec34a8691035608b2124c46b0492260a0fac983130e11dc12441b583fe027c5bc86b312ea261c5c181310c12250423589830b9206d40fa82498492257a0dac1ff170604c404f82c9198e351a098c1ff1706027c5bc82c90d06172430a88d3053a06d44a881310a2e2cdc659866b11da31b46e041318d0631a44a888d30d6a24bc359891b15ce04c4439881f0cd623b4595826119662cdc156413192a2116c22b84fd0a0e303c28d889702622ccc008800705ae350a0dac1ff11a60a745bc8b83013e1ad4497891b0d06172457381b509f90a760ff8b83013e1ad4497891b05921a0c2e486590cba11fc23e87cf12a20be46948ae70cd623b40d3841d032e187414e814a95cf))) (q (q (ReplayFast.packedGroup 6 0x1c461a47ef896a1fba569c4c115a52f7e1ec8bde8bff09b42ff458b8af6162a604c2c119691cce130873283af196c0eb417b9a8236ba00dc01b02f503de2f680f68e6b134c39a4bf3980a34e25ebc4ad18e90f7e6a083de97a7016c6be4bbf80b237f25bcc5811bb92d2e00a8c088f2313143c84b45802a2d12538c50b14e12b1e2a68bbe90230bec408498f85ae263a52fc4af14bd1b2e34386ca94371a0450d4abd8d06369a54bc26519d521de2bd8abc907f12d466b47fd8cfe2f5a3e6c2fb1a350ace1c282b286f315fc1bc42218d0e088215ac27505691efe1698d968f130994683415f8d02314209fc15f027d1b7e1318ac6897b14c40bc85668893071c2d742739272247c46e8bf3114d063e0c78272876f24ec4498448845b353c68d81a50d3a358448087e3080e383a0d2cd4f16961f8c3a1822b1ace2d2c3f387a30fc6101c3a181a5114a380447941a58e862f4c2038aa90e8614bc5ee883f091a00841ec8a9714f22f92012c67f0f9a009426d841c804b1f3407780250d7e1b0435e86af022a08b416f867b0956138c01f81a5097a276c3c483b70dbd12f6130867f191a2da40d6800701ae00d40a1847d16550ede0fa8d670f1212f457d87e315522c1c49d85cb076d1e264b9891912ba24b46d5893e834b1af435786c10d7e1f34077822d05be045433d84ab09c600fc6c48789122e06944c047898f9a08b416f81150cf6138c35f86bd0d5e1b0407784ab007e1b9c4e186df9226243c6bc890a897b249c4918dbf097a247a1a1c65d08fe11f45288873034200d4154403f92c226144338899126225dc4c489430baa0f44583846b0782009c554852d0a621eec1a1824d048a00fa116c6af0f9a009435f86c10d7a045443b82eb0f7e08b448b882710ba223c4a689711256256c4c08e131ac224045a584ad0fc61f843f384070e3e1e8c5ee848d18ea31cc06880cf0f12323467c8a1702260bfc18b821104260f4e37b86df07a61b62116c7cd10ee1ff46c187fd022a1abc35e86c10d7e1f3443b87bf004a2da40d68dd704592da633f84fd14a3196423e89dc911b0bac5cb8c0512651ff608a86bd0d5e1b0435f87cd10ee1efc44682eb0ff922361758b6916f11efe1758961130a25dc6b489891c5e22343dd89f9035a360c4a185d507a211ac1a187bf004d27e64c289cb0bae2352446c2eb15522c1c602894290ef37ec44686c10f9a1abc35e8d991a362d2c3f187e90dd21b9c4388a8d1ad619ac6aa8dc890e31d0c49088df11ee27e45cb8a5114b624cc05e88828f9b009433f8cd3004a1f3443b88711bf521de33f8c6690e31af436086bf10ee1b9c3578d9b0f9a00944fb8d4d0d3a1fa437488709a9b0d34279487190e20b7433588e511b6298667688ba90e319fc33588e511b633b445d887109f927de335889e90ef1f343578a61004a19fc08a8d9905b209845948c8d0cbe285c2be8d250f8e36d404c8833835a001a3e6c6bf0d5e1f344fb891c8f9b1abc53080250d7e1b0435e8d1b10661a743f187e9080e1ba44db88771246255c45589990f9a33b418988c7035a0ba46f648778d5e1af435f86c11a3620cc34e87e3080e26dc3a1822b0fd21ba46a78a61004a04546a688770d7e1b0447988fd114233b429788bd1be2381a43bc4070e861afc3608e01116621dc6ff4e0194f203245ee89269bff1b0445288a7161222746f8c1ad05d237b45bdc69316f600126f6c287051e19746bdcd25142d353668d88330d3a1f8c3a1822b080e19ac638c8e5113e235c0648bdc936f353c4ae88b51aae26da419cd4f12c2254c4198867117224c44bb8989120e02a60be8a7905721d1c3a1871d0e0a1e8c3ad8815151e0e441ca8487015214c418b82451ae92986012867f19a62a34012867f14c2319e16c8b2909f9298635f86af0d8238bc4fb8b4b0fc61d0c1158667125223fc4588a7912b127de6a78913121e228c478852f16d614ea3e6c92312ae23e445582b9181508ae4a28921115229e447b40258d7e1b0435e86af022a26ec34a8691004a08ac1758a6119221f340d789f70b411f363e68c6694c30bac34a89bb1892098433d82870512068c07f80068f9b0bac7178d4d16961f8c55487cd0f120bac6a687fd96d217dc2e58c708f9b25344a581f5171e29840d480450ff908ae01286910d2a26ec33f8115045606bc2d086590cb60a34388cd250a0d08ae01286951376142435f86c10d7a1abc08a822b08ee1f343888c669757199c48a47119c5e346c5a587e30e862aa46a687110f1237a45d584c1098a35ec4584bab9bd22eac6edc66712512eae5a587e90dd21f9c3d187e315521d0c6ed8baa9bd3199c4b74ddb82fa33b42b5846b1af6233449d84d7141535ee53087f903720f1c250867909ae010c12981a9040d2eae33388b08e2325344a58b8f0b96282c26b8b4684571a5428d85090d7e1b0433f866f1c5e35ec6ed8d4f04562eac3884d7b85b20984594865f05122a7c05a4bab9756359e333895897572d2c3f387a30fc62aa420387431756249c5e9cd6711f92eae2978bdd104a20fc2b3848d0042118c54b817d151e23ca54bc8b3114222c42e58bd30b5d1c466a78949128a2484454852f152e14ea115c973125a22d46ab821d952e2bea012c6911376146435f86c10d7a1abc08a8711151a00945f080511bda36246cc86e7034a) (ReplayFast.packedGroup 6 0x161a376c95315521d0c4a688df10fa204c02888f713c216b41eb85008daf18fc3ae83968d5716d416e8a008d1f1af44a745f78b0e23da2ddcc310dd20e522c3c269150914061a982b118cd105654f8bf687a7138c3078d1886c30adc51841a58c0e309a054c1a506c2262c4af898312a2246c4c8868f11da02a45ef8e0b013e25d45c186c50672261c34d8af90fc625043a1840715522f7405e83d304c20b4c1438c8d10650f4e4c1848d07ae2254417890506b22a3c6d889c5052622dc46982af008a373a1b0c6b5015108960d686090b46323465283b919bd02a60d2868f123602a4476895f125e262c04f8e0b130625444c88bdf069a383435087e30e86101c24683d703e209841e3897517ba02f43f387a317061b3c30b822504da15fc1b082d7000d0d864c88975116e13a4023817d0dad09b630b867f0b422f0c1b042258cfe31240d68b7b0d2d07c61a6895113062254417890510f2310c63388d3116e0abc0228b83018f06b464682248153069449789910d1e23b448d8983112a20bc4af89510d62261c0f880a904da234c20a852313de1aac117850105ae22dc2eb83d315d6031c06182130e7d140613082a7017a0f4a20ac1a50d1e23b44a889910d62261c4c181f1125e02a413688d30bae1a0c4ba895f022a105416b88b7008e14045a689408a030b5c27482610d0614042c3827f0d2e164c2ce84530cbd161e5bd828d1a4a13fa280c2610d06146c4dd8695035e26844d2828d0cb2024c283441584c23234003841501ae050c65587ce882b0a5c2c68075035e26ec28043d38bae123c539878a84db06b46248d5f000a1a4c13689ef076f1aac686426d822a169c1de8b68815325d44c3895f1236260c4318895120a02a42e481150a4627bc11786ed11a6182412489408153246c482834712be218c41783b711a609b405488b6876f260c2eb8ae684db260c0d682e7191a089402289410baa0922112c20b040e08cc0f141f1834a2e0a053c17d057229e40538814834b1b0401285230d1e069442e8971129a209c447895b122e24ac47484ad0d7a26043578b89130a2cec1a686a10fc61f9c3f48743080e1e8c3748bdd091a2f5c63980bd1446240406880cf0cce25e411288cf056e33844238293062e06fc1e941a5804a148c34781a5121e2364486891303e21abc5c4891d1676288c05e8ae317b907c6487890d122612b44848875100e009429188f10d7a2464357891d06a61a8c3f1840715522f745478aa5091a228c1ec83d7196a271445f85d70b5d069601285230d1e161c35e86af17122cec0d281f111c22584491895d05b232fc511834d0d4206e40b688910fc62bc455489590b5e17242ea85d7191a24d44638d4104d907c601286af17122cec35e8523076e07c42dd82d9197e288c0ef8011146a280c07f867b059210522ddc8ef11ca236c45d834d00fe270c54687e900a21ba4676889e83e31af4357802517122cec1db852305ba102c0f88cbf144606e405e816d112235042dd8977124e0d343508af10fc625bc2038b870956123a2ddc0bd0a4612b4247878b080e271c3f1869b04da250c2ea8a6284db19fc65a8c4900ea14120f8cb8916760b74205852311de239446d834d00fe1fbc25687e30fce237420387a3196a183c5ee848d113e02f41e3817d05560a9c2b481b90cb609b42308af110b626341dc842903e2168a1dbc8eb125a25cc4c48a23069a297405e822d8fc6101c5ee41a58d1e1af435780250a46069447089611246257447c869b0fc61d0c58488c7044a28341168cb50bed069635780250a4606941db8977124e23f4465860d19e50ede0d2868f004a161c35e86af15421f3429184ad076e16ec4fc869b0fde2f7c3f187e70fd21d0c2038aa90f461ba41298bdd091a221c01083d718ea360c5884c75918236c44794b1190c2319c6c945bb93122c44556869a876f06942c386af19f5069634780250b0e1af43578aa1034a08961748025171216ec0d68c8d03c6080c632825b050e089432d8c26834b00942c386bd0d5e2c740d285f70baa0edc4a141a5996a06946f04aa18f9a148c47788e511b623ac46b87ef095a2bd446e889f196a35aa537c0c3005d223645888ff107b2a3c5508a788ddb175c1268b09056e1d143a387430e62271c382875b13c220f453786ec8b0f0094291868f1242237c3578b8912a61a843f186bd129e2e5c4998b3b0b0e252c2dd888d05b209840288cbf144632340ef81ad193922363a1888d0455161e5c48b3b129e24844a9834d0a462bc42c381b9197d161e4908953069a253c2918af10b0e1a843f18b97126608b465a8ca297ab172c5a787ab15651a3e6c886bf17aa1b0434748718016003c63a468f9b1a1af4347866b10e132d627180450c1e11542ad816d02c628aa5d6c00b001e00343e248718a4609d4490894f0d5e254c1a6869b1b361f8c3f48b970dd224cc4388bad09c60b7c5ac88c498eb00343f64b29888611ca592cb9d0ad11a3e0128d908cab1a3c59245ff84c235c22c6c4771651162e00885fe89a716342c541d784e2075a03dc54f0ca9006e03d801a81ef134c07b47358bda1cd25e1c6011785307e3438c1e977f099c5df4b7987de2de2563c683158d038613680e095a309b45684c67852a03440678d3a86bb01f41ae483d964e20f2628cd8b19fd2c9610f8b24986b)) (q (ReplayFast.packedGroup 6 0x78623b826f171a1a1c25084a319a60fac06e88910a3226ec32a86910a0e094418381f2816f00fc23b80b70afa15fc11080b70afe15f401f84770956136c26b81e105e506ae28d89bb144e1de40d585a685e71f6400b87c70fbe01b403580690f4a1f14404817d08d6148c113ca550ad108865c681e18f321a54110418791ae23cc47e8791114102de0f08687007e11dc65e80b7129a204c42689491242237c4a7895311ee0d4c158869d148e1f943f387e919462c2c3d186e90c0e209c41984ab09b6135c66988a90e76148c161863c816f00fc23b8cf104e209bc65e81e10d0e0ccc11384db09ae02dc179854f030e202c29183050a1226ec27b8a1b068a0da435188750fce375c3d1897113022ac449e42f389ae11dc66985190cea2ef41df8507074a3752113c333007e11dc65e8cf104e209bc0f086870dbe148c4608509137613dc50d8227068a0bcc422867b0b920da443ac6a30fc61f9c55487a31ba2320c43a888f10bb2ac4637893c844f00fc199868703c211dc65e8cf104de09c436f854b1182146c3bc851908e62e3442e86050772089a460c47719e209c43438305185a1de2447c98111d630244684875925635fc460486f91e6240c6a488bc90bb0ccc024803f08ee33c4138826f0d0e078465e86df0a46142428c851b0caa13dc05c8c37061a2fcc0858345055e02f442e897711fa1834523485d90ba1a8c4c289311312241c46a89431bae0a5462e8b0b0e8921763f187e70e861e8c14a8903156223d236fc477171a12842518619074a03745de84fd0a0e146c5ba81850cee2fca199c03f08ee33c413881e10d0e181c41384db016e1b7c4198cd30a9e061c42d87790666321242dc59f0d2e0eec10f48338a3626ec3bc81ab0b411b7e33586de904f181c23b8cf104e209bc65e8687170e2e3417880b70c32153c0c380e9094a0e942cf880b8ef21a4c3488c848c3311dc251856183d6141a221c0df10150fde1348be101be0b7c5dc854b06c6001a0d9c0650551068e26d847717c2037c1cc854b1932129201fc6c1007d01d60d68d62807f00fc4a2866f015201d40f08d66807f1af4357803e80a726144988989120e2f5446a403f8ac200fc03a866f01520cbc54b8827007e01d433780a9065e2a5c317856104c61a1c16c8865050e0a242c681a3031a26ec3658549061e27940af834506c613ec05e80ff088607d433d845f0c3217241e384910f16101c4e387e300a616b44c240538d46354c2e88d60807f158433780a900ea00fc2a4834503ea1ffc2b0803f0cde02a403a826307ee2a7c1978687058a04a45be8549068a07d40d9822902be13dc284812d0b0a0eb431782d9000e0dac05e889108be118402941f59242252c4a7895314122312029c61903ea199c0294619895a35a4493896f12e6282446541f5891e101c3cf85651bd100fe2b083f70b0a19bc0548075065e098c34382e91ac60a240d489bb058a307c6928523196a03bc5d9803f0a920d1435187e3080e2b0c33381f487ef19bc0548075065e088433780a900ea15841fb8619104f377c3ffc6670f691f7668f89708f6b25e44bd897f119a175c6ce461984c61a1c16c85b5000e11f459943f78cde02a419782630d0e0ba46b18289035226ec36582c502be111c0968d2508860fdc27e861914510fde33780a9025a11f46d18cf909f6005c3cb85cb07a60fda3aec2e90c1e343a30ccb930ab517de608894c8ac319bc05481e100e913ce02b81af0c310cb61448d2505890cae131832b065a0a240d780b300b907861318687065e0de4348851b03c208845be437982be187430f86ca80eb01d44cc43558baa29f218dcbb300a2353a03ac31b00ea22221a1c3950ac2190205dc063001e224463e8b050fb901d618d84f301761f8c3dd8a8d0bee01d4357897680eb19bc054869d06a623f41a286bd12e601d435588ca80eb09a4343860705ba0a9c03a8d5501ae0d0c0a185b480eb0b7413482a706aa01d469b8142844f27ac2cf85a7085e089c1bc857d044200ca2fbc6af0bed0d3e1a78245072917de2fb80bb0fc614ec47740c388d6030a376c2690549030e61886428177101c18d8a8d0cde02a437686390d5e17dc47288ef095a14bc5ee8b27091a02f446e83c70c0a030c2eb88bb104e31c413482dd0b0e28041aa81cd0afa02ec3da40c3880e23942978b2711ba1ffc437863915521d7445d80c3113e014471440c3955212b4203852f091a0f5c1ec8bdd0186150401785ae8ebb101c472852f164e237430284ad091a0f1c5ee80bd1552209c3ae8c70904f0bc402284e314563064216887b077a01c423948079286014448340bb8f3204bc28d80bb01451fbe1eb85ac838307044d546ed8bee1af447545f78cd60c6e18d87e30bed1aae2eb8a868bef252429d83578d5e254a1aac6870d550c6e3a18a8d129a1a3c31c88df124225243578953172e24cc30285f70bae231429d87e70fd21e8c374831b0956353c1788051008a23dc1588a31186606e405e8d0f145601bc43d431b8a5e101c3a1884d10fa204c161848d17be22a41eb80510a0223da161c2c302fa15a431d8397072a0c6c18e835706a917de34786af12a6252429789210bee352446245f7951a19bc054894d0d1e1abc4a98b97126625242978aa9080e248437688a91a9e16bc2478a8f037202f42fb475d949e) (ReplayFast.packedGroup 6 0x2aa405b833714fe3742000c07b004e0094291803f08ee02ac26b860f147206443738d9916921f8c3f487190e862aa43748235000226340c382af0cf50006013807b007e02ac26b8a3903223664012854f0a96148c55d82af0001061e0ca88890ff20f1c25280bd030e072e14a8ba91c21000611a8b490fd21ba43f387a30fc61b9c0008195853a248445488df170a2432000c001098a27da000c7430e320004335884111b2236c44f8be911ae0654639817d045e0d7c18b8b24832b2364605889e8323183c074c2f1192102ae03d8027004a148c05580e9095606440ca8e2e8323010c0c881a38c0e0ba406340e9815601ec01f8027004a153c2918477034607cc1e384a501d20cf454f871283472e1c1748191846a1b9c6cc869b0fd21ba40c88921115223dc46f890d02fa296a0c8c69b0fca2c2c4448b31154502ae013802500f6148c01f847709b60bc46488b870b9238bc34d81a30fc6276c55481cb078e129405e8191015637a20c8c94f168e2432055cddb163a1a6c3f187e70f461f94585874317562ea4333893b098211ac1c6835480f7009c0128523007e11dc33f807b0156135c0e8825f04c20b6414b82010e26162c69a81911491097e6cc823504be0abc4228a8c84bf3054373825f1152237c486817d062a379212fc8890d361f943f48b0b0dd209441a6866b14c2227a128c6ab117d074626b847701be0b7c64881d108321292055c07b007e009c012854f0a96148c12884db093602ac0fec1fd13c9094603d8049004e0094291803f03a202ac16c82010c2619ea100c2d9059219ea055c0b70402254c49889771312235445c894311de00f40be84c5015631743e1870b058203ea100cc15040208d613e894884031b9c10088a90e7624cc0be84cf044d080605b869b0fca1fa458586e9040209cc3358c5d117508064858c5d117d07464c780df05be162c086407b807e01ec26b80dc80f70b7401f8027004a153c2a5807b09b6126c02181d10c0e2a3450881fd80ca288a0e8c1cd03a221ac15541cd80c6343a03dc2dd004e19fc01f80250a9e148c23b807b170e19ec0e88e2f0b92276c34d87e3155216b41e384a501ca037c5468c4904c2370c0cf8dd30a09037616e8b5881730b7c64840b79bae260446785eb1279014e1a98a46804f1a1c01f8477016e1cac0298e2f004e00fc26b84db095603742918194804f02dc01f84770d0e1cac02984d71c5e276c26d84ab0c5e09a465e80b913e2073401385230a96126c5ae81b9055a0d8c1b58dcd0b09009e01f847713b6199c01341cd84d207d45af8345065e34d4692830a804f27c4494896f12f62334458893b007a05f4165846b18ba009c3dd83c70e320a2c2544195832a34f43338949129e22a439d817d044d0656494896f12f622c449d817d08d6089a06ec03f09ae11dc343872b19a614640ca821f078e03720cac1a3032a34f4553889306a61eba0d1cbe511ed06564bc892912f623fc49d83530baa068a06ec4db1baa12a4074816b061902e623b8cbd05ba07f406e80b90a96153c24d80630b0d037626b849d19320eb42c381cd00d902e616e81fd08ee135c34384a901ce224427e845f0a3211d2029c0b70d0e00fc23b80b9032a1864291854f01d212941e381f30f6a014c34d87e30fca2aa458585d101ba24aa0f9ce2f0d361f8c3f387e915521e8c37481cb141607cc4a6894b0ff2253a0f9c66712f2208c42c892912de25ec47388b10b5a131416141cb8b9216b44ed4195817202dc317803f08ee09a465e81f3040201ec1b58195093e38bc01f807b0a46011c23b8cbd039608d433b823e832b18dc0ca82ac847f10ac1d4886c846b0dac33d86ed0b9206e42a48d7316ba19a20e5c03f00f60dac2a58477197a09a43438613193219ec25281cb0542088c34b833104be08fa111c693061108864f8896f12f624ec466869b159a3172100c477197a09a43438383075a2e340ca820107ca0d8c19283090446097a100c477094609a4343861319a619ec34a829f061107ce01f8477197a02dc16e867b0b9207f403d8383078e0eb45c6840b068a07cc4a687af12a507ce0f98de080f7152c2a7800d00f507f6134836b10fd07ce23b8383078e0eb45c6840b068a199c0d1c7af12f102e605b803f01722534490894b129e254c2e581a311ee2e3c1a982f11bb232443f2860f16160ffa0d1c3f717c2037c0d182df0a9e1daa05cc0b7007e02e41fb87fe81bb26045a788ce817302dc34382fb007e11dc27682f11922172430781a31bc2376c05c8263065e219432f8d63171a18dc0d4839f017a1b2c3fe84390a461a6c3f187e50e862c2c5f28353163a18fc31e824b089a10dc3ba8739042a0a6a05cc0b7007e0bc4648860f1bc2376c0d1862f08ee02e406e8015075a18dc25080bd0a461a6c3f1874317ca0d4c0f941cb8d0e13dc34a830e81bb196c6f0862f0d0e11dc2c2819101ba148c2a5854f0d36003464c87e3094a1d0c05e81cb137613dc34a8691046a0c420e5cddb0d0e14145ba8129030a044410081cb068a2f940f9cde703c30ac414a40dd8d0e11dc25084a319a60fd406e869500e60e0418440b9807e0bc4648860f03461a1c23b8cf104de2e340f0854f1b9a07cc1be8691017230ec0888505040207ec183823e83e70bc4182851b137613dc05c81851436094418081fd0221))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98c0328763025e0fca22fc73b129d11764b889491272297c4ab445983a60114102443f8d062fda0b3cc6902ce1ab221bc68318b510960be82b91029105e2bd8cce845322cc11488a082ef05dc5ce440b882608121fbc37505590fd6237800519610fce66785810b0601aa1f3c0d7054f0b5c15343df809204221d9c17918610eb61738ca4875325044af8975130e0ecc4c143998a9a1a0c1f883831a2e226a1c6c59700110e0631681d30b820e042e241e18b02078205dc2910d0a0dbc134862b1a8a02ea1c1c62b1ad90e062c083f286670dd4356426b84d62742198c5510aa6003a194c7ab18b90c3e0ea82dd10be2d42185cd0910950c26487890d11e217944514297852e248201bc039006e01ac31a85c4860f005400683f30c5a16c2182c2eb10910bce1748306829305240c24281855621c2138c371157d09be3578026847f252425f894e846f247c4618d95114d078631583ed0b7d05be24f849901460a0433d41018af619641f484d7047e129433d8101008d009e0c880270af60bcc097865b0d0e0c3c0c880270af60bcc19889bb0f3104b63a181e0804f1b0401340658cba32e2013c6bd004d015622c845d0b7d009e0138687032204b41388055002a09bc6ac871309f60194037816f0c6a0c2c61e830880ab0644138838d0d0e009c09682370e4e146410f8054846f0644343802704e208dc20d86bf0ab634845bc8305143626ec2824305832209c427b8305075e111c27a42378d7e08ca032c00d0622019411e85f907e616c2119c55b1a4204a2110c23704661702096c0270d0e0644039832908b211742df85fb025a33c42da8ccc825b01cc03886870cba350427d81db1959009e35f86bd0d0e06440968333004d07d61778848804f1b040138383032209bc389812d00e601c41a2838103b60b242fd85f10bf238bc0fa8ddb0cce08821c1c191070611f423f841a87070e0c013430188fa11fc1b54065825201944ec85c0825b0644096857b060104b60138687032209c41cc801504de1c4c1ef83ad0bf20fcc429812d07510eb6013819107be1704032812d07590f7e11e8634875b0644013839904de1a1c1d4c30f043e146427f439984e20e0c1c6c47d08350e0e3438ad884e311fc1388cf0804f1af4013436b806e00e42e1436987ce10921b1c3ed075d0cf6007800d00690cde6908dd4866716042c18b6f00d90ace1598052864b23e447e852f10dd009e013832f0dd5009e0138a8c8443354c11043158b8616fc11d8634861b17ec0e985c286171a1c2e081d91a8a3362184c6871a8a214a13ec52f04f90c1e33d841704110c0640c82f38b061604596427d8e2e26c2094c5c3103e16fa013c687032215ec0948477073201ec32f82711a42009a094c1910be215ec343812900e201cc16482f307ce020422b83070602109465483bd04fa087c5b943078af620cc0e78da085e701cc2bd820105e60c063438519043e13e42da8c9685e71a1c65484fd08fa21cc52842c98b82116c2e142018af61a1c5a588331b4104a60c882c90be215ec09489bb040213e41dc81d719e104a634384ff02521de4671859e859306442f882c905e606442f8857b0d0e14644dd84f90b6a33c410083bf10ae2d12179c57b0d0e32a427f81290ef216842cf885b10ae21cc2e142c9832217c42bd8b4b106632a460f83f3006e170a155c667112d0a7e283812f060e0a2c32f429b808a0bc408641e38d0e078a14bc92311e61794452428b8afa15fc036427d87be0ee403641e384e228da0d0cd0f03c606845b98c65041509ce692830e84bf00545de4229956622720c8c6bf032108062d182290b3d07461788b8683231abc0c841b3808a0f1c11a4035807200d42544195994221c20c8c6c1000102ae06f82df03662ee204dc9131b82249a03dc57f013500fe2be857f0fd9009e23b8dd50a0d00960128933098a229a012c4c1099e22a2000c6bd004e01ec00080ab007e1f74012891d17b626144988989120e235445c8a4316110096000807b007e02ac01380250a462d243f187e90e861ba40f98195040100fe000807b004e061c00080ab008e01ec01f8027004a152c2918b490fc61f943f387e90e862aa458587a30dd207cc100819109ae2aec30282af03a22e445ab8c75046a0f1c3d785b30bae22743068251898a05f42b4863b072908d6216842b087e11ca0e8c2511211064603d8027004a148c5a487e30e86000401f80ab0fca2c2c3f486e9155208040c882af03a2009c00080ab004a148c03d8b490fd21ba410086790321074612980b708ee374464783550b5a31d412683c703a108064b8892b1c26233c67688b2832302ac01f802700f60004012852316921f8c3a187e51616094c3f387a31552064412980b708ee19d46e88c8f06aa16b463a824d078e21840e8ca4d19dd064605b867b0956374463a846b0ad231740be889c8157000403d8027030e02ac01f84db000201ec01380250a462d243f1874303222a34175867b03a207ce5e0891883a32d243f486e90fc61d0c23b81d1032b317c0f98667032907ce14e894b19462bc20e8c92b1c26233c4808917056e09345d48395017a05cc2528419021d065649488ff161223320c8c02700f602ac0008d831bdd02ae000807b004e02ac0c3c9f9131102ae03d8027000200942918b490fc61d0c12987e51616) (ReplayFast.packedGroup 6 0x173446981ad090a0a1c05282e7116e349406484250ec6124438a83450b560a62030c2fb125e225443180f50e8a2c2c4e3870f0b5e11240308737042903d6476832f04c625446d28997137e0a4c45b81c311a606b41738286810318cc040808a80bf017c06dc66301a71ac44a7405f80ce264406d83810cc618e4409887d109a2534486892111ee266c069805f0389036e1c0863900ce268c673832f04c6019c4c88b83132619cc3e887d3138e1c7433180da81db10f41ca824b06b9036e19782631292253449088f70b5e328c0d6822e81031a0c1b986ac80cf1ad40408b8300ce351a018c2610061033606686fc81032e0c673806780ce15ec21f80730d062cbc23e80811a8201a409f408184c215ec0ed8d4a8063036c153402d806200b4248885080cf1ac46b2868300ca01cc0338383170604fc076892f120a020415a82b711da03d4469408181da019c48d892f120a0d1c4a889750d06019403986b107062e0c09f89911a8603d412e88d3049a051c3dd87c30e861ba45818295071e0e540dc80bd062605cc04086a902e2048c3bc869703fe26ea0a3c8d3049a246c2bd81470c8211ac4a085f30b860f8c697865d1a960c020a3c8d3049a24141a381b903ba064c0c682930e821d0c507875b071e33b41a18313116e0a3405280b3028e1222076c66301d9051e3bc8bd881030aac23e808081eb15ec2fa80f481db2e0c2bd868300ce01941c1899100e621c4486892115ee23dc15d8ce701da19cc2e485e9118a03d64198c2709fe048c3bc40ed92420aec486857b0fa21f243ea8b0b136a1ba414981b901da197423e847f1a961fb2076c1b912420aec0a98949109a204c2bd86830cbe2a7413387ed017623141268bbb037e309409d81e2817715ec2fa8b8115f902060328a691a51019e03280730d0602ec032807303b20d141b98b830af61aa4033808104020ccc17a80ed19ce25d407a895081db01242728c93030a146c0a38ca901da15e2199c68304c60cbc6f1847d1a82069c4ee8485050e0e3417b8b1f0b4909e60be88a6840317d4100423998620e52117c485050e02941738425115103d64af892f120a23b407a88b683b3076432e868300ca1ab431580731a8a04fa0ecc68300ca1ab43158073064604fe1db808a80e71abc35a813f045e01940ec895f08ee01bc0398683066604fc117891b125e24141a380650d62261c0ec895f08ee254403786831bf208e408a898304f20dc40da850713ea128c1e3840f09b222dc15c866b11da34bc65981270ef2169c0d688d30bae1b8a13cc47700e61a0c13c81b51b7109e60378013113508e623b806f0d062afc31682790af608e42e383b31a4e06d42838d2f05ea01242518c5109d50dc6009837084f311dc34183e9173d08be09f822f12a104fe358827900de01cc032868307ee11dc09f833386660dd440f8ad1113504fe032827907ee0be409f86b50cc610da232c91311fa0d1c4934437929a24344908af7133623dc15d84370ce50be623b868309560be221bc7d10f92271c4da85ad052a0f1c664413f87ee11dc13c806f00ca1a0c55f862d0d6a0dd411c83b3036a141c4fa84a31b160fa42758b830af6349c32f8d2f027e300a1fbc1d907010dc61f08be685b714c46274271857626720ecc1d9091609c416d866301510b6e0ec82db045f08bc6a140c388ce030a16dc66303b30cc435882db121a09c44a481d90a5a2534426887d10262544245899113360dc41ba80d311ed0dc64a8899b121a01944a6884d10fa204c245899100de01cc3418ce701a623dc1998261103e0ab415282d7166e03aa069c2bb0ce61f443e489c7136a1fbc06942db92a209e6673822f84c60cbc21b41d986620b6c138894d12a2122c4c8822f070a1ac44cd827906ea339c5758d0d07b20f5c0ec8e2685b70b6c198c6b512410b6e138894d091626444a883710d62266c57583d707b201bc0398683070a2e0c67381d904c60cbc56486731c4e0b6c4c94271891601bc03980650d062afc138862d04720ecc198407d80fa30c437a8317071d0ece009847d11350cc65c182ab8af63392032c5510aa6019443883310016003401c83b303220aac1f9c5f10af604a21d9c06507650ede33188708767154c2a888710cc627ba13cc945133624340e2c92110fa204c47b8af7057619cc3e489b505260a540e280cf01a21cfc4d941e3862e2e72032c6b50d620192085c89d107a22f2032c6af0d06042c2a6827901520dc40328d851706098c341865f03c632ca13cc54d04f20e063318944860f31cc235846506aa0f3c1d942798216268c331854d021636144c885231242253457583d907ae0764713867305760edc47b41d990fa204c4c887d10f92271c40185af0372123c05e89c511ee09841fb410b9b0a0fcc23a891b130e24bc4a88da50a9a257c4ba862d1322154c2a885230d0615ec0ec84e5060e25046d1846b165e197c4828347107a22dc13c88d30092093415b810b02e615a4603839484f317d41c0410b84ce03b40858279192511d66c284750cc618b42a985510d06253c2f385df126607644a544759b0a0fcc2a689910c5a154c2a8854d0a461a0c3318b83128a2484486857b03b20c1c6d18b2f11ee2bdc15d86730f9226d440182930ff612321d9c3b30ad107662bd88770be607640948da307c634ba1f9c68306e2)) (q (ReplayFast.packedGroup 6 0x101c363890502aa040a0abc4d9008a0bb411a8209078e06e42d941038b9225444c389410baa17ac4c188d30cd6040c476413992a200d44c589870a461a6c3f18aa90d8e25d448281390956264426284c10a9622dc4a080f5013e260c6d885ad0366234a09cc0351316261c291869b0fca2c2c3f18aa9080e1b1c48281391282055633588ed067205544c18db111a606b417082870cb608920aac9050a4600d42bd85f301ea2e244af8dc7091a17941e388b70b8a0b8c0958c8d03b904e64ba8a7f130d045601a854b09320c52082c25700ca1b1c5c180650cc6339c08285c90bd2266c462810385c2040a082c03500ca2e0c33189530a461a6c3f28b0b0fc628fc4a48ce714fe24cc08286731322153c2a580f510e2027c4a68b5d0372328c12a8a06820b23dc15782bf057a22a446280450c12031c081c57b067219fc5aa8d331066329432e8c9a81eb15ec2f980e7806a0452068c15902ae0a52032c523006a019404f8b8301a2262c482898713061a6c3f18407155236c446980e70baa250409785430a8a257c4a885e5116e137c02285711851039e01a852313161a6c3f18aa90e86260c49781b1120a2254417809f0f5e04bc2a185150fee257c4f083d70a0223b41bc81f11235034612b8065133e148c09785430cc6034434d87e30fca1d0c5548b0b143e204c49088f7129a25141a982bb0fde278463340d1806a254a032cd651706148c01a80e701ea218c44a8951131624140d8892f0d361f8c3f287e90e86101c58586e90d9e15cc2b7855d0a8615142a3895f0bca22dc0818a47052a034433588ed020a234c126813b0c82113403241058af604ac57e8857020903d607a85c9006a148c2f485e7025e150c2a285470cc619c44a9892111ee251457a88a910e2231449981d3008a199446f81ad05ce081a097c0350d9d04562a583e9062903d601a857b0a4603d44a8898b120a06c4497869b0fc61f943f48743080e2c2c37486cf0ae615bc2ae85430a8a151c4af87f1116e040c518829501a219ac4768115091a0d944a081c902570b9c1124115912a218c1e3810511a6093409d8643089e0192082c57b0bea04a2081c92f120a15ec15782b5056e324c47688d30bea011457e8857025103d6291803519ce1b3c2a185450a8e03d434d87e30fca1d0c51f8b0b0cc6248447b894510e2243415d822b0ce612ec49985f3080a2a1c1208327035a116207ac0350c51039e5c180350d9e15b41bc8d8481c306bc2d040d9801e318a03dc5f5184d01ce0aa81390df1019612681bf0df20e5201ac6b3006901862bd8d2e806b1abc01a405f87e60a0201ac0d9006a25d402f806500c201c44e786b1130e1a0c60b86b50406260c08a819f125e2d8c1a28071123611dc1f283eb128213f428381c50baa26ec3488a270356044c2d388d3035e317447687b90e3e36f2030c0d900be01cc032808b02e22d8c358863300c2039c2aa89f5148203845fc406181b2019402f8073011605c45b186b10c6600d45b8897d0af61c4c563857b02e22d8c23b86830b6e0fa41f7850713ba34bc095818e806b036402f807300ca00d40308201170501861348685011603d42aa8804806b03644ba805f00e6019435a86b11bf200d423b868300f607644c181e3094227d40388987125e2414283829f00c204bc0f58b630cb62f9c0818105184225041c685d50342234c1948ab281b715ec2f785be81b3019402f80db170603641008071139e019402f80db1706036410086b504060454341847704d605ec1f283eb093a061427e8cbb0356001c16b8ce6840701c423b8398840311dc341826900c1036635a80db00be019406c819f982e33a45b140d99706036c02f806508ee1a0c0f189f50942036426c856081b3017c032847701b62e0c0f189f50d06067c06c828b1bc6339a0ffc92b127a317446741e388ee1a0c22d829f16c507661f8862b1a55071620a889a833f1a0c2758618833b0ec4244418d899622a426188ae830b1a0c275841c8137026c4b8413185ce080a06dc06500be01cc23b80db026205c623b8a6882630194039805f08ee036c5b186b10c6604c4682855513ea29045688d208263198c098415d91fa119414a413180e6017c5b180650d6218cc34186b5006a0be423b88f71242253c15d81b513ea0fa422f89330bce020a06dc00b067900d602f847700e6019440c80db06e6367c007803481b7017c23b807300ca1a0c5b186b10c660c8c448819d13e902064a4892111be2e144544067815e00fa02fc6b50102017c03380a906de15246a340818102036a07ac6850d6218ca040c06700be0204341806500e605746738b8304c21a0c07a89bb0a36146434a81af0bfe0a34049813082bb18e431986ad06ee0eda0a3c1ad16f6357a07acc3509f9020602f836f0a92339a030c15d0cbd017e02f80610d62261a030c06700be02a4482892f00e6019431c808100c20abc15a82b711da234c131832f050e06a40cf89bb15790186032807300ce017c05486390102018448240ed8e1e11245ce863c80c3112c31c80a9130624bc4af8975132236444768263065e03d43c5878f080e271c38586e90f3e36c446980610b9a06b42428287014a0b9c21288b680c30bec497895112ea218c4178061089214c40bc835118e603b207ac8ed065e098c31c8983125e25d416d80610bae) (ReplayFast.packedGroup 6 0x4cc2a4405f88aa08d2025c7790b32191a01cc17d099e15aa01bc9a909b605240de80df03f606cc2534033857a2eba007c5db150d00362fa803280170034007800b002e022a019c57b0b85005e00b86bf0ee500663fa853715c5005e35780850aba091c005800d001e1af400b8bad006e021c689852f015600e401980190d3617243f18235080e138c0318c79151e31f201bc5f9006d00660428d13048e14bc34d87e31552021468987ef0a5e0034005800f0156012c00c869b17be1f8c203848f0b5e271403187da802f0214689800d0016003c35e801700be021c2ea80d91062091a06cc00d0016003c35e801700be021c0428d13006a1e3441f878b138e2c1a042c00d0016003c01c87ed010a0fcc61f4085821e0034005800f0fda021406e8792810b036426a8773001a003c00587ed03221e34285808709b631e426b8bad0d7a005c055826b18c20212087c0d909aa1dcc26d8c7909ae2eb4006800f00161fb435e80170156017c04381910f1a142c087865104d61b04042410f801a003c005810f0d7a00cc36081cc821f19e406c405f80160034007803900bd03763038c3e81b31abc007800b001a2e3423b80391122129c35f855880c7224403189e5032902ae09f84ab001a003c00580390066224403187ed0156344c25684af09661dcc5d68c7901b2005c06e810f19ba05cc0c181fd0eba0c140428c7d03221ae4328824d0f1a091c15b853706a6206c5d8839481bb0034005800f027e1fb40558d1309660c8a06cc60b185502ae09f80ab01b21b2400784ab0016003409f8b8d08ee215435b85588157003c255800b001a04fc5c6865d01ba00e4019889100c618e414d82f90ee613042628bad18f208d44f183d30c0a0bbc05582eb010e19443cb808518fa2fa4126819b02210be609f829b05f22eb4264832398f20bac65042f9801e12ac005800d027e215401c80330cee15c4216429b827e1afc00784ab0016003409f8b8d08ee215401988910ee6156426286bb17fe31e2045c83501150376255800d001e002c01c80330b920c8c04380dd011617642e982f881bb0c8c04385c909560034007800b007200cc4488327002e172c2ea85d7112e2eb43c98235085a03740d187ed053631e42598d130ae22152193c327175a12ac006800f001600e42e48033085a11c43b9832311221adc0c887ed0ab212b42538d12864f0c8c043800f001a002c2ee85cf0f26225c25581d118f21b24267877286471724255800d001e002c01c80331122018c2e283231a260c9c3e783290d9219243b9842d096a2eb2194c5c9001e002c006803907e61e5c0198017006e178435c823517590c9e0058063001a22440078039095617241918c4b1a250c8e31b85c285f303645d6842d08e21fb4261877285eb198c30b899a85db08d422b842c85b7098465242bf893e05b4094414985d609845628bb902c2052215ac57b143a0aae59a85c2854f11140a7852082170a9c08582ab096623145e6894c855722cc5e6889c854f231c5e6895a82172bd40858bcd11650a7e483896112a622e4498891d096620f214cc943099e26244c288d504d6142c4a9429385ba2e1a145c271099a19ca140cbb50fcd09ae126846b02fa15ac3d08b0b06a9097629b8af884af0d145644255924e23f44578a79122508ce49388cb046622ba121c8ad124a2324119c2cb168508be32c847d0602076c5d3422584c20b645c48b3b197e288c0ed8b330026280a0e7c65908fa11fc1b581cf174d08662df8649085908564ac86671289082641e88f702fa20f448388fb1022081e2858ae084072f6c3e68df4840322ac4ab8ab7124507c62bd8b1701b507ae175830502920f7a090c267024237120f1c69d0fc61f9c3bf87a3091224844a388a902fa0ed2071c47b01c62fbc251412d90360d4c09687e283bb23f429488fa83b307542fe40cd87960f3c4d6401d88d6113c2af84070a1e14340c58219074613bc37a86f7173a1d9436c83db003a03320e9cc8712a107264a589650a1625ba0e2c0251272132445741b3883201220d5c68115b506863c387e1091e2e2c52e86a1017a24141a28a13125d067e2228520831f0f8c1dc8428830b01743bc8b5282f7196c32e83ae82e3251425b894682b316bc4c14157806a027a0aac2430692304a09cc57b0be6167a088c2b70386274c55941058aba25845d08ad281f319fc000857b0be227ec63681a70602197c5808cfd06c613f439382328193079402480c91286254c2ae83851b7603e433f80010af617c42d081a7035e0c044dd865f04f61a5a07ccdbb0bd6108c235855d156215ac5d0817302fa22e41758ac509b6241c088810f14320adc05280bd130a12240e18c4c80371e04507876f0f3a103400d856a8193250c4a984c70982262c35f89768083241c49888b9057205f4064889910ce1af44c48105004e247453c80a7107a1d043a38743014a14b429887a90e3a1c143ad80f909220d3c67683910e06235418986f105d20104147840107fa06640d6858912fd04161a2854917b5040e2bd865e81eb03d43f18629135e2ad207ac9951552198c6d940658a4600d40328b83020a262c48289870d361b1c3f189751552254409c85c90206264426284c10a9e152c45b8941011603d44c18db111a609540ab41038272254401a898b130e148c34d87e31552))) (q (q (ReplayFast.packedGroup 6 0x1bd40f68ced19850afe3028184853f299c555880c85371cbc4f3425f8592170c5d3885704bd00de13082df177206f4536803684e7069c19c81af0d2e14244dd8565174209ae081822588f611e400540018aba010411285fb14160004273422585b2163459780111a6a08946bd423d91aa23bc008891d117213142ae810100820b64110867f0b1a2cbc69a82250e210886498824d02fa13142ae896d1742159c3ce87a70e961ba4278884305fa33b2020c96100221574020410191de18e42ae8221128600042fc830509ae0fa4023810105da16fa110c8ef044208f44d4422188d60fec49880431172077c3d08b0b1bc223bc49886390be215ec13588d500f60ba40d6861f0416088412d426b8bd62a22020c29f00822e8211ec5f11bc106a62f58931049a2584235883b14e10416082850b12d900066cc89530d7e25dc36082e916b6258400884ad03522e84000884902d601020d4c2e916b61b04008860f07a60a7c0a38de0821b138c022860f021a28ac009887b00e20fe411a416b8d7a0c1430782610c9e34540ea8c9d02d606a41bf8023047a0bcc2e2425792fe25ec560893a848f1afc35789490a52254a0fec7e30fce101c3d1848f155e159c05e888311b9078e5d0895712c224d434d8a5303c507ee3f18cae83c72ac44ae41df88d600e20e6c4470cae052c2ce830a832b0b6464681ad00de09840038a6b01d60654005406f84c20b64003806f02d6077c65f41b3991a09846da81ab000e03fc64e41ab8af627ec2d084470295065624b849d075d02ae25282bf094101561bd81950156063402a847b08f2002c5c185f31732347454186c705ed05b62bb869680ab02ac1bd819509561294250816d00aa2e0a0c6c18d073901562bd85f300aa04a20cdc65d18d506561bd83e90157059445b89510992250204ac97f12de14a44b2406d928212bc260864d12bd01ae360833900d634cc5c1406b80d61b040598779170501ae360806b0bea2e0a035c6890d8a1ad419c82e100d601b443280950cb6098413380691a420c5403880551039025634486c102062e0a036c2e10cb2197423d8ca5015620aa035c06b0d121b1c36286b50d820ce4170806d012a15ec652409595fa06b432d826304c2099c03480950772215c18a40958cba196c1bd807100aa0fb444d817b1742060c1dc804304160904314869b0fc61f942038b0b0cc626dc22f864080db0df404a862080d71b0430e8b8280d3196c13282670835002e034806d00d6002a0c1c98b116e25ac482891b12be14dc5b58b8a82e7189c312800a827f15fc0a186368267245c495890114f222ca08ec67d0cfe1a04440890f12aa257c35f8ba112ae1a744a287e10a162b7206fc2d71771037630b870881332acc4e48032810f14dc60e40638bd61cc43b78a9b16fe102200bc9591252223448a40118022021413780990d7e021c6a786af00c616a45d0832f04c601d402380170d7a1b0409280930ef20a240af82d90cee19e42848521088211142178389092602dc34d8d770fc61f9c2038aa90f46117442e8e1a8133021c197826300ea011c13780170d7e11ec6788085024a02640498779051212140af86770cf216542908441085e34c2042c2630355018e13780170d5e1b0435f808704c60cbc340806308f633c4008857b125622cc4c2894d12e2259c0be84c50a1614a42b3879d0f361d2c4fe84f10d46044c12b401184c6021c197868104e609bc00b80110d7e098c1978681105a016c02b852107e9018e031895b042a021c45586c1124609bc4aa86bd12ba1afc4ab86af1742005c131832f0d0201d42bd88c71a9e2514580850b0142080456487a7068a3652031c6bf0d5e09bc5d080170d82021c131832f0d02021406f8063124a24ac2bd8b010142025c5648289068a0b6416389ed052d018e340832f04c6021c1968681065e098c04386bf0d821abc00b826f1742021406f80750112004c00886bd05f60b6433b806301ba0ad41a2806101421d8a06fc97712da24c445c8985097215ec5808953012e142c1448ad505b2241a042c6bf0d5e09bc00b86bd010e0cbc3408085023a0d1406f8e2e823b005c0088263065e1a043b1809317a620b206fcba10112098c17d80dd05b20a2437081b901bd03766a780dd12c622bc47e8b6b058d037606e88ad128e1a9447d410f941233b445840df84c6353c06f8963115e25cc4b78971058e1f8c3978407091e2a3c05e88fd05b2193c14388cb033209342f182cb03d1037e13182fb01ba22b44a386a511f60b6419640dd858e1f8c3f087e70fd2101c3a587a30dd2123424780bd01ba22a44a78b6d129a33b447b864f11890376639850b14e212f42788567089e04741d1817d0e4222d43b38c4707b902ae1be80b480c722cc06e8984802f005c13780ab02be1af403140dd92b6253448086a512e1018e1be8062802f098c19780dd051219e400b40dd865e098c043868104e50366459898512ce25344b884c50a16078a00bc087065e098c03a80470156057c13786bd0d5e1b0435f86810512121416c8677034e16742c980170cbe11e41d58ba1056a10ac05b85b918fe1a6c19287e3155231bc5338ade81571abc131832f0d02009c66d408b993e167a043c263065e0bac144826f016602bc031401780da01ac034801680c7098c197868100c502163608d3e80c7) (ReplayFast.packedGroup 6 0x3004612813b0dee100c39481ef03da062400f4069803a19bc5c180690bea03cc462406981e62314359801d19ce19bc5c1857b00f601ac490861d035a33d447b82bb006200143bc895306a6291c34e81b90fc61d0c619813d02e202ec0344171835a15ec1d6819704d62db209ec1ad0cae184414680bb025b02c400540f381e61b1c49040e18c3e0382079c03101b61acc4a940db803a253c2f48ce7150e1edc4fe8afb0d3a265c4864081869a253c00e831303f100c6361801d0d8a2484673866f170615ec06e88c5059a17bc30b85a1034e06642cf808101e624cc3d88ae90f9227f409680db0b86188c0b981b912a61cd434e88a9068a00c2096c01d19ce19bc5c180dd118a252449982cd0f622ba43e489fd0fa21dbc2f682610762185c1e383a50812002c513803d0d62057c4548953121a0b5c05780d71502340c389894681e70074673808104c2252436289210cde2e0c2bd85ef0c2e16840d3859f09e6037413683b9030a2f0c4a3800b01621ac4144895305ae14a402a88a9008e05f407980c3080e1e7c3f18567150214240af890c81e70984058828905ae2e542e181730542048411284e90431030e1e383e90185020600e89490d8a24843378b8319ce15ec2f786170b42069c06e88c511ee07c41e386b112a60d4c34e87e3080e28fc040893304da0fa40b840c3896e2512040c5ed051500764a8801d0d1d014e2bd822508f236a426b8bed07d218ac11a401d92a20d5c5b38921003a254409687e51616014c2f885fb12962d3c4624053825a1fa437487e516161f8c3a18b6712a21a6400e86bf1292014c4a58a8d002208ac499873b0bc218f2029c951003a014c35f8949025a1f9c3d18b67124215ec04082f31152030c49984d70bfa076450581b9056623da061c17d07f6133c23581df169615a428482250a4614a453b89468103254400e80530d7e252409687e90dd21f9458587e30e862d9c49088c5010223dc1a982b71866291c05e81b913c624cc05cc5eb18b9020605c88c50d7e252449088a9097e33b41898345069a243434083c480a7254435f801d01e62a342bd88df128a04b43f486e90fc6101c3a18b671242254434c8639129214bc0618081121a09bc09e88c5049a0b0402983c707c6123424a81d709560c6c6a780bd19e223dc579848106a62ef404b839508263162029c0f311be2d9c490812d0fc61d0c2038a8d018604f446282c112a20074040890d04de1a044a4857b0fd21ba434c8639143a0c542e1845706d206e41dc83bd00a6075c10f88f719e2014424088a9014230bc676413d928a25242978951003a0f4c4548d4f0fe2123447b83c7134d030e4a289490a5e00740798a8d0af6237c09687e70f461f9458587e3080e1d0c5b38921102621f4426893317661cec1e6813d091a15a41e381790b86030c0dc85eb118a269c63b88f681e7251409687e90dd21f9c3d187e516161f8c3a18b671242254434c801d102621f442682750022243435f89490a5e08ac4998bb30e760f3409e856902f2030c2f0866d042203ca096cb671242254457d869b121a09bc4a385290d7e2522012cacd14c900764a886c112a21af44a78025118a253400e88f71b622aa43dd8921025a253200ec9510d5e0072096c6ab129d03a6046873e803b009446286bd129e24844a6801d0f761aaa00ec025118a1af44a78921049a254c4a685d7155216b41e380e90d7a00744a68025118a253c2eb8191128e0bb412388450c0a1a6c67b87e5085a2c2c40040e9929a009446286bd129e175c4908953049a06444a380e9129214a42024045918a23dc6518360804b009435e801d929a252c4a785cb151a00444868191128e204c43e884d0d5e1b0435f824712a6248434d894916ba10141a6830b0fc61f8412287af0e96007451d40258322251c4a68025052603a4360804481d312ac26e86b909aa24cc4a9825d12890116490894d0d7a253c012829309560b740c8894712921abc12389530d361f8c3f387e9080e1e8c3748045025a2d740dc80e9128a380c00c8081017a161c48640e99292181c0c88947157603a422f88a902fa089a096c8df102621342ea82c30d3e014445440458d5e254c16e86070fe60b6c0a3803f126602442ea87ac804b1af401283d3008a237c4a786c112421afc4a488f7056206444a3881310fa2134454817d0d5e091c6cc881b025a0d4c3f480c50ec21ba418e8431072a10cc6184025926609f435e86bf129200943608921115206444a3894908be05f41ab82278a52089a13ec8f70c0e25341788c91128a0f4430382f1192225145c386c1095613843578921129209f44a9404591ee181c17480c7008a0c9a194c107051d01161748b87035a181c063804508420c8c2d3865b0c3a052a193c607008626a44a289330322251c4a683270d921adc4a48953107e27b429d432793522514499894d129e17dc58386b90d9a271c4a989210fca28ba192c18f07c611cc22b8a1c8647181c0638b870b461084021422b92a62484486834d060a22a467688c505d205ac5ad822a8103237c490834d15f61fa43748bfd01023554462430b959e2bea17ccc5d159a2bea179c5fb01d10bb649985dd0d7a1b0435f8247129e117c586892085bf30e40ef42c992422314126881310fa23dc6518af716120adc3b487450e860c5c18c87310eb6)) (q (ReplayFast.packedGroup 6 0x1d3c38f876d155228fc58587590b5e06e407b81ad001e231207bc94f006a169c1d886b3129203cc46280f516f624cc3d8845f06aa1034120803b040903d615386968187084c409887d109a01da05dc01d0cde2e0c32c8653124200344a68ce7102621f442680bb0d862d044a7899b02be11bc34b890d08720c4c1a68afb0f5e1f843f287e90e3e2c2c37482ff0e1e2eec1098113118a06b45bd89330a0a0f2c44289468177007449086590ca6339c409887d109a01a40af846f0d2e243421c8313069a2bec3f0871f05fe084c107811300ee14144a34077886a2212034c949003a339c409887d109a14244dd89470a521a6c3f0874b09e2044c042806880ab00743378b83007e19643298025124200344a68ce700b6015c0d7833f08de0a1c14682af014a02bc0498091115201544a980310ce2176c4cd88c50d86357c12c894911ee05f41a98a2f148e1f8c0dc8719040a00ec07d4055806a2a4a018c031129214542b68575128e128c4a28cd513fe2032018c5090aba1b4c6f58520804b00344a6801d0cde2e0c6738339004a1b1c4a480310d8a1a5c4a786b512a6015401f807700b606bc2588bf5050e23dc04982e107360c4407a40778a120074673881310fa21344dd89470a521a6c3f0874b09e2044c16280699476243202ac01d0cde2e0c673800d129a009401886c506721ad44a9899b0d2e1b1c4a480e1184e167c4dd88c5088a251c59e85291152063434d82d11c2d00c636389490ca619f433f868101c2309c2cf85a112a6251c48688c5034e14a42ed809916ba23dc0dc82d30f7e0aa405280bd1bee0eec1dc8b3d126603dc45440258d8e0074673866f1706187c30e8b3d115200344a68617129e0bd43bc818d004a06b42ce88c505a219cc3e887c913be011c2d683c7161618f4230842908bd00964a7833909622fd414388f702820b8435a882901e9003600e866f1706339c018894f00d22524006892106720094035861d0ef2187c46285e900ee02ec3e887c9161627f402a8b3d008e05c41ff81810186002c0d38c8d09622fd40a086b50736254c3b1829d0d39030e2bd894f129201ac46285e9067218743bc861f01761f44585866f07fe011c3e48803177e02c42ce87bf02e6030c4a38c6d024e0194281417382e610a20c0c57b07720f8c0c7817388562ca4274845714b105c603588c50be6299449941398d6a254a02ac01d19ce19bc5c1800d12420094035857b0cba09941308267001601545a28597075d015600e866f19ce2e0c034800d12420ce4012806b0ef204e402a826111ee099c1328031129e187430f88c50bd202ec3e48803078e34844a28b6d092104e6132826700160984171818101660a3c2cc8b451a420f8c2728bfa8177231433780bb05c62cf4059826504c2099c14788f70016166415e8b450ce634844c840778062253c00e8ce7001a2484012806b118a17a43378b830c3e187403489490cae05cc59e87e3147e02ea012c031129e007403489490cde2e0c2bd8ce700f6231403b8139126606240b8802502e5062600e866f170601dc09c893319ce003449083390062253c03489490af61f243e989fd0f4605cc34b86b50a1231b44a98a990a52251a0b9c67d0cfe254c572894682e300746738031129e01a44a4866f170615ec03d88c50bd20034490807702721ec433982bd11ee09842d281a70e760ce434b8b2f0d6a31b4112895304e62e8452a40778062253c00e866f170615ec673807b118a17a40068921067201a44a480770cae19f433f8953128e14a434d87e3147e02ec171882b050e02cc05781af034e017409ec3bb001502ee337805514f622a203bc57b00f623142f48339129219bc34b86b5088a254c03b85f3077203842d0805d1376069c0a68145128e002c3df852904ce23dc59e882b057a01541cd86730ec61f240db890c80ef111428483b10bd22524499873b0f62289c1d383a5165e23dc15e86730fa21f4c3b787a317a22a6441288a90a4614a44a282e3128e12a419581b4801b00c44a7801d00d225243378b83001a231405d85f300ee24ca05dc01d001a2314018894f027a254c01a894700d225243378b830af602ec2e185e900ee2a1c49987bb080e030a094c67d006a15ec2d089fb0c3a1de41d2800513ba34bc0a983e9090102ee018894f001a2314126801d059a17a409e8953070a01a44a4866f170615ec67381b90176243409485a113f618743bc8077000a24cc1dc81530016099464681db1479054e13380b1051904a6018894f001a2314126801d059a17a409e89530cfa01a43378b830af6339c0cc81a703d21cb439889b50fa22c0c33988f71322089459540bb8cde098c20b80bb0332069c0f482250e6226444f940bb84c60cbc2bd85a1090a06ac3bc80b302822882006c01d0cde2e0c2bd8ce70bea06b4006890d04c6021424283ad1a49003600e8ce70cde2e0c0188385027a254c2bd85f501c200340dc807b0c3a06b467a88f705761de409b8afd006a251c0348949102621f44268b030e8e1c1405d85bf074a030c4ee40bb8c5616f421881290422083c21981530e0100360d68afd0bea15ec0068d27017618b44ee825b081504f61c28031003a01a433786990d9d03ce2f482cd049a309433985630729007e3308665059a09341a68afb0fc61f943f4872f147e2c2c37486730862) (ReplayFast.packedGroup 6 0x143c076403b803a339c3378b83001a003c01280310d6a24844a7867d02ae25344628615007623dc651824d007e1a5c0228521077a0204143828d0b4a019c17b4081929e09342e481990221011600e82bd001e1724006894d19ce053c0a2819903d21cb44da8b09137a24341a28762807f18743bc8599149500ee4a78331118a009400e8031001e17243378b8319ce0b34126803b0ef218fc05d87bb031a2c6201dc8c50062007433e802512920034337800f02ae251c2e48b8319ce1a5c284803b007e0a1c4d282d71152030c1a28d10807f231400e8025129219f4006866f001e055c4a385c9129a2e0c673881310fa163c0d38b2b044a25144c88e270a4a1f2c3e887c90fa62bac3a589c710061e8c2788c0d104200a425e80e8807714242e4814f0176163c0d388a9165608945d186d280631ac400e802500621ec4673833912420034337800f0b92253c30a845f007623dc15d808280770074673866f170606b40188933067224841a087790cfa003400781570b92253416a803b1152370c16781b9144a2c4a01dc2d50fe606b4057803f165616941d384810886002a018c01d004a252467383391242001421c866f17060d043bc832f121a0c4c00785c9001a25341fd86090c020ef4462894f059a0934164803105ae134c2d28199007606e44ea403b85ae0b3433781bd054a26441a283030ce500c649088c5059a19bc0c68d01047d0096359800d003a19bc0078157128e17244a68b8319ce204c43e884d12a60094189832f06722434490834d0d3a1f8c3f087e915521c7c37485af0b5a0bfc08d81190462062c06689330c1218044628bbb129d00964a9800f003a19bc5c18ce7004a1b1c490803b1abe2314018861701b500c600e8ce7001e0094363892100760a3414382d71a4a22a46af88c5055e254c2e486c3129e011428e851f0d16342c04b809100610116126801d001a19bc0ab89470b922534673881310fa21340af890d069a2bec3d787e30fca1fa45548b0b0dd220842188c250e1e04ec1ca844f02e900ee4a9801d19ce00344a685c90cde2e0c0cc81ad0b3206bc2cd88c516820b340af890d0d860d3457d894f0c2a1ebc3f187e5107209341e3872f161612ac32181ef08c200ec213402592a61b1c00fc8f712420d4c00e866f1706264c00785c9001a25346738a470d3a328c3f181ad0c1228fc143867305ce0592007c00d129a00743378b8319ce204c43e80251242003c30b861d05ea001400f86b312a6036c46281ad19ea052c47b899305ce22a45178353148e1f8c3d787430746114414a835f01821b9200fc01d0cde2e0c007800d129a0bd40128921003e02044868099068a0dbc02288f704e2037e65189cc81330204486801f0cfa088c0074081804a248400e866f1706003c30b894f19ce1874002800d129a0bd43bc8081068a2bdc04c80bb115205c41678387190219ca05dc0b301ed02660c680df132102064a48025124200743378b83001e185c4a78ce70c3a00143bc800d129a011446282cd0d5634443dd88a90e8602cc07b8b56808b25240128921003a19bc5c1800f0c2e253c3bc813719ce1874002800d05ea2534409884d035a33d40a588f713260b9c454818d0ce61f443e48b0b138e26d462a80ec803f00743378b83001e185c01286ce801f0094490800d129a00743378b8319ce003c0708c270b3e23142ed801f0d62254c361894900d22434197815f0a1226ec222894700ba14a40a681450da60a243b188a9068a0b5c50a8aad008901a600e800d129a2484673866f1706309c46280e10d621b0c02a8953059a176c2cf834d003a254c3378b8319ce01a46ec846f0fc60ef451f87b10ce501564a982cd0bb619bc340890d069a2bec04c87af0fc623dc1e38a3f0ce606344c889b90f61007e00e800d129a339c3378b83001e309c46285db01c20094490881310fa253c02a8953010219fc3408947121a007c1a68afb12661ebc3f187e50fd2061451f8b0b0dd204dc218870f184a03cc268408192a6248400e8ce70cde1b3c5a0815f0d2e02044864055804a248400e8ce70cde2e0c0078c27118a253c12682cd001a25342ed85a1034e06642cf867d0d66252402a8d11115202ec47b8ca31b5a26f205dc03516560b5c11283a7000e035c2404055803a339c3378b83001e1acc33e8035001a253461388c50bb616840d381990b3e00941a28055165608941d3817309010156490894f049a0074006894d0bb6044447b400f804a003400e80550176254c358899b003a339c01280550176254c358800f068a060457b85491219060600e8055004a02ec4a986b30cde2e0c01f865302e60d14358800e82e71ac400e8ce707ce2484006894d02e20c4c0614171924219bc454818d059e19cc3e887d5138e1ba42d7823f037214fa061c01d006a251c006894d19ce19bc34b86b30a12252409388a9031a0b3c36986730a4a1f444a289c7149e2b42007c02500aa02ec4a98035128e0074673800f02e20c4c002843901860cbc48640c385fe083c0614171803a19bc5c1800d1336253c01280550176254c01a803f0ca6248467386970d6625240b882a70b4d05c6006894d003a19bc5c18ce7033206b4462824d1a22044445488f7024f02bc07bc2d70511003e0128921003a253c3378b83001a25344cd80550176254c3298ce70e9a)))) (q (q (q (ReplayFast.packedGroup 6 0x4448c866712f61abc4c480250d8224b400f86a102fa142c3f187e712d2101c3d1867f0ad21184018804f05b22ae44db40318af62e6455d8301165626da012c00f001a198c4c3866b11d6007445a84c50d5e06444b4850b116a004448c89890d82007e10e892c803b1574007800d0cd623ac331898700222464333897b0d821abc49689890d421f8c3a18407003a26a44ae84ad091e123405e8d83078e26a44ae82eb191a1abc36080111ade15ec50c8a1d0b86038411d825b062a01c41bf8a23056a01ec0d6820b0d260ca200ec5f10c0a181c4c0893f03e6297c01b895c801f00343338663001e1af44be400f801a198c335800f0d7a23b2007c00d0cc6003c34086bd123619fc4b5867d1316218c41788950d861b144f481d3125e2c84350400f8d7a185c0068663003a003c4c1857b15dd003e0068663001e06b446986c5125e06bc36186170b52009465986b11316007c4dd869702be09fc48d80a915f6162c3f1874310f100962d4801d0d86185c2cf81570d62007e0068663003e262a00ec00f001a198c00e8983001a198c30b86c5035e166c358898b0b2a06b4469892f034e1b0c0128905036200c44dd869708de09ec1dd800b08fe040a018c2b7001a198c4ba8863105e22544b581d30a5232bc3f187e10e861d2c6708a31052a13c40df815b011a10d421989ac804b0034331898b076225d43358291165e0c041d3822512d6074c005895f1c16264404480a1010a246c54081a10fc61f9c507874b080e1e8c2448bf10fea12f42b380f10159007600686630c2e1b1400781af0d62262c2ca81ad11a61b0c2d4801d04c2007c4dd871302be02a200fc00d0cc625d4431882f112a25ac0e985290d361f843a584f10226021451d891a803b262c49789050362070c15b8a46801f1b143618617001a198c5e7800f07621af44c186b11316007c48281b1003a1a5c284869d0fc61dfc55480250b42196c659828d014a02bc0c68488804b17243018ab311a50076362800d0cc6185c00786b10d7a007c0d8898b06260cbc0028695123610e41dd8025003a0994133800a804b198c431882f112a168432c869d0fc21c7c17f81130426083c282807712d5007e00686630c2e003c35e86b113162f3c4c186c5125e1b0c13080251282007c00e85dd0b42234c2bf857d1966357c3f9832f1bee02bc48d84eb069a34c4706402584c2185c35e86b113162f3c1d886c30c022dec1dc85a1028e0a1c146869701ea15fc16b80a51bee14244dd818d09120cec3bd82ad13fa186a00fc261001a198c30b800f0d7a1ac44c58bcf13061b1449786c312ea00742d0857d1966289c34b815f0626246c1a68afb0fee1f8c3f480e515521ba42d78277055e0b5c60588b6803b00343318617001e1af4358898b179e1b0c4ba8863105e22540ab896b03a603d4294832f0d362c8448d400f8c2e2f3c361800d0cc62a442d385a512ea260c2e481570c061804659896b11a62504358898b0a520a7c5ae895f0372070c48281bd01ca13ac698400d803e254c069801d19ce19bc5c1801f12a61acc007826504ce002c13088f70cb600344a685d3004a248415d8031035a00cc304880e806718e43d8845f010500c600e8ce7001e098447b802512420aec131890d15ee00344a685d301bd009609c801f803a339c007826504ce002c13088f704c6243432e865b001a25343378b83102621f434c829d003e253c4cd869d0fc61f943a18aa9161600cc2d685af118a0f1c0e381ad006216842d18779077218fc09b89331b96083c2338025049d00c6006894d003a339c007826111ee007c4cd894f04c60a7434e87e3155216b41e3890d0e8600cc46287e516161a6432e866f170618246e5802512421b1c22f863c804b1a743f18743070a0aec0e58839017a12ac252401f803a339c007826111ee098c486865b001a25343378b830c2e1b0c06e86c500d22524462892102ae00cc4a3874303f5003e006801d0cde2e0c673800f0b92055c4a38025129200c44a98529003e0cbc19c890d12421a843f18a3f0076253c3018601118a1ec4662403b801a0074337800f02ae251c673801f065e24340188953067224841a68313004a252429486a10fc21c7c17f811b02321fa437487e3155217244a68b83102621f44268bbb0b5a16bc4628231031618240668932803f00944a4801d0062254c006866f001e055c4a385290b9225345c18ce700761a6c3f187e115521d2c2d7801f0d9e01144868b5519461d540898a750a1213c2022c01d0cde00ec0188025001e1b3c1c2800d12a625240ab89470a521a6c3f0874b0e3e1994409887d109a00fe5f88431041e10cc01f401f801a2534007803112a600944a4801d0cde055c4a385290d361f843a5871f1706339c332881310fa2134340890d08622fc41078433007e0e1402a801f1b6e231201fc6f506b61bec3a9832105fe04643eb403b804a0074018800d0cde003c4a68b830c06231401d80550d8a248201dc01d004a003c3378b830c021ec44998603118a25240188953001a055c4a386c50c96248428482cd15d21f2c3e4874b13fa2a04629890c80631ac401880251292003400e866f001e055c4a385c9129a2e0c6738813109a253c35a8921007606b46af8609050e23dc4c989330f620b9c33988a90fa21f4c0be8b0b138e1e8c3be81df0a56) (ReplayFast.packedGroup 6 0x5600a857f1b51007600e86771731007633b801c8063026c4e48dd0804316b45b28449018a0304066401d8d7e0004302801d0afa163c6968df70cea34c200fc699040600ca00ec001044a17c40c886070c0a1724008800f0c720084018865f04ce002c36086af0cea007c101801d007600fc2848033801e003434e87e30fca1f9c3a18aa916161e8c04d825303fe2ac40198ab303b900ee002827b0d2600ea01fc28f0b321a5a00ec225001e029400e869d017a1f8c3f284a50e862aa458583c7013616b40ff403b87761692018c6c1006100ce007800d1192230c2948ac0806319f42f881910c0e18142e48011001e18e40068203003e1a743f187e50fce1d0c5548b0b0f46026c12981ff06aa08a463a824d03be142c4644021800208942f8860704c2001c59580bd004100b64888925126e0be4464401f8c0e18142f8801e804319f42f881910c0e18142e480010022003c31c86c10cea1a3414480a5003a007e45c896d12ee0a64498401d801a071400e852309420f1c00f871b0e2a271c4fe85ad1c261a7200fc2330a52090a00ec00f001a071434d87e30fce1c643d182330486142c560856704f2247a000c01d05b2098400f8b99000217c430384d300de001c075809d0122197c34682888003007416c801f17321afc36082610002003c31c8a6b09ce051c0d98047035e00b415f805906820a2401080b10b3a002c1928194805b1a6418d800d0af606440038ba10d3602f43f187e7080e1e8c247820112ae142c4aa40218b3e0afc1dc812c803f1afc00e86c105b2007c6468021016602bc3bc800b0afa03842cf83bb00b9008616c8c8d00a209843f9828900921a4c3468021000e288c084816103d5008606b81430116002a00fc01d00a2000434c86bf001e18e4360831b04c20b6400685c90be2181c0c88ba1003e1e2400380bd0d361f8c3f287e70eda101c5548b0b0f4601e422e802d091e36fc0ff8817126a0c1c2d6401f80221afc000801d05b20c6c36080510be2181c0c8801f06821de400284d3050a02bc2d283bb00161a34018401f8d322e84007863904c20034143804b034e001c05e801f0d2e142434d87e3080e123c0f1401f801e18e400686630d361f8c2038aa9091e00b45528dbf102e0d3408e401d8d82007c00e8d8300021afc4918927123e0034256852f0d3200441018a5d0fc6101c24683c705d6199c57c892b178e323401982b4803f000434c801104061afc007800d003e064434e8ba10fc61f9c3a184070f46008430286071766386c22e8aa504a62ac428588c91612259a010c6bf00021a6400882030d3a1f9458587e31552101c3a181911742007417580211b06117401d81ad03a2031c0838d2d051e1a4c0d2403b801e18e405b825303fe2bb456f402185d612ac33d401f803a0bac00086990d7e0044007857b0be20c140708c8d176600cc15a83c7003e148c5d0867f13760c0427e401f96921f8c3f28407161612344ab89350172231a00ec0010d321afc008800f0c7200343318d4f003e1b04101803b0a5e29743f187e70fd2101c3d186e9005a2f7414b848d17ae31cc4438021078e00742bd85f1143a170c07081b90476096c01f8a45114215040be8b3f047100fe2f882af10c228640d68afd04161084273401d8002007c00886bf1a9e1b0401d852f0d32080c52e87e3080e123418482970e860644099820907a22284453801d0c0a0ba40d68b7b0646196c03a403b8d32080c58a8254803f23e4360801e806f1a6c3f0871f0e9600fa00fc011121e00041ac800f0d7e255c4558d4f0d320034491801f03221a745d089550fce142c3d18200803f004448783590be20ae40be869d148e1fa40dc86e919da0e54463824105d22812000c6bf001e0034335801f0af617c401b8261061e0c6c36086af12ee00ec11e85090a1625b46658000807709842f8857b061e1abc46a86c10522014440381a912da332c1178b2a806f007c2f8857b0d7e003c00686c10d5e25dc6b4804105d6360c64689430066235415a81a912da332c07c8301074a0182019c57b035a01ec3bc86930c8d00c65798a9c803f1afc007800d003e064436086af12ee35a44c281050082360c4a1401f83221afc00780310c0e051c357801f128617544c240318d820a440c886bf0022003c00686af123a25dc46a896d130a04142858807044222e200fcba107810076430810a801f0034331800f130e32dc006800f0cce25ec33588eb0cc6261c2ae801d0062007c4b440318a4600d40c8867f1aae15ec2f8847701c200964dd84fc803f14a4018401d801e003433189870d8200740068667001e25ec33588eb0cc6261c45a84c5004a17c40c889690a16004400f8918804b0034007801d116a131433588eb0cc6261c0088919004a06444b4850b0d82007e00f80318d5e2622012c00d0cce003c4bd866b11d6198c4c38011004a007445a84c50aba24642bd803117321b0433d84e70d5e08944c4801f0a12142c4b4867f022a0f0c50b8b01066d00c60068667001e25ec2bd8663130e00740128043127e22d4262855d0cd623ac0088919055e0b9416c82e9125a240c468883d007a2574018867d00a62a745808d21056900c6496817d098a19ac4758663130e004448c8989003e1a8424387e30e3203ea012c00d001e007445a84c50aba19ac4758663130e)) (q (ReplayFast.packedGroup 6 0x2454360892912fe2bec3f0874b11162164411819112ca02540e48a3a80330034000866700321abc4bf40198d7e00040068667003e2a3400886c1054624a40078019042a12bc1e6891511162164411896f1aa611ac52e801d0fc61f843f287e70fd2144428984070e3e2c2c3d186e9079215a40bc8c31004e0e2c1a1402785fe2f8c08f87210e461b6410686dc803f00343338001151a004436082a3001e006410a84ed058e1f9c3d186bf12de072462340198d820004006866700321afc4b74019801e000400686670d5e25fc4948a8d00220fec48a863908d6130400c801f0a22144c01386a10fca1f9c58587a30ad205f445889a905e617246608a7c804f0004007800d0cce24a454680110546222c42c88230a6614d4618869d0fca2c2c320401f801a199c0008a8d00221abc4bf8929001e18e41fd801905461a743f287e716161e8c05c81df119a0bcc458401d85021a8200cc55d032202540e4825680031abc000800d0cd61b0446d801f001e0034335800111de00b43f28b0b0032009c00e889f09b6074445d874901721a7c0288c0511ae0abc1a98c33148e26f405e81b913c623a2016c019001a19ac0008027003a227c26d88ef0d7e2394016869d14320bbc427835311b5009e006866b000223bc35f88e50fd21a6c29488e3004e1b0419a402d801a19ac0c88ae511c50076374802d001a19ac00088ef0032003c00e85230d7e239429488e3032219fc23b803f0af617c445d883309f900b6000800d0cd6131400f401d8dd20034335800111de00640078639003a238c01381910d8215ec46d807f0d7e1f9c47287a3007e05f445d856908d61a7c55d804b03ee17f200ec00d0cd6000400e850b003f1afc472401d8d821afc000800d0cd6236c47788e502fa295a00cc6af001a19ac00086bf11ca00f40168019003a011c45d88e1113e12cc00788ef0a76007c3f187e70fd21dfc20387a30dd212341e3803f11c6142c5388bc50ace118434f80f1033a10a201fc8ef004e1b0446c88db049a0d34609403d91c22e94297803511dd00b6006866b0002238400c889f0966003c31c85f10c0a2eda00fc22d0a750076006866b0002238400c889f09661b0435f86af11b62394477817d0d4a14bc46b801f0322238c103869a80330004006866b003a22ec35f88e50d5e23bc016800d0cd623840c888e30a6e003c31c88e905e21574256801915f202f434f86c1021900b6006866b000223bc00e88bb05e2181c470800f0c7215ec4248c570d821afc25588db11ca14bc00f88d713621f8c0fe84070a12142c24688e3078e19fc0e78a1d061a371c27e401f8af6181c18789a704d20f1c38b807e803b0034335800111c2003c00e88d70d7e0144472869f08d617ac35788ef0a5e1b0458688da803b00343358001003a1abc477401d801e0004006866b11c2007434f85eb003e23a40c8808711c5007e006866b0002238400e81e50af617c412f81b9003e1384472852f19e61b0446d401f800200343358a190d7e0abc17788e511b614bc522401d8002003433586050d5e23bc00e857b03ea212435f88db055e239425689b10a5e1f8c522840703722c3a00ec1e5001e003433588e90bae0034335819111c623a41488537163638a2000c0110002011401685f10c0e00740c880490d821afc3578149003d00b60228001001e18e44d480430d8200fc16c802d035a357c19f8052805b00f40c8803f0d5e29ac13082d900021b040228015044a26a400686bf038a00440d9858b000e050c0ca80bd16560ec40e6868d1882029401687e30efe1c6424482330a16090a016c041001e0034016850b15ca23540648930807b00fc357826105b200043608045002a08944d4800d0d7e0714008800f0cd615ec597830f0e261a343448c410b3e02941d8803d008200b42858ae502010106493897715f6244a01ec7e30fca1dfc244803d0a1600b201ec927115e24e446582cb007a018a01fc0010d82011400a82251352010c008800f0c720104357804f0af6038402982b5007e0fbc33f8d2e80a706b4622403f8af61afc007803f056a249c4578977122624e446588fd07de09342f589af13ba1f8c0cc829a809f00044d480450d821abc02180110d7e06440d1801e808b0004008800f0c7218146c18abb09ae1afc15782e5009e0b6417486af008a012c02983c707ca0f84691805500be02f4251855902d2058c0308653027e2bfc0b7812105061de407a85a680c318140708d2f057e1a343458689192a054202fc203001e18e400681870d3a1f8c3f387e90e862aa43d186e90136072c45081dd120223cc12885ac80ab080c00786390cb208940d38b7b0b460a340c383b1014a1a7406c87e31552275c2d9405380be08d425084a700e2306a025c4d70c0a2ae41f48bed08ae08d2022cabb05b2135c6c18605032219fc2bd80e70c310106174801d000200541128041032219fc15a83ef00c10106000801d002a089400686bf038a004433c86af05d20abc007801f0af60ad41f78d2107e234bc69189dd0d120a0c2cf80e30762156451680bd007e249c45789391196057401e80630e8900fe101800f001a19ac016850b020214a434d8ac1046e1fa201dc56700672b743ce40318d361c1c278402d922225b44928937119217ac17c401f801e18e400680b70062272c00f850b0059) (ReplayFast.packedGroup 6 0x1ad43df898b120a14a46bf40138c7224bc367824d02222b5c4824011801a198c335800111da2e0c008891b0026005c0d785931682057a00bc00f0c720034331866b000223b45c186b3002615ec3178cb30afa15fc32c801112361b1c4978263065e1a044c58153051a1de46fb80af0126057c0b688b70ec614542ba856d003e25ac251869d12be0dec3f1853715ea101c4828b7713820db2009c001001a198c33588ed1706004448d86c7125e098c197800f0d6620bc44a801302be14545a0896b042e06bc07085a5051a0a1c157801711a6093400e87e90dd210c400f838f02760c7a00fc263065e0a341a281b10ec6024c399401d801a198c335800111da004448d832f04c62e0c009815f168206bc143851512d6147c36386b313161a7440681b112be0b5c6538cbc8027000400686630cd623b45c180111236098c19786810c3a187c009859d051a18c4162401380022e0c3bc8137001a198c33588ed0022246c348861f0c3a1b1c4978263065e1a0400786b3131620bc44a8223068a1a7436582c50fd225ac53a86310dd210c42d18289035a0abc469824d071e086c18f4011801a198c00086b3131600443f1802c80230044007800d0cc6000433588ed17061acc4c58013003a167c2d285c9008a06b4017401d80020034331866b11da2e0c359898b0ef204dc00e81ad11a60104007800d0cc60004359898b0aba20bc44a869d0fca2c2c107801f000200343318026803b00045c180130022003c00686630cd623b4359898b0b461724022801d15fa00be469869d0fca2c2c5438026803b00343318001008a1acc04f896b00022e0c3bc800d0cc61acc4c5801d0d39004e00686630cd600044768b831966004c30e87790b2600140a94013801a198c000866b11da2e0c359898b0d8e24bc1a6800f196602242bd89830afa15fc32d86591552101c3a1801105f620bc44a80190f5e05641e3803d0a2a2d044b581af067e004c146828709060e842ba80af1be622dc4af81830a720f6416a802f11a500f60068663000219ac4768b830d66262c32986c7125e0d34007857b1306004400c87af15f61f8410787e90dd21c7c659865b0cb2218c417889508de1a5c21c831305fe044c1098211007a169c04f896b0232045c44286f307aa1bfa01ec313035a0a1446980a3049a21e406b838f059622da00cc5c90bae169c0d688d28023003c0068663000219ac4768b830d66262c431882f112a00445a080450032194c2bd8cb30b2211bc34b898301121a7421c83bd06261f8c3f0894115521c7c2ea8c2302b20bfc10783cb079e062c118841e803300040068663003225ac33588ed170600f40d688d30d8e24bc007800d0cc60004359898b15f61f8410787e516161c7c126834d086210cc21a855d10c620bc44a8213110a18fc32082ff0bd60c64026403d80020034331801912d600fc218843500222d04007866b11da2e0c359898b10c620bc44a85a10b9200f4022869d0fc21f9438f8b0b041e084c44282ff06261a5c36386570c7e24bc126831911a61bcc5458d50808b1acc4c58041869a009a01ec001001a198c359803d1315007600e87e0807f0004006866317061acc4c587790b3a00f600e87e1005b2bec013c6c7125d007609b8001001a198c2188433086a19ac47686b31316218c41788950e96083c379821304221b4444286ff0a7a13c4243808f017e032c45b89050166363a00cc00100222d04007800d0cc62e0c359898b0aba20bc44a86c7071a24bc57d87e30fca1d0c585820f00321de4349859d026e0074469801f849a2a1c32085eb08761134026401d801a198c000867f1c46257c5c186c7125e19ac47686b31316003c31c8d5f120a01943f884fd116e04ac5284019801e003433180010cd623b45c186b313161b1c4978afb0fd21ba43f0871f0fc61cbc1a6838d0cfe00445a0855d10c622542378697184e16841de831311a606644a0806d1c460bfc12685eb0e7a257c1088393079a01ca008c3b1001a198c335800111da2e0c30f801301c20044004896a80270034331866b000223b419f8b83035e187c02d86b31316194c32c865b0afe15f465986c708de0a346fb80af125e14242ba856d014a2bec25187e306f6331a008c00d0cc619ac00088ed067e2e0c0d7861f00ae016c00780e100221a5c3638657125e006412688d30c12354400983be803300040068663001e19ac4768b830d66262c19f861f00221b1c4978afb08621fa437487e516161f8c3a181af0d2e195c14382af069a0a3407085c900ae016c10b855d105e2254321839502761bd43928777003202d400983bf07f610cc2364019855e0034331866b000223b407782d702fe034448240178c120b9c64540118a120034331866b000223b45c180e1067e06bc30f805b07621acc4c586c7125e15d42b6834d15f61f8c3f0877f0e861d2c218801111a6005c2f9841110f20984399828d024e345c052837b0911005e00686630002234c284866b11da0cfc5c181af00b6085c431882f112a0efc009839f074e0e9439984a1120a257c6708537110a13c2008c5c900f618243fb83bf08f20e9425040018002003433386c11252006449d8a8d0022245400786af12fe0a8c57d87e90dd21afc4b7801d060a22c408784c5119a0ba45ad816b1aa6005a00ec001001a199c3578a8d0022))) (q (q (ReplayFast.packedGroup 6 0x25ac4ba865d04ca002c00c8afd0bea04a41dc81e1003e13ac055852512bd006600686630cd6000447680030682054c132800b0cba003c5c18cb3000e004c48d8023116e24140088639130600842d1801907720e9435383a909d61282010c0011706003433185c90c1200844a0402385ce191a010c00d0cc60044000800f0c7204bc0e9892f12ea218c41788950572077c3cf87431552008441b4019800200343318b830cd623b4001834102a632cc00380130032260c007867d120a24bc48d834700ae04dc0088639025e074c4b589750b460ec400f85230a4e149429586ad12be008c6748027116e009415c83c701aa104c10281b90b662724581402782620eb40c98c88804b24144ba8863105e225445b818d18f605f415c828d014a122436d878308d216ea00fc00d0cc60044000800f0c722e0c33588ed025e074c4b5892f12ea218c41788950e1a1e6c5588941025622dc0c6817d004900662fa81290b7d004e00686630002246c4828011001e18e409781d312d624bc4ba8863105e22544c58caf0a522c82003c001001a198c482892f11a60adc33588ed00060d040a98011001e18e409781d312d625d400389410bd611ac05c801f0f761f044af874315521e8c5598ab10072260c29188b701661214146891b0cba099441b8d211671001e000800d0cc6234c5c1866b11da000c1a0815319662414003895f00320bdc5cc819b0026002a012c001001a198c0088975003b218c4178895007500661a084d901660a3432e8d2300270f841dc83ae800f00040068663170619ac47680030682054c659892f0022003c4ba8863105e2254256852515aa22dc0598485051a246c132800b0772168c2e4870d0f6e2a1a001c001001a198c008897510c620bc44a866b11da2e0c0078199035a06bc46980131236006401a896b03a600744af89910a4a001c2d4857b004a241435a892f15aa0d1c15b801f128217cc0c28137004e26d44018b03052a12340dd80cf0005009e15b8347049a1e6c396875714e212f4231846900fa1bbc4d5802b037e079a012c0190d6a0034331866b000223b41308b83000e15ec0088975003200d44b5801d12be14944c881d30026246c0d688d3035e003c497824d003e25042f98185068202ec45b817d0ace1e743d3874b0dd213c442182fd1825007e62387bd0171001e000800d0cc600444ba8019006a25ac00e895f0a4a264433e866b11da2e0c0d688d3001e260c00f85d715da09844a08007004a1de42c985990b3a02ec595804709d2114a003c00d0cc6000400e895f130600444ba8019006a25ac292866b11da2e0c0d688d3001e175c4c88aeb07ae0f6400f826103a6004c48d81a710c620bc44a833904fe24bc00380bd00521e1c3c584070e96271c3cf84f1181a16bc25e811b0daa0702012c001001a198c008801d1322257c33588ed170606b4469800f1306175c4ba8019006a25ac2928aed12822bac1eb83d9078e007c13081d30cfa069c0cc882f112a1a5c35a892f049a009429080bb116e05f416585670f3e1cbc20381e9091e14e4537402584c211142208c0f05ae0a2400380fd01fe109a00ec001003219f401a801317060034331866b11da069c0d6800f0c72089400e801f04c22cac65985930b16039413f82830d2e028c0a281350aae059a00fc00d0cc6000433588ed170606b4469800f1306175c00c80131236241455987b30e9221e435a892e803b00045c1800d0cc619ac47681a7044a006433e81ad02062cbc133800b1a422d142cd817a8033000400686630022262c009891b10c620bc44a80190cfe27a44b581d3164500660078001001a198c4c580130cd623b45c181af0c7200741c28019002e1974130896b00ca009200ec0010022003c31c86ce8033000400686630022004c33588ed170606bc1c28339002e25ac4dd86970b2600643898d5a80330004008800d0cc619ac4768b83035e0ce40098385002e25ac4dd86970c3a2cf40c688b70ef204dc00789751236218c41788950d361f8c3f087e7080e1c7c3d1820f042200642888bc90dba1d44190801d06b61f5c17f85410226257c23b8504803b0004008818d1706164c006866308a212345b0895e8033159c0bb8564802f00040068663002225d448d8863105e22543358529006d004e0008b83001a198c33588ed035e004400786390d020cbc13180130c3a0b143188289002e1b3c1cd8222802f000400686631706004c2c9866b11da098c34081ad11a6066400786b5125e093400b84171656260c48285d70221005e000800d0cc619ac4768b830d6a24bc0d781a700260074340832f058a1de4092800b0022187436581d312d6044c2cc81ad11a625d400782250756257c4348525130613c43558b0b0f29004e00686630cd600044768b83035e0044007863902be26ec00b86cf0032051400e801301422fac5cd8d28802700040068663033219ac4768b83035a06bc3408263001e00440098017125e18e436788d3049a00640af814500ba11142cf85c9082e2cac4c181111209007635485488033000400686630cd602144764017801a198c0008b830cd623b40d7832f0d021ad44c582c500020034331801112ea19ac476815f137625ac2948509022600c2009c1af02be26ec4b5832f0d0206b4469819912ea15ec659859513060b1400c80930026) (ReplayFast.packedGroup 5 0x4bc0e9892f000625d4431882f1abe0a3414388d3014a0abc16b824d116e0634692817d003a246c00f8ced072e05541a5831706322e7436d856b07621e8400d8b0b130619142e489fa803f00343318001001e18e45c1866b11da0044003800304c20a3414382d71a4a007448d818d116e029409781d3125e25d43ad875f0efe1e8c24481df0762250400d8bcb1305007651986ce803700045c18003001a198c33588ed00361de40a98cb30b46172409b892f002225d40038261050e0b5c45b817d031a003c6af88d3049a0abc31c812f03a625ac431882f0d56004c36b87bb0f8214ac18b8aa90f4620846ba401b800200343318b83000619ac476800704c20a3414382d71a4a357c008800f0c7204bc4b589750b4a169c32c857b0afe15f430a8df7010a246c00985230a4a145c4af4013801e00040068663125e00444ba88b702fa063431c812f03a600744b54007801e18e40008b83001a198c33588ed002204bc0018905000e1de40098019051a0a1c00d85a50b4e15ec6598983012602bc04288b705ee008448d401b952a03d200cc7790cb6195c2d2819f0d2d004e0008b83000e1de4001800d0cc619ac47680050032004c32d826504ce04f42d2401980020034331866b11da00145c180070ef200440078639025e074c00189750ca619f44f485a513162b041de8940802700343318001120a006400686630002004c4af8905125e19ac476832f12360d1c00284390626003c5c18011000618e409781d3000e1de44ba85a50b42197c1d883bd0b9208944a0801f116e006c46982b7108e1d6c0cb87430fd5006e00680010cc600444ba84c1001e11ac31c866b11da04bc0e9892f0006079466880a509121e0400d8b0b0496191200fc17d05720b7a00cc001001a198c497866b11da0cbc48d8347062600440078639170604bc0e9800312ea15ec65989830ed2234c00c88b702fa0ae4010839116f61d7c4a087a303bd00660578cd0802700040068663120a24bc33588ed065e246c00283131706001c3bc800f0c720044097800309161e14009857b1966260c057876919a2234a009c00117060034331800f0c720044097800303a625d44b585251236218c41788950b4a0ef44a080331561001e000800d0cc619ac47680030682001c340848502820b12003c00d0cc6003c0008b830cd623b4001834102a632cc00380130cfa246c4978905004622dc15c8011031a18e409781d312ea006432f828d014a029c4af8225003e260c01085a3076212243bd8197136a1faa00fc5f50252347200cc00d0cc6003c0008b830cd623b4001834102a632cc00380131236008c31c8011025e)) (q (ReplayFast.packedGroup 4 0x1c0028385001a198c335800111da2e0c4c5801712d6361c004809f0af631b2003c001001a198c33588ed000a0ce4001801112ea2e0c0078639000e002c2d085a70ca6196432d8cb3077a03d45fa809309620194283400b801a198c0078001170619ac476801112ea000c0028007067218743bc861f0962054c65985a30772002c1328c8d17ea053c59e8d251052004e0078001001a198c00286b513160e1431c801712d6019427f40078672250400a846b002618743bc81531966002c2d183a50962001c00d88d2800f0ce40118043000d006e48281e50bd6006c4c18acb1b61006e15585be802716842d386530afa289c34b400786720b846af8287018e196c03585a0800b000c000800d0cc600444ba866b11da2e0c0078639125e04bc4b581d3000e006c189833f068200143bc801f116e007446982d50026169c02983bd0085004e000800d0cc62e0c33588ed000e09840078011000618e409781d300360d043bc832f000a007c4ba892f12d60c4c45b801d11a60b540cd8dc303aa327448d85c90c12004c4a084eb0a46128c124401f84c2363c0578cb30b4a16841de83bb1aba002a00ec24d098a05f4421875f0f46077c2b389410a4614941de895f0b4a169c32c83671965006e00686630cd60004476800704c2004400786391706) (q (ReplayFast.packedGroup 3 0x44768003000a0ce400382611b01001e0038001001a198c33588ed000a0ce41c280031706002430e800b0b4a196c2bd8cb3051a055c04986b512d6021400b898a801700045c180090c3a0164003800d0cc619ac47680050672000c0088975001e0e341de81d3003203d44a086b513d21dc2004c00d0cc6000433588ed0016098c13386570cba00145c1800f0c7200243bc801b0d6a004c4c5801512d60194091889a80371a440044015800a0e1400b400b80020034331866b11da001419c800317ea0a1c1718d251052001400686630cd60004476800317ea0ce414382e31a4a2e0c0048779029e004a004c0050d6a) (ReplayFast.packedGroup 0 0x6866b0cc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1095578 : (runProg 6 (evenMask 217) (s1095578,get4 s1095578 0) p1095578).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1809 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h53 h54 h55 h58 h106 h123 h126 h128 h181
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u181 := negOk (f:=f) (i:=181) (fun eq => h181 ((endpointIff z 52 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u37 := (R (R (R (R (R u53 (R Z2721 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u21 := (R (R (R (R (R u53 (R Z2722 u49 49) 53) u54 54) u55 55) u61 61) u181 181)
  have u85 := (R u21 Z1004 21)
  have u101 := (R u37 Z1852 37)
  have good : Claims4 f s1095578 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3908,(R u1 Z5 1),(R u1 Z5 1)⟩,Z996,Z1809,Z2685⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3995,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1307,(R Z2112 u106 106),(R u126 (R u121 Z3138 121) 126)⟩,⟨⟨Z561,Z4071,Z561,Z561⟩,Z1455,Z2325,Z3384⟩,⟨⟨Z777,Z4154,Z777,Z777⟩,Z1585,(R u121 Z2528 121),Z3712⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3924,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u70 Z1095 70),Z1840,(R Z2802 u117 117)⟩,⟨⟨(R u65 Z412 65),Z4017,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1356,(R Z2217 u123 123),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩,⟨⟨Z607,(R Z4091 u106 106),Z607,Z607⟩,(R Z1507 u62 62),(R Z2377 u106 106),Z3445⟩,⟨Z875,(R u1 Z1644 1),(R Z2589 u122 122),Z3761⟩⟩,⟨⟨⟨Z163,Z3947,Z163,Z163⟩,Z1163,(R u70 Z1946 70),(R (R (R Z2883 u54 54) u55 55) u64 64)⟩,⟨⟨Z477,Z4035,Z477,Z477⟩,Z1386,Z2234,(R u128 (R u126 Z3303 126) 128)⟩,⟨⟨(R u70 Z664 70),Z4110,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u126 Z1526 126),Z2401,Z3574⟩,⟨Z905,(R Z1743 u106 106),(R Z2642 u123 123),Z3831⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3972,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u121 Z1246 121),Z2011,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z512,Z4053,Z512,Z512⟩,Z1412,Z2268,Z3331⟩,⟨⟨(R u71 Z720 71),Z4131,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1561,Z2450,Z3619⟩,⟨Z948,Z1774,Z2659,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3912,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1002,Z1823,Z2689⟩,⟨⟨Z368,Z4000,Z368,Z368⟩,(R Z1318 u122 122),(R Z2139 u41 41),(R u128 (R u126 Z3186 126) 128)⟩,⟨⟨Z574,Z4077,Z574,Z574⟩,(R Z1476 u85 85),Z2329,Z3390⟩,⟨⟨(R u1 Z795 1),Z4164,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1595,(R (R Z2564 u49 49) u54 54),Z3719⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3928,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1102 70),Z1848,Z2840⟩,⟨⟨Z434,(R Z4021 u106 106),Z434,Z434⟩,(R Z1372 u123 123),(R Z2222 u123 123),(R u128 Z3246 128)⟩,⟨⟨Z616,Z4095,Z616,Z616⟩,(R u126 Z1511 126),Z2385,Z3491⟩,⟨Z882,(R u65 Z1676 65),Z2594,Z3776⟩⟩,⟨⟨⟨Z189,Z3954,Z189,Z189⟩,Z1176,(R Z1952 u101 101),(R u128 Z2893 128)⟩,⟨⟨Z484,Z4039,Z484,Z484⟩,Z1390,Z2238,(R u128 Z3307 128)⟩,⟨⟨(R u70 Z673 70),(R Z4115 u106 106),(R u70 Z673 70),(R u70 Z673 70)⟩,Z1536,Z2414,Z3579⟩,⟨Z919,Z1748,Z2647,Z3858⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3978,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u121 Z1255 121),Z2025,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z521,Z4057,Z521,Z521⟩,Z1416,(R Z2272 u106 106),Z3339⟩,⟨⟨(R u71 Z727 71),Z4136,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1567,(R Z2460 u64 64),Z3651⟩,⟨Z973,Z1780,Z2665,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3916,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u53 (R u21 Z1019 21) 53),Z1828,Z2695⟩,⟨⟨(R u65 Z396 65),Z4004,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1322,(R (R Z2194 u41 41) u59 59),(R u128 (R u126 Z3198 126) 128)⟩,⟨⟨Z579,Z4081,Z579,Z579⟩,(R Z1480 u85 85),Z2340,Z3424⟩,⟨(R u65 Z828 65),(R Z1610 u64 64),Z2573,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3934,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u21 (R u7 Z1122 7) 21),(R u53 (R u37 Z1860 37) 53),(R Z2854 u117 117)⟩,⟨⟨Z453,Z4025,Z453,Z453⟩,Z1376,Z2226,(R u128 (R u126 Z3292 126) 128)⟩,⟨⟨(R Z627 u69 69),Z4101,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u126 Z1516 126),Z2389,Z3512⟩,⟨Z892,Z1693,(R (R Z2618 u49 49) u59 59),Z3791⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3959,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1190,(R u37 (R u7 Z1971 7) 37),Z2908⟩,⟨⟨Z493,Z4044,Z493,Z493⟩,Z1395,Z2242,Z3317⟩,⟨⟨Z682,(R Z4120 u106 106),Z682,Z682⟩,Z1540,Z2422,Z3602⟩,⟨Z929,Z1754,Z2651,Z3862⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3984,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1261 121),Z2054,(R u58 Z3066 58)⟩,⟨⟨Z528,Z4063,Z528,Z528⟩,Z1421,(R (R Z2299 u41 41) u61 61),Z3353⟩,⟨⟨Z735,Z4141,Z735,Z735⟩,Z1575,(R u128 Z2469 128),Z3658⟩,⟨Z980,Z1789,Z2675,Z3900⟩⟩⟩,⟨⟨⟨⟨Z35,Z3920,Z35,Z35⟩,(R u21 (R u6 Z1060 6) 21),Z1835,Z2792⟩,⟨⟨(R u65 Z405 65),Z4013,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1347 u59 59),Z2201,Z3211⟩,⟨⟨Z596,Z4086,Z596,Z596⟩,Z1484,(R u126 Z2363 126),Z3434⟩,⟨Z845,(R u128 Z1617 128),Z2580,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3941,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1153 71),Z1905,Z2859⟩,⟨⟨(R Z472 u106 106),Z4031,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1381,Z2230,(R u128 Z3296 128)⟩,⟨⟨(R u6 Z635 6),Z4105,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u126 Z1520 126),Z2395,Z3525⟩,⟨Z898,Z1722,Z2627,Z3827⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3965,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1202,(R u71 Z2002 71),(R u121 Z2942 121)⟩,⟨⟨Z504,Z4049,Z504,Z504⟩,Z1405,Z2258,Z3321⟩,⟨⟨(R u7 Z694 7),Z4125,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1547,Z2432,Z3615⟩,⟨Z937,Z1763,Z2655,Z3868⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3991,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1298,(R u121 Z2104 121),(R u128 Z3097 128)⟩,⟨⟨Z552,Z4067,Z552,Z552⟩,Z1427,Z2309,Z3376⟩,⟨⟨Z749,Z4147,Z749,Z749⟩,Z1581,(R u128 Z2480 128),Z3696⟩,⟨Z986,Z1798,Z2681,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3909,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z999,Z1817,Z2686⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3996,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1309,(R u58 Z2131 58),(R u121 Z3143 121)⟩,⟨⟨Z562,Z4073,Z562,Z562⟩,Z1457,(R Z2326 u101 101),Z3385⟩,⟨⟨Z784,Z4155,Z784,Z784⟩,Z1586,(R u121 Z2529 121),Z3715⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3925,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1097 70),Z1841,Z2837⟩,⟨⟨Z417,Z4018,Z417,Z417⟩,Z1360,(R Z2219 u123 123),(R (R (R Z3236 u55 55) u59 59) u64 64)⟩,⟨⟨Z610,Z4092,Z610,Z610⟩,Z1508,Z2382,Z3446⟩,⟨Z876,(R u37 (R u1 Z1653 1) 37),(R Z2591 u122 122),Z3762⟩⟩,⟨⟨⟨Z164,Z3948,Z164,Z164⟩,Z1168,(R u70 Z1947 70),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z478,Z4036,Z478,Z478⟩,Z1387,Z2235,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u70 Z667 70),Z4112,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1528,Z2409,Z3575⟩,⟨Z907,(R Z1744 u106 106),(R Z2644 u123 123),Z3832⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3973,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u121 Z1249 121),Z2019,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z513,Z4054,Z513,Z513⟩,Z1413,Z2269,Z3333⟩,⟨⟨(R u71 Z721 71),Z4132,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1562,Z2453,Z3620⟩,⟨Z950,Z1775,Z2660,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1003,Z1824,Z2690⟩,⟨⟨(R u1 Z370 1),Z4001,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1319 u122 122),Z2170,(R u128 (R u126 Z3187 126) 128)⟩,⟨⟨Z575,Z4078,Z575,Z575⟩,Z1477,Z2330,Z3403⟩,⟨⟨(R u21 (R u1 Z804 1) 21),Z4166,(R u21 (R u1 Z804 1) 21),(R u21 (R u1 Z804 1) 21)⟩,Z1599,Z2568,Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3931,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1103 70),Z1849,Z2849⟩,⟨⟨Z437,Z4022,Z437,Z437⟩,(R Z1373 u123 123),Z2223,(R u128 Z3247 128)⟩,⟨⟨Z619,Z4096,Z619,Z619⟩,Z1512,Z2386,Z3501⟩,⟨Z884,(R u65 Z1681 65),Z2604,Z3784⟩⟩,⟨⟨⟨Z190,Z3956,Z190,Z190⟩,Z1178,Z1958,(R u128 Z2896 128)⟩,⟨⟨Z486,Z4040,Z486,Z486⟩,Z1392,Z2239,(R u128 Z3308 128)⟩,⟨⟨(R u70 Z676 70),(R Z4116 u106 106),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1537,Z2419,Z3591⟩,⟨Z925,Z1749,Z2648,Z3859⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3980,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u121 Z1257 121),Z2028,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z522,Z4059,Z522,Z522⟩,Z1417,(R Z2275 u106 106),Z3341⟩,⟨⟨(R u71 Z729 71),Z4137,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1571,(R Z2461 u64 64),Z3652⟩,⟨Z975,Z1783,Z2666,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3917 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u53 (R u21 Z1022 21) 53),Z1829,Z2696⟩,⟨⟨(R u65 Z399 65),Z4008,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1344 u25 25) u59 59),(R Z2195 u59 59),(R u128 (R u126 Z3199 126) 128)⟩,⟨⟨Z580,Z4082,Z580,Z580⟩,Z1481,Z2342,Z3425⟩,⟨(R u65 Z832 65),(R Z1611 u64 64),Z2574,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3937,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1142 71),(R u53 (R u37 Z1866 37) 53),(R Z2855 u117 117)⟩,⟨⟨Z459,Z4026,Z459,Z459⟩,Z1378,Z2227,(R u128 (R u126 Z3293 126) 128)⟩,⟨⟨(R Z628 u69 69),(R Z4102 u106 106),(R Z628 u69 69),(R Z628 u69 69)⟩,(R u126 Z1517 126),Z2390,Z3514⟩,⟨Z894,Z1695,(R (R (R Z2620 u49 49) u55 55) u59 59),Z3792⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3960,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1191,(R u71 Z1991 71),(R u121 Z2939 121)⟩,⟨⟨Z495,Z4045,Z495,Z495⟩,Z1402,Z2243,Z3318⟩,⟨⟨Z686,(R Z4122 u106 106),Z686,Z686⟩,Z1541,Z2424,Z3603⟩,⟨Z931,Z1757,Z2652,Z3863⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3986,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1263,Z2061,(R (R Z3077 u59 59) u64 64)⟩,⟨⟨Z533,Z4064,Z533,Z533⟩,Z1422,Z2303,Z3372⟩,⟨⟨Z739,Z4143,Z739,Z739⟩,Z1576,(R u128 Z2471 128),Z3665⟩,⟨Z981,Z1794,Z2676,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3921,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u21 (R u6 Z1065 6) 21),Z1836,(R u126 Z2793 126)⟩,⟨⟨(R u65 Z408 65),Z4014,(R u65 Z408 65),(R u65 Z408 65)⟩,(R (R Z1348 u25 25) u59 59),Z2203,(R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64)⟩,⟨⟨Z599,Z4087,Z599,Z599⟩,Z1492,(R u126 Z2365 126),Z3436⟩,⟨Z860,(R u128 Z1620 128),Z2583,Z3758⟩⟩,⟨⟨⟨Z141,Z3942,Z141,Z141⟩,(R u71 Z1155 71),(R u37 (R u6 Z1909 6) 37),Z2878⟩,⟨⟨(R Z473 u106 106),Z4032,(R Z473 u106 106),(R Z473 u106 106)⟩,Z1382,Z2231,(R u128 Z3297 128)⟩,⟨⟨(R u6 Z647 6),Z4106,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u126 Z1522 126),Z2396,Z3546⟩,⟨Z900,Z1725,Z2630,Z3828⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3966,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1213,(R u71 Z2003 71),(R u121 Z2943 121)⟩,⟨⟨Z506,Z4050,Z506,Z506⟩,Z1409,Z2259,Z3322⟩,⟨⟨(R u7 Z697 7),Z4126,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1549,Z2433,Z3616⟩,⟨Z939,Z1768,Z2656,Z3875⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3992,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1300,(R u121 Z2106 121),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z553,Z4068,Z553,Z553⟩,Z1428,Z2315,Z3378⟩,⟨⟨Z755,Z4149,Z755,Z755⟩,Z1582,(R u121 Z2516 121),Z3707⟩,⟨Z987,Z1799,Z2682,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3910,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1000,Z1820,Z2687⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3998,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1312,Z2135,(R u121 Z3144 121)⟩,⟨⟨Z563,Z4074,Z563,Z563⟩,Z1460,(R Z2327 u101 101),Z3386⟩,⟨⟨Z789,Z4157,Z789,Z789⟩,Z1587,(R Z2537 u117 117),Z3716⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3926,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1099 70),Z1846,Z2838⟩,⟨⟨Z421,Z4019,Z421,Z421⟩,(R Z1370 u123 123),(R Z2220 u123 123),(R (R (R Z3237 u55 55) u59 59) u61 61)⟩,⟨⟨Z612,Z4093,Z612,Z612⟩,Z1509,Z2383,Z3470⟩,⟨Z878,(R u65 Z1670 65),(R Z2592 u122 122),Z3763⟩⟩,⟨⟨⟨Z187,Z3950,Z187,Z187⟩,Z1172,(R u70 Z1949 70),(R (R Z2885 u54 54) u64 64)⟩,⟨⟨Z480,(R Z4037 u106 106),Z480,Z480⟩,Z1388,Z2236,(R u128 (R u126 Z3305 126) 128)⟩,⟨⟨(R u70 Z668 70),(R Z4113 u106 106),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1534,Z2410,Z3577⟩,⟨Z913,(R Z1745 u106 106),(R Z2645 u123 123),Z3849⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3974,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u121 Z1251 121),Z2022,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z516,Z4055,Z516,Z516⟩,Z1414,(R Z2270 u106 106),Z3335⟩,⟨⟨(R u71 Z723 71),Z4133,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1563,(R Z2456 u64 64),Z3644⟩,⟨Z951,Z1777,Z2663,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3914,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1009 21),Z1825,Z2692⟩,⟨⟨(R u1 Z379 1),Z4002,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1320 u122 122),(R (R Z2191 u41 41) u59 59),(R u128 (R u126 Z3188 126) 128)⟩,⟨⟨Z577,(R Z4079 u106 106),Z577,Z577⟩,(R Z1478 u85 85),Z2331,Z3405⟩,⟨(R u65 Z821 65),Z1604,Z2570,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3932,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1105 u85 85),Z1850,Z2850⟩,⟨⟨Z442,Z4023,Z442,Z442⟩,(R Z1374 u123 123),Z2224,(R Z3263 u123 123)⟩,⟨⟨Z622,Z4098,Z622,Z622⟩,Z1513,Z2387,Z3508⟩,⟨Z886,(R u65 Z1682 65),(R (R (R Z2615 u49 49) u55 55) u59 59),Z3787⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3957 u106 106),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1181,(R u37 (R u7 Z1962 7) 37),(R u128 Z2902 128)⟩,⟨⟨Z487,Z4041,Z487,Z487⟩,Z1393,Z2240,(R u128 Z3309 128)⟩,⟨⟨(R u70 Z677 70),(R Z4117 u106 106),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1538,Z2420,Z3593⟩,⟨Z926,Z1751,Z2649,Z3860⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3982,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u121 Z1258 121),Z2033,(R (R u58 Z2972 58) u62 62)⟩,⟨⟨Z526,Z4060,Z526,Z526⟩,Z1418,Z2276,Z3351⟩,⟨⟨(R u71 Z730 71),Z4139,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1572,(R u128 Z2464 128),Z3654⟩,⟨Z976,Z1784,Z2667,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3918 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u21 (R Z1025 u5 5) 21),Z1833,Z2698⟩,⟨⟨(R u65 Z402 65),Z4009,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2196 u41 41) u59 59),(R u128 (R u126 Z3200 126) 128)⟩,⟨⟨Z583,Z4083,Z583,Z583⟩,Z1482,(R u126 Z2358 126),Z3432⟩,⟨(R u65 Z834 65),(R Z1612 u64 64),Z2577,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3938,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1144 71),(R u53 (R u37 Z1869 37) 53),(R Z2856 u117 117)⟩,⟨⟨(R Z469 u106 106),Z4028,(R Z469 u106 106),(R Z469 u106 106)⟩,Z1379,Z2228,(R u128 (R u126 Z3294 126) 128)⟩,⟨⟨(R Z630 u69 69),Z4103,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1518,Z2392,Z3515⟩,⟨Z895,Z1704,Z2623,Z3823⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3962,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1194,(R u71 Z1993 71),(R u121 Z2940 121)⟩,⟨⟨Z500,Z4047,Z500,Z500⟩,Z1403,Z2255,Z3319⟩,⟨⟨(R u7 Z688 7),Z4123,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1543,Z2425,Z3613⟩,⟨Z933,Z1758,Z2653,Z3864⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3987,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1269,Z2063,(R u128 Z3095 128)⟩,⟨⟨Z550,Z4065,Z550,Z550⟩,Z1423,Z2305,Z3373⟩,⟨⟨Z745,Z4144,Z745,Z745⟩,Z1578,(R u128 Z2473 128),Z3670⟩,⟨Z984,Z1795,Z2677,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3922,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1069 6),Z1837,(R u126 Z2796 126)⟩,⟨⟨(R u65 Z409 65),Z4015,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1353,Z2205,(R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64)⟩,⟨⟨(R Z601 u5 5),Z4089,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1493,(R u126 Z2369 126),Z3437⟩,⟨Z870,(R u128 Z1622 128),Z2586,Z3759⟩⟩,⟨⟨⟨Z161,Z3944,Z161,Z161⟩,(R u71 Z1156 71),(R u6 Z1920 6),(R (R (R Z2880 u54 54) u55 55) u64 64)⟩,⟨⟨Z474,Z4033,Z474,Z474⟩,Z1384,Z2232,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨(R u6 Z648 6),Z4107,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u126 Z1523 126),Z2398,Z3563⟩,⟨Z902,Z1731,Z2639,Z3829⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3967,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1214,(R u71 Z2004 71),(R u121 Z2944 121)⟩,⟨⟨Z507,Z4051,Z507,Z507⟩,Z1410,Z2266,Z3327⟩,⟨⟨(R u7 Z703 7),Z4128,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1550,Z2435,Z3617⟩,⟨Z945,Z1769,Z2657,Z3880⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3993 u106 106),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1303,(R u121 Z2107 121),(R u126 (R u121 Z3132 121) 126)⟩,⟨⟨Z555,Z4069,Z555,Z555⟩,Z1431,(R Z2323 u101 101),Z3380⟩,⟨⟨Z758,Z4150,Z758,Z758⟩,Z1583,(R u121 Z2522 121),Z3708⟩,⟨Z993,Z1803,Z2683,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3911,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1001,Z1821,Z2688⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3999,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1317 u122 122),(R u58 Z2136 58),(R u121 Z3150 121)⟩,⟨⟨Z568,Z4076,Z568,Z568⟩,Z1466,(R Z2328 u101 101),Z3388⟩,⟨⟨Z790,Z4162,Z790,Z790⟩,Z1589,Z2541,Z3718⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3927,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1100 70),Z1847,Z2839⟩,⟨⟨Z425,Z4020,Z425,Z425⟩,(R Z1371 u123 123),(R Z2221 u123 123),(R u128 Z3245 128)⟩,⟨⟨Z613,Z4094,Z613,Z613⟩,Z1510,Z2384,Z3472⟩,⟨Z880,(R u65 Z1675 65),(R Z2593 u122 122),Z3764⟩⟩,⟨⟨⟨Z188,Z3952,Z188,Z188⟩,Z1174,(R u70 Z1950 70),(R u128 Z2890 128)⟩,⟨⟨Z481,Z4038,Z481,Z481⟩,Z1389,Z2237,(R u128 (R u126 Z3306 126) 128)⟩,⟨⟨(R u70 Z670 70),(R Z4114 u106 106),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1535,Z2412,Z3578⟩,⟨Z916,Z1746,(R Z2646 u123 123),Z3854⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3977,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u121 Z1252 121),Z2023,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z519,Z4056,Z519,Z519⟩,Z1415,(R Z2271 u106 106),Z3337⟩,⟨⟨(R u71 Z726 71),Z4134,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1564,(R Z2458 u64 64),Z3645⟩,⟨Z972,Z1778,Z2664,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3915,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u53 (R u21 Z1013 21) 53),Z1827,Z2693⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z4003,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R Z1321 u122 122),(R (R Z2193 u41 41) u59 59),(R u126 Z3194 126)⟩,⟨⟨Z578,Z4080,Z578,Z578⟩,(R Z1479 u85 85),Z2333,Z3413⟩,⟨(R u65 Z826 65),(R Z1609 u64 64),Z2571,Z3724⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3933,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1110,Z1851,(R Z2853 u117 117)⟩,⟨⟨Z450,Z4024,Z450,Z450⟩,Z1375,Z2225,(R u128 (R u126 Z3291 126) 128)⟩,⟨⟨Z625,Z4099,Z625,Z625⟩,(R u126 Z1514 126),Z2388,Z3510⟩,⟨Z889,(R Z1687 u101 101),(R (R (R Z2616 u49 49) u55 55) u59 59),Z3789⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z3958 u106 106),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1184,(R u7 Z1965 7),(R u128 Z2903 128)⟩,⟨⟨Z490,Z4042,Z490,Z490⟩,Z1394,Z2241,(R u128 Z3315 128)⟩,⟨⟨(R u70 Z679 70),(R Z4119 u106 106),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1539,Z2421,Z3594⟩,⟨Z928,Z1752,Z2650,Z3861⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3983,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1260 121),Z2048,Z3052⟩,⟨⟨Z527,Z4062,Z527,Z527⟩,Z1420,(R u37 Z2285 37),Z3352⟩,⟨⟨(R u71 Z732 71),Z4140,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1573,(R u128 Z2467 128),Z3656⟩,⟨Z977,Z1786,Z2674,Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3919,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1057,Z1834,(R u126 Z2790 126)⟩,⟨⟨(R u65 Z403 65),Z4010,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R Z1346 u25 25) u59 59),Z2200,(R u126 (R Z3209 u122 122) 126)⟩,⟨⟨Z590,Z4084,Z590,Z590⟩,Z1483,Z2359,Z3433⟩,⟨(R Z840 u85 85),(R Z1613 u64 64),Z2579,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3940,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1146 71),(R u37 (R Z1874 u5 5) 37),(R Z2858 u117 117)⟩,⟨⟨(R Z471 u106 106),Z4029,(R Z471 u106 106),(R Z471 u106 106)⟩,Z1380,Z2229,(R u128 Z3295 128)⟩,⟨⟨Z633,Z4104,Z633,Z633⟩,Z1519,Z2394,Z3524⟩,⟨Z897,Z1707,Z2626,Z3826⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3964,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1200,(R u71 Z1994 71),(R u121 Z2941 121)⟩,⟨⟨Z503,Z4048,Z503,Z503⟩,Z1404,Z2257,Z3320⟩,⟨⟨(R u7 Z691 7),Z4124,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1544,Z2427,Z3614⟩,⟨Z935,Z1760,Z2654,Z3866⟩⟩,⟨⟨⟨Z315,Z3990,Z315,Z315⟩,(R Z1290 u25 25),(R u121 Z2102 121),(R u128 Z3096 128)⟩,⟨⟨Z551,(R Z4066 u106 106),Z551,Z551⟩,Z1426,Z2306,Z3375⟩,⟨⟨Z746,Z4146,Z746,Z746⟩,Z1579,(R u128 Z2475 128),Z3690⟩,⟨Z985,Z1796,Z2679,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3923,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1074 6),Z1839,(R u126 Z2797 126)⟩,⟨⟨(R u65 Z411 65),Z4016,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1354,Z2214,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z602 u5 5),Z4090,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1506 u62 62),(R u126 Z2371 126),Z3439⟩,⟨Z873,Z1640,(R Z2588 u122 122),Z3760⟩⟩,⟨⟨⟨Z162,Z3946,Z162,Z162⟩,(R Z1158 u85 85),(R u70 Z1944 70),(R (R (R Z2881 u54 54) u55 55) u64 64)⟩,⟨⟨Z475,Z4034,Z475,Z475⟩,Z1385,Z2233,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨(R u70 Z661 70),Z4109,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u126 Z1525 126),Z2399,Z3572⟩,⟨Z903,(R Z1741 u106 106),(R Z2641 u123 123),Z3830⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3968,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1215,(R Z2005 u101 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z510,(R Z4052 u106 106),Z510,Z510⟩,Z1411,Z2267,Z3328⟩,⟨⟨(R u71 Z714 71),Z4129,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1553,Z2446,Z3618⟩,⟨Z947,Z1773,Z2658,Z3881⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3994 u106 106),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1306,(R u121 Z2109 121),(R u126 (R u121 Z3137 121) 126)⟩,⟨⟨Z557,Z4070,Z557,Z557⟩,(R (R Z1451 u25 25) u61 61),(R Z2324 u101 101),Z3382⟩,⟨⟨Z761,Z4152,Z761,Z761⟩,Z1584,(R u121 Z2523 121),Z3710⟩,⟨Z995,Z1804,Z2684,Z3907⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1095578 ok1095578)
