import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3391851) (lf 286739) (lf 286739)) (lf 89464347826477860678582280) (lf 13893165251) (lf 15638241449)) (node (node (lf 401425) (lf 1523719) (lf 401425) (lf 401425)) (lf 1450033) (lf 13893198023) (lf 9445818464107210014928)) (node (node (lf 6789122479188201341064) (lf 126454038577176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279021593) (lf 136903762043033) (lf 9482770506747171569856)) (node (node (lf 7084274890716363292816) (lf 17047224384) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200686117039) (lf 12986944728738600517712) (lf 3211569))) (node (node (node (lf 172037) (lf 3539321) (lf 172037) (lf 172037)) (lf 1342097980676988962) (lf 15638143175) (lf 62129722662957)) (node (node (lf 46731190509587) (lf 16107044871) (lf 46731190509587) (lf 46731190509587)) (lf 132504104607917) (lf 16174948557) (lf 1135043460841767092)) (node (node (lf 6241361947) (lf 136350717116456) (lf 6241361947) (lf 6241361947)) (lf 9150449853405433594024) (lf 120960977551514) (lf 3383707)) (node (node (lf 55528088969251) (lf 16913186902) (lf 55528088969251) (lf 55528088969251)) (lf 11806208975238779568176) (lf 1876069) (lf 3440961))) (node (node (node (lf 1122313) (lf 1523717) (lf 1122313) (lf 1122313)) (lf 7315234853) (lf 120410282221763) (lf 7449927759)) (node (node (lf 30238650343447) (lf 12885426193) (lf 30238650343447) (lf 30238650343447)) (lf 846777897163456660) (lf 14295802005) (lf 17249050861)) (node (node (lf 1302559) (lf 12483739702) (lf 1302559) (lf 1302559)) (lf 1423172670715166748) (lf 139103322218653) (lf 3391763)) (node (node (lf 1368103) (lf 131956697071716) (lf 1368103) (lf 1368103)) (lf 9445602264933327044768) (lf 1612349146650951718) (lf 3342673))) (node (node (node (lf 385055) (lf 16107217008) (lf 385055) (lf 385055)) (lf 7449485359) (lf 14832771277) (lf 62129856716849)) (node (node (lf 7896026202252887867526) (lf 16643981329) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 31339772813337) (lf 66526426882133) (lf 140203706269886)) (node (node (lf 8191210140627843104918) (lf 15033909344) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7084401006900703232156) (lf 122610245099727) (lf 3195173)) (node (lf 127005338443943) (lf 11953940561512599404548) (lf 62129454243881) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 3408241) (lf 1204357) (lf 1204357)) (lf 101716705222823) (lf 15503843527) (lf 9150666052579048063144)) (node (node (lf 1450129) (lf 14227767303) (lf 1450129) (lf 1450129)) (lf 62126769446957) (lf 16040714439) (lf 9445818464106941382832)) (node (node (lf 7969822190145161576584) (lf 17046896664) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136901614297269) (lf 14564368537) (lf 3187075)) (node (node (lf 8265006124671490523280) (lf 125358553464916) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 140200551866551) (lf 12986944727638820388896) (lf 3473717))) (node (node (node (lf 1220741) (lf 3383707) (lf 1220741) (lf 1220741)) (lf 95669055742114) (lf 15637979273) (lf 139104396091597)) (node (node (lf 46732801155093) (lf 2064391) (lf 46732801155093) (lf 46732801155093)) (lf 8855301943827497320592) (lf 1744981) (lf 206716306915384)) (node (node (lf 4093878293) (lf 12483723316) (lf 4093878293) (lf 4093878293)) (lf 105016045559979) (lf 53332555767837) (lf 3178765)) (node (node (lf 29140078370853) (lf 15436824678) (lf 29140078370853) (lf 29140078370853)) (lf 106115691421881) (lf 1603338648727093284) (lf 3178821))) (node (node (node (lf 6198790635083801870468) (lf 14227767301) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992683) (lf 5167996997) (lf 132507192058031)) (node (node (lf 47832446984211) (lf 14362001425) (lf 47832446984211) (lf 47832446984211)) (lf 1396149973103861782) (lf 1540282755513507910) (lf 16980484285)) (node (node (lf 6375596055) (lf 14631223350) (lf 6375596055) (lf 6375596055)) (lf 106115557187741) (lf 53332690001999) (lf 3162391)) (node (node (lf 56628003282983) (lf 131956831289446) (lf 56628003282983) (lf 56628003282983)) (lf 5033730115) (lf 131407143297191) (lf 3490133))) (node (node (node (lf 1433745) (lf 2064517) (lf 1433745) (lf 1433745)) (lf 7449600047) (lf 8707854109071898132676) (lf 13577312604388730732592)) (node (node (lf 18143619768341) (lf 2080785) (lf 18143619768341) (lf 18143619768341)) (lf 66524816023607) (lf 66526426882073) (lf 141304359002305)) (node (node (lf 53330676293663) (lf 16644522104) (lf 53330676293663) (lf 53330676293663)) (lf 9298023808193998979228) (lf 140202699612319) (lf 3162407)) (node (lf 127005875298467) (lf 125907840311491) (lf 66527500738601) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3539313) (lf 1335431) (lf 1335431)) (lf 128105521225897) (lf 127008023044291) (lf 1630363545496010794)) (node (node (lf 1234000593027235859) (lf 1785863) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 97318524526761) (lf 62128917192783) (lf 2040021)) (node (node (lf 155033153011739) (lf 105564391079976) (lf 155033153011739) (lf 155033153011739)) (lf 101717107875993) (lf 16711884953) (lf 3285391)) (node (node (lf 2886000675) (lf 16913170516) (lf 2886000675) (lf 2886000675)) (lf 140200551833759) (lf 123710025113761) (lf 3473719))) (node (node (node (lf 73735) (lf 1187845) (lf 73735) (lf 73735)) (lf 1417261) (lf 972891882010476680) (lf 1080994217999302828)) (node (node (lf 117108257235091) (lf 10201735192) (lf 117108257235091) (lf 117108257235091)) (lf 33538661720085) (lf 1531274456747122708) (lf 17249018073)) (node (node (lf 10537361557) (lf 14631206964) (lf 10537361557) (lf 10537361557)) (lf 104466222637226) (lf 139103322218715) (lf 3293453)) (node (node (lf 88253503491431971867082756) (lf 2080986) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 141300197744801) (lf 128108474179749) (lf 3227975))) (node (node (node (lf 1679505) (lf 1785861) (lf 1679505) (lf 1679505)) (lf 12684992677) (lf 6241755205) (lf 140203773452463)) (node (node (lf 100615582834835) (lf 15033171985) (lf 100615582834835) (lf 100615582834835)) (lf 104465954168998) (lf 122609976533143) (lf 141304358887615)) (node (node (lf 12819112095) (lf 131953610063926) (lf 12819112095) (lf 12819112095)) (lf 139100906021045) (lf 123710025195727) (lf 3490073)) (node (node (lf 56628540137507) (lf 136355548954736) (lf 56628540137507) (lf 56628540137507)) (lf 13624713411) (lf 127558852591782) (lf 3424599))) (node (node (node (lf 1695879) (lf 1105937) (lf 1695879) (lf 1695879)) (lf 16040468655) (lf 5302214727) (lf 132507192074449)) (node (node (lf 84628054252200188107210760) (lf 100065759117336) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35737953542169) (lf 66526963769369) (lf 141304358904033)) (node (node (lf 53330676293657) (lf 117660629778496) (lf 53330676293657) (lf 53330676293657)) (lf 1432179870104141854) (lf 8265145767599913156766) (lf 3375401)) (node (lf 8486322021408760414342) (lf 8412670172895966150788) (lf 136905372803303) (lf 3457381)))) (node (node (node (node (lf 1597603) (lf 3424633) (lf 1597603) (lf 1597603)) (lf 8560118005452542083208) (lf 13356277897) (lf 7584194605)) (node (node (lf 84672462880915) (lf 15301640199) (lf 84672462880915) (lf 84672462880915)) (lf 132503030849705) (lf 14027448525) (lf 2072757)) (node (node (lf 120409073868947) (lf 123156577386536) (lf 120409073868947) (lf 120409073868947)) (lf 136902151184565) (lf 122610245001371) (lf 3449251)) (node (node (lf 11476983971) (lf 125358687682646) (lf 11476983971) (lf 11476983971)) (lf 35738356260913) (lf 9445746397716005191840) (lf 3277117))) (node (node (node (lf 1122439) (lf 11275378728) (lf 1122439) (lf 1122439)) (lf 3288703013) (lf 1044953874766004360) (lf 7584211023)) (node (node (lf 7822230220957683957892) (lf 12080783412) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11363464596172608667668) (lf 121510599237781) (lf 141303956185273)) (node (node (lf 12684894365) (lf 131953475846196) (lf 12684894365) (lf 12684894365)) (lf 104466155389082) (lf 121510733455517) (lf 3244303)) (node (node (lf 125906229469349) (lf 136354475212896) (lf 125906229469349) (lf 125906229469349)) (lf 7121298999747529801888) (lf 61029808136231) (lf 3342667))) (node (node (node (lf 1417373) (lf 15301910628) (lf 1417373) (lf 1417373)) (lf 1433647) (lf 13758980293) (lf 1144046262788145326)) (node (node (lf 118209782145171) (lf 15435874321) (lf 118209782145171) (lf 118209782145171)) (lf 104465886920854) (lf 999917878962077846) (lf 140754603065534)) (node (node (lf 14966579355) (lf 12886425664) (lf 14966579355) (lf 14966579355)) (lf 106115557138589) (lf 140202833862871) (lf 3277083)) (node (node (lf 96218610196643) (lf 17047683192) (lf 96218610196643) (lf 96218610196643)) (lf 46734412128323) (lf 62129454243941) (lf 3195229))) (node (node (node (lf 927837191354318982) (lf 12080021511) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819226791) (lf 7449862223) (lf 141303419347177)) (node (node (lf 101715631349911) (lf 117657945423896) (lf 101715631349911) (lf 101715631349911)) (lf 66524279119897) (lf 136904298930391) (lf 141304224686273)) (node (node (lf 123705863954585) (lf 126456722931776) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117051) (lf 53332690051153) (lf 3162411)) (node (lf 26940786663461) (lf 56630687883331) (lf 136904835915945) (lf 3408231))))) (node (node (node (node (node (lf 548883) (lf 3506539) (lf 548883) (lf 548883)) (lf 89464347826477860678565896) (lf 14430036163) (lf 16712081641)) (node (node (lf 663569) (lf 1523847) (lf 663569) (lf 663569)) (lf 35737416622121) (lf 14966972619) (lf 9445818464107210014896)) (node (node (lf 7969714099905612644488) (lf 131951596797976) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719541) (lf 15101272277) (lf 9482770504547611443392)) (node (node (lf 8264866511433774596240) (lf 117661971955796) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200686117023) (lf 12986944728738600517664) (lf 3309873))) (node (node (node (lf 303109) (lf 3187075) (lf 303109) (lf 303109)) (lf 102816082665643) (lf 14564253833) (lf 139104396091621)) (node (node (lf 46732801122323) (lf 16107233392) (lf 46732801122323) (lf 46732801122323)) (lf 132504104607913) (lf 132506252353741) (lf 2039929)) (node (node (lf 2214830101) (lf 16912810024) (lf 2214830101) (lf 2214830101)) (lf 9150449853405433594008) (lf 122060489179290) (lf 3178761)) (node (node (lf 29140078338083) (lf 17047404630) (lf 29140078338083) (lf 29140078338083)) (lf 11806208975238779568160) (lf 59930162274341) (lf 3522881))) (node (node (node (lf 9739988966106397196292) (lf 1523845) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315365933) (lf 120410416439491) (lf 7449927727)) (node (node (lf 47830836387863) (lf 12886089792) (lf 47830836387863) (lf 47830836387863)) (lf 1499191) (lf 990910679573102740) (lf 17249050845)) (node (node (lf 2214846487) (lf 105565330604086) (lf 2214846487) (lf 2214846487)) (lf 1423171020843745308) (lf 8265136760400524181660) (lf 3490067)) (node (node (lf 30239321546787) (lf 136354743648356) (lf 30239321546787) (lf 30239321546787)) (lf 9445602263833815416992) (lf 131407277777095) (lf 3375445))) (node (node (node (lf 647215) (lf 16643981317) (lf 647215) (lf 647215)) (lf 3154468903) (lf 15906513101) (lf 13577312605488510992464)) (node (node (lf 7896026205551489900678) (lf 16644186232) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 66524279136309) (lf 48934106603545) (lf 141304359002361)) (node (node (lf 1318945) (lf 15302344804) (lf 1318945) (lf 1318945)) (lf 9298023808194401697964) (lf 140202699612375) (lf 3227941)) (node (lf 127005875314855) (lf 13758931139) (lf 66527500754985) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3441009) (lf 1335429) (lf 1335429)) (lf 128104984289447) (lf 15503909063) (lf 909421)) (node (node (lf 1712273) (lf 14228185172) (lf 1712273) (lf 1712273)) (lf 62126769446953) (lf 16040845519) (lf 9445818463007429755056)) (node (node (lf 7969822190145161560200) (lf 98967321215016) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 106115288719529) (lf 16711950553) (lf 3195139)) (node (node (lf 1335331) (lf 126458065109076) (lf 1335331) (lf 1335331)) (lf 140200551866543) (lf 123710025212121) (lf 3522869))) (node (node (node (lf 1351813) (lf 1105925) (lf 1351813) (lf 1351813)) (lf 102266259734699) (lf 15638143185) (lf 139104396091565)) (node (node (lf 46732801187861) (lf 2064519) (lf 46732801187861) (lf 46732801187861)) (lf 8855301943827497287824) (lf 48933972254741) (lf 1693419987324829752)) (node (node (lf 6241361941) (lf 105565196386356) (lf 6241361941) (lf 6241361941)) (lf 105016045559963) (lf 1567305453124812828) (lf 3195149)) (node (node (lf 55528357437477) (lf 16107913328) (lf 55528357437477) (lf 55528357437477)) (lf 106115691421857) (lf 13134568226422339960868) (lf 3293509))) (node (node (node (lf 9887797121271134814212) (lf 14228168788) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906218155) (lf 5436448837) (lf 140203907735759)) (node (node (lf 47832447049751) (lf 14362484822) (lf 47832447049751) (lf 47832447049751)) (lf 1396146674501730326) (lf 1540282755513507862) (lf 16980353213)) (node (node (lf 6375858207) (lf 123157516910646) (lf 6375858207) (lf 6375858207)) (lf 139101174472891) (lf 53332690001951) (lf 3375385)) (node (node (lf 56628540153895) (lf 136354877866086) (lf 56628540153895) (lf 56628540153895)) (lf 5033746499) (lf 130857454854342) (lf 3539285))) (node (node (node (lf 1695889) (lf 2080773) (lf 1695889) (lf 1695889)) (lf 11879702699) (lf 1695823) (lf 132507192107241)) (node (node (lf 31337759301653) (lf 2080913) (lf 31337759301653) (lf 31337759301653)) (lf 66524279136297) (lf 66526963769429) (lf 141304358969585)) (node (node (lf 35736342732825) (lf 2064570) (lf 35736342732825) (lf 35736342732825)) (lf 1564735) (lf 140202699579599) (lf 3211559)) (node (lf 127005875364007) (lf 14295867589) (lf 66528037642281) (lf 3375461)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (lf 6789194545579406164104) (lf 127008023109831) (lf 1941613)) (node (node (lf 10134659219) (lf 1785991) (lf 10134659219) (lf 10134659219)) (lf 106114751783085) (lf 62128917192781) (lf 2039989)) (node (node (lf 120409073885339) (lf 116559507521576) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297257) (lf 9150593986187843240088) (lf 3326211)) (node (node (lf 1306066984232058915) (lf 17047388244) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 7084410014100092207262) (lf 141302345474265) (lf 3506487))) (node (node (node (lf 188423) (lf 1089553) (lf 188423) (lf 188423)) (lf 3288703019) (lf 1044949476048404616) (lf 1135037413527748780)) (node (node (lf 117108525703317) (lf 11274616849) (lf 117108525703317) (lf 117108525703317)) (lf 1387141674337476644) (lf 1531272257522401300) (lf 17249018041)) (node (node (lf 12684861595) (lf 123157382692916) (lf 12684861595) (lf 12684861595)) (lf 104466222637210) (lf 123709890977949) (lf 3326221)) (node (node (lf 95119098552483) (lf 125359358771296) (lf 95119098552483) (lf 95119098552483)) (lf 141300197728441) (lf 1062977070777794724) (lf 3342663))) (node (node (node (lf 1286277) (lf 1785989) (lf 1286277) (lf 1286277)) (lf 15906218149) (lf 7315497029) (lf 1144046262788341966)) (node (node (lf 100615985504407) (lf 15033573472) (lf 100615985504407) (lf 100615985504407)) (lf 104465954168982) (lf 122060287959238) (lf 141304358756543)) (node (node (lf 14966595743) (lf 136351656640566) (lf 14966595743) (lf 14966595743)) (lf 139100906021037) (lf 140202833862875) (lf 3522841)) (node (node (lf 56628540203047) (lf 16913399920) (lf 56628540203047) (lf 56628540203047)) (lf 13624729795) (lf 1071984270166769830) (lf 3473751))) (node (node (node (lf 1433759) (lf 1187975) (lf 1433759) (lf 1433759)) (lf 11745452199) (lf 6375989323) (lf 132507192074417)) (node (node (lf 84628054252200188107194376) (lf 12483493912) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 66524816023605) (lf 14564384981) (lf 141304358904001)) (node (node (lf 87045020344130017658339344) (lf 14631305280) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 106115691405495) (lf 9371954918371161194654) (lf 3408169)) (node (lf 8486322024707362447494) (lf 1630279) (lf 16175145191) (lf 3506533)))) (node (node (node (node (lf 873787397950718084) (lf 3449251) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118009301034123400) (lf 14564335815) (lf 7315693645)) (node (node (lf 1220629) (lf 15301927012) (lf 1220629) (lf 1220629)) (lf 132504104607919) (lf 15101206735) (lf 1876181)) (node (node (lf 837756402579759250) (lf 125355600674856) (lf 837756402579759250) (lf 837756402579759250)) (lf 106115288604825) (lf 122060556427466) (lf 3482023)) (node (node (lf 93469629776035) (lf 126458199326806) (lf 93469629776035) (lf 93469629776035)) (lf 35738356260897) (lf 9445746397716005126304) (lf 3277119))) (node (node (node (lf 1237127) (lf 12080021509) (lf 1237127) (lf 1237127)) (lf 4094042157) (lf 1663051) (lf 7584210991)) (node (node (lf 1237015) (lf 12215001142) (lf 1237015) (lf 1237015)) (lf 12685090997) (lf 14564368533) (lf 141303956054201)) (node (node (lf 14832378013) (lf 136351522422836) (lf 14832378013) (lf 14832378013)) (lf 1548349) (lf 139103053766861) (lf 3260687)) (node (node (lf 8412526037914533249156) (lf 16913268832) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 9445602264933595545776) (lf 1612349146718330950) (lf 3178833))) (node (node (node (lf 1679517) (lf 15435874309) (lf 1679517) (lf 1679517)) (lf 3288719403) (lf 14832738507) (lf 1144045712428351662)) (node (node (lf 118209782210711) (lf 15436226662) (lf 118209782210711) (lf 118209782210711)) (lf 1515577) (lf 122060220711062) (lf 140754602934462)) (node (node (lf 12819095703) (lf 14228602964) (lf 12819095703) (lf 12819095703)) (lf 139101174472885) (lf 123710025162911) (lf 3277089)) (node (node (lf 100616656707747) (lf 2081020) (lf 100616656707747) (lf 100616656707747)) (lf 55531042021443) (lf 66527500755045) (lf 3277149))) (node (node (node (lf 1187857) (lf 12080701492) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 14027448523) (lf 132507057856721)) (node (node (lf 101715094462601) (lf 14630977560) (lf 101715094462601) (lf 101715094462601)) (lf 35737953443865) (lf 123709622509721) (lf 141304224555201)) (node (node (lf 106113677893785) (lf 131954281152576) (lf 106113677893785) (lf 106113677893785)) (lf 106115691372719) (lf 53332690051105) (lf 3195179)) (node (lf 26940786663433) (lf 56630687948871) (lf 15638257833) (lf 3424615))))) (node (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (lf 101716168335525) (lf 15503777987) (lf 16175145129)) (node (node (lf 1187977) (lf 12885426183) (lf 1187977) (lf 1187977)) (lf 62126769446959) (lf 16040714443) (lf 8892402629997261095088)) (node (node (lf 7969822190145161576596) (lf 136349643374616) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107974313) (lf 136904298930389) (lf 9482761497348356702400)) (node (node (lf 8265006124671624773776) (lf 14631469140) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 105015911309487) (lf 12986944728738600452128) (lf 3375413))) (node (node (node (lf 565253) (lf 3219847) (lf 565253) (lf 565253)) (lf 102815948431523) (lf 15638077637) (lf 132507057823949)) (node (node (lf 29139004497941) (lf 16643981319) (lf 29139004497941) (lf 29139004497941)) (lf 7084346957107568115856) (lf 16175079633) (lf 206716307046488)) (node (node (lf 4093911069) (lf 17047027752) (lf 4093911069) (lf 4093911069)) (lf 9150449853405433495704) (lf 1810525) (lf 3211529)) (node (node (lf 55528357404707) (lf 15034171488) (lf 55528357404707) (lf 55528357404707)) (lf 11806208975238511067168) (lf 1603340847951945796) (lf 3547567))) (node (node (node (lf 9740061023700435124228) (lf 12885426181) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879686315) (lf 113263389532354) (lf 140203907735783)) (node (node (lf 47832447000599) (lf 14227767313) (lf 47832447000599) (lf 47832447000599)) (lf 34638307581975) (lf 1761367) (lf 17249050813)) (node (node (lf 6375612447) (lf 116560447045686) (lf 6375612447) (lf 6375612447)) (lf 106115557187765) (lf 9298167940976408625308) (lf 3522835)) (node (node (lf 56627600613411) (lf 16913301604) (lf 56627600613411) (lf 56627600613411)) (lf 1597507) (lf 131407277777063) (lf 3391829))) (node (node (node (lf 9961593105864873607174) (lf 16644087928) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243495) (lf 14832738501) (lf 13577312605488510992432)) (node (node (lf 7896026205551422750854) (lf 2064401) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737953558569) (lf 66526963769431) (lf 141304359002353)) (node (node (lf 35736342749209) (lf 15436562534) (lf 35736342749209) (lf 35736342749209)) (lf 9298023808194401697948) (lf 122610245099679) (lf 3309861)) (node (lf 100617059360931) (lf 14295802051) (lf 66528037642341) (lf 3440993)))) (node (node (node (node (lf 1597573) (lf 3457393) (lf 1597573) (lf 1597573)) (lf 97318121808009) (lf 118211393151171) (lf 7449976907)) (node (node (lf 1204243) (lf 14362001415) (lf 1204243) (lf 1204243)) (lf 91880723694654925561987088) (lf 8781650092566125297862) (lf 2072825)) (node (node (lf 1269787) (lf 100066832859176) (lf 1269787) (lf 1269787)) (lf 106115288719513) (lf 15101272217) (lf 3219847)) (node (node (lf 2617548835) (lf 131955623329876) (lf 2617548835) (lf 2617548835)) (lf 140200551866527) (lf 141302345490653) (lf 3359031))) (node (node (node (lf 1613957) (lf 1089543) (lf 1613957) (lf 1613957)) (lf 102266125508770) (lf 14564335753) (lf 1135039063399366860)) (node (node (lf 83417800140907063963435012) (lf 2080775) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8855301943827363070096) (lf 51132995510293) (lf 1693419987324829752)) (node (node (lf 6241624093) (lf 116560312827956) (lf 6241624093) (lf 6241624093)) (lf 103916399583387) (lf 123709890978005) (lf 3244301)) (node (node (lf 55528894308389) (lf 16644784248) (lf 55528894308389) (lf 55528894308389)) (lf 141300197744829) (lf 130307766132933) (lf 3342661))) (node (node (node (lf 1286289) (lf 14362001413) (lf 1286289) (lf 1286289)) (lf 12685025453) (lf 6241787981) (lf 140203907735727)) (node (node (lf 84022336846697872777953286) (lf 1785873) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 105015777091735) (lf 1540279456911376406) (lf 1153060608667254972)) (node (node (lf 10805829787) (lf 125356540198966) (lf 10805829787) (lf 10805829787)) (lf 103916399665325) (lf 1576312652513787934) (lf 3408153)) (node (node (lf 30239724199971) (lf 16913317990) (lf 30239724199971) (lf 30239724199971)) (lf 1450199766641705027) (lf 130857454854310) (lf 3359063))) (node (node (node (lf 1302663) (lf 2080901) (lf 1302663) (lf 1302663)) (lf 11879702695) (lf 5436465223) (lf 132507192107217)) (node (node (lf 84628054252200188107210772) (lf 92369177608216) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524279136281) (lf 53332287332377) (lf 141304358969569)) (node (node (lf 53328528777241) (lf 2080954) (lf 53328528777241) (lf 53328528777241)) (lf 35738356211759) (lf 140202699579551) (lf 3227943)) (node (lf 6715398561535624495238) (lf 15369609413) (lf 15638257893) (lf 3391845)))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (lf 8560118009301034123428) (lf 8486466157489704943750) (lf 7584194661)) (node (node (lf 10403094675) (lf 15033171975) (lf 10403094675) (lf 10403094675)) (lf 132503030849709) (lf 12396644407632502292496) (lf 2072805)) (node (node (lf 102815008776339) (lf 117659019165736) (lf 102815008776339) (lf 102815008776339)) (lf 136901614297241) (lf 122610379350171) (lf 3350935)) (node (node (lf 11208532131) (lf 14631485526) (lf 11208532131) (lf 11208532131)) (lf 9371810785588483047582) (lf 9445746397716005191888) (lf 3522871))) (node (node (node (lf 319495) (lf 1187973) (lf 319495) (lf 319495)) (lf 3020251173) (lf 1044953874094915720) (lf 1957999)) (node (node (lf 117110136316053) (lf 11275477032) (lf 117110136316053) (lf 117110136316053)) (lf 1387141674337476628) (lf 12544200349672429617172) (lf 16712016057)) (node (node (lf 14832345243) (lf 125356405981236) (lf 14832345243) (lf 14832345243)) (lf 855787295844155546) (lf 121510733455565) (lf 3162383)) (node (node (lf 125905424130211) (lf 126458870415456) (lf 125905424130211) (lf 125905424130211)) (lf 141300197728417) (lf 1892455) (lf 3162443))) (node (node (node (lf 1417349) (lf 15033475168) (lf 1417349) (lf 1417349)) (lf 15906349229) (lf 7315628109) (lf 1144046262788341934)) (node (node (lf 118208171548823) (lf 15301640209) (lf 118208171548823) (lf 118208171548823)) (lf 101167352037526) (lf 122060287959190) (lf 140203773386943)) (node (node (lf 10671579287) (lf 16912924726) (lf 10671579287) (lf 10671579287)) (lf 139100906021021) (lf 123710025195679) (lf 3162395)) (node (node (lf 88858040197222780681601030) (lf 17047617648) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 111063963566275) (lf 130857387475110) (lf 3490135))) (node (node (node (lf 1695903) (lf 10201653272) (lf 1695903) (lf 1695903)) (lf 12819226795) (lf 6375989319) (lf 141303419363537)) (node (node (lf 101715094462613) (lf 105563317338136) (lf 101715094462613) (lf 101715094462613)) (lf 31339638497305) (lf 119311441764505) (lf 141304358772929)) (node (node (lf 87046200935750735069642768) (lf 123158187999296) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691405487) (lf 9371954918370892693662) (lf 3457321)) (node (lf 8486322024707295297670) (lf 47834057990211) (lf 132506789404841) (lf 3539301)))) (node (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (lf 8560118009301034107016) (lf 15638077639) (lf 7315693613)) (node (node (lf 29138736029715) (lf 15435874311) (lf 29138736029715) (lf 29138736029715)) (lf 106114751766697) (lf 16174948559) (lf 1876149)) (node (node (lf 981871590655615122) (lf 126455112319016) (lf 981871590655615122) (lf 981871590655615122)) (lf 136902151184553) (lf 122060556427418) (lf 3514795)) (node (node (lf 1351717) (lf 131955757547606) (lf 1351717) (lf 1351717)) (lf 35738356162593) (lf 9445746397715736690848) (lf 3350935))) (node (node (node (lf 1368199) (lf 12080685108) (lf 1368199) (lf 1368199)) (lf 7315267629) (lf 1486230763086635074) (lf 62129856897103)) (node (node (lf 30238247673875) (lf 1523729) (lf 30238247673875) (lf 30238247673875)) (lf 103915996881045) (lf 14832804037) (lf 136904835801273)) (node (node (lf 12684861589) (lf 16912908340) (lf 12684861589) (lf 12684861589)) (lf 35738221977645) (lf 139103053766813) (lf 3293455)) (node (node (lf 8412526040113556504708) (lf 17047486560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 9445602264933595545760) (lf 1612349146718330918) (lf 3211601))) (node (node (node (lf 1679533) (lf 15436128358) (lf 1679533) (lf 1679533)) (lf 3288719399) (lf 15906480331) (lf 1974385)) (node (node (lf 6715326495144419672198) (lf 16107044881) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737953558581) (lf 1777753) (lf 1153061708313116862)) (node (node (lf 14966579351) (lf 14362820694) (lf 14966579351) (lf 14966579351)) (lf 139101174472877) (lf 140202833862863) (lf 3391779)) (node (lf 127004935774371) (lf 55531042086981) (lf 57731273498665) (lf 3342685))) (node (node (node (lf 139273) (lf 12214255623) (lf 139273) (lf 139273)) (lf 16040583343) (lf 14966989007) (lf 141303419314385)) (node (node (lf 119309428007063) (lf 123155503644696) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023593) (lf 16711885015) (lf 141303956119745)) (node (node (lf 123708011454621) (lf 136352327729216) (lf 123708011454621) (lf 123708011454621)) (lf 106115691372703) (lf 53332689952801) (lf 3309867)) (node (lf 89464347826477860678582308) (lf 12027664488512300269574) (lf 16175145189) (lf 3457383))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375473) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104447402149) (lf 14430101703) (lf 16712016041)) (node (node (lf 1319057) (lf 12886007872) (lf 1319057) (lf 1319057)) (lf 35737416605737) (lf 14966972615) (lf 9445818464107209818288)) (node (node (lf 7969822186296669536392) (lf 16912678936) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107974297) (lf 123709622493337) (lf 3162371)) (node (node (lf 8265006124671624741008) (lf 123159530176596) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 105015911309471) (lf 12986944728738332016672) (lf 3391797))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (lf 102816082649251) (lf 15638143173) (lf 132507057823917)) (node (node (lf 46731190542357) (lf 16644104312) (lf 46731190542357) (lf 46731190542357)) (lf 8855234388183685070992) (lf 8855446076609906966672) (lf 206716307046456)) (node (node (lf 6241394717) (lf 100067638165556) (lf 6241394717) (lf 6241394717)) (lf 9150449853405299277976) (lf 53332555767885) (lf 3227913)) (node (node (lf 55528894275619) (lf 15302606948) (lf 55528894275619) (lf 55528894275619)) (lf 11806208974138999439392) (lf 1603340847951945764) (lf 3490115))) (node (node (node (lf 11342651529) (lf 12885991488) (lf 11342651529) (lf 11342651529)) (lf 11611234469) (lf 1679437) (lf 132507192058063)) (node (node (lf 47830836371475) (lf 14228267092) (lf 47830836371475) (lf 47830836371475)) (lf 1396149973103861798) (lf 52232641372183) (lf 141304224522429)) (node (node (lf 4228112407) (lf 117659958689846) (lf 4228112407) (lf 4228112407)) (lf 106115557187757) (lf 1826911) (lf 3195157)) (node (node (lf 30239724216359) (lf 17047519332) (lf 30239724216359) (lf 30239724216359)) (lf 4765294659) (lf 128108608413863) (lf 3473749))) (node (node (node (lf 1302673) (lf 2064389) (lf 1302673) (lf 1302673)) (lf 7449468967) (lf 15906611405) (lf 13577312605488242360368)) (node (node (lf 1253401) (lf 2064529) (lf 1253401) (lf 1253401)) (lf 35737953558553) (lf 53332287348761) (lf 141304359002337)) (node (node (lf 53328528793625) (lf 16107651184) (lf 53328528793625) (lf 53328528793625)) (lf 9298010295745849426076) (lf 140202699612367) (lf 3326245)) (node (lf 127005338427555) (lf 15369543875) (lf 62129454227497) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (lf 128105521160357) (lf 127007486173379) (lf 909355)) (node (node (lf 1543675923) (lf 14362402902) (lf 1543675923) (lf 1543675923)) (lf 91882494582086001678942224) (lf 1712209) (lf 2040037)) (node (node (lf 17044376608787) (lf 12483625000) (lf 17044376608787) (lf 17044376608787)) (lf 136902151184567) (lf 136904298930329) (lf 3227907)) (node (node (lf 2885984291) (lf 136353669906516) (lf 2885984291) (lf 2885984291)) (lf 140200551833775) (lf 123710025179297) (lf 3408183))) (node (node (node (lf 1105927) (lf 1106053) (lf 1105927) (lf 1105927)) (lf 102266259726498) (lf 1044953874766020804) (lf 1135039063399366828)) (node (node (lf 86321931657363) (lf 2080903) (lf 86321931657363) (lf 86321931657363)) (lf 1482805) (lf 1531274456747122756) (lf 17249018089)) (node (node (lf 10805813403) (lf 117659824472116) (lf 10805813403) (lf 10805813403)) (lf 105015911211163) (lf 123709890977997) (lf 3260685)) (node (node (lf 55528894341157) (lf 2064602) (lf 55528894341157) (lf 55528894341157)) (lf 141300197744825) (lf 15638241477) (lf 3162439))) (node (node (node (lf 1417361) (lf 14362386518) (lf 1417361) (lf 1417361)) (lf 15906250925) (lf 7315529805) (lf 140203773452495)) (node (node (lf 87421443301523) (lf 1786001) (lf 87421443301523) (lf 87421443301523)) (lf 105015642742935) (lf 1540282755446259734) (lf 141304358887647)) (node (node (lf 10805829783) (lf 126456051843126) (lf 10805829783) (lf 10805829783)) (lf 103916399665309) (lf 123710025195735) (lf 3473689)) (node (node (lf 56628003266595) (lf 17047535718) (lf 56628003266595) (lf 56628003266595)) (lf 13356277955) (lf 1071984270166769830) (lf 3408215))) (node (node (node (lf 1433735) (lf 1187847) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 6376005711) (lf 141303419363561)) (node (node (lf 84628054252196339615170568) (lf 98966247473176) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35737953542185) (lf 66526426865689) (lf 141304358969537)) (node (node (lf 53330676293661) (lf 116561118134336) (lf 53330676293661) (lf 53330676293661)) (lf 35738356211743) (lf 9371954918371161194702) (lf 3309863)) (node (lf 8486285992611741450374) (lf 15369674949) (lf 128108608659625) (lf 3424613)))) (node (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (lf 8560081976655523119240) (lf 15637995717) (lf 7584194637)) (node (node (lf 10403111059) (lf 15033491552) (lf 10403111059) (lf 10403111059)) (lf 106114751783081) (lf 12396716465226540220432) (lf 2072789)) (node (node (lf 120409073901723) (lf 14631108648) (lf 120409073901723) (lf 120409073901723)) (lf 106115288703129) (lf 121510733373595) (lf 3416479)) (node (node (lf 11476967587) (lf 123159664394326) (lf 11476967587) (lf 11476967587)) (lf 1581121) (lf 8302034753247350751392) (lf 3178813))) (node (node (node (lf 581639) (lf 10201636888) (lf 581639) (lf 581639)) (lf 4094009387) (lf 1044953874766020744) (lf 7584211047)) (node (node (lf 6641530511650192507012) (lf 12080021521) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1387139475112755220) (lf 14832836821) (lf 16711884985)) (node (node (lf 10805813397) (lf 126455917625396) (lf 10805813397) (lf 10805813397)) (lf 103366643761306) (lf 139103053766869) (lf 3211535)) (node (node (lf 99517413531813) (lf 131956428636256) (lf 99517413531813) (lf 99517413531813)) (lf 141300197630113) (lf 61029942616103) (lf 3195211))) (node (node (node (lf 1679493) (lf 15301640197) (lf 1679493) (lf 1679493)) (lf 8707709976289488486564) (lf 14027432139) (lf 1080995317645164718)) (node (node (lf 118209782161559) (lf 15302008932) (lf 118209782161559) (lf 118209782161559)) (lf 855785096552431766) (lf 118761685827734) (lf 140754603065566)) (node (node (lf 12819095707) (lf 17047142454) (lf 12819095707) (lf 12819095707)) (lf 106115557138605) (lf 123710025162959) (lf 3195163)) (node (node (lf 88859811084653856798556166) (lf 16913465464) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1613893) (lf 1908841) (lf 3539287))) (node (node (node (lf 1695919) (lf 11275395112) (lf 1695919) (lf 1695919)) (lf 16040452267) (lf 7449731143) (lf 141303419363505)) (node (node (lf 119307280507029) (lf 116558433779736) (lf 119307280507029) (lf 119307280507029)) (lf 66524279119913) (lf 15101272279) (lf 141304224686305)) (node (node (lf 106113677910169) (lf 125357211287616) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405471) (lf 1843297) (lf 3522857)) (node (lf 1384489) (lf 56630151012419) (lf 16712016103) (lf 3359079)))) (node (node (node (node (lf 73733) (lf 3506553) (lf 73733) (lf 73733)) (lf 3020251171) (lf 14027382921) (lf 62129722662989)) (node (node (lf 46730922074131) (lf 15436144742) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833321) (lf 15101206733) (lf 1745077)) (node (node (lf 1286173) (lf 131952670539816) (lf 1286173) (lf 1286173)) (lf 136901614182553) (lf 999920078253801626) (lf 3547567)) (node (node (lf 29139809902627) (lf 136353804124246) (lf 29139809902627) (lf 29139809902627)) (lf 35738221944865) (lf 9445746396616225063072) (lf 3408193))) (node (node (node (lf 1630343) (lf 12214902838) (lf 1630343) (lf 1630343)) (lf 4094009381) (lf 120410416455883) (lf 62129856897071)) (node (node (lf 47830433718291) (lf 1523857) (lf 47830433718291) (lf 47830433718291)) (lf 12685058197) (lf 121510330671253) (lf 1153058409375531192)) (node (node (lf 14832607389) (lf 17047126068) (lf 14832607389) (lf 14832607389)) (lf 35738221977629) (lf 139103322218701) (lf 3326223)) (node (node (lf 8412526040113757855876) (lf 126459138850916) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 9445602264933595480224) (lf 1612345848116068390) (lf 3244369))) (node (node (node (lf 918828892453732484) (lf 16107044869) (lf 918828892453732484) (lf 918828892453732484)) (lf 4228259887) (lf 14027432133) (lf 62129856946225)) (node (node (lf 7895918115861830975622) (lf 16107315312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 31339772813353) (lf 53332287348821) (lf 1153061708313116862)) (node (node (lf 14966841503) (lf 1786042) (lf 14966841503) (lf 14966841503)) (lf 139101174472861) (lf 140202833862815) (lf 3178789)) (node (lf 100617059377319) (lf 11953868503918561476612) (lf 66528037642343) (lf 3318163))) (node (node (node (lf 270353) (lf 12214919222) (lf 270353) (lf 270353)) (lf 8781505959783715651750) (lf 16040730831) (lf 141303419314353)) (node (node (lf 88520954912905) (lf 125354526933016) (lf 88520954912905) (lf 88520954912905)) (lf 66524816023577) (lf 14564384921) (lf 141303419248833)) (node (node (lf 123708011454617) (lf 16913006656) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117047) (lf 53332555735073) (lf 3178801)) (node (lf 89464347826474012186542088) (lf 12027736546106338197510) (lf 16712016101) (lf 3539303))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1732568c30b05a12b3e233805f0a8218ca566c46507e12b2e32486889593013c028808b0c661a2a563c14f02b60efa513c53d144d2b16242847b0d111b7e1c0864d0dbd2b0e325849d0d112b061bf86da957f0c6c0bf8108957b10242e54abb8be6173255cc2a307752ade17986a8956b29043524ab389c229d2558c1db05a92abe023810894c3298435347c989c21f2453a4aad8d5a2aae52d88168f931f24353871d103d2aa60238106954f070416a4aa58e421f3426447d190361f42551c8290f992a861458202953f27fc3f5479b8e7620143cd47e18816136a39fc7e10e2b019438a873e953b1f1441387e29537046419c46258c4a017a3bbc71f0eed2a66314868a950718a45414a9786fe29ba54ac37305a52a4e1c483329523193c36b4a8f8816172a546c27900f12a2e38c87e48f2f1e5c1a04a89904e1e1a543c54f09a92a1641387ec950718ac02f4a81903e29fe3f4875094fb1c6440c475590461d5253dc81910361e8253cc40b09ad1d5e412875694ef0d2c1994a75804a00842594775903a28ec2de471b8e361dd2539c6450db129c6509878494df0c0c1694a6d8aca136a529c5db14a529a653482b294d714b428e478b8e3e1e2a533ca670f8929a63c38a678e2e205c3544a6586ba017a531c6ab14c3205c52fc8270f0e0ada52ec71d0f911fc625987f1101e1f1a52dc8270f892966518878894af16ec52ac9ff1029294e01280230b52294652086aa949f206440d880a949b158c26d476d90261db2525c02300420ada515c40b145529261fd84c908f216ea523c40b0ba128fe39c87b190261ec2505c303141528de1f985ba945713cc26b4a258c8a1a22506ca3f0f0d282e1ad83c294030b7c0e582b70b7e1e144ffc8290fed096e12d82208f2312243c849ef8ca2122403c479184fa01e228bc8d3112e21544d289bb137a145c5008a0b0dae1ba437186e512ea26e44db8a250232146c34a89ff13de1b844d9881706d60e243c886150bca1c5c4a584430fda006c2d3819d1419289650585170a3a2692505c9a5144a146408c89bd112e234c515838b0ac6151c50089bb10aa1a5434b868d0db226cc4dc86e50d8a27bc4db8331102e18542f282270e2e006c3f685a507ae282a512c9bd112e234c4d28a2b071628044dd86d90d8a0cca511c2dd0bb20a2c0e581ad0b7a07f43fb88290ee128064dd89bd14021b5444b88d3134a28ac13b8331069625d41a9835106aa19344db8651136a15a431a88550d2a1b243468339136626e408c8a23144a06f2500c517137a26944698897140228b43c84a018a2e26945008a2d890a146a512c9bb06760d441968a25126528064de89bb0db61b144d288d3112e0cc41998277022e01e24f6c22306691e461c6838b00f1145e4dd89a50a76234c42a853d00be0d4c44b851706620ccc11181171401145e28b89bb134a14ec46988550a7a017c1a989bd112e0de41c68389071625d403c894b145628dc19b811906d626f44dd889710aa27b400d8791136a193c516479193761a544d989bd148a26dc2ec8790948b192c521c6e50dad1e464dd86c3137a1b5c31a864b136e26ec4d2853b11a6215429e805f0d321a3449989b905e628343c881b3039624624f6c9bb137a1b0c36b864f0912192c4db86950d321a341ea89b3126626e44ef83d70c2a0bcc2d289ed14831fb451fc827102d28f606580c914711e4616385bd0f2228ee40787fc947307440e989fd93fa001a51bc32f0a45145e4dd89a50a76234c42a853d00be0d4c4de88970a2e0cdc1998223071a28065008078946b0e342b686e09467046428e4a318e361fc2517c0c5059128a626584b114521f32516c6c30dad28ae2b4856700f128a639087c29433001c0d78a18944f14ec02f4a2585e6177c3538815102e1c8438b87f70f0e16f415981c1033a066a39bc7370e57012c386c70d0e55288e19d85e511a6225c42a8a23003618544dd89bd06960d4c1a8897500be24cc29d844105e6146c4f88567102e206403c87170e321e1c3f6880b056616940d683d7123211a424786630cd218d431b8281136a078413f4a238336070419d85e513760d2c1a8897512660bcc4f88815102e1c8438b87f70f0e0acc0d6891903ba28864da8a1f8c6e16f2383c707000d28760558a1b800e2866025870710461ca250bc2c7142b2054509c8290f1928462f285a6941f1b8c36b4a0d85d227c440a87210f1a0b1c0e0819a9417265c4c384e10bca282c26487cd0e4220543524a0b87e60f52504c345066527b634a89b30d1a26e434b86a70d5227b42ed84dd136a281e20584d293df1a64499868d13721ba44f782f312e928162008a0388860f52500c9bd134a159c4ff84850a46146c19786c30db527fe36b86e10d860cbc28e49fd80ca1c2c412873693f71cdc03249f9813602624f9c6a50d52177c174897a93df1b9c37289b713ea26d437186e912ea27bc4f9899693ef035c26b49f58bbe1a9a4f9c6a70d52175c26e840b09a61b3c2e549f18bca1a9a4f7c9ef05e61a6449949ef898a1a5c4f6c9dd0d5127ae2ef86a493d30bcc4a149e785fa24324f2c98b0bbe26324f1c9e112860bcc49349e185c60ba449549df93be270c4e585d913a1277e4ef89bf0bbe27024efc5db0bca27224eec9dd13be260c272898693bf13ac270899693bb263c4cf84df1371) (q (ReplayFast.packedGroup 6 0x22c043808500ce21cc02888351176039400a80170126025c08582db166a1e4c38e87d5099e0fcc21b85ff07e210c259ac069009e0b241b58b2b117d2cce5998b35166f1a4c4714b358176232c0458087010a019c43984e109961f3439087c3102a12bc1eb8b3501c62cdc0854b3587ae232c2708b35002e0344458808b010a01ac43984390862175c20a8ae90d552cde16d86ab0bae10e259ac087010a019c43980df01ca0c1c0854b338176232c04d869311c613845144b3195462052597c3f30861299e53384b0965b03142654b2b84520ce2594c0c50e421f3426547858f0a0ad2593c28b0cc92c962a9859a95af0224042831315ad1e16551878482cf059c2c34aed8112021416d82ed15d92c362eb85e50bb62c3255acab50b4d2c8e52085a6964307a42ea47a3888a148a38fc71f0f452c7e0fc8664963b176c3524b1b8bae1a9258cc2db0d511c462f486a48687012c39787110f320d0a58bc52909612c560e585be942b28541644b138c362c461ee85a4961f1e34414874a95cb022c04486130c2a2b92586c8db15fe237a585c389117d2c2630a85e50b492c1e30a88de814b05ac05280ec960b05244fe4b03800e1dac385c8250e152c060b787378e6e019257fc08b011201440278645144a18cc3424afd847e08e41d34afb818a0b2a57cc2b5025a12c257bc36f01960b2257ac16906de0e92578c6050d152b76044808705e60b8c57388c28fdb02a4259471982e2161a194c4dd11ce1a3434c869511c622e446b8add11860bcc1948af111b6176c3558815102e1c8438b87f70fda23ac57a871911692bd62ed808b0112019c02681ad0b4e184c30a88df0dca1a1c36686350b7a07040e588bb117e0e2419986db05b2025c28a811c8e3323ac26e88e715ba230c1948af111b6022c04487190c6a18dc46f86e50c0a1a2238ccaf711d61374473869911721a344718add11860bcc34a88d706522bc446d85db0d56206438c880b102e1c5c3f688150e421fdc3e68697118e02240428051009e16f42dd81c107e62bec0ce821704262bf457a86d30c0a237c31886150cc61b342d2846d0b160f6c57c4af58112070404288e70d2a235c34b84dd15ba230c1948af111b61a3447185db0d3222e417986ab102e1c5c3f683f315f60674109821715ea23ac40a87210fee1f343c6886f106201ec035806909b6232c52483f90c0a195c36b86e70a260c4445d8a3d05912bf607e82cd06452bee04580850b4e16a430a83d711be18142194af791d61374473869911721a344718add11860bcc34a88d706522bc446d85db0d56205c38b87ed102a1c843fb808b0112021457b85bd03822bec3728605042e1a2c0ce86130b4d2bee26e88e715ba230c1948af111b61a6445c868d11c60bcc34a88d70bb61aac40a87210fee23ac57b85bd038216ec40c87191016205c38b87ed0f9a1a5c4638089010a01ac03488df0cae185433186d90dc216942d3846d0dce0f6c0ce821315f3151c26e886f106201ec46785631196144c2658311147a22ea57ac8eb09ba239c34c88b90d1a238c56e88c305e61a5446b832915e2236c2ed86ab102a1c843fb87cd011202140358069009e0dac57b85bd03822bd445f88bb06620b141148197042e084c19186050cae1b8427f85470996232a57bc6350c6e1b6437288de95eb0dac47584dd11ce1a6445c868d11c62b7446182f30d2a235c1948af111b6176c355881f0e3a1d4440b87170f0e1a5c4638089010a01ac03482d905a202ec07e88b1015203b40b8839b11a60ae4373819d0db61b6410b858b0cae2bce33586cc95e31a34471869511ae2bc42eb85e511be23ac512c08b01121b945124af18d2a235c34c88b90d1a238c1798089010a1aac40a88170e421c5c3c687ed15e206740d688b515b601a402781c103ba078c11488bb058e0dac19888be95e3022c04485a70c26185446f85f30d161b944754329865223aa56dc5fb042d0ca6473868d11c61a6445c869511ae2b7446182f30676013c026836109ba1b143648af115e6205c38b8787102a1c843fb87cd0f1a1b2c437883100f621cc41a8adb11b62bd41b5832906560e2445d82c9058e0ad415980bb0382026c0ce88cf0132066c28e801b0ac60f144658a4914792bd656d88db11ce1a34471869911721a5446b8697118e2b7446182f30676137436286c915e22bcc40b87170f0e205439087f70116022403580690db218d432b85bd0d16070430288b5035a072c15c88bb01520b4416c80fd11612b6e473868d11c61a6445c869511ae2b7446182f30676013c026836109ba1b143648af115e6205c38b87870fda205439087cd0d9601ac02882b3035a233c45a8adb0656147429086d5088a0f4c2fd85ca95b7137404580850db61b642a385630c8a232c46f84c90bf618541f98adb0b492bce17986ac95bb239c56e834b117d1ca6394804a95e3022c04485d70bca2b9256ecadd11cd2bbe2a3859a95bb2bbc56e88ea95df022404383bf0dd223aa576c21b03c622ea575c0a909612ba62fd830111691fc617c86a88e131fc42d247078e121c1a573cadf11752b86570881e95cb1a2c46f4ae38bca237a570ca5d09612b7e1bf83c095bb0de445f4adb87ae10ca3dac8230f690d961e8845907e10d8e1b2805906c52b661858ad783c6086a532c35f14c92b563248ad383ce) (ReplayFast.packedGroup 6 0x87410d8693171d1bf642586fd0d2623dc023821d04362e3e0ca81bd04a2091c1984b8d83820b2a3cdc1d10b790dc631e863f00ca1e6c1b84b8b952a0cca5c4c1c1143d2e1e30a866496eb2dd44c94b85867606741594b839326260c5ba8b818db6158c4c24b7f8ac61b825bec1c104252dee377899295870fcc1054627894a05f43134a95829a04bc0c14807931e260c26e89dd09d223dc0238abe8417123c21840d1918e222c1858a9505a2077c068898f0416264a3fbc8070fed1bf626e84e7130e103637e86070d7d082e3778b7681a30c2c16881db03be2a5444588c710961a8c56184dd081a260c4ee84e911ee03440238a5902fe006c08580790802126c21b820b07722de61a283490171103626e888b118e212c06b80db01b223dc03c801b09e210344c3855709a52b0e56189831116231c18582d103be2a5406d80791096076c06c801b081a078c4c58b790bb626241f383d5088626125bcc30b05a2078c4c5888b1586260c46381df152a036c03c81c10d4a207440787fd132615ac5bc4b778db21b6c245815d00f12b0e4c9830b05a2078c0ef8a951116231c5bb85d713ca1bcc15183c11586053c03c4b7793260c2c16881e31316070454a80bb0d4a207440a880f10521ff43e68b7716f31b8431a85bc96ef151c265462f8dfe129434446278d16189631386248c5b18b402e862e96eb1ba44c84b738efe1ebe41187ae96e3078c1684b6f8bce2c9a5b6c05b00b218c25b1c4090ba12d8613b82289673283415945418a7e150402f4b358a92161c23684c8875b0ecc1d682d086c3016c02e8360953f137c2574a8d8bb61a9c52a85be94b30df406982d290e700f4546481b8c9a0e2c36c47c5835a1f142a14819914e01e239ac8230e691f1652c82b28b870f4422241b98b762a7c2d240eb8dc21b5c1bc870481d32cd447188d7037221cc46d80e90bca2db2074c1b9166a238c467853111a6236c59c8537118e13144ee808b010a149459d8b5516c6205c40c881507ae22c42898827103620a421884390f8a1e843e683f30b8617ec2f984b1099a22d446f80e9018a03ac45d88eb169e1b84461836b16c12db64758b5d11bd2d8e59c88cf0a6e231c2628b350a62277446988e30116021c042852516762d5440b881507ae209c41487c50f9a12c404d83290862040c1f98b6296d706a45b4c33d056521ce2928b39166a233c2988537098a27740dc88e30652235c463887311d52d8e05d84cc90e7176c2da84c510de022c042807b00ce0134439883100d62c745aa881d102a0f5c1ed880f10522d8c3fe87cd086229242df84cd082a070405d8a3d002e0f4c45d852302362d9e1c482d896cb0a2c3344b638116021459747ef90361fba59cc8e716721c725b0c28b07492ce64658b3911d51e563d2879496732ce446f88cf0372239c29885370dca16345ae88d3118e1b5c46d86351676207440787fd0b760fcc19484d2968722c406b88ba96730ca447381b9119e14c44698537118e2ce459d881d101e1ff45a184d296bf005c04b87a296bb1b9432286d696b713242dd8a3b0fa52d661eb84389673022c04285d70bbe2ce421b4b57901e20325aac6a516a72aac2574b51859228f416347398e720192267c2ff05da0be446188bb099e22e22c6c08b0112175c2c64aed86022bb445a4b4f8dd22b023f3c7e90fcd2d3620283d49697005c08c87a2969308a41984b478dde0224043837f061e0f025a2c509021506e60dc88e6900f20a44034adf8112021c3748ade96870fcc20588db168318dc2dd4b3f8c2a150a59ec6650c6a1b62512c8db0be62892545c4f115150c9619080b5064906e634b81b88a8706b42d341b980a201340dc88eb0ab2158c2a14b3b89d61a9259cc40b11b528fe51f80649633022c042840b0bee13f421b4ae189d627aa54bc0a9056d282e0e585bc8ff7206c3fd472189de02a457086aa8e2f035c084458b89de0bfc35444cf8112021c50541b983720ca454b41b9918e232c2a38525011602142c584cf166a06e447188c309c222fc3548815102e1c8438b87cd0f8a132458c84ae95cf0f5c21848bf810e021416d82ff021222c22c6c6890d16191431188db0bb6235a0dcc58d118e232c59a88e3099e151c2928b3b116222fc46584e10112021435286a90bae0b6c17c8301117222d4576821d11b606e458e88d6917f13840448087102a205c39087170f9a1f1459684b1117602a445c830307820dcc45f4a978b1a231c4658b3511c6138426785470a4a01ac03388d30aea2ce44618b3b11622b9c3548815102e1c8438b87cd0f8a2cb425888bb01522a5c45c4ae78112021c16d82ed15cd2cee270808b010e0214084810305b6026c25887c30f8a1c8438b87cd102e132435583f30bae10da59cc4e1010e021459c458d918e232c59a88e309c2133c2a38525010e0214035806700a201342c688d30aea151437488c316732a2c458810902060b6c04d8a6695170bfc0b886a90b062a2c40c4b358d1a239a550c1ad15412cce0d685a884030a2c1004b1987ae2cba514c69311711c7634688e2899f02ec46388cb0a8e14940438085166622e426788e309c2132c51487cd013602a439088b1102a2c6408544cf918e14942a38b33117202ec46584cf1162138c0548a28899f021c042804d106a133c06883150172042a267c0bb1196))) (q (q (ReplayFast.packedGroup 6 0x20d403c477b90661dea01cc027007100be416802e8ef300743bc4801805629c2024c26b100101160138048803f01f400f403180fa011200fc031003d0116018804480f320bc03c4013802601e2008c01100f1003e00780788037228c00d4871911e006a415c88b0035209e443801a904b21fc00d48239156006a409c89700352016453801a8fd322bc00d47df90f6006a3ecc87500351f5644f801a8f6f226c00d47a790ee006a3d2c88300351e76449801a8ef721c400d406f80de006a036c06d003500fe01f801a807b00f400d40398072006a017c02f00351de6415801a80e301c400d403b8076006a025c79d0095001e3ce80068ecf1e743b340658fbe0192397c8050e5d1c4e40287128e1f204c387476390261d8a393c8130e4d1da641287d88ec320943db475d904a1dea3a9c8250ec11d1e41287468e93208c3bc474590461da23a1c8230e91064e41381928123209c048473b8f4a1cea3a0c7a50ea50f363f483cc8e671fa4399473d8fd21f521e6c7a70799064e3ae819281231d04048473b8e8a0242399c7430121019639e80648e5f1cec032404b8e66012a396c72d00951c4e397804a800f1c4c003470f8e1e001a51ec033147928e601a8a388e430be439040a585e202923fec08915910c7e18f87fc952b0c7c5ca4a59861a29622a1c5dd0a851636372858c8dbf1bcc36f4a8185b62b724f7c4e5156d125601f89ee851f0204147417380fe05ca0bac07f02e90a36040828c8363008c0d840cd806603320ebc03503ad075601a81d487fb00dc1fe43ff806e0ffa1f0c02507c10f7e01283de8087020c24a401f803e010a24bc083092d011600f8044815b00840564a71848e2e72400c089100120a62fc8ad6894f00b45664415807e1052156c08b094d02de01480b6817300a405c42a781120a9a152c08905490aae04482aa84b702241564181810e06020c3c087030d012601c80488313021c0c442338466096a0c1c08703051e4601f879081bb00ec06e40df8076037a071c03b01c5038601d80e083e700f40f941ed807a07b2072c03b01c90aa604482a8837f00ac0df4185810e06120f8c03d03e107d601e81f483df00f40f743f1805a0fc20dec02b037906ee01581ba901f021c54a480d80522e7a2e1c4590b850d960168364900f13a45964801848a0aa23c3c13f0a8a196602e836882f705ec1e1431d891611f434442098d0611fc34540d181a20de44c940d19726231c44580d10bae200418e8b75100e1e1c40682a304120a5c5b18658901b0a5c32780790f1a1b6a3c3c8c7063a2dd4400888b077e264c3288786900f231c18e8b751002222c1dd83bd052e264c3c3c64f00f2054c36d462789ee134a24cc04702150c765c98499131603442eb88c710960c744c789e50bb60a8c4c483bf0c4e0eec18d8786863b0c741dd82a3100d12660688b7b131e12644f24807931a03444c589e50bb2263c347898890032dd45d047cd904e20023d5c14d06651e360ac83328e6b1cd403247318ab21b6a386c26904ce0b1a37ec04b0fbe1cc2106c68308c61a22068c0d1128a083416d831d0636263c47b8b7513261bf427486ab102a20a43e6870c8e171c2c003478797160efa3a8c7df0f551c3636d854716591bf65c089828d7f0a34025870d0f011266379899286e3097c12e82c6841b1bf4151898d053a0a04068894506e21a74496849911ee0b843008b751706231c425868f131e13a4355881d101e20343a8820d0d7e058c1de834900be0fb42d989930c262cf23a8c49911ee2e0c1b8868f131e13a406889450d3a24b417086ab018a205c41387870c022054414878d0596070410c819d05660cec37e829d052e2d2237ec0d1128a0dc434e892d093223dc1708b83018a18045ba83bb07820cec0b18a710d7e1a3c4c746bf89d21aac5408b908933212c5ba804701a225141b8869d125a18045c184c51116231c347898f0d7e0b8c3558817104e1e1c37e8297053a2ddc3a8817b02ee017c03c83ed093210cc2448ba08ea30ef45cd833b01360ad237ec3bb170a087235fc047109627745bc880686e326245ba80d1128a2e0c1b888f70d7e0a04151898d0dfa263c27482ed171e1aaa37ec68d13211afe068894517060dc447b80c516ea0eec1e0833b068a058c49682e10d7e263c27486ab102e205440f882710521fa43c3878d0ea20acc1658b91033a2df235fc0d1128a23dc1dd8345125a0b841e08163068e0cec06288c71096181c37e86bf14e2142c0208a9501e20ce43a88b9d0fd208543c98b8c86e326245ba8b83098a0dc414082a3052e26343fe898f16ee201c3528b8f903a203c40689930db218d45c34b7796ea222c4638b7713252de6286817f02162de41de47fd8c0e144435f4371808e2dd40688945170613141cb88c51112212c1dd83c106760d141a38177125a2e8c5c7898f100e0b8c3528817103a2054413880f10521e1c3fe878d0566067410e82130bf618140e0898b131a0b2c16380cb06e216f25c7c607171d2e8e023888b1096039400a81bd043a084c2fd81f504f62e8636c8992973f025409880b8973b065c0de4b9b808e04025ccc24704512d260e08601043206d45a44b9783320cc25cac0470a220422538c21d043606740e082b314e20b2a5c9c34b13212e46020804711ee031417680f096f3024c5bc4b8f808e) (ReplayFast.packedGroup 6 0xe940e0828104261e9c0fd80f30152308a3a5c009001600344118c23001a002c0048c6b100a1d2c27887f1102e296c5be474b8012002c0068823107e10f4423886d06de0db4635880505ba20cc416801d00ae149434b884b0e962f9c293852910a60cf43ce872b0ac62f144fd4aeb80a60034005800906d61e9443686e30db21b6c2b1856b0ada1d3655b807904ee0ce23a5c83f018a139c21e884702e20b74419801d015203b43a6874b14b62a245098aa315d60ad41648bf1099613342938529067a2fca635c00900160034635443d887a21b25e2cbc50a3531f618d8be898f71aa463ccb31099931de24b858898eb0d04389879898e7179434a885895731be455c4c7189c21aa262ec009001a002c611c69710552fa6014802717d110f6006800b0012308c41143c9879210f2611cc5d0dd2308c36c4c6f8196132a636ca130595319e284810281df00c40774c5d98ba01cc6334c6b8d1a208a633c00b00aa08a46334c2580e63092634ca3b103a27d262ecc5d04ee319e006800b0012208c63287a48eeb072c175877510e931961bc8c6386960cc2630c00d0016002462fc6951045317603c848b18461b6c006800b00121ba44114c338176035c6194c5b85f22f9a62cc4e10961315e284883698ab1b9c36b444d88961134257412798a60e8c09381230961314e096812909612b6e0e08055004e00ac12c81c703a60aa441c8adb10b931462b1879c989f0a143868664989b0024005800d1045312e14b827e9893154c36d4c478ca201e2622c1df06f60b5a621c6e710452da60d78b6898831b944114c3f895a0ada61ec4a5087130ee2f481ad16472c8c3534c398aba291261bc029004e05e40ad8100982f304c60b8184986b02ec0b1810098672f944274c318c9a192c03c4c2f8c0e30b602a80270056086410e826d055130ae5a7886c98530a2c0fe4c278052009c5d8478589c602a43c28b2c97fb06b42f3828b17fa1e841d04c2580ea195a611c379108530865d781af034e307e0558c1d87ba0f6c50d4c1b8906148260cc029004e05dc06981008a231444081458f831206042c78c1782a21b6a60ac1011827054c0c24c11835e169a607c603087127f61fc83fb13f9303627187ec98170f3c20a4c0989c62baa603c33904920da2602c33304920ce2131c663149e1a9a0c8c26303220882601c28b0bd6199a600cb6f150a20225ffc2c917e20dbc39a4bfd8fde169a5fdc3890661204e4698011001e204a5fcc51d0a4604fc22d805e9433069c50c4bf3806e1cac5f94bf78ad6193c3704bf582aa03725f9c475029627ea5f8c2c904ca0b2a5f7c09d05692fb62f486a697d70044009803a97d305fc0854bc18d2e2f025f3c4ef01521fc4506ca0d05692f9627084ca97c7179448d4be18e821f5a5efc5e7167d2f762ad8557171523565ab86628107020c040866680fb01f40d688d497b700dc01984cc97b314c42a7859897af012c3e04bd58c2a16925e9c4f7140d2f4617d817107492f3e0e285bc8c331864332472f8926114c331412b82de04ac2c141758e5e05d25e6c08315912f2e30b872a8eb7146c0ac852082e705cc397c72f0eb52f262e18520978f161c2268582978b11ac2224bc38262025405b4bc18d3627125dfc4f10d51285e2f181cb142e1a9a5dec8b9001e004c00887de977713944d14bb9829615244fd4bb78bba16a25dac0110f4d2ece0088804811f023c2654bb181ae041a5d7c0a309612eb623b84c88e1713ac39a89fb1702299c25783dd07b61ca4050870a975717cc54743d989d61cd44fd8b8114ce029c04f872907b21c2a5d4cb8116f92e9e39a89fb0e721c3c3948b8107b12e9605580a30e521cb43838727038a07fe00f81fe94f313fc53c407d80fa02041014ba384c2099c0fe4ba189d61aa440b8a5b174112d639a89fb0e522e041ee84b497431cd439c89fb0e522e041ec870f173f028c53343d987b212ba5cec0d709fe13525cac4eb0d512e4e05184b2972305a41d14b8f81560ad25c6c153077d2e2e009800f00792e1630f84930cc52e0e24185c2970314a4293872a96fb13b45754b7b91b2227439b44f589ea2de606b84d496ef07240e289fc96eb0a2c1d04aa5954a20525b1c6190e552d26041807f0b0d2cf64678013001e00443ce4b158bba2b7630e8868800f00dc23883ff000e1eca56bc52707ba12ba566cacd05fa0bcc4854acd92220bdc495490d921a0bac17b8926921b242c171890c88fb11f424384369593124c2488736956f056408e4a77938e17a44924a7184ee09ec0cd48af83ce1752455c5f30b95229e01f803b09ad228e0b88584913f121c20a4573924a273c58a89568adf15cc03a856e913701c40368574912f057406f488b87d610c2441c88b1105224e2f385eb13850b9e449890d05ce23b2449c2fb05ca23c2447c8fb018a2522445c88b132e13a447e488b89ca13c447c48879026139442948839372267c273890490ff24cc49784e5127521ee02d811a90ef00fc01e85d490eb17ac353487182e20bec1d348698356169a3e2c5dd0f89006e430801a90a7213c438482b909620aa413c847104d209641f8824904721a4411481390aa204a402c86510091fa643687e88fbf20f43ef47d9906e1f623eac85d0fa91ede42c87b68f4f20e43d347a590861e923cec8530f3920be1b98a7680f3)) (q (ReplayFast.packedGroup 6 0x15e004800d001610f4423812110aa201441f814f109e139416e86a9102a284c410871f009216cc02b8bb9029e213c004800d00161e9421e884702422154402883f09ca0b7435488151426208438f80490b660dac02b8af7103e1f9c55188171512162c41b8833105a014c0148027003a02ec16281030b82058c0c2814d166a160c19989fb06762c145c045b3907e04842c58837087a211c16e80530052009c16480bb0d8e040a02bc83f0b1620dc21e884705ba00a4013836d06e22fc41d280bb18b9012641f814f109e048442a800d0016002440284e5087a211c16e86a9103e1f9c40a8aa31426162c41b82af15d6212c02481f70642015c2d9836d038e0b1a2d9c43d108e20fc16e814f109e048442a84e50d52205c5448b6b171e20545098af7103e1f9c52d8009001a002c3d28833105a00744fd8ba117021cac0e1844d058e0b2c2e0858080af139401480270a922cd461a8be48093053c090883f109e2154006800b00122014272843d108e0b7435488151546284c3d2883900920db416381c103a62b6c42e882300ae151c5ae4049907210f4423883f05ba053c427812110aa00340058009100a1394354881715122bac4258b8f102a284c57b88210e3e2a8c3d28055004e00ac2d982c9058e03240e08bc5184606340e882b310ba0cec2fd8823042e015c2a38b5d00920aa42e9c38b0661015e2fd84c907e6015c2e9838d0e99308e27286a9102a2a8c419882d003a2e842a484c913fa0fd458181d6978b0cf4159866d84720e822d9c14f02422bac21e8847107e0b744278855001a002c004880509ca1aa4425881514262bdc551881d14761e94419882d003a0dac5dc80c9058a170426483f300ae1f544fe8bc50db200b4013802b0c6a1e6c2eb85df0bb610cc43088590cda16ca5e2c855001a002c004880509ca1aa440e8a3b1046003400580090dca006c2ef8a1e80af00b4013800d0016015c00485fb0866208c3ce8bc50ad2159c3a6807903c2174a5e2c6e116ba193c15645c186d61394354881d14760154006800b0012151c263879d0b822174370874d0ca2045c59545c18b8218d43704bb9887a211c41f82dd029e213c090885509ca1aa440b8a89171e20545098af710421c7c5518a5b106620b400e82cb099613345dc85490eae1ce408887b10e762f1425783c714720ffa5e2c833003a15ec5c0833d160b2bf4159473b81461cea575c58b18ad2b2634b83688d8f058c0c28151029a1b1a53dc4e5067e05bc53d414f8b1620dc27f814f0b1620dc06a80270052040c029843d0242304c26a483580aa002c59546c7887a211c41f82dd001a002c00483a306762c120a7c86d001a002c0048c51029d0e7619986e306d1053e626843d0242014c0c2839d0676053c41a439d907e313421e812100a6061442a858b106e211c16e882d001a002c00e8009106a0dac1b6836f15d6053c36d86e1100a1b1c37286350e9a006c3ea8c7313ea205c40e8a8916ae28ec159879b09fe1d2c4258b8f073a1994333824117990e7627589f5103e1f9c40e8a3b106620b400e839d05122b245d0858708ea16ea41ac121107e10f442382dd178a20d41644bc590aa003400580090f2a208434688050d5213ac61148358b1620dc0148027017613fc081474d8c9e311a0a7c055001a002c004836b0f4a053c1984121801200340058823024221b20bcc27d072904862c5883700120034005812110a613ec2ac86e70dae1b6c3a6827d0d1a201461b817901f203545e2859c82f313ec41a8029004e040c26c81790f2130de41f827d0b1620dc004800d0016048442984fb087a211c16e8029004e041c61b80bb00f230c4164864f00361e543ea882113e9048663581208e9b014c006800b00120dac36d86d90f4a15742af85530e9904862c588370a1a048257bc2dd15ed2e3e19f8b8e98bf1bc436b4a7b8d5229ec1d14c5d82c6040a61ec4c5001a002c00480e502aa056c582c3330f490486006800b0012048462f8858829f2d843704121855e10f42c58837098a053c1908be7001a002c00488050b421a845828be71096138441f843d108e0b743548817150a04842d3800d001600242d1861500352c166398b0482432f9c425857702422c1643085a3805a009c3028c3c824320fc21e884705ba13843548817034e06bc40a8aa31426207451d8b57150a2084419882d001a002c00e8009160a1f5452485a30b4a313c1ee83db16a20dbc39c89fb0e1e1cac0518b9f0192048439d45a3835e205c52d8833003a168c30f84af096602ac5f9c7130fb614aa582c1a70c2a10f4423883f05ba138435488151546284c40e8b57102e2a14419882d005a009c00e85a5189e0f6c2fd8439086a123c1f98263099a132423c80c916092f9e006800b001212a462e8822829f00a40138009020e042c0a780e48e9700b401484c28b170024006800b104610f4423883f05ba0034005800918d620143a5885517ce1a5c42580a909de162c40f8a7f17e60dac1cd886d01da1b9c062873110a52fce41f8697109610f442382dd001a002c0048c6b100a1d2c42a858b102a284c16480bb018a214c3ce84f7150d2f9e006800b00122f9c6114bc588fe01e23a5c00d001600246358805107e0abc21e80e70646211c16e8027005613c40b887f1102a207c4108a1314fe1c7c411874b058e) (ReplayFast.packedGroup 6 0x1da404f84b1096603b41ee816b0a5501e6419882d003a01e21e6c055109e318442c800d001600243d385dd163a207451d88151546292440b8a85103e058c419882d003a133454685bb018602fc5bb83db079a18342d24053860600ac193850b02c60c0c423800d001600243d387df0fb202a42e0880900560c9c02a8c6110b217742da850500360a2c029848f0cce18d443688230aa6283a029c053005a009c006843908621ae420a889f00ea20fa282c02d004e129460744538a5a1d2c28285070d3e0c9a02ac05510d90aa622982a88b83318442c81ad14bd01562e088430092318442c800d001600243d385dd0606211c2da816300aa0e242b186bb0db61b843a682d901ae1f645648855160a2a9c19d8b6117f52c160b1800d001600243d08a7d0d5a2194371882295930034005800918852ade27b8854954f003400580090f4e05c443883a305160dac43086bb18621b822e0c009001a002c3ce4303801a002c004830310a6170443646bb8092002c03980db0d75197e06d82d88b830124006800b001217042b1865e8b8300340058009104601240298009169e2adc41788428607318442c800d001600240158049061e201418187df02c60c2c3d38c3b035a2c7440e8a3b0e36176c18684c510da1e74024800d001600242e085690cbf2d3c41145c180920dfc006800b00121e9c06f82d903821d342de81fd0db2197c379886080f3030c05f89fc805700ac006800b0012208c436804906fe2d3c03c815d05a501e6024837f169e1ba416886d904f601e2015c847001a002c0048c6b100a00ac2e0801b185a1e9c0b18c6110b21794356881d16ae2054551804910da2c144278b1b07e6133455380bb10ba0b4c2048ac89637003400580091636006a582c00d0016002400d828b18c221642f2802d004e2c14630885900920034005800907e6101c2058ac90faa0b440e08a8c96370a2c63088590bca00b40138b058866123c30a86688b8317044214ac995920122553c16318c2216402484cd151a02ec5534835838208622e0c049189a21b41c486e505a61b6436d815d1861015e0b880ec80570034005800900ae058c006800b001231ac40285d70d5a207438d881715122a145f3884b108e00ac43085c10c0a20e2388ca5b096517062eb8c6110b200340058009035a17cc3ea8bb707ba0aa61ed8c6110b206b4419882d003a0adc5b580a9174900ae0b1800d0016002463588050bae1ab440b8a8518c221640158b3f0f4d00ae32e8163001a002c0048c6b100a175c356881d1476012401587d50b822e24168402b80920154013802b05511b1e1428bcc8b130e243d243b78dca1b6a105c6971045058e006800b00121b1c4158691100a1a7c3ef816305e6211a0b1c00d00160024363882b0d22201434f87df05f220dc2848c6110b2003400580090d8e20ac3488805160a1f542ed8b1d103a28ec16d869f0fbe0bdc41c802700560be441b8835076e084c0e085bf07e6207c3f3871110aa00b4014810b0e96058c292820b0b110ede0148027076e2d12582c2db001a002c00486c710561a44402869f0fbe0bdc41c804917722dc241ac00d00160024363882b0d22201434f87df05f220dc6308859163a207c3f385090012003400586c710561a4440282db0d3e1f7c17b883905f220dc3888855009200a4013810b0e96058c29285830a8e2b0443647118a0e31f2280c0490a02309a363c00b0012003416d871110ca1a4c3ef804910da1b1c413837f0dde0b4c41a87d905ea20e4582815d0db520d602482db0016003400486c7104e0dfc16886ef18322c1436c874d80161d3441a4b0580920b6c005800d00121b1c413837f05a21bbc0ef86db0db201e624580788d8f002c004800d05b61a4c3ef82ef05e220e441b8607063e1bac3634aef8a8e1b6a388caef05b6318442c8049004e00ac58e885d0e2220e40f18b1b04311c46630871110b12bbe006800b00122bbc5828837102a2a8c16d804916562ee61bf886c965700340058009104601245958c330a8e30aa595c2d300912c16006800b00120be402b42a983c62dc4154821295df211c179805780ae20f2575c48508890aa613782a895b71b8433786da950f035c27d8a8695930e3c1c88078910f0b6418680de907f06042ce41ef84f207ba41ac27b03dd1b1e3778c2c8d7707bc16c45b38b6601222e0c04910da16ce1c488428b171bcc1bf86d88a231374006800b0012213c44384e918fa20da21ec76b03a90996132825d07410e762c4846f092d054634c883c829f058c577412189c62cb2024c049107a0034005800900af1a64411404990da053c090858b106e0abc21e8029004e003400580090f4a012402b8151071a0e720a8c511087a0abc0908009001a002c3d2804900ae162c41b8029004e16cc0818151020116ce28880730012003400587a502aa20d20a8c6bb02a21b6a288c43d055e0484004800d00161e940248057029e162c41b8029004e0e76072851082a30154005807302b22caa02bc05500a606140a8814d073a305a024c009001a002c3d2883f029e213c09088550b1620dc21e884705ba0abc02a80530052009c40284e50d5220544108a130e3e01242d9836b00ae20ac2e08103030a053456483328b830124004800d0016015c415874b087a053c42782af00aa014c61e86cb06d1)))) (q (q (q (ReplayFast.packedGroup 6 0x20e65eb8496906f1ef424b48338a8e146c59e482d823214823e2c2df0f891f8e0858109012603923edc437181610e23cfc2a30d050d3e1a8833083ff205450982cb019203141638147103a28ec38d85bd0e1a27f439a81a10e4607fa0f7c2d503de0b4a1a6c34d069e017a3cec5e50d491dce4ff85ba8ed30114219474d851621d4527866488cf119c09f805e8e97129428185948e4b0e0c36d47118dd21b8e32886bd87021b6235dc8bb0022003c00988248b57009401185aa8d7327c45208b088cfb306c28e462589be02ac2e08a9d0961183616e82c68b8305bc29485828b6704f405b41fb8dce07ea2c6c58d15c5168e14487368b230f1c264400980122fe22c4c00917b915060048bea8a2300245c5406f801201ba285c009113501b6004806c8077002401d4071801201c201ec0090079141600488a6807f002401f4501801221da255c0090c49114e0048540881b002456743cd80122a0a187c00914c90c0e0048a2680bf002402f42a9815205c402a80f317521c94018428787e61384045808514b612cc105c3d7065210c20fdc08b010e2c920b5cc210961058e46a881c82a304cc08d413b8276060a0a7c2e316721a9a078c3dd07b62862014c02b0052014c0784145899a11d426540298b4e21a401440f196ee27ec0fe823d0e55014e0e48ba30b79012606184cb028a03b2016c4cb029e03b2015c1ab0053068450d4027835a0ada00ec30b06e62dc2006c1a7056d002e55584b280130124006800b00120074015883d004e0c2418388050fb213bc34f882a804f00ac41e801d09ba01240148027001a002c00486930d3e201442584ef09c220dc5d888528057007426e802d05b6014c43280f1106e1a44425802b10aa2fa442382ef1072168c61740f181e2213c0298865001a002c00484e30d2220aa078c05310ca0b6c26e800d00160024348850110961f6401582f505e2215441c840d104d014e16d84dd009200a4013800d0016002417982f705f2209c41c883717621442016c01d09ba01240168029004e0034005800902d631ac40284ef09d6138441b885510a6035c081805310ba102c26c85910861014e6308859001a002c0048c6b100a00740b584ef106e012426e84e110a6309c18887a70bd206b43538817150a17042558bb680570124006800b001213b426f883710a60c54280401d90da0024006800b00921e94029885d071200744308c4114e50076004800d0016318442c80490056007441b83070fbe0c443d38315100a058c2f480ef8d5a205c5428b3e817f1b9436c401d801a002c0048823003a054204fc5e90d590076004800d0016007407840798bca1ab200ecc6110b200ac0b18049001a002c00480a9003a209c187830b100a1e9c2f481ad14c500760548c6110b20abc073805310ba00ac0b1802d004e00340058009072e007419e80550f122a24518879f102e01e43d38327050e21c442a850b0bee10e4252809f0035007600e839700560abc07381f718d60c9a04fcc6117be216200ec05310ba058c41c8079102e207c53f801c80f300340058009009200ac189880502c61aa200ec8390152318442c8833005a009c006800b003a002454482b7171e069c38883dd07b61cac03c87250bf6214c018840b01e610d40b88ab680a70024006800b009200ac02983050fbe0c0c4238313100a0c443ec8be71096318442c816303ee2c7440b881f14fe2a240548055171e299c3888c6110b220cc00e83dd0e561c4c39287db006203cc0b8852a80f320cc416801d0e521cac3838725017e03ba02ac33d035e0ae2029c055109e003400580090f4e0c0c4238c6110b200b4013805310aa05ac254809f03f6201458e8817102a207c5428aa30fce01e43ec851302e2082c2648ac30b0d082e00680090016318442c87a700aa05ac0fd8805163a027c40b8a8500f21f6425480530a2616d401680270a8e21b41e683f3086210d4304867d0ce21b5a0fdc055109e05ac0298855001a002c00487a70606211c015816300920c2418a87df0fb202a40b885c10f9e1f8c0fd882310da16cc3718aee83f700ac01680270992161c1f9848f08621af4219416b8012003400580f1841620aa029c00d00160024029879c813f318442c85dd0056058c024800d001600243b9871b103a1ab44328309062a1f7c3ec80a90b8101e66308859001a002c00487a70bba0c0c423802b02c6012418a8307100a1f7c58e8c3b035a205c5db8a890551014e6308859001a002c00487a70bba0c0c423802b02c60124229884b00a60c5418388050fbe2c7461d81ad102e20745428a890e360aa45db405380aa213c63088590aee003400580090f4e177418188470056058c02487d900a60c244028b1d102e2074542871b14760f3404f85bd0c6a03c40b580790342169c0fe861305020a2c43084a50d0e1bdc411416b8c6a18fc43688610aa6317a078cc6110b2003400580090f4e1774015804900a60c244028b1d103a15dc3ec809f00aa213c51d85bd0c6a205455180f10995059614381ab03f903c62a38049001a002c004886d0b121b8204fc3cd00aa213c6308859001a002c00487a70bba2c7440e8a3b102a2a8c52488210e3e207c53f881714b60c0c42381630392071403c84cb013e05940a580f103f60e9204fc1c9038a01e46308859106620b400e89fb13fa) (ReplayFast.packedGroup 6 0x4400780130fa903a60268011001e004c41340e7957a024e026800f00260044280408b92aa1a344a94089809a21ca042c0110a21013602688d70d2a239a03dc2dd056501ae0b48b0080d30e24168406781ae0c1c16a4051802e046a027c5ed0b990136473868d11ce039c458804d009e1a5c1948092809f1a64473404d91c6013c475804d11ce1ba4461884f102e2a1437288df01ce22c4034806700d6014445d830706222ef459f88b480a3239c2e382c311c6013c475804d11ce1ba4461884f103a28ec40b8a850dca237c2d0808b010a0abc190807b065201442fd88db011216941eb8637146e10c2044c8eb009a239c3728b0680a3022c0428051102101ee34b88e680f31424261404f91c623ac2d08b0c809b238c475804d0bae17942c6820a809b239c4718699009a22d434b88c700d601a40338bbd05ea237c0fd88d311d62a0427580ee809b1a6407388b1009a0c6c18488eb00d601a40338bbd15020bd446f86a7102e2a2446185a101d22e3c02786cd06760ad430a8078809f168402780510c6101e60fd88d309d62a14437807b1062028c03c808701e22ad2043ca5b095d01e625685a4809b23ac035806900ce1a645de8a8103f6234c17a88df010e013434b88c7011213ac40b807881ef076c168408991d6026c035806900ce2ef454080e71162231c04984ff01ee232c16a81c103c6236c1438a8c809b026c035806900ce2ef40448085009a1a9c40b8a89056e067410e82130bf61a5c0fa80150171021e475806b00d2019c34c8bbd150207ec46982f511be168407480e71162021c0428b9b021602ec26e84ff00f2232c40e881516ae2a8c0a284cb0a8e152c59e83d901ca025c28e43d991d62a040fd88d305ea237c56f86d70db6230c31a836b0c2a2e143328a7b10c10bd64758a2503f6234c17a84eb06131a5c46342f58d4a205c40e8815150a28ec55185b50d2e1684074808b01120214034806700d6014434c8329177a0f641f982f5080616ec1f8863508721a1c302861306110f660458085086e10c430283d7166622d2105c3d911bd039e473820b1462207407388db03f6234c38e84f11639082e47386970b42239c07481fb11a6231c276820b11be23ac47386e501ce236c34688e3099e176c35588171512022c04284e70b4a0ca41eb84390c0a22d42a185c78d3222e2273c8eb0dca01a4033806b0c262b9436686050d320cec45a8bbd035a21621ecc5a10ff90c262a188b48417239c38e80e711b6176404580850612185410585a4861307ec46980e711b613c458e881d1476176441f42f587e601a4033806b1196105426483d31065039e0fd88d305ea238c07385fb0be622d446f830111aa205c542830909ce238a184c1fb11a60bd447180e70bf622d418085f311be235440a8a1307b2102c2e388cb06122bec45d40e785ea238c3b688eb01ce16840fd88d30116021457688690c8a21d217ac2f5145121a60fd808b010a01442e58a8f080a144c1f8843885eb1db447585a103f6234c045808510d2238c17c82f5116a17ec57f887591be179446a8615102e2a142d2832916b121a62d0808b010a01442fb8329102321d421c42f585ea07ec469876d118e13b42f488688edb23ac0fd88d300d2019c035869111c613c43b683091022078c45a85e90d3e2ef4434ca51035a23ac0458089167e169c46f86130c8a21a23b6c69111c60f6445d876d11362864636881494331db40fd8bbf11a5233e3748392917f06342d3486596060752414c37f15a1204616d830105fe22d4461837f16e10f660e083d911760c2618488e310ca07ec46988eb114e237c18488e309e2235440b8815150a2a8c40888bf01762c2c16c481191d6229c273c8df011602141948ae716110c2647588a711be07ec469806900ce01ac5a388290bee230c45a85cd0516179c31a86150cca202c40887ef0e3e2f441b582d106122cfc5de43d991d6070445388df03f6234c3b688cf07b21e4c3ca873d104223544718b190bee232c2e884e7117d23562788078919f23ac3b681c1114e237c0fd88d3018a226c46588c708162c6427685d10baa238c2eb85fb0c6a01e445a881d0c2a212c5ab8b1e87b31db41ec48bf87e6102c26688ca8edb0b841768b3711710f6647581c1114e237c2da81fb11a62fc446788c709da235447188bf0bca01e440b881d102a296c5ab8aa307b2232c20585d10baa17ec31a88b503f22e1a1ecc18d03f6234c276886f00f620c45f281450a961ce41ec876d0356075a46ac5a10116021402885f70ba210141f883290871233e47588a711be233c34888e30116021419486b907ae10e42fd88b5035a1a7c45c48cf917e1a4447148bf91d6229c46f81fb11a613c4425c5e51095229e3228aba913702ec0628a2b119521de3d683de8ea31d443c14875886e0f3c1f841ef81be07ba438c1bf0335213e0fd88d30d4e1a9426e84e5109d21b617e8bec90d317cc34241fb83f6239a432cae915d9024e0438085009a042c084809301712186437807b1062168e14285a290bb066419c485981520ae239fc30b16e111e623c8bac8a9b1cfc2a6446f88de11e433141fb83f623aa42ac28b074d07ee033806900d621540fd8b3c90ab14c4467484f85d222fc17f8b431195212e30a8ab4908f08f41d048438d4a29042d4483f87e62d0241ec119066d)) (q (ReplayFast.packedGroup 6 0x191c46ac4090b9d234e0268085001e004c008803f0b9d232e32288a70b96102404448c78bb6169238bc3110e2d230e02685390a6a017a45dc2f313e922e627086a4916b09440de48b1809a004c5d94819809a159c2b4881891370a1c39548758db2171c16c4873809a156439886d7071a1e44269434d809a0d3241cc581025620e2437c36b0dc121a626984db09fe03723cbc04d00262ed238ec04d05aa174438e85cc8f1b12142918a4d0a36177609a86b08733253c4a5895315c2254216fc38b066209dc370423b82be1e32029c2df039617740d685a90fd61fd44ff8a130eee1e2c2de85bf058e0b2c02981fd05660adc23b814704760e6409487350f2d218600b801507e201740de48598bca2c8a3d2c04d0022003c00987a4909f0ba45a845f98bf2173241fc5fb148d20ce06c82d89023194437046b182aa1ac23e8c15f02ae14723bac12f0b351d7e08983368ca7181432941a1927e028605088330ace24c2087c047042502863ba893b127a1a5c34a892d126a068449b85db021e20fc49387d112562784353875f103a1b5c5ab86e70dca24cc49c80a105c2185424886628ebf2044087c1a1127a1a5449a8697125a1dd449d846b148a213c495810f014324e449b88b7107621e417080a0821f249c1c48928814318542ed82e9099e27d435c8817103a207c1ee83db150a2d5c51d85a70cca1e6c2dd8239050a06c43af87650f5e1cd438386fd07fa032c08780a10e65213e1bc8928834324f40d0892b0dd20e0c1c086d70c9e2ef2408c27d10222ef241fc391071e2ef20d0c1a1106720445de838b125120461c68928834324f45ae893906d601dc32786d70dce24cc408877512761a5c4968695126a179459d88210e3e207438d8b57102e296c2358397116e20ec43c884b0c2a10242e585d50bf60704566890b051605945b781a1074a18ec0b4870a9063072c0e881b0904f1ca462787348b3b05fc2ce481192661dd449d84dd09e221fc26a88ef09a603542038bbc8ffb192c36b47e5808e10c23eac2950d0d1f461c1838117791f160ef8ad08f27057c2e685cb090e02223c2c195189606fa3bac6930d1a24f23b8c963035a243a3a0c5230a3604d408d473d80b21512358c097023511f602686db0e3a1b5a230c04d001e150220cc6570dc10b8649c8637126d022e20c841f08d100b63468691005a0b8437589cd01161abc35886ef13a626bc230868f062a2714349842f087211f424083d3082a135427e851d02aa025c35a8039088a016c02e811b06d21cf227ec45b088911f61f989cd0bb225fc4dd893d1322148c28d85250f0e04d427e850f134218dc30a8b4103721fe41ed8a5b08f913f627e84d50806055404b86b5023600e439ec38b0d67089c19844fd87e627342ec89a1082a0f1423e87c313fe2d0223ec4df0082176447288a910ce2df42588a9f175e241c05580f1008e248c14582ef04061dc44ff8aa30b7e1324524854b0795118622b85230a3604d4230854488af11ec22b82ac862b0d94291851b026a11942a2408b8d1a1bac37786b10d661abc369873d0a8e1a3c34689c513a617644bf89bb0d2624f434889911342137c04580bb02ba132c3e787d30fae1f4452d8a890e361d043f285c100ae241c23e8315030a04e409784f9866625aa23ec2dd05de255449182d1008e077c23e86b4862b0c5404d84990216248c0208aa0862b05744d084df11ca22a443384b10966003402a852707b626bc01387290ace248c38386b5011a0394062c1df05a1015e05482f100ad022e346868f138a1a444c889bb13a6151c26f897f0d2624f435182d301160b7431b8a23135e248c2b48187152a241c06280a902e22cb45f080ec830f06140c3813715510b8634682e1062a1b6436d848b0c9a1ad42b489ae862b1a3418a86d704fa192c18fc7d50d690c560af83150d6a159c4d74315903625aa170c68f0d1a27144e689d30d2624f434889910d46185417086d90db6151c245865704ee09ec27c89a1062a022c18f868d06760cc44b5431f8612241c18f87c5124513e639e86da85c31a3c34689c513a6273401689bb0d2624f434889910d460b8404584f9134213f428786b70dae1cf62b189ae8d6f09f432b450f8ad61db227cc36b09f225fc1bc896a89f318dc27c8907063e288c49144f985ba137c06280a902e228bc58780ec805b1a344e6868f138a1a4c49e869113221bb427c89a10eea0dac35b86d70c6a09f43fe86b508d6192c23f89d3005a2554170c38912d500b62ec88e51152219c01689070a1e16740bf897f05ba0b843f589ff142616ec1fc8b5085c32f7c3c2402d818a02a427182e1145e1e3c3c98a5b14fe1cf4258852500591ff634687d5871a25aa35bc68d0d6d1e1618f89228eeb1a3437686db0d6f154c4d746b5809a0044009800f10450c5602686910d1e0b4416c83130d6e1ad418a8045112e005c20a8435086e117c1f844f98dda13e4398476d880e134a27cc04d09f2156426a86d709a61c760ad87908cab011c10e4653808e086a2e3c27b010b0134042458d85c228ba288c61d1821139e32980770ca900ae1778bfc8047008c01540f1804603c2267c5e30ee90f6601b89fc879700d45bb432985ee30ea184c2e10f0905ce03f817285eb216c5bd428785de2daa003c3cb000d082e1858c4483f7025c5fa40ef809a) (ReplayFast.packedGroup 6 0x1a340d089e10262105c2eb86f70aea0ebc05d842709ad27864f0895305ba25f24f0c9e113d10ebe4c989bd13b2255c50a8b3a80a301445ba896c87530ebc1d486cc96eb0d9433e8b2316d7148443dc013001e21ec1f84b618df21a1a028c3650a4225ac28d805112d92d164d189d90266290445c4133938e275458489d880a301cc1c086d30d9a1a641b0813300a20fc2098c9d9168a24fa04ac095026121c64c88b3b137517fe4c888b9134104de43881370bfe2d64008838b098121c609b8b5910e200425acc15f02ae2d625a8c28b12ed21c62ff887109812d164e389d512ae0b8c35c4b03968a2712438c13703e609d413c80730bfe00541b583d70bae170c2f7851b023604c409785530ac60394213842902061a7c34881a11106066c581819d150a16a45e045ff826e17fc43885b116a2004408b815f16b3170c28f4b5184f22d1e113819a96870e2c1c6801090e317fc09b801907ae0fc41b2805d0a36057c0088089044e0e2c5a1860713b61a644384b458c2a274a5a1c15f00220e141c58375044e02244ed8699033606fc3028b38967f153c290870306561b3259ccb2513b12cce1958520964b271c4c089d512ae0ba435c4ae3924a21b44c045ff8b5e00641f8836500b617fa514cae3132517fe2ff867d82be055c28f45ff802a17fa0f9c391071e004209bc13703e61302098c131023507ce09b81f300ee01d400a836b07ae175c2b3851b0cfa1204242847b02360164098812f0d2e109c21483ef09a6165c34f8691127a1b5c5928b3314521c1430483af0932220c5818a8513ae2cde4e28b0913a52cce11585d70c0a1bcc0df839303360b3c633888313ae27143808922964b00542eb85f316420394633888316062a144b389d71612271209bc5af1649002e00586a48213041c084813701711fb64c689390fda240a514c37f14512cae213841709a52c960f9807506ca005400c83f100b617fe08d852083e716bc2ff860303e50a9648686a683e717fc152869703e6130634b89da83e719f4089807700ea175c1c485671646120423d8427085217cc30284d303e6130458fc6f10b29130600a838901ca0de4197836b07ae061434f84c1127a066c633819d11062c0c58f8a850b52270c48d894d121a285a152c5ff0c0617fc2fe85ff00320f5c2eb83f106ca017422f85f30c0a0a92585cb0b127d2c8e2b3851a854b01dc290851b065e15842a8856709162774152819b033a276442189c6854b07cc1b982a50d322c2c0d04b1f9396247438089be9617276449289c70e0306b442142a5854a1c043434053938a22a447289cd12462554029893c8bff2c2c2ff8b1b8d1a276a585c5af16152c6648f89c113a20ca449c4b0b96161a5c2ff89da961f26f45dd89d8961717fc00c83d707e20d9402d842708522c2a586c84b13892c2e00a836b0bae146c29085610aa20cac4ee899313b61a6436680b903421c0c1d883af06e6042c583c9091606296c3f64b018d32276a577c99f13322c244ce45ff8032159c5778b010bfe00642b38aef16021a442b383650a352bbe28d843f15dd2c062d78b00960b0bcc50b4b0196020cac33e4b019602159c28d84850dad2c0e3c788170d4a254c482858d133d2bfe57f893a9603159c1bc838900ea0054382851b087e120423d83650cfa140c269869f098210a419781130b2e039402f8181020e0c84108820f04ad2bfe4938939126a278435c4aef8d2e2bb62d783f085ab0b6c17182d50d752ba651c82c695cf055404b80e495cb176c2de8a550d4d2b8e27584e1137a153c4d141c98392190c2de4adf8ab6155c532c01114c928fe14b837b078111de15185f504350d76181835d0a7a14c44178373022e0eec1df830d030507fe0e5881d147616f423b8815142607fc16582c70e1a0ff40a38a3e8bdf19f45e441ed8b9617542f781ec95a3253430a8950959f0bf45ba4ac98be6173a561cbdf0c2a3002124c159067208ec1248228950707ac16c8a8309a222ba55ec2cf0ba92aee1c887a4817f193405f476d89e61db255bc1df05b12aae0d3870695530e3c1c88012954f077c16b4a9f86222a7a46ac5fb11a92a862fd821491ab193c46a4a9f8722034c16b4a9d882200fa541c65f05b220cc5158a830075197e1c8865e952b1ec43964a8388221752540c26f0d0d299600780130fd1298e323864908c1297e2b680db0b92136a182c30516e12946009800f0022214a527c2450451291e18280c4946f07ac1c782d09457193c328846094531c1436b4a278582040409c8184944b0e243704a238bb60b8c3554a1b89c231e445c48f590361b6432584608cf3078c16a43598cfe19e412b435786b20d5c02f42ed85da23d417488f085db0bfc176894294332bd45e643ab87561b542cd49fd8ca21b621a4c349068e017a4fac35506a6017a4a7c38900d21b8416c8311112d23ae1b982d0908f090c423466d847e19b2473c2250661119e233891b0bc626fa233c5db0bd22472026c04d08cd1da60268768801301340044589809a16222a0c04d0a8100460268010801f01340074013809a004a255c04d0955114e0268452881b013420643cd809a0f32187c04d061d0c0e0268302892b013424a4045809a01123c8c04d0f21017e026805e91c7237c4e2868d1385237e34a868f13ad236e2ed81af0b4e090c15948d78be6))) (q (q (ReplayFast.packedGroup 6 0x159c53886568e0320143ef87b70e021e9a103c20704fd0b5600d82d50d71129e253892296532714491832912791f263e488488fb3040c3ec42bb8d3e2e2c21386930575289e58189c50b4a2a144048923139a274c5ea897e85771a6415d89da90e300440f28b46857716bc028809517ae175c1eb8699105a2f845f388230852105c5918b51174a004411383310a360afc0ce82ba857f27144ee884313ad0aee1a28547002227745a381e501ca0afc15d8a2713ae25544d08871120e2ca440a4be78b5e1a6420b85d713b62e945b54be197ae1a644ed85530a352d1e5a3801097bb045c35a4b1f8aa62c7a5ebc5af06c92ed65da80de812b25ac346809497ab18dc5b74bd18dda31225e4c54f0a35051e0a389fa977f0b4407a82d89777021423082d69773025c01d4bb582ba055428f42938526095a5b0c93f05e6260204ac5af0129199e28e85210ace170a11ec667047a198a271cb61133e263c271890496c32d844c184e911ed21564bc885512392d462b4805115b5292e525883a9137226c4fd4a0d96922342430c3bb077e0c6c407467f8b8628542b386dc86b32d4448d432b812622bc280409592d60cac04a80750b861d6a116ca0d0d4d02564b5832b0cfe02542a9896c82172d144c9409592d60cac33f835900a2025430484290d2e0fc41b2805b0a4225b408d869707ae159c2b1810b0d321504430869905ce1ba414b86d904f608b41094bb386122412173cb550751096e35c8988812b25ac34b809512d60cac1ac83d70bae0fc41b284171326016c21385210d62135c5a2422d85b60ea204ac96b065619fc1ac80510ace170c29080950d2e105c1eb83f110f6016c02e8427085217ec38886510d62096c0c288af020608b413f81eb0d320b9c1d448f185c60be44784bb18366066a083cc67020e0c6c0c245418a820ebe0ef82d105b20c441d74bad8ca22e8e0f085d496eb1b8450a851a96d70f5c1b2851b0aa627744eb86a5102e2cde5428b3696ab278457f4a15890a170a365c29504fd025628d80950a410d661ac896c812b056404a467f8a361a5c1b24541801e150404282d88a0b26e448284ed131d13664b1867f0b51129e0d6893c86b301444b5832b0d2e2b6c05f83650ad2159c5b5432b8a6e129a137c29b0d0d04d62b385690d69042e007811a80a32e8c1f386cb174628541e8810b00a211943018607163600641c5837904de0aac2918135065e0cac02f82570d2606ea085cba307ce2e8c1f28051084e10940858ba3079e0f44365852507ae175c50a83590a6213645aa84e70a0a1fcc5ba8375002615842464b7586060d4c1ca827509a6145419b4505870a14145ba4b55974a1fce4ee85338fe62d544c4898f1612263226cc5d709b214cc5bac9dd13262d563f98aef14622ccc5ea89d08ce72774585453396ea134a26cc38b0026159c327848c86b31b2c5d18a1500a21194213842502160f3c1e8852507ae0d6418a853300be276c291832b065e175c1c58ba50026123431a864f0c121a840db825705022c0c26c898913322ccc4e144d98b4a2a14404866513a50d664ed826f8716159c009410b97460f9408541ef929a0b8c49a410b97621b2c028830306a614f429886050be610a4213842517460f3c1e8801907ae2854085837516aa004c34c848b0376148c197835882170d4c5d685d704de13641ca8019002e0e1c0c286990172042c19381ee84df09d41378257033a27644e389bd132613ac421435986b2095c5408673091a004a5d8c6cb17460f441e7842513b62eb61c5838d0026159c325848c942b057c50a44d98a0a0e540ad815f09b114161c384d30ac200442824ba98ac62e943c886d68b1b268449e89550b1a241a5d1c051097a2e8a5d2c56309a52e8e0288b8b8b5e129a5c4c15b08c1285e1758a1696f714cc02f4b7582be1584044801304fa1752365c5af0d952d8627784e111f1167637a859c96b327144dd89a109ca210a173cacd05ce25f2540c27d15011b2e02886cb0a6e25aa50ac07502ae170c29146cb80a20f5c1b284a7002e28544b585230bae1b2c4b64b5585422d82365c15f0a620c0c29285630ace004c13a826f0d96095c0ce868d13ba1fcc2d48a3193122d544e147f38fe628c452e881d0d4a12bc4c74b3f932226844eb8b3389c22d5250ac13502ae046a285c2e90d4d01462d78050890728cc59f851a8763003c241882c859b2b34353410b82060b34085413780ee0e4a028c05116661a5c09b837913b504de0288b33026e17bc08c8b3f0d2e0ec45ac8a150a160e5250ac38b14292d661c489da967f170c1e8807096670144583c69712d519fe3b889288cfb255c171893e8a0b1584009800f0a09142e1f2806e876301d45ac43af812e037a1d4c96312d21ae44b3405186ca01445ba8b330d5e01441b28b750a362ccc3698699075e19f409b836b07ae175c33f8993167e0dcc1d486fb076206842908119101a142c009856115ce277458384270209142e28584270a092cfe28d8b330da62cfc5a2467f80a20d945ba851b16661b4c34c81370cfe1bdc5bd8521065e0cac08983e30c0a017c5bec1bb04ad2dee1b284270a420464282850a96672ccc3664b77801e006a5bac3af13b60d9433e8a1596461ad24f4c1cb143d0ebe02883650cfa0dac1eb807706ea0e2c1c285210a360cac4ed86990d9a) (ReplayFast.packedGroup 6 0xb441868bb487c70e341c4838b001e0f8a20bc44510590fc6089836887d30f5403743e386d60e2c1c683d0857f0afc59143d18d7603bc4588a170f2d0f3e2b387fc86cb0ccc28a8ada86a70ce413f81170021083e08c820f14650d1628e851b0226110402f43359682274a18cc11914663014199852311860b5409f845b0a890026602800906650c262cd842b0b310b9e502807085af003c45842d58a5e2dea15fc44300e10a46221801284b7017439e420f8a46116c1a681bf86660cdc13a82288173273449189d712fe2554582893c812b09441b44051837e17dc04a80b90a4a01441eb85d705222b6c10785310a6e096c59587f285772f7429142918172276c29b8531037e025429283d70bae096c20b84270be6134c3f9425b8bda06fe0df868d057506fe12d85af0172025415d8531084e105c292805107ae175c0df8ba513ba2b6c29941bf92da096c2d78365017211941f880950576148c1818425082e01441a98117057e1824273848d00260a440df42bf84b616bc05c8095057614c4213841707ae175c302869909a619ca15dc25b0b5e0254028820f13b62f4418a420f80a202e412d85af012a0c5420b89db041e0a4e39885931749096e25e80b883d7093413f41bb8e0a1b6a0a8c3490669025604a868d02a2014404a8bd10172145423281bb0a8a04fc27c41518172145402889db060630144b6409583d6158c02880b90a2a096c1818151012907ae05c825b0a6206ec4ee82930a4a0f5c2eb81eb0a6505460a8896d052b0d4c4f64293852a02e412d83030a2a014414942958172096c18180950ace15a43728425002619343ea429392da0d4c199425b84b6158c4ed425b817206ec107c52507ae175c59f41eb87ce02520ddc3e5012b02e4028809508ca2bb4085c515180a230a084c225067102e608483d101721a3428d810b12d505462b085650025042e084810b017205441f3860707ae175c2fb8a2682a304241e8852102261d6c05c805113b6159c3778013041e181c0f5801903760f8c0a8420f868a0c64103c33104d60eea0f5c5b107d205461a4820700bd042e30180b982120f4405c851a82070c9c16940b982120f3c1e8801700a20f5c05c81030a421d6c0a886cd0d2e16bc34c810b12da159c2b186e90d9e21ec10785d503d60b9a107c6090a820b9a085c6e512d9040e4b580b982120f44290811304b61a6400b8697017216bc3ad8547079e006402883d70bae042c2b385630aa6004c05f82930ca21c445d685d5182606ec139826d03d6109c21483e30206083c02f4293817e18241f1805f06a60a4436686cf037d042e08483e30215084649681ad1225042e08483d10a42044c12d86970b5e1d6c02883d70bae017c1a983310446004c2b0810b04b616bc34c83d70bae1a5c302821084b704242eb89db0ac60f9c12d83e516d5096e08483d10a42044c4ed85630aa61d6c2b3801307ce0f5c2eb83e5057e06741f1805f04460a5412b834d0d41083e19d8256840f088c14941bf8446081c12b41b385d20bac4884135852e06ca084c109026a146c2d7869106c904d6084868d012a04d45c1875b02120aec028820f13b6159c008825b0b5e17dc35787a704a2181c0df425b8dd6206a107cb83105a208a09ac109012a014434681350906239c22c4135970620b43ad89db0ace208c35980108213042430281348367076413f4135841e06cc09a85af05760f5c2eb8697042327645148b0a841f04d44ed41b3826a025416b8051036504262d78135012a0b5c15d805107ae175c0d98b830eb6276c084869706622e5c4c98801168e15845a24109812a014415d82d50b5e0b5c09a81b31706148408980150bae1d6c4ed835300be0fac05c834b065a0cec2a384170852109c273860907ae04240c282110206158426b801103f6076424c820f168d040e4ee81028423076c168820f0335042600a80b90a8e175c2a8854f002215040ec8ae704fe084408484e30302040a0d9cb3908b104d60d9860503660254333811705ae16bc16a82bb00a2109412d8567026a02fc00841358cce044c1eb81350c9a089c198826f06d20a5413f81e500a509be32686f304dd096e0288b74836702543338113022e0b5c00a85af05aa0aec02883d70bae18242138429082e2e945ba85470ace154c008822706620cec0d9835318ca017c0c283eb017227742a0810395ce2bfc5aa810304b6263c4a98bb3133d096e353881714b61fb412d8c5b0d7223fa0d9c667022e2dd42b3801103b2044c5b583eb00be06cc5a842d7812a120c5c1882d0fd202542d7805109062e0c416880505761f7c16b8bd70a42044c038806f007200ec3ad85470ac6154c42981350dca1b3434b887506760d2c41580b9104a0c240c284270fb12f5e2418b83105a20143db83d70d72006a22cc51b0a3a1164089805e85af00ec01e82db05c60b5c4124b8b822e0ce216ac5f305a92c86253884285ab17b404a82bb00a22c842f7811702320b543f485ef02260fac02f8b39844a0cc41a989da85ab0f5c5ba8567082e0b54008865106550b562b382d4964317b404a82bb00a20f5c1f88365082e01742fd882d0eb6146c0df8b8b0fd22f5424589db0baa2c845cb834b16712f565a381e700212e2e2b382d5168e171419542d5900a1f7c01e803b00de0b543db4b51844a066a3d3c6db0db2)) (q (ReplayFast.packedGroup 6 0x2a145448a3b15461f9c2cc8605159a219c4e689c512fe26444dd893d134213e44918b21004e144452484ad107104ae0e281b30dca1bc42eb8213102e205440f8a8515122a8c3f386050952271456685630a8e219c472897f137624f44d08923094e1444272832916b2186c2c883df0f5a012c19f812b057106ce0e286e50cde1bc404084d90d3e06cc2c289c5038a207451d86050cde289437285d710ce22a447289cd12fe26844aa892305d2072c2df83f903fd16165128a3516fe109c1c58461080e21a400a8a3304b6083a26cc1c501021b9433786050bae0d8205cc36b01710d8651282cd103a28ec4e289cd127a25544918a0b0c160ca2040c1c50b0a25ac04085530a620d82040c1c50b0a25ac34b847d0c0a19ac2a385630bae1a5c32e8699159a1a9440f87e70b322054551881d1476205c5448a8512c62104440896512b225844ae895b0102243c49484d90b822c4c524861d0392009c25687a68cd707142c2896b148a163c1b083030d3208c430286970bae11f436b8adb0c6a19341b58acd0d4a208438f88151546207451d881714b621044408965117a25644b0895d0f4a256c4878929024e050452481c9179e2e822c7c775084e0f3c56d864d17110d861e786d715b619ac32686cd0d320d8428d87d105221112184c4a50aa60c2458f850d0b1e04bc28e47df871e1b6223ec4dd13ba2e942b1847d09a91f762b1815b084d16160e286e512d5084e2eb86050d3e0b320d9c6f10bae1a94353858509ba1d6c4ee860504262de40d989448fb305f42cd477f86360f02040c08112c51dd62b186d68b0b1dd4352452f871a2d0c009800f1055084e35286a7167627740d985630a5d07160e28429139e276c30481f70bae16144de8213072e1e8c4ea8637138e18544ec88ad10d623a459d84eb102e20744258a8514b62d5c51d825d0266199450f83db04720a340c6877f0f021c1c3a98b81175e06c212eca3b16ae18fc2de825d0cc9084e2c289bd0852271c4e781c513aa27644ed86090bae260430a86370d3224fc5b088bb0d7221645728263102e207440a881f07ae06740d381af0382123c2488a5b15122d5c51d8a1314fe19945a08281050a0fcc10987a38d2e264a3a2c7450e6a2bdc0ea4213915a21ac47481f709d61c2c1548909008e084c218831109fe255c57b89a28e7b028c07845858852271c4e781c513aa2764456886b11d2276c30485d70aee1f6439e86fb0d3224242c2893f13460be427486a7102e207440a881f14b62a245ab8a3b154629fc34b899301523024024800d0c2a18dc5a08a1f0f461994096825d17de0f623ecc429138e273c0e289d513b2276c30481f70c6e18544c08577115a23a42eb869713261a6449f8b611176216435c8ae504c6207440a81a707ba0f6c5ab8a3b142619945a0828508da010c3dd87450f5e1cd40ea8af707f9161629884f70b091f562d380f10b491e8e17c84ef0a571a9c40b8a5b150a21642d281af0a5516162a785848a570f74078804b0a562eba3bac75b11ee2cec47e475b89e213bc4c3473d8636011c29886fb02fe143455f830917b215442aa87e3147e118233dc97905e624da20ac43f08821052301c9b509ca266a295c7dd0a5516a617182c88b0b165420e84d28ae71ac420187a2838b18140e2435d86960dd44308332838b276c2b98429138e273c4ec85d7124a071434b86f90d32264c514835d127d07164ed8697130210a44ec857313b616a44de8a291326273c58089d9124a175c17e86a7102e2a242c281c48b5324944e389cf0bae1a6449f82f70c061aac2d488168c071a5c51445a98aa215545328699127e1bdc2988a850a86184c4b6873d0d9915ce30289d913b6180c34b89930cf626f42758699127e1be421489c7139e175c492835d85ee1aac40b8a850a86184c2b9896d06960dcc3668331060609141ae4573938e24940d689cf102e2a142d483db103a28ec456886b11d2255c0ff85728cf7276c30186f90cf60d2c4b6460392da1dd44ed8429139e13044ec835116c226043ad89bd13ea18a430147a78e521cac39a87bd02d231da3bac9db091a26f44c089d9139e10a434c8b610d2e1d6e2eb89d90d4e205c544899309d607143028585927e271c4928b0b035a30fa0e2c9d909d6175c3538817150a271c589893f0a22207c3f3881d14761c6c5448a5b115a21ac474865d175e0712246c6f70cf507163028925161606b40e483db0e961234394872b00521ebc38387bd0b0a152c0e2474b8c8216ec23a86668e7b14c44fa86c90946014454084690a320ce413b826b0d0d1ace0af8b8c8cf714c4366867b0d660f32367c75f022609d613a83328d6714c43ba851c8d5f088c19846a18026204a339c31b02fe0f0a333c5c10c0f1604395846d0f7a1612301c5310dee12942cd86cd0b2a04e4286851d022e06020b3c04b0e561f044fd849702cd16164fd849702d21612040c9290652243a03fc07f01020e922d8c00f0f2d16be23685ba8b33283446284eb11a114be4a58b9d11f913e64c883dd167e115622a85a4806b00dc01a85be89cf1cac1a18b9113f5071600281c507fa16fa239c473079112661a586cc891b02ac19f82b8829b14340a68483825e060222cc4a509ee1652221c04b0b2221da215c52d0e9510a634a89da884f136c21084d48797052c1e5442585b2) (ReplayFast.packedGroup 6 0x3c3db4143801e050a27cc195007910f62708aad18b10d9636b83650db5109e52282d687570e44074436588fa1ada1b0c51b0bba148a02cc05912d10b3e5c08bae845702ac39e41c58ece06c202cc029038a25ac043869500b107de4b3890f164e25620cdc81f14fe02864b0895b1252256402b88f2810f315429886e703350166014896b038a175c02c80870dd21a5c1d589dd0142066e28d84850d6e1b6a050c6970a4a07da043c02900b230944b585d7010e066c28e851b0876121405086970455066e043802900b230944b581c50bae149429b853b0a7a066c4ee81f78d3213e20cdc47d06c1021e0148059184a18240fb896b038a021c28e851b090a1adc32b8a47075e146c28e82c30bae1a5c21386b100b611142018ba509ba066c4944087858600a430481f712d6175c29285370d32021a11ac9b7131a25ec49c805712050166014896b038a175c34b86d70dc21ba436187d10a3a146c21d8059026e0284115c9dd0469028621386b1012e016c4348403088901660e2896b0dae1b0c28d851d0dc21f4434c80a10dd21a5c014860903ee175c1618573052201644ee819b8d4a207451d8817150a258c420896512ce22f44b0895b010e1854288884b143e2e0412e81a708790166213836501b20b3c358803b0a1e016426e822b033606742c2c9631096259a11ac6a5102e1f34542896312ca259c4ac89410c2a2c24425863705d2161411a86108b1f266c31b899c8b0b1a9440a8aa3103a28ec40b8a5b004a258c440896512ce22f44b0895b1282257430a83db0c6e1e6c12e8a1f14921c2c51e854b099513e635284f90a6504de03a813686c3109c1b084ff16be03722b9c38f0dc113e640b8a5b004a258c4408967117a256c494816b1095138e49a82e1170e24e2043c963108222044b2896712c2256c49489590c6e22ec275861510960bcc40b881d04ba021c0d38ae5173e0f6c4324365884e0d94230445588a2115226cc30701bd123627d80dc88fb12243c64443812e2d7c291845b0a3910ae2038ba487570eac36d43e387f228f21d5c27d0fba109c3c8878d08c10d9628e8155084d0d86213857317490c2626e87e509c50bae0238b2e85732c344e940298bfa00a20ffc38d063201b20e5c43f00bd023e22d85228053071401481cb03fe023c40c8213871602fa047c6e50db60e2c1c6808e83ff00a44eb41cb805225a20e4c6f1057104ae1c8838f011f0f3c16b4029838a00a404789c50de6258c1bc81fe811f04ac0e280290de6084c2eb81c90aa60bac4b583790dba19c430281cb103a28ec04742eb8aa61bcc2468531061e315456d84a30755072e35284dd0b3a138a0e4c1c500521bcc0e48379039607fe1a5836515e61b620e5c029038a07241bc812b0bae1bcc23e86a5103e1f9c40a8aa3103a28ec10989a10c0a023c2a385670ad2166443388a9139a248c35a864d0992162c1fc895505d607fa047c6f30bae273404789228393071401486f312d60f3c0e485690f4a0e0405f41c98dbe2b6c0d9c3830f4904ae0e280290de60ae401481c5160e0de430286f30d2e084c2eb89cd1376268449184e50d4a207451d808f0ace15a40d9408f95821b744aa86351415020628c8468805300a434c89c5038a02040e4855306c204ac0148699011e084c2eb8605061214940e583d1932213844d041cb8d4a207451d8867115223944e6897f1322248c4aa8b3f05d2072c1ed81ff0b7d07260e28081025600a434c808f0426175c23e86a5102e207440a881f150a28ec55187e70c0a0f442b38569028e27142a38a0d1342219c45489cd12fe26444dd892309f2255426585c103922c5452480cb0e6d0f46302808f025600a415780810d3227140e283610bae11f410986a510421c7c40a8aa3103a28ec40b8a5b150a268443388a911ca27344bf89911376248c27c895505fa072458a8a0b149218d436e836b024e139a15cc5530855051e1c488f510e9023e34f8029838a04ac10980810bae051c15c85470ace15a42a9847d0d4a205c40e8815103e2a2451d8aa30fce16643028029137e246c4bb89b3133224d40e484cb1492023c292881b0762050e00880130f6d023e4c485c11132215c51885830b02050c225889a805319742a9847d0a8e2b343528817151215a42b380290a4a206c1d88bbd0022004c3cb81ad105630fc3804029959a1a9440f87e70b322054551881d1476205c54283d10f9200a444e8937131625e44da80ef0a222c4c12c8667099100a656687c90d4a207c3f38599102a2a8c40e8a3b0e36205c52d8a85006a0f8c58984cb18b22ccc524808f07b6145c2c185810246050c24b80290f7a242c288872a87c725bc4c3892d0422244c2c185810a222edc0b7844b08850f464cd8983132e21344468971122a2c4c2e081c9162a1d2c3d342b98256020430282b886c30e2456d42b9838a2b6c1b5838b07120e341e7800f07a1084e2b1858e828f07140a385690ace04ac34b80810367206c35a41478bae18140e2869701020d8432583e315b504ae0e285d70dca1bc40d985470ac604ac157869f13ba1a9440b881d102a207c4108a8514762a8c3f3871f0b32181443388a9139a27144bf89911376268427c89230b82132c17e81c914922c54395814709cd04ae0e281b30ac6151c37286f10cba175c09589dd0d4a205c40e8815103e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18243b4407980f215a42b386970d6901e634f80788163274c4e689c50c6e058a03cc8c7071601e41a4808b8d9e0da203cc38b0db2231c34885dd13be1a5c2b4856300ba0fac0458521088210541f4833906760ecc113827300de01e444186a5102e2a2449e82d101c627e447882b480f302c403c408b8716231c02e878507d61b6434b8b03106215a42b185190232022c1ea83e900de0cb409a8b2881170fac234805b16061074045841b098602dc520833107660ed44f48b2894832c0c139826b042e2ca21dac3b3076a1f8a463c6910d2e0e2c38286d88bbb1a5c1c585690ace1a4436c8705118e290422283490bb929063828b0300ba1e145ea806f02322a6c13a827304d60ecc5508b28918f0f9420285d507aa09cc54c48318d2e18b2369c637143e199411c88308bbb20b42e5806e8a0f1bd426d40f5944a0e242428a150b8e0b442a082d9064e03d428384c288f70e2436941b7853e06dc10e424d8232023c2ee852308f61a14122824d10791b4e1618a25180a1934325811711e50eb61d68bfa8d03290446346338ace017c31981130d0a1a0429086d3088a0ce41358ada87d3159c2b485cb071609d408c8333066214641f4822895bf0a7c10e82530d09172e008822716860cc2040c08106650bb617686a8877301d42e54205853a0ee4102825694fb24844be8ac3127516b64e98923164e25fa1b1c5ad00a108be00a8363045d286637986e282c718540b186a48fdf25544e2893d094e053a358ca190025088e1c5810a82a3230c29a85370a2a088c0a887048ce31fbc53e85a7054a06b449d436186c21114276805b0d610e8e0b783a28b971b840ab84ed0a460f4c2e544b98c9e19c20ffc017023207fc0718a3309720262070c38d022e0382117c22f16f903162b385690da603145dd4adb8ace15a40094abf801e004c01c4ab1801e004c00d4a278ace2a4201ecb1b007a15a41c68160827f045c1c68a9c807b00b42fb8b1b027e159c01686ed007a003c1c58a17944e2a6a376c0111686194450b403d963604fc2b3802d081e004c01e440f8ca201bc20285ca827f1bb458d802d0f0e04fc2fb840e827f00b458d8787002a0464519800f0a46193c21f8a0f027d1e1e1c58810881f00b42078b1b0022193c073440f963600b40c4c03d081e06244088012881f193c20785ca8ddb2c6c5e8802d0aa61bb4548838b0d1a1ad220bc6590f0e105a556c3030f0d2a9e1398a9a953b01cc4734a998a3211040a84a83890e122c2e54a7b8992267251fc51907a928d62ba8a9d1415239e4738338946309c413685cc944f09cc13b85cc943b186c4ce408f8232023c51945c98b921a1232cc05b0cb104fe12d8545045204fc41e408f811e2d2a0c4ca0b01121e442e64161822e0022070c0e10312058201ec03d007e174250cc40f140500ee00980110075285e2e681e703322e2c4694a0b8ba2171c2e54a05890a12042e543f1890210ba1a9c35306620ce412683f08bc3178459349ff85ce0f9c03843698d5e017a125c24b06d20cda4f6ca33044e088c1a2806e89b70de436d403b807e00ec26d427584ea0cda4a5c1bd043113f626984d51296101c27e445f886e10d422f82ac89fb07ec276c52309fa1472154c4ed055127a61c280c493c30b74164494b89a613541e981fb0a450da612a83689223035c55847f7939a274c4e28b0312aa18dc4bf87f7124506fe1a6805f022606fa485c695134123d634a89cc91e702142308b670d75239e60282288eb31d640884723879e232c35a41a98e461ca400f81a9040523461fc85ba919715a4458c38d0db5226e34a899082db14a40b6858290f705a42c34877950a296c40947c3850a1992384c4910c6e176426f89fb179a1d743b080ab0c4a208c38484490f8618444ff8191143d143e1c58b43071a004c287486587160e3407447458bb216ec2de886107f61d143d4452f871614ba430c5d90b762e141fc83de805b1a3401689da90a7061409c86ce8433087410c826d03e920e651e8a1e8fef17645b787f7141520d61888aa69057003c009882a8dd71bac32686d89057004441542d5975e1f52118c52505aa12c45d782311439209e3338968904b128454c482381562c5a409cad7100a1cac5c080ab096120163108c108fe713840b54107808e041a3c2c78503791d3617e874c8fcb0e3c3f2424982be09223f6c5e113d11fa616480cb01922ba2178c5ab104d0aa617882a889cf01fc27341679692059a0b5c02502d5041e284810686bb0a5c1ae478590021e123a6c5e70e9909762ec825c840f0dd410343af80e60eba3f2c6511505092603982488c4b14a4312405789da015a3eec5f311951ef61798a7a87630ec451947b7861628fa3cbc5db0d5511ce2a98c5488931124239472f855e278232ac55915bd0f2622483c8809b0954026463f8e561ca44fd863f0e0d15f618d865487c31cbc1f042418472090457e857d0cd11e36055852918b11d9e2a581690b0518fe31f81cf0b791d2e4e888e1114a277c4e186150fa91cf62ed8ad711b6292439487350e17190c28fc1d30b7904ae372812b076d120e2cd84830a3d19c609b86e08cdf067441a466b8722294222dc00f00261d04575805b08b6046c28e405980b2199e346896a8c3726644978971158624522fec6151269177600b8aeb0a45167650c8b648a1f) (ReplayFast.packedGroup 6 0x100401f822513ae07ac19d80b90661085e0f280930d2e146c28e8117042e121435a421780921a44084809303ca085c27984dd0a3a044c08b8a330a36041434b8a250dc21ad4197849d087e0afc240805f086601145d8811b8382275c17688151426046a082c0930d220124084850903e2041408b838d030a148c36d82ad0cea10ba0f8c08f023207c4291410581260124348810903ca142410b88c308f614e434b8104830b0e3437041058a12061435a849d087210bc02383f3081208643b6832101360394082421993ae2714233893d139a129c4918a0112a9085e28d851d1466045c14881f10022111401f8abf0942222a0f8c49d07e1079e27984fc820f0614284810683cb024c024864d0d2e1b841c5896a8303011c10b41098be600a2081cacd0d51024e34f80930206159c2b4800f04462c1a081c567012615a40078b07002e012434b8119105a0e2c1998445094211741378658812b191456440938d3e15a42b386970d6a024c1f2869700de0254461851512d60e2c084409580921934081809307ca01bc34b809512d5053e1c781e505b102562f780490c9a0fbc1eb85690ace1a5c1c585cb0226089c04a835317aa07940ec8052812715a42b386970d6a1a6c34b809312d5041e08383210209024e11180490c9a024c081c6f30d79024e0498b0681670854400827e81271a4434b89d700921a442b385690166130c04980290ac6142444b84dd0716193434b8547020609d4602833906761964113880104e618cc16c848f085a0c8c1768219103e119c3f3814f136623fc38c89768207158c05984c30a12225c1c585690ace1a440c085410205060602485670ad202cc26180930ac6142426e838b0c9a1a5c176881514260604037822706a6070408d41818a121a441918519009200a41c5864d0d2e00641ea841b084606040f882b90226022c02f832d0d95060656f894a8127193404988ab07a60602059c0b3178616cc13a40b387161a5c05981e7180e09d20f3c0b3097615a42b3856300921a5c3488519030200a44eb81e700de227c2e5843506760254023887103d7119c3f7414f894e053a0f3c6910d2e275c28c801907aa0fcc2b1838b0d2e15a42b381eb0a822efc2338acd0382079a0f5c3f30d22158c28c80b3097615a4429838b0092193434b822f03e20c943f1841f0572022c02f832d03d50ae62348613165101f645b807d116508be4f180490d2200a42b180b309760e2c34b85670532011c3ed84a10116025410b81c1139a2a345e041e78d4e207451d85bf139906065a688a703ce01ba097c6810d49046e4d08907127a255417c8afa81ff0c8c10a40f5871e2ada049c32b0a0210845694049809214b42a9850314d61a6c34b851b0c5a024c1f58a150b86014403a8077093612042ca8597086e1bd4097818100be1a7c02382ab140a03d4117811a81eb28943fb40938d2e25ac024852d0aa6140c28d84c314d61a7c5e186910d361a5c08b80930a0e277c07a82df13ad03d627a80f48127154c53581170a0614b4261869f1786146c3c386b10126111424d84090b2e03fc21840938aa61e1c21f849f059a024a156c48107a613b20ffcc2502ae1b82024c049160d04d618d8aae80931a7c024410b87161aba071c9ed0ba5012634d804880f313cc284801503fd0126348810b00f21a4415c88c30a6a14dc25b84bd01d6038c156804907120c6436d87050692022c5fd8657044a0b9a024c69100f20ae429a84b7097a14dc07588c301c60ab44ef84a9009201e415c8535096e12f4348853701d6230c07182ad026a0bac32b42ad8c9e0ab416640e3871a045c60240499606274c43388e5115226ec4e2893d120e27344aa863711e213c43f88ae504c61ae440e8815103e074c248849314762a8c53f8335078e0f7c3d487af01c61cd41fe809d009104d6244847f02690b7e4e989cd0c6e24f458182df12aa123c171826285d70ae429a85370a121a444ef8077055a0b7e4e9893d12aa273416f82e318d10b7e5818b29139a0bac19a42b980f21a4428d851d1466045c34b80eb090a28541a28bc3098613741a386570d6e0b7c36d8705069211040378a71033a0ae21a3c7870d690d1603c851d022e1a4434b80eb0a3612142e38a1508ae28cc28484c3059a277c32b86b705be1b6c5df833b0e0a0d1c1a2806f14e206740a7c14f12790b363c3849500222afc21842a5909e18dc46840798d3601e2087c38f05b101e6348807902171a5c4eb40798ad2159c34b86b50d3e01e436a810f0d2e042c4b542718b762732087c07904ee1a5c36a810f153625aa087c69100f219444ef86970daa15a42b38563021e0f5c1f283eb0bde01bc4b585cb06922cdc40b86a7059a15044f1410f8d2e043c4b5415188e20f22087c69100f219444ef827104ee1a5c2b485670b8e1b5431a856306720cc428c833b02a21374441887f0c06130c5df841500de22d41ea83f30b7628ec40e86a7054a0b6c087441593be29c40ce814f829e25520a8c2770daa0cc419d8339022614643288b030ad2159c2e386350ac61a9440e8a3b127a27342dd83f307aa01bc538819d012a053c55a8425129901e603c85370ad2159c35a80790a6e25ac348838b02a21b621dac451089616021b4c5fb03c2173203cc079160d04d62178431008e1822071c2b911522714555893c816f)) (q (ReplayFast.packedGroup 6 0x2f9426483f317b6205c52d8a75103e1f9c40e8b57150a19444b085c1035709644b185850c2a2c2458983db1746243c0118b650356031c5e642158092256a0d1c65107161b6434c870480a701242b189dd00a6068c4dc893b12fa209c10a88df13bd08561c589d1139618dc024898f0a8e158c4cf862504b22d6c04988df000107261fc83fb05ba2ffc0e88af70f520f641f08b92812718dc5ad83f907f6238443187cf0ff2132c50f80bb038228f416c8952800327444e18615139618dc4708863150a1f343a585111626000402586fd0f721df411080928347158c02980490a8e06a40e481a283d7064c1ec89fb043e07aa0d1c69513a5064e1fd8a5b0c4a2bdc06483d913f6064c0d181eb97021cac22685808393158c0e4895d00a607240f581f18bbe25920f5c1c900a601242b1895b0a8e27743528817103a205440f8a5b14762a8c3f38a75099216642a38aa317ca02ec4b28a1f07f60fe40e08a3d021e25020e4c0490a8e158c02981a90392177c47a41c98092151c2b180530352242c024856300a6151c0e481a883cf02ec4bc8a1f07f60fe40e08a3d05b2250a0e4c0490ac627740e486a5102e296c40a8aa30a8e2f9405d84c914ea207c3f38599103a28ec1c585690ace23d450f83fb07f228f434a81e58e0a21d44aa41c98092151c352881f0fce166440a8aa3103a28ec1c585631092260c4c58637143e2d041fd88d10382132c05d8a3d05b225120d4c9dd04b2277c0a88967033f24a4352881f0fce166440a8a13103a28ec5ab8817150a02244b186a5103a28ec40b8a5b150a205430a884b16122f7c28885ab12ba069c5518bdb17ca1fcc4b08823170203c44b2876b0192075450f41518d4a207c3f38599102a2a8c509881d1476205c5448a5b150a09641c5813b131a228442f89b7133a25ec49c89c1139229ec3c68ad70996292417985110c0e059c05d8729004e240c39a891f106a2bdc4a8413b8d4a207c3f38599102a2a8c40e8a3b16ae205c542813b125a21e441d893305c217f44958937126a24bc27185bd170a23443b985c107f62f9414485a3117e1ca4063870682771a9440f87e70b3220545518a13103a28ec5ab8817150a02240918857133226fc2648be5143e0fec1fc80bb147a070416c894c82471a9440f87e7103a28ec40b8a850c2a2c242888b130b560f6c083899b132e163c4b88b4102c6170424887290f5e0ff2083c84b034e1a9440b8a850c2a16ac58985111612205455187cd14b62f6c2648be50456145c3c680f10e52031c3a487b5096a088431c8092811322244c3898312de26244c582f30c2a150c42586b90c6e069c3a2405380a625a402986510092158c2b48567020e013c04489fd0d2a1c12083c10712ce046e2f28962820f259c2a389dd0ca224a435288151546022c2fd81e10b9e0fcc264895c8117258c3b8884a80a71944024856313ba151c1c586d90e0a1a5402989d11276267c4be89c3020e224c04541078ca20da4490408b97be06b4177828b0fd61fd4551877703fa070426483f30ba9014e1c585690ace014c2eb86ed142e103a040caa513dd014e02486510ac6277412c85470d4a205c40a881f150a296c5448aa30fce1664029898d1142217c4db897b1272270453d8ad710460bcc28883f30c0e009c5d1891e804f06b401384ad1085014e02485470ac62774352881f0fce16641c586510db21c14040811b0092151c2b1808b0a521a9440a8aa3102e2a141c586510ad2159c02986ed081e023454d82730b9e0fcc08384c915dd041e264810680a701242a38563011614a429386510bf6014c56686a5102a2a8c40e871b102e296c5428aef16121f2426584c9113224d448d8359096602ec1f98c0d0352026c051812302320262091c8af0e0217541e281c10e0e067c0fe40538716194436c83d707161b14029810b083a0fa208dc8151546205c542899701c217ec0f0810589920fcc2e7408b8d4a205c5428651125a26245ef83691225020602485470ac62774352881f0fce166440a8aa3102e296c1c586510ad2159c29980810dda103c0468a9b04e6173c1f9808b020a160c25884c90246041e446892f133203c44254105912a26cc4cb89330fe6212a045c815154613244c140818ca20e2c36c87050ac601244ee853307ae151c352881f0fce205c54285fb01c21604247805381161b04362808100a503864d9893317be2462049c61102a21692045c3030a2a0a52029c9f50115012602481c900a501e609d83be80a71a7c049869700f2014c4b580490de61b7c34b83790dba19fc0704053960e01e404980490d2e014c50a864d01c3192c15d405380f20fac34880490d2e024c0848a2500a614e446184bf030a041408381e7110603843704105944a012434b8105071611843b68ae701ca092c1264105944a0c645bf80e480a7024c512807907de0f5c34880490d2e042428d85c30902281424e876d00a6220c5ba80e186d6275c176881514261632029c509086e011c02940b9855a148a03ccb070126012434d80790de6136a03cc1e501261a4402481090d2e041410b8539118611ec0f380790172192c07086b481731a4402481090126085c461847b00f204140f381e50d2e061405c407980921a5c03c81f08173220c19188c302121ad424e80b9053e1a14129811b042902e602284330812) (ReplayFast.packedGroup 6 0x294426f801115b6003c3bd8779005e151c35d8699177a0b8c354881515462f94024882b09be1aec34c8bbd05c61aa440a80cb102e296c4118aa3103a28ec5448a850d2a1cf40a140238052159c2b486a10d6a15a42b3802300730b0c47987a4804715a42b387a50ad2159c35d8adb001e004401f88190072013400d802301d21ba434a869906f2050c5de86d90bca1854171863504c60ca435c8051891e16c41eb85fb086501360428011001e00fc04a40238ad2159c2b18a510d760124415854709be0ba4354881515462f94065881f0fce1704509881d16ae205c5428adb001e004401f877b005e008c31a86950286179430a8b1302c61994248828905e1008e35d8be50192004446981ed0bae050c4258b13161216442fd80230b6100a60268029005a1bbc3714029809a00a441380b313ad00a62b18029009a2684059895c8053158c028804913ba01341c082590a8e020405f864d0de60a6c014858b041a1a0c344848f1322041416d80e50d5104161dd83c106920d5c12a813906cd03961cb8815103e2a8c3f38be517b613244e689bb12aa0fec2c08587165a032c29481728103158c028804913ba01341c082590a8e020407289d3020a04262ef89cc820b22e440b881d102a207c51d8aa30fce2f942648599020702ec52d8a75139a287c07a81c105b103d64e681a312a9039602680b312ce0134028854704b201242b189dd01021a544ef86a5102a2a8c5f2881f0fce1664264881714b629d440e8a3b009a014405d80e501661a544ef85630092277406240e58dd20e042b4856710e90316551896507f2085a059c6e907020d2c19882770db102061cb8049130e26344c589e51136014e31b89890d4a18544258817103a2a145ab8a3b1612199450f8861047207e43a8828c80a3158c026871113420134388896b009a1c444eb8053009a0e0432885690ace014463888b905b6175c376840f15360464139826b146e282402780b312190146024804d0e22194450c856313ba0e042a38815154613241f988af00a2103c55385ce80a3151c40a8aa309920fcc5d185ed0c5a2c0c0288b29115e282408c810e80a70124026871113210136029864d009a00b437585f10f2501362b1804d12ba0204026896a8103158c024804d104e014c4ee864d0dca1a643ef89e30d5201242a380530ac62774040804d104e1a644ad865d102e205440f87e70b3225944b089590d2a2a8c26483fb17b6296c53a8a8504b224a42e081e512c50136029821313ae014c10985631342012402982130716158c040802913ba193432e85690a8e0314026869d132203d463888b905b6119c14c810905da03940238653036e087413981d9037e0cc402d82bd182903d61c58991102e207440a881f150a296c38d8aa30fce29d42648be517b6166405d825912fe27344dd89c50b820fec2ed8b130206255407a82d305b2248c16d8307038205940b389068207176c1fd80c9019627ec1ec872b0c3a0692062c04900a6084c2b189dd0ad2159c4c88105020631c416d89e3018a051a082c0810ac6014c10980490a8e19744ee8991102e296c53a8815154613245ed881f0fce166428b8be501760fcc5098a8504b224f44bf89cd0c4a0fec1fc81e5138a04144aa80c9019628f40f541058ace0e2c0a7810505b201bc13983e7147e0ce20f2c5db16261444025872b0f8227ec24b887a8213077c4a7408180a6020434c810915aa103c4b5804d8c9a0e2c08c8a9b066609ac1a684a10d0a013422e882c821f01bc2ea83d504e6146419c408180a6159c2b185470092042456a840f020a193404083f3115502064ee896912c225644ae80811251041600b80490716046405f841704e9014e0248053007a259c0298049005a1a3c082803d12c607942f3890e820b014c3478049007a259c087804900a600f401685630d2604144b084df12b904162fb86510a8e25644ae892912c618540f28771121e169c177828b0fd61fd4551877703fa070408241e58ca207842fc410f8092014c01e895a80a7043c029869913ad043e029869d021d030e45c88151546132c05d88210e3e207c3f3881d14761c6c12c838f05a60b6407a82db060e070450f8a2112f2240448e85c1151605c4061828b03fa149c59a8855047e0bd20d1ca4907c6287a087c563034601244ee854713be1a9440b881d103e2a145ab8a3b0fce1664087899b109a260c4cb899d0b1e25c44cc8aef0b822d040b18b850c2a0f6c248866507fa0a2454a41a5834a2ad2087c053021e1a644e9410f8346277c024856313ba1a9440a8aa30a8e014c15781c517ca02ec264881714b629d440f87e70b32207451d81e5137e29241fc8a1f147a0704087894c83cb068c4ef80490ac6277435288151546151c02982af038a2f9405d84c907e6205c52d8a75103e1f9c2cc881d14762a1458483d707b6079410b838f05a603d418386090a26011421a421792ca085c4a041e58346277c2b18053009227742b4856707161a6405d89cd03ca085e5248838838b1a9440e8a3b16ae205c542898712de26344c589890c2a212c5848637143e21845938665117e1eb414481c48347014c0d1896900a6068c10b89670bca1a744b1421780a6068c4b380530346158c4ae80530346256402981a3042a01242b189dd0d4a151c40f87e70b321a7435288151546))) (q (q (ReplayFast.packedGroup 6 0x2414276806f07e613fc08685cb168206e426a833b0ffe02ec03d873b01e101160118787002e00a44e5899f012628ec0c64017809e25ac0118093009e259c03b8023009e03440d1801706ca1ba402286a513d61aa44ef869d0cf5011603b80730046013c06881a5071e15cc2e388330e82170c22b86350346005c1b286e900b2012440e881f147629fc4b285df0b760fcc52680bb01ae10cc0228a47014106960278967004601dc02780d10346005c1b286e9042a06941cc89eb0d520ba44bc41a5809e034400b81f10046207451d807300ee25945a083f3149a110c43441a389ba2e9426a840306c1005e068804f00e601dc01188110ca209e400b817386c2102c52640d1809e00a44ae404f80520e2c02780d10c9a2dfc4d040d1809e0e2c014807300ee008c4d08b7f0db6171c13b8705075a013c4e98517009e008c1c580490052068c4d086db0e0a2dfc039863506320344570881d1476177c0b940d1928a034426789128347008c02787871399013e1c580230db61b14027418d8d2a0e2c5bf863500ee008c047878700e6277c0b941238bbe13ac3548817150a18540b187d5024615e45cf41738b760fcc43440c5880621a2014c029018a275a0b3ca1b0b720b2a062c0c5005225aa062c0230716031432686e082cb2c4c288878d0e55040e352881714b629d46298729048608fc55a40c58052031408189cd0bbe274a081c049004600a4062838b02ca059c2d084c513ba096428b89cd13a61a9440a8aa3103a28ec524863716822344352881515462f6c40b8a5b14ea207451d8b570106039408184ca82cf13144ee825913be273428b8167072e274c352881714b629d440e8a3b0c6e287c08789c482cf0e2c0dd4165805205460248990829f152c63740c58052008c040c78712d500e617489e680531a540a780230126259c02484c513ba00a401c814f0046024c4ef8081104e1a9440a8aa317b6205c52d8a75103a28ec5ab8259004625844b28a490c6e2d0450f808311a2043c072897709962d3c062414f804600a404980810072131402489dd04b20e2c085814712f225d44608885108a25f44bd814f15c2177c31b85a1103a20545ab8a3b154629245a088d103ce03945f2414f898a27744ef8138828f0e2c37486da82731a9440e881514762a8c0598a490a2e04be352881515462f6c40b8a5b14ea284c40e8a3b16ae18dc50f88d10106043c4bb80e509962d3c0f7894d058a1fa2087c6a5103a2d5c041881714b62a1442586151626063433281f904720a3435f87810f1a1d4c0d840b38d4a20545518bdb102e296c53a8a8511b226fc49b80b3020d024e3268a4281031a54040809312cd030e16884d905b1024e01c8049098a27740148081104e277c352881d14762054551839712ca29245ed881716ae2a1412c8637143e020c4b08093055e030c2a580650eca1dbc4b185850c2a22fc3a686d303a9030e352881d16ae18dc0418a3b16820fe440b8a5b14ea205455183970996030c10b4093898a27744ef86a5103a2d5c31b8083147620545518a4917b6205c52d8a7504b206a42a589fb12c621dc4944081807200a402484c513ba0964011838b010226e4085893b0d2a00064e589d10c6e2384452886313be270c30a80010a9615244fd887710122e1433186650512168c384882314ba200a000c9df1396274431b8b5b0002024a085c351009d000652d89df10460002072c54b0e2a27ec3d683e1166615e411e8b8081031a5401c838b072e1314014804913ba0964039807713be1a9440b881d102a2a1452d8a3b154629d45ed80e50c6a171c13b834f1536020405985bb07e6038c03482d90672037c2a080fd01f6182422f40e3872e278c352881d1476205c5428a5b14ea20545518bdb016616f42dd8a491512145c2a5810b11ba038a085c54b072e278c352881515462f6c40b8a5b14ea20745ab8a85010601944fd876502162534409892682171a9440e8b570106131c51d881515462f6c40b8a5b14ea284c3f6879b020a072449a41058d4a208438f881d16ae205c52d8a851096204c12081b0816723644df8b13016503961c580230dc1038e4a889c1127202fe3c6873c816726d44df89370a961524288878d0e6d0206262815080731314014804913ba09644c78987131600e44b78381017e1a544f28053131900e6024895b04b201240148023071600e434a804c809f038c0858302809b262c4c68637131e27941cb89871112231426289dd13121a940e2884b0c2a207440a8ac3034e04bc5ab8a3b14261d1201fc3f907f628f426540398c9a1b9436e402980461e1c38889590092131401188110f0e00a45ae89dd007e01344b4865104f2013c1c7836b04b225042a4854b05d22e5440b88151042296c551871f14ea2f6c093807f13f62e54410871f103a2d5c40b8a5b12ce258c2f28ad70e5609043108ab4802f005c01c85d4809b00fc014802310220e3c13c8b5d0ca21e1c024804f12d213144ee89410ca20ba45ca8817102a207c52d8aa30fce29d42648a0d07e6173c2eb896705d22e5440a8aa309920fcc5f2881f0fce17045ed881d16ae205c54281aa807f008c3c3896080730f4c3a0402980461e1c10a40238ad2159c0148023009200f43d240238ad2159c01486b50052159c2b4802301de206435080390092159c2b4882b0ac6) (ReplayFast.packedGroup 6 0x9c02489dd00722574050c95b03e201144b0896512820266352881d16ae18dc0418815154628ec52488d1143e205c52d8a75029e074c51e89fb17ca1d4c0728615109621dc36940398cba009c02489dd002e008c01c8983132e251c4cd85df15c2207451d8a1f0382074c050846b01321a64497409992e219742c7899b0bbe265c024898315c220745ab808b14761e6c2678915102e2a24174888d1192213400b8023171e048c5d080991331028632b818514a10266024898315c2208438f881f0fce205450982e9028205a41b78af514a216a414080c1029223e42c185250c02060451981b5057d022e144861880731a6401c407d8ea6041201cc695007101860418a75029e0db44fd804d0c2e2d8a026c08314ea1994331844d0b4500e602489dd13c61aa440e8a3b0cba009c01189df009a00e44bc813900fa250a01cc04913c61aa440a8aa30066145c3e48a13103a28ec5ab881714b62a1400b8023011611ac01c836b00c2020c04c89bf129a24d45a088d1143e0db451e81c88133278c354881d16ae197430a8665050a038c09d406184d218dc05940398d52208438f88151426207451d807f007226fc152894c80731aa4410871f00fe205c52d8127150a212c58980390cda01842a5810709cd022e32e8657030a1aec0a180ef177a053c28886370f1a013a026c65d13be262c4b78945009a01f631b851e804f005c01180270dd200b636d8a9106f206ca013c02316ba009c0168966806f0e440f98aa916ed00b60138969004e256434a802d002e008c03e82ff05e60bf401b83910d322b340458bbc806f0b6c370864f177600dc18282d301a623b201bcacd006e23ba03ec049005a009c0118b5d13ba005c3548817103a2a1452d8b5700fa1e940a083910dc218d404c403783c62a7a019c03700661334446409992b625844208881117a258c2f286151626058c0fb866509220c142d18823125101f6024802700462d742da846b0c9e1b841b5807c8117078c46a407d93ba1aa4410871f00fe2054551881714b6256c4b08841110225744b183a90b0a2b5c093803907b619b4025854b0f660ffc264407b8e6a1c1c064814480b3003c00885ed031100b634a802700462d744b38027005a25a2028c549099100b6024802712b6256401682e9128100b600b8023097201243d28141005a0abc4ee80510c6a258c354881d16ae205c3e685e50c2a212c35c8163010601144b0866516de124411c82850e721c543b187b903620f240c7861080a301244ee8017004612e43d286e112c60dac0a085e5008a25844ae80398d52208438f884b0cda205c54285e50c2a16ac589807f102a2a8c40e8b5714b6049c027872b0c7611e44fd402d8092008c25c89dd002e278c35488171512292c4ad802d0c6a1e940a0892912b21aa4410871f103a2d5c40b8a89150a2e3c01c8bc512c2046c40e8b57008a258c027c61502c61b1c332403992c2258c2f28039008b00dc0198a1b111900e630a81630a22199412f8bcc805b01244ee801700461b841c9802d011624a2016c5fb0771009e0118017004e0b0c51283890c9e00a60b088f2804f1a54014838d00462d7400b80270c9e00ae007801a804f012400b802316ba00a41b5838d008a2774027802b11ba228442f89b713a225ec4a889c1123e01f401c886d0bd211ac40b8821150a296c38f8b13024e02642f4886d102e2a14589881f0fce20545098a890a22183401381c70f4d00ae34c802316ba00a41c6804f005a00ac024836b13ba287402889c3113225344d9885712ee246c49a86a50f7a205c40e881515122d5c50982871806183457b807a80a300ac014838d009e29f4015802316ba00a41c6804f0092005c1b58045005a27743528817103a2a145ab80510106016203dc1c7179900ae0118b5d00520e340278049002e0dac02289dd00562374450885f136e26744e8897b1382247c01c886d0bd2205c40a8821150a296c551871f1626049c23c807b055e026604c861d0cda2ad204cc4e706860a0c1d0407d871a2d0c558407b8c162c62015c029071a013c1b5802d00f626e44be89c30c76185434c89210516254c17288a510c624ec338802b0f42202c19e833f0b3901ee34c802316ba00a41c6804f005a01244ee801706d6011435288210e3e2054509881d0e36205c5448a5b150a278c03e80e100f6050c4cc8899129a215c4bb891b126a11ac0938af70c760a1c16381c3174101ee01686a5103a1c6c4f1807d102e2a141b5805100b3278c35288151426205c52d8b5d0556212c35c819d07ae016451981190a4a299c04d809901760b244a3887d0fe6249a02cc40905ce17540cc86d70d821b0c36282570a361d7c0e54051871a2ef45ef85b0809f005c2fd80e6808b27744c7882b12de26344a2898905d2212c4f8881514261a6449682110c1a070446a402d91262f8c49040298d2a008c370864f011e2d7400b81610037193c31a82d701d21254009801111e6050c55f82e90036185435c874d0bca014413140178092005c0168651004600f4507896a802f005c4eb801712d2008c1c586db0dc209dc01486c517f500a60248017131e008c085893b0052051c4be899f012626e439780450f8e1d3c3c48b8f0d2a1e1c4a98049131e27444e5863700ee023c47088a510c601cc4e189df0c2a2b0c15480c510d2)) (q (ReplayFast.packedGroup 6 0x4015802702a225fc02689d305d231c440a8aa30066284c01188e51376273401c8053009e0dac03e852514660afc0c5800303a61834030400385d231c440a8aa3006623944dd807d029e014440b8a5b14ea208438f8a130f9a27ec001875d0ec22e0425983c9108e016434e8611127a16dc306407d85d231c440a8a1314ce000c0e982c680070ba4638881714b6208438f8127102a2a8c0a7805114ea284c54489fb0e8e213c5178003000a02b45e28ba680a70ba46388815154626ec0a7805111ca00cc40b8a5b14ea208438f881d14761f34011870b13f61d743b0804f06d6014c62c800b0a4a2e041e48a33057e211c0c580590c220314030c69d1279016611982370741014e1748c71102e296c410871f024e20545518051029e207451d870b13f61d1c53a8a13109e28bc00188d1018a02b2027c64b0dc101364bf895505d231c440a8aa30066205c52d8a7510421c7c40e8a3b150a27344e9802311ca26ec4e28051029e176c589870b13f61cd40b281030072192c370836b024e0e8427382390c3a2ad201cc01700461ad400cc13f022e00642764027800225ac01380230c8a1b841c687dc8057012400089dd0056042401c80a1134100e600089a100922774000802b132227340228517006b02644aa402b800219744b5802780021c1401186d71522005c46580590055000600b802300021ba401b802712ce1b5c36d8383148a116a013c023000200dc4ae804913ba009c0118001169e1a5432e89df006e209c1cb89650d4a207451d8035102e296c32e8637143e258401c8a7501322b444a6825d021d00e6352881d147625143858052806f1ba426d4001804e008c01c8037139604ac4e880b3006e012401c8027104e008c512812b0d3224ec31a898f12fa277434a89d10712272c4cf89b911c2218c4e180010c2a2b0c142825d124219943e3874f0f12202c15487fb120a287c18881c100d100de01c8017004601340278037133a0edc522866a809f25ec1db8a45075500de0138039009a008c01b8a4512ce013401c8023004e00dc52289b7009e01244ee8a250c6a122423f8699127227bc40e881f147629fc0688389009216f40e0806905b202ec11a831101f603f421b843106c6182201bc023002e015c01b8abb076d00de01b841880af28941c483b70cad013e00b802301822592026c04d12ba01344ac804913ba009c026896500ae1a64494804912c22b8440e85df102e296c53a80450f1a1a542ef8b570c6e022c4b18615009e09742a5819e80af01244ad804d8cba00e401380170046012451283890c6a195c244847f0d3201344978983132e25c44cd88bb0bbe207440f8a3b14fe16f40e0806905b202ec02b88f9062203ec07e80910c35013602480170072009c32e8023144a1a6432b846b13ba01fc28b804d12de1a544f5881d0bbe04bc0708976809b01244ee80270072005c1c4865d0046289434c851700fe18d42ef89eb103a28ec5ab8083102a2a8c32b846b090a287c0e0806905b20b6c05d87c9011201845f2804d0d2a177c4f5881d147600d450f8b570106205c54285fd126a178412e88bf00fa27ea026c5df13d6207451d803516ae022c4688083102e296c410878d009a185c31f87290eaa038a044c04913d62054509881d102e2a14496869514762d5c044898901c3185412e4091886e0d8c218407f8cba005c0118a250cae121431a8049131626d44bc867b126e018403f865d01a101fe638881714b61e3440e8b57113a216c045804f0d2a26fa030cc71103e1f9c3b38525164500e600b80230072209c03089d10dca232c21340618072018439780e480c3008c00b802700720124413865d00fe267c4a989dd01221e3c3e787f9101203944e589b90092263c0a78023002e197403f846b12fa2384452886300c21f2c3c58b8f016618dc045870b179a27ec5e5866280c311ac32e80d11046053c31b806101c1024604880e58d3224ea070c6370fd20b1c001800511a2074c5d387fb1016022a048c9cb012202ce2ec88e28123296c23589cb0c6e25f44cf8049131e26e447088a510c6277404887d30fae2d5c51d879501162d04385879b15ee0f6416789fa8123267c024898f14b627744dc8823029e1a54542865d11c2218c4e1874b100a2c4c06480a30e261d64048407f8cae061416b40398072005c011807f133a257437288cb148a294203fc039004e01244ee807f128202cc4b0896501c231c440b881d102a2a1452d8a8914762a8c53a8033029e1a6445e89290d2a25645c7873d12c501fe01c8017004601fc4a886e51196291435d407f80fe038634c89e280ff008c00b80270072030402489dd0166145c6388815154600cc03f85db01a21a541db8a450a1d034634a89de80ff31c440a8aa300a2053c40b8a5b14ea207451d8a850e1601fc46086990d2a27ec495816512ed01fe6388815154601440a7881714b629d4410871f1426207451d80e10b7a234406883b706d601fc3f440d194b623744fd8a3d14721d5c06880e38f1a044439d40e18c6a290c46e80c501a31a6449c40c598e220545518051029e205c52d8a7510421c7c40f87e71426207451d8a890f1a059c30780c503a20b145e28ba0818b296c53a85bf098e064a060c9c90dca232c52280ee8167008c024898d12b601241db8a450a5d01461fd80508073) (ReplayFast.packedGroup 6 0x4600480010dce275a007c3890db5002600b80010aa6002400887310dae009c0078791090a2ea423e8a4d0a4613ec1c481fa80230024008896b002e00240088723002600042a984db0045004e0008553144e0c7c36d4011802e00042a984730a621b6c0148791002229345e4848508c1004601480170002154c00d8011010e30e43d24011803600a400085530db60dac23986350a62005c01b8695076200ec02680ef14a2004c008886511e6050c270877b0ef200bc2ed8b1d003220541fd83f91426213a026c0010aa614c45168472807700042a98037005214c423980491056121423f84830a1a165200dc029000211cc00b8553144e006c22d40298002154c36d85310fa1006e000855316ba14c42398017119600dc34a83b10035002600b80010aa61bc437a86e713a600244e68637004601340ff86b50052013c02940298002154c0ff811900760e24512848509120a4c5e4402392d6274c4e686370bbe01242ff881d147616f40e0897f16ae20545518a13102e296c4d0899107a200641fc88a910ce239400085530aee008c4aa8389144a01a418c8657184a0b6423f80c301be24f4188850d01f2248c2d68597179e185c11840238b7a0fe41fd870b007e213c1b7854c8013002400086e712d5002600086e7002e00a4004804d022e046435a8413004500a600086e70aa60e240148a2480130004373801700ae1b4432786b5022e002202ccb8f0a55002600085530011015e02480010dce26444d086f512fe25541748c7110421c7c40a8a13102e296c1e886f113a622a447280170aa615dc370836b071a049c35a846b05920b1c51780cb0382015c46a892280af0a2c0e381750749005e00b896b0002154c23980930ca2021a00bc0170002154c1c586da802f0004373801713ad013600085530a3a02e42c984d2802f01341c780170002154c2b9863510221b9c378804f80022a1c2a980491322274c48389cd09de177c00c83f30c4d013600086e712d6000437886f50dce154c3c38073002e0e2c18c803b80460fcc01d40458b762954285403b92aa27344bf89d30bbe142c52a8b40804700042a98a4d091a134a00bc0010dce25ac0008553004615cc13d82770c6a0e3c00b86e70dea1bc4039831917f601a416c833901860cec16d80bb021a0ebc4eb8049132223944d08867139a25fc4e983d1127a248c63885df103a2054410801914762a8c38f873b07f60fe402784cb07962b3a011c0010dce275c00086e712d6000437389a100021b9c4aa80010dce15dc37886f50092005c01d86351322008c270825911ca219c45489cd12fe274c2ef89f30032207440a83fb0d3a28ec5098aa3127a013c57b854d007d008e4ef804512aa1384352881714b62acc40a8aa31426207451d8a8511ca27344bf89d3138a02c41388a4905d22c4c07a8022807700041c585530dc1008e0218bff0f75005e00086e70aa6020200ac2e31446205c40a8a8514b62a2455188db0f1a2b5c028814f0e6d000e0bb877e800300040248003007a25aa001c68d0003000c4b480030002005c011801513ae0e2436d8a2500c2289416b80570073297c32f4015800600ec4eb4003800600e44b54003809200e40018001004600541c48a250db62fdc3258485091211fc382851b0a46293426985250226035c26e854508ca013434e899100b2240c49c80a905f2299a02cc049132227342ef89070e4224f2026ca250c6a02dc02681c11051005601c800300ea0004011805900f60004011801500b2134c26e8a4d017600e4001807d16fe1b6c325870480fb0dac34e81a113c61aa440a8a130b52255200ac039000601d4000802300b2005403dc379063221a200ac001004601640248039062a000c03a8a0300f60054434407b802e008c02480711466096c114820f155a20f201cc6950071016600084070005014e23e813716fd00e602480030002008c522803913be014c5a7807b06ca01642408a4d09a602ec06b84dd0d4a1a640cd407b8046014c0018389144a1b6c030c48500b31b0c28d40538072000c0008023148a01d400b803b08fa0d944678b7e8077000c03a8001004600ec2038a4d10d207ec51985230d8612143ba403b8006000427f842a8073000c0008bf70826193c5268abd0002008c0018413149a289c3748075097200e406e86c3146500e620984ff09a500ce3ad88f709d623f200cca570d49000e00180230002005c0078027003225aa013c15b02ae02e45264019802e00045bf8023076e195c0018173002e00045bf8023076e195c36d800f082229b40aa86c30a39003e007803a8007000400b8023011e006401d40018002275c000896b000600cc013802315821bcc1bf86e1184a000418c80390382005c32b86350092277402689cd00a61a944f585e313fe076c48f405380461b840e08635103a28ec027c9d30bbe16f2026c9df0d4a207451d85bd139900e61bf888700d100ce019800112d500d62be819503e900ce00089a1009227740008003004e26441bc8023115226ec4e6803313a61bcc36d40338bbe00d2013c001004e000a015c72d0e521c3c03d80c917e1009e4b58023004e005c1bc80eb0053193c0b086b4804f191437986d6800700044eb800112d6000c1618001002e008c51283890db61c143258028800700044b58001134200044aa804913ba)))) (q (q (q (ReplayFast.packedGroup 6 0x41ee83d70c2a19741cb86a3067623a443588ad0d3224fc5b0833d067e0ca400889f110b21ca4492843b102e207c0788749020e04c452d8a8914fe26f43818457139e13ac15485fb173e242429280470d9a10cc22e804e802300042d084a907ba185432e83970d460cec474886b115a0abc19e833f06520bcc49289f110b2205c40f82b101e2296c5448a7f026e26f438184eb05522e7c48485250d9a2db428d852118260044086880d06221ccc05d8b9a826f0004474886b0aee14c45e48bf318b2268a083c5770c2a179400088e910d60cfc179872917e627c442c8749102e0ac40988a5b087a12c44e789a309ba041a098c61513e2205c3e6863715ca0644308412f8cc619a411c82610d7d04ae06588b10105019e488806682531b6436b838b019504962df82670b75048e37f82a3023b1294578411b8de2206c06586d68233127404141158d06082432d40a789ae134c06a80a6821f0dec1be808280d716042c1844f00d501f6547840b00fa281a085cc59095e2ebc60f410983c61cfc185871c820f102c2a784d2815f02ac57c406780ce04040ef8588810b0a8c2528605010a1a2c311862b079a1034057817d09161acc1df827d0105041631081af1421022e18884ff0115040e05182b6820313ec5bc401589c2005204bc001012d03fe2f2816280a3137c028406d80da2a7207ec5d9100901b608a806c81b3036403640fb85f630a207bc4ef0152002a07ac4e1154a31c2077c4e116a631c2046c37318c60d2c10383bb011a091407b822880df0494096806e81d7024c2e740e981d2000458d40e98d1a26ba04bc389001e1b642458c250cae21d413b8bfb06720d5404b811c81cf15ac3fe40e583ba20fa071c53f061d038603a80730cb5005e00b896c80fb122c03e40df819e1b6206ec17f01b714342cf40d19262000449f40cb8aba032a059c0b30db1033e24580368197157c04140c5890e057404140c383c617d406280c305b60c4c188890905b202ec4ec85d10b9a0fcc04980db134613a463d40c583c6235c0628083070a25b2062c38712d9030e0f185f50e3a2dc2060c5d90c7a16bc331408f8c0a023a05cc15f010502de19b833102ae0e5205aca8514b60b52059c48b184a00da058c379136102be37f87d88103070404040ad8822134c2ab807d89ae01f4269403380661412053ca831415026604c89a681430ddc198409b86ee020a04cc5e51355024e32486470105024620488aa811f060407f408d848a0a9a045c04716f2035c38b8153030d01c62b6856b010501be272858280db01c4037806d010502260cb8b98810f0adc1598129048631d2042c2a30c0a18ba041ca6500022cf2040c36b0c1900be0178c7080ff0ba45ca407d89a20574505407b814e12c2030ca7917560354531405d813602d4258899280b7233400088e880b3223c4ca405794622b2a029c3c707f9013e1e98a05088901360ae8036809312cc4c94027880a0f9c219401b808e0c6c01382a308ee15f404281770036094c1238251040a0f0c1c186f913b5006e023804905460c6c23b857d03ba01340bb8ad9004e017c0de801b09f210141f38433009e000c1e1815b027a0402027c67503d9006e18d80af0035013602d805d094206f41f684ab0b9210ca024c699007500f63748383077900ee4d7800113b500d618d8047006a086a01bc571000215d2017cb3117c900a634c89ae804f078414b821a8037033c0bb8b9a802f00044af40118002276c34a80108027053c4d140118002276400089db0022000400b801313aa00044e38697072e277c00089cf115a255c4de8993145218dc26786151676006404c884b02c6205c40e8491150a2d5c12e81330cca0f6c11c828d16e60ff200bc00113aa1a5c34c8577000221ac45688e9138e264c514867d127e04c430a85e50f3a212c29588170456296c629822c80270044000869713aa00040098001002e15842b28547138e26f44c98a2914ca212c59d819d102e207440f8a8516ae1f9c20580231626096430a88e910d60e5c2888bdf124a17ec14b8ba30afa18d4484866502da1afa00bc54713ba1a9440b8815103e2a1452d8aa30fce16644ee88ad12ae271c4de8993134604cc42584cb0192008c3c680f0802717944e3401180220004214401180022764008800113aa276c4ef80010026153c34b89c70a8e00044e7886b11d2255c4c08a2913462c7431b804505d220545728aa3007d004e000869712ae277c0008013098a151c00089cf132621ac4748981138e26f45928a2915c218dc00c816307ba0f6c40e881f09222d5c3f383fd0116170454a401393ba273c4c988ad137a02644d140118002276c34a800113aa00044ed8001138e005c00089c70002276400880130aee00044c9886b115a23a44ab89811452006c011c699127d006e285881715120ba430a80588027004c000896c80271a6400089c70002276430a85470002278c4f886b910b2207c009819d0fce0cec2cc823b132622b44c089bd127e28a42e0832901e2249404685fb15062f5451a40178bca2762009c9c713b2278c4f88859102e207c54487e70b32264c456893f04560ad2008c4c100030004024803d0ccd00261278255077d00060088013001200041e789d08003002400980110cba275c51380010aa6021a009c009002e0b5c00888cb12d1) (ReplayFast.packedGroup 6 0x5dc0ca803c806f00e44d4803f098a15bc007894901d226b40148931134a139417186a9102a284c16381c10706235401b402d807200b44d44041807226a42a3802d93621ba4388802c8073257c05889af0072257c4d886e90db2136c038827718c900e601f89af12be00e44d886f906960de41db86d90476033a01cc9af12be16d401f89b10dd20de405984da804f1bcc01380710c9a1af2013c6f30e4a0432007c9af007e003c05b802712e60dfc37480df02b220bc4af4027801e00fc05b80770082009c16c815d018a28ac2ea4027807e269403680ab060e23ec0b882af03c6245c0e0804101d226b401c800f016e05f44ca854710a202944d580270bd60a2c40e881f10421c6c3f3871f01f62f1c1d38afd00de057a055c1e3122e070402080e9135a00fc4d28039001e02dc4ca893113de207438d80a5135617ac14581fd035a025a052c6e514e501b602080e9135a00e400780b7132a151c16980bb005e01a634b898480830e244af4039801e02dc16d8039122e078c034895e807300fc07489ad05fa0c044b988fb06fe1ba452c80de801f003c4af4027807e269407489ad13e22e540bd89a6801f00fc4d280e9135a21443c38389001e28943278645010626ac0a08039132a05f4013806905b20b6c05d815501a62a4c47d833b076625cc382817106a227d449884470d52205440f8821154629fc38f8145014a02aa013c0e9135a00fc51287870c9e020c01c817d0c8a26ac1c486350382078c0f485c5122e239c03685eb02aa0b4c16d86ad103a2d5c38d8041126229bc4b98b27004e05ca020c0e9135a289432289ab03c6245c2f5803f0f0e193c041803902fa0e240f488e702aa0b4c16d86ad103a1c6c5ab8817150a01b42e281c10c6a2f7c4d3802712e62d3c4d7402781d226b42f58c030402123c0208026807f257c4d8803f135e1b9c27b8872807f00fc014893080170f5c005403f935e00fc04bc695134d00fe06580c712e603a44d682f3012e00fc05c899509c231c440b8a5b10421c7c0938a850aee2144082816301de056c42540cb818e25cc07489ad05e6025c05c899518e2205c542865d00ce269c04c861f1621019e34a89ae807f26bc033836b007e1b6c4d84055895a01540b140b99356257c08d89b0812f261434b89ae80cf1b9c4d8403f935e26c4033803f0dce1b62033c18f13620e2c4af403f891602e431a854713621564065864d0ca209dc4d489af135603a44d685df018e25cc4ca88510d2a269c30a874d122e257c0b6809700ce0bcc4a488150d7204ac572804515460f5c24783f3007e1a5c18440c7818e26c205cc27d0171031e0cb80c70daa032c13b81990662257a0ccc195135d065e4d886f509b6005a0cac34b12bd031e4d786fb018e26c20c9c49f061d026e1ba809a831f032c4d8418d932a252407489ad100e23ea0c5c49f01b904a61b7814e812f1b9c09480970db619440654187814e23ea0bdc69b130901361c4818b071215dc0c383890c96033c026815902f5062e36c86e5135d06261c48547030f0edc4d7406781d226b435286a70a160b6c17982ff129224c447d869f00ce26142708994830b269c00089c681bf037c560417b8492217416c40e781ce206c04180711161059e18d817a816f1f9403840ab82ce0e9a051c0a3015602da001c383000506064e386b913a905d617b817482fb041c272817d000226920bec6a3161d05d62f481ad14c105ce30a89a680ef01dc039803682db24c41a7895e82a30cfc1d140b782a204da035c147026d016e05b805b00d5042e02d80b7021502d605b805b016905ae05b805b1839021e02d8086807f016c01f402b816e016c0154015816e016c00a40bf816e016c05f4167816e016c2d1416580b602dc115416380b62fca0b0c05b0551057e02d834281e302dc02d80f082b7016c05b87f282af016c5c04153816e1c3a0a8c0b70e0d053e05b805b13f5051e02d80b70e69050e05b805b0e29019605b805b00c904fe02d8712827b016c37e404b80b6012a09dc05b0e5904e602d872a826f016c39440318062271a086c6f301ce1b7c04140a78bf6102c27f80a6816f224400088ac80eb01cc03a810d016d04c6302879e8257179430a826282371bc408d881b0c9604aa091c2a30261021609180850c520c3a098c31b0ca504be1ce858281e726f42758992818f1b6436b8381019501ee074892505ee276202ec0e913b100c64ec89d50bca1a9440b8a8513b626f450885a5033a00c406380f3127e13044ec89d50bca1a9400889db102e296c1ad805d121201ec4c940f393b21794352881714b623a4456816b0f45031e29487a280bb0c5c02e82c0806327544ec85e50d4a205c54285a513b600c41ee87a2806327644ea85e50d4a205c54285a507ae284440f8a7f102a2a8c40e8b5714b6276c0088397137a23a443588ad026206b40d78925025e1ca4396848f09221ebc39380310d2e264c1ed822b01e212c42bc857f018e268c1fe8137139e17ec2058433008e242417c80f2826f28ec5a040c78992132c06383ff04ba12d2098c02313b5004600889da81ff124431c80fe802327640088695138d00464c089d5004618542f288e9115a0bcc35386b910b2205c54489b100220ad434b822b1325004600887a2821b0cc41c383850105041e4d180011329013e31b89ce8023)) (q (ReplayFast.packedGroup 6 0x13ac40b8a5b15ae207c3f3881d0e36208c0ba81ad009604ec054884314d21f04393801e809f1a5c4c98041137a13ac4e3881714b62b5c40f87e7103a1c6c544898110d6004432e895705d2013c34c893f1046003c025813b0f821c9c02a85e902ea06b4054884314d2007e256801e80ab207c53f88171512296c435805382c20184484404f9302255c1748697132601044de84eb138e205c52d8ad710421c7c40a8aa314262a2443589a30026152434c80d11046003c09b8139028e02ec1b8860d074a07342bd810a80872c4c02140418082005a021c511026d0106021805701221bdc01486cd13ea128c0298055012e0104041402980a602441e686c9014a09d4027802880af017402b80430dee024404a845880af1a54021869710d626044c989c71346255c27082e90d52205c40e8815150a296c5448a3b14262a8c00b80570d32273c49f85db14922bdc589870b0a2202bc03540578be6129437b807700ae014c04140558b2a166c0a6802880a7024405180990051010e34a8042809f025c0414043802e15dc34b8055098a01744c989d5138e179430a8699127e01bc19486a70302249440e83dd00a62d5c51d804f139e198c2dd80c10085014e20584f717a603942fd855b0caa02b426b8ba31772036413b81790671010e02980430f621efa02ac5770d2e1a6402a89d50c2a271a02ac05d10d626044c989d5138e268c49f806f0bca0604353885907ba059440b843d15122e3c02a40c582c6056a05ec743028e0db4066409d813a02f407640bf93020bf449240bb86da04a2053c177014d02de37d80b701c6064c06e40b98a52149c1a0813f0f3102de37d86730d9a0a74229401b803604c2050c6fb01221b32038c2a3079a1be4038408982fe18b437d80a10c62118c04440a781aa13fc09a40a1853a0954339407186be059a01ac00100e1006e0918605054609ec01a86470035022637d84530b3d010637b84a51502022408e868704f60102044c6f7094a2a0414c826d0083129437b869905b20b4402080f901b5017e053805e80eb0dcc19888eb040e0eec5cb8a4e80bf028402f407380e6022403a40b38df21262058c16f02d201aa055c655020100a628e8028814f14f401440a5822600a2051c1170051028629d80288133155401440978aa200a204ac54f005102462988028807f00fc05f40218042028a03ac0a100e9006e2fd801a804b00940b5408f95c60172042c37b0f89020637d808480ef191c0484069862201a2038c67d00b901be5b0805c80db29dc02e403f94a600fa034c0d70cf1019e291802880cb00045b0401181d20042018c0e9006100ce074803280b703a4047405981d204ca026c0e9161d01060748326807f03a4431400381d2277a000c001000500de05389088053000c4d8400f85e62da2001c041000625cc07489ad007e2694014893112be003c4d589af0dca039c4ca8697130a13ac03389a7006e2054551881d1476205c5448a5b150a0bcc42884cd099205242a3818916ba252405f89a88083000c4b980e9135a00fc4d280291262257c00789ab135e1b9407389950d2e26142758067134e00dc40a8aa31426207451d88171512296c54282f310a20fcc026894915ee02fc4d480a501020252007c067134e26bc0148931006e208438f881f0fce20745ab88170f9a2a1407489ad000625cc179803f134a214408285e50d72185450881a700b60104032806d026e01a407f8059028e18dc0b489a90b0e003c3308af5129101a607489ad007e26944d784eb00d101b60148931135e00dc40b8a8517be245c07489ad000625cc179803f134a1ae42f2881f0fce20745ab8b85092611541da8637114605f40c389a880cb26bc0148931006e205c54480e9135a000c4b982f3171e01a202cc7490f6a08841e486108083000c4b980e9135a26bc0148931006e20745ab8067134e179430a805b102e2a1450881a705e61ae408287cd00ca010402c86350e921ed411084490c21019603389a701d226b42f2800312e626bc0148931006e20745ab861508de151c02d8817150a28440d38bdf05e61ae4082881514261f344af814f00ca1d743b0876f0442112430886350c6e28940eb894910de183202dc63b0f85016603389a701d226b42f2800312e600a449882f3135e00dc40b8a85020a208438f881d16ae00fc4d28851029601040a88635170a04da020c9af005224c401b88151426000c4b9895f0a8e05240a58a2513c2252201ec139106d00e62c084c908da016a01bc0e9135a000c4b982f3007e26945ca8068805b101c041401f825e007c1cf8202800726bc01c89a9005a000c4ca89b10e2201c2001c02d008200e44d480e9135a00a4498803f134a1314272856f0dd2003c4a482e30d52207440a8b57154600dc1b58a730db226ac31a80cf007a1a544d38615000602643324003922e00e44d4800f0502000c0c6403d807e00b4262856f0dd200e44d4803706d629cc4d580e9135a00a449889a509ca003c4a482e30d52205c542803c806f00fc01684c50ade00dc1bc8016806f00dc07489ad005224c401f89a509ca00e44d4802d098a15bc007894905c61aa440b8a850dd229cc4d5803d97be025a01bc039135200fc01684c50ade003c0148931129203a44d689a509ca0b8c3548815142616a402c86e9122e0c6c01b86d9019e) (ReplayFast.packedGroup 5 0x2f7c4b6892506160232003c93f138e275430a886b12ae00d45118817150a296c54480591626284407e8006801b143404480b680171a6400589d5138e179449f80050df6003435582db011a25b2006c817150a2f7c4b6801d1249002e4ea8699006a1a5c2bb886b1326268c4e3893f0c2a17943558817150a296c544805914222c4c2888007815e0312002c0010d2a017400880410d2e26044c989bd138e13ac002808f00fe2c744ab80c3139d001640f87e7102e2a1434b8993008226f427589c7130221ac008865d0046170434c8065127e00144e785db1626144409e81390f06001c00f8925001a2424005808b12ad002e49288210e3e207451d84eb0cba1c2c1478af5029e190400c879b07e60fdc30284ff008e00840058434801b207c53f88171512296c0b040079326205c542886b09d6207c3f385c10bb6010c3a18b130a222054551881d14762a2452d865d134600bc028803d0b0e05a40b880b1003e00fc4848643124a255c066804715ca1814188866f0205001634c893f0082019434b8993130226f4275881f0fce008c2e08a7f102e2a2452d89c710d6004400280070bd2014a003c993138e205c4358a89001e197400f89250186255c01b881f14fe205c54484eb02e2027454b80f101ed00162da8699127e01040328697132626044de84eb103e1f9c01185c114fe20545518a13102e2a2452d89c710d600444d18ad7005e03d44b683f3001e04dc3d7800d0bae01b42f480c302c2255c0098007000a069c1ff8a69166a0e6c30681c10ba1001e06488171512003c09b874902720fcc40a85b500ca208438f8aa314261f3452d80110056042c00383f50a4a053c05e83710e1a18341d081c103220cec07585cf0c2201cc309805b0cee1b32006c99309d6271c40b8a5b15ae207c3f385c110d62a244d1800f026e1ebc07a802f0b6a2054551865d003e24940618957002604840128005034e00344218ab5095a0ffc0318038804b268c064886b102e2a240078139026e208438f88151546284c52d8993005600941fa80491086053c05e82b104ca1832011c8210e3e207c53f881d1476205c5448a5b150a1a5c4c98041137a13ac4e3898110d6004432e8023139e176c589869900ca24fc4118511008604f400f8783124a0584484804b1346022c4ab870b051e2bd40a3864108ea0112025c817150a176c2758a5b1046010c3aa8511162604ec40e8a3b1042152c02581110c86049457288d1098e073c39d81528097207c3f388151546152c0288143029e02c43e08157025d008e40b8a85138e01044de86971326260443580110cba013c061806d017e249456e8023003f))) (q (q (ReplayFast.packedGroup 4 0x21418582a30df218144128115061e01c455c83c3021e203c18e8ac500cd001e34c86950d2e000c00286f9001601c4003801a8017002c0068003002200141cb80330026184c1e6811f137a0174435893f138e264c48489cf05f202a42ed8797102e2a1454480b50a2202e415a4013800a0a8c30286f9104a0c3c09881150d9a038413e80788023009c002400f800a0d2c03a400d800617d400282a30df2102c412830f001a024c3448ba30231003656386b30fc1002e001808100090026002834b01360efa001c00100ba000434a89d5138e000c30a869701e600c2003c0d7000e029c105802c800f13fc4fb40038d2a000c34b899309de242400b8005069605fc37d80910142062c06e86310936026c00440038d2a000c00286fb000e271c00689cf0d3224fc005800f0f2d002e03d82f900162422006c9c713aa17940038003000a1bec34c893f001a003c355400d80f60be40348908801705fc3db80aa800f1a5c2bb886b132627544e385e50c2a001c4e78699006a24fc3cb8817150a2a2402c8b13142214440b282b514b612c40968162800f271c4ea85e500061a6401a893f0d56205c5428bdf124a13dc2fd807c8007002c0018697000a1bec2bb89931346271c4e78699127e001c007879700f60be40068908801f27540028817150a) (ReplayFast.packedGroup 2 0x60c05983bf0542017a003c695000600140408007020e002c002800305461be400380010d32061402e804d10d626f44ab8697127e264c4b6835d0012003403b89ce801b00542ed8a2314aa1c2a005c003001a00040054011800a0d2c01480a0801300141a5800901361eac041400d800a17d4084400b800a)) (q (ReplayFast.packedGroup 1 0x2401a8007000a0e5c4e3886b127e24940368993035a027c40b8a8515122c4c04385a68013000c00b80050df20d2c1b9882f001e0294051830d079a) (ReplayFast.packedGroup 0 0x3b00060004008801680031a64000805d0d2a1a5c00080f30002))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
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
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  intro h53 h58 h59 h61 h64 h100 h122
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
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
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u62 := (R u61 (R u57 (R u53 Z3110 53) 57) 61)
  have u63 := (R u61 (R u57 (R u53 Z3116 53) 57) 61)
  have u45 := (R u61 (R u57 (R u53 Z3122 53) 57) 61)
  have u29 := (R u61 (R u57 (R u53 Z3123 53) 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3803,(R u1 Z15 1),(R u1 Z15 1)⟩,Z976,(R u100 Z1773 100),(R u100 Z2689 100)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z3951 u29 29),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1163,(R u71 Z1997 71),Z2906⟩,⟨⟨Z574,Z4026,Z574,Z574⟩,Z1395,Z2259,Z3313⟩,⟨⟨Z786,(R Z4101 u63 63),Z786,Z786⟩,Z1569,(R Z2456 u64 64),Z3546⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3864,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R (R Z1025 u5 5) u29 29),(R u100 Z1833 100),Z2766⟩,⟨⟨Z428,Z3971,Z428,Z428⟩,Z1204,(R u100 Z2049 100),(R u122 Z2998 122)⟩,⟨⟨(R u6 Z642 6),Z4045,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1423,(R (R Z2327 u105 105) u125 125),Z3341⟩,⟨⟨Z849,(R Z4130 u62 62),Z849,Z849⟩,(R Z1609 u64 64),Z2541,Z3616⟩⟩,⟨⟨⟨Z141,(R Z3911 u29 29),Z141,Z141⟩,(R u6 Z1076 6),Z1883,(R u53 Z2818 53)⟩,⟨⟨Z480,Z3989,Z480,Z480⟩,(R Z1316 u89 89),(R u122 Z2163 122),(R u122 Z3195 122)⟩,⟨⟨Z686,(R Z4063 u29 29),Z686,Z686⟩,(R (R Z1505 u29 29) u62 62),Z2371,Z3403⟩,⟨⟨Z898,Z4149,Z898,Z898⟩,Z1638,(R (R Z2620 u49 49) u59 59),Z3696⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3932,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1120 7),(R u70 Z1946 70),Z2869⟩,⟨⟨Z524,Z4009,Z524,Z524⟩,Z1378,Z2226,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z735,(R Z4082 u29 29),Z735,Z735⟩,Z1528,Z2419,Z3489⟩,⟨Z931,(R Z1716 u36 36),Z2654,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3827,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,(R u100 Z1778 100),Z2695⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3957,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1178,(R u71 Z2003 71),Z2910⟩,⟨⟨Z578,(R Z4031 u63 63),Z578,Z578⟩,Z1405,(R u100 Z2264 100),Z3318⟩,⟨⟨Z791,Z4116,Z791,Z791⟩,Z1573,(R Z2461 u64 64),Z3568⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3881,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z1053 u69 69) u117 117),(R u100 Z1841 100),Z2793⟩,⟨⟨Z437,(R Z3975 u62 62),Z437,Z437⟩,Z1213,Z2117,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z650 6),(R Z4049 u29 29),(R u6 Z650 6),(R u6 Z650 6)⟩,Z1456,Z2342,Z3372⟩,⟨⟨Z856,(R Z4134 u45 45),Z856,Z856⟩,Z1614,(R (R Z2565 u49 49) u58 58),Z3632⟩⟩,⟨⟨⟨Z188,Z3917,Z188,Z188⟩,(R u70 Z1091 70),(R u6 Z1912 6),Z2839⟩,⟨⟨Z490,Z3995,Z490,Z490⟩,(R (R Z1345 u25 25) u59 59),(R (R Z2191 u41 41) u59 59),(R u122 Z3202 122)⟩,⟨⟨(R u7 Z704 7),(R Z4068 u45 45),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1510,Z2387,Z3422⟩,⟨⟨Z905,Z4154,Z905,Z905⟩,(R u1 Z1647 1),Z2639,Z3713⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3936 u62 62),(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1130 7),Z1952,(R Z2885 u64 64)⟩,⟨⟨Z528,(R Z4013 u63 63),Z528,Z528⟩,Z1382,Z2233,Z3294⟩,⟨⟨Z749,(R Z4087 u29 29),Z749,Z749⟩,Z1533,Z2424,Z3498⟩,⟨Z939,Z1725,Z2662,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3832,(R u65 Z26 65),(R u65 Z26 65)⟩,Z995,Z1786,(R u53 (R Z2723 u49 49) 53)⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R Z3961 u45 45),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1190,Z2019,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R (R (R Z604 u5 5) u29 29) u45 45),Z4035,(R (R (R Z604 u5 5) u29 29) u45 45),(R (R (R Z604 u5 5) u29 29) u45 45)⟩,Z1409,(R u100 Z2269 100),Z3324⟩,⟨⟨(R u1 Z804 1),(R Z4121 u62 62),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1579,Z2470,Z3577⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3900,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1057,(R u100 Z1847 100),(R Z2802 u117 117)⟩,⟨⟨Z451,Z3980,Z451,Z451⟩,Z1286,(R (R Z2140 u41 41) u58 58),(R u122 Z3090 122)⟩,⟨⟨(R u70 Z664 70),(R Z4054 u45 45),(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1476 u89 89) u125 125),Z2358,Z3378⟩,⟨⟨Z866,(R (R Z4139 u45 45) u63 63),Z866,Z866⟩,Z1623,Z2583,Z3645⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3921 u45 45),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u70 Z1100 70),(R u6 Z1923 6),Z2850⟩,⟨⟨Z503,Z3999,Z503,Z503⟩,(R (R Z1370 u89 89) u123 123),Z2214,Z3246⟩,⟨⟨(R u71 Z720 71),Z4073,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1514,Z2410,Z3437⟩,⟨⟨Z913,Z4162,Z913,Z913⟩,(R u65 Z1673 65),(R (R Z2644 u113 113) u123 123),Z3719⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3941,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u71 Z1146 71),(R u7 Z1971 7),Z2891⟩,⟨⟨Z552,Z4017,Z552,Z552⟩,Z1387,Z2242,Z3298⟩,⟨⟨Z758,Z4092,Z758,Z758⟩,(R (R Z1558 u29 29) u63 63),Z2430,Z3508⟩,⟨Z948,Z1744,Z2678,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3860,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1001,(R u100 Z1829 100),(R u53 Z2757 53)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3965,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1196,(R u100 Z2038 100),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z625,Z4040,Z625,Z625⟩,Z1414,Z2317,Z3333⟩,⟨⟨(R u65 Z830 65),Z4125,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1589,Z2484,Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3906,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1069 6),(R u100 Z1851 100),(R u53 Z2809 53)⟩,⟨⟨Z472,Z3984,Z472,Z472⟩,(R Z1295 u58 58),Z2156,Z3096⟩,⟨⟨(R u70 Z673 70),Z4059,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1480 u89 89) u125 125),Z2362,Z3385⟩,⟨⟨Z886,Z4144,Z886,Z886⟩,Z1634,Z2613,Z3670⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3926,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1110,(R u70 Z1938 70),(R Z2856 u117 117)⟩,⟨⟨Z516,Z4003,Z516,Z516⟩,(R (R Z1374 u89 89) u123 123),(R Z2221 u123 123),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u71 Z727 71),(R Z4077 u29 29),(R u71 Z727 71),(R u71 Z727 71)⟩,Z1519,Z2414,Z3446⟩,⟨⟨Z925,(R Z4166 u63 63),Z925,Z925⟩,Z1698,Z2648,Z3743⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3947,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1153 71),(R u7 Z1978 7),Z2896⟩,⟨⟨Z559,Z4022,Z559,Z559⟩,Z1391,Z2255,Z3305⟩,⟨⟨Z772,Z4096,Z772,Z772⟩,Z1564,Z2437,Z3517⟩,⟨Z952,Z1760,Z2682,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3808,(R u1 Z16 1),(R u1 Z16 1)⟩,Z977,(R u100 Z1774 100),(R u100 Z2690 100)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3952 u29 29),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1168,(R u71 Z1999 71),Z2907⟩,⟨⟨Z575,Z4028,Z575,Z575⟩,Z1402,(R u100 Z2260 100),Z3315⟩,⟨⟨Z787,Z4113,Z787,Z787⟩,Z1570,(R Z2458 u64 64),Z3550⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3866,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1032,(R u100 Z1834 100),Z2790⟩,⟨⟨Z431,Z3972,Z431,Z431⟩,Z1207,Z2051,Z3052⟩,⟨⟨(R u6 Z644 6),(R Z4046 u62 62),(R u6 Z644 6),(R u6 Z644 6)⟩,Z1424,(R (R Z2328 u105 105) u125 125),Z3351⟩,⟨⟨Z850,(R Z4131 u63 63),Z850,Z850⟩,(R Z1610 u64 64),Z2560,Z3619⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z3912 u29 29),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u6 Z1077 6),Z1889,(R u53 Z2819 53)⟩,⟨⟨Z481,Z3990,Z481,Z481⟩,Z1322,(R Z2165 u105 105),(R u122 Z3196 122)⟩,⟨⟨(R u7 Z691 7),Z4064,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1506 u29 29) u62 62),Z2377,Z3408⟩,⟨⟨Z900,Z4150,Z900,Z900⟩,Z1639,Z2626,Z3707⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3933,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1122 7),(R u70 Z1947 70),(R Z2880 u64 64)⟩,⟨⟨Z525,Z4010,Z525,Z525⟩,Z1379,Z2227,Z3291⟩,⟨⟨Z739,(R Z4083 u29 29),Z739,Z739⟩,Z1529,Z2420,Z3491⟩,⟨Z933,(R u100 Z1720 100),Z2656,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3828,(R u65 Z22 65),(R u65 Z22 65)⟩,Z984,(R u100 Z1780 100),(R u61 (R u53 Z2702 53) 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3958,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1181,(R u71 Z2004 71),Z2911⟩,⟨⟨Z579,Z4032,Z579,Z579⟩,Z1406,(R u100 Z2266 100),Z3319⟩,⟨⟨Z792,Z4117,Z792,Z792⟩,Z1575,Z2462,Z3570⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3896,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z1054 u69 69) u117 117),(R u100 Z1842 100),Z2794⟩,⟨⟨Z440,(R Z3976 u62 62),Z440,Z440⟩,Z1214,Z2132,(R (R Z3076 u58 58) u59 59)⟩,⟨⟨(R u6 Z651 6),Z4050,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1457,(R (R Z2353 u45 45) u62 62),Z3373⟩,⟨⟨Z858,(R Z4136 u45 45),Z858,Z858⟩,Z1616,(R Z2567 u58 58),Z3639⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3918,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1093 70),(R u6 Z1918 6),Z2840⟩,⟨⟨Z493,Z3996,Z493,Z493⟩,(R (R Z1346 u25 25) u59 59),(R (R Z2193 u41 41) u59 59),(R u122 Z3203 122)⟩,⟨⟨(R u7 Z706 7),Z4069,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1511,Z2389,Z3432⟩,⟨⟨Z907,Z4155,Z907,Z907⟩,(R u1 Z1653 1),(R (R Z2641 u113 113) u123 123),Z3715⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z3937 u63 63),(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1139 71),Z1958,Z2886⟩,⟨⟨Z530,(R Z4014 u63 63),Z530,Z530⟩,Z1384,Z2235,Z3295⟩,⟨⟨Z751,(R (R Z4088 u29 29) u62 62),Z751,Z751⟩,Z1534,Z2425,Z3500⟩,⟨Z942,(R u100 Z1730 100),Z2665,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,Z998,Z1789,Z2753⟩,⟨⟨(R u65 Z396 65),(R Z3962 u45 45),(R u65 Z396 65),(R u65 Z396 65)⟩,Z1191,Z2025,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z616,Z4037,Z616,Z616⟩,Z1410,Z2272,Z3327⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z4122 u63 63),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1581,Z2473,Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3901,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1060 6),(R u100 Z1848 100),(R Z2804 u117 117)⟩,⟨⟨Z460,Z3981,Z460,Z460⟩,(R (R Z1291 u25 25) u58 58),(R (R Z2141 u41 41) u58 58),(R u122 Z3091 122)⟩,⟨⟨(R u70 Z667 70),Z4055,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1477 u89 89) u125 125),Z2359,Z3380⟩,⟨⟨Z872,Z4140,Z872,Z872⟩,Z1626,(R Z2590 u113 113),Z3651⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3922 u45 45),(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1102 70),(R u6 Z1924 6),(R Z2853 u117 117)⟩,⟨⟨Z506,Z4000,Z506,Z506⟩,(R (R Z1371 u89 89) u123 123),(R (R Z2217 u105 105) u123 123),Z3247⟩,⟨⟨(R u71 Z721 71),Z4074,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1516,Z2411,Z3439⟩,⟨⟨Z916,(R Z4163 u62 62),Z916,Z916⟩,(R u65 Z1679 65),(R Z2645 u123 123),Z3721⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3942,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1148 71),(R u7 Z1973 7),Z2892⟩,⟨⟨Z553,(R Z4018 u29 29),Z553,Z553⟩,Z1388,(R u100 Z2251 100),Z3299⟩,⟨⟨Z760,(R Z4093 u45 45),Z760,Z760⟩,Z1561,Z2431,Z3509⟩,⟨Z949,Z1746,(R u100 Z2679 100),Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3861,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1002,(R u100 Z1830 100),(R u53 Z2759 53)⟩,⟨⟨Z421,Z3966,Z421,Z421⟩,Z1198,(R u100 Z2042 100),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R Z627 u69 69),Z4041,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1418,(R (R Z2323 u105 105) u125 125),Z3335⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4126,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1590,Z2485,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3907,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1071 6),Z1852,(R u53 Z2810 53)⟩,⟨⟨Z474,Z3986,Z474,Z474⟩,(R u122 Z1308 122),(R u122 Z2159 122),Z3097⟩,⟨⟨(R u70 Z674 70),Z4060,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1481,Z2363,Z3386⟩,⟨⟨Z895,(R Z4145 u62 62),Z895,Z895⟩,Z1635,(R (R Z2615 u49 49) u59 59),Z3689⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3927,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1113 7),(R u70 Z1940 70),(R Z2858 u117 117)⟩,⟨⟨Z519,Z4004,Z519,Z519⟩,Z1375,(R (R Z2222 u105 105) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u71 Z729 71),(R Z4079 u29 29),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1520,Z2415,Z3472⟩,⟨⟨Z926,(R (R Z4167 u62 62) u63 63),Z926,Z926⟩,Z1701,Z2649,Z3746⟩⟩,⟨⟨⟨Z315,Z3948,Z315,Z315⟩,(R u71 Z1155 71),(R u71 Z1988 71),Z2897⟩,⟨⟨Z561,(R Z4023 u45 45),Z561,Z561⟩,Z1392,Z2256,Z3306⟩,⟨⟨Z777,Z4098,Z777,Z777⟩,Z1565,Z2439,Z3519⟩,⟨Z957,Z1763,(R u100 Z2683 100),Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,Z979,(R u100 Z1775 100),(R u100 Z2692 100)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3953,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1172,(R u71 Z2000 71),Z2908⟩,⟨⟨Z576,Z4029,Z576,Z576⟩,Z1403,Z2261,Z3316⟩,⟨⟨Z789,(R Z4114 u45 45),Z789,Z789⟩,Z1571,(R Z2459 u64 64),Z3563⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3868,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1035,(R u100 Z1837 100),Z2791⟩,⟨⟨Z433,Z3973,Z433,Z433⟩,Z1210,(R u100 Z2054 100),(R (R (R Z3073 u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z647 6),(R Z4047 u63 63),(R u6 Z647 6),(R u6 Z647 6)⟩,Z1426,Z2329,Z3352⟩,⟨⟨Z852,(R Z4132 u45 45),Z852,Z852⟩,(R Z1612 u64 64),(R (R Z2562 u49 49) u58 58),Z3620⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3913,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u70 Z1086 70),(R (R Z1901 u69 69) u117 117),Z2837⟩,⟨⟨Z484,Z3993,Z484,Z484⟩,Z1339,Z2170,(R u122 Z3197 122)⟩,⟨⟨(R u7 Z695 7),Z4066,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1508,Z2381,Z3410⟩,⟨⟨Z902,(R Z4151 u62 62),Z902,Z902⟩,Z1640,Z2627,Z3708⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3934,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1127 7),(R u70 Z1949 70),(R Z2881 u64 64)⟩,⟨⟨Z526,(R Z4011 u62 62),Z526,Z526⟩,Z1380,Z2229,Z3292⟩,⟨⟨Z745,(R Z4084 u29 29),Z745,Z745⟩,Z1530,Z2421,Z3495⟩,⟨Z935,(R u100 Z1721 100),Z2658,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3829,(R u65 Z23 65),(R u65 Z23 65)⟩,Z989,Z1783,(R u53 Z2703 53)⟩,⟨⟨Z368,Z3959,Z368,Z368⟩,Z1184,Z2005,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z580,Z4033,Z580,Z580⟩,Z1407,(R u100 Z2267 100),Z3320⟩,⟨⟨(R u1 Z795 1),Z4119,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1576,Z2464,Z3572⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3897,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z1055 u69 69) u117 117),(R u100 Z1843 100),(R Z2800 u117 117)⟩,⟨⟨Z442,(R Z3977 u63 63),Z442,Z442⟩,Z1215,Z2135,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u6 Z653 6),Z4052,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1462,Z2356,Z3375⟩,⟨⟨Z860,(R Z4137 u45 45),Z860,Z860⟩,Z1617,Z2579,Z3641⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3919,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1097 70),(R u6 Z1920 6),Z2841⟩,⟨⟨Z495,(R Z3997 u45 45),Z495,Z495⟩,Z1354,(R (R Z2194 u41 41) u59 59),(R Z3208 u125 125)⟩,⟨⟨(R u71 Z714 71),Z4070,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1512,(R (R Z2406 u45 45) u63 63),Z3433⟩,⟨⟨Z909,(R Z4156 u62 62),Z909,Z909⟩,(R (R Z1661 u41 41) u49 49),(R (R Z2642 u113 113) u123 123),Z3716⟩⟩,⟨⟨⟨(R u71 Z308 71),(R Z3938 u63 63),(R u71 Z308 71),(R u71 Z308 71)⟩,(R u71 Z1142 71),(R u7 Z1965 7),Z2888⟩,⟨⟨Z550,Z4015,Z550,Z550⟩,Z1385,Z2236,Z3296⟩,⟨⟨Z752,(R (R Z4089 u29 29) u63 63),Z752,Z752⟩,Z1539,Z2427,Z3501⟩,⟨Z945,(R u100 Z1731 100),(R u100 Z2676 100),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,Z999,Z1798,(R u53 Z2754 53)⟩,⟨⟨(R u65 Z399 65),Z3963,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1193,(R Z2033 u36 36),(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨Z618,Z4038,Z618,Z618⟩,Z1411,Z2306,Z3328⟩,⟨⟨(R u65 Z821 65),(R Z4123 u45 45),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1585,Z2482,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3902,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1063 6),(R u100 Z1849 100),Z2806⟩,⟨⟨Z463,Z3982,Z463,Z463⟩,(R (R Z1292 u25 25) u58 58),(R Z2143 u58 58),(R u122 Z3093 122)⟩,⟨⟨(R u70 Z668 70),Z4056,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1478 u125 125),Z2360,Z3382⟩,⟨⟨Z875,Z4141,Z875,Z875⟩,Z1629,Z2594,Z3661⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3924,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1103 70),(R u6 Z1925 6),(R Z2854 u117 117)⟩,⟨⟨Z507,Z4001,Z507,Z507⟩,(R (R Z1372 u89 89) u123 123),(R (R Z2219 u105 105) u123 123),Z3257⟩,⟨⟨(R u71 Z723 71),(R Z4075 u62 62),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1517,Z2412,Z3441⟩,⟨⟨Z919,(R Z4164 u63 63),Z919,Z919⟩,(R (R Z1687 u105 105) u113 113),(R (R Z2646 u113 113) u123 123),Z3722⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3944,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1150 71),(R u7 Z1976 7),Z2893⟩,⟨⟨Z556,Z4019,Z556,Z556⟩,Z1389,Z2253,Z3300⟩,⟨⟨Z761,Z4094,Z761,Z761⟩,Z1562,Z2433,Z3512⟩,⟨Z950,Z1757,Z2680,Z3783⟩⟩⟩,⟨⟨⟨⟨Z35,Z3862,Z35,Z35⟩,Z1003,(R u100 Z1831 100),(R u53 Z2760 53)⟩,⟨⟨Z424,Z3967,Z424,Z424⟩,Z1200,(R u100 Z2043 100),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R Z628 u69 69),Z4042,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1419,(R (R Z2325 u105 105) u125 125),Z3337⟩,⟨⟨Z845,Z4128,Z845,Z845⟩,Z1595,Z2486,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3908,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1073 6),(R (R Z1874 u5 5) u45 45),Z2812⟩,⟨⟨Z477,(R Z3987 u29 29),Z477,Z477⟩,Z1312,(R u122 Z2160 122),Z3098⟩,⟨⟨(R u70 Z676 70),(R Z4061 u62 62),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1492,Z2365,Z3388⟩,⟨⟨Z896,(R Z4146 u63 63),Z896,Z896⟩,Z1636,(R (R Z2616 u49 49) u59 59),Z3690⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3928,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1116 7),(R u70 Z1941 70),Z2859⟩,⟨⟨Z521,Z4007,Z521,Z521⟩,Z1376,Z2223,(R Z3261 u125 125)⟩,⟨⟨(R u71 Z730 71),(R Z4080 u29 29),(R u71 Z730 71),(R u71 Z730 71)⟩,Z1522,Z2416,Z3479⟩,⟨Z928,Z1710,Z2651,Z3749⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3949,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1156 71),(R u71 Z1993 71),Z2902⟩,⟨⟨Z563,Z4024,Z563,Z563⟩,Z1393,(R u100 Z2257 100),Z3309⟩,⟨⟨Z781,Z4099,Z781,Z781⟩,Z1566,Z2444,Z3524⟩,⟨Z973,(R Z1768 u36 36),(R u100 Z2685 100),Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3826,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z981,(R u100 Z1777 100),(R u100 Z2693 100)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3954,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1174,(R u71 Z2002 71),Z2909⟩,⟨⟨Z577,(R Z4030 u62 62),Z577,Z577⟩,Z1404,Z2262,Z3317⟩,⟨⟨Z790,Z4115,Z790,Z790⟩,Z1572,(R Z2460 u64 64),Z3564⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3875,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1041,(R u100 Z1839 100),Z2792⟩,⟨⟨Z434,Z3974,Z434,Z434⟩,Z1212,Z2061,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z648 6),Z4048,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1427,Z2340,Z3353⟩,⟨⟨Z854,(R Z4133 u45 45),Z854,Z854⟩,(R Z1613 u64 64),(R (R Z2563 u49 49) u58 58),Z3629⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3914,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u70 Z1089 70),Z1905,Z2838⟩,⟨⟨Z487,Z3994,Z487,Z487⟩,(R (R Z1344 u25 25) u59 59),Z2188,Z3200⟩,⟨⟨(R u7 Z703 7),Z4067,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1509,Z2382,Z3413⟩,⟨⟨Z903,(R Z4152 u63 63),Z903,Z903⟩,(R u1 Z1644 1),Z2630,Z3712⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3935 u62 62),(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1129 7),(R u70 Z1951 70),(R Z2884 u64 64)⟩,⟨⟨Z527,(R Z4012 u62 62),Z527,Z527⟩,Z1381,Z2230,Z3293⟩,⟨⟨Z746,(R Z4086 u29 29),Z746,Z746⟩,Z1532,Z2422,Z3496⟩,⟨Z937,(R u100 Z1722 100),Z2660,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,Z992,Z1784,(R u61 (R u53 Z2715 53) 61)⟩,⟨⟨(R u1 Z370 1),Z3960,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1186,Z2011,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨Z581,(R Z4034 u29 29),Z581,Z581⟩,Z1408,Z2268,Z3321⟩,⟨⟨(R u1 Z798 1),Z4120,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1578,Z2468,Z3574⟩⟩,⟨⟨⟨Z88,Z3898,Z88,Z88⟩,(R (R Z1056 u69 69) u117 117),(R u100 Z1846 100),(R Z2801 u117 117)⟩,⟨⟨Z448,(R Z3978 u63 63),Z448,Z448⟩,Z1269,(R (R Z2138 u41 41) u58 58),(R u122 Z3089 122)⟩,⟨⟨(R u70 Z661 70),Z4053,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1468,Z2357,Z3376⟩,⟨⟨Z863,(R (R Z4138 u45 45) u62 62),Z863,Z863⟩,Z1620,(R u122 Z2581 122),Z3642⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3920,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1099 70),(R u6 Z1921 6),Z2849⟩,⟨⟨Z501,(R Z3998 u45 45),Z501,Z501⟩,Z1365,(R (R Z2196 u41 41) u59 59),Z3245⟩,⟨⟨(R u71 Z717 71),Z4071,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1513,Z2409,Z3436⟩,⟨⟨Z911,(R Z4157 u63 63),Z911,Z911⟩,(R u65 Z1670 65),(R Z2643 u113 113),Z3718⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3940,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u71 Z1144 71),(R u7 Z1967 7),Z2890⟩,⟨⟨Z551,Z4016,Z551,Z551⟩,Z1386,Z2239,Z3297⟩,⟨⟨Z755,Z4091,Z755,Z755⟩,Z1540,Z2429,Z3505⟩,⟨Z947,(R u100 Z1733 100),Z2677,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1000,(R u100 Z1828 100),(R u53 Z2756 53)⟩,⟨⟨(R u65 Z405 65),Z3964,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1194,(R Z2034 u36 36),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z622,(R Z4039 u45 45),Z622,Z622⟩,Z1413,Z2311,Z3331⟩,⟨⟨(R u65 Z824 65),Z4124,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1587,Z2483,Z3598⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3904,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1065 6),(R u100 Z1850 100),(R u53 Z2807 53)⟩,⟨⟨Z468,Z3983,Z468,Z468⟩,(R (R Z1293 u25 25) u58 58),(R u122 Z2155 122),(R u122 Z3094 122)⟩,⟨⟨(R u70 Z670 70),Z4057,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1479 u89 89) u125 125),Z2361,Z3384⟩,⟨⟨Z882,Z4143,Z882,Z882⟩,Z1633,Z2601,Z3663⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3925,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1105,(R u70 Z1935 70),(R Z2855 u117 117)⟩,⟨⟨Z510,Z4002,Z510,Z510⟩,(R Z1373 u123 123),(R (R Z2220 u105 105) u123 123),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u71 Z726 71),(R Z4076 u63 63),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1518,Z2413,Z3443⟩,⟨⟨Z921,(R Z4165 u62 62),Z921,Z921⟩,Z1693,Z2647,Z3724⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3946,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1152 71),(R u7 Z1977 7),Z2894⟩,⟨⟨Z557,Z4021,Z557,Z557⟩,Z1390,(R u100 Z2254 100),Z3304⟩,⟨⟨Z771,Z4095,Z771,Z771⟩,Z1563,Z2435,Z3515⟩,⟨Z951,Z1758,(R u100 Z2681 100),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3863,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u53 Z1011 53),(R u100 Z1832 100),Z2765⟩,⟨⟨Z425,Z3968,Z425,Z425⟩,Z1202,(R u100 Z2048 100),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z633,Z4044,Z633,Z633⟩,Z1421,(R Z2326 u125 125),Z3339⟩,⟨⟨Z847,Z4129,Z847,Z847⟩,Z1601,Z2487,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3910,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1074 6),Z1880,Z2813⟩,⟨⟨Z478,(R Z3988 u29 29),Z478,Z478⟩,(R u122 Z1314 122),Z2161,(R Z3103 u123 123)⟩,⟨⟨(R u70 Z679 70),(R Z4062 u63 63),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1493,Z2369,Z3390⟩,⟨⟨Z897,Z4147,Z897,Z897⟩,Z1637,(R (R Z2618 u49 49) u59 59),Z3691⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3931,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1118 7),(R u70 Z1944 70),Z2863⟩,⟨⟨Z522,Z4008,Z522,Z522⟩,Z1377,Z2224,(R Z3262 u123 123)⟩,⟨⟨(R u71 Z732 71),(R (R Z4081 u29 29) u45 45),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1523,Z2418,Z3488⟩,⟨Z929,(R Z1715 u36 36),Z2652,Z3756⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3950,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1158,(R u71 Z1994 71),Z2903⟩,⟨⟨Z564,Z4025,Z564,Z564⟩,Z1394,(R u100 Z2258 100),Z3310⟩,⟨⟨Z784,(R Z4100 u62 62),Z784,Z784⟩,Z1567,Z2450,Z3545⟩,⟨Z975,(R Z1769 u36 36),(R u100 Z2687 100),Z3792⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
