import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s1805103 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 92369177608216) (lf 286739) (lf 286739)) (lf 16040452267) (lf 1513271052884099148) (lf 62129856929895)) (node (node (lf 118209782210711) (lf 126456320278586) (lf 118209782210711) (lf 118209782210711)) (lf 35737953558553) (lf 121510733373595) (lf 1024107)) (node (node (lf 10625612834976808796184) (lf 131957099724906) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9298023808193998979228) (lf 1843297) (lf 3350935)) (node (lf 26940786663461) (lf 117111747289283) (lf 57731273498665) (lf 3424579))) (node (node (node (lf 148439304618014) (lf 98967321215016) (lf 148439304618014) (lf 148439304618014)) (lf 864788446912544936) (lf 51132995510293) (lf 140203907735759)) (node (node (lf 7969822190145161576596) (lf 1736788) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416622761) (lf 68725987057741) (lf 140754468831452)) (node (lf 8338730055520019054755) (lf 140200686117051) (lf 15772459235) (lf 3162383)) (node (lf 8560118009301034107016) (lf 117661570228418) (lf 131407546245291) (lf 3408215))) (node (node (node (lf 1220629) (lf 105565196386356) (lf 1220629) (lf 1220629)) (lf 11363464596172608667668) (lf 1540282755513507910) (lf 62129856946225)) (node (node (lf 1286173) (lf 131955623329876) (lf 1286173) (lf 1286173)) (lf 855787295844221098) (lf 9298167940976811344028) (lf 70927023841393)) (node (lf 125905692598437) (lf 35738356260897) (lf 130307497681093) (lf 3227941)) (node (lf 3288703013) (lf 1679437) (lf 68726792478821) (lf 3539301))) (node (node (node (lf 954862087519273109) (lf 117659958689846) (lf 954862087519273109) (lf 954862087519273109)) (lf 105015777091763) (lf 53332287348761) (lf 9445818464106941382832)) (node (node (lf 6375596055) (lf 139652607492186) (lf 6375596055) (lf 6375596055)) (lf 139101174472891) (lf 123710025195679) (lf 17249067201)) (node (lf 10846928735012546469922) (lf 1450199766641705027) (lf 13208364209916567142438) (lf 3506485)) (node (lf 15906349229) (lf 6375989323) (lf 139104127639757) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 105563317338136) (lf 1597587) (lf 1597587)) (lf 8781505959783715651750) (lf 131956429430988) (lf 62129856897071)) (node (node (lf 963870386419859607) (lf 139650460008506) (lf 963870386419859607) (lf 963870386419859607)) (lf 106115288719541) (lf 999920078253867210) (lf 1040475)) (node (node (lf 1008911880453062808) (lf 139654083887216) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 35738356244511) (lf 106390194929471084095537184) (lf 3547567)) (node (lf 89464347826477860678565896) (lf 116561924366530) (lf 128108608659625) (lf 3342661))) (node (node (node (lf 13825851550) (lf 1376296) (lf 13825851550) (lf 13825851550)) (lf 12282405043) (lf 121510330785941) (lf 131407411994799)) (node (node (lf 10404369013426501156891) (lf 1867876) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 12416524441) (lf 123709890977949) (lf 1153060608667254972)) (node (lf 29140078370853) (lf 105015911309471) (lf 15504007363) (lf 3293455)) (node (lf 102815948431523) (lf 12175256455500821782594) (lf 131407411962059) (lf 3539287))) (node (node (node (lf 99516071190675) (lf 119858847760436) (lf 99516071190675) (lf 99516071190675)) (lf 101716973740197) (lf 119311441748167) (lf 111225898279995991999184976)) (node (node (lf 10537361557) (lf 123159664394326) (lf 10537361557) (lf 10537361557)) (lf 855786745484361882) (lf 53332690034775) (lf 70927023743041)) (node (lf 1026915284316102818) (lf 96718788228421268019740704) (lf 128108474179749) (lf 3375401)) (node (lf 7315234853) (lf 14832738507) (lf 68727060930637) (lf 3457383))) (node (node (node (lf 47832447000599) (lf 126456051843126) (lf 47832447000599) (lf 47832447000599)) (lf 100617327796375) (lf 15101272279) (lf 1728691)) (node (node (lf 14966595743) (lf 131956428636256) (lf 14966595743) (lf 14966595743)) (lf 139100906021037) (lf 122610245099727) (lf 17249050817)) (node (lf 127005338443943) (lf 15235326147) (lf 131407277777095) (lf 3424567)) (node (lf 7449485359) (lf 14027448523) (lf 132507057823917) (lf 3187075)))) (node (node (node (node (lf 17717067785) (lf 119856968712216) (lf 17717067785) (lf 17717067785)) (lf 35737416605737) (lf 14295916691) (lf 110621361578709332567638062)) (node (node (lf 84628054252200188107210772) (lf 119859653066816) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106115288719513) (lf 999919527894007962) (lf 745531)) (node (lf 11476967587) (lf 69823350956087) (lf 123710025212065) (lf 3227913)) (node (lf 101716705222821) (lf 125358554316997) (lf 16175145189) (lf 3342673))) (node (node (node (lf 12013707411) (lf 125355600674856) (lf 12013707411) (lf 12013707411)) (lf 12550856883) (lf 121510330671253) (lf 140203773452463)) (node (node (lf 120409073885339) (lf 2064508) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559979) (lf 139103053766861) (lf 141304358887615)) (node (lf 10773132750418941878306) (lf 140200551833775) (lf 8634112179769926238370) (lf 3277079)) (node (lf 129204361715875) (lf 120410282221763) (lf 1071986469458690250) (lf 3440993))) (node (node (node (lf 117110136283283) (lf 128654940913716) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571348) (lf 999917878962176198) (lf 132507192107185)) (node (node (lf 12684894365) (lf 131955757547606) (lf 12684894365) (lf 12684894365)) (lf 35738221977645) (lf 69825498701911) (lf 70926889394241)) (node (lf 1368103) (lf 106115557171361) (lf 1044961022799544484) (lf 3522857)) (node (lf 11611234469) (lf 15906513101) (lf 110016824868412175078228012) (lf 3309933))) (node (node (node (lf 100615582834835) (lf 139650191573046) (lf 100615582834835) (lf 100615582834835)) (lf 828762948696850582) (lf 15101272217) (lf 17248755897)) (node (node (lf 12819095703) (lf 128658162139236) (lf 12819095703) (lf 12819095703)) (lf 139101174472885) (lf 140202699612319) (lf 17248821441)) (node (lf 127005875298467) (lf 14161633475) (lf 131407143297191) (lf 3178813)) (node (lf 7449468967) (lf 14966972619) (lf 139104127590573) (lf 3441021)))) (node (node (node (node (lf 1417373) (lf 128653061865496) (lf 1417373) (lf 1417373)) (lf 106114751783085) (lf 14698569923) (lf 132507192090799)) (node (node (lf 119307280490633) (lf 128655746220096) (lf 119307280490633) (lf 119307280490633)) (lf 12416639129) (lf 68725718605909) (lf 141304224653533)) (node (lf 12013854883) (lf 96114251527134608856825886) (lf 8302034753247350751392) (lf 3244301)) (node (lf 6789194545579406164104) (lf 118211393151171) (lf 1925227) (lf 3473749))) (node (node (node (lf 14161207443) (lf 138549740404776) (lf 14161207443) (lf 14161207443)) (lf 12550824083) (lf 990909030104334484) (lf 9372026984762365821102)) (node (node (lf 120409073868947) (lf 123159530176596) (lf 120409073868947) (lf 120409073868947)) (lf 105015911276715) (lf 139103053717709) (lf 140754603065534)) (node (lf 125905424130211) (lf 9371810785588483047582) (lf 1603338648727093284) (lf 3490073)) (node (lf 1053937981860438178) (lf 129207314800843) (lf 1071985919098699946) (lf 3375461))) (node (node (node (lf 117110136348821) (lf 102266795671606) (lf 117110136348821) (lf 117110136348821)) (lf 1499191) (lf 999917328870719638) (lf 9445818464107210014928)) (node (node (lf 14832607389) (lf 126458467762266) (lf 14832607389) (lf 14832607389)) (lf 95509714830349899919622172) (lf 69825364418591) (lf 141304359002337)) (node (lf 56628540153895) (lf 9445602264933327044768) (lf 57731273252903) (lf 3375413)) (node (lf 12685025453) (lf 8707854109071898132676) (lf 132507057873069) (lf 3375473))) (node (node (node (lf 118209782161559) (lf 117660227125306) (lf 118209782161559) (lf 118209782161559)) (lf 35737953558581) (lf 122610379350219) (lf 17181638840)) (node (node (lf 1318945) (lf 128658296356966) (lf 1318945) (lf 1318945)) (lf 139100905971869) (lf 8265145767599913156766) (lf 3195139)) (node (lf 1035927981128999074) (lf 46734412128323) (lf 1071984270166769830) (lf 3408193)) (node (lf 12819243183) (lf 16040845519) (lf 9298240007368015970476) (lf 3383707))))) (node (node (node (node (node (lf 548899) (lf 98966247473176) (lf 548899) (lf 548899)) (lf 12819226791) (lf 123159329751244) (lf 69826572574827)) (node (node (lf 819742003801809042) (lf 128655343566906) (lf 819742003801809042) (lf 819742003801809042)) (lf 35737953542185) (lf 122610245066955) (lf 1024091)) (node (node (lf 864779649745649816) (lf 138554169589866) (lf 864779649745649816) (lf 864779649745649816)) (lf 1564735) (lf 53332690051153) (lf 3449251)) (node (lf 89464347826477860678582308) (lf 125907840311491) (lf 62129454243881) (lf 3490115))) (node (node (node (lf 1433759) (lf 100066832859176) (lf 1433759) (lf 1433759)) (lf 1080961229026328744) (lf 1531274456747122756) (lf 140203907735727)) (node (node (lf 7969822186296669536392) (lf 1753174) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416622745) (lf 123709890978005) (lf 140754468831420)) (node (lf 1351717) (lf 140200686117039) (lf 15369789635) (lf 3211535)) (node (lf 10994520702001000833058) (lf 126457663250626) (lf 130307900334283) (lf 3424599))) (node (node (node (lf 46732801122323) (lf 1474612) (lf 46732801122323) (lf 46732801122323)) (lf 1387141674337476644) (lf 1540282755513507862) (lf 70926084202545)) (node (node (lf 2214830101) (lf 138552693194836) (lf 2214830101) (lf 2214830101)) (lf 855787295844221082) (lf 9298167940976811278492) (lf 70927023841377)) (node (lf 125906229469349) (lf 96718788228421268288241712) (lf 130307497681061) (lf 3326245)) (node (lf 4094042157) (lf 5167996997) (lf 68727060930661) (lf 3359079))) (node (node (node (lf 1237015) (lf 119858981978166) (lf 1237015) (lf 1237015)) (lf 101717107957927) (lf 53332287332377) (lf 9445818463007429755056)) (node (node (lf 6375858207) (lf 125359358771296) (lf 6375858207) (lf 6375858207)) (lf 103916399665325) (lf 140202833862871) (lf 141304358772929)) (node (lf 100616656707747) (lf 13356277955) (lf 1612349146650951718) (lf 3522869)) (node (lf 8707709976289488486564) (lf 6375989319) (lf 139104127639725) (lf 3506545)))) (node (node (node (node (lf 1597603) (lf 1245208) (lf 1597603) (lf 1597603)) (lf 1450033) (lf 14430150867) (lf 69826438324327)) (node (node (lf 963870386419851410) (lf 1572928) (lf 963870386419851410) (lf 963870386419851410)) (lf 101717107974313) (lf 999920078253867162) (lf 1040443)) (node (node (lf 2617548835) (lf 139654889193596) (lf 2617548835) (lf 2617548835)) (lf 69823350956091) (lf 106390194929471083827036192) (lf 3383707)) (node (lf 101716168335525) (lf 125358017388738) (lf 16175145191) (lf 3162443))) (node (node (node (lf 1234000593027235859) (lf 116559507521576) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12550840499) (lf 121510599237829) (lf 140203773485263)) (node (node (lf 102815008792731) (lf 1884262) (lf 102815008792731) (lf 102815008792731)) (lf 7084382990303170461848) (lf 121510733455565) (lf 2089087)) (node (lf 55528357437477) (lf 140200551866551) (lf 15504007331) (lf 3326223)) (node (lf 129204227498147) (lf 12175328519692063703115) (lf 131407411962027) (lf 3318163))) (node (node (node (lf 117108257235091) (lf 123157382692916) (lf 117108257235091) (lf 117108257235091)) (lf 101716973740181) (lf 122610110881991) (lf 111225898279995991999184944)) (node (node (lf 12684861595) (lf 125358687682646) (lf 12684861595) (lf 12684861595)) (lf 1548349) (lf 69825498701915) (lf 70927023611969)) (node (lf 1026919682362613922) (lf 96718788228420168508112928) (lf 130307497435301) (lf 3408169)) (node (lf 7315365933) (lf 15906480331) (lf 68727060930605) (lf 3506535))) (node (node (node (lf 47832446984211) (lf 128655075131446) (lf 47832446984211) (lf 47832446984211)) (lf 105015642742935) (lf 14564384921) (lf 15168323762)) (node (node (lf 10671579287) (lf 138553498501216) (lf 10671579287) (lf 10671579287)) (lf 139100906021021) (lf 140202699612375) (lf 141304224686305)) (node (lf 127005875314855) (lf 13624729795) (lf 131407277777063) (lf 3473719)) (node (lf 3154468903) (lf 14966989007) (lf 139104396091597) (lf 3219847)))) (node (node (node (node (lf 1245321) (lf 123155503644696) (lf 1245321) (lf 1245321)) (lf 62126769446957) (lf 14698602707) (lf 132507192090855)) (node (node (lf 84628054252200188107194376) (lf 123158187999296) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12953526455) (lf 1810525) (lf 2072701)) (node (lf 12013838499) (lf 69823350956079) (lf 123710025113761) (lf 3326217)) (node (lf 128104984289445) (lf 1630279) (lf 15638241449) (lf 3375445))) (node (node (node (lf 14161191059) (lf 126455112319016) (lf 14161191059) (lf 14161191059)) (lf 12282388643) (lf 990910679573217476) (lf 9372026984762366017742)) (node (node (lf 102815008776339) (lf 2080894) (lf 102815008776339) (lf 102815008776339)) (lf 105016045559963) (lf 139103053766813) (lf 141304358756543)) (node (lf 10773348923201055662114) (lf 140200551833759) (lf 1876069) (lf 3375385)) (node (lf 129205167055019) (lf 129206375243971) (lf 1071986469458690218) (lf 3490145))) (node (node (node (lf 99516339658901) (lf 131953475846196) (lf 99516339658901) (lf 99516339658901)) (lf 828761849185206420) (lf 999917878962176150) (lf 141303419363561)) (node (node (lf 14832378013) (lf 138552827412566) (lf 14832378013) (lf 14832378013)) (lf 35738221977629) (lf 53332690001951) (lf 70926084087873)) (node (lf 25841275035683) (lf 9445602264933595545776) (lf 1062975421309026468) (lf 3195179)) (node (lf 12684992683) (lf 14832738501) (lf 132507057873125) (lf 3342701))) (node (node (node (lf 118207768879251) (lf 105565599039546) (lf 118207768879251) (lf 118207768879251)) (lf 855785096552431766) (lf 1008925627905638552) (lf 15638143161)) (node (node (lf 14966579351) (lf 131956697071716) (lf 14966579351) (lf 14966579351)) (lf 139101174472877) (lf 140202699579599) (lf 9482770506746634698944)) (node (lf 127005875364007) (lf 15235375299) (lf 1071984270166999238) (lf 3277119)) (node (lf 7449600047) (lf 16040714443) (lf 9298240007368016167116) (lf 3506557)))) (node (node (node (node (lf 1679517) (lf 131951596797976) (lf 1679517) (lf 1679517)) (lf 106114751783081) (lf 14698569875) (lf 140203907735783)) (node (node (lf 119309428007061) (lf 131954281152576) (lf 119309428007061) (lf 119309428007061)) (lf 106115288703145) (lf 53332555767885) (lf 141304224653501)) (node (lf 15235080355) (lf 106115691405495) (lf 9445746397716005126304) (lf 3260685)) (node (lf 8560081976655523119240) (lf 127007486173379) (lf 7449976939) (lf 3490133))) (node (node (node (lf 12013756563) (lf 139649252048936) (lf 12013756563) (lf 12013756563)) (lf 6863008549520194945170) (lf 990910679573102740) (lf 9372026984762097385646)) (node (node (lf 837756402579759250) (lf 125358553464916) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911276699) (lf 139103053717661) (lf 140754602934462)) (node (lf 125905692565667) (lf 9371806279240076607646) (lf 130307766132963) (lf 3522841)) (node (lf 1053944579064430763) (lf 129207314768067) (lf 1941613) (lf 3391845))) (node (node (node (lf 810733705035423890) (lf 105565330604086) (lf 810733705035423890) (lf 810733705035423890)) (lf 1396149973103861798) (lf 1777753) (lf 9445818464107210014896)) (node (node (lf 1302559) (lf 128657491050586) (lf 1302559) (lf 1302559)) (lf 106115557187765) (lf 123710025195735) (lf 141304359002305)) (node (lf 56628003266595) (lf 9445602263833815416992) (lf 1612349146718330950) (lf 3391797)) (node (lf 15906250925) (lf 1695823) (lf 139104127639781) (lf 3408241))) (node (node (node (lf 100615985488019) (lf 119859250413626) (lf 100615985488019) (lf 100615985488019)) (lf 31339772813353) (lf 122610379350171) (lf 15571026104)) (node (node (lf 53330676293663) (lf 131956831289446) (lf 53330676293663) (lf 53330676293663)) (lf 7084401006900703232156) (lf 9371954918371161194654) (lf 3219847)) (node (lf 1035927981531660455) (lf 55531042021443) (lf 1071983720075411622) (lf 3440961)) (node (lf 16040468655) (lf 8781650092566125297862) (lf 9298226494919463764140) (lf 3441023))))) (node (node (node (node (node (lf 141841429446674) (lf 100065759117336) (lf 141841429446674) (lf 141841429446674)) (lf 16040452263) (lf 131955422773452) (lf 69826572574823)) (node (node (lf 963857191877664914) (lf 131953878499386) (lf 963857191877664914) (lf 963857191877664914)) (lf 35737953542169) (lf 122610245066907) (lf 1024059)) (node (node (lf 1008894837821505688) (lf 139653681234026) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 35738356244535) (lf 53332689952801) (lf 3482023)) (node (lf 89464347826474012186542088) (lf 125908377182403) (lf 62129454227497) (lf 3178821))) (node (node (node (lf 1695903) (lf 102265856147496) (lf 1695903) (lf 1695903)) (lf 1080969475564880044) (lf 1531274456747122708) (lf 140203773485287)) (node (node (lf 7969822190145161576584) (lf 1785946) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 12953526441) (lf 123709890977997) (lf 140754468700348)) (node (lf 55528088969251) (lf 140200686117023) (lf 15369789603) (lf 3244303)) (node (lf 102816082665643) (lf 126458200121538) (lf 130307900334251) (lf 3473751))) (node (node (node (lf 46732801155093) (lf 116560312827956) (lf 46732801155093) (lf 46732801155093)) (lf 1387141674337476628) (lf 1540279456911376406) (lf 62129722695761)) (node (node (lf 4093878293) (lf 139652204838996) (lf 4093878293) (lf 4093878293)) (lf 855787295844155546) (lf 9298167940976408625308) (lf 70927023841345)) (node (lf 125906229502117) (lf 96718788228421268288241696) (lf 130307766132933) (lf 3162407)) (node (lf 7315267629) (lf 7315497029) (lf 62129722662989) (lf 3408231))) (node (node (node (lf 47830433718291) (lf 123157516910646) (lf 47830433718291) (lf 47830433718291)) (lf 105015777091735) (lf 14564384981) (lf 1859795)) (node (node (lf 10805829787) (lf 126458870415456) (lf 10805829787) (lf 10805829787)) (lf 103916399665309) (lf 140202833862863) (lf 17249050865)) (node (lf 127004935774371) (lf 13624713411) (lf 131407277777123) (lf 3359031)) (node (lf 1433647) (lf 7449731143) (lf 139104396091621) (lf 3252619)))) (node (node (node (node (lf 13020446866) (lf 116558433779736) (lf 13020446866) (lf 13020446866)) (lf 62125695688745) (lf 14698586323) (lf 61030076833839)) (node (node (lf 1253401) (lf 116561118134336) (lf 1253401) (lf 1253401)) (lf 101717107974297) (lf 999920078253801626) (lf 876635)) (node (lf 2886000675) (lf 35738356211759) (lf 106390194929469984315408416) (lf 3178761)) (node (lf 128104447402149) (lf 125358554259650) (lf 132506789404841) (lf 3195211))) (node (node (node (lf 10134659219) (lf 117659019165736) (lf 10134659219) (lf 10134659219)) (lf 12148170915) (lf 121510599237781) (lf 140203773485231)) (node (node (lf 120407194837147) (lf 1917034) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 139103053766869) (lf 14093889002892771967038)) (node (lf 55528894308389) (lf 140200551866543) (lf 15772442819) (lf 3424531)) (node (lf 129205167038635) (lf 113813212455107) (lf 131407411765419) (lf 3375457))) (node (node (node (lf 99516339626131) (lf 125356405981236) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 122609976631447) (lf 111225898279995991730552880)) (node (node (lf 14832345243) (lf 126458199326806) (lf 14832345243) (lf 14832345243)) (lf 35738222026805) (lf 53332690034719) (lf 70926889525345)) (node (lf 1026919682631049378) (lf 106115691389105) (lf 1062977070778040516) (lf 3424553)) (node (lf 90673421238059478307651620) (lf 14027432133) (lf 110016382146554406048989228) (lf 3539303))) (node (node (node (lf 47832447049751) (lf 131953610063926) (lf 47832447049751) (lf 47832447049751)) (lf 855785096552530086) (lf 15101272277) (lf 17248887001)) (node (node (lf 12819095707) (lf 139653010145376) (lf 12819095707) (lf 12819095707)) (lf 106115557138605) (lf 122610245099679) (lf 141304224686273)) (node (lf 100617059360931) (lf 14161600707) (lf 128108608413863) (lf 3506487)) (node (lf 7449468971) (lf 16040730831) (lf 139104396091565) (lf 3391869)))) (node (node (node (node (lf 1376393) (lf 125354526933016) (lf 1376393) (lf 1376393)) (lf 62126769446953) (lf 14430134467) (lf 140203907735787)) (node (node (lf 101715094462613) (lf 125357211287616) (lf 101715094462613) (lf 101715094462613)) (lf 101717107875993) (lf 53332555817045) (lf 8389500989)) (node (lf 15235063971) (lf 69823350956063) (lf 123709890961617) (lf 3178765)) (node (lf 128105521160357) (lf 56630687883331) (lf 16175145129) (lf 3391829))) (node (node (node (lf 10403111059) (lf 128654135607336) (lf 10403111059) (lf 10403111059)) (lf 12282388627) (lf 990910679573217428) (lf 9372026984762366017710)) (node (node (lf 120407194820755) (lf 117661971955796) (lf 120407194820755) (lf 120407194820755)) (lf 103916399648923) (lf 139103322218701) (lf 140203773386943)) (node (lf 95119098552483) (lf 7084410014100092207262) (lf 1603340847951945796) (lf 3408153)) (node (lf 129205167022243) (lf 129207314784459) (lf 1071986469458493610) (lf 3514795))) (node (node (node (lf 117108525703317) (lf 138550545711156) (lf 117108525703317) (lf 117108525703317)) (lf 846776247694688404) (lf 972895731106496662) (lf 132507192074417)) (node (node (lf 12684861589) (lf 139652339056726) (lf 12684861589) (lf 12684861589)) (lf 68723839311925) (lf 52232909938767) (lf 17249067261)) (node (lf 56627600613411) (lf 9445602264933595545760) (lf 1062977070777794724) (lf 3309867)) (node (lf 15906218155) (lf 15906480325) (lf 139104396091627) (lf 3285391))) (node (node (node (lf 100615985504407) (lf 1523770) (lf 100615985504407) (lf 100615985504407)) (lf 855784546461073558) (lf 1794139) (lf 17181769944)) (node (node (lf 14966841503) (lf 138553766936676) (lf 14966841503) (lf 14966841503)) (lf 139101174472861) (lf 140202699579551) (lf 3162371)) (node (lf 819750800968704162) (lf 8338874188302428700867) (lf 1071984270166999206) (lf 3350935)) (node (lf 11879702699) (lf 14966972615) (lf 9298240007368016167084) (lf 3539325)))) (node (node (node (node (lf 1679533) (lf 138548666662936) (lf 1679533) (lf 1679533)) (lf 132504104607919) (lf 8043744303020015894674) (lf 132507192058063)) (node (node (lf 6789122479188201341064) (lf 138551351017536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12953526453) (lf 68725987057749) (lf 141304224522429)) (node (lf 12013887651) (lf 106115691405487) (lf 9445746397715736690848) (lf 3293453)) (node (lf 8560118005452542083208) (lf 127008023044291) (lf 13355938164705535279146) (lf 3539285))) (node (node (node (lf 14161240211) (lf 100067638165556) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 1761367) (lf 1974385)) (node (node (lf 981871590655615122) (lf 126458065109076) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911211163) (lf 9298167940976811344076) (lf 140203706269886)) (node (lf 125906229436579) (lf 1581121) (lf 128108474425541) (lf 3162395)) (node (lf 1053944579064422562) (lf 981897982156300482) (lf 62129722712165) (lf 3424613))) (node (node (node (lf 954848893111279762) (lf 1490998) (lf 954848893111279762) (lf 954848893111279762)) (lf 1396149973103861782) (lf 53332287348821) (lf 8892402629997261095088)) (node (node (lf 2214846487) (lf 131956025983066) (lf 2214846487) (lf 2214846487)) (lf 106115557187757) (lf 123710025195727) (lf 17249067249)) (node (lf 56628540137507) (lf 4765294659) (lf 1612349146718330918) (lf 3424565)) (node (lf 12684992677) (lf 5436465223) (lf 130307900350669) (lf 3441009))) (node (node (node (lf 118208171532435) (lf 123157785346106) (lf 118208171532435) (lf 118208171532435)) (lf 31339772813337) (lf 121510733439179) (lf 140753059381432)) (node (node (lf 53330676293661) (lf 138553901154406) (lf 53330676293661) (lf 53330676293661)) (lf 9298023808194401697964) (lf 9371954918371161129118) (lf 3260675)) (node (lf 1035927981531652258) (lf 55531042086981) (lf 1908841) (lf 3522881)) (node (lf 11745452199) (lf 62128917192783) (lf 9298240007367613317292) (lf 3473791))))) (node (node (node (node (node (lf 1335443) (lf 102264782405656) (lf 1335443) (lf 1335443)) (lf 16040583343) (lf 131956429430990) (lf 62129856897103)) (node (node (lf 963870386017198226) (lf 138550948364346) (lf 963870386017198226) (lf 963870386017198226)) (lf 35737953443865) (lf 122610245001371) (lf 1040491)) (node (node (lf 1008911880453079196) (lf 138554572243056) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 35738356244527) (lf 106390194929471084095537232) (lf 3514795)) (node (lf 89464347826477860678582280) (lf 125908377247941) (lf 15638257893) (lf 3227973))) (node (node (node (lf 1695919) (lf 105564391079976) (lf 1695919) (lf 1695919)) (lf 1080969475564880040) (lf 1531272257522401300) (lf 131407411994831)) (node (node (lf 7969822190145161560200) (lf 1835104) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953526425) (lf 139103322218715) (lf 139104060407996)) (node (lf 55528894275619) (lf 105015911309487) (lf 15772475619) (lf 3260687)) (node (lf 129204361732267) (lf 126458200178887) (lf 130307900137643) (lf 3490135))) (node (node (node (lf 46732801187861) (lf 117659824472116) (lf 46732801187861) (lf 46732801187861)) (lf 1387139475112755220) (lf 122610110882003) (lf 62129722695729)) (node (node (lf 10805813403) (lf 119861129461846) (lf 10805813403) (lf 10805813403)) (lf 846779546229620890) (lf 1826911) (lf 70927023743073)) (node (lf 810742502202319010) (lf 96718788228421268288176160) (lf 130307766132901) (lf 3309863)) (node (lf 4094009381) (lf 13758980293) (lf 62129722662957) (lf 3424615))) (node (node (node (lf 47830836387863) (lf 125356540198966) (lf 47830836387863) (lf 47830836387863)) (lf 105015642841239) (lf 119311441764505) (lf 1859763)) (node (node (lf 12819112095) (lf 128657893703776) (lf 12819112095) (lf 12819112095)) (lf 139100906021045) (lf 140202833862815) (lf 17249050849)) (node (lf 100617059377319) (lf 14161584323) (lf 128108608643239) (lf 3408183)) (node (lf 3288719399) (lf 7449862223) (lf 132507057823949) (lf 3449251)))) (node (node (node (node (lf 17716936713) (lf 117657945423896) (lf 17716936713) (lf 17716936713)) (lf 62126769446959) (lf 14295916739) (lf 69826438291503)) (node (node (lf 18143619768341) (lf 117660629778496) (lf 18143619768341) (lf 18143619768341)) (lf 12416639157) (lf 990912328639266970) (lf 876603)) (node (lf 11208532131) (lf 35738356211743) (lf 123710025212121) (lf 3211529)) (node (lf 128104447402121) (lf 1026937276964839618) (lf 15638257833) (lf 3342667))) (node (node (node (lf 10403094675) (lf 123156577386536) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 119311307415701) (lf 140203773452495)) (node (node (lf 102814874558611) (lf 1966192) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559987) (lf 121510733455517) (lf 141304358887647)) (node (lf 55528894341157) (lf 140200551866527) (lf 15772442787) (lf 3211543)) (node (lf 102816082649251) (lf 120410416455883) (lf 129207851638955) (lf 3408225))) (node (node (node (lf 117108525670547) (lf 126455917625396) (lf 117108525670547) (lf 117108525670547)) (lf 846777897163571364) (lf 122609976533143) (lf 132507192107241)) (node (node (lf 10805813397) (lf 128657222615126) (lf 10805813397) (lf 10805813397)) (lf 68723839311931) (lf 53332690001999) (lf 70926889525313)) (node (lf 1026919682631073957) (lf 106115557171377) (lf 1062977070778040484) (lf 3457321)) (node (lf 11879686315) (lf 14832771277) (lf 110016824881924623630434348) (lf 3441003))) (node (node (node (lf 10256632915856673923090) (lf 138550679928886) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 855785096552530070) (lf 14564368537) (lf 17248886969)) (node (node (lf 14966579355) (lf 126459138850916) (lf 14966579355) (lf 14966579355)) (lf 106115557138589) (lf 140202699612367) (lf 17248952513)) (node (lf 127005338427555) (lf 15235342531) (lf 127008828350631) (lf 3522871)) (node (lf 4228243495) (lf 13893198023) (lf 139104127590605) (lf 3416479)))) (node (node (node (node (lf 147339658756124) (lf 126454038577176) (lf 147339658756124) (lf 147339658756124)) (lf 97318524526761) (lf 14430134419) (lf 132507192090831)) (node (node (lf 119309428007063) (lf 126456722931776) (lf 119309428007063) (lf 119309428007063)) (lf 12416639145) (lf 68725987057755) (lf 14020102025498287898684)) (node (lf 11476983971) (lf 69823216705591) (lf 9445746397716005191888) (lf 3195149)) (node (lf 128104447385737) (lf 56630687948871) (lf 1080992019110461608) (lf 3424597))) (node (node (node (lf 12013723795) (lf 131952670539816) (lf 12013723795) (lf 12013723795)) (lf 12550824099) (lf 972894631594852500) (lf 8855513644349823500462)) (node (node (lf 120409073901723) (lf 119860995244116) (lf 120409073901723) (lf 120409073901723)) (lf 103916399583387) (lf 139103322218653) (lf 140754603065566)) (node (lf 99517145063587) (lf 9371810785588751483038) (lf 1603340847951945764) (lf 3424537)) (node (lf 837765199746654370) (lf 120410416439491) (lf 1062978719843958954) (lf 3539297))) (node (node (node (lf 117110136316053) (lf 139650057355316) (lf 117110136316053) (lf 117110136316053)) (lf 846777897163456660) (lf 999917878962077846) (lf 132507057856721)) (node (node (lf 14832345237) (lf 123159932829786) (lf 14832345237) (lf 14832345237)) (lf 68723839311917) (lf 69825364451415) (lf 141304359002353)) (node (lf 56628003282983) (lf 9445602264933595480224) (lf 1892455) (lf 3440941)) (node (lf 11879686309) (lf 15906611405) (lf 132507057873101) (lf 3342703))) (node (node (node (lf 118208171548823) (lf 116560715481146) (lf 118208171548823) (lf 118208171548823)) (lf 1515577) (lf 122610379350227) (lf 17181769912)) (node (node (lf 8191210140627843104918) (lf 139653278580836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100905971885) (lf 9371954918371161194702) (lf 3187075)) (node (lf 1035923583082487970) (lf 1613893) (lf 1044962122311188646) (lf 3375425)) (node (lf 11879702695) (lf 16040714439) (lf 8855504637150434525356) (lf 3359103)))) (node (node (node (node (lf 13691617436) (lf 139648178307096) (lf 13691617436) (lf 13691617436)) (lf 106114751766697) (lf 1744981) (lf 132507192058031)) (node (node (lf 7969714099905612644488) (lf 139650862661696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973658265) (lf 53332555767837) (lf 139104127525053)) (node (lf 15235113123) (lf 106115691405471) (lf 15504023779) (lf 3326221)) (node (lf 8560118009301034123400) (lf 127008023109831) (lf 131407546245323) (lf 3359063))) (node (node (node (lf 7748434236364146507923) (lf 102266661453876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661720085) (lf 52232641372183) (lf 62129856946257)) (node (node (lf 981886983818403986) (lf 128657088397396) (lf 981886983818403986) (lf 981886983818403986)) (lf 102816351084699) (lf 8265136760400524181660) (lf 2105473)) (node (lf 99517413531813) (lf 35738356260913) (lf 128108474425509) (lf 3277089)) (node (lf 1417261) (lf 1053955576194228418) (lf 68727060930667) (lf 3457381))) (node (node (node (lf 954862087519248530) (lf 116560447045686) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146674501730326) (lf 48934106603545) (lf 9445818464107209818288)) (node (node (lf 4228112407) (lf 138553095848026) (lf 4228112407) (lf 4228112407)) (lf 106115557187741) (lf 140202833862875) (lf 17249067233)) (node (lf 56628540203047) (lf 5033730115) (lf 1612345848116068390) (lf 3473717)) (node (lf 15906218149) (lf 7449747535) (lf 130307900350637) (lf 3457393))) (node (node (node (lf 118209782145171) (lf 125356808634426) (lf 118209782145171) (lf 118209782145171)) (lf 35737953558569) (lf 121510733439131) (lf 1040509)) (node (node (lf 53330676293657) (lf 139653412798566) (lf 53330676293657) (lf 53330676293657)) (lf 9298023808194401697948) (lf 9371954918370892693662) (lf 3326211)) (node (lf 1384489) (lf 1459221259950268482) (lf 62129454243941) (lf 3547567)) (node (lf 12819226795) (lf 62128917192781) (lf 1957999) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p1805103 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2af64568abb8d1e21d2558cab50dba13ac20986bb0d6e27b4311802901da03c4245849108b212c45584ab98c462ade19686b8956b13cc4b34ab389ea13cc0144ab186d60efa557c4f500512ab62c8855495570ccc35d45eb8cb619842f58402952b102c54a4aa98cae100c1e786a0954f0c8c0144a9b825a2a6c4f54aa581e21162551c009001629b2550c48b091a0dc41df4a9f8196123a390c7e90e412a76452868d11592a6e4ce824295330d941df4a9781aa272254ac46508692a4e010806f0e4e1f543984a9194de1102547c0a5014e00b40454a8d8daa1ada545c57f0a691e5e3f387969513189435b4a87846219aa3dec7e70f791cde3f38736950b1b8433c4a838b5e12423b7c77f0edd2a06290854c94ff1f242ad4a7d8b5e0b2253dc03b017529e628f8a7494ef00241ce808308b129d6114866a94e700d41614a718882156c537c7c90f4929b611d866a8fc3161c2ba47df8fc21f7a535c22f0cd5268e20584508f371e6c4d1824494d316f429b4a6780d20a0451e83110136097220ec00700161072532c2cb0d45298e12e896504b51c96392802093a327442844a618a1a1ece3da87b29453002405c8a2894bf19a41dd892b057e12423fcc5c30a691eb607f8a3d0a121e7c3d647d98ff21f6252ec63b0b61296e11582c294b31fb43d74a578532029252ac6010ab5294e18186b894a30c0c3258a4f8bfe1ae2526c05104a9292e298866a93d704b429b476593d61d92524c0ff0a11291e0228246948b05642ae4a438ff61da63f3876894831fec3e3c7e70f8d1db629385b081371e9c3da876c812f026c04b803e947f018401f4531800e00242984a3d80d2110a51dca35048928e610a864a946f0b2c1214a358f3e1d62519c41b017528c614b8270945f0a8433b4a2d82e215ea515c4a70d4928a61df8490944f1b5c351477d8dae1a82384c7090ef91c0e38187bc944b182c2ae46f98fd61be238bc7170041071e0e381c10695288e07d830f069128860228426943f0b341a247158e2a005a4d4c04508491bde4d485348deb1bdc37a4a1d808a09124dec41313791e2e3f4878a85ff0d941e3838e85fb0bfc00c82fc943710342454a198d4a1a8c25d89c8942f00dc04149ab85ea26aa50ac3d1079a1532509c61f02de15d2508c971077927de1cf89f68bf70f5c00f84b70bf5283e1e98388941b229c23488a294170f4c1c74a09915e20a42c288a8940f187c3304a0393fe17bc2f88a02940b27fc2f685eb14071fbc00f8a0185ea1a924ffc6a10d460bcc3f749fd91aa119446249439156160441447ef8966250a3adc7ef0eb527ee0ef801e93f3058c13849f78c3a15ca4fac17104e127ce0ee801e93e30a8c33c49ef854619da4f6c61512ed1fbe3f7874a93d71fe43dc47a38fce1e8a3cfc7f90f3d27a64c487b88ee71c9c3ea877293cb0be417b89e493cf148433549e58bd6007a395c22b05b6093a380c0210e021caa3cac7950fde1eba4f1c36307452786147867a93bf02e416445e78bce007a4eec2f10d491d4638487508e9b1f9c3a649c98bd627224edc7030eb92766302855a937f0c6c4df49d784620cac16149d589e6274e31786b693a31fdc3d649af8d7226bc35d49cf840600a24e6c58b0ce91dc64e5877885b31dc416c49cb8fde1d6a3ddc7ef0f7527262f6801e8e731ed439c49c78eca1fe43bb473d8fd21cf24e2c23105c20b0a4e1c3bb091d270617382c2937f08c4137474f84520a3c13747058e0a1d3a4dec4e913770ee424849b98be2007a4dbc58f136b0a9433b47ed8fde1fb24d9c9210eb126c61dd84908ec71c243b149af89ea26b6311802893570bcc00f47078e0e1e6a4d4c4270f7f1efc3f08798934f091c4d2c79b13471ed43b049a18fde1e524cfc2a10cf526764aa875e8fef1fe43fb499b89d611624ccc2930ced265e1498678932b161c33a49938bb61a8a1f3c39708820f9c2ad44d589aa0e5c220499186660cc4014498f84520a3c138498d84f60564123855f13171d644c4c7f90f85261e1e9801e930b1b7c238867885db0bb400f4971879225c24c1c40b08ca114a4c0c5510a9e0f541c4497f87ee25e24bec1b50b7125ee0b2858f0aed25e6103802892ef1b7435b49758796123a4b9c2790afe08540ac812d0aba060c3e187f90e9125c61e586a092df19a415a848a92db0694162496b865e0cb401449698a4a19aa4b3c6210dae1ada4b2c06d00d625824b1c76b0f931f843e4496182ba057c48dc91b0009257e020842492bb0cbc27a86bc8213042407b495b858603d424549598172122a4abc3f10051255638287be92a701a412e495182b2096a385c70b0f3d253e278894d89de00a24a5c5270cd51c2e38587929293154c2a68593028d248e002812f1245251e20d8945883200324a1c4b1003d2506175891e927f0bac174801e927b08dc49dc239001924e62d985b903c20f2c00f49378162247a49ac6d50d7524ce1da801e926318b4391c62b00511c5e39186fb802e1bec38b492f8c021572496c6f700861bd637a8004925714b41dd85b6925314b4493c52f001924960028923802e1bd43f4871492431fe43b2491f8bc6178400f491d876e0dd248dc0210df21fac39149198e460082381c7030fe1245e1b483650b61245620a84170019244e03c8454922305ac2bb490f80ae10da486c0c9003d) (q (ReplayFast.packedGroup 6 0xbd625686a10d4a103417a8aca979727243514bc990a618144274bc789260b2c3524b099612100a37cc6a50d4617c43f743798e2a0de437c4bc589a2110a5e1cba1173d2f06290854e8e231a2c45941858e2205540078184977f0b345d64bbd913e0c144384bbb8f3610925dcc4e900512ede1cf8028976b07a40f8818286f30de42114bb3854e0a4c4024bb18616222a500c4b314012ebe0948242975b011458a8bab8ee209125d4c52f035616ca5d3c2cd01f60d125b7c04704892cb629085df0aa50bd617a89ab12e20f542478b2d08712b2e35286a11596122a5b3cb67096212cc5b74acd923e1a8a54fc4ad0d4a1a840f0840d159a2a7c2ed85ef003e032c06a848f08722e961f88a98953f12b435286a103c210345668a9f01aa007c4b8848f165b00bc5964a9f83c21034256843907aa0e2c00f8365153d2e8e30985729743127c24d86fa934f01144d38b9e96c711ac5b14b9f88c626a25cec6a30d4a12ec48f45cf8b9e005c3e94b9b899622925ccc4650ce92e5e2058467172b01e42294b9382ae055448d4b918aa215340ef8146971f01e41374a118bb6284456386a0971b222c149885c942317c429086a303ba074c2a985b30b6e0e141f98a1097171a843518971170d2e2629085db0d421a8c2a683d3170f036425f4b85914e11744504b83842a0a0c1a14b8187ee0e825bfca3d10d92df629088ac96f7147c2c3857296f3103c1c2837496ef199c1374b758b1619da5b9c46f053219e25b8c46f16c52dbe48f89ab0d452db610a87aa800b0dfc002878896d70a6433b4b698d2223825b3c6a10d4a0bd448f4b6588e619e25b1c2a70cf11cfe2dd86a08dff1bfc39f4b6189360df421147e9859a1fa25afc68b0d1221ea26bcb5f16c2235c26b88c896c3132c26888c696bf23b446a84c911c12d760d385b496b710dc1b1845496b300341b784548beb06d42fa4b5787fe0ff438b4b5581de02f25a9c201040a04825a8c16f0af52d3e0da8af50b652d3657a85b09697009c1f88b498b721f540db4b478d0a1a044414b4581e602225a1c6830d02236a18bc30b062e216a596c0ef0175170659689010b8223ca595c52114ee2caa5a0c4f707f213f401180f30c7615a422a4b3f87f218ec59ec02309fd13ee297822d0cd513de27d802509ed2cee342867f11112ce6207852d0cd52cde0798084966b110c04d825e966714a42b94b31845a19ac08a824e965f2cbc411828110012cbe143827f10092cb62df85c311e12cae2068521070a0eec21c85b10faa123c2ee890c965310dc06b8432964f08bc208866a94ef12ac53b4b2580fe09ba591c6830d0a21ea590c36507022c724ecc007045e276258fc01b01752c762d887d50bf91ed608887b49633200c14c883c953715fc4194a7788f212bc3ea801e93b301444e2c25304a207740a447eb881a0eec1da8479071610ca3f4c283025a090a3f3c233046a00323f2c3bb06e91f562d881d50b711ed60e881468f570c1413f815904b61e9e4e383428f1b09fc0ac8187001e118451e4783825614da3c0c58115351dfe20a8a768eeb15fc4ec4757863627123a9c1f51631005e3ba8016800b1dd400247438eea1d0a389c7750e2500863d580208e371f5438d46ff8faa1bfa37ec7d50df91d063f287408e231f9438847458fd61e3239dc7eb0ea51cb63f4874486c31f9c1b0402b8fce00aa394c77f0e751c7e3da871e8e4f1ed43d343618f020d8238fc78306c107363ab81cc80571cb401540218e52008238dc7270041005e38f80168e331c6400b46ff8e36005a002c6ff00091bf637e800492fb14bc4be43198c0a0c62525c03b149528a620d8a28940b1bb45024afb8a422bea56bc57f15ad26d62c989b495a308cc56849c1845627024f5c58113d5284e2958a1292f714ac4bd4ae583a22b92573c6e915cd1cae14e872a95330f1c54c4b1b8b2619ea58cc1cf04492c5e1188ad4962b03fc1428344962703642628b11803a0c02587c3b909112c361dc85b696170ee42d843eb87f20fac3304b098cb60fb43314b078772149c31385b0960b251c2444b0387720fea580c3630aed2bfe2d3848e8ebb1f9c3ae4afd818e0d5257dc5dd0b620f1c2a64af9819a0b0a57bc0ef05852bd62eb85d9003d2bce0d682c08e431c840104af183aa06e2577c4e30d751c7600b87ab0e39125e24b88b695db196c1e8866095d71fb43d04ae981a6007a37cc6f900091e1e3f2878695cf0b843514ae582220532571c119022e0b02570c1d105811dce0ae855c8633181c30480210ee60c6256fc1b5058129ce11c8a7295bb13ac35e4adb882619aa56cc0e5018e04123ecc5930ced1f0e3ec87c292731fb43ed45f585920b0406589388bd30084390870c8bcf17a42f345f38be600742fa4a4b807a292a56bc6050ab92b560b5826c95a7161451c4ad182e209d2567c01b003217da566c40d095a1a9450d8acb891207840658971003d2b2607880f513052b1e25d84b9003d142e25a84b7003d0f76267850b07ba1102562c01b003a0bea560c0f5066d2afe36e8674956b11742114ab184a6093c06a805c95530f442014a2f84fe0c1412d49af8b2a28ba2f5cab50dba26bc55a896b10ea1b7455a8ab1157e188c0fc86b709c617ac554865f0baa2b04561c69111b52b06558868d11492afe55a896b156a00a427a89ed93da) (ReplayFast.packedGroup 6 0x34ce11b866a9a631ba43504d2f889219d2696c231065609b267ec229156233f40038cea9a571b443c14d29952a00b44c14d27823205d25b8c6e116e1349608881489a470b9c353499b8826266a690c9a10845347e0b1826c9a3b0c8435c4d1b821614da68cc43b086a103c1c54b63932e2d8c0414a4194821ab268bc67104dd072e0e281cb06953456387800e98db0a146364c1984523062689c413150d2f1622e8bc49a23171c38a4d0f84fe16040ac855d0f9a1dbc62a4d0d86d60e8a685c4170cd534262ea86a096430e145904bc3841e2f0a683c5cb0426192a682c339022e0b2226cc4190cd5019e03384d90885256620d89589a070eec24449118b122442528ca510685340610a834a99ff0d9c3354cfd84a600b4558479186de0e8a1a3c641068d100605c82c68187030c3c8840099f719c40cf4cf989fa114a1c7c369071d33de05c848e99eb0da41c54ae386d232d2106cae302e9054e1068153030d33ce02b843499e317741c185b107ee0dd2677c595052e19da676c2e704560b025fdc91717f5072634087ed134212742118bcd008e072434b4ceb84e2322c1374ce9836a16da673c22b049e339617182e5003d338e116852504a6093c2a7855101aa0f540f0801e99c31c043eb4bb3853a2ecc41e89a988be26a266ec40b19b9337e292855299bb11942194cdb87ae036400f4c37845630da25bccd9096e142c4e482e90d45336635286a105d6272217cc91f05f21a9266bc1690ae9335619286ba99a71b6c668c63106461ae2667c5230a4a0032666c0f301051f4e11685cd845e00320e4c1c902560f1400b87d30b99332e0288059017930f62068c3d14351e5622e804719821e542124cc98822103c0064cc780722cda662c27904b5330e1ff849b1769330607e849f0a1132fe334826d04e203c40424cbd81aa016a65cccb904b609740ac8069102d32ee410884f107a214c420883f10961eae10a86d30f5532e64a888cc9787084c38b435d86ba1102120c04501fe09040498bc30e1e004265bc0d9019a0b120f5c27b03d532d61ea838a99670f1c1de4cb1819602ea657c5c30a6d32b60e881b69957033405e4ca98a4e15ea653c25104aa0a840a4431589b20c543564bb589a2141a491c6d90d411e0e16a869682570df41bd8922824b04ac092892517690f8e22283e30885049629b878302492ed65c989190306071437d492582ae2ed42ae412b825604960928924994b04b4123409180d20242651c5270c52315a650c6250d71327e36b86b8993b03ac042424185a204bc1204211842204ac0c14c9b859a1e0264cc08104e931e60bb820518f1325e07f8090992b11b436f867899271b5c35d4c918992110a647c48907f216c2646c62b09de1af2329c6bd0ca61aea645c20302ed3226102817683df1fb43bc41e783de079c1a14bd38a422f4a643c6dd1399321617382549907117c51e4c818dca27325d7c2d1175d16362c6857498ff0b441224c7d8daa0c0263dc1b3059131e60fe85b298ef081c19c4c7583660cb41644c7383720b1a638c279061e01b412e4b6f85a62dba50fc279060a287a637c58f0cf531b616a8045093a118c5dd479b808a117c3cd89a898d719e433a8593055531a60ba857a98cf103421c4c6584ba318e4d9824486bf0d7c1d44c6183f6088a5d3c309174d317e36c86b698bb17fc3564c5b89be1aea62cc0430489315e0d985b298ab0c4412d4c5389ca259a628c19d034207dc1124c4f88d6313615486789477117c0228a3b1479312e22e8c4981fe26a4623c7950a1131161d0857a98870c8437086ba98830df41bd8924987f117451e870b173d30f61f8848e987703a40834c398bbe177400f4c3780ae094248dc395072e246a61ac2f705f2007a4c3c6a30d420bdc17c898693e71a8c350854f01b227ca619ca9f095a1a9435082e905d60f5400f4a2188be2882618c0b1091d30be06682c686330b0c0e982c883d715fc4f5878102b21ee416a89891242157412f825b01be0c62086c1eb021a068a616ca5b058e07fc5784c2b8286153a612c12d184930a611b800c984f2b4c3dd87da98230974608830f0e4130963de853698470a3c4c7826d005a0ca40424c2186560b0260fc5df0bba093c12980d5003d30761e4801e9247049c4914c1b866602125d1c52717453066147826c982f1b8c5774c1581d6020a609c5290a560032608c25d03de097a5a4c6671691303e22a83f513c530361fb89e298171ca43d44a1d850a2872604c0150149301e1b1838a94d316140968a68980b1a1c45649b98bde26e23c8c0170f2110161da84049807162c33d408f8f461e5c221808f0849300614380ff06912ffe2e3864a82ab05542ae4bfd86ca2fee1e3838a97f32f5c21c40e38df6038a5fbc3ff078a19225fac40d095a10d25f9c3890aa5276e4ed824497e31f9c3354bef8b0e19ea5dfc285177d2fb603d826e94af01e42358a5697070b345c14beb8dd2222a5eecbdd09112fa62e9854c97cf154c37fc7b50b6d040620d82350cd50376284850701ba04041ff86fe86170c2c5f2c2cd16292f8e1198be18a5e19aa5efcbd7091d2f76077848e97b70eec0064bd982e615ea5ebc0c9005e016a5eac5db0d4d2f4e2ed8552892f127424b40e381c6133c48c4bd18cce15d25e7c41308d62e525e6c04308490de639083791231))) (q (ReplayFast.packedGroup 6 0x20ec47b88ff10ae07ac4384a259212234426888e88adb14ac33542b19c2e08dc00583030afa385429285490b0e0e242b683c7098e33a471286a70d420ac435f812102a222bc71488b30c0a1ab43fd87c7144938a647f8e278d0e23e2512ca251159389670d88b09c4705ec0904e2192161a1c48146cd8d9a242436188e88d9b1b043664e1f91da231422e88d48d9b1b344764e1d92121b1444d4e199c32235270dc67f0d02241270cc8ed156a23122b6ce190a92149470b823700160e242b683c719d2123426082bd0ad6048270cc00b082612241d783889c2f08dc013800b065613bc70b85250a92161c2c9866b02f610340908389057a0f1c2464e1789de08dc70a840d091219ac1d78cf49c2b002c1c64e138d9e1b344494e119c22384c40684611171384e22e845f1025384646488b508c6203a3e0c7090f8115b62a48525046e002c1c483c7079a12341fd82bd074a15b40904e0f891210341c64e0d85d6007a705c3cd07112d3600f83b51699382611585b30bae2bd46bacce51ae9340e10183388eaf1064681460d8cca147c22a845307ea1e42148c1570c1a1572082c7ef05e612cc2538757063602dc1a983570522041217bc2f70bda1a8a642c22b1909381e2068c3d1532123a702c4ad081a1be435085db1372032c06a8c3d091e2a6421c4e038c4a1af2700c7d30cd537fe20b807d08b137f628f85891bf704e44c04df988ce37e402b843507a62b1c61a813f04ad37e602b8da49bef147c2c485749beb01cc01f4df394d216f46134df181de08c416482d903a606e26f7c495173d327e3118c9e9bdb0ccc0144deb886e2ca402d4de9823e2bc26eac029073237522c6c61b0b19379e1ce800c99330ccc64c434585aa0d126f2c295002a027a6f1c327065200a2488c51f1221378618d82c2988f311c2124ddf87f203d44bc47418e821c62177c3bb036d075e114828b05dd06760cf819d03ae08926eec62b0d79376e294800c8447075c1114dd9827a094a6ebc173066209b26b3c62f1acd3756559841508b1374e19586bc95d30464089819a95b30f5c3748ae906ae0d4c06982a7003e075416282c115b2039411c84a701792ba61eb81db003e033465b82c303ea08dc11185d503710d56152835306aa087c5744dd195721ae4310802885df05ac13842ed85de0bb2499c9330915373e2068a1b1267122405889329b9b106c0064dcb8b2e27ba6e4c3431b8f1dc412149a388ca268a579c2e915e521ee347868d10f5371665f8163001906ee0e981ba9b870cc46bc4dc18da608546004137826e093a4f2c6a513ca1a825c0c575170215da0d8c1b1005135ae35b8d6b0d7136fe0ea86a29b7b18c435c42df858e03b405e42dd85be0b7400f4dbb8d4a1a8417589b89b7319944be85b3128207841e585fc8dd70ba456344b78dd612da6dbc31b04d936d605e801f01da0ba46d9c1a9058136c61fc80289b0b0af46c24daf858e0b04655c0ed195536b616082c3035a36ae058801e9b5317542da4da7895e12ac00f4da58816119c21b4da3986a1a8c6d0c1df04a9367e26386ba9b3b1ae459282749b372424188889a94ab21940ac88e492c729544b1825c9b33138c57786b7065e25fc2288457082e020a6cbc1e103be095a657c91f0b652bde17582e90566007c3f783b5091924961388577195e15d229cc3f3082612444cd848907cb03346a9433f805a020a16cc0f515ed031613d81590b0204b429c87b90f82262449087510ec615742af825b04be24940c18243048e0f9406f81c3067e031439082d89b2b199c2bb8b331b2708140ba4a418c0a290456b4d918d92363e18886ac94cf13445334d8d9b1a242c34188e09b1b19fc34488de9b17241c33f8908836f16dc2d88201036d03de04380f697ff084c5ff4d878b62361c2da4d89802606626c3c52f1b0b07fc0db4d83896212cc61a8acc85f30be43504d818dd22d9a6bfc3ef06d60ef26bec58f0ae935ee00480849af318c435e4d5381d6354a6bbc12303c535d605882c685af0b5c10983429ae7188435b4d7181e200fa6b7c4f1005135b623484509ad703d419184e5005135a626e80289acf18c40144d6587760e826b1c3c9077d358622e84c90a0d357e43f812d1049357613c828310450b3e420883f059e32ea6adc0f1066935662488489019a02ea6abc0190989355644285c310fd354e01a80ba9aa31aec65786b6893315fc457423f847e239224bc4971172126446b4d4f85fe124424480cd07a61312624c463189135360b3826c992f01141428c969a9703541804d49852e0b2408b81769a8f03cc5924d45866234f26a1c325065e227416688869a8313cc69fc62b0d6d34f631686b89a1b081c31b4c6398c6254a657c0f112fd2c961028028847f205c6368896839308fc0e441eb8b8607aa1d6c52d075918d62bf8cae8c6708d459244c18c66009c31a44bd897a006c260408f88be023a678c6ab0e210eb61d68cf0984708c46114a3b84fa28ea590c36916412d6e2078b5a9a0f1b3c6834c9b8506326a5d7c283175d0c2e365830a96970fe45a54b598cca2d625a8c52b16a133a62978ce8995318946544c21846230825bcc52316f12b8e1f78d0c8a8315045714cad822232b260ac0351829327601a8c9c9a770b843524ab5893a2ad269cc007027a2ac269bc279048534d61b3840b0711) (q (ReplayFast.packedGroup 6 0xc9474142cf86060cd46ad80e7013e0b3c40386851a861eaa403c87d10b222144128873100e09ec65c89c71b810b3e16788548d6b11e435a85b084af093c12b822f00b93a0e53d89bb005139f620c8e7c8b9b19ac27d85cc961b022c1e6853d1c7a0ac4209866b1cfa283c2158da708a603c401b8b0d001939f600483bb1cf9022e0458e1494071ba450146c99d063a2c47486c911253a2e36386cb11353a0e47689090da6227a71dc8ed118a215c44f8c49103d2a9e254801e84c303d427489cf0052081c2bd408b879a022c00580091c760ac423b853d0d6613bc33589910476261c5a3408b96760ac4745842b086212bc1e684a31c7603d423b853d09d61acc27785930cf20054553866b04c203d461d808a9c770ac4747800908323a0a360c6c11c753a4e34088509d23035c06c82549d1f2cec1588e8b095e0f34206853d1c922fc43358a7b09222a641f980270d6e1b8419a4e8d840e1ada745ca0f05610a2611482889d13048400646db8db6280a742c8c111721b4c44643cd85620f3474280f508f2393473f8db1122d2c360d580290a5e2c32593c03f00191b16342887e879b0ac458f84ad079a3892361c6c311d61b2c44e46c38d8a1b0c44943cd85622c7c21584a3081a0f4c74280f50d661ad427584ef1cbe273c1e680290cf207e4198865f0716002400583690cd615ec11d82a10b2d1eae44388eb10de227447e89070f5620e2045c66b01162c9c01b8e8681170034045822d1d0f027c1554e85963e10341588e7f00123a0e1b28e7c9cff0ac41e9838a9cfb0e3c2484e49804a03b454c8490963f0ac4587c3d3072129b661a8a6c871f033407680ba85630ac458f838f1cfe14f471e8b0f070a39246ef8e7500192c3e73e838f163e398c5874e8199ca095273fc38f1cfa2c7c5fe8b0e9c5738ac4844e7d871e2c7c1588e7b8eae377e4ac800c961f377c2d885b50cca0af4247438f871e39ec1c282b11c922c7c29e8e3d1cfa38f4587800c9cf72c7c1c7853d1c7a0ac473d80f51cfb2d2c0144e7b963e0e3c29e82b10eae2fea587c41b161e00a273cc0ed001a106c2454bfb9cc639e41c4438f9cfa0ac458f838f1c92394c73d800900520fe45fd4e7b85622c7c1c78e49081a2ff424780bb0036006467a81b697f72fec73d838a9cfb2c7c1038bfb1c990e3e17f8e391c9a00a44a3848916960fe41c78e7b803a361a73cc01d036d39361038b5d1b0d385e67b800c963f0ac458f8e171c9a0e147278e069c9b0ac458f8e170a7a398c67b800d0832393273bc9591cd6122273ac02907e233de20d8cf6949b08bc5264e7388b211442358c149c2f385c59d4e6f88120fea731c3c706ca0e22717c4531cc638ca70bce2f163e0ac4191853d128e39bc4a68e169ce3014402782fd03c6007a717ce2f1c293876345890a8d83387436086cf113d38be58f853d056238bc1c2840d1c0e19ac01d800c9c5f38bc35986a1168d39be0128a991c7139b634588749c5f0ac47178947091612240768a991cd3009c19a4e2f963e14f415883331c2e106420d8e6b1c5e123270bc66b0916122401d8e6a963f2c7c73482b11c0e02e415d840d1c2d39ae1b2800c9cd32c7c7248b471c0e1a8419d866d17e9399e15285969ccb08a41294d5f9abe20fa731c07f1cc30e640064e5f86c60e8272ec0350109396e481860b11f939664588e578d0a21d272ac29f04a10f361e684029ca710345fe84889ca3052c0f14c698b1e31a2727c0b9001939362478e4b857619aa723c159125d2c7e58f82ff0562251c24780b90576385e00683690cd52c7e17f8e39163e0bfc247841907192c162778b049c2b3854345868711053856444868f12090cee017833a9c1f241c44e86d311d51b36366890b120e1b1c4754b1f871a0e440048b1e85630ac470a8e490052391c70782b11c2a3924014832d1c2e381a71dc90b120e1b2444e4e0f85623854724802903fe081c71d85250a9216cc54c8e071c1e032c3538b47968e22c2709ce13115d112e22583a09c9303d40768a1a9c83085444a45c18b82390447a4e3b9c76391e2978e3c9c77008c70a800b000e381c05d801b07153856158800b1c76385429285491c8e00a405b80f5091a2a641da83889c8f08dc1018e45835e0482721c32f00511b063608e1c9c83240c2de89069c7f1a1c4784e3b856238ea71ec20703fe16ca71dc00b071a0e24292854900360f1c707ce0f1c7303d4076848c9c1f001c01489cf017607fc247866902410cee06480ba85630ac471c8e0f1c761034012802706761494119866a9c7700941588e0f0016001c1c5801b017630f271cce0f081a0ac4012800709de122461e83f30176032420684350cda1ada71bc57b023219aa707c00b1c2a14942a48e0f075e2fca71ac8331102225c5c1884e8147028c05280cf00bd295652a882e9c67104c2284e0f8562009c0128e0f066e34c41764b3b8e2221d2176cb3b11610a261768289049d38be05d801b0711383e70a85490a4a0ac4012800b000e25a405d801b17e525a6277848c856308dc158840d12d20ac4005838b078e383c6748c3d1c2f0acc3538e2485630ac400585910719383e2778e0e856308dc158840d12d20ac461e82b30d4e385c71783f119d2389209bc2a1026d38c6150824e9c5f0ac4206800b09120ebc1c54e2d9216234c26888ea9c57) (ReplayFast.packedGroup 6 0x25b2612cc250fe1323e11b81a90591047e08f800908320d941b48c8f1d131a9c2478bdd0cd60ad46584c618dc20d5c63086b89c4731b44054ddf89d213b40144db387f218e26d5c4e10051362624e88a6991f047c1b2836904363b425b8c8c111a221b451d881a83eb08ac16d829d03e9201e0d285970cd60ad440381e303f607dc2bd41f5858207d41a946c38d86242c47686d1113d2a6677380288e8307dc0f142ed99ca0b0210dc41917ba323c3a0411f9db60ac46ef811f043612242458e771b5625bc54c82b70ada07740138b1f0a7a164c6d9421b9bbe3b5c158811f1db6377c5d2848f056a02c45ee82ed1d1215b471184ef00523b2c335811502363b9c1c6838b0b2e00741808b7104360a946c44ee78dba2ae2711cddf1c4936ce5438e22823f377c76d82b10116047c73b8dab046e36ca744cba51c2d047e5d28e17046e0b0408f866a9bbf3b6c1588ddf1dce2564244848b126625bc05b81dd077200342978e889dcf022c1588eeb1c2e2ff404582b11dd63b6c49d89e69bbf0ac40458adf1dce377a776c63b0b0e2ff2773c08b05622b7c7768ee700193bb604582b115be3bbc77642bf8b6e0afc3354eef9dde022c1588adf1db614f42c38a5d090e24ec1614eef81160ac456f859105623bb65fe8e169dd733a4243842e94fb199c2438a7c95bf08dc56f4ee9856e16da217c237085d3b9e2788239017231d473a4ee582c609b40ca81209b57122424583c71b553b8e435831111313b8605b82c89c8b0fd41fc857a82df08dc2958e4502de00a276fc1a902413b6e206841b0562398c5218ed11daf1a8436a8d9b915a1a1c4594ae19b3621b2217c1b505910bb6158808b04560bb421783d30862369c6728ae10b9910be176840d056208ac76b8edb085e19cc5fe82530cd633dc08a800c9db70ac4176840d1dae2ff476d4edd845619aa76dc40d086a01440068d2319d23b4276cc56d00193b5e1158eca85db283c1764ed591ea23c634088f09d2b02dc270848c85db0ac404582ed1a463a547684ed38d0223e2768cd9111613a5667b8a429c8b39140144a4399d2003217fc5b11d4e18ea176c22b078e0bfc67285490582296c2e680b9121a06a473542b181aa0bb415886a10d4e1ba45218ac50715290e17680d505621a8433686a7186a0f1c521840d1d1e2fd259ec0271679364634088ac9a631034747843497f705cc1364ba99d3a33aa521c38d01ab282c29e85910b0e164c1768bfb081a12b470286a7070e19ac69886bf0cda1b9c1658c35086a3b3c06a8031191e007c0068e9504662ea42458cbb1da217fc263868b104a2204442887310b205646c88311148633125fdc5870b2214f45058a0f17f63852768c88911fe242441d889f16da21c2176ca0b05d93b3e2068e8f1c0e2a64012833a9d9b226443588f916da20d252ecea7191e2972765c53d0cd5282e72c86d5153e1a8435183d314161fbc0ee853d17e520ce4778833112e1fa442747038e0614d2732c6b909e213bc4d649c584520a3c732866b022a2712709c8ad1c8e20a2707ce131c1d3b265c288a29d8f1a144584ec584aa093c151805c94f719a42478bdd14f5316e36f8c5a9d870e8c22b4a2f82b228ba760c6b515ba0fdc1d14bb1976221d275fc4531d7b0fd41d14ebb806a00325decbbd11113aae270848d01ca146a647c3b9191d3a260d88e889d2b3a5419d428b84520a2c1274bfb9cc60e245fd85b10b6e3a9c00d80071d56009431d4eb9819629ea744c5b3164a3a2275bcba712313ad64668a3d102d34064678a3d103105b6014816d0019071632681c50c9116b641688d11a02223a0d5c5ad03561234056801e95fb032c57e416d8cd205b413a4eb38e16110a3a0cea7005104c63a081309d5b3ab442f4e419c8220c2758c02916a20032757c15f00d6246a756c30511193aae05d81b107f21232754c67f11853a9e2d882010b6d2d763168b5c9d4b3a6c0064135826a048274ac0230c763a5272ec0230c75355634b86851aa902d605a800c852b00a40b3826d04ea0a5472e4ea3827e093a6b4c4e11ad13a86439831110b13a7e22a8e9d805a003274dc52f036216ca74cc52f035616da74ac0ad016a3a5400f4e97803e013c006492788aa19ac03f89269d1f1224747848e9d2b2ea40064e8f81de0cea741c395088139fe0b98274963f2ff41c583d309110ac62568a0a81170ac40458e7f08320d941b48db1161a2c7c2a48a871c663a3c741833915ce3892301ce950c0a180c47c4e9591f6182c4804e839d060ba47124e8f8fde389258fc08b1cfe36c420c8b0d06d20d941588b1f095a3894719c419129a38ca73fc2b107a6022c73f853d0a922fcc2068b0297732ee44d142af865a0c8411382ae900f08ac4034e8b8b220e2a741c1ff03f2078a639c327046231ca740c491019a13126d8c36906ca10642db8e3d122e0af424880f51b61392e4838e498d0224024a6c32d129938ce72584909a8706b42db42af855e19aa3fcc8f712121fe44854cb986722c3607a8e48960724f43354807846e052a3d5c4ef0c562c0a35ac4eb1c6517361158e80879b38f40d685b30b6e0ee431d42af85720abc0f1408b81162cea167c4790b620fe431d408b81160f3429e8e3d0a920ac41e986b5161a39f42c885870b262fcc00a840d094612bc218842b095a19ac3f385cd059e)))) (q (q (ReplayFast.packedGroup 6 0xd4c34c81e295ff02c457f8d7484af0a6c17884ad0fde12cc09f82569cab1a9c72a8053123d360e6c182f89b9f1f546e74df5881a02e411c8df49e0b365c6d34f039de6369a6e2c41908363712780c0cf01a209422ebc5d71ae13b2e0a4811502223b2a76fc2371dbd3bbe11b82c68caf195c77789c8952f07fc1614a33891228cc24646a9834a0b021abc4ad1432342435089c9152e032c7038c6685e717b417986a885bb0b7418e83569dff0a6c09f81989dfb14c477dc2390cd53be620684329def1fbc23c847b1deb0ba40d68d430cce0b1a68fc2331a3d37d60258df49de70b8c09f822b049d0bbe005852d05dd3bc629683bb0fa93bbe068851a9ae30ed46744935847224d46b880289d9735d41da85b69d6702c42484d75845635d400f4e8b882602e411c8935137a0b24740c4ed1cd706cc01445f58a5e08dc2fa4e67847224d26e7cda71b9d36b61158ce51b59030e24987ef084a142428381bf018538366d68af31c19399661a86a68fcb14b43f2415782ae183c2ae4de18fde24ca692c3b507b10f860e88d2486bf0f841af40c7818e040a6c4c05118cd35ce48d855a983f12440668c3897f3019448d4ba98452154c12985230a4a2ea22a3c547183d243e206890e9417355c6d38bf88a8b103402c8a0a814315140504d69846237826abcda71435318663088b0991f0dd40064c619b12228229ec53d1609315e2778d7298970aec1db849097730ba43f74401847210025adcd23028a1fba59fc41907760dd42d883f705fd2a9e67481b502420ee42d982050c75282e6d3843882f308ac05c817912b1265e20c848b091202c41d8801e926b02e44ac8319058612446d3874101b20f2426248078c32315a3a0c4a5154d1b1657184588d2b0ee430b85b08ca70c646d3453d876e003215fc3b70051073e00e8d5682f312441e48ce5023f296c16381ff0371022e08f83d3014205e423b84ad0116073c15f8e03168d0afe59d81cf8142047c1e98477081a161c67a8bfd02f212441c5800b095a369c603858f0b160afc543880718d203543178e2481ab106401480b709210286050811f07a60e440bc808b01aa24d429e40d5839e03541b28419014205e408f83d3011614f462d8e808a931d040bb453d823e0f4c0bc80a1039e035420c836516b6002429e8491019a02ec01282ff1c290c5e18b8bbc839f152429e80a102f2047c1e9808b039e2fcc62d86bb1cc6106436a8e80856319a423f8318839f152429e80a102f2047c1e98bf31cc6106424880cd003e350c6cd40e599ca08ac76240a182f2047c249808b06ee15f4206842b095e10c46d384ad05621aec32986bd0d7e19bc2ff8bb9132e282c00483650922165c6a980bb004a008c0728637014224ac00981cf03a206640a888b10d8a1a5434288808d2b15743e287bb0fda14d434a8d54932f05e408f83d3177212b42068bfd19ea124415f8ed0927704fc12942b182f2047c59f84ad095e103449d82b100120d941b48491017600944cb493b823e12b40458e251b4e24ec0d6892a9773047c6d3840d02f2022c1c282b1098202e400682371d952cfe778811e85db173411581d105d924ee6d3893b0cce14bc72783189277350c240893a898312446478319047239aa0bcc11f07a62cfc0bc84778b0e0e420bcc11f07a62cfc1c881790116047c23b8c5b07a62cfc5ad8593098227fc366c8af0d83229c287c6d3111513062628e0f0032034c06c8c6082f3047c1e98b3f072211dc08f83d3167e2d6c260808b0a7a15242c9817917e5130636689ff0d9105e600586bf08f2129c28784a909ba14446b486c1003e0bfc260817896b716441c84b3f88ee1afc08f83d3011610ac21884ad09462ee459f84eb09da1b0c3668e8b00122d8c5ad4bb98d7e162c76b86cc967f047c25184ad085611dc35f808b167e19e47328e0f1df2399a59fc11f094612b459f4a6d83a616da23bca6d08ee13b427484eb1de6047c23d847907a6022c1c8853d0b0e00a417f8e250fde25b470a4a6d823e12b423b84eb08f20f4c77c8c0719ea2ee2381c2dd058911de08f8477098e0f4c249808b06ee3bbc62d84ef09e21c0c3f784b3095a27fc36a8c3b130e1a8c35c82e9164a282c004800b06d2017c6258a6c9bcb20ac45f88bb111a37cc4224c4b91463acc03182730ce63794453888b1142210c625880a9d673b244508eb308451c0e08f83d30e060e4408f8eef09e213bc23c853d00523a9c7684b5d8d2e22c2381cef31dde3be408f8da709e213bc045847b08f2124c381802916ba2d1a381c3190cce350c1bb857d0052069416282cb0b8222c445487030d2d3bbe08f83d31dde12b477a839093ff1ba44ff4ef5823e3bbc7798587094e1fbc77b8369167a0b3c6cd4eef823e0f4c77a83911c4a047c6d38eef1ded2cfe6d38ef3167e3bec7684ef7823e11ec0458ef69df7047c23c89170b6a06b41584ef59de6047c23c853d0b0e3bd459f85b11c493be608f847b01160e146d38ef7856224ee647893b06313bd62c3853d1de6047c23c84dd132f0bfc71241798432265c1ab817903a60822779c08b1dea3bca5dcc4ed17723a9c7124ef58dba3992779c11f0b220f4c1c88ef1895a389408f859107a60e446d38e8b1ddf24ac0d68b3a9dd71a1443e4edb840207f42bd4ed789de13c46de80288e8307f43a0496d85d2) (q (ReplayFast.packedGroup 6 0x22d64af82508eef31b440f47239c46222a36dc8e3117220bc40988650b02263236bc68711cd195e1eb83cf0cc50cce4a188a8813b396404e840d153e12b43368435143610cc064808b123e3b3a04ece59167602742c88657094e0cca32bc6d50a721be435d8a8d15961a8420c85db137228bc68680cb12d10cce04e8591167625e472c86d50df20b2c50085930db6028435d8303151a124c3f7869f03ba2cb466f85531a1a3d044a3866707e606ec67582770532365c1998842815b21e445a80ad11910cce4508dd910ea3d44056c88f0dae203a04ece5916761b545d4809d094e28ac49181e10cae26ac17d82950196167a04ecba91cb22cec54686d50d76081c18185ff0afa02742ca897916ce02b47a0833501b603b42cf849309661fbc5668843115622bc3608332871f225436988e2866722a416581bf1d922284453888b114604d642e827918ca2eec3bb80471316246c4d9855a815b16544bc8e590daa2a3409a8acb0d421a9433286690836106456281e1015a17da09ace590daa1aec1998595151a081c25887ef0e4634345f883f3071e12443328669026a251a391c2070e452d9e59d8e590daa2d9c55e4e358d1e22b204ec09d0b2d3766464879b1025167e36a8a8d0d42167c24647719c6a1dc4419498b824e1dcc4c58d36936729c43e284cf13420de2442cb6d042a219c0968dc8816b02d433285b68db320dc44288fb11e6214c44d89b30db1225e47286d3112d372e42086d31095365e41b888510a6226c79882831e8934e64658847111e20b46f988ce97e3292c5d8477d909a208456988408daf1b4c5df409d9752396459d8a8d0daa1aec10385eb0dae28144b380150efa12c42598991066a356c07380ed1762017c04e86731d0d027633c809d08e52ec6004841b145e12425d4cb3b1cb21b5435d8a8d05ee360c68683f3175212c41f48c35176202641458f409763396459d86d505ee360c54686bb1a1a0fcc5d483e91b9627947a0828f19f92ea636a86bb0d422b3c5f843e989621fbc61a81df0d45034606580d1154212341f4851a946701fc6754a018df214e461a453b8b260284147853b083610640068229027a34e46ec8ba900a626e24d5ca2b094e28044d5897107a23aac51949f1914e21d44218bb110162efc44549dd9052210c64d888a84af22cc45386cb1115087e37384a714561a8461a83cb07a23aac7954099854227fc37489dd04ae087c3f789f10132365a5f8ce391465279617b89ff0dd20a7450082f113ba1fbc6e581df1b2e2fc412742f78dca0bdc3f789e48a77164c147853b14e92fc6018805c85df103429082ef17e13d463cd880a8f4f1e9c6624979882625e24d9c9b30fd13d3e3f88d2a9e9b104c245848915c639ca7a5c9070c0a242a72ec0251cb93d261eb85fc9e8f230441b88f310da206c429898d825a01144c64f4591a223043cd881a9c9b152472682749b8b08b4598866b0236371249dcd89045e014449d8da69e871f9405d83a69e831aec35b81ab1a1914fe3018601120914ee29f853b17513cfe114866b01760dcc4c881bb0e9d37b635d86b71a8a18ac6f64f359e6e22c2797c40d094611b42194f21845a34e22a3c52101420a3c1148a750a8e106c20c8f2f0aa525e679a866d0d760f9435b8f211a8225e279ec4651e693cee254805e821f043c0064f3588263cd42294f39851e13ec11489c50cd633ac2968e9c9e6f19fc4594f3588a22b8c0dd460b915a182c4594f1191f21a0447e4dbf881a12b456543e58d6e0f9435d45398bde12c435043e58a7234320ddc48907ca124209ac163026a06ec6df447d8fde11f42f18e988eef083c0af83430aba26243bb4ee5884a39a60238f1098cb01ac0218c6499631a3c4804c5f8d1e20d2517c3f3077d1b6644d886d145e20da1dbc9b90d4e154c0ee82fa852b1b642538c5f183e0a5420d8a2b0d7632c41db8d0c852b317c25386d905290ede1f9848c852b12241f98d0d0d7506ae0128e688177009400483b701761242056c62b0356247c2cf848d015a032c14a86b10d4906ae316862b0d421a9c3588ac5005200340d58ee492a70c144a94f3390ca217c41e8b9f10093cc644d82cd10a5323e1fb83f3191d307e01280230c6d2c2e3718cd4816b124474c80b4925718ac585453987ee14e2177c40d05de177c59681d112550bbe1dd8757183e0bba797c13d00193cb61dc87d49ca71aec1038dec814b039c07880a48677394c19d4f2b80360f5c5194f29865e0034733c41b1ccd1a5629086949e4f0f242484f1798ae00a219dca1b0676319a6e7c3b91b9d36a60ff8da908f2342236bc6d71e2d3c9657a86948ca711ec3294179839e05e278ec89511c6232c4338f1d10293c8e44e88eb10de234c78e881c8efb1adc327877c9e4313ac78fc0f101da1b142484f1d81fe024278dc32d1e3317d40064f178c2a1ada10dc52d0776086a541c66501722a0c20045458032151278ac4eb0d6d1f9620c87e49e2701cc0064d858d6636142484f11808604aa787c4ad081a1a9435082e7186a0f541e58f0d9d1e319a785c91f09663c264a086a48a6b14dc09585348e271c4c3c44f0797ae10d277fc1ad080137160ee81d9033132be1da893e8537178c3a98217195e16dc1f9863a8513104c6e2421f85360bc425887ef027e087c77f8289049e08b40be820303fa) (ReplayFast.packedGroup 6 0xb2c18388d11192223c056880f01fe0c141428a1d10c2272c39f87790b590c1e36a8b650cbe1b545b8873f1752294c142879b09261a3c35085db060e239a529c68f14a52ea611e8d9709261a842ed8cb096e308f42398c6a8cbf1b5411e865f11a2223c056802906060c1435c88610bfe18b439f8d388cbf1b5432f8b6591262024014881510b635147ad481594762f1c61f465f8daa205439f865f0d1e294c1838db511cd294e0148d451031197e11e88f3106e365c32f8c9a902b0b347088b71102a09e4517c285100920565298a2f1029294e1668a3b060e2192517c57f102600a4517880503ca289c53884410c0e1e843d487bb13421dbc6ca8e86944f15fc1cb839514c61d9c3b487bb13421dec6ca8eb6935b23ac44e88d3120e0c1c40e48cf85521f6239fc29716c9030e06188748cbf124c39f40c381862cea201c8130d96207a061c0b51cae22c40618aa909e213bc0e98402818702d472b80c30d7e13bc27888b1047a00a43118c9f06060cc46d488ce81871c4472b80c303a622c2061c0b51cae228406188b11552395c27784f11162100e45486dd14a612c425987ef0806272451381d9135a197a529c23d0d4216ec4ee40c38dba13c427784c714a6030c0148623193e36a47ad40c38dba0b345d48473157e19e42ca8277018622a25d4c8c90052203c64f83031759030e1668e110c7a2ea43ac87610f3e1c1c3d98441072e317c2498dd916c2030a62fc6a11a1216ec64d8c5e97530b3450e87e91001294e475889d103a00a41668bad0c46294a0e9c59103a52aa63728595175119865e685348cb7196c55486609b6b35140144da3808e127c2124d9596c235fc37d8ba1008e10926bfc5c7025e14da442c2cd110902fe00380be9287104c4a14a33800e28ca56cc0f515b11a7e34f8ae6985b1b1c6164d6b8bc63bd2130c39d04c12d3e2c18e46853f0a7c5a7453f8c7a14fa508ce051421336e3128f150a4e32844ea86b709ea336a6b0c6250dbe1adc26f852709ca1ae407a8cdb939e15ec01481ff0b7238f41e58d7e824b16040924241850a0902183c6d3060d2216141888495ff2bfc00f4935817224d25d6c28517591e9e13c87a6998f0cbc71940bf9b6a02fa36cc45d0db128ce11a8a3299870fcc776411f8456047a65fc9471c5d32ee2958e36996706d46dc4ad9804637c234fc69f15b1325e00e8da28f2b127c3ca4c2d88ba330a5d9c29317652f061158c2c83eb0c740fa41578b02055a176c01d05d92e9e2188ece84c314a41304b8981ea39e25bfc00b1bf92d3e2058df885af1b3c16b4b0b88c6325a584c00b1b29299e24a8d60945b11845334a1b94222e224f9c62d1e3527b62738b0a8a7f155c29f49ab9cea25624a6ce7d0ead08b607a894c826f08b409b46e38dc635aa440c52b1459200e2978b4e862f0ab418b433d867a200a376c4db14350bce37682f2878712b477c435f87860d7a225c3f508950ad615a8eb8889b1134663487986ca32ca3c5c1e119b5056e37d87151232056c37a477197ee0dfa38fc5db17811b66023849f1775183e68f8163066206722afc4d301f614220adc60902b615721d5c60903ce15721b0c6d3059a1c5437d878b0dea0e541b0877b174e0eac3e5855f0ab6079c303891887571c9c38f8441099e0eaa1b0c3950f461f1c1b083e707550c4e189860f0d591a562e98694816b39b405a46c18a42176c2a68cbf0a9d02d605a88b28b3f3844468881b144a2dfa10fceb510d10346253821f14561a840f089ab158a034417d43e5903e215c5df889e852b1b1c45741d38dca1be42f28f5d0d42148c3f781dd03b22ab47058662837f2c24331413588e619d205ace59013a1b5433b89ed016a360c14e828f1e8102d672c86d5016a37b472c86d5016a02745b5867513da0f9414a8472816b396404e86d50cea27b41f2845b0cee09dc54686bb040e0c0c2ff8f1f1b020cd406d80ed0b3e124c25884b30fde129c73e8acd123e06fc16581d3016a16a44f9847305521b6465d88a114121b043b8888110fe21f443c813510e51dc63b8888b1ec222144164f61910a20c409a882e9ebf372c42940ad815a211a78fce59013a1b5433a89ed07ca19dc14a8f1f1e81233e467868f10d5233e7af8f61119e3d6a7b0c68f10a1233e1668f610d1e233a7b0c27d0d1e20627afc68f117d3d7629c85e513e53d6e347889892f3333c33543e58d6e0f9435d8d410c5a25e27acc6b70d76315c31189789eaf22bc7aac58310513d4e50e88129ea301144054f458d0e22fa798c3cb0a99338e2908a7498c704f4671427d808a09f46314f2b8cee3c7e1538472818f146c063848c9bf7398c37f480393660a0440143098cca106c20c8dfb00190c1e166845d01fe01141428bbf143a2eec18483070eb21d844e5879f0f661de41ee834b1232084c5d04eab87ce3a1e63889189c47199420c89809adb2afc36e8b6b08e532fe7318cad9d4e32b42db4ba9855219da596cb570a192c360d586bc9597009460f86bd01da2c342458491039e0f242fc83bf1563148c2a64a2f90120c144024a1b882611a42298d6d0dbe35424a9c28112a526ce13c827d10112636370867693171a1441f497988263c7c014496991d619fc4764777913e1ddc42b495f88d619ea4a1c2290836106465f810f1561032601780c900b9248e23582a90cf5))) (q (ReplayFast.packedGroup 6 0x11c3aa857d114e1a4c3c6471d82a2127a04bc0db1142011c34782410e8a1c7445880970eb223a204bc7970e8a31b455a83770e223d5c2be80968e231d6440d40db914e228406d80470e221d563e788b08e231e5c3498ab506ee386c6c582918b221c4206dc68f0e8a1a3c02382410eaa1f1c45080db11620a4447485910dba2dac52a855c85231e5c55a8377052222ba2f3c7c702aa1da40ac8c710ac23314186891a8523164404bcabf0dba315c33b82910cca199c2918525001a02e404b42918aa215345c887b50bce25ac11b80b10591036e347804704821d543ae88a11c22036c40988eb05aa287206dc2410e6e036c483881d1dce1b7402282851616315c791806300520cac05b888481b71f1c3cb849d18da2ad45e6881b10020ddc2c88ee70dba05543888c57103200a414880db1ae51d563aa80471142229c3c787cf83a622ba3c7c8b10b261e363cb8ab506ee38943888d8a8eeb31b433f881e8eab2284023868f04821c743a2c75910a51cee278832f0d751c7638e88cf0dba22ba38ec75d0e6e384439d82d50e3a3d4a39dc907103a1b74022828519de3c8a38ec5930f2e31b455a881b06ee1c4437cc68110311bde54382970511128636983ff0942141c52c87828c9314844d6892b11e114e651e802884831b5437c81a38a7224fa0abc5c90da60ffc250864912721e0a086c96b005213c435d40478d1e1e3402386c9021a213c423884510962104426885310ae15fc22e8bc909a229c40ab87b1198227920abc395072e11742bf87a30f8e2f1456b806302a2259441e8231093e09c44108b1902ae05540338bf8821b22a444588a31156229c12088a10f1a011c364868f0dee22cc26886050f2a27943e38ad702a21e8c5e280630ed215fc22e84d10c0a29c41ca839703461c740868823100208c414c82708e3b0a0c10a812d0afe11743de87970e9a1d746528d950312011468a46f7914209043c680470d921a3c37b88b309a218143ca89e48def11742bf87a30f8e0f9c4598bc50eea2b5c031839502a2259424f885c8b870ca44d5459d88ba2c2c6058442893f08c451843a986062b841188af31c1a13643f785e1076a35c470b42418f1a22ba109cc2713d5068e188827914c5011e454884303461a3c36a835f1e1616ec3c684751116229c02388a2821b1e5c39b875d0481011e45082ad07521ec43e787dd115e22ac2bf86d3008e22b40868601041e192a086c49f093611742bf86d3115a1804325864904260ff4281810c808f15fc369845d0abe22b4300864b0c92084c107804687531ef43cb87370eba1f1c45788ab08ba368c36a89eb151615fc29b83a90926108435282cb115a20a4120892f1016054412282a904f234b442e43a9979a04aa1afc6a117721a8a0d1c78d0d1e068c42a867f10ae27cc74941a38f1a068c458867f0ff1068e2e188b0821b29c438e8017072a1d543c783a90b3a068c08680010aba27a429a404787fa18042bf845d12322d5c39d8745008e1e546d186f706be1e4c2ce8989021a24ba478c029065e28f22e1c78d0d1e170c47889f3944e25ac51e8029135b27cc11c80b918e9170e3c688a10d1e22ac70788af0b8626b43f888a70d02127434b878305962264513896b15be294c01481b3080227ca529c02309e228d479449ad914e228c24e87970f7a11746d18bcd135928f601184f1016e399c217800d146b0eec06a49f38c5a06cc4f9852d077616e2513c4ef191a0ee4315897d128e2c1424881cf1e920af42da4a23885e00324f2c45d0afe29c41cb87b10fba1fec6168313062a1c845ff87148ff325a470788ff118a387c44f88f71212127416a85c30afe1a5c3f887bd0f2e1fe47728634935b170c2bf8534920b073c7a4478d8d1e1e34473c6e519b212c4259893f1795234611c82d90632352c01f4885846209bc6a4827490c317d4430478d8f1a22c2433c2790ed21e8c6388cc504ba3abc220486189b200323c6c78d1e6d136629684d8901f231470f88ed093a2eec3cb875d1c321f0e73482428f7f0ee47598f248f37008c05b848b09220f2458981cf098a0b1c06b89350f360efc00581b88f370eec0da800c8f1b1a3c3accee70dba315c6b786dd1dce390c35d473f9d5223120f2c875108602d426f81e5094e1b9c17c8e1483cb079405a47118a422fa204cca0301322792347c875015a1c4476386d51086360c71a465f947a026c4a945e98f1a288c2f445bd8662030a2d6c57f15a61f0c522459991ee176c48240ad90ea02d405684df0e210d862ea8e1483cb137c0f240ad91562d9c0564307864634f20f2c6851c3904be19180c38dba188c35c40ad90ea030c36680ac824f1b4c45340ad8e2202d406188a11cae131c27784f1015a228c4458475024e04bc16688b10daa233c457885d16da20a2093c127025f22c436a80291a8a38d2093c2cd11621b54457812f1aba07945b68127105d0796166802910ce208c4428c9b060616f435c862d1d99049e3ca845d059a0c145b68c65005220c40f2857f0d1e289c0938a35088104be15486771d9215f4453885d1c6a16644548279060a0b346328795024e1d7c3ac8761139625543e489210f3e1c1c3bc8d9507563aaa093c307059a09141218e69024e04bc1b043078b8a2d843df8534815b02d472b84f109de030c45084c7047a26b436a865f0df2) (q (ReplayFast.packedGroup 6 0x24c4148583012d024e347845d012612742af8829001e025e42e88af0b2235b2007cc6d093a0b540ab8d0708ba0a0c10a86d9177619341a580430a0a2d5c37d871514e20eac38783950f9a003c37a875102a5024e12088b0800700ac3fd80470d1e0084001885709a219fc34386ad012e21544288303107a14842ed82310202383426c8d710019000e023800300431b0c0e986c880073cd4000802b0ff62284023868f0042000a048c2d316ad00867aa86930ff61f743d8877b004220a4459880b050628e410a84d1062a0c4c07f864d0f2a072c5ab40218a66023441488b3050628e410a84d10d0e0c541898c2d0c9a1e541fe80210e421f442e88baf0eb604a2000c00110850196186820f0691005e16a854f0a9a0ddc0918ab5134a34da001c1d31212289434386ad07522402000c001114200ac3f887b10ef6011c34780a90482019400186bf0da2383c677881d002e21ba001c24108ba000c13c80170e22207416a849d0f061b642af86450c8e172c2e4850706861bec267830d1231000e120845d0122000c3ce872918da036a001c091048205fc2998003098e31b44d4886f09260cac14b86f712b2347c008409184822074402868104620a5c14489e71031000e22e80030e22207424e87830c8a141a00bc0ff050a011422e80690122167439989210f3e061c22240118a460032001c9a90936288422e8da301fe0a14022801101261c4c0018a6f06b9004639a873313961e7c1ae837f0f1231fc00b400380221c4c386870f00060e5439686fb0ac60b440f381608153011c01587fb0152042a0c3c559087e097a085c68f116621742c98188800b072469b40019142011c0bf802b0ff61fc43ee87b10d1e0014046806500e2042c3c989890f3e22cc22e84d1178a0c5422083130d5a0e5c188800082171a3c02388a100561ec43ee87f10ff600140328071055202a445984d10d5a0c0c08587a50f9215740a8885d026708c4136410b8d1e019403888b309a20c4c18a808d08ba14cc5e28441072e0e5438d87250e621e1c0378043179a109c24d837e815301c4459809789a2363a038c6cb11650006010871b0aba1d1c3988161000201ba033c90b1c5a363a032c5930482233c4588c610d7e1e0c34085bb115a14844d6892b0a9e00a409c8a52800b05fc22e800500e2011414280ff00ce1e4c3ce89890e521d8c3c68b0b01260194008870d0dea15740858a4680cf01c407f8285008a05fc22e853300ce1e943d487c90e521fe2038c403103e134434386ad10320c4429086f71009019e3ba845d02fe14cc0388045050a03fc4d48a210926126c1bb80a90d920f7403387cb0e72024c00887130e1e0d745d08503038a2892033c0ff050a01140bf845d0a661e34389837f01261e2439a87431396025c0338231052e1bdc2ae815104da333c19385c280cf21c4268806706261c02054c1d30522388204bc2850ee6287452382d1026501c6201881f103a13446c78186800b1174299824100e21e843d287a913421f24394875501b631b400240718482117403887930f3a262439487630f1a1d5406d82d5093a1b442af855d07ce2874402896104f23162038c2410b2611743ac8e0f00e21f2c39c80db18da127455a87830d020ddc2dd8a81103101c612087591c1e1174299878d0eaa00141428c6d01fe288448380db10de0f743b8873300d21e144908c10800b1e3422e8711103a20140ab849d156a1dcc5e680048057222c42188a7012e00ac2c18829114200ac2be8071008e1a3c05488b310ba0626118830913ce3012054c45d04f202a44594187903e20145e28231052e1bdc031828904de148c2928327065200344d580b9096628fa054c7a30ed2134462a8559088100ae45388a1012e18f403886c9008e1a3c1568475084214cc38e845d0f2e368c3e3878d0e9a00ac41480a9050608540aa849b030e04a4496842682531c3438a800f025206220c3c7c70eba14cc3c6837f0f122ebc00b40a98f8e20a40aa821505061e8c22e87970e9a14cc2118bcd0f1a1be437a86fd01f61c34398800f00de061c1f18b92805711743cb8da30f8e1da42998c710ee61cf424d802b084e010c2f380a910751cf622e87970f8e108c5e6878d0f9e0ffc5fb85e70fc620ec3d98bb48e3b11743cb87c70e6e011414280ff13522c2c5108093093601943c6878f0e25108634788a100e21f1c3d1842111662f142ae80630e391086450807110ba11743e38773116602a6268831110cd00ae3e387730f1a10841bf80050f0a01ac015873d01511fe64d48a210126126c3c6871380221c4c1bf407180e2210a37cc6f50f0a00143b883ff14c21f8a038c68f008e090403888b081b723ac40e8045050a2c2c791806304620cac14b826e80e3025c02388a1114e1a3c31e879708ba31b424e8ab506ee036c2be8f570df20aa403882d50eba34dc09185510a42364237cc2410f461e5c37c8f3304620cac14b86f704de018c6678443098e399a37cc2d50eba34dc09185510a421be206dc45d0f2e12745e68ab50f8e036c0ab878d0f9f14cc002815510511e3e0aa80048f1b0e542ad40db88ba1e5c5e6868f0b261e3415480db00e32174118832b061209bc5438071199d1e363e3879701b63ccc3aac2971a5a05442ae40db8f8e1e8c3b48c710ab615741f3839512c1025e04b80db1142) (ReplayFast.packedGroup 6 0x33da0e2c00100420694297852d0826004c1c681c90ce2003405c89bd080e1e440e2845508a210040798e6a839314bc29686670326003405c89bd080e07142008a8305862b943a984ed1a0606620e2c69d127e1a6c69241a58826041433541938462344c14b84d90a5e003431980b900fe0ca44de8187939e09c2082c413046e08e400683bb020a247c34c8c30820b086c77b8a5e813311ac2098bcf00f2344c274879108a90086010873f114e026401086f30002041407d841313ce08e411b852108d6005433a800d01420eec1ba8b3f011e30e406980b101ae1244227809e820b026401086f3119e03ee33f877681330084458408f8a4229740e4848e804303ec29085db127e00843534017802e350a000c8a3011e1a3c3ac808f0002281479a408f80021a3c047872b05b60a7404c86e1064226340fa83530326088a04cc08f0002026408288ff0cfe23f2082c1a50002023c04c873f12d2117414e868f04560b6c12880410e56048c082849d084a1e644aa81870c6a362a0c3c67f11ed0416000808f013222c2047c0010d1e07140478ed101b70c8437082e11a7612c41aa869e811f071471288a71142000434786e91a7627fc3f781db020a0714459845d0dd234ec24984d103a60a94153869f0606036c3638187011e1fec3d1821e81b7214c43688151035023e15382a509a211740c381cb0ff61e5c3d187c7011e2ecc06d859e83a711743748d3b09260b841a9835b060603e414a81cb89a227440c341c5834a00043478d8113e600046c08f34834b00045018ed10002280c347802b034903ee0e280fa839302c461c40fb928e03ea0d2cf37034907162ee8d70834b000450188b082c3294c01440df828638c2000c0010d1e1d640b04093917e1a0446140018d1e000406f809302c23b4411582e70daa1a8c3528acf0fde0fa40ea84011d89062612682c6830f13440ae417f9e8a23120b0c0df1b35057630186ac81bf1a3c06f875902b9055e115852f036a055c7048617005202dc16385d719c904a605c8665150604a4248415d8002037c17b8f3480cf19fc03341578c3206cc70440678d862274033886e81bf037c000868f012627cc36a8d8281bf1a3c00080df0cca14b42978f3502a70b9c0a98eff0019054e3f78d230bc22bfa06fc0930d1e000406f8f35036a001c11582e719da04dc16380b1123e3b141e68eca81bf1a3c06f800082530ed4672410b8bfa3d244ba40df845619ac26c8dcc815313c479440938d1e000405480df01263b4207ec01b003217e206fc093005502a6054868f0002024c71240db9a022d3c40040a98d1e0004049822b0a4202a406d85910d2a0a442e988070a9e04f40a280df1b5a339400f8db106720b64006841b009a24d206fc3b507060f4c70b40db80021a3c11580db01bd03ee29085dd076a3a9c17f8a5d059e0eb424880b91485038e1158ce519ce09440a28053003d037e4a389e681b71484115813d036a2a9c2ef85dd1ae902a6290828f19c6040426c894301521644631800c81531bcc2a389ee812708ac50082e70482011c04980a90d3212c425987ef16b63b14673841b0172100433789c1034a32e42aa40a985ce348c4dc85ef0be202c46ba89c1178206bc19c80f5004a2a82049c04705ce08ac147853b18c6093c5ad89b901622f02023c5210bb62d6c2a9808b0a9d00863f781ad1a860f3400bc4810589000645188ab114e1a3c02380010126005c44e80210eb200ac44d86011131008633f889e802f1a3c0238001012617fc00b86bf0042383c35c80979dce0cbc78b40178d1e011c00080930bfe228404b86ab1162005c3a282d501b6037c05484cf09a61c043eb86810c21037e0f481f303e21e9a054c2d5093a117413c8bbb0d56037c3ae87691a6e31c434080a903921eba06fc6ab0f62157c34080a881b7036c27784f100523b9c45740db92ee374c43640a98a0e0f7c6708610802f1a3c2ff85330c0202a406d88510a4226b44a789ad0d7a1adc19780291e5a0ee400b40db8c0e182424e845d0bfe0b5413c86d901b61e5c3b487a308ba31c455a82d5093a09e45dd80430db21c943c380df098e1af41818cc502ba0de42e582d703de1e0a06fc45d06ba0dfc1e284a081b70b54304877b0f621fc469586410c7e172c2e4834301c6141a054c6010d1e17fc06d8851107a148405440db893a117406d879718da2f3406d87a30c0e18242ff80df0886131c6e9885c81bf0b5454980fb0abe037c3d787b70fda1c241a38d2a81b7181c30487b10fe2157c695863f0b96172428680fd0e2d02a6118832b0202218204bcf370d1e011c00080930bfe3d2c48585911cb62bec14885d3122e0e22049c5ff03a6090404b89090c0614842ed8092812f09042ff85330c02181429f85990a42024e2d885b31cc606b40da894880030004445402b8a42003c4b584ef0c563cb41dc86b7002f25f42dc89471b09003e4d68005991a14e2000c001114d000e18c81b88003011c34780030482000435f8e0f18ae2ae408640018d1e011c0018241000200ac3ee800510421d1442a858314723a4c2dd8648800b1a3c02380030482000401587f11142024c002857d116212743c186810b762df400b400584f211743ee87b10ef622c416a849d1776157c414800f148a1f144e580048127011c001800100561f743d8877b1142))))) (q (q (q (ReplayFast.packedGroup 6 0x251c09d8ede879b0fcc1ad84910172333c64743c58052097e14b825e875700742528932847f0dbc006408f8002023c26d823f01690dfe06482c684fb231446a889f10e2215c40f82d504f90d1e1a984011851078607e81e0815b08e44ef408f8002023c056421999ca0acc3c583cb0919023e0478001096e3cd20f2c741132d068e46a88710346215a04cc231150e004429180b9013233da047c001011e02b605681e4811f00041a384dd09c2023c378837f0a2212943a0802904320b721bfc001011e1bc469d8f34811f000404784a71e69023e1d58e25068e131c1bf808f00021b9c35282cb05ce0eb445088431146217451d880a875b11c462685970ce90eae00083ab1e690dfe6cd823100020d1c26e84d91bc60dfc53e852f1c2d0eae37381ca834709f440f4099877e0c6404c408f8002068c0478e2483471b9c0d186a4811f00041a384e10a420dfc1d589e705fe023c11c8bda8757106420d8485090600344be8c77085d0dfe000834709ba08c4543810109b212141bf43a9803a0f2c4a44399828a03921cac74112650e360108e2480230d6c0088a8686ff378c51143798aa2077c2a6435f81ce009471c84050a310d1e000823f80423cd2109c193016e399c51141938046009451a418985522c6a04cc01b0601008637384a714560d7c69d82eb127e0f444b8851b0a2e3a5423881028003000401084eb016a310c04c86dd1eb105e619086ba8133000401084eb016a104c0bc83790132058c0c48a271dfa0dfc0c9822b05b619ac041834713361b1400683f70922045456e82b3019209520c9c001004213ac05a809906f2058c0c48f4d039e009c112841302f2289c77e837f032607a442e88a9055a22c4109884308d6020c4cd8393071a08fc45e438d9e8e1b6c39181eb10550dfe0bc8001004213ac05a83790312289c04c885d08263bf40b1857d06fe1ad407d83ab04262b8c1cc82a3166212441598ec086ff11ac33680831e2a0fdc4cd421389d6104c35a845307260e640318ec106063c4442188af111622b413c89628327009c2758413124603ec009808313361b146ea83f70922003435b8add057619c4335811b033d0626000802109d602d41bc8163005226b47684163804a25741978a3d183d0266000802109d602d41bc8e0f02f2104c1188dd3150e17fc04c81891162058c0c98a270b8222a444586810425064e275832b0d76374c59287911a5a19c435a4163804a1e6a04cc001004213ac05a80990026374c2ff83790656399c35d8179052e058c0c98d1f04be020401485c1115614f465f81cf0cda08940d081231152126429b89e90ea90de627586d5151a072c35d873b065634344bf83f3062905e6000802109d602d4209824106b60e347a681cf072a0ea40bc83ad02c105e6000802109d602d41208f4d039e0ea41bc81b906fe333c0bc8b1308010eb620989e7191a0aec4de43ab89d6104c35a80fb08a60e6478943a9848213ac19689ad1cce0de4667837e872b000401084eb016a0e34209835b0482164c49180fb00260e541d4802702fa06743388f1507e60fdc18a43a989d600a41968add0d762c940fd8cfa872b0d6c0128a5315950e36209835b048213ac1958a871cce00421bfc41306b619ac11581470a9e02844a4437987ae17e2010cf35004236046cd4377804a008c05b800d01aa06e41e4870286bb1ba434f8d3a830f01e414c8187171d00860108b3a86b714946994353952e0b1a1a5c6630cb207ec110434786e60dbc18a41798a4a05e466741d39c7e22ac30588291a1e21720c4c413045619ac0e9828f146633f408a800d0a4627141f080c903110086459802111ce389401083090dca072a18ac4131ce61242094c12900190c2633f88b085ff08dc5f0416385fe0a5c1188413093e1164362826f02c6124419489cf0172398217fc29704be377a17bc8a108c6202a07dc41308a2114c57180fa85b70a8c4af42d790fa22e4449881310960b3450e4281911a2034140885e85a707d43fd876904472174111888a859f263c4e7874e8043008459d41798002104c0bc8f4c854b06e4162429d852e1f6214ac4911ac6122a148c90310aa22744838df310710a2603f800c850712241fd84b10811084e47c88511202084c41a425f84620c9c6a6424d84f209fc41040218042366a111c311108609e412e421f828215520fac15d0d0e3b8a0f4cf5711550726343886a838b3a2435383b1127d06962a686a7070624fa085c4b30fde26e4082c1410a9d03ee60a8490804300042098021045613ec4f3866b09b2054c0068e8b017204a44de84ed1bc600a463b81b30802339417183b5021616d2010c0010826008407d88bd111a22ec460873f118a181408281c5105607246878a8710bd03ee0d2800103d211ac07d41e9804207a42cb81a50d261bcc0fa867c829f077c0a7420f88261144571848883eb07a401081a5055a03ec14c867f1c5507a60d281e901f507ce0fd819e83e33bec00640fb8d2603ec4b441e183c20c020f7c1e1021507a60d286930de6313c00041e780f227e20d2c001034a22c20e9c231179e0a645c784e91bc506960d281c98396199c49480b9039226f41638e81150506960d281ca820b072c2358413020a2b6c26c852f001a01cc05c81c908a626f47408400838b07140e5cf0b06bd072634e893f076a) (q (ReplayFast.packedGroup 6 0x177c1dd80290c522c720b7c94700bf064c0f840478002017c47380470cca14ac2938c13017225640ab8491039e009c1d781a282af02e40b78958808f011c02f814f91ce3892072cb131542006c588404781ca08dc02f88e70002162c023830302ae184c5d181b510060afc2ba83930b6602c40bf8de302a205942dd85d3058e0c7c0a782cb08260f1c46288ed113e215c438890b11ee093424e880f1e9d0f1e39f83c70cfe23ac22e88d2878f19fc04dc8d31c5a21bc42a889d0882026c66240e580be239c0238e2511ce00042c580e5128e1efa072c00102fe0c7c0724399839e068e26281b901b2100202fc05f000203de2938d9a80bf017c0d180f70002389415fc3b9057d0cce11b856d00010afe313897c81ef011c0d182370cd603dc6cd42bb846e12c43f7893f041b06a416341a3808e017c4a383770cd6312c006416f9e4e28a20a7c23700023b740d1802902de053c65141a39dba1e6a02fc05f1e69039605b8193001a106c072417f818e273c4bf857481cb3b74245849116260f241dd84c5001a035c11c83531269017e0008333008e0c0c000837701ca002c11b8de30ada2b6c07b82bb041a163c00a83a11d6215ec05b80f101ce045c163817f05960bac173893f00be12c424689710cda027c60281a28577081c31c420d8002011c072823715b6002c2b682bf01ef08dc57b847d036a1a9c49b82c681cb0ddc4a2837701ee19ac54382bb0916124425980e5001a0dac1068207040615ea072c0e500190dde20d8efa81ef003420c866b07ce0aec259849101ca0dac1ef40478002011c2c588e71cce03dc2098c1313ee0e441bb839881ef011c4738e670002162c60980f70c3a15cc1cd800d0bea38921a8cec918c2109207bc8e71cce00042c583e90dde0ddc11b8a13005202dc16189990cee0a9c1a880f686ef1bbc4738e670002162c1e3800d08320f9c0e783770052087430f865a87d300042c58399001608dc5098029016e04261648117074215da043c08702110e664738e670002162c1e3800d08320f9c1cc836b01aa124430f80b10aea13140fb83d7079e19721f3c489091602dc063836b00190f1e73383e315ea0034058894713610e6647381cf0002162c2bb8573001a187c5928419037202dc76e8b1305890c561cd891c857f0e841ef40478002011c158cf3505070d7437489b6821f1ba469d40478002011c0878413057e0a0c73389051a9e304c18a8b0705610e4611b856c862b000408784130506399c60980471a9e0afc48283e3056334cc0e7800d1bce0dd41e484c5196e3b6c0dc42838002043c15f8413008e12c449f82b1073e11645398c1305050ac625882b10a4e0e62158c7ef0962104c00b8a8715b628a411b893d0562379c260831507bd0afe20989590916304c158c66b150e08dc6f38e72821f000408786670a5214ac00680b91cce256418c87ee821f043c0238001078e0f9c71282838002009c01284b10fde0e44158866b046e08e449e8c8f07360afc14143e7960e005c48243c7821e00046cd89590c4e1d5c78c410f808e043c1e389051c4a00041f1c213194600a21efc5770ae6081431c43c7821e0f1c6cd43dd8b1e05a42bb43c79cce00041098757078d0f461d685f4878f0e841daceb1075b18a4014410f8002043c199c527066612c41ccca2918250cce00089591825043e08780171b350c563f782b1002e0dd4240896d041b18e4634410f821e366a0d2c57b1d62045c7704017896224fc3f784b3123e06b400b410f821e19a470685e1076a1a9c774848c821f19ac6f0896f0bc61a9a081c297162d039648f8a5e818f15dc5928572816b0e844bd800c808f000428f8587008e104c689835b0cd608e40068de70aee15cc18a8b0902d20fcc1dd8638808f00042c3851f008e1bcc0638027012e042c00085870cee265423980b50546233c5b58b130419031e02386f31cce023e00085870cee265428f84730546233c5b5808f001610645c8866b0706040a047c51f074203944c040478002161c28f8047012e042c013851f011e031c05a410b87e60fbc2b940c789621fbc49f82b1150e083205ac959091210640878e22812f15d41fb8576808f00042c3851f012e042c06380470169042e00085870a3e12c43f782b1150e19ac1bc81038712397c58440c78a3e256406380b11372153c2a681a51cbe03960878576818f123455083c71e6102d62ed871f1bf6153204bc0010b0e023e28f8b7f0216256400689970be20692000c001011e137c05a87590002023c26f80b50042025c36f86b70bfe316c1978c43075a040c4b5862b07e60fb42e080c7111622c425284a90e8222bc5f880e5024604fc19981e10f7a14dc45441e18d9e1f7451c86811069040e26f86b7065e25ac31583f307da1704063888b1162124c2548843115e040c367851d0f06116c3f8879701263d44212417b867a28ba04bc001011e137c05a8c5b0dbe078404b817a83c3023c00084df016a316c197832d18861b7c35b81e100520fcc1f680c7079a1294254874108360e620f0c2a3130905ee000808f09be02d40108c5b065e310c36f86b702f611c44b5862b07e60fb40638741079a19a420c894708fe283c09d81a919be078416343cd892202e415d897882f7137c62d832b065a1b7c35b86750b2602840bd896b07da145c3a083cd0cca) (ReplayFast.packedGroup 6 0x1e0c3f887f50eba1c2442e83431a6e082c6bb427d85423bca130cdbf1156383c2e0888b04a722bc42e88a90b5a20a210cc0ad09de36fc5a340ad815a086431b8d6f0d6d0866056810d0431087612e89c7068908661ab8b46815b02b41ab8ab9168d07be2a0808a815b02b435c832d03e102b610386bb09d602b423781ef042730cc1e141ef88de07bc0258675189a1034109866b081a0e9c2cb80a1086611e45bc800d046e2d1a109cccf0b2d07be33a840d17ea10dc0f781ce83f70e145c886731bd502b61038201015a3b440fbc40d095a3c3c3528c33197a10e2056c0ad03e32a7c5a341ef881a19d4050843683cb13bc4e940db81b61b840f284ef18861adc3158b4683cb036c0d986e100520c1c76840db8dc2036c17a41cf8be6022a0e2c4ef137506ce37084f119a906be3148cd6834b0e84063414793022e440a3801d0711064e0b58297124a2b52085c6e70ce9034637380d081cb042c1b580c6817700040fb808a8127124424480cd0175023e0008017011e0094278832f016e1cec62186bd1c06316c35f86d50dba17fc7338193001614ac11b856d05860b2420980e50222045c1728c19010e0a8c05a83a104a615dc020857d0b0e024c2e08e4b11160d443cc87df115a28e43408838832702dc19784f1004600940548003083208ac24580e5039e0a920b8c5290ae904860058029074218c45a8408f802e023c00084ef00520cb44d68dbd02131b54768408f811e005c000814f02e204240c981210051068e7808106832700042c3808f02e2304c04781710002005c0a78029002e00043178947001a0c545468d4e82e3000400b814f000e106c05c89590052124431783b9075e2a341cc414f865a35e2084c1090052000400b81218c5e2a3415f8ed08213005c0008c1301ef003404d817f1af200a204dc62f073615ca047c01718b6000426f86df13a625aa033c339000500864b88cf6802f000407b8001002e023c033802109c213b4377858b1e562732033c0010042023c2c5805f00ce284c0144067802e0004047858b0dde008402f80c7013613fc1ce817f0346019c006409b80be36ac30f821d140e2bb428982dc811f0084047801701ea0ac4000408f8042000404d808f0832106c2098109001a0afc27f4109890a104c20c8669000213740d78946813f0f84163408f802e026c6c080210002027c0848587011e048415f80288243000401080170136360404f81090b0e023c0148d810b0e023c2c781211c89042602f80c7036613fa04fc0011b02137404f8587011e00a204fc4dd02fe0f4426e81711b55026e00b802100023894141810f06360c7423d80291b660aec1fa8c6900bd005e0108001002e162c02f809b001608dc509802909da02dc07a81088137000401080170b16017c47384c7128e3b740a786131746027c2ba8393169a0544058819309c213b40f8800d07762f742d88ec909262c4c2dd82d90462026c46a88ed113e215c485844115d634aa04dc67f01362274188886e832705fc0b88028829f053c00b406782ae02b202fc3f507f215ca00bc0210002017c1bb8017001608dc2b68adb090a06bc01180f5085e18e41d081a4802f0ddc4a2806706ee017c0108193016e03d40068d9b002e270a0c9c00100420ddc3358193001a00a40f784ff1bce098476d81c512da0b143f781e5127d0716000837708f6121c0e2837503ef0f5423b41ef8dce129c515893f056a07961d8848e832700340f280c70dce129c1b58a2b056a123a033c05f0042000403386690832104c2428193035e008c07a82c9085e045c31c8c44835f00a40d782c9040e0e845a84193928e019e000839100023b7402f802100ce161c0c98e25011e00a405b81f1001a0eec5ee89050b62022c2b487e483670e7458141938002019c2c3805f004238946d5808f994618a40d985b9090e0eec0f7834680cf017c010800103261bcc033866b04720794276808e83cb13fc6f380c680cf064c02f80210002389403384ff018e05fc7458de680cf38940c98edd004202dc07a81f1001a0eec5ee8905162616c416185ff04621bcc33a845b09da131c0f28393114611043d187fb00ce22ca0f8c0f301ea23420f2c3bb0fca2c3c5ee41a389fe2edc063400380060b220c9c00100be0084270817f1b5638940b8c629036616e40568bda82df07ec0fb857482af07f4100857480bf008400080271c8a0fd41fc85730b1e017c3358a871a4d017e01380250cd2251c24281711a09011e0ab800c8043011c010800100be149c71240f1852223d202fc0470042000402f80f11c490486543817481e30afc1dc86271e5a251c3a0848880bf000402f8047071a162c3098ba3013e0e540f284130741027e0d685d90b65017e02f838d008d017e000805f000e002c1c8841307420ed4000804700be03c41c884130b0e163c01081931bc606d411b800b000e02dc18f82c7196615ac04f812104320b8c76540f18002011c010805f032606d411b816f082605fc194831f016e0b1c07882191ae23392078c00102fe002c003809f81ce03c41818001016a00540d1847106be3cec04f41a3916219fc13e419384260f420b7c33300bf251c000816f0b0e011c01083ab072a017c0c989591dfe00a43c58ca283270eb400683bb163905be02380210002251c1d5839502de05fc73383e3001a))) (q (ReplayFast.packedGroup 6 0x2ff45d380a10856381c2448bdd160a32740b08e5f0cee031c3598b768143300c33d8bf5039d0276206800500220214009809d014213bc27881610cee1acc357802902e62f445fd416189e213bc3368107805203ee1988dbc81431034002816301b6370c07d86770daa1b742f98107044e02842a289d91e7e0032050c2fd02c2025204ec005081a19ec21b80a1013a13bc2788b37059e37aa008c00508de2fbc0084163846615b20b0c1bd1ca104a650488ad0c961df47208a691051041e0b5819c81f7001433680ad83ca394c35b40a1800a103433d8b29086e02746f582291e7e3b6204ec235020200b42b38270810b0cac54382310a5609bc6eb8c9d0005004600280db081a11bc5b98057180631bc33d86bf0daa17042f9808b0866124c00888b114120282008c005081a0cac54382310ca6159435e4005802213ac4d18465000a103479e832b150e0dbc760407b913a20e447a888710aa085409682cd1b91004605686d5116201ec00280110a4204042068be3015a02143578b2b00190216056840d0a4219ac00286d5010a0bbc1c287e680f71034002801117c602b436a80850dba1afc06d807b052e19c414781e902960bf404e84ef09e21abc3f58d310926369c2558a770cce14b467a800d086e00a40168e4d0b76028613088430d0a1e0c43f8c251049027605686d5000a0a3c2068be3052e052c36e867104ee028404282590d7e027458f87570926262c5c682d51aaa1fc43ae82430d0a357a04ec2bb01b6103405686d5000a021417e86dd086e37ac5eb8101092216a42d185af0d7a078c198822680f70044050840d000a2f8c05686d5010a1b7436f80db013a19ec03d84ef0d661abc06983a71e7203ec5fe842b1642123c0068c9d046a33aa07dc2fd02961f94006823519d609b40168c670926369c2a485bb01f63bac342821910e503ee3f888750eba20cc4ee88a880f702b436e8005081a1b5400880850142027433d8be30dbe041c07d8f39012a007400c84091e860e943d5800d046a040467581bb00f616a401483310d7903ee05686dd000a103436a80850142027433d810717c603ec114893b16720032083c40d163e10ac3ab40fb81b6001405686dd081a1b5404280a1013a004c30786df012a007400c84091e860e943d5899105621f9c5f6800c813b165c069809c8143103405686d5000a021436e846f053219ec2cb809d09de13c435986af0fd600a46988167034e369a042c32b135a0bfc64681608023021405686d500222d1a04cc095028206840ed8554812b10345054011800a02b436a80db081a0cac11880110172399c4eb84ef0ca602647038d88810b036c05686bf0dba222c00286d5081a17042f9808508de015c14c867b108615f42cb808b086610dc249804b0f061fc43e38095013a374c69685ff02a21574455409589de13c43598479074e00a468f8167001a09b43338374810b036c05686dd1116001436a840d012a210c050829701a6072c6e9832b04623bf460f808504dd034e27784f10d6600a40b3827304da08d459b40a185aa170476a8ed30d02206441a82850f010256002840d04520a3c3358531012a046c00683730142059c1b48545129e3cfc7818488814305dc1028c8b19d62cdc35e4095851e08a44c78c1b04d9001605686d51162085c00284eb130602b436a86dd02c6034c4d1839308ca1afc06d840d01f6083c57180571bea124c083835b0312333c0068385198e369456e8041012a17fc44581e91c9204a447c8869109e16fc050412990860b546ae824514fe1d7a083c9a3081a00ac6d28041020d034e20689ad05fe034a083c5c11116217442182d50f0609e44ed402b86c62c7a002c217000a02b436a802b1b21034e0078028815311bc0c440a184f20b54206867b014210cc21b8493008201a64ed8782801f1034007400581b60014445400f89de18ac1dc8dcf092214b47274005815a1b5410b80050dbe1b74007840d05fe02a44d6840d00d200a429684ef0c56373a067c107019e034c21a40a9804a294a007c8ab00ae210c42e8279114e0b542f985c108de103400782a90cf6022c2198437092601044ed8d2a801f170415e8ed4800b085c05686dd0daa1b7c35f80db081a004c0078d91135a0bfc0be8129114e26b442e833d1016228c42180ff000901a64d680a9001a00a405c81c4800b01a410e8303000904a6206822b04fa0a843358da7033a19b40f78432801f085c05686dd0daa1b7c35f8b2f115e04a4129885d03d6205c47288cd109e003c07f8069060608720f5c829055a210c0f588a8857b1e044144129842e02b436a840d045619ac12989ad05fe2ce4054802909de04a2129c0ad0dba1b5445585c1115e1afc456860104a50aee2068d571b4e3c1a15ac009001608ec59c42b18d7a02740f98c8d07e612445258d5883e700a459281f2842f02b4104c6d51cb1069e0d3821704110a96025843680af11bc2068cf300ae0a8c782846f0546243c045867a839702b436a8b46815b0ac405681cb001e0a9405642b1953e3962152c291045a1ada148c62b12d50986342887284331a14695883e84172ff42a085b8815b036c20680ad09de315c35d86b71b7e0c0c2ff83f3091212442498da70946086419583cd05660af42e085f304c209f4105828388de3132105ce0f111622c442182d502f6) (q (ReplayFast.packedGroup 6 0xee146826e8057149409d854e802323ac43788d31072221c40e821512a6271c600400f8fd226745344005800a036c20680110dda13ac232898313460e7c1ce8d510d7e1b5436e800f0056149c312894b1c061f4c01b800d06062b2413389cf02fe3a6c06780831afa161c337833b0b7600540538493008200ec483889d10de093403d403b84c221741268068805706ec1df82950036354a007c00509d6268c1ce839f081a0e4400780468023001406d840d002200ac2938625001e00fc27784f1007600a472f8edb16f6082c2d9403f8c4a149c7018087129a0e8465485731976080c634403b8056003c002840d1296189429384ef09e229dc09084391d1e00c45ed400f800a10344a582ff135a08e4007800d129e28d2015c011000a036c206803f0056147c2c3866b00ae02541c28099010e0a5472f81a5007615dc01180b51a4d026627784f10349025620683790aa2369c1248113087200c411d4057881a001428f866b0b0e0e441208edd047200341c283790aa215345c88da7031602a421c858d01fa016a015c011000a036c04c80950132015c01f8011000a1034052809b00562c7c004800b0a5219ac58482a10475026e01f8057014a02645fe8011000a036c27784f11cbe02746988671005218c40494099800a0264643805717fa00fc002840d014a02840a78b1f0a52026c06a40a1807e015c052840d000a0e445fe84ef09e2397c04e8cf701410296337808b186617ca050cddb018d027625584ad19ea17cc04580c68133001402b8bfd007e19c4339842b03ca1cec67b8e5f1826031a04ac6dd0b16186c0498abe80af02541e18057168d025602b803f0ce207c2049c1e50d6e1ae42788335040602640bf4057800a015c36e8c570c361cec04a4057881a00141c88f2f007e004406d809d029e02841e18433086e17047078493014a015c154804b015a05d433788b11116392404985ff02e20032052c40d1e5e02740508433086e010424980db0786383c2e0803f04ee004400280a5054222c4034888a814b0aac76e805118250286002814f007e19c4052409d881a0014797803f002202741e18433086e01040508057017208b476b40b988f6124c06d8e0f0b8213c4277803f04ee001433786b30ca600a43338157058a0b2c5ae87f10eba091442140a1881a10cc23d8da7086e001406d80a10b1e0a8433a8deb0d6608e432940a18556092c1718353129d027627884ef000a19c404a8631129d025655b8028810b08ac2e682e303a20b1a01fc005081a00fc042851f0b0e2fbc1c2866b0856381c01d800d0232025c72f8576810b00fc0028085012a082433b8a9f039d0256206803f17fa0014042809d08560e4473b8b051cbe025204ec6790cf61b540e74095881a00141c88bfd085633dc4a78631065a003476b866d1665021e3178b0c810b1b745ba403f807e04240f8403f800a10341c8803f0a3e161c5f7866b1dba0de433b846f04722e446d380950d5e37dc29e84f102d200a201fc08709de13c454c8085010e028400284ef09e202742068391192a00fc76e89d91bb500fe0088b4509e213bc00280db081a034c11c80b9005200fc1a98631065a013c35c831918f9034e20680050722052c22d84f1098e036c4a7832d1b7a003435f86d50cda14a4072815702de034c5ef843881a717cc2e084931b4e078c16588b10d2e1fc43f987bd0f6622b4069889b11d2292440d40d3915220a453488428143103433c84330d66194c11c822b1bd502762c78c6f0cee1abc01481691afa02662bc85290895021e00280870113186c4bb4087802202140098099014210340028c95013a103400283910022036c04a80ad0daa02240434085992a004400280db081a11bc0428c6f165213c400a8c3b151d021e36a85f30032052c0438ddb055d021e0a786bd0c5e021c01440ad800a053c052c1e502190286002814f192a036c206858f0cee1b5436e819d02ca022400680a10a52026c25783e681131034004823901723ca40448959085a00fa050c00d0a5203dc1978087816e021a04cc085192a00142068c0318de026404ecedd13b2304a04cc40d086e010421984930786036c70785c1002237ac73383031c96026444e88eb1072240c47a881d10aa37043e08a688133222c597806990860b540344085992a004400280db081a11bc02b8c0318de0f0c21985c11c1e00542498085014a1af42ff80f11c92222c049ca0903c21ef409487db0fda1e0c7494085819e2a3a008c005081a058c00885270c4a252c0808a87001a0eec5a487d51a8a16f46d386d516423c32008c40d000a058c0088299052e0a3c042851f020207ec006408580220014206808517fa026404984ef09e2397c04e84ab1a6200a433880fa813b33d44a7863117b1024e5fe802b163e14a404989910cd61aec131866f0aed02665fe840d000a058c543852919ea12ac70b4085851e0a5c14c8005010a026433881e501f635bc056800481331034002816302960f0c21984371bd612ac5eb8235005a026427784f100520cc473f40998012036c20682951762009c4bb81bd044e17cc7384085851e0a64002832b0462021433881e50e76041a042c40d078610cc6f586531ccd0046206800502c6004400980850a3e161c53c8101001a19dc1c28b9101a60262042c40d000a00440428163013a) (ReplayFast.packedGroup 6 0x1a24459405f813a363202dc22b0dca336417386a313923a44066809e80ab12543d6404f858e0b040768c7680972ef418b8ea0808f218c188889080630b3403f402b88ca102c09886d50dce012c491899f0056011c02784b9095a1a7401886670a5214ac67a84371d3a3a7c4c1839f09fa0b6409f403188ca102c335805500be13f40798455073a0e2c21b80311bd50156232840b1346260c1ce8037071637aa027c0470096248c09886d508ca19ec14b86e70056004c4cf86e90212102c66e8a9517fa04ec027805506c60e7c1c5801b003a016c694803109fa008c112819b0ade19aa02ac40b08aa1144079810c809f062c027838b19ea2c02027c01b003a016c003814c808f012c49181310daa119433d82970dce00ac009899f0dd20424205808b0a3e0e1c1c28067152a01544c1845507ea011c0a081391d2d011e1c2851f08161c7c2a78ba5137217c409d804f008e13f40068ae900460892033cac70d32041202ace9d067e04e403d816500461c7c31c8df680571194025867b052e248c09886e90daa01540458385025200ac54a8119067d00ae60a8ac70d3a1a640a0802b0a9e1c7c006866700fa38541a980668117012c0988cdd158e1a6410f407f9756287a02ac04b124611944cf867b052e0152039c865107a201442d830b10b101562328107024204a2025c1310dce1ba436a810908ca102c2c9866f0b1e01fc14f804b00f22e5c056812907ea2ca41e18c3b09fa295c564818f04e5012e2be86e90daa1afc2058073158e337454a812900aa012c031801f07aa0e040068101011622ca080c2ff158a1a9a045c2230c061dac3b487c90ff607d426389a30726156c71340738daa1b9c37486bf08ca102c080845508a2018c0398077098e022c16988b28117006448f814b01160f0a0a5c019123e2d5427e83f11ad6052a080c01d0daa11945718c07020233741e18699029e058c0b0c1611165058e74c823f1a850586343868911b5055e11b820c829f0074603846507861b5409fcb5f027d052e15a8e99001904fe5b4888880ff163c098866f0dce1b540848465081601fc66e810707862b1c34e869904fa3a8c333813f130611545a08ae30b62385209fc07f19ba2b1c2c78465020e04c4337869d1d46199c09f828b0816004c6e2827d16521ba436a8109142e008c0be81990536385203fc58f026219bc2c981290242052c114807f158e1a74751407f88ca102c09886d50dd2164c337858f025201fc040814f08a208a43738a9500b2055c61a8ea3003d055e1ea83810116348c00684fd1a3e009c560414f980e0d8c4f1800d09720f540138d1f1a460cda0a5c58f0252164c090807f0296268c603801b0972016c54a414b881611942c98bfd0276163c0948121010204c433786e70dd21b540848b4109fa009c0a5843509721a641c58cf5122e2a1c70a414b80fe004c02d801b00320e2c67a8225001605340cc82690cd504ee5fa84ad17bd04a6232840b025104c6232840b173219e414185930b1e0a8414b8107024204a6607898282431194205810d0233009407989e31345043619f8083086a002425c838a821316543728b98820f102c21b8deb005a00244c18ebd08a904062378411054903f62e28d1081f71a942f1850a81f301e405140f78a6e192c68d81c1030204c2078c49711be23ac24a88c281cb0bdc45340db8dce1a8c35082e90a1503562c7867681a703cc068c4f9000a13fa063c3d7097d030e17886e90d4502ee35f8857113e207c462850101fe31b424a8def08c6242c71d89a70f3a268437284cd0ec61c243d7890916de01940e38b2c817308ac1288ce700b227ea05ac5210bb61b0405a83f70ad218ec5718ea6816b14842d885b306d62b8c73185890aa604443da8de7082e3802056c467122500462908c390aa6051409e8c1d036d00160088685000a023c43a40118022137c0028001011e358406888b08153162461540a786561aea052ce8d15dd024e31886b68023004435f8005012600040f280a5005213c40d980891c1d029635f8cd11b7a18c40fc8e0f0b16196a049c0110d7e001404980a50002079408340a589e22aaa049c0110d7e001400081e5012606cc66980288127004435f800500020294053858b1902186c04940a78d9a0042052c005011d00460028011013902867488ec4813b023c72c4011802200140008a8d0c4a023c55e40999d5a026204dc9a113961f0c21140978c12025a04cc8b9111a21145f2880c812f057c2ae403b845201d401d408781fe202a03dc52b02ca025a008c94f09d6001404c807b1d92004203dc0050002026c65086d50186149c31689ad09e213bc275817317b215d42c3866f074204046eb83bb1de2021c7538f4914f500460088099135a395a008c099000a000404e809b19421b5437080c30a4e18b44d684eb098e241c469889d110e21bc41c830504fe0854008807b072611043d4876f0e12096c12e8b8306920544031885501f215d4151866d181101ee04d80c3000a000465086d5120e027437085270c5a26b427884ef16f62d44063807b128e02ec53587e51d610276293858f035d026e00280010a4e18b427784eb040607fc6548d650b7102664568005011e2aea04ac4251171021e00d8019163a17f41dd8ea480d300c40064057865a1aa2023c51f0cd500fe7328c351b41)))) (q (q (ReplayFast.packedGroup 6 0x1240048007008e1b5400b840d00ea256467b8d8902a62e92029c049000e08ac17389c1005e0bb4653404f89ae08ac027805d051e09440298c2280bb028402e404f8012001c35f822b082201445268251194e0a3c338801d03be07440428435009e02cc2498339004e0ef42da86d70d0e206443584610f59014e029805d8d12235a029c22b0d12204446c8a2d10c60a3c13581d7049e09441f0837e8093011c37286d50dce00ec11582e70092348c029808f00ee2fac04a824f04a20174064801b159e0b1c52d85a50b4206d42d383e1001a038c19483c5150e10541b684f71cdd038e04786bf0cd6105402a80d7918e1a2446a405589ae384445380a110e223144708055103d0286050868910c50286516868910210256023807717d6014c04780491a4616ec37286d50dd21b9c35f803b04560b9c11e827705420a3c337809504aa3b1402080c90036030400c8acf058e0d4c52d81050b4206d40ba83030cd615d40068415116628240508817119a21a451688e48143135c05080b98d5a1a2430288dc814338443fd87fd0f7a1e5c39b87a30fbe3c742cf88a7114229045b0860501ed025611582e703be0f840a48ced058e013c071800b022a03b400d8acf067216e401383bc80ef01dc0248d230be2176c1738053008e00ec064811f00161494790813d0cde260203bc2e70456037c0248d230bb6014c04780470dca1b5437486e70d7e0944642828f0cde04f42a1800d0cd610541b684d7021201660f48e29116607d40e488af0ff61f1c70940538092348c02382e700a626e42f7805901723214338854b0875014e03b80491a46025405080d7008e2fac69186e50daa04042fb83d519ba0f0c21981370cca103c0a7866f13c22e040294101923e178402c8d1881af08ac17381fd022e2bc46538059123d028602386e50dd21d4c01d822b05ce19c4336824f0172004c08883e10bc206e40fe819e812b011c03b80491a461b9436a86e90dce1afc01d822b05ce33b4163830301da025412880b9199617841e583d5081a122466e83c3098e2cf427f866d067236cc1fa8b31001a308c59981511166180c0ae87fb0f8e22ac45484990ab9025611582c701da19c404a840f081a332c65a843a812b10cc21a83d5121901de0248d23008e08ac173801d003207542f880b901c619c420683c319ea19aa024c0470daa1b9c01d822b05ce1a6403a8daf00922b1c13e81ad03a206a4127825502020034147866f085215543358beb0a52014e0e988b28093028408881d1001a014c06b804904a2148c3378cff0a99014e006805d003e094465383d30cde2ac2023c2e70d4a014c023800500eb12b400b405385ce1a8c35283d7029608ac0038049159a007c5e0802f192d012600c80d7194d011e17386a30d4a0f5c0a5822b1b5e0754563801f0142035c0888ca6807708ac17382a3186e093c128808f00a6012407181d1003e00ec35183d70d4900ee11582e705460944024824f186e023c02980e3022200340e8801f0d7e1b9c37486d5007601d403b84d7029a008c0dc891f076614b42d885ff012a1ab43448046812b08ac17382a304a2014c61b808f0092038c127811103a21ba436a803b029a008c0dc891f1a46124c3738077008202543fd879704560b9c151825100a630dc047804901c6093c08881d10dd21b5401d814d004606e448f8d23092601dc03a804102cd053611580bd06a60ce452d407784560a8c128804900a630dc047846b001a08ac20a866b16b214b403b80bd023d038e11582e7029901d636a88b280771b54459822b05ce0a8c1288053049e30dc047804901c6074400f8111001a1b9c36a86e902c6135c35f816500ea0f8412f81b90a5a247c72a83b30b6217fc01d8a5b06061ab201dccab007602f2071c22b05ce33b41638329017901d611582e7054609440248053186e023c12780e301be04f40a289b9001a348c2918383079215342c38ceb00ea02f452d8c73060631742d841658dce0594453409591921fec3cb8b85012905963fd879705460b9c61b808f0dce1ba4115824f04a2058c020816502cf1a2445b88c708ba10920b2c2e7054630dc04788a505460b9c61b84951141058e16d80e7032e00520a7c22b05ce093c12889d907c201640a6c2df19d904de11582e7054204dc75182510172014402c85e1178202f401180ed037233b20a5c22b05ce1a8c3528993137217c40668e91027a047a056c8751146202c45080ad10b9029627180a48283176c2908be68277247c35340fb892a269a06dc0fb01b504e63a587c50306190c2ae40fb928203ea098ca910ac1048635f8031000a046636a810d914a024e34188b0801f003c2358031000a336c54e400f932a22a400789cd115d003e20f800f116633c443a801700f900c645988431116107c280880b13e2005c452849509963122007c88b108600c466d88ad1be6003c43a85ff0d72257419689d5005100c642188290b1e0014452849501aa248c4ea8277052e202c42e804501fe312401884c71b3e21d40498e4281cf0a8c1148a57171e039c0d141098a3e2dec6c98576820b199c67285cd121a0b1c1a985a51bd104061e982551d2210c425f40ad88be197a04fc297163502763c580d90a5a154c1e9836514da007a045c6831121021e00c84c280ff021c284407d8d12229203dc8a500cf) (q (ReplayFast.packedGroup 6 0x58209ac87b1586220a00fc6e50d421a8c06c8675026a007c0ec86630a2a06fa09ac6e50cee036400e8657096a12e41e7834f069600c44d782fa82571b942c885e5025619dc35086a301b207641a7801f07a60f3c5568191069504ae2f286e50b22198c33a86a10a2a195c0df411f8dc23472063c6a5018e1a8a07bcafb01fd027607b809c8153147c1508143015206840ed814318a1045e3508b870d4504560a585db05f2264c4c380d9002103b627280ec822310741ad410b87f20342084c97f08ad041637489b4813b14842ed89930d42036400f81dd013a2fca080c5210b6e32b43da893f00622f5207fc5270b0e1b0438f85db002e24fc2a686a71cc600c437f40f78bc21a844b883d3028103b6273802881cb14842a6854f195a1ed4071c87907e616ca070c5810e3206146204027804a009a06fc27b01af27ac3b28950819319942d983f30b6d02e63328415082602ce2d985b907960ef2050c32718f5025e49f86e509723362048c69110e901c611c8d0a80c71b54028c08f00f500c604788a5011e00c425e804f8daa019a018c08f097a005c027805100621654031813480df223c420885b187e2022031c08f097a2aa402840318bd600c402cc8b70d122312018c5eb189e229c01888910d12227a018c07100610146453808f097a018c62788a100b2014402780170926024404a806f10da1b4c42d406f84be01ba04ac843010a202a048c6c9006101be55980a680c7229c031858f01aa19d4154847280c722ac764808f00b22284028804f097a005c24988af114a222c42e8843114608c414b829d0cee22a42be806f0f621e8c64880630d120244137406f8da61e5462482310abe299c03787930f321fdc3cf8955192235fc0318b5704de0c4c048c32b116501be3698a6707fa157c1ff8bc3179a108c1bd812b00de35fc3de809080df1bec0ad872f0f9601bc3938c9081231f743698d7f0b8e0b440e687b90c9607b43cf8a93192101664508051009e023c25e8017092601640488c4f1d92210c62788a7055222ac45788a51116228c34482790da622cc3ca88cf0cee22a42be807f0ece1ebc6388a67012a142203fc9a100ca01fc212409587fe0ff45e186d30ef21f143ed8077012e0d045ab85c714a102464508051009e023c25e80170926229c4058843115e143c042cc49111501fe2dd8a65013501de3b387a11d06298a032c7bb1342198202cc58f01aa19d4154805908e5017642588c9102626a43858c8280b3023c25e88a1009e005c02a86c9001e229a029c9d500a501564ea896b00a71aec6de8aae80a32284263804f011e12f400b849300a61adc05386bb040e0c0c197802912ce18ac02888a7114a1324451405180a2313c02a879d13421ca438487af10860164032805d114d0196408868d1031017602e817b161603fc36980e110ba0d2458a850d00ca070c048405d91221a3444c405991ba1a3448040559086229c5cf880a80a722cc04788a50996229a028c45b189a0392027c08f114a023c25e86e915ce0f5c17083550642019a026c1b51ddd01260ce802303e5011e01481751c8901066f3857b139e03d4552403f8d161a4444f8005112100f601484e51a7d00ee190835c806711a4085402f8d222292016c1ab0d720fe435d401785ce08ac0238049000e00240178017082201441288ca70ce200741c58436804f009c19c4017805e014c0238beb0082155c00b8049000e1b5437486e70d7e00ec11582e7007e0324019802d06a6013c335803d009a0ce401282d90f2237fa026c2e70076011c35f86e70daa1b940248017008200bc5f58053060600fc019802d000e0324027804d123e348c249822b0aae00f421e828f131e3ce41278151031a267c22d8a0d11662e6c05c87ff0f6601fc4748a4111c500f6115855701ae0154147898f1e72093c0c68473133d00be00b8049000e011c373822b05ce0214017804f17aa176c290866b001200cc128866f141e1532017c01700ba011c37386d50082155c26b82e70456037c02486e50dd21afc017803d04a20a3c4f3805880bb0b9c1158085002e012400380470dce105c33589e7009e00d401782510ce21832027c22b05ce0b1c08f801900ed010600b8049008e1b54115804f082e19ac020851f11fe1a2446c4041809e08ac02484170cd6005c00380470daa1b9c35f803b05ce2fac02e803f0082032402682c700ee047c48f85271a46205c47f88bd11ca236424980ff08c6132c6234077803a075425f8d22807f005c0248007008e1b9c11582e7194e007400c84bf007d01760298049082e005c02386d50dd21b9c11582e700a22934232802b159227141f08339058e009c01a8cf8809f005c02386d501ae011c37386d5002e135c02486e9007608ac173804f00ee021402e868911210216024804704560b9c2088051149a09440a28671158e10d202ec2e7045600ec024804f000e01741278251028a032401989e7023d0176173822b0076011c37386e90daa012400b84d7009e01dc147805c80ef1afc47688e1113e207c47f84610a3e01dc53588c50066125412887ad051e21c2027c0470dce1b5400b84d700921ba435f803b04560b9c5f58053009e23b4470881f01fe118403b88c5092a1eb428488710f620a3c3cb88b480ef118435f841100a20944147867110e210d424987ac802f) (ReplayFast.packedGroup 6 0x11ac2058417053203e2007c00f1166104c03e400f8816104c20a89150cca004400780130056006c23484e3014a1adc01b899107ee00ca01bc4e31b32356c0d58ec28067115c13286788037004400d803300321b32019c4130cca24542058011002600ac019896b1a822a72019c40b0022104c0098303006622dc3488876806721d401f86911022235c5df88488037104c2058665122a0044009802b0826006c6a088b112d62c8a015c6bf0daa1b7c35880f100561fc442188b11646006c0da85b30b761e0c045402b8dbe1b54421879701e200ac34188a710222e7c45b402b903a23ac5cf88c28027104c00984f30d76377436a801a8027104c00981190d75009634188a48027004c00889150cd2199422384f50052009435c86750cf22d4c0ca82aa804b138c2058011082613d426386bf0daa1abc07880251686207442a88eb010a230a012c915036202e2009c417082a004c27a84f3089a05b2009c4130cd21aec35e86d50026326445889311685004e35d800f08261b5435e80130c56006e5a188b08027105433483a3164a020468b8456801f003c02986d508260432007c915001e1ac40098991073e2202009c00f0d62004c20986d50d66105c4588b2312d60cbc1cf808308ad004e332866d089215ca007c01113aa264400982ab0cf2111c0088013055619e42348cdb0d6e02242ff88a70026102c15586770b0e140400d88af11161b4c007401b91823a146f24013922a163c697897a80230044370840b082624543348665114e004c22384f509e62a140148277060e0c8c35c8b530246229434688bf103203ec42840138dc21aec1928323005235040bc841302690046370841713da305c23484e30dc62d8c08440018026006429085db004a161c00880010056027436a86e90cda1b9c01b8033122a105420b80491cc62f4c3da80c90b660ef431d801b0792008c10380bd085e0eda024c415122a176c0a08ce91a6a283c5628bd4806f176c2908ae3028230342d8403388a211540798b4109fa0fc42d8402b802200942908019002e045436a866f0cda02d4790891513ce29d42288455045e3332008c0250b0e176c00c8465081628444f386d5005633740838b29002e0042015c5870a420e140948037001a08cc08e80830b6e16cc0118cc2804b176c00980330e3e00940158465081619ec4f38249022601a449e8bf501c900ae29085db0a9a1c7c3608e63002e1bfa012c5210bb6153438f838507060d9436080170201004e2c98013004a00ac00086c1026900b619e89b3108100960158013000204142c98923006600c46dd86d5005a009402c402d8b2600cc4534025802e0482009c02b0a3e004c038802516fe0032012c0130076005c0158593006600c428f89230032002c20a839d16662a1c1ee802d004900ee36a8054805b147c07f85db070628541d483d8804b00b431c80250efd004e28f81050b26248c019802b087a0064024857716f60f74488897b02a2245400986c10152222c016845108b22a8c00689811bfe00dc091818b1ace2b6c06a86c9009600ec4e582d700b627c4140807e8093164c01988a7003200ac2c980331246147c1ce89810246050c039839f0fc2004c0248277052e1b0404880190056164c01989230a3e0e744c08123028601cc1cf87e10026012413b829700fe1b247af800511161b4c46e80fb1035024643a801900fe04f4025868b07c901fe44688451d0a21dc1668dc7013101ce015851f0b260e744c08b7f001a00cc2b8818b01aa03dc36a80711c29016e4fe83e5111100ee3b3877900e60cf462a88e1017623b2016cab31b65007e2938ca10c4a2a2407a80d1005a2d2c1fa8880803300640a680971141006606b801f0b2a016c01d813f0dca04bc03f80290c421ae420f8c530032259c1f880c480ff007c2ca805b027e1b940a4832513da193c32a8c93018603a4056835904ee0a9c452814b1015016e06b813f114a0384048801f0bd6228c09f88a50b2a04ac37284b700b6229c264807f014e0a64118832b04de03cc6e840e1803e04ac454813f114a222c2ca882910160a1c0a684b700b604da06bc13f00f5006600e8019097e0bca062c1350baa361a056c12b115101fe372812b003e16542c5807f0bd622a442188291116217445588b3025a09ec0ac831118aa035c3b385bb139628dc351407f827e01fc04b814480ff2284372814d19b2124c00f84b71d920ab409f80ad011a162c2ca857d025618f434988a9108620a4445885d1156229c13d8159018a0df403f875f0ec2255438287c90e0e27ac108855d0b36368c2e7407f86fa04b45d78b6f048e01fc021874b01c1053609f8145805e21d209fc01f0b161b941ab8000815b007c2ca82ab0dca19e409f8473096e02b4445413f8dca11b404b813f005a05140a486150269025e37280971431052e4148137908604b407d88a6803f007c372813719b2052c1b0407380e621c20a5c6e5026e336400f85d5027b001409a4137803e17b42ea812b0dca17ec563813d0ca204dc2f586b90d6e052433b834d03f20344110803119de00b20a4c6b901ea1ada0a2c02901a2188c4bb413d8dca04dc0a2801f0bda04ac2ea85fb0f16272432d862300521fbc372813d0d760cbc09a413d81ea04f409a414587d6259a09ec0cd196e0b0c08e81b8826f007c2ea85ed0fde))) (q (q (ReplayFast.packedGroup 6 0x2403c849300620334007866b00360b1c48a83030b4222bc028811f151a25ac00f84c707b600540088dcb112e0e3c06f801d105d0046001800900f200c434985db0032005c0038941123e002c2498001019a023c007801b0cd6245416385a100a2047c00f801512d60f6c54684c7060622bc06085bb10ba22ac45388a9002200744228841108e2084126845d00d6056459a401d81be20ac416882708ba09e40328076802300444228841108e2084126845d02b208542d6895100ee2cd4304876b0f762684690806d013a1c145b0837b0249004606f882b105a209c29a845d04f21eec03b400f8006003c48f800900f203344a085a1058a0a44028400f923e002400180071282002c047807b0d722a3415c805912d5003600180508017199c00640098006018a003c003011e0004005852f036a00244a0891f15be013406680ab00f2043c36a8007004d0026001808f114a06d4038804f0d41000e00188a50012024c36a807c8013000c03d4007926231da001c0051166103417f8053061100060008003000a22cc010805b095a0c22001c8a5012601ec19580030206000436a807d0021000e03d832b000208c4016803900061b54019800f158e01f41fc802305d2015c0144003800200e4664802d00f60cac04080090462007401d80d9006a30643a78007059207f40bb894b000500ee19582311842275c066800704ea07f40bb894b037100e60168001046201fc086403581b20c02016c07b021a0cac00480010daa00cc00780a300fa0264317810b01a62b4456c401591620064045808911de160c418400180be0004010400f8daa029a000c001002a023c019807a8003023c0008035005a003c349805500320284118803b02ee005413a813300ea0a642d584730cd601a401c8e5d1af500ee1938040806b10745f1400f801e00b6031808f114a0054650806680372be40634015811e22941958066801f006400780a10b2d003e000869300aa005c050808f0462044401b807313ce14842ed866f0b0e31e4138803906e20d9c0a040018d26015400d802d002a0004007803b0021003e00d869300aa00b400a80170142023c4598097007a003c543835b0a460a24043860d0ce236ec24988a1114a229c2658094801b14b42d2800d058d00b600b8019014208c40078021129600b42cb8034805b005c0078a8701421a4c02a801b005a023c118894b008e0bfc29680a50ce20a24351811705d625c40308b2705660adc13a8c890b6900d600b800f150e1a4c02a8019011e08c401a80a90d321e2c04180c70b4a30ba054c017001e08c40108079129619c40234035950e0064050808f046219dc34d80a9006a02945678007058e0d4c6f440a98462252c01040a585fe14b404340a180be1a4c02a80310142028c0284047802e003c54382ff0a5a0a2475f804681471b5403c801081430a5c047816b1a5a01ea02fc05f116100f611880170a3e161c3358193001e044401e401b8dd2006a04bc69300aa1afc00d82568023006436a801080ff12ec04b402381de008a03ac2c105920bac0034041846208041028041058201fc13a405380fa12b4029893d00e9014e25680530d36086a04fc15f061a096a042c62d1565017e4508025804a1a4c20f805e8103047c3708293014e02144df83f91a8d01564588055013d006e00d82e10101015602a8020813f002459d4027804e02ca04ec27f0f961f3439387510e1217a204cc63117322acc2b489a28047008c197800280ff032c0034053881a12b409d80b1186201fc029409789722b1c256893f017e055a041c6a3159e031a040c293137e0c6c0408d68802b11ac04f8015010600b201bca11006d024644b801911f5021e3f3828919d5007600e80868117022c2c28a9a811720dc2c088fa80a7103402940379436164c01b408991e6006447a407199d20f240384025800a0092042c2311b6d020e205846f172e295c07480ce81032bf4003407f877624f203ec0790dd62e7203ccf090d4101c6005852f00e101d64a38e4f091e32bc02940738a421c7c2ed87b50a9a038c2db405d80ba22e2038c5b30b6e0fcc1de40698daa19d202dc23109b210345438be31cf6393c020848f187a00a45c48a7c80b30fc42dc40558dce036a029c05306a6122c4ab848e80a702dc4ad404b8d6e1ae41968ab2806f045404e4009801221d4002802e801300dc0104007801203ac00340099d7603ac004402d88d600b2019c6d50d7100b601680328023001400840498afe04e201eccc90079011e3f38926808308c4050403f8c4a1db2006c0af001900e601c800c8013002405e4007800e02f201ec14706ce2e4201bc6df006e0cbc196803c806f1b7c35d86b90c5a03b201ac66704e2046c675403380f20a6400a8a3301ce028a00fc5270c4a32846b08a89003e0524196804701a20fc44be402d853201e4016866913ea2452016c29908d62e54489839f005a03d40198667030d00b6319802c806711ac489839f172a03d40c3897f046608d4020402d9bce113c568402b805a201441e828510b5008654e80051b35006e0028075011e084c352846f127e00840fb4013842a05642c18279025a25cc0c185ff0e921ae4490830312a10046118832b014e1ae41fc8c1f0c6e36741008c2105920bac01a80bc801f003c48a8669053200440f380148023) (ReplayFast.packedGroup 3 0x2e00c85570d26229401b801500f622bc42e800b112a232c47188311c8209e422e815917761e9c0218303061e0c345278131072e246c04e815480172174005808d001e223c449882708ba056413d878117762cd436c85c701361ebc06e400f84f2004c417882d08ba1b645dd809b0ece1de43d087db013e31c426a8721178603f4528400b90ba3844015805d177601bc022801310010026001808f000e2b9c00b80190002217435f8e850d923d7c01b80790d4600c4165801f012222bc1c78127111e224c413845d02b209ec0968bbb01360122003c007002e00643498003011e000442e85bb1282247c2ed80c10016)) (q (ReplayFast.packedGroup 2 0x21435d40018006023c45280010926013c03c400180060004018806300f100060038003011e000400686d511562e2c01f40018012003c001808f000e2b9c00b8001108601ec36a86a3022e0b2c1e0800a801f000c04784c709ae2a3436a82910d75002e00c88af10ba01ec36a80370016223445d80131055) (ReplayFast.packedGroup 1 0x110ea00bc00288b31cda0006010800100aa009400188a080030004001805e8003000c04788a50002019c36a804b0522))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1805103 : (runProg 6 (evenMask 217) (s1805103,get4 s1805103 0) p1805103).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  intro h36 h60 h61 h100 h122 h123 h125
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u61 (R u57 Z2915 57) 61)
  have u59 := (R u61 (R u57 Z2919 57) 61)
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u124 := (R (R (R Z4110 u36 36) u60 60) u100 100)
  have good : Claims4 f s1805103 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4015,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1152 71),(R (R Z2034 u8 8) u36 36),Z2807⟩,⟨⟨Z519,Z4084,Z519,Z519⟩,Z1381,Z2311,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨(R Z760 u8 8),Z4158,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1533,Z2435,Z3328⟩,⟨Z952,Z1724,Z2651,Z3625⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4032,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1210 u72 72),Z2135,Z2840⟩,⟨⟨Z576,(R (R Z4102 u36 36) u100 100),Z576,Z576⟩,(R u124 Z1416 124),Z2343,(R (R Z3205 u122 122) u125 125)⟩,⟨Z840,Z1564,(R u121 Z2519 121),Z3382⟩,⟨Z1003,(R (R Z1794 u67 67) u100 100),Z2730,Z3718⟩⟩,⟨⟨⟨Z421,Z4050,Z421,Z421⟩,(R Z1290 u25 25),(R (R Z2191 u41 41) u59 59),Z2863⟩,⟨⟨Z633,Z4119,Z633,Z633⟩,(R Z1476 u125 125),Z2378,Z3266⟩,⟨Z884,Z1590,Z2573,Z3491⟩,⟨(R u6 Z1069 6),Z1905,Z2758,Z3783⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4067,(R Z473 u66 66),(R Z473 u66 66)⟩,Z1349,Z2230,Z2910⟩,⟨⟨(R u7 Z704 7),Z4139,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1511,Z2412,(R u124 Z3297 124)⟩,⟨(R Z919 u3 3),(R (R Z1661 u41 41) u49 49),(R Z2619 u59 59),Z3569⟩,⟨(R u70 Z1103 70),(R u7 Z1973 7),Z2787,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4019,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1158,(R (R Z2063 u72 72) u100 100),Z2813⟩,⟨⟨(R Z525 u67 67),Z4089,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1402,(R Z2323 u125 125),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨(R Z791 u72 72),Z4164,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1537,Z2458,Z3339⟩,⟨Z977,(R (R Z1741 u66 66) u100 100),Z2677,Z3641⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R Z4036 u36 36) u100 100),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u121 Z1246 121),Z2150,Z2845⟩,⟨⟨(R Z604 u5 5),(R (R Z4106 u36 36) u100 100),(R Z604 u5 5),(R Z604 u5 5)⟩,(R u124 Z1421 124),Z2359,(R Z3210 u122 122)⟩,⟨Z856,Z1572,(R u121 Z2528 121),Z3388⟩,⟨Z1035,(R Z1874 u5 5),Z2738,Z3724⟩⟩,⟨⟨⟨Z450,Z4054,Z450,Z450⟩,Z1297,Z2198,Z2880⟩,⟨⟨(R u70 Z664 70),Z4124,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1480 u125 125),Z2383,Z3273⟩,⟨(R Z894 u66 66),Z1612,Z2583,Z3508⟩,⟨(R u6 Z1076 6),(R u70 Z1940 70),Z2767,Z3789⟩⟩,⟨⟨⟨Z484,Z4071,Z484,Z484⟩,Z1362,(R u124 Z2255 124),(R u121 Z2944 121)⟩,⟨⟨(R u71 Z721 71),Z4143,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1516,Z2419,(R u124 Z3303 124)⟩,⟨Z931,(R u65 Z1676 65),Z2626,Z3575⟩,⟨(R u7 Z1120 7),(R u71 Z1988 71),Z2792,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z4023,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,Z1174,(R u121 Z2100 121),Z2830⟩,⟨⟨Z550,Z4093,Z550,Z550⟩,Z1407,(R Z2328 u125 125),(R u61 (R u57 Z3124 57) 61)⟩,⟨(R u65 Z824 65),Z1541,Z2465,Z3353⟩,⟨Z988,(R (R Z1745 u66 66) u100 100),(R u124 Z2684 124),Z3696⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4041,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1255 121),Z2161,Z2850⟩,⟨⟨Z616,(R (R Z4111 u36 36) u100 100),Z616,Z616⟩,Z1456,Z2363,Z3246⟩,⟨(R Z866 u2 2),Z1578,Z2537,Z3427⟩,⟨Z1043,Z1883,(R Z2747 u125 125),Z3760⟩⟩,⟨⟨⟨Z457,Z4058,Z457,Z457⟩,(R Z1318 u122 122),(R Z2217 u123 123),Z2889⟩,⟨⟨(R u70 Z673 70),Z4128,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1492,Z2388,Z3280⟩,⟨Z898,Z1625,(R Z2591 u122 122),Z3515⟩,⟨(R u70 Z1089 70),(R u70 Z1947 70),Z2778,Z3816⟩⟩,⟨⟨⟨Z503,Z4076,Z503,Z503⟩,(R Z1372 u123 123),(R u124 Z2268 124),(R u124 Z3097 124)⟩,⟨⟨(R u71 Z729 71),Z4148,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1520,Z2424,(R u124 Z3309 124)⟩,⟨Z939,(R u65 Z1684 65),Z2639,Z3598⟩,⟨(R u7 Z1129 7),(R u71 Z1999 71),Z2797,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4027,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1191,(R u121 Z2107 121),Z2836⟩,⟨⟨Z568,Z4097,Z568,Z568⟩,(R u124 Z1411 124),Z2335,Z3198⟩,⟨(R u65 Z832 65),Z1558,Z2483,Z3375⟩,⟨Z998,Z1783,Z2700,Z3712⟩⟩,⟨⟨⟨(R u65 Z409 65),Z4046,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1261 121),(R Z2168 u122 122),Z2856⟩,⟨⟨Z625,Z4115,Z625,Z625⟩,Z1465,Z2372,(R (R Z3259 u123 123) u125 125)⟩,⟨Z875,Z1585,(R (R Z2565 u49 49) u58 58),Z3437⟩,⟨(R Z1053 u69 69),Z1892,(R Z2752 u125 125),Z3775⟩⟩,⟨⟨⟨Z466,Z4063,Z466,Z466⟩,Z1322,(R Z2222 u123 123),Z2906⟩,⟨⟨(R u70 Z679 70),Z4134,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1505,Z2401,Z3293⟩,⟨Z907,Z1638,Z2604,Z3563⟩,⟨(R u70 Z1097 70),Z1952,Z2783,Z3826⟩⟩,⟨⟨⟨Z510,Z4080,Z510,Z510⟩,Z1376,Z2304,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨⟨Z739,Z4153,Z739,Z739⟩,Z1526,Z2430,Z3319⟩,⟨(R Z948 u67 67),Z1698,(R Z2645 u123 123),Z3615⟩,⟨(R u71 Z1144 71),(R u71 Z2004 71),Z2803,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4016,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1153 71),(R (R Z2059 u72 72) u100 100),Z2808⟩,⟨⟨(R Z521 u67 67),Z4085,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1386,Z2313,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨(R Z786 u72 72),Z4160,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1534,Z2437,Z3333⟩,⟨Z973,Z1725,Z2654,Z3629⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4033,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1212 u72 72),(R (R Z2138 u41 41) u58 58),Z2841⟩,⟨⟨Z577,(R (R Z4103 u36 36) u100 100),Z577,Z577⟩,(R u124 Z1417 124),Z2356,(R (R Z3206 u122 122) u125 125)⟩,⟨Z845,Z1569,(R u121 Z2522 121),Z3384⟩,⟨(R Z1025 u5 5),(R (R Z1795 u67 67) u100 100),Z2732,Z3719⟩⟩,⟨⟨⟨Z431,(R (R Z4051 u36 36) u100 100),Z431,Z431⟩,(R (R Z1291 u25 25) u58 58),(R (R Z2193 u41 41) u59 59),Z2868⟩,⟨⟨(R u6 Z644 6),Z4121,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1477 u125 125),Z2379,Z3267⟩,⟨Z886,Z1609,Z2574,Z3496⟩,⟨(R u6 Z1071 6),(R u6 Z1912 6),Z2764,Z3784⟩⟩,⟨⟨⟨Z474,Z4068,Z474,Z474⟩,Z1350,Z2236,Z2911⟩,⟨⟨(R u7 Z706 7),Z4140,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1512,Z2414,Z3300⟩,⟨Z926,(R u65 Z1670 65),(R (R Z2620 u49 49) u59 59),Z3570⟩,⟨Z1105,(R u7 Z1976 7),Z2788,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4020 u36 36) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1163,(R u121 Z2093 121),Z2817⟩,⟨⟨(R Z526 u67 67),(R (R Z4090 u36 36) u100 100),(R Z526 u67 67),(R Z526 u67 67)⟩,Z1403,(R Z2325 u125 125),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨(R u1 Z795 1),Z4167,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1538,Z2460,Z3341⟩,⟨Z979,(R (R Z1742 u66 66) u100 100),(R u124 Z2678 124),Z3661⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z4037,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u121 Z1249 121),Z2154,Z2846⟩,⟨⟨Z609,(R (R Z4107 u36 36) u100 100),Z609,Z609⟩,Z1422,Z2360,Z3211⟩,⟨Z858,Z1573,(R u121 Z2529 121),Z3390⟩,⟨Z1037,(R Z1876 u5 5),Z2739,Z3756⟩⟩,⟨⟨⟨Z451,Z4055,Z451,Z451⟩,Z1298,Z2201,Z2881⟩,⟨⟨(R u70 Z667 70),Z4125,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1481,Z2385,Z3274⟩,⟨(R Z895 u66 66),Z1613,Z2586,Z3509⟩,⟨(R u6 Z1077 6),(R u70 Z1941 70),Z2768,Z3791⟩⟩,⟨⟨⟨Z490,Z4072,Z490,Z490⟩,Z1365,(R u124 Z2259 124),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z723 71),Z4145,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1517,Z2420,Z3304⟩,⟨Z933,(R u65 Z1679 65),Z2627,Z3577⟩,⟨(R u7 Z1122 7),(R u71 Z1993 71),Z2793,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z4024,(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,Z1178,(R u121 Z2102 121),Z2833⟩,⟨⟨Z553,Z4094,Z553,Z553⟩,(R u124 Z1408 124),Z2329,Z3158⟩,⟨(R u65 Z826 65),Z1543,Z2470,Z3359⟩,⟨Z990,Z1746,(R u124 Z2688 124),Z3707⟩⟩,⟨⟨⟨(R u65 Z403 65),Z4042,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1257 121),(R Z2164 u122 122),Z2853⟩,⟨⟨Z618,(R (R Z4112 u36 36) u100 100),Z618,Z618⟩,Z1457,Z2365,Z3247⟩,⟨(R Z868 u2 2),Z1579,Z2541,Z3432⟩,⟨Z1045,Z1884,(R Z2748 u125 125),Z3762⟩⟩,⟨⟨⟨Z459,Z4059,Z459,Z459⟩,(R Z1319 u122 122),(R Z2219 u123 123),Z2890⟩,⟨⟨(R u70 Z674 70),Z4130,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1493,Z2389,Z3284⟩,⟨Z899,Z1635,(R Z2592 u122 122),Z3519⟩,⟨(R u70 Z1091 70),(R u70 Z1949 70),Z2780,Z3817⟩⟩,⟨⟨⟨Z504,Z4077,Z504,Z504⟩,(R Z1373 u123 123),(R Z2271 u100 100),(R u124 Z3098 124)⟩,⟨⟨(R u71 Z730 71),Z4149,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1522,Z2425,Z3314⟩,⟨Z942,(R u65 Z1685 65),(R Z2641 u123 123),Z3610⟩,⟨(R u7 Z1130 7),(R u71 Z2000 71),Z2800,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4028,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1194,(R u121 Z2109 121),Z2837⟩,⟨⟨Z569,Z4098,Z569,Z569⟩,Z1412,Z2340,Z3199⟩,⟨(R u65 Z834 65),Z1561,Z2485,Z3376⟩,⟨Z1000,Z1784,(R u61 Z2702 61),Z3713⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4047,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1263,(R Z2169 u122 122),Z2857⟩,⟨⟨(R Z627 u69 69),Z4116,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1466,Z2374,(R (R Z3260 u123 123) u125 125)⟩,⟨Z878,Z1586,Z2568,Z3439⟩,⟨(R Z1054 u69 69),Z1895,Z2753,Z3776⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4064,(R Z468 u66 66),(R Z468 u66 66)⟩,(R (R Z1344 u25 25) u59 59),Z2223,Z2907⟩,⟨⟨Z686,Z4135,Z686,Z686⟩,Z1508,Z2409,Z3294⟩,⟨Z911,Z1639,(R (R Z2615 u49 49) u59 59),Z3564⟩,⟨(R u70 Z1099 70),Z1958,Z2784,Z3827⟩⟩,⟨⟨⟨Z512,Z4081,Z512,Z512⟩,Z1377,Z2306,(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨⟨Z749,Z4154,Z749,Z749⟩,Z1528,Z2431,Z3320⟩,⟨(R Z949 u67 67),Z1701,(R Z2646 u123 123),Z3616⟩,⟨(R u71 Z1146 71),Z2005,Z2804,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4017,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1155 71),(R (R Z2060 u72 72) u100 100),Z2811⟩,⟨⟨(R Z522 u67 67),Z4086,(R Z522 u67 67),(R Z522 u67 67)⟩,Z1387,Z2315,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨(R Z787 u72 72),Z4161,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1535,Z2444,Z3335⟩,⟨Z975,Z1727,Z2660,Z3632⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4034,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1213 u72 72),(R (R Z2140 u41 41) u58 58),Z2843⟩,⟨⟨Z578,(R (R Z4104 u36 36) u100 100),Z578,Z578⟩,(R u124 Z1419 124),Z2357,(R (R Z3207 u122 122) u125 125)⟩,⟨Z849,Z1570,(R u121 Z2523 121),Z3385⟩,⟨Z1032,(R (R Z1796 u67 67) u100 100),Z2733,Z3721⟩⟩,⟨⟨⟨Z437,Z4052,Z437,Z437⟩,(R (R Z1292 u25 25) u58 58),(R (R Z2194 u41 41) u59 59),Z2871⟩,⟨⟨(R u6 Z650 6),Z4122,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1478 u125 125),Z2381,Z3268⟩,⟨Z889,Z1610,Z2579,Z3498⟩,⟨(R u6 Z1073 6),(R u6 Z1924 6),Z2765,Z3786⟩⟩,⟨⟨⟨Z478,Z4069,Z478,Z478⟩,Z1354,(R u124 Z2252 124),(R u121 Z2942 121)⟩,⟨⟨(R u71 Z714 71),Z4141,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1513,Z2416,(R u124 Z3301 124)⟩,⟨Z928,(R u65 Z1673 65),Z2621,Z3572⟩,⟨Z1110,(R u7 Z1977 7),Z2790,Z3854⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4021,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1170,(R u121 Z2096 121),Z2819⟩,⟨⟨Z527,Z4091,Z527,Z527⟩,Z1404,(R Z2326 u125 125),(R u61 (R u57 Z3122 57) 61)⟩,⟨(R u1 Z804 1),Z1539,Z2461,Z3351⟩,⟨Z981,(R (R Z1743 u66 66) u100 100),Z2680,Z3663⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4038,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1251 121),Z2156,Z2847⟩,⟨⟨Z610,(R (R Z4108 u36 36) u100 100),Z610,Z610⟩,Z1428,Z2361,(R Z3236 u59 59)⟩,⟨Z860,Z1575,(R u121 Z2531 121),Z3405⟩,⟨Z1039,Z1879,Z2742,Z3758⟩⟩,⟨⟨⟨Z453,Z4056,Z453,Z453⟩,Z1312,Z2209,Z2884⟩,⟨⟨(R u70 Z668 70),Z4126,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1482,Z2386,Z3278⟩,⟨(R Z896 u66 66),Z1618,(R Z2588 u122 122),Z3510⟩,⟨Z1079,(R u70 Z1944 70),Z2776,Z3792⟩⟩,⟨⟨⟨Z493,Z4073,Z493,Z493⟩,(R Z1370 u123 123),(R u124 Z2261 124),(R u124 Z3095 124)⟩,⟨⟨(R u71 Z726 71),Z4146,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1518,Z2421,Z3305⟩,⟨Z935,(R u65 Z1681 65),Z2630,Z3578⟩,⟨(R u7 Z1126 7),(R u71 Z1994 71),Z2794,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z4025,(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,Z1181,(R u121 Z2104 121),Z2834⟩,⟨⟨Z556,Z4095,Z556,Z556⟩,Z1409,Z2330,(R u61 Z3167 61)⟩,⟨(R u65 Z828 65),Z1544,Z2472,Z3372⟩,⟨Z992,Z1760,(R u124 Z2691 124),Z3708⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4043,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1258 121),(R Z2166 u122 122),Z2854⟩,⟨⟨Z619,Z4113,Z619,Z619⟩,Z1460,Z2369,Z3257⟩,⟨Z872,Z1581,(R (R Z2562 u49 49) u58 58),Z3433⟩,⟨Z1048,Z1886,(R Z2750 u125 125),Z3763⟩⟩,⟨⟨⟨Z460,Z4061,Z460,Z460⟩,(R Z1320 u122 122),(R Z2220 u123 123),Z2892⟩,⟨⟨(R u70 Z676 70),Z4131,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1494,Z2393,(R u124 Z3291 124)⟩,⟨Z902,Z1636,(R Z2593 u122 122),Z3524⟩,⟨(R u70 Z1093 70),(R u70 Z1950 70),Z2781,Z3823⟩⟩,⟨⟨⟨Z506,(R (R Z4078 u36 36) u100 100),Z506,Z506⟩,(R Z1374 u123 123),Z2276,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨(R u71 Z732 71),Z4151,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1523,Z2427,Z3317⟩,⟨(R Z945 u67 67),Z1687,(R Z2642 u123 123),Z3613⟩,⟨(R u71 Z1139 71),(R u71 Z2002 71),Z2801,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4030,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1198,Z2112,Z2838⟩,⟨⟨Z574,Z4100,Z574,Z574⟩,(R u124 Z1414 124),Z2341,Z3200⟩,⟨(R u65 Z835 65),Z1562,Z2486,Z3378⟩,⟨Z1001,Z1786,(R Z2723 u49 49),Z3715⟩⟩,⟨⟨⟨(R u65 Z412 65),Z4048,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1269,Z2170,Z2859⟩,⟨⟨(R Z628 u69 69),Z4117,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1468,Z2376,(R (R Z3263 u123 123) u125 125)⟩,⟨Z880,Z1587,Z2570,Z3441⟩,⟨(R Z1056 u69 69),(R Z1900 u69 69),Z2754,Z3778⟩⟩,⟨⟨⟨(R Z469 u66 66),(R (R Z4065 u36 36) u100 100),(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R Z1345 u25 25) u59 59),Z2224,Z2908⟩,⟨⟨(R u7 Z691 7),Z4136,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1509,Z2410,(R u124 Z3295 124)⟩,⟨Z913,(R u1 Z1644 1),(R (R Z2616 u49 49) u59 59),Z3566⟩,⟨(R u70 Z1100 70),(R u7 Z1965 7),Z2785,Z3828⟩⟩,⟨⟨⟨Z513,Z4082,Z513,Z513⟩,Z1378,Z2307,(R u124 (R Z3103 u123 123) 124)⟩,⟨⟨Z755,Z4156,Z755,Z755⟩,Z1529,Z2432,Z3323⟩,⟨(R Z950 u67 67),Z1710,Z2647,Z3619⟩,⟨(R u71 Z1148 71),Z2019,Z2805,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1156 71),(R (R Z2062 u72 72) u100 100),Z2812⟩,⟨⟨(R Z524 u67 67),Z4088,(R Z524 u67 67),(R Z524 u67 67)⟩,Z1392,Z2317,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨(R Z789 u72 72),Z4163,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1536,Z2456,Z3337⟩,⟨Z976,Z1736,(R u124 Z2675 124),Z3635⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4035,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1214 u72 72),(R (R Z2141 u41 41) u58 58),Z2844⟩,⟨⟨Z579,(R (R Z4105 u36 36) u100 100),Z579,Z579⟩,(R u124 Z1420 124),Z2358,(R (R Z3209 u122 122) u125 125)⟩,⟨Z854,Z1571,(R u121 Z2525 121),Z3386⟩,⟨Z1034,(R (R Z1797 u67 67) u100 100),Z2736,Z3722⟩⟩,⟨⟨⟨Z440,Z4053,Z440,Z440⟩,(R (R Z1293 u25 25) u58 58),Z2197,Z2872⟩,⟨⟨(R u70 Z661 70),Z4123,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1479 u125 125),Z2382,Z3272⟩,⟨(R Z892 u66 66),Z1611,Z2580,Z3505⟩,⟨(R u6 Z1074 6),(R u70 Z1938 70),Z2766,Z3787⟩⟩,⟨⟨⟨Z481,Z4070,Z481,Z481⟩,Z1360,Z2253,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z720 71),Z4142,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1514,Z2418,(R u124 Z3302 124)⟩,⟨Z929,(R u65 Z1675 65),Z2624,Z3574⟩,⟨(R u7 Z1116 7),(R u7 Z1978 7),Z2791,Z3861⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z4022,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,Z1172,(R u121 Z2098 121),Z2824⟩,⟨⟨Z528,Z4092,Z528,Z528⟩,(R u124 Z1405 124),(R Z2327 u125 125),(R u61 (R u57 Z3123 57) 61)⟩,⟨(R u65 Z821 65),Z1540,Z2462,Z3352⟩,⟨Z987,(R Z1744 u66 66),(R u124 Z2682 124),Z3670⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4040,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1252 121),Z2158,Z2849⟩,⟨⟨Z612,(R (R Z4109 u36 36) u100 100),Z612,Z612⟩,Z1455,Z2362,Z3245⟩,⟨Z863,Z1576,(R u121 Z2532 121),Z3424⟩,⟨Z1041,Z1880,Z2745,Z3759⟩⟩,⟨⟨⟨Z454,Z4057,Z454,Z454⟩,(R Z1317 u122 122),Z2214,Z2886⟩,⟨⟨(R u70 Z670 70),Z4127,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1485,Z2387,Z3279⟩,⟨(R Z897 u66 66),Z1624,(R Z2589 u122 122),Z3512⟩,⟨(R u70 Z1086 70),(R u70 Z1946 70),Z2777,Z3805⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4075,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1371 u123 123),(R u124 Z2265 124),(R u124 Z3096 124)⟩,⟨⟨(R u71 Z727 71),Z4147,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1519,Z2422,(R u124 Z3308 124)⟩,⟨Z937,(R u65 Z1682 65),Z2636,Z3579⟩,⟨(R u7 Z1127 7),(R u71 Z1997 71),Z2796,Z3875⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4026,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1190,(R u121 Z2106 121),Z2835⟩,⟨⟨Z563,Z4096,Z563,Z563⟩,(R u124 Z1410 124),Z2332,(R Z3184 u58 58)⟩,⟨(R u65 Z830 65),Z1547,Z2482,Z3373⟩,⟨Z993,Z1763,(R Z2696 u100 100),Z3710⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4044,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1260 121),(R Z2167 u122 122),Z2855⟩,⟨⟨Z622,Z4114,Z622,Z622⟩,Z1462,Z2371,(R (R Z3258 u123 123) u125 125)⟩,⟨Z873,Z1584,(R (R Z2563 u49 49) u58 58),Z3434⟩,⟨(R Z1051 u69 69),Z1889,(R Z2751 u125 125),Z3764⟩⟩,⟨⟨⟨Z463,Z4062,Z463,Z463⟩,(R Z1321 u122 122),(R Z2221 u123 123),Z2897⟩,⟨⟨(R u70 Z677 70),Z4132,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1496,Z2394,Z3292⟩,⟨Z905,Z1637,Z2594,Z3530⟩,⟨(R u70 Z1095 70),(R u70 Z1951 70),Z2782,Z3825⟩⟩,⟨⟨⟨Z507,Z4079,Z507,Z507⟩,Z1375,Z2303,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨⟨Z735,Z4152,Z735,Z735⟩,Z1525,Z2429,Z3318⟩,⟨(R Z947 u67 67),Z1693,(R Z2644 u123 123),Z3614⟩,⟨(R u71 Z1142 71),(R u71 Z2003 71),Z2802,Z3880⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4031,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1200,Z2117,Z2839⟩,⟨⟨Z575,Z4101,Z575,Z575⟩,Z1415,Z2342,Z3204⟩,⟨(R u65 Z837 65),Z1563,(R u121 Z2516 121),Z3380⟩,⟨Z1002,Z1789,Z2729,Z3716⟩⟩,⟨⟨⟨Z417,Z4049,Z417,Z417⟩,Z1286,Z2188,Z2862⟩,⟨⟨(R Z631 u69 69),Z4118,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1471,Z2377,Z3264⟩,⟨Z882,Z1589,Z2571,Z3472⟩,⟨Z1057,(R Z1901 u69 69),Z2755,Z3780⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4066,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1346 u25 25) u59 59),Z2227,Z2909⟩,⟨⟨(R u7 Z703 7),Z4138,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1510,Z2411,(R u124 Z3296 124)⟩,⟨Z916,(R u1 Z1647 1),(R (R Z2618 u49 49) u59 59),Z3568⟩,⟨(R u70 Z1102 70),(R u7 Z1968 7),Z2786,Z3829⟩⟩,⟨⟨⟨Z516,Z4083,Z516,Z516⟩,Z1380,Z2309,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z758,Z4157,Z758,Z758⟩,Z1530,Z2433,Z3327⟩,⟨Z951,(R (R Z1716 u2 2) u36 36),Z2648,Z3620⟩,⟨(R u71 Z1150 71),Z2025,Z2806,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1805103 ok1805103)
