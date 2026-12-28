import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2223612 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3441003) (lf 548883) (lf 548883)) (lf 128105521160357) (lf 7315497035) (lf 136904835915977)) (node (node (lf 1695903) (lf 1187847) (lf 1695903) (lf 1695903)) (lf 33538930286643) (lf 14698569923) (lf 13577312605488510992464)) (node (node (lf 119309428007063) (lf 117657945423896) (lf 119309428007063) (lf 119309428007063)) (lf 68723839311917) (lf 122610245066907) (lf 2072769)) (node (node (lf 2886000675) (lf 15034138710) (lf 2886000675) (lf 2886000675)) (lf 1026932878649892996) (lf 1035953273856082082) (lf 3457325))) (node (node (node (lf 565253) (lf 3473785) (lf 565253) (lf 565253)) (lf 3288703013) (lf 15906611405) (lf 9150666052578913616040)) (node (node (lf 82814444134824463330082835) (lf 14630838362) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 101167217803412) (lf 65426780905495) (lf 1007735)) (node (node (lf 1286173) (lf 126455112319016) (lf 1286173) (lf 1286173)) (lf 139101174472885) (lf 123709890977997) (lf 3187075)) (node (node (lf 55528894341157) (lf 1835114) (lf 55528894341157) (lf 55528894341157)) (lf 127007486173379) (lf 1062975421309026468) (lf 3178821))) (node (node (node (lf 79791760533807327459983364) (lf 1089553) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3288719403) (lf 13893198023) (lf 68726792478797)) (node (node (lf 46732801187861) (lf 10201735192) (lf 46732801187861) (lf 46732801187861)) (lf 66524816023593) (lf 66526426882133) (lf 2039929)) (node (node (lf 8117414157133615939732) (lf 138550545711156) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 5570601027) (lf 123710025162959) (lf 3178765)) (node (node (lf 56627600613411) (lf 136355548954736) (lf 56627600613411) (lf 56627600613411)) (lf 99135754527527676485877768) (lf 1071984270166999238) (lf 3473749))) (node (node (node (lf 1417373) (lf 14630469637) (lf 1417373) (lf 1417373)) (lf 62126769446959) (lf 132506252353737) (lf 1135037413527748780)) (node (node (lf 14429642899) (lf 1835153) (lf 14429642899) (lf 14429642899)) (lf 136901614280873) (lf 136904298930329) (lf 68727732019261)) (node (node (lf 1318945) (lf 125357748158536) (lf 1318945) (lf 1318945)) (lf 46734143692867) (lf 15101321377) (lf 3211553)) (node (lf 22542605918217) (lf 8560262142083443769480) (lf 62129454227529) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (lf 8560118009301034123400) (lf 6241755205) (lf 132506789388489)) (node (node (lf 139273) (lf 11274616839) (lf 139273) (lf 139273)) (lf 33538661834773) (lf 46734814781461) (lf 13577312605488242360368)) (node (node (lf 7969822186296669536392) (lf 10201415704) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11658630518499183001628) (lf 999920078253867162) (lf 1974497)) (node (node (lf 11476967587) (lf 131955757547606) (lf 11476967587) (lf 11476967587)) (lf 47834058006599) (lf 59930162274341) (lf 3473717))) (node (node (node (lf 1613957) (lf 3219847) (lf 1613957) (lf 1613957)) (lf 7315365933) (lf 5436465223) (lf 109411845445267746617638954)) (node (node (lf 10403111059) (lf 15301927012) (lf 10403111059) (lf 10403111059)) (lf 1507478) (lf 103367511432038939215052822) (lf 1007715)) (node (node (lf 4093878293) (lf 138549740404776) (lf 4093878293) (lf 4093878293)) (lf 174826577051678) (lf 1135030266232520908) (lf 3260675)) (node (node (lf 99517145063587) (lf 126459138850916) (lf 99517145063587) (lf 99517145063587)) (lf 8486430125394151096454) (lf 61029808136231) (lf 3211591))) (node (node (node (lf 7379382255801213173892) (lf 11274616837) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 4228243495) (lf 16040714439) (lf 68727060930605)) (node (node (lf 99516339658901) (lf 12080783412) (lf 99516339658901) (lf 99516339658901)) (lf 12416622761) (lf 66526426865737) (lf 13872496543862660726840)) (node (node (lf 6375612447) (lf 119859653066816) (lf 6375612447) (lf 6375612447)) (lf 97322144410151951708749891) (lf 15101321375) (lf 3326221)) (node (lf 96218610196643) (lf 128106595147973) (lf 1071983720075411622) (lf 3408215))) (node (node (node (lf 253969) (lf 15301640197) (lf 253969) (lf 253969)) (lf 62126769446953) (lf 5839167571) (lf 62129856897103)) (node (node (lf 13745439023113) (lf 15436226662) (lf 13745439023113) (lf 13745439023113)) (lf 136901614182553) (lf 1117015867454570648) (lf 1711436586065690684)) (node (node (lf 10625612834976808796176) (lf 136352864600136) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 46734412161093) (lf 6913040483) (lf 3227941)) (node (lf 89464347826477860678582308) (lf 58829979607107) (lf 57731139051561) (lf 3391845)))) (node (node (node (node (lf 1335443) (lf 3359091) (lf 1335443) (lf 1335443)) (lf 1342097980676988962) (lf 13758980293) (lf 128108474212521)) (node (node (lf 1187977) (lf 12885426183) (lf 1187977) (lf 1187977)) (lf 11363464596172608782356) (lf 51132995510293) (lf 16175194321)) (node (node (lf 50029859676187) (lf 98967321215016) (lf 50029859676187) (lf 50029859676187)) (lf 16980123837) (lf 1810525) (lf 16980582625)) (node (node (lf 15235113123) (lf 125358956118106) (lf 15235113123) (lf 15235113123)) (lf 98530627489893313900199942) (lf 13134568226422339960868) (lf 3162431))) (node (node (node (lf 581639) (lf 3441021) (lf 581639) (lf 581639)) (lf 12684992683) (lf 7449731147) (lf 1941613)) (node (node (lf 1220629) (lf 1106026) (lf 1220629) (lf 1220629)) (lf 1515577) (lf 122609976533143) (lf 811059)) (node (node (lf 10537361557) (lf 117659824472116) (lf 10537361557) (lf 10537361557)) (lf 11806208975238779502624) (lf 1826911) (lf 3449251)) (node (node (lf 125905692598437) (lf 138553766936676) (lf 125905692598437) (lf 125905692598437)) (lf 44535120453701) (lf 108203214782563847118569510) (lf 3195211))) (node (node (node (lf 630801) (lf 12885426181) (lf 630801) (lf 630801)) (lf 11879702695) (lf 62127843434569) (lf 132507057823949)) (node (node (lf 47830433718291) (lf 13422960712) (lf 47830433718291) (lf 47830433718291)) (lf 12953526425) (lf 123709622509769) (lf 16711884985)) (node (node (lf 6375858207) (lf 12885770304) (lf 6375858207) (lf 6375858207)) (lf 15235326147) (lf 14967070879) (lf 3260687)) (node (lf 127005338443943) (lf 119311039013061) (lf 57731273498697) (lf 3359067))) (node (node (node (lf 9961593105864873607174) (lf 868357) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 132504104607913) (lf 6107619411) (lf 132507192058031)) (node (node (lf 84628054252196339615170568) (lf 16107315312) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1540250) (lf 52233044189259) (lf 16980484285)) (node (node (lf 123708011454617) (lf 1835092) (lf 123708011454617) (lf 123708011454617)) (lf 97926681079912863791333380) (lf 7181492323) (lf 3408169)) (node (lf 89464347826477860678565896) (lf 120410416455883) (lf 66527500509225) (lf 3539301)))) (node (node (node (node (lf 1089541) (lf 3375481) (lf 1089541) (lf 1089541)) (lf 95669055742114) (lf 14832771277) (lf 136904835670185)) (node (node (lf 1204243) (lf 1106004) (lf 1204243) (lf 1204243)) (lf 103915996881045) (lf 12544200348022960848916) (lf 132507057660081)) (node (node (lf 10671579283) (lf 117659019165736) (lf 10671579283) (lf 10671579283)) (lf 16980091053) (lf 68725718556749) (lf 16711950529)) (node (node (lf 55528894275619) (lf 136354072559706) (lf 55528894275619) (lf 55528894275619)) (lf 118211393167559) (lf 128108474179749) (lf 3440961))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (lf 12684992677) (lf 14027448523) (lf 62129722712109)) (node (node (lf 46732801122323) (lf 16644104312) (lf 46732801122323) (lf 46732801122323)) (lf 31339638497305) (lf 999917878962077846) (lf 1851602)) (node (node (lf 12684894365) (lf 126455917625396) (lf 12684894365) (lf 12684894365)) (lf 869298094524989600) (lf 123710025195735) (lf 3383707)) (node (node (lf 8412490009117514285188) (lf 138553901154406) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 57729259970569) (lf 131407277777063) (lf 3342673))) (node (node (node (lf 1679505) (lf 688133) (lf 1679505) (lf 1679505)) (lf 1071953480082866342) (lf 123709085573321) (lf 139104127590573)) (node (node (lf 10671562903) (lf 14362484822) (lf 10671562903) (lf 10671562903)) (lf 16711622809) (lf 119311441666201) (lf 8389615707)) (node (node (lf 10671579287) (lf 13422461000) (lf 10671579287) (lf 10671579287)) (lf 14161633475) (lf 15101321437) (lf 3227925)) (node (lf 15503515811) (lf 8560262142083443769540) (lf 62129454243881) (lf 3195229))) (node (node (node (lf 1302663) (lf 16643981317) (lf 1302663) (lf 1302663)) (lf 3557187619) (lf 6107586579) (lf 16040911023)) (node (node (lf 119307280507029) (lf 16912621692) (lf 119307280507029) (lf 119307280507029)) (lf 1548349) (lf 122610379350227) (lf 1949918)) (node (node (lf 1335331) (lf 16107044948) (lf 1335331) (lf 1335331)) (lf 125907840344261) (lf 15369789635) (lf 3162411)) (node (lf 128104984289447) (lf 119860593516738) (lf 128108608659625) (lf 3457383))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3457387) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6789194545579406164104) (lf 5436448837) (lf 136904835915945)) (node (node (lf 1695919) (lf 1187975) (lf 1695919) (lf 1695919)) (lf 31339638579237) (lf 14698569875) (lf 13577312605488510992432)) (node (node (lf 119307280490633) (lf 119856968712216) (lf 119307280490633) (lf 119307280490633)) (lf 68723839311901) (lf 122610245001371) (lf 2040049)) (node (node (lf 3422871587) (lf 125358687682646) (lf 3422871587) (lf 3422871587)) (lf 1630279) (lf 1876069) (lf 3277107))) (node (node (node (lf 1122437) (lf 3506553) (lf 1122437) (lf 1122437)) (lf 7315267629) (lf 8707854109071898132676) (lf 61030211084363)) (node (node (lf 10134659219) (lf 1835015) (lf 10134659219) (lf 10134659219)) (lf 103366241058964) (lf 103367511432038939215151174) (lf 974947)) (node (node (lf 1946378261) (lf 11275157544) (lf 1946378261) (lf 1946378261)) (lf 139100905971885) (lf 123709890977949) (lf 3195139)) (node (node (lf 88253503491431971867082756) (lf 16107962480) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 127008023044291) (lf 1062977070777794724) (lf 3195205))) (node (node (node (lf 79791760605864921497911300) (lf 1187973) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288719399) (lf 14966972619) (lf 68726792478765)) (node (node (lf 83417800140907063963435012) (lf 11274616849) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 66524816023577) (lf 48934106603545) (lf 1693419988264484952)) (node (node (lf 1302559) (lf 109964048269376) (lf 1302559) (lf 1302559)) (lf 6644342851) (lf 15101321431) (lf 3195149)) (node (node (lf 56628003282983) (lf 138554572243056) (lf 56628003282983) (lf 56628003282983)) (lf 99135754527527676485861384) (lf 1071984270166999206) (lf 3490133))) (node (node (node (lf 1679517) (lf 14630821978) (lf 1679517) (lf 1679517)) (lf 35737416605737) (lf 8265082710607389065360) (lf 1957999)) (node (node (lf 14429708439) (lf 15301640209) (lf 14429708439) (lf 14429708439)) (lf 136901614280857) (lf 136903761928345) (lf 68727731888189)) (node (node (lf 35736342749209) (lf 126457259802696) (lf 35736342749209) (lf 35736342749209)) (lf 55530236715075) (lf 15101305049) (lf 3277089)) (node (lf 26940786663433) (lf 8560262142083443753096) (lf 62129454227497) (lf 3342687)))) (node (node (node (node (lf 1204359) (lf 3457393) (lf 1204359) (lf 1204359)) (lf 8560118009301034107016) (lf 7315497029) (lf 132506789388457)) (node (node (lf 270353) (lf 11275395112) (lf 270353) (lf 270353)) (lf 29140480991253) (lf 51133264076869) (lf 13577312604388730732592)) (node (node (lf 7969822190145161576584) (lf 131951596797976) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11658900736126696652828) (lf 999920078253801626) (lf 1974465)) (node (node (lf 15235063971) (lf 136353804124246) (lf 15235063971) (lf 15235063971)) (lf 56630687899719) (lf 13134568226422340206660) (lf 3506485))) (node (node (node (lf 73735) (lf 3375485) (lf 73735) (lf 73735)) (lf 90673421238059478307651620) (lf 6376005711) (lf 109412288176133265261412394)) (node (node (lf 14161207443) (lf 15435874311) (lf 14161207443) (lf 14161207443)) (lf 12349390998) (lf 119311441748167) (lf 1007699)) (node (node (lf 6241361941) (lf 105565196386356) (lf 6241361941) (lf 6241361941)) (lf 1581121) (lf 1135030266232520860) (lf 3326211)) (node (node (lf 125905424130211) (lf 15301689444) (lf 125905424130211) (lf 125905424130211)) (lf 8486466154191170060422) (lf 108203214782563847118798918) (lf 3408201))) (node (node (node (lf 7379454313395251101828) (lf 11275378728) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449468967) (lf 16040845519) (lf 68726792429645)) (node (node (lf 702645114753925252) (lf 12885426193) (lf 702645114753925252) (lf 702645114753925252)) (lf 12416622745) (lf 48933972287513) (lf 1693419987324829752)) (node (node (lf 4228112411) (lf 15033958464) (lf 4228112411) (lf 4228112411)) (lf 13356277955) (lf 122610245099727) (lf 3162383)) (node (lf 11342766243) (lf 110514274869385) (lf 1908841) (lf 3424599))) (node (node (node (lf 385041) (lf 15301910628) (lf 385041) (lf 385041)) (lf 132503030849709) (lf 6107603027) (lf 62129856897071)) (node (node (lf 18143619751945) (lf 868369) (lf 18143619751945) (lf 18143619751945)) (lf 9150449853405299277976) (lf 1117012018962432152) (lf 1711436586065559612)) (node (node (lf 123705863954585) (lf 138551887888456) (lf 123705863954585) (lf 123705863954585)) (lf 55531042054213) (lf 7181475939) (lf 3162407)) (node (lf 89464347790445215167578120) (lf 12175256455500821782594) (lf 66528037642313) (lf 3424613)))) (node (node (node (node (lf 1597587) (lf 3391859) (lf 1597587) (lf 1597587)) (lf 11745468587) (lf 14832738507) (lf 136905372803273)) (node (node (lf 1319057) (lf 12886007872) (lf 1319057) (lf 1319057)) (lf 11363446580124630417428) (lf 12544200349672429731908) (lf 132507191877809)) (node (node (lf 1270031589472165906) (lf 105564391079976) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 12685058221) (lf 51133398294605) (lf 16980517089)) (node (node (lf 1017906985415508131) (lf 126458467762266) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 113812943986883) (lf 128108474425541) (lf 3309887))) (node (node (node (lf 1122439) (lf 3473789) (lf 1122439) (lf 1122439)) (lf 15906218155) (lf 6375989319) (lf 62129722712165)) (node (node (lf 29138736029715) (lf 16107044871) (lf 29138736029715) (lf 29138736029715)) (lf 35737953542185) (lf 999917878962176198) (lf 679987)) (node (node (lf 12684861595) (lf 119858847760436) (lf 12684861595) (lf 12684861595)) (lf 11806208975238511067168) (lf 52232909938767) (lf 3482023)) (node (node (lf 125906229469349) (lf 15435907174) (lf 125906229469349) (lf 125906229469349)) (lf 48933703852103) (lf 128108608643271) (lf 3293515))) (node (node (node (lf 9887797121271134814212) (lf 12885991488) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 11745452199) (lf 62127843418185) (lf 132507057823917)) (node (node (lf 47830836387863) (lf 688145) (lf 47830836387863) (lf 47830836387863)) (lf 16711688377) (lf 136904298930391) (lf 136904835801273)) (node (node (lf 10805829787) (lf 131954281152576) (lf 10805829787) (lf 10805829787)) (lf 13624729795) (lf 14967038159) (lf 3293455)) (node (lf 15503532199) (lf 128107132035269) (lf 57731273498665) (lf 3391835))) (node (node (node (lf 1302673) (lf 1089642) (lf 1302673) (lf 1302673)) (lf 7084346957107568115856) (lf 5839151171) (lf 16175194319)) (node (node (lf 84628054252200188107210760) (lf 16643981329) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12617859226) (lf 104576584825608357357961290) (lf 16980353213)) (node (node (lf 7084274890716363292816) (lf 15301640276) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 112713432342723) (lf 6913024067) (lf 3424553)) (node (lf 97318121824421) (lf 120410282221763) (lf 132506789404901) (lf 3359079)))) (node (node (node (node (lf 73733) (lf 3408249) (lf 73733) (lf 73733)) (lf 1417261) (lf 15906513101) (lf 9150666052579048063176)) (node (node (lf 1543675923) (lf 14362001415) (lf 1543675923) (lf 1543675923)) (lf 846777897163456660) (lf 12544200349672429617172) (lf 16175145169)) (node (node (lf 14698143899) (lf 119858042454056) (lf 14698143899) (lf 14698143899)) (lf 16980091037) (lf 68725718556701) (lf 16175079617)) (node (node (lf 29140078370853) (lf 138553095848026) (lf 29140078370853) (lf 29140078370853)) (lf 127007486189767) (lf 1062977070778040516) (lf 3522881))) (node (node (node (lf 1122313) (lf 1089543) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 14027448519) (lf 68726792478821)) (node (node (lf 29139004497941) (lf 16912449543) (lf 29139004497941) (lf 29139004497941)) (lf 66524279119913) (lf 999917328870719638) (lf 8121147495)) (node (node (lf 12684861589) (lf 12080463924) (lf 12684861589) (lf 12684861589)) (lf 1597507) (lf 123710025195727) (lf 3178761)) (node (node (lf 8412526040113556504708) (lf 16107044970) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 48933703852041) (lf 131407143526567) (lf 3375445))) (node (node (node (lf 1286277) (lf 1089620) (lf 1286277) (lf 1286277)) (lf 1450033) (lf 132505178595529) (lf 1135039063399366860)) (node (node (lf 118208171548823) (lf 14630469649) (lf 118208171548823) (lf 118208171548823)) (lf 106115288703129) (lf 136903762043033) (lf 8255266907)) (node (node (lf 14966579355) (lf 117661166649416) (lf 14966579355) (lf 14966579355)) (lf 15235375299) (lf 15101321433) (lf 3408153)) (node (lf 15503581351) (lf 7969930299079227113608) (lf 66527500755017) (lf 3277149))) (node (node (node (lf 1433735) (lf 16644087928) (lf 1433735) (lf 1433735)) (lf 3557187603) (lf 14698602707) (lf 1080995317645164718)) (node (node (lf 101715631349911) (lf 105563317338136) (lf 101715631349911) (lf 101715631349911)) (lf 35738221977645) (lf 122610379350171) (lf 2072825)) (node (node (lf 2617548835) (lf 16643981396) (lf 2617548835) (lf 2617548835)) (lf 918844288368394372) (lf 15369789603) (lf 3195179)) (node (lf 128105521160359) (lf 1679437) (lf 136905372803303) (lf 3506535))))) (node (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 6241787981) (lf 128108608430249)) (node (node (lf 927837191354318982) (lf 10200743943) (lf 927837191354318982) (lf 927837191354318982)) (lf 31339638579221) (lf 981902380672499858) (lf 111225344864161882050265136)) (node (node (lf 6789122479188201341064) (lf 15033630744) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 68723570810925) (lf 120410684874907) (lf 2040033)) (node (node (lf 3422904355) (lf 126458199326806) (lf 3422904355) (lf 3422904355)) (lf 47833655337027) (lf 55531981545509) (lf 3391797))) (node (node (node (lf 1220741) (lf 3539321) (lf 1220741) (lf 1220741)) (lf 4094009381) (lf 1695823) (lf 109412288176133265261609034)) (node (node (lf 10403094675) (lf 1835143) (lf 10403094675) (lf 10403094675)) (lf 12416508055) (lf 103367511432038939215151126) (lf 974931)) (node (node (lf 2214830101) (lf 131952670539816) (lf 2214830101) (lf 2214830101)) (lf 139100905971869) (lf 139103053766861) (lf 3219847)) (node (node (lf 88255274378863047984037892) (lf 16644833400) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 127008023109831) (lf 1892455) (lf 3227973))) (node (node (node (lf 110512261243017) (lf 10200743941) (lf 110512261243017) (lf 110512261243017)) (lf 7449485359) (lf 16040714443) (lf 68727060930661)) (node (node (lf 99516071190675) (lf 11275477032) (lf 99516071190675) (lf 99516071190675)) (lf 66524279021593) (lf 66526426882121) (lf 1693419988264484920)) (node (node (lf 2214846487) (lf 12885590080) (lf 2214846487) (lf 2214846487)) (lf 5033746499) (lf 123710025162911) (lf 3244301)) (node (node (lf 10846892702916925472774) (lf 138555109113976) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 114912455614661) (lf 1044962122311188646) (lf 3539285))) (node (node (node (lf 1679533) (lf 1835013) (lf 1679533) (lf 1679533)) (lf 62125695672361) (lf 8855446076609906966672) (lf 62129856929895)) (node (node (lf 7895918115861830975622) (lf 15302008932) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 106115288604825) (lf 1117015867454570696) (lf 68726792364093)) (node (node (lf 35736342732825) (lf 13422641224) (lf 35736342732825) (lf 35736342732825)) (lf 46734412128323) (lf 8302034753247350751392) (lf 3178789)) (node (lf 26940786647049) (lf 1663051) (lf 66527500738633) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3482023) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 7315628109) (lf 136904835899593)) (node (node (lf 401425) (lf 12080021511) (lf 401425) (lf 401425)) (lf 33538661720085) (lf 51133264076821) (lf 16175194349)) (node (node (lf 7969822190145161560200) (lf 136349643374616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953559221) (lf 990912328639266970) (lf 1843393)) (node (node (lf 11476983971) (lf 138552827412566) (lf 11476983971) (lf 11476983971)) (lf 56630687883331) (lf 13134568226422340206628) (lf 3522869))) (node (node (node (lf 188423) (lf 3391869) (lf 188423) (lf 188423)) (lf 11879686315) (lf 7449747535) (lf 109412288167125515646877738)) (node (node (lf 14161240211) (lf 15436144742) (lf 14161240211) (lf 14161240211)) (lf 12349390998) (lf 119311441748119) (lf 1007667)) (node (node (lf 6241624093) (lf 109963242962996) (lf 6241624093) (lf 6241624093)) (lf 35738221944865) (lf 1135028616763637916) (lf 3350935)) (node (node (lf 125906229436579) (lf 131956697071716) (lf 125906229436579) (lf 125906229436579)) (lf 8486466157489704943750) (lf 108203214782563847118798886) (lf 3457353))) (node (node (node (lf 237585) (lf 12080021509) (lf 237585) (lf 237585)) (lf 7449600047) (lf 8781650092566125297862) (lf 68726792429613)) (node (node (lf 810733704834072708) (lf 12886089792) (lf 810733704834072708) (lf 810733704834072708)) (lf 16711622837) (lf 66526426865689) (lf 16712016089)) (node (node (lf 4228112407) (lf 125357211287616) (lf 4228112407) (lf 4228112407)) (lf 13624713411) (lf 14967070935) (lf 3211535)) (node (lf 127004935774371) (lf 114912455614601) (lf 62129454243941) (lf 3473751))) (node (node (node (lf 647185) (lf 15435874309) (lf 647185) (lf 647185)) (lf 106114751783081) (lf 5704933443) (lf 16175194343)) (node (node (lf 48930482233365) (lf 1187946) (lf 48930482233365) (lf 48930482233365)) (lf 12684976283) (lf 1117015867454455960) (lf 14020088513050138345532)) (node (node (lf 106113677893785) (lf 14362001492) (lf 106113677893785) (lf 106113677893785)) (lf 55531042086981) (lf 6778806339) (lf 3211559)) (node (lf 89464347826474012186542088) (lf 12175328513094859710530) (lf 66528037642281) (lf 3457381)))) (node (node (node (node (lf 1597603) (lf 3424627) (lf 1597603) (lf 1597603)) (lf 11611234467) (lf 15906480331) (lf 136905372803241)) (node (node (lf 1450129) (lf 13422878792) (lf 1450129) (lf 1450129)) (lf 11363464596172608667668) (lf 12544200349672429731860) (lf 16175177961)) (node (node (lf 10671595675) (lf 109962437656616) (lf 10671595675) (lf 10671595675)) (lf 12685058205) (lf 68725718605909) (lf 16980517057)) (node (node (lf 1351717) (lf 14630600794) (lf 1351717) (lf 1351717)) (lf 118210990497987) (lf 128108474425509) (lf 3350935))) (node (node (node (lf 1237127) (lf 3506557) (lf 1237127) (lf 1237127)) (lf 11879686309) (lf 7449731143) (lf 68727060930667)) (node (node (lf 46730922074131) (lf 16107233392) (lf 46730922074131) (lf 46730922074131)) (lf 35737953542169) (lf 999917878962176150) (lf 13651140118577370775602)) (node (node (lf 14832345243) (lf 15033860148) (lf 14832345243) (lf 14832345243)) (lf 11806208974138999439392) (lf 52232909938719) (lf 3514795)) (node (node (lf 125906229502117) (lf 131956831289446) (lf 125906229502117) (lf 125906229502117)) (lf 44535120453641) (lf 128108608643239) (lf 3178833))) (node (node (node (lf 1286289) (lf 13422362629) (lf 1286289) (lf 1286289)) (lf 16040452267) (lf 12396576851988690042896) (lf 139104396091597)) (node (node (lf 10268893331) (lf 1187924) (lf 10268893331) (lf 10268893331)) (lf 12416524441) (lf 123709622509721) (lf 136904768684216)) (node (node (lf 10805829783) (lf 136352327729216) (lf 10805829783) (lf 10805829783)) (lf 14161600707) (lf 14967038111) (lf 3326223)) (node (lf 11745419427) (lf 128107668906181) (lf 66528037642343) (lf 3440987))) (node (node (node (lf 1433745) (lf 16107044869) (lf 1433745) (lf 1433745)) (lf 8855234388183685070992) (lf 5839151123) (lf 16175194287)) (node (node (lf 84628054252200188107194376) (lf 16644186232) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12617859226) (lf 104576584825608357357961242) (lf 139104060407996)) (node (node (lf 8265006124671624773776) (lf 15435874388) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 125907571876035) (lf 6913024035) (lf 3457321)) (node (lf 101716168335525) (lf 120410416439491) (lf 136904835916005) (lf 3408231)))) (node (node (node (node (lf 172037) (lf 3424633) (lf 172037) (lf 172037)) (lf 3288703019) (lf 14832738501) (lf 9150666052579048063144)) (node (node (lf 1812111379) (lf 14362402902) (lf 1812111379) (lf 1812111379)) (lf 103366442524836) (lf 1761367) (lf 16175145137)) (node (node (lf 14698111123) (lf 15033761832) (lf 14698111123) (lf 14698111123)) (lf 106115557138605) (lf 12839352759550854397980) (lf 1135043461647171776)) (node (node (lf 55528357437477) (lf 15302656100) (lf 55528357437477) (lf 55528357437477)) (lf 127008023060679) (lf 1062977070778040484) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 1106053) (lf 40134926082057) (lf 40134926082057)) (lf 15906349229) (lf 14966989007) (lf 59930565189709)) (node (node (lf 46731190542357) (lf 16912539772) (lf 46731190542357) (lf 46731190542357)) (lf 66524279119897) (lf 1777753) (lf 8121147479)) (node (node (lf 14832345237) (lf 131953475846196) (lf 14832345237) (lf 14832345237)) (lf 4765294659) (lf 15101321435) (lf 3211529)) (node (node (lf 8412526040113757855876) (lf 16643981418) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 99135754527527676485877828) (lf 127008828350631) (lf 3391829))) (node (node (node (lf 1417349) (lf 14362001413) (lf 1417349) (lf 1417349)) (lf 35737416622121) (lf 123709085556937) (lf 1135039063399366828)) (node (node (lf 14429659287) (lf 14630920282) (lf 14429659287) (lf 14429659287)) (lf 136902151184565) (lf 136904298930377) (lf 2072701)) (node (node (lf 14966579351) (lf 119860189937736) (lf 14966579351) (lf 14966579351)) (lf 8338874188302428700867) (lf 15101321425) (lf 3490073)) (node (lf 8486285992611741450374) (lf 8560226109437932765320) (lf 66527500754985) (lf 3162463))) (node (node (node (lf 1695879) (lf 16912449541) (lf 1695879) (lf 1695879)) (lf 1378130076700524562) (lf 14430134467) (lf 1974385)) (node (node (lf 119307817394327) (lf 109961363914776) (lf 119307817394327) (lf 119307817394327)) (lf 35738221977629) (lf 121510733439131) (lf 2072817)) (node (node (lf 3422855203) (lf 16912449620) (lf 3422855203) (lf 3422855203)) (lf 1026930679425286276) (lf 15504007363) (lf 3244331)) (node (lf 128104447402121) (lf 5436448843) (lf 132506789404873) (lf 3359083))))) (node (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (lf 8560118005452542083208) (lf 7315529805) (lf 136905372803301)) (node (node (lf 1187857) (lf 10201653272) (lf 1187857) (lf 1187857)) (lf 33538661834789) (lf 51132995625029) (lf 13577312605488510795824)) (node (node (lf 7969714099905612644488) (lf 126454038577176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570810909) (lf 999920078253867210) (lf 2040001)) (node (node (lf 11208532131) (lf 14362165334) (lf 11208532131) (lf 11208532131)) (lf 56629748359235) (lf 59930430971973) (lf 3424565))) (node (node (node (lf 1351813) (lf 3187075) (lf 1351813) (lf 1351813)) (lf 7315234853) (lf 5436465227) (lf 109412288176133265261609002)) (node (node (lf 14161191059) (lf 15301640199) (lf 14161191059) (lf 14161191059)) (lf 1507494) (lf 103367511405016791359471638) (lf 974899)) (node (node (lf 6241394717) (lf 136350717116456) (lf 6241394717) (lf 6241394717)) (lf 9298023808193998979228) (lf 139103053766813) (lf 3227907)) (node (node (lf 88255274414894044026257412) (lf 16913268860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 7896134315035445444742) (lf 61029808365639) (lf 3342661))) (node (node (node (lf 6198790635083801870468) (lf 10201636888) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3154468903) (lf 14966972615) (lf 68727060930637)) (node (node (lf 99516339626131) (lf 12080021521) (lf 99516339626131) (lf 99516339626131)) (lf 12953526453) (lf 66526426882073) (lf 1693419988264353848)) (node (node (lf 4228128799) (lf 117660629778496) (lf 4228128799) (lf 4228128799)) (lf 6644392003) (lf 15101321423) (lf 3260685)) (node (lf 10847144907794593103878) (lf 119310502125765) (lf 1071984270166769830) (lf 3359063))) (node (node (node (lf 918828892453732484) (lf 1835141) (lf 918828892453732484) (lf 918828892453732484)) (lf 62126769446957) (lf 1728595) (lf 62129856929871)) (node (node (lf 1253401) (lf 15435874321) (lf 1253401) (lf 1253401)) (lf 136902151184553) (lf 1008925627905540248) (lf 1711436586065690716)) (node (node (lf 10625473221738958618640) (lf 131954818023496) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 55531042021443) (lf 1859683) (lf 3195173)) (node (lf 89462576903014139050622984) (lf 58829979623499) (lf 66527500738601) (lf 3375461)))) (node (node (node (node (lf 1597575) (lf 3539313) (lf 1597575) (lf 1597575)) (lf 58827026571307) (lf 14027432139) (lf 136904835899561)) (node (node (lf 663569) (lf 12080701492) (lf 663569) (lf 663569)) (lf 11363464596172608782372) (lf 48933972254741) (lf 16175194345)) (node (node (lf 1269787) (lf 138548666662936) (lf 1269787) (lf 1269787)) (lf 12953559213) (lf 999919527894007962) (lf 16980582641)) (node (node (lf 15235080355) (lf 15034171482) (lf 15235080355) (lf 15235080355)) (lf 56630687948871) (lf 13134550210374361710628) (lf 3277117))) (node (node (node (lf 319495) (lf 3416479) (lf 319495) (lf 319495)) (lf 11611234469) (lf 6375989323) (lf 109412288176132714901618730)) (node (node (lf 945840594210685075) (lf 868359) (lf 945840594210685075) (lf 945840594210685075)) (lf 1360022) (lf 122609976631447) (lf 811091)) (node (node (lf 10805813403) (lf 12080283700) (lf 10805813403) (lf 10805813403)) (lf 11806208975238779568176) (lf 1135030266232406172) (lf 3416479)) (node (node (lf 99517413531813) (lf 136354743648356) (lf 99517413531813) (lf 99517413531813)) (lf 1646665) (lf 108203214755541699262988326) (lf 3162443))) (node (node (node (lf 368657) (lf 12080685108) (lf 368657) (lf 368657)) (lf 11879702699) (lf 1712209) (lf 139104396091621)) (node (node (lf 1237015) (lf 13422362641) (lf 1237015) (lf 1237015)) (lf 12953526441) (lf 66526426767385) (lf 16712016057)) (node (node (lf 6375596055) (lf 126456722931776) (lf 6375596055) (lf 6375596055)) (lf 14161584323) (lf 14967070927) (lf 3244303)) (node (lf 11745435815) (lf 119310502125705) (lf 66527500755045) (lf 3490135))) (node (node (node (lf 647199) (lf 15436128358) (lf 647199) (lf 647199)) (lf 106114751766697) (lf 5704933395) (lf 132507192058063)) (node (node (lf 84628054252200188107210772) (lf 16107044881) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1540266) (lf 1794139) (lf 1711436585126035516)) (node (node (lf 123705863938201) (lf 14630469716) (lf 123705863938201) (lf 123705863938201)) (lf 97926090784102505085681668) (lf 6778806307) (lf 3227943)) (node (lf 89464347826477860678582280) (lf 12175328519692063703115) (lf 62129453998121) (lf 3506533)))) (node (node (node (node (lf 873787397950718084) (lf 3252619) (lf 873787397950718084) (lf 873787397950718084)) (lf 11745452195) (lf 14027432133) (lf 132506789159081)) (node (node (lf 1712273) (lf 688135) (lf 1712273) (lf 1712273)) (lf 103916265447589) (lf 12544182333624451366932) (lf 16175177905)) (node (node (lf 14698127515) (lf 11274977320) (lf 14698127515) (lf 14698127515)) (lf 16980091061) (lf 51133398294557) (lf 16980385985)) (node (node (lf 55528088969251) (lf 131956025983066) (lf 55528088969251) (lf 55528088969251)) (lf 127007083520195) (lf 130307766132933) (lf 3408193))) (node (node (node (lf 1368199) (lf 3539325) (lf 1368199) (lf 1368199)) (lf 12685025453) (lf 7449862223) (lf 62129722712141)) (node (node (lf 46731190509587) (lf 16643981319) (lf 46731190509587) (lf 46731190509587)) (lf 66524816023605) (lf 972895731106496662) (lf 1859795)) (node (node (lf 10805813397) (lf 125356405981236) (lf 10805813397) (lf 10805813397)) (lf 12953559225) (lf 1576312102422429726) (lf 3547567)) (node (node (lf 6641602578041397330052) (lf 136354877866086) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 44535120437257) (lf 131407277777095) (lf 3211601))) (node (node (node (lf 1417361) (lf 13422862408) (lf 1417361) (lf 1417361)) (lf 16040452263) (lf 114912858317001) (lf 139104127590605)) (node (node (lf 118207768879251) (lf 14362001425) (lf 118207768879251) (lf 118207768879251)) (lf 16711622825) (lf 136903762043081) (lf 8389615723)) (node (node (lf 14966595743) (lf 138551351017536) (lf 14966595743) (lf 14966595743)) (lf 15235342531) (lf 8265145767599913156766) (lf 3522835)) (node (lf 127005338427555) (lf 128106595131529) (lf 62129454243913) (lf 3490139))) (node (node (node (lf 1695889) (lf 16107217008) (lf 1695889) (lf 1695889)) (lf 8855301943827497320592) (lf 6107586627) (lf 16040911055)) (node (node (lf 88520954929301) (lf 16912449553) (lf 88520954929301) (lf 88520954929301)) (lf 1392794) (lf 104576584816600607743361050) (lf 1958111)) (node (node (lf 8265006124671624741008) (lf 868436) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 125907840311491) (lf 15504023779) (lf 3522857)) (node (lf 101716705222823) (lf 113263389532354) (lf 128108608659657) (lf 3424615)))) (node (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (lf 4094009387) (lf 15906480325) (lf 9150666052579047833768)) (node (node (lf 3422724115) (lf 14630469639) (lf 3422724115) (lf 3422724115)) (lf 103366442524820) (lf 52232641372183) (lf 8892402629997261095088)) (node (node (lf 981871590655615122) (lf 125355600674856) (lf 981871590655615122) (lf 981871590655615122)) (lf 106115557138589) (lf 12839492372788972978204) (lf 3162371)) (node (node (lf 55528894308389) (lf 15436873830) (lf 55528894308389) (lf 55528894308389)) (lf 118211393151171) (lf 1044961022799544484) (lf 3490115))) (node (node (node (lf 79790579942186610048679940) (lf 1187845) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1433647) (lf 16040730831) (lf 59930565189677)) (node (node (lf 46732801155093) (lf 10200743953) (lf 46732801155093) (lf 46732801155093)) (lf 35737953443865) (lf 48934106603593) (lf 7986798679)) (node (node (lf 14832607389) (lf 136351522422836) (lf 14832607389) (lf 14832607389)) (lf 5033730115) (lf 123710025195679) (lf 3227913)) (node (node (lf 1368103) (lf 16912449642) (lf 1368103) (lf 1368103)) (lf 99135754527523827993837576) (lf 131407143297191) (lf 3424597))) (node (node (node (lf 1679493) (lf 14362386518) (lf 1679493) (lf 1679493)) (lf 62125695688745) (lf 132505178579145) (lf 1135039063399170220)) (node (node (lf 10671546515) (lf 1835025) (lf 10671546515) (lf 10671546515)) (lf 101716973658265) (lf 123709622395033) (lf 68727732019293)) (node (node (lf 999887088878043286) (lf 15034024008) (lf 999887088878043286) (lf 999887088878043286)) (lf 1613893) (lf 123710025113761) (lf 3162395)) (node (lf 1384489) (lf 8560262138234951729288) (lf 66528037642341) (lf 3211615))) (node (node (node (lf 1433759) (lf 16912523388) (lf 1433759) (lf 1433759)) (lf 1482805) (lf 14430134419) (lf 62129856946257)) (node (node (lf 101715094462601) (lf 10201235480) (lf 101715094462601) (lf 101715094462601)) (lf 68723839311925) (lf 122610245066955) (lf 2072801)) (node (node (lf 6644080675) (lf 119861129461846) (lf 6644080675) (lf 6644080675)) (lf 1026932878448541828) (lf 15504007331) (lf 3309867)) (node (lf 128104984289445) (lf 5167996997) (lf 132506789404841) (lf 3391851))))))
set_option maxRecDepth 524288 in
private def p2223612 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d7a541c81d103e1e62540c4cd10b129fe17c82f094fb0cdc1784a7b862e0bc253cc6bd0d8d29de010801d14eb11a424b4a73859a0aa23bac7330ee929c632c806694df0b3c1544a6d8dd629ae40d8a69905e20b2533c2c9055128f6010801d1479299616b82a894c70b1c1544a47948e1dd2530c72f10361b1a3c6c7370f19297e16482aa94bb1cd43e147ed892e1fb440687c094b71f0c3f2878a94b320bc3de4a5794461e2252ac1b30539294e2d58a5194762062527c81d103e2022526c54d0975292e2b4858e94931eb4523c80d10411dbe40b876e948b06fc1574a438cda171a520c38f094610dc2d54a3f8d7e11c4299838f094528f62358496945f28bc3c24a3b90721fca51cc36b0b1d28de2b4858c848309041084a358b3e167420f865300cd28862cf859d083e0dea503c679089202124fec56b0c66189a4ebc7bd0fd2125c2c780b1032a0a8a3fec56b0c76189232ac82b10721ff21fec57f002d07360e683fd0df107364d086d7134e195418b893505f21b6c4c789fd0a0204742a689810d5a229443387010df61bf44a589a513461ae44eb881b0e5e1e1415b828f032a07344ce8579147119564d086db131e27f42808a070dae269c32a86f493fb268445288e10db6263c510886713fa287450bc21705ed27f64d086d7134e219c47086db131e281c4528a210dfa268c37d8701129615344c089a513ae206c397878510321ce43e385310d5a1aac350850d13fa1bd417c831b062e0c6449a8067056e0fcc14880b11392129406782f7015e085c00b49fd93421b5c4d386f105e12756332899e87fb1bdc3318a0713421b5c4d386db131e1aa435088e1114a219c46f89d5084a19dc222867312e2267c283850b13461adc50e847b022e260438086fb129626944fe85d510321ce43f985ab071a285c37a82ef041a08cc1fe80670cae267250bc9a10dae269c17c831705da285c49a49d593421b5c4d3870112961bec4d28a35062e24d415b86f10dfa268c51b88e110ce0c6c0338663140e1b6c4c786a90d42229451d850905ee142c35b8a1d08f608341f28411031227542d08819133a1ce431987fd0c5128ee4d086d7134e0c5c49a82b705f2198c36d898f0d5a2384452886705da046c0428679133e277440d872f0f0a0a3c0ca8a3b0d6e285c50e4a3b93421b6c4c7811d140e229443385070d7207341f9899d147315ec00b4a3593421b6c4c788e1114a0bbc1788255146928de4d086d7134e1b6c4c788e1114a0c6417782f1042628d608d808485e7084c1794a0793421b5c4d386db131e149447088670a4e019c18c89710d521a8445288df05de0bc41068213042a13f408d811d09f6005c042833b084a1bec37e89a513461be435c86630cee11242bc89d3133e26741fe86c313fa12f425943fd8c66206440d881d0e721cbc39887fd0fd22024314858b0d020ff41f5836b140d28ce2bd86b894631fa4517c82f103528b648280bf12691fe640687f893d327a40014a2b81621252514c5550df1289e08e8508944b20842c58a238e661fb250fca1f0f8d28862a8854f0109287e39c87ba941b000c0d08a0c943b120c2408016943714940334a178d5a1aa435082b70baa1b1440c881b0e721cbc3f987850b5a0a3c0df819503251d363a68a0b80a61c943a141cd85da04cc08d811d14160be42ef86ad0d521a8447088a510ce073400b89a10dae18cc4d3831106320c5c4a58067126a14941f982b70a0e27642a7881b103a021439787310f0a1fa4404828f0b16067c1af891d0846113c340868b0cc6199412d899f03a209620e6ca17032626840df82f90bbe1ab435486a10dae269c1888317129624d415b89d91032206c39c872f0fe61e14147819f123a07344cf8a198cca16b250bc17905f2177c35686a90d42238443388df114621942bf899f1342199436b8633134e0c4418c83171296019c49a83fb056e276440c881b103a1ce439787310fe61e143f488090b560a442c58681067a0ec421484550f6a25c450ac7210172284e38f80029417160c33e823d0cba0bb45054a118182283e0018a0d80a61c7c413874094171bc41774a098bbe163232ac117023a046c47088a510ce1954042854f0a0e0fd41f8801700ce280e10a82ee940301c422a8a030e95195608b88e110ce280435586a90d42045c08e84ef0a0e14c42a682ef0c6223844528867041a084c10b8067002e0fec32b841f0caa26744d18a090df62692504c98112e21b0426085df1412128c3e3873910321b0a504c33b1302237c1c1835d0afa267c332838f071627f440c881d0e721cc43fe88090c521a041f58a0788aa28163d78a03904e1ed2500c41500ce08cc17749ff861a0bc24fec9a5139227ee2ea86c293f319144fbc2ff0dd127d61ce84b293e70adc4a549f186d6257a4f7c6bf0b5527b61c989eb87ea0d724f4c0710e4620a43a649e78e9a01c24f2c6e713c71cc441849e1839a17124efc0dd096d27762ea86bb0d89276e0e985c493b3177c36249d7893a1af44ea82b105820b0c15b891d120a24d44e486c30b9617542ef85eb133e26744af81d30366011410349d593921b1a4e9c5d50bbe267c2bb899c93a324e42ea893c939f25d42ea8978939b2604262895e9397272c4d789b70b9a27024e5c9cb135217544d649cb8b9e177c4da49c9934a271e4b884c11301) (q (ReplayFast.packedGroup 6 0x2354460836b007a0efc1e183630942114c2fd82bf01e116261c288f50b0616243aec8d909a6238239ac09501222be2398c38511ea06542c185cb0e6223c42c488d909ae23442e8822111d11cc62e580950122178c57c88c4870b02dc397881b032a160c25e8385119a1d0447487350e621b0c2f388c48e831aec2e786c28e6b1cd436585cb0bbe1e8a39ac6bb11d20ac416088c5012a02440e98202870b06541c288d90e6a23140cf85e71192298c06e88c1058a1b2a39ac09501221cc435d88e903a60b3c1014731812a024436185cb04160ac43634385812a024435e8385118a1b0c2e5820b056229e21c2c5e70d850d8e1b18385077d1c8636b8afe816f1e1447a8afb0d7a02dc46285e7033e23240cb819d105a1fa43de819511da12f402a884311aa11a431e88e10e421fcc150829d06d602c417c88d1092a137c46080cb058a02643648b09103a208c47c87310e6a0c843cc875d16162332390c8ed0f7a02dc462819d032e067c464878515f61fa447a85e711aa18f42b58469032a12f4440883f010e01dc02c805510860b2c4608af10a222c3415189d701960d9c0098099014e029400183f70e3e1c843a080530a2e143446e4af18c7a2bc424a83670bf52c3647681950f7a1fa441680b7118a06740cb819f11921e1447a85e715f62c2418b88f89617065c0ce8881107e021c1b3849100061c7c390874100a6059407a81e506692c2625e88e111aa18f4234856b110220fc043805510861b5c31d858b15d20d9c46884df118217ec24a851b00a61d04390871f0006026406582a305f22bfa583c2cb05412bee46c878511ea1fa4476856b11aa2c1c47c863b15f52c1e3f4878511b2235447a88ed0ad6238426888d115d218cc38988f095ff18ec3744afd862e0a8a57dcae911a21344470463d8ad618f41b6858a95e315ac2c5849b092618f457d4785816e23140cf88c90fd21ef40ca88ed0ad61e141668af111b2135c46885e90b1618ec31988f90e1e23c257dc46d0bf52bc625e88d50fe711a424b80b105411e8e11088f08f0b2bec3a6c8d109ba238239cc2cd054117ee440883f010e02d405e8a0e8b131afc47485fb044102de0ca8095012202dc474858911ea180c5784589816e23a43f4819511da025404885890e722bc23a1c56b0c66177c2c547398ad6172c2ff858b0c6623c22c4c0b711d21fa40ca88ed0ad60254048858903a6081430288d115d2235205dc165017603ba391c8290e451c963a680708443025c04a805900ae19b437e86610d3d02de476856b160623c431986650b9a1fa40ca84bd012a02442c5872511ea1aec3618819103a1ce439887f3101216b434181bf02f6088410180b715fd1c9657e80950122186457c40b783be1ef43c28881107e025404880870d761b0c40c881d0e721cc43f988090b5a16ac3408683037e0cf420183b104060ac458387250e461d0c3d1800300a60dbc13d80b708de0a440968494960f090c440876d03892c16317862708020faa581c70911c12c062a686f895ff0b244644a75817e29d257ec8d115f70dac46a4af985ae082a57bc6bb0d912bd646c8af38a862382578c1d304092bbe3a0805293cb279440e4aed83a62b3a575c469017e1252574c5e515cf0dac2c54ae385862b8a572c70911e12b8e38688cc94271c845094ae18716128a56fc82314ba125256ec2ff0dd52b6e05f829095b31b5c04b80910c6a1b9c41688310e5e1cc440d87bf0d86124c2e585eb06be0f7446842b98d4e02fc0cf82b905251ebe41387ae95af0d34208837e854b061c15282a095ab106c20b859a95a711ec2964ad18ce2075c2e14acf859e0a9a566c41d06f52b2e26b84dd13012b2620e837e958f21bc4358ac58aee167a561c2b9007a03d250dc52714352b06190829e957f0e6c2e04abd85a20aa255dc5fd0b852ae60d982a0956f29fc14a4ab594621b0a559c4c114ed2a960e582aa8f5b20343d64aa383b20aaa550ca5910352a4e0df81ea8f8f1ce43e384a2951f164c35c4a81837e0aaa530c0cf05511f2e40f87ca943f287c251485590721f1a426ca3b0fcd2126424886c8e67033c552887915461cca424ca4b10d11cce3998aa510f22a0435e86c710361cbc3de8a7710b11f0e35e85710baa1d561c585aa8e672a9443c8a810e660af4010801f003a1d545308021003e00743c287bd05261acc55947558d4a1a9c149878b0e6a1f0c5594733819e21345508aa510f20b0c42e884d1502033c43285430e12216443a885510da1ccc42486ca8e67008400e881b10421cbc39987bd0f5a125c3aa84670975215642c85430042007400d85d513ba206c410872f0e661ef43d68a93092e13442338855151e12ea559c49710b11f7641387dc8eab008400d8383073a1d5442a4ab1861a0a723aac5eb077d1cb6038872d0ea92a4e5498858952311ec5484aaf86960ea2556c2cd0da92a4e010801d15252aae08e82f695032a945408878955319440334aa7904a07b43bbc7370eed1dce40f8772954b1c144324aa3857a0b0c4268aa194c62142525c021003e292a54fc9e30f0d2a764f187be9537074c2e14a99951a1dc254bc39d0b8121262f6884914bf074c52f4a95905e1e12549c497147a119c4308a918a7212d2547c383077d2a3641787e89517208c544c7e50eb92a1e1ce84b8950b1cc440e475f904e) (ReplayFast.packedGroup 6 0x1ec00b407980f2005a01cc039002d00de01b8016806700cc00b407d80fa005a01ac035002d014e3ca805280071e5400140718fc201c23d8c7e10f651d1e40287468e5720143954729900a1ca2393c8170e4d1da640b87688eb3205c3ac473f902e1cfa3cfc8290fb11e7641487b08ef720a43bd476790521d9a3c8c8270f211de641387788ed7209c3b546b5903e1ad23c1c82f10251e0641787d28e9320e43a4475790721f42050c79d01410d263f283488ea71f943eb47518fca1f3a115c80d04551ad640a86b48e93204435a43498f3e0d2213ec78304f908ae3c0822a81431d5c05040718ea601c23a3c75100e1014e3a480528e8b1d14029472b8e8e014a001c72b00051ca639480028e4f1c9c0014b61898a2d825a6c5691699290635f8a40967b175c59e49e3857a278a1b1c48306c51c7e00f871e96b715a45ad40bb856a02ea3e1c6650f852d5e1688b5695e3174c5784ad18afe2b42503c039140d05a6045816882cf022c0b341a7803e069a0d1c01f0345069600f81a4838b00bc0e241c7805e071a1c8c03107210dc6010837086df00841b74455811e1152020c01b008100fe00d803e8087006c02140c3803a030a3fec6d70ff92e563068ab4837708bc0dd4acd812a2e52557c039155d2b260148acc88cb00a456443ad80720eb21d3c039074d0eae01c83aa875300e41d4437d80520df2025c0330095118e04b846284eb025c23240cb804a032a066c025019909ce04a8274848302541394173812605ca0bbc09302ed011e0198046809300cc024421d843a0902072c03501c90dee014837a84ef025413b41bd804e06f20bac09302e9077601b81dc86ff00a41bf438180520e020dcc027037106de01381b696fb00945be4b4f88222d3a56bc02915ad2e5e30786d48e3f15a42b985750006069438f88270ec92e561168276972704fc2978b9180ca0c9a1d2c3a50b912e3e02283e090072034401482d905a1b1a5c6c04502192e2e2ce83790cbd1e1e40f87868fff20bc3ff482d905a206a5c4c15b05e11d2e3a58070846708cc10c4afb87162bea5c3c6d7170b18d43744b8394d21f225c0c2f916d91c8e39180028f4b205c3d24b7f85f20bba5bec0a5026203320ddc18903752dee0c682ee96f30be4416c82f105a1ba25bbc22f05dd2dd652886c296e70e7c2594b7188e225ba5b7c2cf03662ac25b6c6830dd22dae534880695530de42cd465d8c621a2a329c6531551196e32d80650cb927f636b89fc96d31b5c4bb4b6783a60a9a5b2c5e30eb52d8e0ec82ae96c3176c1c586c30f3612a22c4c57f0b112d7e12a821896bb0cdc1534b5b8d76173c3628a510b5d2d66150829d0276032a5abc0d90551288651080290b3d204e40986b496ab06ac2ce4b538a12142c1ac83f696a315a42b589b28e97209c3a54b4f869a0fda5a6c5ab109a162a597c6bf165d2d2e36b863b0dcd2d26134868a8cab025c0488383071619525a3c5cd0b152d16322836b16871b9c54e84928f7f207c3df47eb903e1faa5a0c26906652cfe23d86b8967b15a43228ae696732ce43614b3b8d962ce640d882f105a2cde3f988ec966b0dac4724b3381520bc2598c6630df12cbe25185ab165b1fe43e64b2b950a1b2a594ca6b0d952c9e26786ca964b1af4591c70511e9202e406880a96431b0c5508492963f15dc0d985f90b3d2c7633688f111da02dc2f08b1b8c662c62242c011002a12121c2c8ed0c660e1458cc56b0b191d3e3a7807093cb27943614b178716129a58ac5eb0fe629ac3614ad9819e0412569c5f10d95287615e86c68fe71b5c31a86e68cab0f6c46843fd80b201541fe86fd0e1214ba296c6550c4d0ff629687f300ea01cc02b80550df20bbc17883fd023e004410c43fd89fa04741fe86b88a5b1bcc47085630e0a1c2447a87f300ee016402a86f90a5a2c5402c80550a5a235447c88f10a22025c048807700ea220c02b884308ce1adc5698a1d090213f446c82f70d7a13040c488ed0cf6197c56c83a70b6e16741bf83e2962b1ae41fe8363802604741b143fd80ee01d41fe867a962708641774b1185f21baa587c63511d92c3647c8b0b8dae23b2584ca3b10552bfe3328afb8ae216aa57cc31705dd2bc60cf8a36956b135c36a47f7903e1fda50fc0dd05a2042a4f1c4cd017e2b7c36449d781ba042a40ec4cd05861b1a3f9c55911c10ff644188430afa0ff23f4c5770d711ef650f87348f4709a40f7479b90aa20623c2c5f10d911d7610c82f68eb709a4341474d88d2124a39bc3510d711cd623484948e632ad42c6472f9462163230ac1d90b9116260ec85c486c70fdc28742e78b021ae216ec7370f3502de476856b032a02dc397875b0fea0e1447a836305ba23341738589118a067c46482a101621cc446082bf14c21852398c4e111c10b9e1c288f505ce0b344644615897a03c401e874c85cf067c16b88c485bb0e1447a861505ce0b74462819f119118561b1838511ea02dc39787f5032a23b42b58589118a067c55888c88b1302540488203041606fc2e586150c0623c450c88e886c70e1447a83630e0e2332229c9e30fd50d8e398838511ea02dc39787ab0eb606542c488f108a61cd446283630e991286166829c88a7114c4688363118a180c47486bf0eb90d8e0ce819706c5114e26b860111b21afc4744363897a238426984e111b2))) (q (ReplayFast.packedGroup 6 0x327e0048007000a0bfc38888108ddf19143774a5b833e17a452d4a9f953e1ba2645c029004e172c2ee8c8a80571e8439d802b017e0dba64ec2530431302e1828c0a99370b946144c998d8e325e3cd84a68f1f00a4011846109a20f8a395c029004e182c2d1430b817e1334420801913c6125c096840906161cac3c74c958bf22b12649c009000e001440a4c918a321b9a641cc8310b530a601280231851323e2188c8d867e0faa184c72b0f1e0c22563c5cb0052009c2ef85d5158d322e562886e991301040784c878716215a642c7491031320e26687d699030c841514c7f8992216a63ec899109d31b606780dd18d9100e20184050e9931ee09681290e6931e612d844f0d1531de1f1885b0992215a63ac491052509c6011802704e131ce23083e298e3179c0cf872f8e5e1b12637cc67102d09c6138820a98db308c42f4c6b8cea19cc0424c6980ba008c01382070416094413b4a5b86d628e414986af14b5319e012802317c9319628c8a0e93df0e2c2b889ee88770f7c21d83e298c7191400b4c618c321b5262fcbe1034206640608c5d86da0d9c5074c5b8e9220aa570c6bf15c127be33289ee9633068458c466180c601843304b2d8d7e129c59685ae98b3184c1f14c57871a0e3c4f44c5586460c940334c5385e208c417b4c518d02293c3624247848e06041084c4f83661672626c2690bda1a22625c2ff0566067c6224c4996ca2a344034c478606059419a4c118dd21b9c1818301080a3042622c7eb0f0e1634621c6b1051d310616682cb10fd30fe470800d00162032506c199141930f60df82a6987715bc13c878298730b341534ab185b62ac261bc553186b19dc37c4c3383a60b5c1034c31816609ec1484c2f8c2201141ef4a198ae22862616c5e70d8930ae006800f006930a60b8810c984f023c04483c3119d309623584f4945f133405f8a1d145e0a42611c4c1179530862ef891e983f20ac3ab84f295b70ad456d4c1d8bc62c6e0cf8b1a94b7296c24b4c1b8a8a15045e34c1990161a02538c08f011a1a2232bc65714e1305e5e9819f11c505a60a28168943f05c426a8a1e982b00c401684a6982715c43c14c1188aa014c3dc4a15942a2bba607c56b0c66162a5f9c57717e527d626889f4981b17b43624c0b8c921ba2604c575038216b2603c38b0779301623584928e8f1d1c0b3482989c620a2601c59d0b4218341bd4a9f953e0a42239c4730945300613286490d0519363268a0a97ff11a42514a978c022a5a417c4e3105d2ff626b89f4887710ec13a47638ec6141a5fdc5670b592fe624186b897ef00f41df476382b614323a3c7470ec52fd60ed85c897e717dc54b4bf18ade15b42068a0e97df2324005800f001a1f625f6c2d117551f6e2b485d30b1d147628e872b0fb52fae00687ce97d300344024be788a61ba223ac09b08ea1292399c01d00361ccc0784be581ba04225f1c47b09b62eca5f0c46f017212525efc43509452f761b6872497b702f405a8aef06ca1c8a236c46d08de1c8a5ecc35f0b3d2f5e2bb8ba3074628825eac0c101722bbc3a28a130e7e070401581ec97a7022404681f097a30dac2f484930d5e28e2122c245049607a25e7c3430f050d96236836509252f3626b83e2979711a42524bc981820a425e3c00f001600da5e2c03d03dd2f0e31384010c5d2f0601e83c2977f15dc2f9859c977b067c2c84bbb88862d3a56fcadf0d8d122614986af0912163a5dcc1890b412ede236846f142511e623c8726976b239c45587249767037425a4bb1838607044f44baf8b3e166c11d81b695ab2b542314bad84d20cba5d5c0dd0551071e0f881ef02f6071a5d4c7af15dd1f1e3e38818974f25c425f895e965f0e2c5974ba588920e9a5d1c5770bea17025d0c5770b351d663ac874491bb2374007800b001a1eca5cfc37100061e9a5cec36d0925244e23884a49223244c16082b71221244e48982bb12552e6e2a98555001d2e6621e844707c12d861e883d50d3d2b360ad811e93ab0b1401e81f0917b095412b81929173075c2e448b58bfa1702458c44307f122b622383ac91531b6436b8994914b199431248a196a218ec2c5489d8ad6162a441c883137618ec4d64899804e0094150489582ba0392449c9a512be133c482487f90fe2692447c57d0b81222e4ea89a0910f178c2f689ae8093024402448838c6a19144d5487f9302131c482486381c20aa2421c039006e1722413c189104d20f62f686bd0d8920e6150829f047206e2417c6010da920a630686d4904f08bc0db481f8d762d821c2c5df0709005e43b8016902f217c40b481590b62052409c8531025204643f8810901b219c406480590f620123f2c8730fc91f8642b87e08fb3213c3ec47d7908e1f5a3e9c86f0fa51f4643587d08f9f212c3e747b390c61eca042c84301091e5642187948067008c01941bb804e06ea025c24f15990126011804a808f008c023404380460122015c089005500fe044803e80830224021402b8056010201fc02b007d010e0158042810b20f4042400f801e0212006c00d0109002e0058084802f22d400b4817913a005a40ac899002d204e4498016902322f400b480d914a005a402c8b9002d1f9645880168fc3225400b47d9911e005a3ebc887002d1f4e45680168fa322a400b47cf9116005a3d9c8a1002d1e56441801680f7) (q (ReplayFast.packedGroup 6 0x213c34cc30d0535193e0118a1f1852137c34c43b38b9212c437c43b18d1e1be21a2c0dd09aa2a42132c4c114f107e615382af05a203920bdc71110cd02ce26e886680bb017405986fb10f5017e2b385ad05de2de43fa405d816621ec02e870310ed01760048005000e02cc43d867d00ba17d43e985cb02f61f3c4088ca900be1f6443986650dae060c3838812830709a417f8b6c80bf0094013873880bb0174014805f004e197c2d1417b85ae183c0a1c70718d102ce0148027016621bc2bb85a10c622b142fb88570012001c00285f3002e05ec3e78c8b04ca198c2dc82a7055e033c0c18009000e001463f86cb1042208c4058a890d0609a440981f905a2050c3ec426584ca00a401380b310de15dc2d08ac50bee17cc0bd86c100ba0024003805f05ee0bc432f821906220c5c04182530b92096c1d34265816621bc2bb86b90df2016c0028501159902ce0048007000a05ec3e7818319161b0401480250046009c2d286bb0166214c132801704d21b14410882510161fe416e83450c6216842d185670c3e21cc1d786650c6e1a242d585ad089e10a41c181bf03860f6c1d882f905460a9c157810105d50ec6420883b066a0cbc0a38a00868b0024003800502f61f3c64581830d761b14410880b0166214c132801704d21c8c341427183ba0aba132c70910cd097e36b86ea84b70a9c15780dd05d5050e3eb803d01e202fc40a40b381661c2c43b40b38e561aec0048007000a05ec3e78183181a20843fc8c8b01660d142d540b381660ec41c184bd0052008c0048007000a113c1d983db0fc102ce0048007000a02cc43986d704b502ce0048007000a1c8c1d8844f0012001c002817b0f9e322c35d818303f21f6460688210ff230244118a891016206c3ff867d0b4a1b04014802704e21a0c132825f0166167c35c861f02860d162b887e48287119c420883b0052008c00c80050b5616b43c18383037e09ec1ed82a7055e0b44256885f01ca050c62b40b3981220ec0048007003200142b385ab0b5a21cc0df81e30c4e189415382af048e0d1416880cf0efa1c9c3eb80b301e109c60048007000a09c21d8c6bb0012001c002817b0f9e060c6458c5104e332a412dc701102107e60128027058e0a820c1c2b1057631f20bdc007001200140bd8813059e09c400b8ac7192a1f4c35d864f0d862084405825b0c22206442a86c110b60ec434c8bab0d8200240028007192a1f4c35d817b10260b3c32781830fb209c400b8ac70d862084405825b0c22216c1d888570ff2206c52c87d709da02fc15e81f88d33216c42b80250046217c27584e508d20e2c0b88ad9094d0ec60038005001232543e986bb02f6204c3278271002e2b1c361881910aa208440582cf004a008c1d8884718ce042442f80cf0d3211a464384a68763001c004800502f6204c13880170762219a138c2cf0c1609c21d8c007001200140bd88130c9e060c3ec8c950fa61aec50e88210ff2202c40d8a59057a02fc1678ac70d32215c12d81f98e5607e46548717102107e616786bb0046009c0fc8203037e16b462885b10d5e0ec424b472b8012001c00287238cca1f920fcc1f9159d096e0048005000e32543e980290046009c2d1820b0c62096c43986650d051a660148023004e18442d1820b07c618c463c464f859e00240038005097a09246338c82849312f40048007000a217c40684c71936211a0bdc007000a00240c187d9192a1f4c35d82b702f6092416a828f8fae133440a4249800e001400481830fb232543e986bb056e05ec25e80290046009c124872b0c16082c34c8c768493001c002800903061f641958c950fa61aec15b817b18fe31a430887e083070094013818185920a820bdc009000a001c64a87d3004a009c363881b10422a543ff87f903020be415187d905fe0bec17e881110e615c40c18017158e19940bd85ac8307193c395417b837e002400280070fa621cc2b885830e460a3c0c1817b05260024003800504910a3e0ef828f0eda0712391c05d000e08fc589428f837e0014004800703be210400c87670ef6282c0d2824717861ab41498249854e216c16a80bf0fad0606363882505ba20843fc881b152a00240028007192a1f4c0ef8583107600a400c8027030218c42d085a30e56159c2e58611002e21cc42b8ca90c72199440885ab0b5a0e1c65787d9196e09240e2876d0ece1c8c0d2827b051d09261248cb4996f060c0bd828e996b090c19741818d8e20843fc880b10361ffc1958009000a001c64a87d303be32d400b8ac7196e20444398cb90cca15c434186270b5a09841338181038a1dbc3be8246992b00a40138c94997300240038005002e1ab465787d910b628bc42382d5055231a45b380dd0c221f4c42f87c310ad32de0048007000a20b436b87e4996b002400380050e56193c43988110dae20b2659c64519630dac57486af092d32a60048007000a32a2657c025004e2bf2656c2f90012001c0028cab8e421f92654c6350fc911b636b8c12886b210441d80190b5e16b421a89e714160db43ed858b032e1034236849301da12623acc5150db21baa061c7590185329e23585150929066e17d819b051d028605c80a0994b17fc2e147978f2e29a456e4bc985fa2f225f8c841107600643a6859117e2163a639c0290046185c6394ca385fe28ba650c25505ed) (ReplayFast.packedGroup 6 0x3be1a4805b10be11a402e886b0012001c00287cf0ba615a43a088210ff2206442a8a41104a0b744118a890eea206c52c8a8d0d7e1db44298143038607041f78bcb01de058c0a880f303c60cca077c1c303820fbc234805d10d6174c420883b0032279c62b879f016a1cd424b843501de0db40f081650a3e193451b43ef908220ec00c87388693016c42f846900ba21ac0048007000a1f3c2e985690e8220843fc881910aa290440d8a8d10461afc0a18841107600642538b5b0b56034c06881c31762279c1b383490f3a162c200862307dd10d602e886b08d2125c1b386bf0ba615a4420883b003203c407a80d301a205945d881ed03de067412e843484e3002400280070fae016c42f87cf0eda214c042814300ba21ac3ec82eb017e096c3d5872b0fc21374138472b8ba60e2c1b58bf684e3050c3b688530012001c00287cf0fb21f5c05f825b100e1eac04282eb00b6217c02e886b0ba609c400b82690b4a113c34586450df620422d2c02900461b3c1f142718052008c3958c588337096c015c40b06ce00ac1b2819a84b70174435819f151a2a5457887db052a0a4c11482fd10e5016e02d8009000e00143e785a50a9a09c437c866318d6005c12d886688b72d7c177425b8eda214c02e886b0012001c00287050dfe201440887410c8a20844058b6480b7001400480070f661694042814300b609c408f845b04b6213c1668caf100a204435d86d914fe20b212dc009000e00143e7805d10d6096c52b8af088b7001402d85a504e2047c00480070f66017443587cf0ba602140a1845b0fb2096c3c58a9514ba206c365887b05b21f5c42d80bf194e05ee0bd881088b70014004800700ba21ac657845a84b7002400380050f9e02140a1805d10d609fc0cf825b05b21f5c42d80bf156d21ce02e886b10820064205878f86ce0d94577425b8eda1694003825b03ba094c17b476d80ba21ac2b4808502860024003800505a60b1c16788050fb21f3c35d876d18e109c6003807f01c609c23bec0e3055d116e22d88108edb01744358009000e001438088110e16318a39cc0d301a2315a042c0850e1a219a38bc5151641116e31d87e4880f067c52d86b114710d9641d801904f609e45094085804a009c04288570e721c5a042c8530012001c002877b100a0d94042801718d21f3c0a1805d10d6177c36588211016206442a885b080e217c35e846908b600240038005002e09a402e886b0bbe00a4011876c880f00240038005002e09a402e886b0bbe00a401184070edb0f74227876d0d15101e02e886b0012001c0028383073a1f4c15381bf16b502161b280250012001c0028027080e0a6c3ec8085102e1ce43f0878f10cd1ce61b28009000e00143bd880510b6214c0a1805d10d6008c01385e506d61b2c40d8a8d14b22a54500884b040e074c3e9856915d228e40cc81a1093602fc3be8846810b101c00380050012009c012829b0fb20d943bd880500ba21ac42d88530286008c2348265103620645468a59152a215404288570bca2804425820703a61f4c1c58872810b216c0048007000a1dec402814304ca206442a84690d7a0d94042845b8706298425340858012001c00288050d7a127442d8029004a008c1ee83df08c2116c2748739020a036463680850a62285633a86f890e71af40a1805d10d6129c5ad80cf15011cae02e886b089e118442b836b180d101e37e84068e4718ec4394407800a001c00488110ef6201402e886b0e56206c5348cac86cb009401383650e2d0efe35086ab0dbe2c821c3cae90d521ba21b2c1430012001c002877b100a172c36588210f5a1dd440d8a9514b22a3402e886b10b6214c41d80190e4621dc50a884b0c2e17fc42b87d306d615a42c58a39044e066424d80b9017e03041c38407081a0d941e18a130e7600fa1c3c841107600645058aef0e7a284c01f8387077d126e54a8a59108220ec00c849709361acc5db840d17922bba50ac5cb00ba21ac420883b0012001c00c8005033e28043f085fd0fa62bc43ed836d06ce066c13d827914261c9c015829505f60bf43a2402b80ba21ac1b3836d033e210441d8019017e00ac5ea822303e1066e02e886b033e210441d80190526066c05f8bd494030174435819f108220ec00c836b14722f445de86af0d6215bc2b6840d092e2f240cd8a148e47050c0048007000a1dec40285cb0d96206c546805d10d61c8c3e7889996361f92391c1430012001c002877b100a172c36588210ff22d9c3e982a70d76017443585690012001c00281bf0e4616b23bdc70510cd1cae0a1805d10d61b2c3a085e70e5621ba39cc0fd0551050e0048007000a050c40a464f89b6319a0a1c007000a0024158864f10f622643ec877b10a60acc15a884b108e1ce43e981430efa18643f0477d80ba21ac2e8856905520a9c06780dd037e217c234838b16591dee327870710f5050e158870302851db631987e48e73008c01386031865193e327805d10d61d0443782b10012001c0028b6705521f3c2f382c50d86211c35e80dd102d193e433864f10311c4606e84d5096d193e42a82b1004a00240038005004e193c437873916ce1f3c15d87108ecf11a425347398562214c160872b96ce212a327c2b1004a009c3278853056e1c5e150884e8c9f1aec36082b1004a00240038005004e193c3eb82bd0e23)))) (q (q (ReplayFast.packedGroup 6 0x217c0048007000a130c40a4025804621ec1588009000e001432787d7056a219c38c881280470ac425e8025004600240038005056e0aec15e88131096211c5f282488053006425e8029004a008c0048007000a324c3bd88050992133426087e1108e219c40b80dd020e0174437839d0972157c1ed405d80ba21ac0048007000a1dec40280191926133442384bd0982205c63382d50f9e179c0cf802310ce287c42986bb0d8a206c546825b091e1f6a013c4bd0012001c00284cb097e31bc4234019800a0024003805d10d6021400c884705961f6416a87cf033e0b4442982d9100a050c2f386cb103629a4546802710ee1bf440882ff0e4602ca013c0050012001c02e886b010a006442382cb0fb20b543e782d9100a050c2f386cb10362a3444c40198032213c6578019109e009401380ef05f20a8a077c005000e00244088143010a006442782cd100a017443582c90f9e179c365881b14d232aa059c6e90d52163200cc009000e001400c881480570564072401980ba21ac04281430012001c00280bf0032204c16982cf100a1f3c2f3819f0d96206c5468a59152a0ae414982950d621acc2c6849504521b941854019817e0174435827f01ce00ac4378085028600a40118009000e0014195801901d61e2454a8a23103605943e782eb02f6068443387e109ba18041f184610386005a00cc32b017e0174435827f01ce02140a188410012001c00c800501de077c0cf82eb01661f043e28a230f1a0a4c14a86b105fa0bfc408819b00ba21ac2c785e30e1e21da059c143005621bc05f80ef0656021413f80e703be0bac0bd80b3092d06862f4836b0fda101a0bdc05d10d6067c0048007000a1acc2348293102e1e240d08a2314b6215a059c05d10d603bc195808504fe039c0ef82eb0012001c002836b0fc202cc05f805d10d6050c077819f005621bc195808504fe039c0ef82eb06da0d9c0048005000e0dac3f0860102f60a4c3c48a230052008c1f181c310ee118443341c380ba21ac0048007000a178c44c41a18c0200a4011839d09ae0f7a0bdc8410012001c00c80050d660d9424a8aef0a3605ea0cdc36d0f1d03be015886f010a050c0048007000a212c16b880502ca206c4118a8901dd05960048007000a021416b8805005621bc0e9814300ba21ac36582650b96177c2f2881710ee1f841ce8a4281df212c05f805d10d600a40118009000e001452c8a9502ca0a4c5e4819903360db41b583670fc203bc3028817073a0f7c26888668337296454681d300ba21ac01480230012001c0028027092e126c35784690b162ba440b85cb0bbe1f841ce820507ba21dc34985c6805700140048007010a00ac16487d90eda214c16b88050d760b543eb885b00ba21ac0a181df0e82206c52c882315122a5405f80eb02ca328c00280070012204437f886682cb02fc02e886b10820064359849706da0dac1b383650e762bbc020816501e903be420883b00322bbc5058a130e7a034464440eb85f6068414a405b875212ea015c8670012001c002802b0f66205402e886b0012001c00287cf0ba61db44298085028603ac02d87f114461e3441086cb10f60b3416c87d90fae067c05f8c9f052903ae02e886b0ba61db442980850286002400380050ee21dd441086cb10f60b3416c87d90fae02fc12d405b80ba21ac02d885f08e21afc0048007000a1f3c2e9876d10a615a4042814301de1f5c0f1819f032e213c16688050e82206c41088191046209452c87f910aa2a2416e8a410336070c5ad85ad01d6329c657881081d7017443585d3108220ec00c80b518ae097412681ef01d60cca0e1c05d10d6065c0ce8841107600640e181e113ce1d2c21a80bd17b6144c50541e38012001400380ef0fae0174435805b10be11c435f87cf0ba61db44298569010a050c420883b00321f6c51c83670fc2078c43d82cd09ba1f642d280bf089e118412d80170f921fd440382691482066c0f48689176216a406884a683c701744358009000e00143e787db06ce0db42e98569147203bc3eb805b10be11c435f876d10a6050c420883b00321d0440d8821103229643fc88551482066c0f285ad0802078c122873513ce145c50541e580b6217c35f805d10d61d0440c8855033611c40048007000a1f3c2e9856910421fe4520880b103629643b68853108220ec00c81c317621d2c05a80d10f6a329c2538455102216a462686fd10ed066e069819a83c702d405e81ed03d203a40f2819b8a6a2f2a077c05d10d6016c42f86bf0012001c00287cf0ba61db44298569010a050c16c82cb100a1f643a08c71033e206c3ed8a39152a066a015c05b10be1afc02e886b0012001c00287cf0ba61db44298569010a050c42d80ef05b20b2c40287d90e8231c40cf881b10422a3454a825b0eea1f6c51c802a81df016c42f846900ba21ac27786bf0012001c00287cf0ba61db44298569010a050c3eb8271059a20143a0881b104220645468a590eea1fe442a8a41069203bc2d681e301a6034428f83ef032e07b40f480e904d2079439a88770a361c4c408451f8cd61c2443b41e380ba21ac0048007000a1f3c2e9808504e20b344028741104213bc3eb80ef00b6217c35f85690ff216b4331881910aa078c5e5440184c606740f441e580ba21ac420883b0032098c12e81e517ba2fc20f1c5310df1) (q (ReplayFast.packedGroup 6 0x21c41f87090a7a23c42b284eb075e194c505873d0c9e034c0b184a501e605445a080408ca70c04324882c8c9f01cc03a807711ba14f402d8881010e1edc3ef89e708aa14dc13084a307062cc46268689118a172c2ea89db11d1193605f82948bf70dc4393809f092d16a61c7842911d2313452f88c4867b10dc5ef42898906289a114c1ad054503a637f8b0c80b31bfc47c8b0b15ca015459288c100b21c3438288cd103a23d202cc05508d2230426186ff11f2016c043883f1036208440c8a5914d21dd442a849509262bac37586e7017a0d7c20588c9045218c4322805311ca1e9c2d0859b032a06cc2e588c5164a1c3438288cd11ea0afc13489d503e20dc4074833d094d015e32285df13c9015659188c100aa239457188d90a86133402b83fd11b2025c049856509a223442f286cb10362a3452c8a69099a1bfc47c87090e1a23c4466864519662ba437486e70ada15bc18085190bf5015e1fe88d90dfe23e404b809300ea01cc03b86a10d521b6436388dd103614e43848a8d0aca23c4268864515d2234202ac3fd11b2025c049864d11a2230402a85a900e601d403b805711ba236423d805b0d71015e26686ff11f2145438488f10bd62cea02ac0591182133446c864f0ca6015437f88f90e122c3c478405585f21bfc47c805b00ae01543748831150a1c2438686cb11e20c9c2e585ed0511194e46c86ff11f2016c03a807300ee1b6459f88dc8c9f230415882bd058a232446281b310c6050a02cc05915c9193626886238a86159202cc05700b21bfc33e865e8b67032c15145a991820ac415e82c51192295446245a586020cba24dc42b086e1a02239c5eb0d8510062fc89da870b09a419a4357890a28ca1a4c34f0d710a2662788c485030a84051814284430d5c1d44105855e07ec15440d78d8628c42c740c38d7613145ba87c280b7016c47c86ff11c1016e1fe805a816f047417a405b812e024c1c2805b0801025631d858c80b70e1435b807500e601dc02c84bd016e15e41fb850711ba016c46c809511aa230423885790af61e5404c88ed0dae126c47a857711d21aec043883f0a2a035c08286c715be206c52c8a6908da1d343ac86e7081631ec14486430185041604980910562035408240d78a2a126c47a856700ea01cc03b80b1018a329c56f8bef0f760d241408748812b016c05b849b11ea025404880e701ae0ac415e82c5119223140d9820b0c2213aa06bc07300ea01dc35b838500b202dc2bc83f70a0e237425e80d680b701cc03a80770d6e0e1402c80b70af20fdc28388dd0aee15ec3ca84bd00b6230411080d781ae2352110c5790af61e542bb849b11ea1adc04a809100ee0ac415e82c51192231407081b30976082c30883a881af11ac28a88ed0dae126c47a857711d21aec2b38097012a1b1c56f881b104202c405f8a5914d21fe446484930eb21b9c3f9840b05f208a431888f1054616540d9869f118a198c2ee8c090b560cf42fd405b8d6e136406b805a816f088447284bd093623d42b388ed016e18ec398858d0d76288c474883308e61c82110c8e5093623d42e585df0b9e23c411088e8870b1b741c28b0300ae016432f42218aee08821c2c5a9070a2c0c4784385812e02441c288d50b4a23441f183db06ae16cc57988ac8b4b17a424d88f5099216922f4c07500e601dc28a88e10a7a23722d2c49b11ea17ac59b8831150a1b0c35e8af4870b12f424d88f500ea01cc03b805915e6236435e838511ca15dc2bc857b11d223b41fb87950baa1694361853d1036237446a8a690a2a1fca1c2c49b11ea2bcc46c86bd097a177c361881b151a0e122d4caf30b5111de32284770b1516a602c8513093623d446c86bd06a20d7c2988567012e024403a807300ee15dc2bd859311d222b44768b4f0f2a16a447886650baa169429e88dd08e217a446883e111aa12f438b45e9898a2cba2d2c6b700e601dc2d245a9812e025437b869e8b4b11e42ab455f8c6a2d0a28fc7f70b55144e1a8837e89bb178412e449b8e0a238223cc11d0a1911de51188330dcd11ce02b857f00ea08645bf44358cc62c3c3414433812a02440e982d50411101e17f8a9e84fb1ca413e44018aca23821f7c3ef026227fa1f7c2c7053d0d96319862486931bac41887bf150a1ad424a82850d8d0b4e00980ca82770a8414e813b05a50cae14e830b86260c5403342fb8af60a8414e859d0b3e04ec20f82d3847a019a113c36109220a54148822702fa09ec50742b989862baa147c269107a293c341427186b622c212ec63315cd096e210813f00cd092623b8478848b132465841ed93b228c43a141e5815622520f1c6651275029e15080a702850786133872483870cf42394005800a31520d0c005183506760028c2a8337001432b4197800a2f1a03dc00500f501e60028078806b001401a407d800a01f201bc005006d00e6002803882f700144214165800a194a0a1c00516b103be0028a1a8167001451a4067800a019a042cc5f0e69017660c8820805308dc13b40278c8a28da012c36d06ce2832011c4a70866129200cc19d032e283a004c005006e00d415740079542125a002c009000e001400c8023109e009416682cb051e2012012cc7d0047006425e8009000e001401482b1004621ec012884710b6009c3f088671852214c159884b18e618646344025804a) (ReplayFast.packedGroup 6 0xda0afc16b01b2057a4f2c1ab0b3d276e2e18ba50b8922e635d85711171275e2e485c30bee0e9a4eac6f511f30c6c18c806691eb1bfc4c04895854e1be415782d5112923c62b587210c7614b2476c6b70cee1be422385c891d3151c61a425b84b6247c2ee89a884b7173c2f389208047008c12d413b804604ea195c02306550bee01182fa800b008c00241a1804606820cec0230339066e011819a801b008c006400b8046002a007c023001d23960118b9a82cb008c0b240ef804603ba470c023140d02ce01180b2808f008c02340438046010a033c02300cd23762348c8504c923662fe866f11ab0e6c2e348d18046065c005800f001a00e42e348cd8ad2173c2c548c985aa275a462c4c10d8523062628b16917332144ee40958ad60252458c2f70266047a44cc2d5175522062bf857d100921ee2bc857b100921de011800f17d121ce01181b3189e167c20f813a88e71324239430b80460c2a437c0230902019c07783f30a0d21ae011800f17d5219e5b5868090bf1aec4fd485b85de095437c472f8bbe1cba42bc0e1055d214e0d588bc909f01fc04183a71097004c07248478cf21be2421c30104ce0cba420c04509d120fe55086c8907b202c341483b841a189a408c1db0b851fb64fe820d05ed026604c8a128fc708e417745d186d60e2c2e88b4c8fc3316c37347df80c214ba3e2c5d10b9a259a3e1c023001606723e0c569168d078e49e81e312711ece4b88515131d0f2e1e583cd08451eae20983f68873085c1774419881e143c2838135083214ba207c439081e09d23cfcad70a1e141c09a841d0a5d1e560e782a682ef05d40bb8137008a04223c7c023001a003c00588108f1b0f7c1f0841706fd1e262a389808ef7095c0cbc023032d1dc601185551736003400580088edb0af4517472b8bea1caa013c5cd004d18fe31f8b188a57008c09880668a5314a4031852a8e7f19145b6455f8dae157a00cc01f00311cf635e8c98804b007c012473b8062315a39cc02f1761030e2ed80c28e5b0aec638472b97e62f5a394c86d17690d962b583648e47175c4f744dd8ad6137238cc4c10e691c5e35e8c228e1f15fc45c46b180460034005800f10251a4e55f864e805702a4015465785e20abc0ac8b3301c919561068b7e8c9f008c005800f001a05ea311c2d905aa246435e8926832f00340cb4023804623822f4c2d9105116a600881ad0285127e26d82e30da9114606e82cb055510d614082a888670c9c5bd82a687fb119c35c43bd85be0a821c4c6e905f20b2414e436985d21b5219ec5f50da906e60c481b8866302c414d432d88f62932113c1cb054d078653f8290817b0b0c05e80730d562b7a073c3170de9026e2ef856b0c661cc204bc66d1575024e2b485ac812318ec2b587210b1a0be40ca829c810f13c431240238046235203bc469164101ce181805b8a361baa020c51906d2124a01fc2d90da9008e01186ff11f2016c04b80930e121c3438288f1119a23d42d483fd08d22c9404885110bd2159426f88d10bd61b0c40d882110322a344058855008223a401f84a7070601cc13488c503a617142e485f9163a239201fc6ff11f202442f48b31007d01d613081e0807f010447485a90dfe23e401183fd164a1c1447a870911e2024c0488511012e17a42b284df11a217ac361882505ba206442a88210f5a202c40d8a8d0a2a146428d84690e1a2334073805b010e20fc02a8aef0e8a1f7439f803f09460e0c1c48075029a051403b8269118a10cc2fc81d311ca2c742e440778d061b9419840758dfe23e444080870e960984039c4350df100fe2f5814f093e14dc22883c1189a00fa02ac64904ce1a0a020c5a90dfe23e401183fd164a1c1447a870911e2024c0488511012e17a42b284df11a217ac361881910aa20843fc87ad1036296428a84690e1a2334440883f07162b84253814f00aa16ac03985750ae6125c1de809b0856000c0204073871617ac36188211032215423484a7019e206c4058a9500e501564408087067a19ac02a40738bd601cc03a80770bd2146428d8881010e20fc19688c504d20b0437c82a90cc60b2c3418bef0dca089a196c2d50551024601183fd164a11a42d4870511ea1c2447886ff11f2188c1af832d0c9e23a42ea80908c9f193c46284330c0a17e459a88d08c9f17b459c432d80460ff459285a90e0a23d438488f10dfe23e426f832d11a10ff646c84d507f9188e2d4870511ea1c24478802308d22c9459085cb0baa17b44748433118916a638288f5097a13041fe409181221b0a1fec097012623641fe86228123206442a881b14b21aec04980910982195439a84a70162033c083432d962a23b2074c59b0b42080430f4059831a0bda011cb2311822b8c01140558e5a01063f185368047015437f88f91182130c53c881910aa1b04074807300ea01dc02c851511ba146428d8511164a11a424e80970126021c41f870d119a193c01180cf0e1214f447885650ca613ac505873d0082195c40c88550046033c19e882110160bfc37288c90d0e16a421584a280830ebc2618269118a01041968657961e20b2196c32d098629e44118a8901ea02fc53388c88c9f015437f88f91182130c53c870d119a209416e88231512206442a882110161b04074807300ea01dc02c851511ba146428d8511164a11a424e80970126))) (q (ReplayFast.packedGroup 6 0x1c344a782ff05222a7c3c58a950c622974544881b092a125c65380f10d9614441af85871326172c1dc89a908f6141c4b185a309a206ac259835300691f4e2a1899e8ebb1aec37f899e8c471af435d81e1130a188c3e9801311aa205c11a85550eb9205e1d4855314ad1f4e35d81e10c46258c26486bd130a1b0435386a1102e01fc2aa88f50fa620f423e834b096a1df4154889903ea0b3c0fd890709da253c05f86ff13720bfc54f82910c622a542d1881b1352179436548f583961df240bc6bb03c223d435e86bb03c2261440b8a35839e0aba40bc00f073e2392311c6bb03c2205c31188f58fa6072c15746238d7a1aec0f0898508fe235447a85550c4612d247ac00b07321d7246ac1cf10ad205e35e86bb130a11f41ca84b70c4713444cf41e183a60abc35e81e10b12074c30288d50c4619e43c4866d1312261c06c8901017e2b3c4a38407131a1af447a44078d4e1a84203462383a6078430288d50d7a16240ef86a70d42171c2e183970afe205c4c38a350f12286c5678623128e240405f89810e121bfc4c4898d080f18d42034a3581be0aba46ac67711a9162630281d3073a16241d941e183a61af43538a4d12b6132453f82af02b2036406f8901146a02fc53381e094ff293435e895b0992074c0ef86a7055e0a9c50686231202039405f8013015229fc0f0c9890bd61b2c40d8a9503c129fe2ff85c7074e111c37c4a7981b20ab2533c66d1949293641d81d30efa0e9433c857f0b920abc258884691fb0e8c01c486d81c6283241dc1d307651d7611a855300150ece3be82af10ae283451a83b30069124626684c911f910062bb840087670e8c2e4423581c211fc25d41e98d760ecc11a80e314c60abc0f4894f112628a20f4c3b3046a038c15482c905620abc0df855500fe1d7413f86bb0d4220ec2488a4d0df2198c449890710da239c49081dd136a25d42f6826902f21334365881b104229a4405877500e6300434181e90c8e19140d38a618ed21d12526c5551372224c37c449181c60aa416482af0aaa1be424888938aaa038c03f8b630b7e239425d847f00f120ee1d9823501c615543ae86bb0d821c2441d84bd112612e41ce899e90770ecc11a85550dfa038c15482c905620abc03f86bb0df219b4346868f03ba26e40c78b7b030e063417c859d05ee096c08d8b29149908d635e823511ea263211ac3b30d7a1aec4c28a551076251c53182c702aa0a9c18683390e1609cc11a829c90771af41d986bb130a295448c883b0df215244c0483b8d7a1aec4c286a30d42198c3368987131217b431a826916da1a0c17c88070ffe20ec1774a5585922d9a1d2c1d90afe003433b83a491b304e40b9483d91ca12ec23f87d28f13003c005800d102d0ece1d982a905920ac41578a630eba1e2441e81db11d2065a41ec6bb0d7a241c4c2894f1242150c37f89751372133438486f9136a198c2f682690d9626cc410863510791e261d982af0d761af43c4899f03b6065c2a989808f130ecc15482c9055e298c3c481db186a065a3c4c6c109221be438e86730ef5124637c825703ba063457c43b38d760ecc4cf878901c2150c24886f90cea19cc0ce44918eba1aec1d989070f12033c4da8491097a13444b185eb0dfe26e452a8921058a289c59380b1103629a446c81950d420a8c17c8a5b970a26ca46cc5eb058a2c9c4108775007a23640f881bf04d20a9c163894e94ab1aec1d989b50f121d740708491097a134437f89b912ea258c25685430d4a1a841648a2f054e06740e58035028606cc4d48b450a2214544c983f50a0d124635d83b3136a1e243ae89070922295435d8543073225d426684b308f6264c22c86a50dfe1c344dc89b3129e145416187f30abe20c41af8a8507b2172c3654a558d760ecc4da87890a861f0c37f8a2f137224842f6870d129e09a437c8663136618d452a8b6b0d05295635086e905f2216a248c6bb076626d43ae89070f121a8c4b185eb14aa26a424887c30dfe28bc4dc89210c8a0b14593881b151a2ba44ba44918d7626d42a180e10922248416482a7039600d423e8b7294af112437c4a558eba1aec1d98963136a1e242488921059206cc14044918eba1aec48380cf007a0b142f584cf0a861aec37f89b9144e2c9c40d8821104629a43d68a8901e605844d987f30a2215944ba844f09222f02517c2c90f290ece3c480e1141a28bc51a83b2949b1a843d986ea948725844b5872112c928d62bf857d006928be3c480e103b630dc0ce4a27858a00f43658a8b01e12366162803d154e1b2a3c4c6bb0d7a261450687890b9628d44ad88d9130615dc2e181db0d25236651a895b0bce177c48c89890592074c46c8a1b0f851e263ae86bd12021e244a382c3144e039405586bb130a1a8447a898d1302290c3f48709130626243228a2f0dcd290e29e8a3992fe14544b64789944e1af435d8985058e286c3c487c2946b172c2f285f1130624642bb82c910e528be4b68831099a2caa513c6bd0d76261450686f89437076c1534a0d8cee19e43e148e591ca11f425d475d8d761af416582a705522eac06c80d5130a076c0ec81970cee1be42a78a0d06260c5408f875c941b0bbc178811f00c20862139c25104e5281e09a82f0940313042348c97118927f62668a1c93f7145427b431d863e0c7403349ef859204ea4f3c2a70396) (q (ReplayFast.packedGroup 6 0x1eec51d8855094e2cd444c4ae590621fdc50c4ad98b3214ac23c80e715b22efc2fb85f906f6018c03285b311d129fe53f800c91d3172c358871c90d7154400646b188f214f4474850b0df2211c08d8663001a21ac3c786b10fca005c10c82690dae18d45c082ee95b32b64558c70915c916ce1868ab10b652b9659d85930d722b941d8854f0a02285c61f4ad98a5611e40738ad90c3e16641bd806310760be420b85cb16d6241c5d289c9134a1b0c40d8a6916b726844d386d716b52e96295861f0b322dbc29e850b0aca046c0b983bd01ee04125cdc9bd12ee2a440034ad98b320de418582f1022e2c32295c41115ae0c2c2cc82ef05e22bac08e852b042a2b625a8cb5101c92e2659782a896ff0b3415086b9031620e25bccba713012dd6151829d05c6032a2dbca4d0b6e2c025b9c94515ea251a5b5ca4d160211241d44b5f92fa2bd44c642ad88f614e42834127824e0cd20cbc1970f860ab25adcb8513452d6631a8682815302a401a4b5182ba05642854b4d8a1214342a78b4e9687267c3aa895e8d131be4593850a84471a241118680968325c44c0893514ea2412480c4c7131625ec261890c898f24044b684c711fd1c7e17f80550e3e310a59dc55107612ce60ea82ae966f26e44c6881f12d52cd64d08a19133d22f645e8aa096431e6c5e54a6194c2068a095c00702562c82327c64f0e1e05ea597c0a300692cae0ce8abb839e0a9c15782d515752ca637c8507164f11145a740f1855e0a9c0788034964b0abc15382cb03c92c8e15482a7006a07543e14b1d83b60aba0cec00b033a065c15747ef8d86001c40d8469151a260c4c688a1130d1a762a7855114b914ee2c08191001a063c33a869d04b1113629d844c8fa7143c09a852e80ef1fbc03b897312f625e43a1897680ef1fbc3e9807715ea26f460789c0961326f44b489b71382262c4e287f316121c8a526c54d14992c6e4de8927136e27044aa893f16331b5c31a8b178cca060a57ac46915e9148e2918066962b18d444c4b0f927a1fcc49d4b0d85460a74585c2cb019504f609e813f05452c0e4df896b131a26e439189c292031334260890095eb13045904af3924e270449f858912a929760078c3e80ef25cc03b89ae8fdf1fbc5118a5d10421b0c4bd874d13152bae18582a295cf0a2456c85068887002c2218479890611e21a6c411069a0dea1cfc4b5073e2932528ca511431256e4ad82b71289211614082aa8e671ccc4224ae58902120c4064ae38076269256ccb4f069a01f2566c2c710712b1e01d863b10590e7e070839f00712afe1a583a6957702a4072495b918a13244ad4ab78a9e141c553c481090601f2550c481090601ea54fc8830dd12a6e4be88c513192a464b284c912ed0e061e9841707012a2e1e4834b06f924de4a682ff126d2a064b589bf1372263406189c294f3220c53c89b094ff085c0c94a79937e18cc4e149cd939a2692496c939126224ec391892c800f001c36141378212042c09b80cc94cf15c42d649078076241c4c54a5b92f211a44c44a5792ee15c44ba4a4d88f612ca483c03b0d7e26da47ac54f0a15239636189b68ebb153c339875c91ab0b8414e4899936a0e2c4b3483d96a226ac2b889a890770a7415182df0195205e2b580d68fa7262c4c189890e86261a3c9c98112e2130c482478b927224c449f893d1276030c496478993ee252a3aec37f06fa105c1e4844c87a30f4420b837a8e8f0ac415546f782b20bda35ec9b90a2a264a35dc03b0b9e024c52886c48d4b189c3ff87f48d471d34249846b12fd188e0d7829a8c431e4c19443b98b92171c2bb862083d315dc2fc85c283c30b045d640ed95ae0f7201dc6bd0076078407640f181aa0baa076c6bd007626041dc86bd01e200ec48c89890bda07a449882bb1136235c35386a10c461be42a38789047e1bfc386898d128e0bfc13486a313ee060c54f8831106620dc542880b05ba1b2c5a4832f066a10b409280ed028e1d1a351c635130d188e2a486f887731af4078803b123226242f681e912621a84331898707721bfc386898d128e162631a81828b0f30743198c48891b056c17b8b89046308c410c43b98d7a260401dc03b04bb09742a986f70ee2076c15783b309621c3a12ec25d046a1be42df885684bb1be4423886d16c623f44728037055d00ee35d803b136a1c244cf403b8d7600ec4a7870d133d00ee35d81e912721d744dc86a105fe00ec4188a5a807707a435d89390eba26e417f80f1124217b401d82bb0d4e1e1c54282910d9612344ba403b8d76267c01d86ff137100ee35d899f03d224e4350803b103629a456e870d129d00ee35d899f03d224e4078892105761af44c286a70d421c244da85ed0d9612f412e890701ba1c344a782ff15ba09a441888370ee61e1c16e8291066a02c40b082af020e06fc01d81ee84bb24e449082bb0d9613344ba40f18d7609740788974874b0b5453c425d8d7a03c4526896c83c31c244c040f183d21aec35e80f1126224e40e981e10afe0eca0f0c6bd03d203c449886bb12722d9c15881d30efa162449684c90d46299c49e85eb10761b2c1d2881b0cf22a3454d85f9126e097449d40f181e20ac45b380f1057a0adc35d86bd130a253c5f6890681e31aec0f0899f0d76078435e89850c46037448384cd019e1f4c3ae89b9017e038435386a50d42) (ReplayFast.packedGroup 6 0x24ba135c017062203bc13584fb0a9e1544007831905e50eae4e489a515c62d7c4d186c3103629a41c0c7f313410c4600b841d0a7a14bc09f84fb05e10bb65af89c484d7005c20e84f9151e0dfa12cc21505ed080e5a18980802f005c240873683ab1b0c0e4c4c912bd05ee4b28977130e05ec3cd88c482f725dc4d989871522035e2348ae0802f005c06b8507151e2b5a06bc0d70df605ec00b8bbb0a1a045c06b80e7151e0dfc0328707064d05ee06b801702f62b9c50181c882f72eec23c87630e0a153c40684390019043648886c481af035c00b817b01ce043437e8709169a045c34e8675042e0bbc385832704d6075412c410d802e2ca206bc01701ae043430e861b07aa0f245268b4d02362ca42a78b2a82f7005c0bd42018a7a1a720bdcae7177611e40bd41c98a0e1424208811700cd06f608d82f68377111c22585c882f714f4406410d81ae005c073837f06fa2b5c54580650c0a11e43b18507037a14f42a7880d0afe29fc2dc864e81af2a3c00bc017021a0dfc032806301ce1bec06b410d802e1bec35b80170b32300c032806301ce035e0bd86cf0e0e10ca019c6d70c6a14b45c2401781ae1bf41af8483006611ec086890701ae005c30e86f515ae1adc17681bb0326080415341bb8396187200bc805006e00d43e880170fca1d1c0f640d781ae120c38483b1101a140450b869c81af0434019837d07ae0f541c080e70b9618741bf806500c60d7c2db817b107a11ec48380d7019a020c2a781bb138a26bc4d2893f137a1c3422982ff12a906ee53c81bb1392267451286c2837715943868173064e09dc5bd82d50405035e23d81950376035c177870d064d05ee2418008821b00cc0e486f506220dfc03280e706fa18140de85fd15ae120c35b810d0fb21f440bd80170f9e1f9440986630b0d072601980e706fe01941be8605037a17f456b84830b961d74086880c8067120c00481c900660f541e941c9890600242cc803307aa0f441a6847b09ca1bfc3f78613069a039c23d83ab06f6019403181c88067120c00480330bee0f4e1a68599021b1adc2db810d16f623b453f4161806e03c2086c6b705da0bdc0c985010b721be2019c59909060584019810d00120d341bd841700ca018c23d83ab01ce0f4c226871b064d11363f786b716f629fc347844c87a70d343f780e706f6105c032806308f60eac0e4c46706be172c30f81df019a1134331870d064e1e2c177820d039227144b4898b136e27044de86d70ae21c8c31a86a4861f1ffc31341c9920e0724361895b0d890726483881b104229a454a87ff10161fe458181c912ee26ec457896513662e6c4c389510eaa02e415b871e83931b5c0fe85710392189c31a898883fb1b5c4a789b503f70bfc5c241c98dae15c42d58b150c4d043623d8161156226944d089811346267c061895e80671bfc01940cd8d6e0722019c6f50622039c241816106f6018c066847b120e119c1af85cb139204344028033102a1f6401a8079000e02fc0ba81070fad04360b085990dfa0d3423d89c90dea0c44073848306f6018c06689070d6e0d7c2e5861f0b6e0bb40ba819303f607f408689a50d86206c52c8b4082c30de44ea83790c120584241880d061e13fc28082f105da0bda187c6f90e3a2c9c285811700ce0c3c50141618906002430483790c220f4c2cc859301ce172c23d89070a7a159437c81610e1a198c593850b022e019c10a82ef03260be40df84e1138a25f44dc89c3131a26fc2608a5110bd138658d89110d8a206c410882514d21fe416e83850dae2e1453389b4870b26ec4a88385124504f61858b7715d5039e073841d08ca0c2c2cc82f105460a7409e811d1615039e29585cb01ce11e429d83d506fa0dec2c9859900c601942d98b3f09c217d42f985f90d621392270c53b07aa0df42c98b3f0b32138427284e70da60a8407c8a7289c314ec1ea837d0b3214ac23c86070da613840a146078a5614ec1ea837d0b32181c309c53d0761181e15684eb0c3e0b7c1de80f90551072600681c914fd14ee295847901ce0d7c2e5860706fe0df4031853b0c2618643008705101a1eec17c830d0d1320f453c899d0b16288c5468833100e1a2449489b9138626fc4ab866516c91eee177818916e91a260e68a9e8b6f046c2a886888a77181c1be853b0bfa039c3dd860506fe0194031852b08f20d7c2e585b71392269453c8ae30d86267440d88e90b662a340ca85908f77181c1be853b0c0a17f4073852b0b960dfc032875d8e1a1ac2229c8a108a61c8229dc6070a56172c1af84790f7622f4406883d15161d7459d8a4d120e035c0ca853b11c9035e4ce89c901ae2692472c00d03aa29fa45ec7bb0c0e0dfc03180e70a5611e430e880d035211e42d9871c8f771c243dd486b96460abc1658b508f7714ac303837d07ae0dfc032806307020d7c2e587bb0c391fbe08d853f0a151eee15680e70a7a141c285856502361c3437c81730f7606a45508ab70cf51eee41e8a7905be198c35b8907117a0ef413b80b1040606fc3dd858b0fce288c51d8821012623944db8975098226123ddc907135e25cc4c184c10fdd181e2e585930b322b6430385f50c1a1c141af8b6b0d72119c3dd42ed85da085c34488f510d51eee5d28a73059a30e406782a1037e02c43dd4ba593022e0635f899e8f772de44c08971092e))))) (q (q (q (ReplayFast.packedGroup 6 0x19144b686bf13f220c43fb8c4b122e0b5c15381bf143225da1fbc07f02361424287841317260d3417a83f7002a08623d8ca5914d21e0c58887b086cb0d9431e83ea886f14441e4849517c2086c508442b886e10ac34348e989be11845c748a581821252042c4c101090a3e160828e899f133c452478580761e12239c46b08e5028613d80a087df0c541f7408580420212472c08f182102f626680bc83ab00ec0ea48dd8f262d02147c5e3051d231601d8c5084c3173413042438b9a090a2d9c6a10b6519ae01d866a87a31afc1e848c180762a6a0fdc6d703f522f603f8aba873f2a9c1cf48178076205a095c03b025522962f88a268e5f00ec39740078076001a246c07f09191dc62a98770914300ec46e46538076194a398c03b0e6120b601d882c90ef00ec56f486b8d7e2bea1facaa707e90f4e35f83d2827b019409e478589921e12433c03b14011d5635f875490a71b5c47844738db227ea237c03b08e5026e01d809a83db00ec0f640578076015a050c46f01411cb601d872c907f00ec606482985962eaa06bc4bf01ad08d635b82348887110c144415f8a92057a40ec03b13f918562bf8614902b173c57b48138af6214a407c03b1189201601d8c2c8ffb00ec40e47ef80762872364c03b0d911b1e01d86c68d8b00ec36246c380761b0a3f2c03b13b11f8e1638ac08fbf0ffc64641e5895e0792011c23d00451f66045808d06691f3e20a859a85f706b417d44c3817e130c3df878714ea1f3c14a47d78eee203a3e9c1ad14411f4617188288f9f06545ec42e985d220a20a1c48309020a9c38c81428197029409880ca8f77174c04a47b18d6628ac14f4589928e16244c345d18d7e17423bfcb2f10711db643386e68ec70b345398c391646061c06c84348e33061c01b4091951a29a4048466b898220fc38c464f8182193a130c2610cd61cfa0c0c1b303011d764c2866513111d1e1c78afe86db10241b647399376248c62689508e6f0b2c072471f889211141ae807c8da7020403f867a832706ac0c945958b2a0a72358c72313411a6e2b888a488cb119437344f98cf61be2137c26f0671058634d86fd0d2a058427c4433890610ca352c4130a1d1a6e34d83b10a7a2692316ca8d14d21ffc316451f8a3e20c234ec97d098226322b9c8e70ae6233a2dbc409044a04b4184851d090e16da34dc83d0076172c27786fd0e120ec42a689c90d86206c5468a690ffe237c4d089a7133a18b636b8b4b11421c8431d80950042102417c812d044a0bbc577820d0f5e189c647862c84871fe4405866b0126090c341464f81720092325c569146e00942c54613899a25c2303c7ff06c905be26f82df019205bc5c640bd8a3602f22dbca690dd201cc3c183010e8a05f43b481a28b671ab4355876d0dc6278a2d8c4810906279a2d2c11705e1166600b84228b27084c1774489951a2a542448782848f1de41234573811e022446b838b07810cc60ca8330885310a42d54005800a1bd21b6c40d0b150c1e018802f0b5d098e13185a480b70c1c02d41b9845e06e20b9c36d0c96162a097c153025e05ca29fc19f012914ee3ff8a69169610e43fe4491892223fc26789588a5b020429f8b528a570f94312452381aa00d2289c5a1054215e42bd8b888a1b15cc2d5450582a21ce2272c47b046a1ae2073c59701cd0d1e3158627068e15c41f588e7175105ee3fc8a1882c30ec429e86090a9a273448385510a9e14c40b085950af615e42e5817b0626139417b821904a60abc06789a50d86206442a898112be207c5e5897489cb0474281803710d50c4e0308c5306260474586417b876214f42a689cd120e14c42e5851109ca13ec17c831305ee086412982af019e05ec4e289bd12f6262c12f8b83179505ee0bd86c3103629a412f8b3682c3182c1d8854f0e1615e40b0811d18a60bc41938063027e13fe1fb847889f3005c2d0850d035a06d427c851306161a6c211850509fe0bda282c5050d71144e27f82ee8a1b005c2d0860b104e0bbc3858239022e0bda1bfc37f156d139627282f089f3005c2d0868f09f206d40d684ff05ee13ec37c44ff84322a8435c44f98e161c24305882717260bba272c4fb076113863d8877e88cb10e4312444d89021424283811707e6019a21cc51107ca141a219c11d0512314c178850f079204fc209852e87eb27b403e43d5801621da1e9c46911810f26290852286231f8c0db4235846a0c421bfc3f500f90d3603287de839307244b8431184d612ea0b0c5790af6058211cc239064d09ae2bc857b0069005e073826b0df22c9c33b8847002e0d341888464869b039c13586f9164e19dc42380170bee2b24188c481001e046c28740e7802e1074073837f0902144c35c42ed92aa0bfc49f40e78b32164c1358017083a039c3068c030e0a0d3424086fb0fa5039e00b80e701de2a3c086c4fd18a5039e188801706be172c21983d507920dd43088a4d01ce1444086870d0755043648382ed16362dcc086881b14d22c3c56e86d707a510ce188859904d6005c20e851106be172c1a6837b0c3e004c240834b0a1e04d429783d708660c2c41d44338e1a241c3c58b0908660adc5b94433920e2c241768b730d8a0bfc40d8a6904be0f4e1e9898687af158c52643d3937a2bd44bb43d194ce16c41c58964862309ac1d842f3922e25dc4b989450b0e) (q (ReplayFast.packedGroup 6 0x17942f389148ec707440f44725938226b44dd893d124a15ac396471f833e24fa38cc1d10b8d1bd62be83a68d9f00ac28641978a9e15443ca819686f71b5c58b40a3926e028a104c5e308ed06de5108baf036e01941bd400f801e02042a8811b0e0e1c1437d80b705e20bdc292818d187102de08d86a4801f009438387050412003c009811d016e0bc42a7819d0df6286c16684fe841315fc5b181d9141a0a9c36785c2801f009400782090a9e06743678a1a801f0094007854f033a19e403d81db0afa170a006c015001a0e9c33c870e837b15fc006867903790fc633c807b072e223a104c0250bea1c1405b86f50e0a02dc012884714ba0094553807d04121bec3cf40b7804a211c0088483023a0a24005850f07e21bec05b400f8e0a009400786f58afa2032007c0370742211c00743a18cee0e842e044ff869a2e4c27f46cd84a62aaa352c07f0a191a864c48a5b0945143628682f68d13094c12a85c28ba304341e4435b86b626c21b1c11d06c60a22292cb9316a60d360318b90816f0d342978219027e02da17ac50b0a4a03bc47c821505e90d8e3528362806f00dc01c85c484130e844f541d7801e003410441bd8b86075c0c681bd11a116c616b8b668b3317143bd85c08a4f111422085c0889b170c22485c488330fdc08b819b0b361bd41bc88f887ef142c5a984110f9d0096382802487eb1114519850f023a090438f43f385560bba1cfc9b513760dd62b88626865717643ad41ab87e6108a066c07f01062a840d580cc830717640c142778af215ec03d41fd927207f44d942418af215ec03e423b96aa08d211bc143055508d61fa837500f90886120822d046e0bba0bdc015175d039e14482170426113403d405f80be166c20a806680bf167c11d859a804b009423d854d00be135c5268399072a1bec381841901ce2c04219877b041228cc3cf817a814729e405189ac82f7135c0bd8413054e011c3678bcc80bf1c1c381805e81cf1b4c514405f804a153437d823508f61be435c866300be039c4d382770442111453c899d126a141c4a58b9306560bfc177820d10a508862a686f90ef6088415386d1149909de04083f680bf00942a6805f00861be433186fb086608d416b8a65044e1e5407187c314f2267c1bf839f0a220d343668277041606544ce87c5146e149c51186a10b0f20cc2a5c6e7134d149e3e28a37109a16c211ac02508f628cc37d854d0d7210cc11a8579007110d643888af11d61c92210c869114e238c39242998842197a104c039006a12ea0c5c1cf0411039e23d86b902f60b3443184350316039c2bc8b7f0372032c14c44fd81c61f0a13ac3e107be105c13a448b933a268c4af84dd1341104e16b8c6086d3143c3d5850886b726fc4a089571386161c49442f385e625e2195c9b3127626ec20989228627149c077819b03621672155c23d064d0a9606e8aa482f70b645d540e7806a00dc155405f89b611ec5f180dd167e152c11084b6804b1c1c4c0870301ce20f427786fb14f2017c012897511a625144b9897912ee25f448b85cd0cca2d943168806814726a44a6891f136226ac2ec82690dae02463328b6c804b039c01286fb0cb60b341538a730122004400a818d030e063c15287630d720bdc19584350a9e0fc427e80f90df21b5421f85988123009453980cf059a0a9c0df805f01ce1bec32d8a7910721dfc38c81dd01460d6c1a8807f04ae094c07286f905de0bdc07c853109f60be418586d50846172c227868913462e040bd8091133d05ee24581cd11161db44d3409188d212943e6817b1341017e01282e10122089c02f4091804a0b8407386fb12ea25cc4bc897712fa1afc2e6866501221fd42d8405f970200940738a2f00be0864117831280bf0b8415381bf14e61bec53c82f70dee2cac015854f154e1be435c866306d2267402f85d1133d017e4b1896512d61f1436b805e85330a6417a4719859a1ae415484810efd144e23487bc81cf1c0c07343d18ca22aa20a1c06300c2197a073c025059a0a9c53980e70af215ec1358b2f023a04f464e82f681cf009453980cf059a0a9c0df878911ba1ae45fc88f108ce12040a187190ec60bec2f4854f0b96039c37c85130cc618c44cf894b0d7e0f443fd87f70ea22024253889907161d6c48a495b80c206d405948f58616169403348f1859a1ae45fc82a9090200d246ec60f05c221ca012c02513011e265bc85e90f2500964cf80251116193a2ebc665137d00964a58025106224d40e686fb134e27dc295c6b10c9d1436629821889870b5c5cb4025804a252a1a1c6bf071a1432012c9350df6269c32780250f7e25c417f81cd0d6227dc41988030686172c2ec85d7123a257c1748905056a0ae426185110ace15e42bd800908f214ac4d043438d6207341a1818312391ac631a89a086871fdc307834305d21ac44af43439146219417f87f70f0e1efc2c1890511ba0ad415c84c315b630c41a185190ace09e43aa8b9e86871afc1c683430b5516c616b82a70b6206fc5fd464f8e06268a2d8c6b905ae16c2209cc4915e1009637d8935134e26743818413133e268c3228025106207343c440258c8a1fac5788569168e2cf401387bf1302073445188df12be247423486bf0d6a193c30c82d704f61b5401284bd0a361cd21b4c4e30c320da2209c975128a25cc4bc8b690b9a) (ReplayFast.packedGroup 6 0x1de4d2800d142a01dc0d5808483630ac43ca41ab933e17544d14085810a01dc24e89c90d86206c4cf81978ffe29a40e689a713461ac44d0888b16b619541ba405d80ba268a0b0c0b30362019a042c6fd010a1c044a5405d8d86206442a88210ff2206c3ff8a8d107a26744d084dd00b903b61538737055d02164d280770106003407686f904aa2aac13b8161032e223c2ea85dd010a24920cbc9b50bd617b44b1808512410586076800d0df209543318971093a01dc48389c9133e268c555827715f200344d086c31042202c3fc84691032215460a881b14b229dc0418571148221ac2b88343039a24d45a18783010a09e413d891d00060cac62687b90c6e1152076c971093a01dc4e484ef139620f436188210ff203b4331899f0eaa2684361881910aa20843fc881b0ffe2a3441e89a300ba2672076c00d0df1033620780ec8133039c2c980ee810b1844189841880ef003442340178aee275a006c201001a1c1c4d2854d13020034385854d002e241c2988971134607b4042880e802f15344c089a512e2005c13282b11435005e01d8971001a1c0433c870b0a9a2724298881910aa2ffc1c1870f00ee005c1f886cd0b8d005e298803b103221545ff8383038617dc32d8a79002e033404c8724819b1c3c4ff811d06b901de4e4803b103221545ff881b151a0e0c33c89e70aee2fd2006c0770e0626942a6800d130102be15b880915b9003603b86fd035615340068161139219d42778197015e093c1a88365101e033412d4365907a206c4d3899f1342237c0e8899c86a3234c4bb8a5712ea25f44b9874103a2206a127c0af04ee0f444ad88f483a3173c31641978a9a27244b881d113b20994158819683a314c403b854d1392003448386fd12e211a440d881914b2215453b8bff182a237c5348469133e268449a81cd1296269c1c689f708da016c321864104f609e450741bd90622a1436141ab934a15344c081d1037a01dc2a6800d02c227242a78531049e27f413282b105f61f3455582ef05ee09dc03d830b09f62b5432883770355093e4fe86c310d2258c2f289a883a30df403b86fd0a9a00344e4853109de25ec469896d12ee295c4ba895912fa176c40f86c3019e206c31681d112e506f64d280770a9e0d9403b854d139219d40de80cd13b106f6298854d001a27f2066c1cf1129003603b8675001a17cc2bb8810801b01dc0de800d0bfa2b441f880af8cea047455582f1049e0c2c22f869f0046105423c400d933a15344e480770dfa076c15382b1037a2c74165802b05e20be40ea8675109e2fd41a8854f019a154400689a5130200ec05741d592f625dc4b9897d0dae2b1a057c77f08d22a8429881d51036206453488550e2e2ffc067838306ba047405782f101620be4003836b14850d7655088cd00f617241ae82530a060bda0dec0770a9e06f42fe8ad107e20d96009811d0dfa13fc17841bd8a9a01dc2a8854f001a2a8406681db0d7215f407840cd8bfe1bd203bc00f134a15344c081bd00ee03341b289b50bba28bc49243658baa17b45178920819b15340de890700ee272429880cd12f2296c407881910aa12940678364819b15340de8907139203321b2c2af0e3a094c57c41bd80ee0df438e8a7b023a237203bc9a5134601dc0de81ed8baa267a0e8c6b904ee1b3415741bd8a9a26042a689c900ee241c066c53112e21b0c042c81910aa20843fc8717019e291459a405d88d21d0c1b3863d133e07344458a4106ca0174502845480ef021403b89a4810b0df43f44077819a15442a780770b9606f41f88aab0d12274c4d14077934614c42a689c90d8600ec33c80cd00ee026404241c38c0a1c6204cc81910aa206c54689810a0211a430281d109460e0c2e340858d86206442a881b151a00ec33c83af10b2225c4b68977128a24bc4b982b70ad607b460e836d013606640e1891706de24e404c87a080ef15344e486c311be206c52c803b00ee25c445189a1133a260449a8085013514064d0899d126a307448e40cd8aa2153c2a68531019a19e43bd8907139224d44b889a512960adc15789810d8e033c59040cd8a9a272429880cd134a280444789630bd626d21bec501142e2a821a8c35106f90336066854f0a9a186c0098aab074e094c2e3461b819a233440840cd8aa2153c2a689ed001a186c30f80cd146527b62e5854d139214c455086b913da2694500c6c313fb206442a89fb933e25c44af80d7130127b62bb89a513921b0c4f5c81b151a279e245897093cb25c439a898093c7096c362435386a6143a2fec5fd02c1276648886c693ab179c492451f8c8a15a428f86e6888318444f2435388820d4c1b449cd8da61be2073c0e705dd259e08d8c528c5709dc35c45278a4e18aa49cc60503a20fc42bf85c2926f26fc2b589b0923f159c35c49158c3a23c602383dc91bb1ae4466c57d0afe01ea453c93b127a2e1c4a0489985960aa2447c5d50bb6259a434c5cf0bb62582426cb5d05dd20363a08a31119920264188a850d8d1fee16f88728f9f29241e147cd84a60a9a3e2c9b112821cb449445278d5218a202fc5770a4e2d3c2cd814300bd1ef62f589608f5717844d740798afa15fc03c479f938624a43ad89568b2f165c00b46f58cf207442e186f50b8d0176319805d0d850e862be83a08a7714ec40d4789937a26bc31d89c48eff))) (q (ReplayFast.packedGroup 6 0x18d454686d7007615ac2ef809b09ba22742db811791ca2d2203cc00d0e1200e429e84f9001a00e40ce811b00f2057c2634079807201dc0ce86dd001a14f421980790df2198c08d870d0e120bc435c82f70a1a0be42e8818d0a5a0a24153834d14f20ac452a882d0dae26ec4c3895113560a3c49140e7970e0be408e40778072003429e87090e1a1bfc03b80e7139a1e3c086c00d0a7a1be4222844907ae0ab2073c9c3137e26e433285710076175446088210ff216b40df880b103629644c6897d0d3a02dc1c68469150222ec43e88f7001a14f437c82a7086619ec36982af087e03b4072894105aa137c07d89290f3e15946048637086d01de01c800d0dfe26fc4be870d12ae1c2429e86f90866198c33b878f0236259c03c815f05ee0f24487820d0512142c3fe8a79126e0f9440d87ff0c51017e006853d0dfe1c24144805f0ba2143a02dc635001a14f453487ff0fe610e434d403980b6028400686ff0072271438489c1137a18d436b870d12aa25ec29e884703f2045c58089b7106220cc1a2866304ae15c43df87870fee202c401890d10b60a9c195862505f20ac449383e5145e0ab411b8239127e14441eb8adb017e101c1c186b309322bfc03b835f0b96168a050c47b001a14f428483530ac612ca01cc05b001a14f437c825710ae198c423834508f61bfc38482a70562028401c89791376242c266862b013100e600687090dfe016c29e88470df2198c12a82ef05f2095c15382b10142215c1a2803b08f61c3401c897712a226cc48485d513ba206c4108a6910161fe407386a90b6616ac49d8383145e13944918a790655039e3158a9e80731b5c31a81f901ce20c425e8491150a29341ca89dd0d8a20fc01c89cb10262482050c00d068a11ec29e897d137e270c48789b913ba13342b885d5103602dc5468383096613444b584dd09ca26c202dc00d0a7a1be412b82550cc6043448386ff0e1a1c2403f843305de0a9c15782f701da0be415880cf021e045c45e83270436016c4de89b7138a27044aa893f124e1b5c31a818280b7078402d8989130e261449889190baa1b5c2c4405b840608fc260846904ca1cf440d8821103220940188a5914d21fe442a82dd1566229c0fe8bcb01420e3402d88eb13760e1449185d50292302439d405b94d21b5c0fc846d04be016c477827918c9080e4bb8975128a273c4bc892f1632245a0f0c97d11ee263443e89bf1372255c4e1869d128224a413285710baa208440c8825016e1fe442a82dd01420e3c1c6835d179614140f040e78d8e206c534800d0a7a20b407386e683f3003429e87f3170e039e28882f901cd0436006853d108d0036007800c81df202c3cf4077938226dc4d789cb0a3d003600689a480bb224c3be400d81de01dc02e847b001a1be461b8673088a112421f871d0a0e143c19684b3022e037425e852f09da107408686f90cc624541a881bf159d075e2bb85f30b8103be03b805d001a03bc086c47b0df2111408640ef801a075c41e807700ba1bf44e5842508f6127427786f90cc611142248507065a12cc07786f301ba12f427682ef167e1b0c1d7820d042a206c2c087ff067626844cf80b707221ea43ce81cd1609075e03b8c3700b9065e3098904816f00ec52986c28017002c0eb407780ba11ec03b800d06c6075c08d80b7002a0da202ec9a504060c54006870b0df21b4c02e843303f206fc03b867b0cc627241a88241133e065c361885f111e177411a81cb1249065e0cb881a86bb00ec4df89c30baa299a1a8c03b107a272c361831990421fe42d6899e837b29e44e581bd0dcd0c561018077001a1be433b819d0236047428681d916b90a261fb850b16a6165c20a850d17720bda101c9a5007601744e48077001a1be4331871d0d1e19b4339819d016e046c08e801505ee149418a83ad031206340c882f501660a9c274883d05620b24363825b008e20843c687f90405047608d82f080f72394340405d8e02269402e86fd134501764c0807700f619f400686f90da6047448389c900b9043635c82890a1d01764cf885f10421fe440d8a590baa19f403b800d0df219ec21f84490cc613bc4b889a100ba2cd42b881bf16860a9c157810d05d603fc08083e10b2e0f6a08ec31715f229ec08b811d01da2c340c6822f845e0862086c61102190a2608e824084cf099c31c8682821b1be422282890a2203bc3a6810d06be0fd2144c2890a16090418c407594e229dc3418681080601d218cc23b022e066a03dc70100f50c4e20081d303d20e9447041e983a607a217ac0d9113109de018802d0ece226a042c78310361b0a03dc00d0dfa01dc37c8677033a046c4b38a7b05e20bdc28680ef11f21bc40c4818d0afe2d8c17a850908220a9c06780d908ce168415882eb1346272403d8605010a0e0c4d2803b0d8e206442a84a7130101ee4d289c900f627ac365424f840227044ea89ac8403221c610892680f701ec3d5896883db25a41b589ae819b25c44f8899c80ef003c03b89a4810b2b5c20780cd10820f6203dc5df0f7901de0068a1500f601dc03f8083130202145804099939626b429d86c2810b1dec12a884d0e3901ee006807700fe020c37e80850df2198c3bd825501320a9c55586f306360c64158886f00f626040e689a3134211ec4ee85071466206c1f28607133902160068847133d) (q (ReplayFast.packedGroup 6 0x35c132416d89a22a1a08dc11b180a266a0afc2e31755053e35982bd052100de20083a303a617e42bb844d03d2215c01b8b63102613f2000c6d9000202742398c25085e0fb20a1cba307462fcc2bb85f50e56061c0fa81b6824b25c406680e9092504764c0846912e10436005810d017a25b208dc96b06d626c2086c0bd16e103f64ab8515128903e609c815302e903de0cf85e30c8a3112076c7b3134d03a64af84cb1209039e54a878318760a5413d8a1305fa2bba06ac15d013102de033819b1551028622f80b70cde107c34f407d80fa298a04cc00b0aad01f606e82e500fa035405080c901ee039c386809881cf0c8458681ff0671026603e86190016185c3088098814301f430c800b0c2e184405082e5171a1f8c0b8809881af1e6c38b40999392026205ec46b08d225fa04cc9a51346269c0e6899d0f66015a03ec0d901420b9402280bd0132035c3e1839301aa01f206bc2e5008a039a05ec0a105ca011406280c901ee035c59780bd07be0e4c3e180e784da062a06bc01500f902f65978373063a09bc03340b78736115c1ee40a181fa136407c82e5061a0a6c1788339166605640f980ec81330b940228b8d07c20f7c0b68417063a188c033407d806a01ee0d481cb040d01e63228be7004d01de39886a90dcd017e17f82690f2e0cba02dc94709822512007c1ed12f5002e007800a807306d42ce400d8bf2313a005c05f021a002c4de800d0dfe271436b8709138218d4386895500ee26dc3328039124e1764134832b16da201c17c87ff05de08341ba4039801621e4479897b137a017c006870913821c344aa86ff138a262c03b89b7120e016c36b86350cca00e4419880306ea061410688310fee1c8c4b4869b0fd6109429e84ef086601e44d7887b046a072c0c94079901617343e0824300aa1f7c27082108073002c00686ff138a26f438489c10e1a255402f8081007207ec3f9893f0a220b24221822706fd016e332857108d21b5c31a842508da1ad43f087f5100e2004418851b0a321c8c1ba8b8700b623941808aa70d0e2bbc0bc8779043901de00681e100bf017c01c800d0e1214f427c405f8016003437f89c500720f5438489c1137a039c41988030a7a10cc08d86350e1a25544bd88810df2198c03b805f0fda26ba03bc833101620c43f585cb0eb6249c2fc8605135e13744b440758c82190c3a2405b8dae003429e84648017016c050847b001a00e429e811b021a002a039c4c50d85016e006870d0e1201dc36e803b0a7a01e40fc805b12ee26ec4c389b312a213042ea885f10421fe403982b105820a9c37c8923037e072c219866301262a9c03e8183135501ce4bb89870982003438489bb10be209416e881910aa20843fc881b152a29a42ea84690e1a25444758871084a1b7429e84ef00e61ab403a8a790c8a192432386df077e1b8443b80990e8a2bbc3d287dd0df201ec331834306e102660588951007602f45e48125121224ec1c282df157101d63548977130e130442f88210ff2202c2ea80810dba00ec006853d0df210cc33185ad065606fc49182a7055e0b54072407392ee261c260800d0e1226ec42f881910aa2084405881b14d21c344a888eb115e21c421286dd0a7a13bc039865301322bbc50587dd0f6e1be4219866300ea18c453c824100f6259422a87390c2208ea03dc0d704060f4a03ac4c110be206c534807310322154410880b14b2175403d807501ae053c1e940998c8e324202dc1f900f21094006870d0e1201dc01d86d700b602dc42e896d130a1d744a389890992175404c40b78dae1094006870d0e1200ec26084c510b225d44bc8945139e199404cc63500f60ac415381bf15ca07f203dc8c513ba29ac472405b80ee1b5c0fc8079084a003438687090dba13bc03d885d11ae25b44c2875d128e26242ea885f0c6a206c4108a6900b6202c3fc81fb170e1adc2408483154e047434082f9130623941d780e880f701dc36b81f900f21094006870d0e1213bc03d809912a6253c46588510c6a15c42ea866510be02dc40d838d14d21ffc3f98b870d360dd428d851907d6087c5d4409983f201e4006870900ee1b7429e814302be0ac416089250df2089c2198663154e01f404c81838af21ae20afc1f9001a1c240a189b50ae221d445988ef00ee1c3403c842500f611a436b8081007214f427786c71142206c40c8a5914d21ffc42a80730306110c1bf817902be146437c81d10cc606f4321874515de1e943ee821b07160e342fd421b80761a8439e8203829e14da0dec82d0caa0e7a0c1c5110a42060c1e4415f8dae1b740af81bc8287003403b87090e1a01e421281f900f6020436e853d02860ac415b82c1054e0aa421980e503fa20c4542880f10be172c4e589d1124209043fd41fd8dba003429e84330fe62e1c28882f916f60dfa0a1c0770c6a0034384870d00f210940fc807b0dae13bc3638653105a206c17c830314b229a43ff8ab30fe614640a1866305de08341a34143801a14f437c40e9925a06b4510829d0b2e187c0748143107501ee36b885912ea25e44a289cf0c6a1994061885f10362084534880b00f507e603c800d03c314f461a41838dae1b743638877103602c453487f30dce097c4a98a7905fe24f40da8aea82bf1b1c40d8a690dae02bc43b825f127a02c417c8228823b29a40fd87f3170e) (ReplayFast.packedGroup 6 0x1f643cc8a85100a1b2c56988e30b96233c2bb80b687b30f5c45f82c500721b1c40d8a69009e01b4028806b009a01a421a86d705460be44168b870c620f641a843d780720f5c46582c10d8e209416e87d905f20b2c14d43d785b61a62195c6c314d61c8201cc039058a22fc10fc3bf1052235a01cc6c1009e01b4028806b009a01a40468089043e0edc467832b11ee00e421085e7100a20843ba81ef03fa06fc1df845111ad00e62bb81fd0bee032401c80b686570edc46783bf11ae12f41f288d311be0cac06d88db0a2a0f5c5f985f70aee07cc1ea88ee87af013c036805100d6013403484350dae0f5c21043e58d8207f210fc6c1043e172c2f388e303fa0b2c09d421f87ca23dc15182f90642232c3ec821f0f310f96027806d00a201ac0268069086a1b5c362881b14d20a8c17c87210dd22e1c471863107b32efc47743d786a2179c11a439b811a023c1cd43d187a21b121eac08d011e17b41ea883f032a20842ce880b0cb90bee17d883e87ab17b441f83d1948e2f4a1e4c2f9011a023c1e488cb06420e6c47b43c98fca2a0c3ec43bf8982234a1dbc4c911a50eb63f3882b0b1a1ba40ca82f911a90e964cb875912f10e8e38288de873719141964391949215ca1bcc8210f5a309a1a0c341179d08d611a86e686c70b54015432d8d860bee527868a851f0bec104c579018907664ca851512ed050e22e837907c503ae1af814301d5034e1708b9681a3034c06889e8824b1c1409285b107210746041807f06c504961c8828f0cc6082416c8047024a1be40ec857f03a2035404181250d9d074615782a90b7a1b440e841d98cc6170c408869303b21232147c6fb0cc608241c881250e0e16c45bc810d00160e6c07689a71342252c4af8971123a18d43f9855f04d217bc418883306be03343b9880b0aee0cb42cf85c3076e065454941438b3e061c5d741258722049414782090cc6050c3f4428f8412049414786d509a6002c37d80ed14f20e9410481250daa134c26b89e6838702c42d8883882871adc2e084ab0da904961c882090cc60a3c1d186fb00161c1407681430d6e119c10e85c3152e061c3958a79079204920a1c3910412198c16681c30aee050c2e141c38e0a1bec00583910cc60a3c53c83ad077e070c4f343c98f7e20c42a541c383862ff21dfc28f0df6002c38282cd14f20eb4280839a875b03b41d2ca230b0d0e8e1498390872b07ec4d042098df6002c38289a113460e442fa83950c060a3c4d3891d133a15ac07680cd04110e461c8839a873f258c3328964872b0e541cdc70513450e5630083918e0a222a1c7c9b90bae270a1c2c5f517410dfe262888f15c21e6c3614193807617740c9818486fb29b4361431d854a0c721bdc1310699057e31a815e85cf02b417343778c6a06da1b7c903017e25ba1b4c04500f6118426f88e907c60d2c062852302110d46441870906a10d962a08545033900d601a82ae86c7026442343538d6e278410e4351933a18ec4d042c787de0b1c15489ff069b0d340ac8010869b02a40ac8012834705f40d143478ad22a345348783004e0a1c374434585fe1d621a1c58518e90b6616c882e867702fc1084339859a0764153432d8bde2d22195c39d08f614e4259404989b60122172c19905ca30ea18ec21d08a20ad40e781a082db179c36140db8a8a036c0b6415785aa13640ab42e58d561abc3598488856b13545d942b38bea267a11bc569046d028e36e80a280bf0acc02f421b82b627320afc5d906f5047e01d815e82330ad410d40098d4a046400440e181c20022062c0c5001102b60568008814b029400440ab81560022009c013023d0046008811e81cb0044072426b85ca0aa4431826b0d710c5648d8515122d03f607e894885cb0b9415442fd8732136425c42e5843a11fc00580e3054e06344588b7a85bf150c38e40e981d225c2156c0b1019e042214ac6bd12e9057e23484c10f8e099209bc6af0d561b9c243858a8093037416c804910c6057c09b429385b203741498aa304390a4e16c84db1766277c43188fd09622d8a147c00b0df60a264548289137d03de15989f905fe03dc41842118f66084456e417782ee13d2144c6db1335037e4ba837512ed00d606f803484eb18241e84273867209cc11682ee84e709cc15342418b2a090414e426f802a15ec3e9426d81920b2c14f4241835a0902063c0c7001100e632c80388477151c11d425f85e2032c14f424388960262120c21d0d7108ee2a4819c82f7111c0ae819c81d711342e289db157e05ea073c2b3033e174c2b48a8d152a2bc42c780eb0526102c1b386ad0d661a9c0734239983e1b9a11bc5cd0cd210a434042359062087e54286c4843b11fc23e800884370bfc3264211953a329a09dc577158a167420f813a840717bc3b987071296057c1668905007a0afc61e87a2810b00ec04241ff82aa15920fec1fd03fe240410186b708fa11fc00481970a8605b40ec886d0b91080e0cb890103fe12f42a184b2832f065c4d241ff92020e740fec491121a25ec265896883f325ec28a899883e719c4337819c83db10145a441c38aa615541ce81c3033905de3ab882a82af01145d980dd1192055c0bb41e1859a0a7a0e8cb9904e906f62f3853e836f199419541938db6304a0bac5f902e9062e0cd865906362c4a0c2c81b0d9105d62bb85c481af)))) (q (q (ReplayFast.packedGroup 6 0xe446182d5054a08742a182b4800b00e446182c9012e00dc00288de806f237c04b803911860b24036806b00d20144026804f11a603cc01b84210112233c268810901c6031c2a08399050212cc0d4821c811301ec044808f06d617943e786c8806f03cc45f80970072230c164807b011201b4035806900a2022c026804f036600dc0c085a9014e0a0442287290162073c0d080f5096a2a242688823119e176c36440f391a622fc04b8039118601ec044808b11ae03cc4718181016204ec07a40f391ae234c45f809700f602240458109019e03cc09dca8910460992084c8bf012e00e446182c900f60224036806b00d20144045804d009e297c394881510462a2407a80b1053e01ec04b8815104a0b742e782f9079223bc38d8324818f00e44618a2f0339025e10f808d812e22fa03dc8df011a22fc161807a811b031c1588005118e0adc03dc70d1195001601c88c3063a0234036806b00d20144026808f009e001435b81090276137c0a1842100f6172c0b7407b808a01ec062834f06aa0f7a0a1c61110e504ee46b8039118604ec471814310e5001601c88c3063a235c08480050276238c0a1826f041221ca0a1c0391186172c2fc83910d85001601c88c3021202c418e88d711a611a4046806d00d601a4028804d011e013c26f804502da1b0c003881b06be296439a851102861084002816f8c2e23bc196863311d50016027805100d201ac036804d0072230c26f804502861084046808f06d20f8c477845d065a0e6c318800511ed050e3088143036627bc2d1416d8072230c2e5836911de17542ef88e70fd2238a084c8d30072230c18e88d700da01ac0348051009a013c0c0842102760424583413b91a6233c2f2807306d60de2084c1af0352137c022816f0212019c067852308ba0dcc1f183db0b960e0c43340c7856200e446180c711960b0c15b88bf118e0c7406dc3bf11ad031e14e83bf11ae00e44618097117e011450f4097899a234a01cc03911de1c2446f4039874623cc04b88f70072231c15d80c6807309fc01c88cb01931c3446f40c7827623aa01cc3a311e6025c47b806900d6013c036804d00a200e439485dd011a0224045808f058227741e88821104a202c3ba82dd169207bc19986450382069c19487910ec9025e37f88de812b0bfc3ec4039809e01b4028806b009a01a421a808d011e00e40ca8097084215ac1d188f30bce0254477863314122a34403868a812b025447b8097074623cc01c8195009e0144034806b00da013421085e707a20b0438a88ca812b013c028806900d601b4026809708420e8c47985e70072065421a808d011202543f88777018d025e05b8097119e17c401c819507a2025c4678039009e01b4028806b009a01a421a82b105760b0416288c7119622fc0d68a6314362d5c06e8523033a235c1d084c506461c0447b40978072025c0648577037903260ca80b711de17dc2bb85ed011a02242e285c1037e198c0f587d714e1025e01c8195073a235c04b88ef11a60e8c47985ed101e20843ba808d0112031e5e981eb056230f204bc0970e0623ca04bc8d3012e1bf447b4097873a235c2bb803904ea0e5c0ca808d0112032446381b5035a019c06380db04ca20843ba81e7037e025a06dc2b105820a7c18f88ca812f15dc04b40c98aee00e40ca808d01120aec06d88210eea079c0df80968073013c036805100d6013403484350072231c1d188f3019223dc0cd816d11c506f633688b481b7013c036805100d6013403484350336238c15d813b11de036c3c288ce83370aec0cf85e7037a2a645e9416d809e01b4028806b009a01a421a83a311e600e446382bb019223dc09d88ef0dae15dc2f980b3177e2b14318816d0be2233c46980db103629a437486e705f214542d288da81b7237c40e8265117e235c06d81f317e505b61d188f30072231c15d816d10421b120b6c35f0aee013c036805100d601340348435074623cc01c88c70576032447b813b11de023404487750f5a07bc0df816d012e233a0b6c089011e0edc1e1413b811a023c2f6863505f5032601c88c7074623cc15d804f00da0144035804d00d210d40ef808d0112023c06485cb02da23bc09d85770bee233c0cd882110161dd43d681ef037e0cac1e08c2707060d7c2d086310d0a198c1dc432b874623cc01c88c7057603242e5816d11de013c036805100d601340348435027617dc14ec3b7119d066e1db86c881930324477816d8e26237a064c2bb009e01b4028806b009a01a421a85ed019204ee036806b00d20144026804f0842305c54c8c1c819315dc1ea4039807202de1d188f28073013c028806900d601b402680c90842179c0cd88f7016e00e421a816d0656208c17c8a89053a02c4044808b056203d416588be8193066c47b80b7016200e4027806d00a201ac0268069086a02240458577064604ec15886c707aa208c4778a89016603d406488be8647023404785cb0be623bc31a832c8643179c364419b864602dc0588039009e01b4028806b009a01a4044808b033610840b68823104a2a2416e80f5117e0c84165829c86430be419083258fb2232a191c2b105820a7419088ca833715dc058808901161b1c41088230f5a2a2407a88bf0192066c2d0859d06be172c2fb8c26816f00e41eb88bf058a0f6447b8c810546232c17c8323064a) (q (ReplayFast.packedGroup 6 0xcd40a38112800b1c0c4d18001039a267400285cb0c32180448e802500921c1c4a580c104d2222c39f4049800200143008025037a26744cf87b3010d00164ce8049004a267c0de846b0e06268c2e685690f66191400081cd10ca021c1668aad0e0e00fc55a84bd1596252c48286e708ee015435f80c110620d9c35a82610fd61f2c0138a3f179605f400240878e06268c3228001039a24d4043808f09ae24d43f58af108262472043c46b0e06268c2e685690c8a0734432898100aa1afc383894b13f20bfc3f08477068e20c4415826104f209ec1b387f5100e1fac3ab80db02de08dc27a8111018d012638189a3133a00040e6800b0f66012456584e3120a021c49a82b90f7e023e41889f90051021e38189a3133a191400587b30002012426b84bd039a0b3419c86e710621efc0e189e48093267438189a3039a2ab42d88935123a03dc014c7071295000638380010052193a000c00b037a000432740299296073449a8049133a27e441887eb005101260248087001606f2024c94b126a00940de80e9068a20c43e5804900aa27ea043c94b000224d41a288310fd600a43df80e90a2a13bc18980490aee17d45bc80eb0d4500a633e848a800303a428a846b12be0734000899d019a17845a2847716f215a4149899e800303a4171894b0cfa1454235895f039a2194014891d035a04a45bc898100aa00044cf8381106220cc3df880b09260d7c1c28631010d000628a846b15c21afc04787c914d21ec4375857506020002094c2e3039a127c10188310dd60be412040e98a2a11ac4af81cd01d206bc5a28199133900062358a5914d21e0402084930dd61fcc1b08129014e025406d87af000106660cc81a2835f002c4c7846b01d207343d9895f168a26740d184e700aa0b34060833d0dd62e0c4fd41a381d2002c4c7846b0f6628b424a87bf10620e020ccc2cd04d5039e3ed848f01cd00fe271803e824b002c144407b80f60bd42754033938a26f44e089b70ae219940194109836a1be2069c57908fa1ae202ac70701a60154418894b0e06268c1ca893481a7002c0de805510621b6429580c10dd1021e092875a80ab002c38189a300aa24740de86d9129604944d0863501a626745b2856b100e29a43ff80870dcd034e00587b3134218d44a58055123a09a438181250fe620cc405868716b2015448e85ef129618d43f98833101606dc4cf87bf0e0606b416c800b037a260429a8055123a252c31a87f31066202c0db899f0aee0acc134842b106e0b7448282bf188e260443289710f261d34201835f08aa167c3da87b7032a02dc04b8301041e08aa02ac00b037a1c0c2d8899f00aa26744d18109126a0b840d980d3097a26840cc87bf054202c43d989e4833318d436c880110621a6c27886e68213252c17f800b0e06268c2d8899f05ae04944d085710066083417782f7055201e6099834c80ab16c44cf81df001606f436c8703129615a402a89a3126a19142e689f905fe20c441982610fd6202c0138a4b093606644c087f708e214d435f86b5035e09ec08485ae80ab16c44cf800b037a1b643818055032a030403c89a281830be40f082f106f629ca02ac5b1133e002c0de86d90e06252c298898108e214d429986bf13461734322827f0ad2077c25083ad05f21d243748261106220cc06387eb10161da401381a31662015205cc0b9018200b20e7c34d0551040e30b83688087295449940298366034c014804302060ef2024c5e909b6130c02441c58c6a26520e0c827062100a60d9860f05c2081c1058251005212820dec705131d06d6041807f013106be063876f0389005e0418679002d055638289a68273055409c8327002209620d6c95f123a17bc4d140ef81de2082062c5790af60312096c2c90c220a3c0a140f3825a03ca0d4c3510dcd069e4e28721135d03465198008805b032404a4005805a001406840e7805a001407341a1805a001462e419b800a298203ac00500e905be002802d0c9505b60028308827700b41244019805a001400c4109800a1cea07ac02d176d03ce002851c800700b400140db805a1c9a064c02d1425031e01680050e9d02de002802d0e9501c6016800500e1014e0028052814f00143a24097800a282a04ac00515dd023e1c584bf0a250236016827c81170d443738831150a1b1c11a877f12e613244b04089924e26bc4db87bb137901ee26f88f080db1b043648201124a0c844d6406b932e14544bc406980d2246441f898880d3099436289170bda25e2017c39d0aee2fcc2fb86770b8a224c2cc402d805e226c016825d115501461ce860506a627d2017c49d112e00bc45b803b098209dc3a8882304ca228c028870d1121014601788b7005a22ac16082b711122954446403185aa0a92016c06d112200c4446802f116e00b444d806b005e22dc01d8069005e0142035c2c300d500c601788b7006200bc45b803b00da224415b80698d8a20843fc8069060d01b638688a280d720a4442402d805e00b4028c8b7006317544598709114500b6028800b113e11c444b84c1005900be38288a2805b00bc0168031165a01a62b888ae80a3228c38288b6809f14645ce4005800a02da026c5d50cca231201bc6b7043a061c2ce400580f6001446380c91196237c01b86c7104a0b7404a86ff11ed00e61538363055d00de06d808d11be) (ReplayFast.packedGroup 6 0x1340068933056e1b1440d8a95009e010c37f899b05fe009c024890306de053c00f400d837a26643868949001a246c160804d107e206c53486ff0032266a013c1bd13320134386894912360b0441f881b14d2006600d8076801b1bfc0068993037a2664021899b004e00644c882c90df20a9c3318051837e1aea00cc04d133607140de89991336010401386c5103629a40d9828907110036027804300a2257437f899b003226440d98577163e003420f89ee803301340de899912de11bc40d8a8d00320106027804d008606f44cc85ed0baa17ac48d80411325013e02b896f0e1a2524026804f132206f44cc897f0982009c363881b017a021c2f685d51236264c1898a551206007c4994087837a26644b7897f09821c344a4804d004e1b1c40c885510421fe440d8a69132a1fcc0fd801b1266024c48d40578dfe266a024c04905690136384899680871c242a1897f037a266402184c112dd010e0de8999132e150c4bf804313261bfc4cd80270d8e206c53487ff1336009c0de89990e1a25244308995051218d402680c30d36109c4724043847606f44cc870d1292150c4bf80570a62010c043857717ea0e0c08f896e810f1c344a480430476076c0de8999132e150c4bf8531007626443f2881b103229a442a86ff13360abc06784a50d561acc4ca8a9f0ca602c203ec2cb14f6032c57e4043837a266416082b70086246a03cc2ef00e701e417b40578cc61c344a481bd133200ec4308543047625fc33a8679132e264c4ca85d50dfe266c14480270c6a030c36288c51036208453487f90e8e2392013c02712dd00661b5864500321642013c98f016e0ac40de8999013a009c4c881b316de0a844a482c312060c74096808712fe2574439860b0bf2265c05f8992804f02dc4c7809d04fe06f44cc886100e6240c16184cd12922bb44548993004e1c6c4cb40278ad2173c3a0881b151a05cc534864500ae009c374851b044a05b2039c0b7131e027415881bd13320c744bf807d1292013c4cb810312ba1794039882110321fe442a809280fb06f44cc82b1016e263c04e831d12fe130403e8aed12ba1c6c4c9836b132e1914406409d837a266448d82c50582240c04e8948816f02dc49940bf8186265205bc98f037a266415b870d129102d611d871c816329a45468645037a26642ef803b10c21fcc36b856b06da1e0c09b80f280ef1fcc4ca404180a2257200cc645037a26642ef8a8d14d204dc52c819510c21324020838706d6091457482f9044a124c09580b1051a15bc2b689330336006414d801b016a252416d8902809f06f44cc86450bbe25fc407881b14d2296426080b7017a013c40c88551042202c01d80bf0582006c5b288770e9a01dc331836700321be42988474817f06f44cc86450bbe25fc407881b14d22964260891b017e0be417f89330592030439a833100ed030617f8933037a2664407881910aa20843fc80930f6502fe0de8999101e206c53488a90dd102de28d8c7b0ddd024e00581bd133200ec1648795054e2d9c154823b037e02fc06786f907a6198c4ae85ad0126159c0a180b6817f002c4c940b780162642053c2ed0065025e0ae81fe811f19cc12180d502b6123402c82ae807b1bb400581f8803f06f44cc896f099a02fc52c8a95092a007c08c89490dba1c34076401f837a26644b784cd017e296424a886114d20af454a801f092e00ec01e8341050e01be5c381d8807b02fc2668a59092a146c28c8a69057a2a5400f8c0b014e1e943b480970ec2025401e8291186205f4064403d899a1fbc4118a89017e0af454a8a59092a007c28d8519092e00ec17f82870f060d0c0bf8371034a2b0c0b484ce803f1ab4371829080370b0436e80ed0bda20fc1348821104a202c3ba82dd0036007c037803d065e210c19982f90dca1b8c17f80970eb62d243b087b70cc610b422a80b702c605140a4808f018224bc16586f905de0a9c129823a8183145406b897f0a861be201ec2c104d220fc41282dd1042202c2f6806f007a2d640ec406f8606049a01ec24d0bda0b0441f88211016007c13487750036209416e881910aa206c534803b018201bc0a6814702a20cd437286e306020bfc5a48117012a1dac062803d076a0eec04784a9018e1454499882912fd031e497882912d90316160883f10421dd413485ed038e19940ec401f8c8e07b200dc01b003e07c2060c24d018201c603886208183199c0ec40b7858220fc4108775103629a413485ed02ce02dc12580c0816f19fc21686e9016e0c0404a40c1858a2f1204ec17105960c3438d8272811f23fc28a8902810f0314150405592ea13040c2878114d2264c4dc86d912ea0a543358c250dda02c408782f90281014e0ab804980620872000c705000100fe0b580d9021500be49880299306246407b8946804b109c218876c800b1d5c6124001804a24d40028001039a002c0de80290e0e0ba44a58905067612f42094029804a24d438189a3123a00bc4cf89a102be00a2017c00b037a009449a8001000a18340e6803f0e0e00bc516894b0f260842012c001000a0b345ca811d00aa18345568acb097a1c0c3e889050b06268c1d781cd10ca002c38381bd0f66252c0608759106220ac41b87bf0eae0b743a689e509e613d419f83ff01620274091837103021e843d3891d0ebe014c13482bf04c6))) (q (q (ReplayFast.packedGroup 6 0x7d410d80b10b46004c0ce844b08920d7c05684bb0002002c086890100961b1c40d8a690dd601bc1d2404b800226f44e081f90abe25ea019c001000a0be400b82a90562008c0058125004a00cc19b801b137a27044938955136e18d413485d9012100de086801b016500ce00b82a916c615dc02f859c804b0bdc157800b006600640128083186e0772019c21b00ba28a2012c00105520abc3bd86f9066e0b7a002c2f70266005c1578023001605940128033000a00ac3b8801516c6061c00c83b10b46020401b84bb096a0f1c1d440058046005c012813302ca1c2408782f905520abc005808300fe2ce412b825103b6004c10e86f90a62017c02585cb0c120ea425b84bd0002002c00681250f661bac1be882b000a25ea025c69f0b46105c0258463078a12da02fc2970381012e20b8b6108c500ce38482af006600ac12b810880670bdc157800b0af6061c00c815b07621672015c1dd0cda075c2f986f9088e12344684025800204cc0b2870905f20aa41578125146a074c08282d5039607d42d1835f004a21fc00587b3021a1bac41887bf092625c2012c771043a12d437c84bb078e19cc5574017801601e4025800b012e095437c80170e1206d407084af0305005e000800b0096025c12a825300560bc45ae82f9054e0ac437c8531041a033c01181250e3a150c00b876305aa241c019810d12021b1c40d881914d2215437584a51471005e00082b1047e002c0068125002e148c1658579021a006c4de80331382249c49f895503f202cc2e1863500be172c11c8025029601c200dc12500d2206c53486eb00360e9200bc001056201fc067800b001a04944258017120e00cc48080691036206453488550dd6244c51c402b8016012c04b82550df202a42bc802b036a12bc35c402b8096002c087809704a60a9c15882550df214c4011800d024a1c242a1870d117a00ac08682cb016601a440d878109ea01ac00dc315003603f2059c001001600344de89c105da07e40bb8b86815f000457989bc813b15e41a785a0812f143410c80610699012e0058059042e012a02cc6f70031012e005804b01c60d5a025c00b009a0a9c02582cb1466083402c823b0e1a1be43848189042a15ec0ce80e5095a01ec46c830b00ee107414c85a080f70bc406582288097083402c823b0e1a1be410a800b009a0a9c02580d901f6040404e819c8097000410680590e1208ec386804b0df2062410a800b009a0a9c158802305d601ec000800b009a0a9c1758015141a19dc02e81750bf2195c1d38205009e0f341e7809680f70004331857b024a029c03a84910c222e2c220407580161b1c40d807503b22544057893a80eb1ffc534800b001a01d428a806b0c6a037a03acb0f0dd61fcc17f895280b30004005804d054e0ac40bc8023024a01ec37c80b50166038c06e819d0ce61c7456782c7066e0bc4087834d0242027c000819700161ecc00686c71036208c5348a890e66268458786c7103629a437583050dce1e043f98075136a249409d819300b213da059c00100160134153802300f61be405a808d120e02ca05ac0010cda283438e815914f902ce005804d054e0ac4092809f0d8e206c40c8a690ffe21544c08663019e002c0068913134202cc278862f0a4e15c431a899f0cda268a059c6eb0fe60be44d182f10ce605640ce409f80022692046c001139101ee000800b009a0a9c15880cf0a6205743b8817b0486185448389a5001600344e386c71032215448989808047002c011807b0df2023400c8217013d0236000808d055e06fc03d86f9138a00ec4df80b3146a076c49489b90bba269c3848543138628643fc8821118102ce03d86f9013f08ec4d3408d801601cc03d800b00f2094c15382b10df2033c4d380010a6227142a1898d01ae25f203dc02300f6023404f8ca10a19027e005834d00c204cc22d408d8002198c4e282af055206fc3bd82b10ce619dc4e189b906ba1fe441089dc80f7008c0058019031a01ec157401985de006417b407b8002002c02682a7004628344dc8663137e083410a8255010e0674339807b011a039416882cb020203ec38e809d80ee013c503801105e10236005804d054e0374046870d134d0236000890f138a270c2ea82b10ae215ec0bc887d0016003409282eb04fe25f41fe89dd099a22e440d87ff06ea18bc31883e90b4202341af809f000d01ee00089c513861754005804d054e0ac42b880cf02f221f4006812505920b541678941121e255c4ee881b1042208c4be87ff10162a2423584cd0c5e099c05d88b900b309ec0164023801601fc011815901c60d5c2864023855e008c37c848d02b60162011c2af00fe02040118009031e2d8c0c3818d0cf60bdc0ad8115076202ca011c00105520abc03f80150af21234352811502a6027433685bf0b72100402e80b50b3608cc1778023047a0cdc03382ab0e3a106c03d8564816b15e41a4409d810201fc04e867a80a3000433189c505520abc15880508163000405a86f8813b1c244d3409380160032043c189045d01de225843f0ac901ce286834d00af01840998b12809f04fc193404d831a01cc5bd40438dd224d417f894a80031bec0aa80010e0a25c2020c35f084500b61f483e700590036006898e804f034c054401f859609b40e782f0803304cc008400d808206f44cc870d1292) (ReplayFast.packedGroup 6 0x5401280228007004c4a785d51222003c49582bd11f60e0c00a800d0d86206c52c8947128a11a41c683af10a209ec13c8283050a000c24a80070f4e10241b8809b12a1009637f81248047251c006894508d20212008c4ef002100862778484803f13bc1fc400980120232005c00b003d007600e80b8803700840d040198356027a006c05b0019005e0d88910802b00c410e871080270ac45b38910801f27cc49a40018002065a006c00112a90026000819700a60722002c0050016002403f800d055e2ce412981db05de0bdc17381330025003600480050016049403c825304aa085c15386f9056200341d98543001e03b44d381a910622a1400a400f800200240058079001a095437c8543134900360008009001601e412a86f9042e094c1068005024a06d438485590aba1c3453c865b001e1ae41388017138a262c00682ed127e029c374857d1062148c3df81f912f60ae4486400d8002002c006898b08e20a9c16586571202012c020830a802f00040028009001601e412a86f9036a1c2453c853104a60a9c15880cf024a005c16580190cad005e0008009000a002c03c82550df206d43848a790a62094c15382b1019e049400b88bd05aa0bc400cc2f91202075441680d71319005e000803b0012003c35c8005123e002c03c82550df206d43848a790e1a094c15382b1042e08340068125049e03c439287c50d8a15f4051802f1036006439784710f06078c143801a801f0004002800b00f2095437c81b50e12196c53c870d0ab615842ae85590a62094c15382b10426085c106800d024a1adc23380ab069e0d541ac81e5164a108c5fa80ff05aa1c9403389cb07b6005c3c5839f071e00a4053837f00a90026000803305e20be4004800b00e601640c886b9001e08340268005024a008c4e289af0f12249c01286e90cc620c437c87eb04761dc406a81bb01122c9438f402380160024039804d054e00cc17882f9056201640c886b9001e083400280370596079437c802300560672011c0010cc6011c04088ed0ce6112421f80e504b629e430e84ad00460f8424840378002002c0048073009a0a9c01982f1066e01640c886b9001e0bac06e84848067002c0048073009a0a9c158805903221ae4007820d031205641a68a7f00c604c44768aeb00661be43b884848067000400281250cc619cc53c8019138a027c38680a6803320f44f1881b0ffe189c49189ab0e5a24ea007c00b001e0bc400c834c801f089c16a81e50df20b24005804d159e01640c88189042a04e4027800f0057038c2424025800227144de8853135d008e09286c5105a206c4df8937061d003e0008a7f001e039200cc001044e0b540f286f9001601345678059032206240ac8039025e04d453f800f895a19cc03b871c8013001400582af0012074c0e5850d001e086c17380570025003e00282a9059229bc15781cb003207dc0828709001e12343b8808f004a026200cc66104660fca007ca6f0e120aa416482af03a60ac400281250df2003c1a8804310622a1404f80158d8a26742e7899e801f26c402889b880130abc002800b0012196c007818d00320bdc0ad868d0df1003e00080050012196c38486610c620aa415882af00160034092850d03ba08cc087866d0e160bbc37c86950d2e0aac17c8531091a1dc404c82cb0616310402380a1021a03b40ea84f50faa1d4c3df8a85106a046c363803c8013000415482b1055e001400786b9031e14340ee85b50afa16ec00480a50df2234411d8771087a005453c80b1159a2af4392887f013e01b440d8a8d0a01005638582210d3d003e00082a905620abc0df80050016003c0ee8015031a2dec00c82f705f2020410d815b07f21c2437c86630d22008c4e289bd135e26dc49381a70ba620c422987eb06be14fc49f830b0a52108a011c83d0076278c12d8318801f000423382a905620abc002800b024a2d8c286821d015a0d3c1aa802304320bbc17c81330026019c24686f90cc619b42dc833714f2093c193871d0596011c0fe802b001e01a441680ee801f00044e2800f009500ae22e83dc804700045b182a905620abc002800b001a049403280610026123437c86630cda16e41278023002e1c3455e80ed09d2011c1d5843b001e022c4d3401794f2049400b835a8047018416582d30279005e000824f05e602bc28a8234800b005c157800516f60bbc17882530466021c01181dd0aee1ae42d0834f0159008e0008017055e00145bd82ef04a608cc10c806500c208b40158087041a0bc415482b1004604940e982c9020a0b54537821b0b3a02c4053819d0d6e198c225844909760004480807480570abc015810502c21adc2bc80d1033a19cc37c8025887a1a7a002c017055e00140c682530461001600b82a9055e0014019823d0cbe107c0128b6303a6017402f8ac4804b0004005800505ee04cc019863105f2005c15482b10046049401b82ab0dd20b2441980250036202c4de89c1136e249c1bb8954806f005c19b82a88067001400b8033006e017615482af0b72076c19b80b0806f000400b80050066041401282f70266043c17c82a905620abc011800b024a086c00c801303ba02b40418257151e0fe437c83370e3a14c42ac855d08460c2c01b4033800a0bdc09982f9002e0aa415882af0046002c0928033146a074c16a8a6f0396)) (q (ReplayFast.packedGroup 4 0x1bfc4ce801700161bfc37e800f000e024c4d185df0d8e206c52c8029147a073400d89a0802f1bfc4b8400d84ba1bfc046400b801a1bfc18b800b05de0bc403d801700fa021c42d8253036a009c157400d862e002c0064025951a25c449a899d123a00944cf401b951a00ac31f8a590ad600ec17280f50f0609ec00d84970516205a015c63d0c7e0252014c46b0a2e2292012c19f01cd004604982af031a2dec17b831b04360042011c6ff013d000e15b8002802b136406e801505fa2ce427c401d8aee17e400e81e903a610042cd834b006a238200ec57b16a9004e1fd80131785005e18b825e802b08745d94013841a23e4177400d862e2be453d80cb053e0a8c16481b8800f001437f89348007003c384892b001e244415e8013129e000c4a1801712a623ec006894701862542001c92b057a23ec4888013001e0ac40018017000e251c006c3650091001e26f8045007e06744a789530baa127400a835f003a00344a28867055a001a00ec4710125005624e845907b611241c988ad0df1000e009894f1222003c49582bd11f60e0c00a8947071a137c02289530baa00344a286c308d2206c4108a591016000c2b485a70aea25343088c2f07c20d7c2278493000e1a04111840d0039000e4a9800f12560af447d89110006004c4a785d50706) (ReplayFast.packedGroup 3 0x287010dfa008c00184bd0012002c04986ff000202340e4800d01ba005400882af0ee2154c10e825305de1ae425b82f70de223e4379857916fa03e400f83cb020d000e01186fd00061bfc4a54003801e002c003800301261bfc4b8899f0032268c363881b104229643ff880b0ff200a44d0809312e211ac0e688650016001c001803b0ae222e43328267143209ec13c8013005a0254123862e801f1bfc12e80090016024c3f481d10042062c286801d015a070404e40098dfe027c37f800b001e005c046894b0012097412d86c510362a344248024802f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2223612 : (runProg 6 (evenMask 217) (s2223612,get4 s2223612 0) p2223612).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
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
  intro h48 h58 h91 h93 h106 h117 h122 h127 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u29 := (R u93 Z1428 93)
  have u95 := (R u127 (R u93 (R u91 Z1573 91) 93) 127)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u125 := (R u127 (R u121 (R u93 Z3144 93) 121) 127)
  have u63 := (R u127 Z3211 127)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u93 (R u91 Z1255 91) 93) 121)
  have good : Claims4 f s2223612 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3805,(R u1 Z16 1),(R u1 Z16 1)⟩,Z992,(R u6 Z1915 6),Z2681⟩,⟨⟨(R u71 Z312 71),Z3940,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1270,(R u121 Z2107 121),(R Z2880 u64 64)⟩,⟨⟨Z563,Z4022,Z563,Z563⟩,Z1496,Z2315,(R u128 (R u127 Z3294 127) 128)⟩,⟨⟨(R u1 Z804 1),(R Z4124 u48 48),(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1745 u106 106),(R Z2537 u117 117),Z3531⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3862,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1069 6),(R u70 Z1951 70),Z2699⟩,⟨⟨Z391,Z3962,Z391,Z391⟩,(R (R Z1319 u89 89) u122 122),Z2190,(R u57 Z2919 57)⟩,⟨⟨Z633,Z4042,Z633,Z633⟩,Z1520,Z2357,Z3318⟩,⟨⟨Z863,(R (R Z4142 u48 48) u117 117),Z863,Z863⟩,Z1784,(R Z2592 u122 122),Z3632⟩⟩,⟨⟨⟨Z163,Z3901,Z163,Z163⟩,(R u7 Z1113 7),(R u71 Z1997 71),Z2761⟩,⟨⟨Z440,Z3980,Z440,Z440⟩,Z1393,Z2226,Z3052⟩,⟨⟨Z682,Z4061,Z682,Z682⟩,(R u1 Z1649 1),Z2413,Z3372⟩,⟨⟨Z902,Z4162,Z902,Z902⟩,Z1824,(R Z2641 u123 123),Z3712⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3921,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1172,Z2054,(R Z2804 u117 117)⟩,⟨⟨(R u91 Z516 91),(R Z4000 u48 48),(R u91 Z516 91),(R u91 Z516 91)⟩,Z1416,Z2268,Z3167⟩,⟨⟨Z739,Z4106,Z739,Z739⟩,Z1695,(R u128 Z2471 128),Z3470⟩,⟨Z954,Z1850,Z2659,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1002,(R u6 Z1923 6),Z2685⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3945,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1275,Z2126,(R Z2884 u64 64)⟩,⟨⟨Z577,(R Z4027 u117 117),Z577,Z577⟩,(R Z1502 u29 29),(R Z2325 u125 125),(R u128 (R u127 Z3298 127) 128)⟩,⟨⟨(R u65 Z824 65),Z4128,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1751,Z2560,Z3568⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3868,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u6 Z1077 6),(R u7 Z1965 7),Z2723⟩,⟨⟨(R u65 Z405 65),Z3966,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R (R u91 (R Z1371 u89 89) 91) u95 95) u123 123),Z2195,(R u57 Z2923 57)⟩,⟨⟨(R u6 Z650 6),Z4046,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R (R Z1560 u27 27) u29 29) u63 63),(R Z2376 u106 106),Z3323⟩,⟨⟨Z873,Z4147,Z873,Z873⟩,Z1795,Z2613,Z3644⟩⟩,⟨⟨⟨Z189,Z3905,Z189,Z189⟩,(R u7 Z1127 7),(R u71 Z2003 71),Z2768⟩,⟨⟨Z459,Z3984,Z459,Z459⟩,(R u91 Z1403 91),Z2237,(R Z3076 u58 58)⟩,⟨⟨(R u7 Z695 7),Z4093,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1661,(R u127 Z2418 127),Z3380⟩,⟨Z925,Z1828,(R Z2646 u123 123),Z3718⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3925,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1181,(R u57 Z2067 57),Z2812⟩,⟨⟨Z529,Z4004,Z529,Z529⟩,Z1421,(R Z2272 u106 106),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z763 u48 48),Z4110,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1704,(R u57 Z2490 57),Z3491⟩,⟨Z973,Z1869,Z2663,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3833,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1025 u5 5) u29 29),(R u70 Z1938 70),Z2689⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3953,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1292 u58 58),Z2135,(R u128 Z2893 128)⟩,⟨⟨Z584,Z4032,Z584,Z584⟩,(R u93 Z1511 93),Z2329,(R u128 Z3302 128)⟩,⟨⟨(R u65 Z837 65),Z4133,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1768,(R Z2567 u58 58),Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3876,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1091 70),(R u7 Z1974 7),Z2753⟩,⟨⟨Z421,(R Z3970 u117 117),Z421,Z421⟩,Z1375,Z2214,(R u57 Z2927 57)⟩,⟨⟨(R u70 Z664 70),Z4053,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1611 u64 64),Z2382,Z3333⟩,⟨⟨Z884,Z4151,Z884,Z884⟩,Z1800,Z2619,Z3663⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3913,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u71 Z1142 71),Z2017,Z2791⟩,⟨⟨Z478,Z3992,Z478,Z478⟩,(R u91 Z1407 91),Z2254,(R u128 Z3097 128)⟩,⟨⟨(R u7 Z706 7),(R Z4097 u117 117),(R u7 Z706 7),(R u7 Z706 7)⟩,(R u65 Z1676 65),(R u127 Z2424 127),Z3386⟩,⟨Z931,Z1836,Z2650,Z3733⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z3929 u117 117),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1207,(R u57 Z2076 57),Z2839⟩,⟨⟨Z551,Z4008,Z551,Z551⟩,(R (R (R u93 (R Z1477 u89 89) 93) u95 95) u125 125),Z2278,(R u128 Z3199 128)⟩,⟨⟨Z784,(R (R Z4115 u48 48) u106 106),Z784,Z784⟩,Z1716,(R u57 Z2499 57),Z3509⟩,⟨Z977,Z1880,Z2667,Z3783⟩⟩⟩,⟨⟨⟨⟨Z35,Z3858,Z35,Z35⟩,(R (R Z1053 u69 69) u117 117),(R u70 Z1946 70),Z2693⟩,⟨⟨Z368,(R Z3958 u106 106),Z368,Z368⟩,Z1312,(R Z2142 u58 58),Z2901⟩,⟨⟨(R u93 Z618 93),Z4038,(R u93 Z618 93),(R u93 Z618 93)⟩,(R u93 Z1516 93),Z2346,(R u128 Z3309 128)⟩,⟨⟨Z854,Z4137,Z854,Z854⟩,Z1777,Z2583,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1100 70),(R u71 Z1988 71),Z2757⟩,⟨⟨Z431,Z3974,Z431,Z431⟩,Z1389,(R Z2221 u123 123),(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z673 70),Z4057,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1634 u95 95),Z2409,Z3341⟩,⟨⟨Z894,Z4156,Z894,Z894⟩,Z1815,Z2627,Z3696⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z3917 u106 106),(R u70 Z273 70),(R u70 Z273 70)⟩,(R Z1158 u95 95),Z2042,Z2797⟩,⟨⟨(R u91 Z506 91),Z3996,(R u91 Z506 91),(R u91 Z506 91)⟩,(R u91 Z1411 91),Z2258,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z723 71),(R Z4102 u106 106),(R u71 Z723 71),(R u71 Z723 71)⟩,(R u65 Z1684 65),(R u128 Z2464 128),Z3415⟩,⟨(R u91 Z939 91),Z1846,Z2654,Z3743⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3933,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u57 Z1225 57),(R u57 Z2083 57),(R u127 Z2850 127)⟩,⟨⟨Z557,Z4012,Z557,Z557⟩,Z1481,Z2303,(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z792,(R Z4119 u106 106),Z792,Z792⟩,Z1731,(R u121 Z2522 121),Z3517⟩,⟨Z984,(R (R Z1904 u69 69) u117 117),Z2677,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3806,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z998,(R u6 Z1918 6),Z2682⟩,⟨⟨(R u71 Z313 71),Z3942,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1271,(R u121 Z2109 121),(R Z2881 u64 64)⟩,⟨⟨Z568,Z4023,Z568,Z568⟩,Z1497,Z2317,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨(R u1 Z806 1),Z4125,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1746,Z2541,Z3559⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3863,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1073 6),Z1952,Z2703⟩,⟨⟨(R u65 Z396 65),(R Z3963 u48 48),(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1320 u89 89) u122 122),Z2191,(R u57 Z2920 57)⟩,⟨⟨(R u6 Z638 6),(R Z4043 u117 117),(R u6 Z638 6),(R u6 Z638 6)⟩,Z1525,Z2359,Z3319⟩,⟨⟨Z866,(R Z4143 u48 48),Z866,Z866⟩,Z1786,(R Z2593 u122 122),Z3633⟩⟩,⟨⟨⟨Z164,Z3902,Z164,Z164⟩,(R u7 Z1116 7),(R u71 Z1999 71),Z2762⟩,⟨⟨Z442,Z3981,Z442,Z442⟩,Z1394,Z2227,(R (R Z3073 u58 58) u64 64)⟩,⟨⟨Z686,Z4090,Z686,Z686⟩,(R u1 Z1650 1),(R u127 Z2414 127),Z3373⟩,⟨⟨Z905,Z4163,Z905,Z905⟩,Z1825,(R Z2642 u123 123),Z3713⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3922,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1174,Z2059,Z2806⟩,⟨⟨(R u91 Z519 91),Z4001,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1417,Z2269,Z3168⟩,⟨⟨Z745,Z4107,Z745,Z745⟩,Z1696,(R u128 Z2473 128),Z3472⟩,⟨Z957,Z1851,Z2660,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3829,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1003,(R u6 Z1924 6),Z2686⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3946,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1277,Z2128,(R Z2885 u64 64)⟩,⟨⟨Z578,Z4028,Z578,Z578⟩,(R Z1505 u29 29),(R Z2326 u125 125),(R u128 (R u127 Z3299 127) 128)⟩,⟨⟨(R u65 Z828 65),Z4129,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1754,(R Z2562 u58 58),Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3873,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1079,(R u7 Z1967 7),Z2724⟩,⟨⟨(R u65 Z409 65),Z3967,(R u65 Z409 65),(R u65 Z409 65)⟩,(R (R u91 (R Z1372 u89 89) 91) u123 123),Z2198,(R u57 Z2924 57)⟩,⟨⟨(R u6 Z651 6),Z4050,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1587,(R Z2378 u106 106),Z3327⟩,⟨⟨Z875,(R Z4148 u117 117),Z875,Z875⟩,Z1796,Z2615,Z3653⟩⟩,⟨⟨⟨Z190,Z3906,Z190,Z190⟩,(R u7 Z1129 7),(R u71 Z2004 71),Z2770⟩,⟨⟨(R Z469 u106 106),Z3989,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u91 Z1404 91),Z2238,(R (R Z3078 u58 58) u64 64)⟩,⟨⟨(R u7 Z700 7),(R Z4094 u48 48),(R u7 Z700 7),(R u7 Z700 7)⟩,(R u65 Z1670 65),Z2419,Z3382⟩,⟨(R u91 Z926 91),Z1829,Z2647,Z3719⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3926,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1193,(R u57 Z2070 57),Z2813⟩,⟨⟨Z538,(R Z4005 u117 117),Z538,Z538⟩,Z1427,(R Z2273 u106 106),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z772,Z4111,Z772,Z772⟩,Z1707,(R u57 Z2493 57),Z3498⟩,⟨Z974,(R Z1874 u5 5),Z2664,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3835,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u93 Z1032 93),(R u70 Z1940 70),Z2690⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3954,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1293 u58 58),(R Z2138 u58 58),Z2895⟩,⟨⟨(R (R Z601 u5 5) u29 29),Z4035,(R (R Z601 u5 5) u29 29),(R (R Z601 u5 5) u29 29)⟩,(R u93 Z1512 93),Z2334,(R u128 Z3304 128)⟩,⟨⟨(R Z840 u89 89),Z4134,(R Z840 u89 89),(R Z840 u89 89)⟩,Z1773,Z2570,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3877,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1093 70),(R u7 Z1976 7),Z2754⟩,⟨⟨Z424,Z3971,Z424,Z424⟩,Z1386,(R Z2217 u123 123),(R u57 Z2928 57)⟩,⟨⟨(R u70 Z667 70),Z4054,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1612 u64 64),Z2393,Z3335⟩,⟨⟨Z886,(R Z4153 u117 117),Z886,Z886⟩,Z1804,Z2623,Z3668⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3914,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u71 Z1148 71),Z2023,Z2792⟩,⟨⟨Z481,(R Z3993 u106 106),Z481,Z481⟩,(R u91 Z1408 91),Z2255,Z3098⟩,⟨⟨(R u71 Z714 71),Z4098,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u65 Z1679 65),(R u127 Z2425 127),Z3388⟩,⟨(R u91 Z933 91),Z1837,Z2651,Z3735⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z3930 u117 117),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1210,(R u57 Z2078 57),(R u127 Z2840 127)⟩,⟨⟨Z552,Z4009,Z552,Z552⟩,(R (R (R u93 Z1478 93) u95 95) u125 125),Z2297,(R u128 Z3200 128)⟩,⟨⟨Z786,(R Z4116 u106 106),Z786,Z786⟩,Z1720,(R u57 Z2502 57),Z3510⟩,⟨Z978,Z1883,Z2674,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3859,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1057,(R u70 Z1947 70),Z2694⟩,⟨⟨(R u1 Z370 1),Z3959,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1316 u89 89),(R Z2143 u58 58),(R u128 Z2902 128)⟩,⟨⟨(R u93 Z622 93),Z4039,(R u93 Z622 93),(R u93 Z622 93)⟩,(R u93 Z1517 93),Z2348,(R u128 Z3310 128)⟩,⟨⟨Z856,Z4138,Z856,Z856⟩,Z1778,(R Z2588 u122 122),Z3619⟩⟩,⟨⟨⟨Z141,Z3897,Z141,Z141⟩,(R u70 Z1102 70),(R u71 Z1991 71),Z2758⟩,⟨⟨Z433,Z3975,Z433,Z433⟩,Z1390,(R Z2222 u123 123),(R u57 Z3001 57)⟩,⟨⟨(R u70 Z676 70),(R Z4058 u117 117),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1640,Z2410,Z3351⟩,⟨⟨Z896,(R Z4158 u117 117),Z896,Z896⟩,Z1817,Z2633,Z3707⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3918 u106 106),(R u70 Z274 70),(R u70 Z274 70)⟩,Z1163,Z2043,(R Z2800 u117 117)⟩,⟨⟨Z507,Z3997,Z507,Z507⟩,Z1413,Z2259,(R u57 Z3122 57)⟩,⟨⟨(R u71 Z727 71),Z4103,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u65 Z1685 65),(R u128 Z2467 128),Z3433⟩,⟨(R u91 Z942 91),Z1847,Z2655,Z3746⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3934,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1226 57),(R u121 Z2102 121),(R Z2855 u117 117)⟩,⟨⟨Z559,Z4019,Z559,Z559⟩,Z1492,Z2306,(R u128 (R u127 Z3291 127) 128)⟩,⟨⟨(R u1 Z795 1),(R Z4120 u106 106),(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1741 u106 106),(R u121 Z2523 121),Z3519⟩,⟨Z986,Z1905,Z2678,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1000,(R u6 Z1920 6),Z2683⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3943,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1272,(R Z2112 u106 106),Z2882⟩,⟨⟨Z574,(R Z4024 u48 48),Z574,Z574⟩,Z1499,Z2320,(R u128 (R u127 Z3296 127) 128)⟩,⟨⟨(R u1 Z809 1),Z4126,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1748,Z2551,Z3564⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3864,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u6 Z1074 6),Z1958,Z2721⟩,⟨⟨(R u65 Z399 65),(R Z3964 u48 48),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u91 Z1356 91),Z2193,(R u57 Z2921 57)⟩,⟨⟨(R u6 Z644 6),Z4044,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1526,Z2363,Z3320⟩,⟨⟨Z868,(R Z4144 u48 48),Z868,Z868⟩,Z1789,Z2594,Z3635⟩⟩,⟨⟨⟨Z187,Z3903,Z187,Z187⟩,(R u7 Z1120 7),(R u71 Z2000 71),Z2764⟩,⟨⟨Z450,Z3982,Z450,Z450⟩,Z1395,Z2231,(R (R Z3074 u58 58) u64 64)⟩,⟨⟨(R u7 Z691 7),(R Z4091 u106 106),(R u7 Z691 7),(R u7 Z691 7)⟩,(R u1 Z1653 1),Z2415,Z3375⟩,⟨⟨(R Z919 u27 27),Z4165,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1826,(R Z2644 u123 123),Z3715⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3923 u48 48),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1176,Z2061,Z2807⟩,⟨⟨Z522,Z4002,Z522,Z522⟩,Z1418,(R Z2270 u106 106),Z3178⟩,⟨⟨Z751,(R Z4108 u117 117),Z751,Z751⟩,Z1698,Z2483,Z3488⟩,⟨Z963,Z1852,Z2661,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3830,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1004,(R u6 Z1925 6),Z2687⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3947,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1286,Z2130,(R u128 Z2887 128)⟩,⟨⟨Z579,Z4029,Z579,Z579⟩,(R u93 Z1508 93),(R Z2327 u125 125),(R u128 (R u127 Z3300 127) 128)⟩,⟨⟨(R u65 Z830 65),Z4130,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1760,(R Z2563 u58 58),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3874,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1086 70),(R u7 Z1968 7),Z2725⟩,⟨⟨(R u65 Z412 65),Z3968,(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R (R u91 Z1373 91) u95 95) u123 123),Z2200,(R u57 Z2925 57)⟩,⟨⟨(R u6 Z653 6),Z4051,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1601,(R Z2380 u106 106),Z3328⟩,⟨⟨Z880,Z4149,Z880,Z880⟩,Z1798,Z2616,Z3656⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3907,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1130 7),Z2005,Z2771⟩,⟨⟨(R Z472 u106 106),Z3990,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u91 Z1405 91),Z2239,(R u128 Z3095 128)⟩,⟨⟨(R u7 Z703 7),Z4095,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u65 Z1673 65),(R u127 Z2420 127),Z3384⟩,⟨Z928,Z1832,Z2648,Z3721⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3927,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1194,(R u57 Z2072 57),(R u127 Z2837 127)⟩,⟨⟨Z540,(R Z4006 u117 117),Z540,Z540⟩,(R u93 Z1462 93),(R Z2275 u106 106),(R Z3183 u58 58)⟩,⟨⟨Z777,(R Z4113 u106 106),Z777,Z777⟩,Z1710,(R u57 Z2496 57),Z3500⟩,⟨Z975,(R Z1875 u5 5),Z2665,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3837,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u93 Z1035 93),(R u70 Z1941 70),Z2691⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3956,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1295 u58 58),(R Z2140 u58 58),(R u128 Z2896 128)⟩,⟨⟨(R u93 Z609 93),Z4036,(R u93 Z609 93),(R u93 Z609 93)⟩,(R u93 Z1513 93),Z2335,(R u128 Z3305 128)⟩,⟨⟨Z845,(R Z4135 u117 117),Z845,Z845⟩,Z1774,Z2571,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3878,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1095 70),(R u7 Z1977 7),Z2755⟩,⟨⟨Z425,Z3972,Z425,Z425⟩,Z1387,(R Z2219 u123 123),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u70 Z668 70),(R Z4055 u48 48),(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1613 u64 64),Z2395,Z3337⟩,⟨⟨Z889,Z4154,Z889,Z889⟩,Z1806,Z2624,Z3689⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3915,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u71 Z1152 71),(R Z2033 u48 48),Z2793⟩,⟨⟨(R u91 Z503 91),(R Z3994 u106 106),(R u91 Z503 91),(R u91 Z503 91)⟩,(R u91 Z1409 91),Z2256,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z717 71),Z4099,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u65 Z1681 65),(R u127 Z2427 127),Z3390⟩,⟨(R u91 Z935 91),Z1839,Z2652,Z3737⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3931,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1212,(R u57 Z2080 57),(R u127 Z2841 127)⟩,⟨⟨Z553,Z4010,Z553,Z553⟩,(R (R u93 (R Z1479 u89 89) 93) u125 125),Z2299,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z789,(R Z4117 u106 106),Z789,Z789⟩,Z1722,(R u57 Z2503 57),Z3512⟩,⟨Z979,Z1889,Z2675,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3860,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1060 6),(R u70 Z1949 70),Z2695⟩,⟨⟨(R u1 Z373 1),Z3960,(R u1 Z373 1),(R u1 Z373 1)⟩,(R (R Z1317 u89 89) u122 122),Z2170,(R u128 Z2903 128)⟩,⟨⟨(R u93 Z625 93),(R Z4040 u48 48),(R u93 Z625 93),(R u93 Z625 93)⟩,Z1518,(R Z2351 u48 48),(R u128 Z3316 128)⟩,⟨⟨Z858,(R Z4140 u48 48),Z858,Z858⟩,Z1780,(R Z2589 u122 122),Z3620⟩⟩,⟨⟨⟨Z161,Z3898,Z161,Z161⟩,(R u70 Z1103 70),(R u71 Z1993 71),Z2759⟩,⟨⟨Z434,Z3976,Z434,Z434⟩,Z1391,Z2223,(R u57 Z3002 57)⟩,⟨⟨(R u70 Z677 70),Z4059,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u1 Z1644 1),(R u127 Z2411 127),Z3352⟩,⟨⟨Z897,(R Z4159 u117 117),Z897,Z897⟩,Z1820,Z2636,Z3708⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3919,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1168,Z2048,(R Z2801 u117 117)⟩,⟨⟨(R u91 Z510 91),Z3998,(R u91 Z510 91),(R u91 Z510 91)⟩,Z1414,Z2266,Z3158⟩,⟨⟨(R u71 Z730 71),Z4104,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1687,(R u128 Z2469 128),Z3437⟩,⟨Z947,Z1848,Z2656,Z3750⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3935,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R Z1237 u27 27) u29 29),(R u121 Z2104 121),Z2859⟩,⟨⟨Z560,Z4020,Z560,Z560⟩,Z1493,Z2309,(R u128 (R u127 Z3292 127) 128)⟩,⟨⟨(R u1 Z800 1),(R Z4121 u106 106),(R u1 Z800 1),(R u1 Z800 1)⟩,(R Z1743 u106 106),(R u121 Z2528 121),Z3521⟩,⟨Z987,(R u6 Z1909 6),Z2679,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1001,(R u6 Z1921 6),Z2684⟩,⟨⟨Z315,Z3944,Z315,Z315⟩,Z1274,Z2122,(R Z2883 u64 64)⟩,⟨⟨Z575,Z4026,Z575,Z575⟩,Z1500,(R Z2323 u125 125),(R u128 (R u127 Z3297 127) 128)⟩,⟨⟨(R u65 Z821 65),(R Z4127 u117 117),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1749,Z2553,Z3566⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3866,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u6 Z1076 6),(R u7 Z1962 7),Z2722⟩,⟨⟨(R u65 Z403 65),Z3965,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R (R u91 (R Z1370 u89 89) 91) u95 95) u123 123),Z2194,(R u57 Z2922 57)⟩,⟨⟨(R u6 Z648 6),Z4045,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1533,Z2365,Z3321⟩,⟨⟨Z870,(R Z4145 u48 48),Z870,Z870⟩,Z1794,Z2606,Z3641⟩⟩,⟨⟨⟨Z188,Z3904,Z188,Z188⟩,(R u7 Z1122 7),(R u71 Z2002 71),Z2767⟩,⟨⟨Z453,Z3983,Z453,Z453⟩,(R u91 Z1402 91),Z2233,(R (R Z3075 u58 58) u64 64)⟩,⟨⟨(R u7 Z694 7),Z4092,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u1 Z1659 1),(R u127 Z2416 127),Z3376⟩,⟨(R Z924 u27 27),Z1827,(R Z2645 u123 123),Z3716⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3924 u48 48),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1178,Z2064,Z2809⟩,⟨⟨Z527,Z4003,Z527,Z527⟩,Z1419,(R Z2271 u106 106),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R Z761 u48 48),Z4109,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1701,Z2488,Z3489⟩,⟨Z972,Z1860,Z2662,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3832,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1008,(R u70 Z1935 70),Z2688⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3948,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R Z1291 u58 58),Z2132,(R u128 Z2890 128)⟩,⟨⟨Z580,Z4030,Z580,Z580⟩,(R u93 Z1509 93),(R Z2328 u125 125),(R u128 Z3301 128)⟩,⟨⟨(R u65 Z834 65),(R Z4132 u48 48),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1763,(R Z2565 u58 58),Z3602⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1089 70),(R u7 Z1973 7),Z2726⟩,⟨⟨(R Z417 u89 89),(R Z3969 u117 117),(R Z417 u89 89),(R Z417 u89 89)⟩,(R (R (R u91 (R Z1374 u89 89) 91) u95 95) u123 123),Z2209,(R u57 Z2926 57)⟩,⟨⟨(R u70 Z661 70),(R Z4052 u106 106),(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1609 u64 64),(R Z2381 u106 106),Z3331⟩,⟨⟨Z882,Z4150,Z882,Z882⟩,Z1799,Z2618,Z3661⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3908,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u71 Z1139 71),Z2011,Z2790⟩,⟨⟨Z474,Z3991,Z474,Z474⟩,(R u91 Z1406 91),Z2243,(R u128 Z3096 128)⟩,⟨⟨(R u7 Z704 7),Z4096,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u65 Z1675 65),(R u127 Z2422 127),Z3385⟩,⟨(R u91 Z929 91),Z1834,Z2649,Z3722⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3928,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1200,(R u57 Z2074 57),Z2838⟩,⟨⟨Z550,Z4007,Z550,Z550⟩,(R (R (R u93 (R Z1476 u89 89) 93) u95 95) u125 125),Z2276,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z778,(R Z4114 u106 106),Z778,Z778⟩,Z1715,(R u57 Z2497 57),Z3501⟩,⟨Z976,(R Z1876 u5 5),Z2666,Z3782⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3854,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u93 Z1041 93),(R u70 Z1944 70),Z2692⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3957 u106 106),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1306,(R Z2141 u58 58),(R u128 Z2900 128)⟩,⟨⟨(R u93 Z616 93),(R Z4037 u106 106),(R u93 Z616 93),(R u93 Z616 93)⟩,(R u93 Z1514 93),Z2336,(R u128 Z3306 128)⟩,⟨⟨Z849,Z4136,Z849,Z849⟩,Z1775,Z2579,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3879,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1097 70),(R u7 Z1978 7),Z2756⟩,⟨⟨Z428,Z3973,Z428,Z428⟩,Z1388,(R Z2220 u123 123),(R u121 Z2942 121)⟩,⟨⟨(R u70 Z670 70),Z4056,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u128 Z1626 128),(R (R Z2406 u48 48) u63 63),Z3339⟩,⟨⟨Z892,Z4155,Z892,Z892⟩,Z1812,Z2626,Z3690⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3916,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1155 71),Z2038,Z2796⟩,⟨⟨Z504,Z3995,Z504,Z504⟩,(R u91 Z1410 91),Z2257,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z721 71),Z4100,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u65 Z1682 65),Z2430,Z3410⟩,⟨Z937,Z1841,Z2653,Z3739⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3932,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1213,(R u57 Z2081 57),(R u127 Z2849 127)⟩,⟨⟨Z554,Z4011,Z554,Z554⟩,(R (R (R u93 (R Z1480 u89 89) 93) u95 95) u125 125),Z2301,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨Z790,(R (R Z4118 u106 106) u117 117),Z790,Z790⟩,Z1725,(R u121 Z2516 121),Z3515⟩,⟨Z982,(R (R Z1901 u69 69) u117 117),Z2676,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3861,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1065 6),(R u70 Z1950 70),Z2698⟩,⟨⟨(R u1 Z376 1),Z3961,(R u1 Z376 1),(R u1 Z376 1)⟩,(R (R Z1318 u89 89) u122 122),Z2188,Z2908⟩,⟨⟨(R Z628 u69 69),Z4041,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1519,(R Z2353 u48 48),Z3317⟩,⟨⟨Z860,(R Z4141 u48 48),Z860,Z860⟩,Z1783,(R Z2591 u122 122),Z3629⟩⟩,⟨⟨⟨Z162,Z3900,Z162,Z162⟩,Z1110,(R u71 Z1994 71),Z2760⟩,⟨⟨Z437,Z3979,Z437,Z437⟩,Z1392,Z2225,(R u57 Z3013 57)⟩,⟨⟨(R u70 Z679 70),Z4060,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u1 Z1647 1),Z2412,Z3353⟩,⟨⟨Z898,(R Z4160 u117 117),Z898,Z898⟩,Z1823,Z2639,Z3710⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3920,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1170,Z2049,(R Z2803 u117 117)⟩,⟨⟨(R u91 Z512 91),(R Z3999 u48 48),(R u91 Z512 91),(R u91 Z512 91)⟩,Z1415,Z2267,Z3166⟩,⟨⟨(R Z735 u95 95),(R Z4105 u48 48),(R Z735 u95 95),(R Z735 u95 95)⟩,Z1693,Z2470,Z3441⟩,⟨Z951,Z1849,Z2658,Z3752⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3936,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1269,(R u121 Z2106 121),Z2862⟩,⟨⟨Z561,(R Z4021 u106 106),Z561,Z561⟩,Z1494,Z2313,(R u128 (R u127 Z3293 127) 128)⟩,⟨⟨(R u1 Z802 1),Z4123,(R u1 Z802 1),(R u1 Z802 1)⟩,(R Z1744 u106 106),(R u121 Z2529 121),Z3524⟩,⟨Z990,(R u6 Z1912 6),Z2680,Z3803⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2223612 ok2223612)
