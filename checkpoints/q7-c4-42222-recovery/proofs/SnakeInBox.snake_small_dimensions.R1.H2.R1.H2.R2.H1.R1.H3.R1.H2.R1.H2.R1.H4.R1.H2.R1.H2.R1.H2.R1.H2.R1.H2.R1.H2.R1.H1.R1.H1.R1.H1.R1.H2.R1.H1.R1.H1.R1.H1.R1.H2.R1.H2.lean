import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342703) (lf 155653) (lf 155653)) (lf 123705863905425) (lf 1441187619047604256) (lf 131407143526599)) (node (node (lf 42334217805837) (lf 2080903) (lf 42334217805837) (lf 42334217805837)) (lf 10847144907794593103878) (lf 15906513101) (lf 811091)) (node (node (lf 29138736029701) (lf 123156845821996) (lf 29138736029701) (lf 29138736029701)) (lf 11879702695) (lf 12618104419007622332438) (lf 3178773)) (node (node (lf 32437673631771) (lf 15033172035) (lf 32437673631771) (lf 32437673631771)) (lf 100617327796375) (lf 139103053717661) (lf 3506497))) (node (node (node (lf 872488965) (lf 3277175) (lf 872488965) (lf 872488965)) (lf 12013838499) (lf 1613893) (lf 7181459499)) (node (node (lf 1302673) (lf 16644243480) (lf 1302673) (lf 1302673)) (lf 1333088032240467976) (lf 663629) (lf 8389615723)) (node (node (lf 117108525703317) (lf 125356405981236) (lf 117108525703317) (lf 117108525703317)) (lf 26941055115281) (lf 123709622493337) (lf 3440925)) (node (node (lf 10478164982626875818004) (lf 15435874383) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12819325083) (lf 123709823778976) (lf 3244363))) (node (node (node (lf 13221798021) (lf 10470088732) (lf 13221798021) (lf 13221798021)) (lf 55528894308389) (lf 1630279) (lf 59930162339885)) (node (node (lf 10805715085) (lf 125354795368476) (lf 10805715085) (lf 10805715085)) (lf 1400875) (lf 14698586323) (lf 17114710206)) (node (node (lf 87421443301523) (lf 16912924796) (lf 87421443301523) (lf 87421443301523)) (lf 864788446912544912) (lf 53332555817045) (lf 3457321)) (node (node (lf 6375858207) (lf 126458199326806) (lf 6375858207) (lf 6375858207)) (lf 16980123821) (lf 59930162274341) (lf 3539287))) (node (node (node (lf 22541666230281) (lf 1105999) (lf 22541666230281) (lf 22541666230281)) (lf 125906229469349) (lf 745551) (lf 139654017433774)) (node (node (lf 12013707411) (lf 123156577386536) (lf 12013707411) (lf 12013707411)) (lf 11611234469) (lf 119311307530389) (lf 3547567)) (node (node (lf 10330320810210796666888) (lf 13087801408) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550824083) (lf 105181121531399715726917660) (lf 3506485)) (node (node (lf 35736342700049) (lf 16913465468) (lf 35736342700049) (lf 35736342700049)) (lf 140200686117051) (lf 1062975421309026468) (lf 3539297)))) (node (node (node (node (lf 9518817198302440767492) (lf 3457393) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8265006124671624773784) (lf 1441187619047604256) (lf 1071984270166769830)) (node (node (lf 86321394720901) (lf 98966247473176) (lf 86321394720901) (lf 86321394720901)) (lf 127005338443943) (lf 15906611405) (lf 1859795)) (node (node (lf 46731190509573) (lf 138550008840236) (lf 46731190509573) (lf 46731190509573)) (lf 12819226795) (lf 118761685926086) (lf 3375385)) (node (node (lf 10404368998033204142098) (lf 15435874371) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465887019158) (lf 53332690001951) (lf 3227973))) (node (node (node (lf 2483134469) (lf 3219847) (lf 2483134469) (lf 2483134469)) (lf 15235080355) (lf 5704818693) (lf 8389501035)) (node (node (lf 1433759) (lf 94568469331996) (lf 1433759) (lf 1433759)) (lf 92919941079177) (lf 663569) (lf 8255135803)) (node (node (lf 99516339626117) (lf 17047126068) (lf 99516339626117) (lf 99516339626117)) (lf 35737416572945) (lf 1008925627905638552) (lf 3277089)) (node (node (lf 10537361557) (lf 16913129596) (lf 10537361557) (lf 10537361557)) (lf 12953542813) (lf 6913040483) (lf 3227987))) (node (node (node (lf 188423) (lf 11543830572) (lf 188423) (lf 188423)) (lf 55528894275589) (lf 1035941177349128326) (lf 130307497500845)) (node (node (lf 11879587985) (lf 17046929436) (lf 11879587985) (lf 11879587985)) (lf 58827831894059) (lf 14698569875) (lf 3195139)) (node (node (lf 100615985488019) (lf 13087752250) (lf 100615985488019) (lf 100615985488019)) (lf 3557187619) (lf 51133398294557) (lf 3244331)) (node (node (lf 12819095707) (lf 125359358771296) (lf 12819095707) (lf 12819095707)) (lf 16980025501) (lf 13134568224772871192612) (lf 3277149))) (node (node (node (lf 79790579942186610048679940) (lf 14362001415) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 125905692565637) (lf 1679555) (lf 202317522370608)) (node (node (lf 14161240211) (lf 138549740404776) (lf 14161240211) (lf 14161240211)) (lf 8707655931444491223180) (lf 990910679573217476) (lf 3195149)) (node (node (lf 1261025489527668744) (lf 117660629778496) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1387137825643986964) (lf 123709890977949) (lf 3440955)) (node (lf 87046200935750735069642768) (lf 140200686117039) (lf 65428391780391) (lf 3391845)))) (node (node (node (node (lf 1597573) (lf 3359091) (lf 1597573) (lf 1597573)) (lf 1335331) (lf 565315) (lf 136904835915945)) (node (node (lf 112711552868493) (lf 10201096216) (lf 112711552868493) (lf 112711552868493)) (lf 127005875364007) (lf 647239) (lf 7986798679)) (node (node (lf 86321931657363) (lf 105565196386356) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 118211594469526) (lf 3490073)) (node (node (lf 102815008776339) (lf 16913031292) (lf 102815008776339) (lf 102815008776339)) (lf 1531963) (lf 1843297) (lf 3375433))) (node (node (node (lf 4630814725) (lf 3441021) (lf 4630814725) (lf 4630814725)) (lf 29139809902627) (lf 97926681115943859833552900) (lf 8389501029)) (node (node (lf 2214731789) (lf 105563585773596) (lf 2214731789) (lf 2214731789)) (lf 128104447402121) (lf 1728595) (lf 208915598884956)) (node (node (lf 6641530511650192507012) (lf 1597622) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 91880723694654925561987088) (lf 6376104027) (lf 3178789)) (node (node (lf 14832345237) (lf 123159530176596) (lf 14832345237) (lf 14832345237)) (lf 16980074677) (lf 6913024035) (lf 3473749))) (node (node (node (lf 1237127) (lf 1491079) (lf 1237127) (lf 1237127)) (lf 125905424130211) (lf 5436383241) (lf 138554371571884)) (node (node (lf 1543675923) (lf 102265856147496) (lf 1543675923) (lf 1543675923)) (lf 102266259734699) (lf 46734814781461) (lf 3285391)) (node (node (lf 7895918115861830975622) (lf 117660227125306) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12282405043) (lf 53332555767837) (lf 3440941)) (node (node (lf 35736342749209) (lf 17047486560) (lf 35736342749209) (lf 35736342749209)) (lf 1135012671697289372) (lf 130307497681093) (lf 3318163))) (node (node (node (lf 92919001391241) (lf 15301640199) (lf 92919001391241) (lf 92919001391241)) (lf 8412526037914533249156) (lf 5436448837) (lf 202317387923504)) (node (node (lf 29138736029715) (lf 102266124582956) (lf 29138736029715) (lf 29138736029715)) (lf 4228259887) (lf 990910679573102740) (lf 3211535)) (node (node (lf 119307817394327) (lf 16644571200) (lf 119307817394327) (lf 119307817394327)) (lf 1387137825643986964) (lf 123709890928845) (lf 3277119)) (node (lf 106113677910169) (lf 140200551866543) (lf 13208400242012121219110) (lf 3539301)))) (node (node (node (node (lf 1597587) (lf 3539315) (lf 1597587) (lf 1597587)) (lf 2886000675) (lf 1614019) (lf 136355080093864)) (node (node (lf 647199) (lf 117657945423896) (lf 647199) (lf 647199)) (lf 26940786663433) (lf 1695943) (lf 2040024)) (node (node (lf 117108525670547) (lf 13893009460) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622121) (lf 136904298930391) (lf 3277083)) (node (node (lf 981886983952621714) (lf 14228774996) (lf 981886983952621714) (lf 981886983952621714)) (lf 11585104751532957843482) (lf 1585320401457250336) (lf 3490121))) (node (node (node (lf 11074117765) (lf 3383707) (lf 11074117765) (lf 11074117765)) (lf 29140078370853) (lf 1026937276964839618) (lf 8389500973)) (node (node (lf 5436088337) (lf 13892812828) (lf 5436088337) (lf 5436088337)) (lf 1044931881915957412) (lf 6107619411) (lf 16980476124)) (node (node (lf 47830433718291) (lf 15033876576) (lf 47830433718291) (lf 47830433718291)) (lf 97318390276241) (lf 104576584825608357357961242) (lf 3326247)) (node (node (lf 6375612447) (lf 138552693194836) (lf 6375612447) (lf 6375612447)) (lf 12953493677) (lf 15504007331) (lf 3408215))) (node (node (node (lf 13745036271621) (lf 12886007872) (lf 13745036271621) (lf 13745036271621)) (lf 99517413531813) (lf 180325276237832) (lf 7449927727)) (node (node (lf 5570256915) (lf 11274936360) (lf 5570256915) (lf 5570256915)) (lf 11068532859376786292772) (lf 1531270608053633044) (lf 3416479)) (node (node (lf 13745439023113) (lf 16644522042) (lf 13745439023113) (lf 13745439023113)) (lf 12550856883) (lf 68725718556749) (lf 3375413)) (node (node (lf 53328528777241) (lf 17047519332) (lf 53328528777241) (lf 53328528777241)) (lf 35738356244511) (lf 130307766132901) (lf 3440993))) (node (node (node (lf 756688309946753158) (lf 2031751) (lf 756688309946753158) (lf 756688309946753158)) (lf 25841275035683) (lf 6241755149) (lf 974899)) (node (node (lf 46732801122323) (lf 11543371820) (lf 46732801122323) (lf 46732801122323)) (lf 4228243495) (lf 65427317907479) (lf 3326223)) (node (node (lf 972861642219094152) (lf 14227767363) (lf 972861642219094152) (lf 972861642219094152)) (lf 12148056213) (lf 123709890863261) (lf 3375425)) (node (lf 106113677893777) (lf 7084410014100092207262) (lf 131407277777123) (lf 3506535))))) (node (node (node (node (node (lf 286725) (lf 3375473) (lf 286725) (lf 286725)) (lf 123708011454617) (lf 175926223028272) (lf 1071984270166999238)) (node (node (lf 9887797112474236461060) (lf 85772107743256) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 100616656707747) (lf 14832738501) (lf 811059)) (node (node (lf 46730922074117) (lf 125355869110316) (lf 46730922074117) (lf 46730922074117)) (lf 12819243183) (lf 12618104422856248573974) (lf 3211543)) (node (node (lf 32437539397651) (lf 15033983072) (lf 32437539397651) (lf 32437539397651)) (lf 105015642742935) (lf 139103053652125) (lf 3522881))) (node (node (node (lf 1409359877) (lf 3342711) (lf 1409359877) (lf 1409359877)) (lf 15235063971) (lf 5704884293) (lf 109412288176133265261609002)) (node (node (lf 1433745) (lf 138548666662936) (lf 1433745) (lf 1433745)) (lf 1333091880732508168) (lf 6510223437) (lf 8389615707)) (node (node (lf 99516071190661) (lf 126455917625396) (lf 99516071190661) (lf 99516071190661)) (lf 3288703017) (lf 136903762026649) (lf 3522845)) (node (node (lf 10478164980977407000588) (lf 2031695) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 855786745484361882) (lf 123709555343520) (lf 3260747))) (node (node (node (lf 7231862348606289805445) (lf 11274616839) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 55528088969221) (lf 6912925767) (lf 68726792233005)) (node (node (lf 11879456909) (lf 126454307012636) (lf 11879456909) (lf 11879456909)) (lf 32438747504683) (lf 14295916691) (lf 17114710206)) (node (node (lf 100615582834835) (lf 2080950) (lf 100615582834835) (lf 100615582834835)) (lf 864788446778294416) (lf 68725987057755) (lf 3506473)) (node (node (lf 10805829783) (lf 16644751446) (lf 10805829783) (lf 10805829783)) (lf 16980123805) (lf 1603340847750594628) (lf 3359067))) (node (node (node (lf 1677860873) (lf 1695879) (lf 1677860873) (lf 1677860873)) (lf 125905424130181) (lf 876623) (lf 7449976913)) (node (node (lf 14161191059) (lf 125355600674856) (lf 14161191059) (lf 14161191059)) (lf 15906250925) (lf 121510330785941) (lf 3178761)) (node (node (lf 1261025489527685140) (lf 12885549120) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 6863008549520194945170) (lf 105181121517887267174711324) (lf 3522869)) (node (node (lf 53328528744465) (lf 2081016) (lf 53328528744465) (lf 53328528744465)) (lf 106115691372719) (lf 1062977070777794724) (lf 3228003)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (lf 8265006124671624773776) (lf 175926222913568) (lf 1071983720075411622)) (node (node (lf 95117487743109) (lf 12215058456) (lf 95117487743109) (lf 95117487743109)) (lf 127005875314855) (lf 15906480269) (lf 1859763)) (node (node (lf 46732801187861) (lf 17047060524) (lf 46732801187861) (lf 46732801187861)) (lf 16040452267) (lf 118761685926038) (lf 3408153)) (node (node (lf 87421711769747) (lf 2031683) (lf 87421711769747) (lf 87421711769747)) (lf 100617260679318) (lf 52232909938719) (lf 3342661))) (node (node (node (lf 4630618117) (lf 3375485) (lf 4630618117) (lf 4630618117)) (lf 8338730055520019054755) (lf 6778560517) (lf 7315742765)) (node (node (lf 927837191354318982) (lf 98966515908636) (lf 927837191354318982) (lf 927837191354318982)) (lf 128104447402149) (lf 6510223377) (lf 2072701)) (node (node (lf 117108525670533) (lf 12483739706) (lf 117108525670533) (lf 117108525670533)) (lf 4362477609) (lf 1117015867454570648) (lf 3326241)) (node (node (lf 10805813397) (lf 2080847) (lf 10805813397) (lf 10805813397)) (lf 16980123835) (lf 7181475939) (lf 3375445))) (node (node (node (lf 319495) (lf 12080021511) (lf 319495) (lf 319495)) (lf 88255274378863047984037892) (lf 5436399685) (lf 139104127393965)) (node (node (lf 14027071633) (lf 94569274638376) (lf 14027071633) (lf 14027071633)) (lf 10994736874783114616866) (lf 8043744303020015894674) (lf 3227907)) (node (node (lf 118209782145171) (lf 12482895930) (lf 118209782145171) (lf 118209782145171)) (lf 3557187603) (lf 68725718605853) (lf 3309867)) (node (node (lf 12819095703) (lf 126458870415456) (lf 12819095703) (lf 12819095703)) (lf 16979959965) (lf 1603340847750348836) (lf 3342685))) (node (node (node (lf 84122371432581) (lf 14362402902) (lf 84122371432581) (lf 84122371432581)) (lf 125906229436549) (lf 1794253) (lf 1657385143260282928)) (node (node (lf 7748434236364146507923) (lf 17047027752) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1433647) (lf 990910679573217428) (lf 3244301)) (node (node (lf 88520954929301) (lf 123158187999296) (lf 88520954929301) (lf 88520954929301)) (lf 169328347856932) (lf 139103053766869) (lf 3473723)) (node (lf 88521357631641) (lf 140200686117023) (lf 61029808136231) (lf 3424613)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (lf 2617548835) (lf 581699) (lf 136904835899561)) (node (node (lf 112710479093893) (lf 13087473688) (lf 112710479093893) (lf 112710479093893)) (lf 6715398561535624495238) (lf 778319) (lf 205616661184598)) (node (node (lf 99516071190675) (lf 12080144436) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 123709622509781) (lf 3522841)) (node (node (lf 837756402579759250) (lf 2080835) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834533905444192282) (lf 1585320401457348688) (lf 3408201))) (node (node (node (lf 10000343173) (lf 3473789) (lf 10000343173) (lf 10000343173)) (lf 55528088969251) (lf 125908377247941) (lf 7315693645)) (node (node (lf 2214731785) (lf 10469531676) (lf 2214731785) (lf 2214731785)) (lf 128104984289445) (lf 5839167571) (lf 1711436586065690716)) (node (node (lf 7822122132367603810436) (lf 1491023) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 97318524526761) (lf 6241869907) (lf 3227941)) (node (node (lf 8117288054694580748428) (lf 125358553464916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12550774941) (lf 106993846205060452603936802) (lf 3490133))) (node (node (node (lf 1368199) (lf 12482723847) (lf 1368199) (lf 1368199)) (lf 99517413499043) (lf 180325276237892) (lf 1957999)) (node (node (lf 1812111379) (lf 105564391079976) (lf 1812111379) (lf 1812111379)) (lf 102266259726498) (lf 51132995510293) (lf 3293443)) (node (node (lf 7896026205551422750854) (lf 123157785346106) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550840499) (lf 68725987057741) (lf 3457325)) (node (node (lf 53328528793625) (lf 126459138850916) (lf 53328528793625) (lf 53328528793625)) (lf 1135012671294636188) (lf 130307497681061) (lf 3342687))) (node (node (node (lf 684626317392527492) (lf 15301927012) (lf 684626317392527492) (lf 684626317392527492)) (lf 8412526040113556504708) (lf 6241755205) (lf 1007735)) (node (node (lf 46730922074131) (lf 105564659515436) (lf 46730922074131) (lf 46730922074131)) (lf 7449485359) (lf 1761367) (lf 3244303)) (node (node (lf 119307280507017) (lf 138551351017536) (lf 119307280507017) (lf 119307280507017)) (lf 169328347742228) (lf 139103322218709) (lf 3309887)) (node (lf 123705863954585) (lf 140200551866527) (lf 13208400238163494748198) (lf 3359079)))) (node (node (node (node (lf 1597603) (lf 3211639) (lf 1597603) (lf 1597603)) (lf 6644129827) (lf 1630403) (lf 7449976939)) (node (node (lf 647215) (lf 123155503644696) (lf 647215) (lf 647215)) (lf 10920688686960707141640) (lf 1958095) (lf 16712007896)) (node (node (lf 117110136283283) (lf 116560312827956) (lf 117110136283283) (lf 117110136283283)) (lf 3288719401) (lf 123709622509721) (lf 3326235)) (node (node (lf 1286173) (lf 14362001487) (lf 1286173) (lf 1286173)) (lf 11585104749883086422042) (lf 1585320401323032608) (lf 3539273))) (node (node (node (lf 13221601413) (lf 10200743943) (lf 13221601413) (lf 13221601413)) (lf 24741763391493) (lf 954875284410613892) (lf 7315497005)) (node (node (lf 5436219409) (lf 116558702215196) (lf 5436219409) (lf 5436219409)) (lf 1044928033423917192) (lf 5839151123) (lf 2089198)) (node (node (lf 47830836387863) (lf 15302312036) (lf 47830836387863) (lf 47830836387863)) (lf 106114751733905) (lf 14698569883) (lf 3375401)) (node (node (lf 2080595991) (lf 17047388244) (lf 2080595991) (lf 2080595991)) (lf 12953493661) (lf 1035953273856082082) (lf 3424599))) (node (node (node (lf 22541666164741) (lf 1597447) (lf 22541666164741) (lf 22541666164741)) (lf 95119098552453) (lf 180325276221448) (lf 13503516619794991923246)) (node (node (lf 82814444134824463330082835) (lf 13892911144) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11068532859376786292748) (lf 12544200348022960848916) (lf 3449251)) (node (node (lf 18143619768329) (lf 138550948364346) (lf 18143619768329) (lf 18143619768329)) (lf 12282388643) (lf 68725718556701) (lf 3391797)) (node (node (lf 35736342732817) (lf 16644882534) (lf 35736342732817) (lf 35736342732817)) (lf 1432179870104141854) (lf 1062977070778040516) (lf 3473761))) (node (node (node (lf 1155085) (lf 16912449543) (lf 1155085) (lf 1155085)) (lf 56627600613411) (lf 7315496973) (lf 1007715)) (node (node (lf 15944596496389) (lf 13892943916) (lf 15944596496389) (lf 15944596496389)) (lf 7449468967) (lf 65426780905495) (lf 3457297)) (node (node (lf 972865490711134344) (lf 14228676692) (lf 972865490711134344) (lf 972865490711134344)) (lf 99517749035156) (lf 139103322218653) (lf 3408193)) (node (lf 123705863938193) (lf 9371810785588751483038) (lf 128108608643239) (lf 3539303))))) (node (node (node (node (node (lf 548869) (lf 3408241) (lf 548869) (lf 548869)) (lf 123708011454609) (lf 175926223028256) (lf 1071984270166999206)) (node (node (lf 9887797121270329483268) (lf 92369177608216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 127004935774371) (lf 15906480325) (lf 679987)) (node (node (lf 46732801155093) (lf 126455380754476) (lf 46732801155093) (lf 46732801155093)) (lf 16040468655) (lf 103367511432038389123694614) (lf 3277079)) (node (node (lf 50031738724379) (lf 15301640259) (lf 50031738724379) (lf 50031738724379)) (lf 855784546461073558) (lf 53332690034775) (lf 3547567))) (node (node (node (lf 2483101701) (lf 3449251) (lf 2483101701) (lf 2483101701)) (lf 11476983971) (lf 6778626117) (lf 1941613)) (node (node (lf 1302663) (lf 17046896664) (lf 1302663) (lf 1302663)) (lf 1333091880732491784) (lf 794705) (lf 8389615675)) (node (node (lf 117108257235077) (lf 16644472884) (lf 117108257235077) (lf 117108257235077)) (lf 4362477613) (lf 136904298930329) (lf 3178785)) (node (node (lf 10478164982626875768844) (lf 2031823) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12953542837) (lf 1013430876934635680) (lf 3342667))) (node (node (node (lf 1105927) (lf 11275395112) (lf 1105927) (lf 1105927)) (lf 29140078338053) (lf 98531217821735768159698950) (lf 139104127590605)) (node (node (lf 10805715081) (lf 16644276252) (lf 10805715081) (lf 10805715081)) (lf 32438613270563) (lf 14698602707) (lf 3162371)) (node (node (lf 100615985504407) (lf 105565599039546) (lf 100615985504407) (lf 100615985504407)) (lf 1466419) (lf 53332555816989) (lf 3522857)) (node (node (lf 12819112095) (lf 138552827412566) (lf 12819112095) (lf 12819112095)) (lf 12148121757) (lf 1603340847750594596) (lf 3490139))) (node (node (node (lf 2751602697) (lf 14227767303) (lf 2751602697) (lf 2751602697)) (lf 99517413499013) (lf 876635) (lf 7315529777)) (node (node (lf 10403111059) (lf 126455112319016) (lf 10403111059) (lf 10403111059)) (lf 11611185293) (lf 121510599237781) (lf 3227913)) (node (node (lf 1261021641035644936) (lf 13893107776) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1482805) (lf 123709890978005) (lf 3359035)) (node (node (lf 53330676293657) (lf 17047715964) (lf 53330676293657) (lf 53330676293657)) (lf 106115691372703) (lf 1892455) (lf 3309923)))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (lf 8265006124671624741008) (lf 106115624206496) (lf 136904835916005)) (node (node (lf 95118293082253) (lf 102264782405656) (lf 95118293082253) (lf 95118293082253)) (lf 100617059360931) (lf 8707854109071898083468) (lf 1728691)) (node (node (lf 46732801122309) (lf 12215287860) (lf 46732801122309) (lf 46732801122309)) (lf 12819226791) (lf 972895731106496662) (lf 3424537)) (node (node (lf 120407060603027) (lf 2031811) (lf 120407060603027) (lf 120407060603027)) (lf 104465886920854) (lf 12913153249393756454942) (lf 3260743))) (node (node (node (lf 2483200005) (lf 3391869) (lf 2483200005) (lf 2483200005)) (lf 1351717) (lf 55531042086981) (lf 68726792478821)) (node (node (lf 1187857) (lf 12215091228) (lf 1187857) (lf 1187857)) (lf 97318121824393) (lf 123709085556881) (lf 1711436586065690716)) (node (node (lf 117110136348821) (lf 12886392896) (lf 117110136348821) (lf 117110136348821)) (lf 3288670225) (lf 1117015867454554264) (lf 3359011)) (node (node (lf 10805813389) (lf 2080975) (lf 10805813389) (lf 10805813389)) (lf 12550840493) (lf 6778806307) (lf 3391829))) (node (node (node (lf 581639) (lf 12080701492) (lf 581639) (lf 581639)) (lf 95119098552483) (lf 4765294601) (lf 138554371768492)) (node (node (lf 7674638256168252833928) (lf 98967321215016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 10994736881380318601250) (lf 1744981) (lf 3252619)) (node (node (lf 118209782210711) (lf 13893058618) (lf 118209782210711) (lf 118209782210711)) (lf 3959840803) (lf 53332555767885) (lf 3326251)) (node (node (lf 1318945) (lf 16644833376) (lf 1318945) (lf 1318945)) (lf 864793395117523100) (lf 130307766132963) (lf 3211615))) (node (node (node (lf 92918464454789) (lf 15033171975) (lf 92918464454789) (lf 92918464454789)) (lf 8412526040113757855906) (lf 1794243) (lf 1657385143260282928)) (node (node (lf 1220629) (lf 98967589650476) (lf 1220629) (lf 1220629)) (lf 3288719403) (lf 972894631594852500) (lf 3326221)) (node (node (lf 119307280507029) (lf 125357211287616) (lf 119307280507029) (lf 119307280507029)) (lf 169328347856916) (lf 121510733455517) (lf 3522875)) (node (lf 106113677910173) (lf 105015911309487) (lf 65427854647335) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (lf 2885984291) (lf 680003) (lf 136355080093924)) (node (node (lf 139271) (lf 10201194520) (lf 139271) (lf 139271)) (lf 8486285992611741450374) (lf 909391) (lf 16712007896)) (node (node (lf 117108257235091) (lf 13087703092) (lf 117108257235091) (lf 117108257235091)) (lf 35737416622125) (lf 136903762043093) (lf 3195163)) (node (node (lf 981871590655615122) (lf 2080963) (lf 981871590655615122) (lf 981871590655615122)) (lf 11585104751532957909034) (lf 1585320401457348640) (lf 3424585))) (node (node (node (lf 11074084997) (lf 3506557) (lf 11074084997) (lf 11074084997)) (lf 29140078338083) (lf 117111747289221) (lf 7315693613)) (node (node (lf 3288473609) (lf 13087506460) (lf 3288473609) (lf 3288473609)) (lf 128104447385737) (lf 6107603027) (lf 208915598770268)) (node (node (lf 7822230220957683957892) (lf 14228570196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 106114751783081) (lf 6241869851) (lf 3211559)) (node (node (lf 2214846491) (lf 126458065109076) (lf 2214846491) (lf 2214846491)) (lf 16980074669) (lf 15504023779) (lf 3539285))) (node (node (node (lf 1630343) (lf 12483354682) (lf 1630343) (lf 1630343)) (lf 125905692565667) (lf 1477224662940811272) (lf 7449960551)) (node (node (lf 5570207763) (lf 11274838056) (lf 5570207763) (lf 5570207763)) (lf 1417261) (lf 1531274456545771588) (lf 3326211)) (node (node (lf 1253401) (lf 125356808634426) (lf 1253401) (lf 1253401)) (lf 12148170915) (lf 53332555702301) (lf 3522861)) (node (node (lf 53330676293663) (lf 16644866148) (lf 53330676293663) (lf 53330676293663)) (lf 1564735) (lf 125909316706469) (lf 3375457))) (node (node (node (lf 756683911430455428) (lf 15435874311) (lf 756683911430455428) (lf 756683911430455428)) (lf 8412526040113757855876) (lf 5167947789) (lf 974947)) (node (node (lf 29139004465171) (lf 11543273516) (lf 29139004465171) (lf 29139004465171)) (lf 3154468903) (lf 65427317907527) (lf 3260687)) (node (node (lf 720660063086346376) (lf 17047224384) (lf 720660063086346376) (lf 720660063086346376)) (lf 12148170917) (lf 123709890928797) (lf 3326271)) (node (lf 88521223381137) (lf 140200551833775) (lf 13208400242012120989734) (lf 3408231)))) (node (node (node (node (lf 873787397950718084) (lf 3228023) (lf 873787397950718084) (lf 873787397950718084)) (lf 87650737709102135901454371) (lf 1728707) (lf 7315742763)) (node (node (lf 9961593105864873607174) (lf 125354526933016) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1333091880732508196) (lf 1712209) (lf 16712007896)) (node (node (lf 86321931657349) (lf 117659824472116) (lf 86321931657349) (lf 86321931657349)) (lf 4362477615) (lf 136903762043033) (lf 3375389)) (node (node (lf 51129505521677) (lf 15033172047) (lf 51129505521677) (lf 51129505521677)) (lf 94905178124557991190806554) (lf 123709823844560) (lf 3162443))) (node (node (node (lf 11074183301) (lf 10201653272) (lf 11074183301) (lf 11074183301)) (lf 55528357437477) (lf 1026932878448541828) (lf 68726792429645)) (node (node (lf 82209907429036952849055752) (lf 117658213859356) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1044931881915957384) (lf 102157552558725185994768402) (lf 17114710206)) (node (node (lf 10256524826167014998022) (lf 15436529766) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 864788446912544936) (lf 120960977617050) (lf 3408169)) (node (node (lf 4228112407) (lf 123159664394326) (lf 4228112407) (lf 4228112407)) (lf 16980123829) (lf 1876069) (lf 3473751))) (node (node (node (lf 1677795333) (lf 1105987) (lf 1677795333) (lf 1677795333)) (lf 125905692598437) (lf 647245) (lf 140203773452463)) (node (node (lf 10134659219) (lf 116559507521576) (lf 10134659219) (lf 10134659219)) (lf 11068532859376786243596) (lf 1531274456545656852) (lf 3482023)) (node (node (lf 18143619751945) (lf 17047175226) (lf 18143619751945) (lf 18143619751945)) (lf 12282388627) (lf 68725718491165) (lf 3424565)) (node (node (lf 53328528777233) (lf 138553901154406) (lf 53328528777233) (lf 53328528777233)) (lf 1432179320012783646) (lf 1062977070778040484) (lf 3490145))) (node (node (node (lf 24740957921293) (lf 16912539772) (lf 24740957921293) (lf 24740957921293)) (lf 56628003282983) (lf 100344827939109294114897932) (lf 1007699)) (node (node (lf 29139004497941) (lf 116559775957036) (lf 29139004497941) (lf 29139004497941)) (lf 7449600047) (lf 12618104422856248672326) (lf 3358995)) (node (node (lf 972865490711117960) (lf 14362001475) (lf 972865490711117960) (lf 972865490711117960)) (lf 105015642841255) (lf 139103053717709) (lf 3440961)) (node (lf 123708011454621) (lf 1581121) (lf 131407277777095) (lf 3441003))))) (node (node (node (node (node (lf 548899) (lf 3441009) (lf 548899) (lf 548899)) (lf 7084274890716363292816) (lf 1441187619047604256) (lf 1044962122311188646)) (node (node (lf 9887797121271134789636) (lf 94568200896536) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 100617059377319) (lf 13758931085) (lf 13651140118577370775602)) (node (node (lf 29139004465157) (lf 16644407340) (lf 29139004465157) (lf 29139004465157)) (lf 11745452199) (lf 119311441748119) (lf 3326231)) (node (node (lf 50031738740763) (lf 15302418532) (lf 50031738740763) (lf 50031738740763)) (lf 104465887019174) (lf 53332690034719) (lf 3178821))) (node (node (node (lf 4630585349) (lf 3187075) (lf 4630585349) (lf 4630585349)) (lf 12013854883) (lf 6778691653) (lf 7315742821)) (node (node (lf 1433735) (lf 92369446043676) (lf 1433735) (lf 1433735)) (lf 97318121824421) (lf 6510223377) (lf 8255266875)) (node (node (lf 117110136316053) (lf 138550545711156) (lf 117110136316053) (lf 117110136316053)) (lf 3288702993) (lf 1117015867454570708) (lf 3244321)) (node (node (lf 10805813403) (lf 16912449615) (lf 10805813403) (lf 10805813403)) (lf 12953542829) (lf 1859683) (lf 3457357))) (node (node (node (lf 73735) (lf 11543085063) (lf 73735) (lf 73735)) (lf 55528894341157) (lf 963883583311200390) (lf 139104127590573)) (node (node (lf 11879456905) (lf 138548935098396) (lf 11879456905) (lf 11879456905)) (lf 58827831877675) (lf 14430134419) (lf 3187075)) (node (node (lf 118209782161559) (lf 12482797626) (lf 118209782161559) (lf 118209782161559)) (lf 3959857203) (lf 68725718605909) (lf 3195179)) (node (node (lf 10671579287) (lf 17047404630) (lf 10671579287) (lf 10671579287)) (lf 16980025517) (lf 1603336999258325028) (lf 3244381))) (node (node (node (lf 2751668233) (lf 14228185172) (lf 2751668233) (lf 2751668233)) (lf 125906229502117) (lf 12175328519692063703106) (lf 202317522370640)) (node (node (lf 14161207443) (lf 16644374568) (lf 14161207443) (lf 14161207443)) (lf 15906218149) (lf 119311307415701) (lf 3178765)) (node (node (lf 1261025489527685128) (lf 116561118134336) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 29140480991253) (lf 139103322218715) (lf 3391803)) (node (lf 53330676293649) (lf 140200686117047) (lf 61029808365607) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 1335429) (lf 1335429)) (lf 8265006124671490523280) (lf 1597507) (lf 128108608659625)) (node (node (lf 112710479126669) (lf 105563317338136) (lf 112710479126669) (lf 112710479126669)) (lf 127005875298467) (lf 663631) (lf 15168323762)) (node (node (lf 83418980732527781374738436) (lf 102266661453876) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452263) (lf 118761685827734) (lf 3473689)) (node (node (lf 120409073885339) (lf 16912449603) (lf 120409073885339) (lf 120409073885339)) (lf 855784546461073558) (lf 12913148743045081579550) (lf 3342663))) (node (node (node (lf 4630683653) (lf 3416479) (lf 4630683653) (lf 4630683653)) (lf 24741763391523) (lf 55531042021381) (lf 68726792478765)) (node (node (lf 1140957193) (lf 102265050841116) (lf 1140957193) (lf 1140957193)) (lf 128104984289447) (lf 114912791199888) (lf 208915598884972)) (node (node (lf 117110136283269) (lf 1491011) (lf 117110136283269) (lf 117110136283269)) (lf 4362477585) (lf 1794139) (lf 3457315)) (node (node (lf 14832378013) (lf 117661971955796) (lf 14832378013) (lf 14832378013)) (lf 12550840477) (lf 7181492323) (lf 3424597))) (node (node (node (lf 1122439) (lf 1490951) (lf 1122439) (lf 1122439)) (lf 99517145063587) (lf 5436399625) (lf 130307430383788)) (node (node (lf 1204243) (lf 12215189544) (lf 1204243) (lf 1204243)) (lf 95669055742114) (lf 51132995624981) (lf 3260675)) (node (node (lf 6715326495144419672198) (lf 116560715481146) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 3959840787) (lf 68725987057749) (lf 3391789)) (node (node (lf 35736342749213) (lf 138553498501216) (lf 35736342749213) (lf 35736342749213)) (lf 1135012671697354924) (lf 128108474425509) (lf 3277151))) (node (node (node (lf 92919001325701) (lf 15033491552) (lf 92919001325701) (lf 92919001325701)) (lf 8412490009117514285188) (lf 119860593524930) (lf 202317522141232)) (node (node (lf 15944596496403) (lf 12215222316) (lf 15944596496403) (lf 15944596496403)) (lf 3288719399) (lf 990909030104334484) (lf 3162383)) (node (node (lf 88520954929289) (lf 126456722931776) (lf 88520954929289) (lf 88520954929289)) (lf 1387137825643986964) (lf 139103053766813) (lf 3244351)) (node (lf 123705863954589) (lf 140200551866551) (lf 13208400242012121219142) (lf 3506533)))) (node (node (node (node (lf 1335443) (lf 3506547) (lf 1335443) (lf 1335443)) (lf 6644080675) (lf 811075) (lf 128108541542568)) (node (node (lf 647185) (lf 116558433779736) (lf 647185) (lf 647185)) (lf 1384489) (lf 1712335) (lf 2040040)) (node (node (lf 99516339626131) (lf 12080242740) (lf 99516339626131) (lf 99516339626131)) (lf 3288719405) (lf 119311441764505) (lf 3244315)) (node (node (lf 981886983952629915) (lf 14227767375) (lf 981886983952629915) (lf 981886983952629915)) (lf 11585104751532957909018) (lf 12986944728738600452128) (lf 3457353))) (node (node (node (lf 13221568645) (lf 3539325) (lf 13221568645) (lf 13221568645)) (lf 55528894275619) (lf 125908377182341) (lf 8389501005)) (node (node (lf 3288604689) (lf 10469629980) (lf 3288604689) (lf 3288604689)) (lf 792726454291169416) (lf 5704933395) (lf 16980484317)) (node (node (lf 1237015) (lf 14362787926) (lf 1237015) (lf 1237015)) (lf 106114751766697) (lf 6376087579) (lf 3227943)) (node (node (lf 4228128799) (lf 16644735060) (lf 4228128799) (lf 4228128799)) (lf 16980074653) (lf 15369789603) (lf 3359063))) (node (node (node (lf 1122313) (lf 12885426183) (lf 1122313) (lf 1122313)) (lf 125906229436579) (lf 180324605132808) (lf 7449960495)) (node (node (lf 1812127763) (lf 13087604776) (lf 1812127763) (lf 1812127763)) (lf 11068262641749675245580) (lf 1531274456545771540) (lf 3350935)) (node (node (lf 18143619768341) (lf 126456320278586) (lf 18143619768341) (lf 18143619768341)) (lf 12148170899) (lf 68725987057693) (lf 3178801)) (node (node (lf 35736342732825) (lf 138553766936676) (lf 35736342732825) (lf 35736342732825)) (lf 35738356244527) (lf 130307766132933) (lf 3408225))) (node (node (node (lf 756688309476966532) (lf 2031623) (lf 756688309476966532) (lf 756688309476966532)) (lf 1368103) (lf 7315628109) (lf 974931)) (node (node (lf 46731190509587) (lf 13087637548) (lf 46731190509587) (lf 46731190509587)) (lf 4228243499) (lf 52232641372183) (lf 3293455)) (node (node (lf 972865490711134356) (lf 1597519) (lf 972865490711134356) (lf 972865490711134356)) (lf 12148170901) (lf 139103322218701) (lf 3350935)) (node (lf 123705863938201) (lf 140200551833759) (lf 108203214782563297027211302) (lf 3457383)))) (node (node (node (node (lf 1089541) (lf 3252619) (lf 1089541) (lf 1089541)) (lf 11208532131) (lf 1859779) (lf 7449960547)) (node (node (lf 1187975) (lf 126454038577176) (lf 1187975) (lf 1187975)) (lf 10920688686960707141640) (lf 6510223437) (lf 16712007896)) (node (node (lf 99516339658901) (lf 123157382692916) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605737) (lf 136904298930389) (lf 3391773)) (node (node (lf 51129237020685) (lf 15301640271) (lf 51129237020685) (lf 51129237020685)) (lf 12819325099) (lf 123709823844512) (lf 3195211))) (node (node (node (lf 13221666949) (lf 10469212167) (lf 13221666949) (lf 13221666949)) (lf 29139809902597) (lf 1026937276495052932) (lf 68726792429613)) (node (node (lf 9731940489) (lf 123155772080156) (lf 9731940489) (lf 9731940489)) (lf 1044931881915941000) (lf 14430150867) (lf 2089150)) (node (node (lf 10256777031044682629126) (lf 2031798) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 797232803100295312) (lf 1810525) (lf 3424553)) (node (node (lf 6375596055) (lf 125358687682646) (lf 6375596055) (lf 6375596055)) (lf 12953428125) (lf 59930162520101) (lf 3490135))) (node (node (node (lf 2751537157) (lf 1597575) (lf 2751537157) (lf 2751537157)) (lf 99517145063557) (lf 630851) (lf 131407076245678)) (node (node (lf 10403094675) (lf 117659019165736) (lf 10403094675) (lf 10403094675)) (lf 11879686315) (lf 119311307530437) (lf 3514795)) (node (node (lf 10330320810210796666888) (lf 12885450816) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550824099) (lf 105180088500219139439820828) (lf 3473717)) (node (node (lf 53330676293661) (lf 17047535718) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405495) (lf 1044961022799544484) (lf 3514795))) (node (node (node (lf 24740957888517) (lf 2080775) (lf 24740957888517) (lf 24740957888517)) (lf 10846892702916925472774) (lf 14027432133) (lf 1007667)) (node (node (lf 46731190542357) (lf 117659287601196) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 12618104422856248672278) (lf 3522835)) (node (node (lf 1269787) (lf 14362894422) (lf 1269787) (lf 1269787)) (lf 105015642841239) (lf 121510330736797) (lf 3473729)) (node (lf 106113677861009) (lf 35738356162593) (lf 131407277777063) (lf 3285391))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x16524f3c3250805 0x166a4f4c5450b0a 0x13524f5c4a30aaa 0x27b64aa894f084e) (w 0x27be0fd81ef0155 0x1d5e37788270ead 0x1aba4f8c82f0eb5 0x1b6c3ae49f38d4a)) (q (w 0x27de2b986b893eb 0x119c365881f0f41 0x28c1fc49f98012 0x20bc3d649fb8142) (w 0xf9c1f783cc93fb 0x1e0e370878293ff 0xdaa500c7b50802 0x202c3f64a03868e))) (q (q (w 0x1714503c75f140b 0x1b2e36686ca9413 0x60c37586cd8012 0x20a43784085810a) (w 0x282e004809d0d92 0x16ea506c8250ef9 0x5c1374a0f8446 0x20e43f94a11801a)) (q (w 0x1a6250ac7e71427 0x20bc4164a178a46 0x1ac450dc77b1433 0x20bc3bd4a1d880a) (w 0x28760f28a1c943f 0x1eca510c34706d9 0x27d44184a238dbe 0xd1c359836d144b)))) (q (q (q (w 0x28a6120836a944f 0xdaa515c42109b1 0x8e41b54a2d848e 0x27436b86f8945f) (w 0x1a1a3c7c78f0df3 0x8040554a319022 0x28d62ad86b09467 0x28de08a84c309d5)) (q (w 0x20aa51cca230ec1 0x1a1c35888111072 0x28ee1f386be9023 0x1c2a51ec6250d5d) (w 0x29063ad8a3f905e 0x1d8a521c4bf0a11 0x130434747638dc2 0x291e0eb840a948b))) (q (q (w 0xe22524c4c30d1d 0x5fc1cb4a4b86a2 0x293e30985dc949b 0x2012528c1430711) (w 0x1dec2054a539432 0x295e41787d694ab 0x296e2ca8a59905a 0x1f7252ec5230d35)) (q (w 0x297e3c087dd8fbe 0x1a5a530ca1b0815 0x173c3474a638c1a 0x299e2b984ea94cb) (w 0x13aa534c3d50d7d 0x16dc3474a6b8aea 0x1a2426f85de94db 0xe2c0e5815094df))))) (q (q (q (q (w 0x12243284a71870e 0x1bc4414879e94e7 0x195453ac09d08ce 0x29e641c880294ef) (w 0x1a3a53dc5150d31 0x184c34f4a7d8b9a 0x29fe30686948d3f 0x25264a488550039)) (q (w 0x1d443f5c8250fd5 0x3aa540c2dd0b92 0x26640554a838986 0x25ec00e4a8590ce) (w 0x1d1e414874692f7 0x1fa2543c9f10ef5 0x295c3d64a1f943e 0x1d42544c59b14af))) (q (q (w 0x1d3a545c75d104a 0x2a363bd874f905e 0x1c0c38ac8290e29 0x2a462ad86b2951f) (w 0x2a4e36c87d70b35 0x1f6254ac4b309b1 0x13042754a978db6 0x2a6e1f086be9533)) (q (w 0x201454ec82f0fd1 0x19c4550c5cb153f 0x2a9619a80aa9547 0x1c8a3a9c80b0ea5) (w 0x1b743af47238dc2 0xa0c1ad838a954f 0x2aae0e280aa9553 0xd6c1c24aad8606)))) (q (q (q (w 0xf8c1c64aaf8506 0x20143384ab1850e 0x1fb440587b09567 0x1b7c3b08372956b) (w 0x171a36fc4d90f66 0x2ade1b787b3940e 0xdc255cc3e70d79 0x2aee3f686dd0ebe)) (q (w 0xe2255ec80b1065 0x19f43584abf86ba 0x2b0e35286b09583 0x28542f94ac58ab6) (w 0x1b6636c8a54958f 0x1d6a3c6c7ff0f19 0x1d6e1b986d98db2 0xaea52ac6bf13a1))) (q (q (w 0x120c35c4ac98516 0xfdc1c44acb890a 0x2b3e29f86b8959b 0x16d42ef4ad18c4a) (w 0x2b56543837295a7 0x177238fc82f0e3d 0x16d42ed4ad78c8e 0x1b743af837295b3)) (q (w 0x94415d4adb8fda 0x2b7e51c837095bb 0x2aa570ca3909b1 0xf7c1c44ae3850e) (w 0x1fce53c87f287bf 0xafa53cc54f0b35 0xe22572c2bd043e 0x18741664ae787aa)))))) (q (q (q (q (q (w 0x1ad2166c2d705ba 0xfb41c24ae98c7e 0xe22576c28715d7 0x1afc4f14aef87de) (w 0x1b5e36b87a495e3 0xada383c70708ce 0xfcc0554af3849a 0xd1c1b84af587e2)) (q (w 0x7cc0e28a5495ef 0x2be6130837a94ab 0x19c23cfc79f08cd 0x19fc3584afb953e) (w 0x1ebe41287ae95fb 0x9044ea4aff9062 0x281c1b54b01924a 0x19fc582c5c71607))) (q (q (w 0x1a1426c4b078cf6 0x13fa584c10506da 0x2841074b0b8966 0x7240c942098412) (w 0x2c364128830841f 0x19c2587ca250d5d 0x2c4e1978b118956 0x171258ac8290d91)) (q (w 0x1e742334b178b52 0x494276479d8d8e 0x2c6e26084e89633 0x177a58ec1450155) (w 0x1a3a58fc263086e 0x13042774b21897e 0x1b1441387009647 0xaea087c009021e)))) (q (q (q (w 0x1dc2380c61304c6 0x2741ee86f50ffe 0x1c9403381e88ee3 0xbe404e86ef0d8e) (w 0x1b1e05c829d054a 0x2c960ff833b0819 0x9b6136800f04e9 0xdca13ac8390f6d)) (q (w 0x147c27847b7820a 0x15ac5914b278ae6 0x79453086ae9647 0x171433d86ae9653) (w 0x1fa63f4882d1657 0x2cb63578a1b0805 0x90448286111195 0x170c2e585a9048e))) (q (q (w 0x2cc60a3838a965f 0x28ca599c4a508b1 0xdc21d41f383e6 0xaec2ee85df090a) (w 0x28ba519cb1f04c6 0x19ec2e24b35868e 0x1fb459cc6b3166f 0x1d7c36d86dd1062)) (q (w 0x283438646db8eba 0xf540b184011677 0x2cf61c58387026e 0x66259fc7df0e21) (w 0x8941694b41838e 0x1b443d14225860e 0x1b463e4830788ce 0x17823d1c23b0549))))) (q (q (q (q (w 0xa0c1c34b438866 0x5be0b782b6968b 0x280a5a3c3c11215 0x41426c47b38f66) (w 0x2d2e0a383889693 0x5a25a6c5250d31 0x2d460ec8b4f80ce 0x13725a9c51d0d31)) (q (w 0x109c54a4b55884e 0x171c34084d896af 0x16a431a85c496b3 0x42c2a88b5496b7) (w 0x2d060728b4096bb 0x172a5afc1e502c5 0x51c2864b61884e 0x2d962d485c296c7))) (q (q (w 0x1eb25b3ca9d0e79 0x202c3874a3f947e 0xa940b48b698e82 0x119a5b5c32b00ce) (w 0x52c1c547a18f42 0x2dbe55a84d896db 0x1e525b8c4a50b35 0x283439f4b73941a)) (q (w 0x17825bac409141b 0x209439f4b77890e 0x283650682a48e7f 0xb425bcc28b070d) (w 0x1b743a042ff85fe 0x2dee0f289d08dbb 0x2725beca4102d1 0x1dec20246f18de2)))) (q (q (q (w 0x1b86370871296ff 0x1aba386c8250e19 0x1f645b847138c62 0x1fb655e87ec9703) (w 0x7642cd4abd8d5a 0x2e163f685c29707 0x1d5c04e4b878d5e 0x18c42e143318662)) (q (w 0x2e2622185f28eaf 0x27625c5c6130bbd 0xa0c5384b8d8c62 0x2e465298670971f) (w 0x184c5c64b938d5e 0x2e5628c8698971b 0x1acc5cbcaff09ad 0x1d0655387409733))) (q (q (w 0x9d439d4aa78f6e 0x2e7609b85109737 0x2d925cfc68509ad 0x9f43b84b65884e) (w 0x102c15181b703c2 0x9dc1c54ba18806 0x115c41787929747 0x19f426b47ad8f5a)) (q (w 0x2e9e2a784d6974b 0x2ea62d785b113f1 0x170a5d5c65513f1 0x109c26c8bad956a) (w 0x1fb42e24baf8966 0x19fc34186b30fdb 0x2ece07e81689763 0x2ed61bd868d09d9))))))) (q (q (q (q (q (q (w 0x2ede2bf856d08dd 0x2eda5dcc3511285 0x1ac25dbc995135a 0xe8a5ddcba715fe) (w 0x2ee41bd4bbd859e 0xe241868aaa9773 0x129c22c4aab8716 0x2f063468388977f)) (q (w 0xdb25e1c56b0a79 0x1c4638887df0ec2 0x5a25d9cbb301fa 0x20bc3f44bc58e22) (w 0x59c59d840a8fd3 0x2f2612082a4978f 0x119a5e5c1051789 0x155c35847a58f4a))) (q (q (w 0x12fc2954bcd8d4a 0x16045e7c4ef09e2 0x2f4e51c84d697a3 0x2a4c4164bd586da) (w 0x1a5a549c4a5105b 0x2a5c3dd4bd78c22 0x2a5e13a87908f77 0x110c5ecc45309fa)) (q (w 0x2f762dc868e97b7 0x1402372c81f0dc9 0x153c35a4bdf826e 0x1e2640f878897c3) (w 0x2f8e41386c50011 0x2f9625c858509f9 0x1ac25f3c3ef0d7d 0x2aa3aec75d161a)))) (q (q (q (w 0x1d741b64b0d90aa 0x19e433b8bd48ebb 0x2fae145838c97d3 0x14025f6c4a50ce1) (w 0x19f426a4bef8966 0x18e435a4bf18d62 0xfd41fb80aa97e7 0x2a9619d8aa497eb)) (q (w 0x238a5fbc10b1105 0xdaa5fcc2470472 0x2aa5fdcbb10db6 0x4d25fec3e507c6) (w 0x50c0ba4bff807a 0xe1c0a28ae29803 0x12cc26b4ae38712 0x2b4e12e8ad29807))) (q (q (w 0x134634084d10b8d 0x1bd2602c2411205 0x218c23746f58ffe 0x194c337485f90be) (w 0x1d76085875c90c7 0x1c92603c25d0bc5 0x182a392c6ef104e 0x112c27e4c098ca6)) (q (w 0x1c9404e444b8b26 0x119c36b872a8e4b 0x303632986c29817 0x134426a4c0f8cde) (w 0x304e1f3838c9823 0x305644282411139 0x2ff2586c94d1619 0x305e1f38881135a))))) (q (q (q (q (w 0xe1602880530709 0x229260cc1470a1d 0x1a943ae4c1b8d7e 0x2e5c3584c1d868e) (w 0x2e7e5cf836c983f 0x242a610c3e71215 0x1b2c38b4c239476 0x28c2365c1890012)) (q (w 0x209c39847179072 0x1b16004824b0d8a 0x8aa518c6830b89 0x3245564c258b6e) (w 0x1d9641c8764955b 0x1ce2613c3970eb2 0x1db2233c4670dae 0x28142e546d78f0a))) (q (q (w 0x30a603682b68edb 0x1b32364c6c90011 0x30ae1a58349047e 0x1c0a3aec55b0eb9) (w 0x272381c009162a 0xf9c20646f58dea 0x30b65d286b0962b 0xb3a617c5a90be1)) (q (w 0x13c03b430b8616 0x112620d844880ef 0x16ea223c41b088d 0x107c50745bb883e) (w 0x198624d8660941f 0x10f221fc419087d 0x106421c443d8832 0x132e20e84ca8873)))) (q (q (q (w 0x197a149c0530525 0x14c14a465f8936 0x53e028814e852b 0x5420a9c05102a5) (w 0x125c257415180a2 0x1e60278078892f 0x1d2039c04f00e5 0x106421d4075809e)) (q (w 0x12be1f786c28877 0x111209fc049027d 0x11c0344445809a 0x10c6208843080d3) (w 0x163a2c6c4930b19 0x125432d458f8926 0x16ce20b85b28cb7 0x4f225ec4150979))) (q (q (w 0x12c13f413d8092 0xa06025828084ff 0x2f0a576c35915d9 0xfdc35f4bc38982) (w 0x2ea620b8ba89863 0x2f6a519c0111465 0x123c3634bdb8d22 0x1b5636a80088d8f)) (q (w 0x22367c6cf0011 0x1bcc04e40098da6 0x1bbe377809c8da7 0x2f204ec6f70139) (w 0x1bf406d40bd8df6 0x36e37f80da8de7 0x87237bc72f0439 0x1e9c23e421d8e5a)))))) (q (q (q (q (q (w 0x12f63d484bc88fb 0x14e237dc7c50a71 0x1f8c2d945398f86 0x16ce3f285b28dfb) (w 0x1a1a311c7fd0c45 0x205434346ff9026 0x1cbe40c86868e5b 0x1a4a343c8170d0d)) (q (w 0x208434947a79036 0x1f0e41186928f53 0x1bca349c81d0d25 0x20e410e46f39072) (w 0x14e641c8538843b 0x1fda3cbc80b0f2d 0x202c40447c59016 0x2f640580bc8fc7))) (q (q (w 0x11f237bc80b0ded 0x1f7c3cc447d9016 0x1efe3ef87be8f33 0x1d9a37dc7df0df5) (w 0x20bc37f4767905e 0x1e5641287948dff 0x1d52396c8250e59 0x1e143a247558f0a)) (q (w 0x36e3c280da8e8b 0x1ba2377c8270ddd 0x20a436446e99052 0x1e16414879e8d93) (w 0x1cda399c81f0e65 0x207c25e4737903e 0x1bf640f86fc897b 0x1b3a349c81f0d25)))) (q (q (q (w 0x1f4400446cf8ffe 0x2763e8809c8013 0x1c6a376c7770dd9 0x1ddc395471b8eee) (w 0x1ce63bb87388e57 0x1dd23a6c7770e99 0x1ddc36a47758eee 0x107e20f801c8dab)) (q (w 0x7220cc4190039 0x107400e446988d2 0x103e207801c883b 0x7220dc41b0039) (w 0x216c00e446d88da 0x1e7e4bb801c8eef 0x723e8c8f70039 0x265400e47df91ae))) (q (q (w 0x1fde4c3801c8fcb 0x723fec8b50039 0x245400e47ff92fe 0x202e4b0801c9013) (w 0x72409c9310039 0x224c00e4815931a 0x20664c8801c902f 0x11ba00ec9830039)) (q (w 0x4423740198032 0x6e00d846e8023 0x111624884130889 0x111a224c4990891) (w 0x217420744478932 0x106e02a841a881f 0x1e7a022c0450eed 0x21243e8446f90c2))))) (q (q (q (q (w 0x1dde42287de8933 0x1fda3cfc8810fc9 0x21043fe47d190e6 0x1f9643587fe8fbf) (w 0x20223fbc86712f5 0x216440547fd909a 0x202642888128fff 0x205a405c8791029)) (q (w 0x21f440c4813907a 0x76437801c902b 0x92a363c1b70d8d 0x1b3439887a10c7a) (w 0x1064277473197c6 0x206600c87f6902f 0x206e45382411181 0x1e8240ec68d09dd))) (q (q (w 0x1abc2a5855d0d42 0x644075481f8d6a 0x5061b084c30282 0x3320c8c63111c5) (w 0x1214277436180da 0xd2c36644898912 0xfbc1d148218692 0x1c4055482386b2)) (q (w 0x50c0a0817515da 0xce415b4141822a 0x5141f680ab00e2 0x934141838b070e) (w 0x1be43e9482586b2 0xc743148a74904f 0x26744368a0a9053 0x2354505482f9302)))) (q (q (q (w 0x8f4152483991b2 0xcfe050833e9083 0x5a2424c1df16e1 0x2176205885b9676) (w 0x121421d486180ce 0x16d4433c5df0bba 0xc9433848938c1a 0x235e07f8b4e916b)) (q (w 0x75c205877d0e1a 0x1e3c22248f7863e 0x1cfc403478f8922 0x19c2498c671122b) (w 0xef449049618646 0x202a4bbc63512da 0x24b24bdc01b0032 0x29a4494497f877a))) (q (q (w 0x261e35f89289307 0x20624c6c3bd11a5 0x19c59948198036 0x6c00c87de9323) (w 0x6c00c8948932b 0x30ce18f840295db 0x2d3c22d84d30b35 0x126261ac067094a)) (q (w 0x30d261bc0190036 0x1d2c1654c3583ca 0x128c53a4c398012 0x30f63cb870e9877) (w 0x116a61fc32b0811 0x18d45b04c4196e6 0x311619584029887 0x28ba623c10506d9)))))))) (q (q (q (q (q (q (q (w 0x30cc624c77b13e2 0x2442626c8871897 0x1d143cd4c4f8782 0x6400887fe98a3) (w 0x443fe4c538036 0x135a62ac01b0032 0x4461b4c57896e 0xf0c07e88ba986f)) (q (w 0x167a1b4c9f106d2 0x1f416e4c598a32 0x1afc4854c5b8642 0x317e35f88c898bb) (w 0x87616285b10439 0x25ea630c0670549 0x189435c497b8022 0x2bc61ea8af098c7))) (q (q (w 0x2d62576c01115d9 0x16a42f94c65884e 0x31a63ca880698cf 0x18d4635c3c7110d) (w 0x31be11e8c6a98db 0x166a635c32318d5 0x77c638c80d0fba 0x189444186710aa2)) (q (w 0x226c25286b90792 0x223a639c6990a32 0x22246358c73077a 0x220c0cf82dc98e7) (w 0xf1c1e4888718eb 0x1d5451184d909aa 0x31bc5b087f10fde 0x1682636c42718da)))) (q (q (q (w 0xc4435f4c6f893a 0x3c63bc2950d76 0xdec071813314e2 0xf242e685d90d1e) (w 0x227453188a50d72 0x1a5c41e8c6b18da 0x31cc1a888990966 0x19a2635c88b1112)) (q (w 0x1af44078c6d8ca6 0x313459a83d50ec6 0x1ae43128647110e 0x31361958347114a) (w 0x1af4639c62518d9 0x100c1ea88a50d72 0x1d7c4f887e30ef6 0x313460a8c799406))) (q (q (w 0x15343d24c7b8656 0x109c2e34c7d8a82 0x1034182865e98ff 0x2294640c3e70d7a) (w 0x12945514c8394c6 0x109c551c3230c6a 0x146444d8c83113a 0xf0444386990472)) (q (w 0x223a63dcc7b111e 0x31e2626cc4d1906 0xf0c4414c798656 0xb741b884d5033e) (w 0x1fbc3aa87631446 0x18d45b084270fe2 0x3e408689f89907 0x221c1918c82990b))))) (q (q (q (q (w 0xd1c63c888f0782 0x313444e8c150966 0x222c6358c7b1132 0xc3c3304c4d911a) (w 0x30d2635c6030c0e 0x1f743be87950e1a 0x3c0994c358f02 0x16d430685dc98f3)) (q (w 0x320e186829498f7 0x2032643c0e70d1d 0x87c14a4c898fba 0x1c22645c38b061a) (w 0x23dc4564c8d84ea 0x24341e383c911de 0x7940eb88be91ef 0x30d446b88be991f))) (q (q (w 0x323c205877d0e1a 0xcac1e486990a32 0x260e4c1840291af 0x19a4648c6530d75) (w 0x1dfc3f1832b1927 0x260c49486b90c4a 0x235e19588d71307 0x72c64ac0dd02a1)) (q (w 0x197a64bc3870716 0x232435e85ff061e 0x102c1ea81d7070e 0x4dc0b24c998806) (w 0x9dc1bd838b01da 0xd4415282a3045a 0x327611e85c49937 0x19c424e85a10a51)))) (q (q (q (w 0x1dfc3f186b90c4a 0xf2434c86971932 0x235e46b832b06a2 0x22aa48cc91918a9) (w 0x235c4c14c558796 0x235e626832b11ee 0x1c1a47bc97f1219 0x61423d813f0c36)) (q (w 0x19c433780d70302 0x1f8c0d081a502c2 0x1f843ed87230dc2 0x154403384a50b36) (w 0x14644b5847b83b2 0x3fc4b1895f09e6 0xa5405184968e0f 0x29c4099800f0b42))) (q (q (w 0x17341bd868f01c6 0xf241a886450bb2 0x1d143708c9a92ff 0x326663784589307) (w 0x327e22188070f2a 0x1a5c531897f0d71 0x2d82650c3bd10b2 0x2dbe11e842716de)) (q (w 0x14a4650897712da 0x23cc34c89690966 0xf2445880ff078e 0x1c1c4a24ca1877a) (w 0x23cc45883231942 0xf1c34c83bd0792 0x1c1e46b88f7189a 0x13cc28c847b123d)))))) (q (q (q (q (q (w 0x11ee07f89171226 0x32863298ab91251 0x327c6508c630cd1 0x25dc5b78920993f) (w 0x19c64f89230c1a 0x11ec48e84b30a52 0xc8c1e188ab01fe 0x313c47686990d2e)) (q (w 0x23dc3838911121e 0x1e4a23dcc4d11ae 0x115c2e38707953a 0x1dec5bd840a91af) (w 0x1d6a47bca2113e2 0x2a1c20249778472 0x2dee36c8a2096df 0x3182627c6470d71))) (q (q (w 0x4e43664c9f8472 0x1b4c47f88f51943 0x123c11c8231047e 0x59433882a50096) (w 0x328e08280670546 0x1edc652c7410549 0x1d6a653c8f10472 0x32a65bd89550482)) (q (w 0x31b64648c6d0d79 0x18d43af8a0516c1 0x1af462c88f69957 0x19a4651865311ef) (w 0xf5c35c86250c8e 0x1f8c3bd840307aa 0x7440f08b3f0dba 0x2dec3b0875f13e2)))) (q (q (q (w 0x32b619581051442 0xf2c45781d710c1 0x4146568067194e 0x23dc65148618656) (w 0xf5436e8761167e 0x27c43bd840307ae 0xcac31286690ca6 0x414510875f0fc6)) (q (w 0x124023816491ef 0x31b41e588f69947 0x100c1ea86b90c4a 0x1d7c4f887e30ef6) (w 0x23de19581051442 0x1dec33886c70805 0x1d7c4f886dd0fc6 0xf2c47887b70c6a))) (q (q (w 0x214c4aa88af0482 0x7440f081d711ee 0xcac4308ca903ca 0x288c5a44861820a) (w 0x8e460248f78ec2 0x26560088994980b 0x1d7c5118a0518c9 0xd1c1208c470ec2)) (q (w 0x313c1e0894512da 0x318c2e24c6d820a 0x25964b28c52994f 0x314e3af86dd18c1) (w 0x318439e89f106e5 0x30841c64ca9820a 0x594151813704ee 0x1d843af8b3f0dba))))) (q (q (q (q (w 0x23bc1a38067188e 0x32a411c88f311e2 0x30842064cad820a 0xc4c19188f311de) (w 0x31344308c6d195a 0xb1c3ce86e690c3 0x308616e82d90106 0x288c1b786851691)) (q (w 0x171c3f887ef0ec6 0x11ee430847a989b 0x1c3439f80671935 0x75c205877d10c3) (w 0xf2419189671176 0x225c1e388fd077a 0x3f40eb8b7a98db 0x32be1e588bb195b))) (q (q (w 0x100c1ea86bf1375 0x8e463086dd0efe 0x32be1958caf11fa 0x19a4658c3d51819) (w 0x246a65ac4031967 0x4440c4caf995e 0x32de543836a9033 0x32be4a78caf112d)) (q (w 0x8e463083690e79 0x246c1e088fd0646 0x246c1a38caf12ce 0x253c44b893518da) (w 0x15c0b4436988f6 0x189464989e288f7 0x102c3bf87e30d72 0x23144b8832b03ae)))) (q (q (q (w 0x31b645083bd0792 0x32be25a854109ad 0x32e631385ab0b89 0x278a65dc7e30ebd) (w 0x32fe49f8cbd9476 0x27c43bd8af10805 0x32fc4b8832b1442 0x22844db8925020a)) (q (w 0x330e1e588c49983 0xda44ac8c6d1981 0x31b639b828086d3 0x2792660c347188d) (w 0x1afc4f24cc59476 0x1dec2018cc787aa 0x25cc1958a2113e2 0x26e44938105198a))) (q (q (w 0x33164a0895b1146 0x8f4664c3b91211 0x4dc1ea8a4a9997 0x333e31a8908999b) (w 0x6844f580850349 0xf144638551010b 0xa7411e82331212 0x263c43d8b3d04ee)) (q (w 0x1f743bd871f06a2 0x326c030805b0f02 0x102c3be873f0e1a 0x332668c32b03ca) (w 0x2fd424e807b067a 0xe1c33882dd07ea 0xa7448482770c6a 0xdec463822d078a))))))) (q (q (q (q (q (q (w 0x15c66880ed01fe 0xd4443e89a91936 0x1cfc386877b0e9e 0x102c3bf87e30efa) (w 0x33464b9832b03ca 0xa7a664c3231991 0x332c31a8b6116ce 0x95c099837a9997)) (q (w 0x298c14a8017001e 0x24240338ccb13ae 0xc0413b83b90776 0x27941f3840d070e) (w 0x26e41a888a31992 0xf146678b608603 0x3fc1bd88c7045a 0x271425984d901da))) (q (q (w 0x334421389cf0a32 0x30d42054ccb86a2 0x326261ac32b03ca 0x273c28c89c50886) (w 0x275c53189dd186a 0x1e6c3da87f11996 0xcac4f280671306 0x331434c830112e6)) (q (w 0x25044ad88a31372 0x86610c839a8603 0xc061b4830113c1 0x23aa1b4cc630ce1) (w 0x2fe4631ca631902 0xda4407876306e2 0xf0446584a5020a 0xf9c4754c81868e)))) (q (q (q (w 0x32066408313081a 0x2fe421388f706e1 0x12cc631810511c6 0x3204470851911be) (w 0xf044658699068e 0x101453488ea98c7 0x28844f8877b03ca 0xc9465a4c81820a)) (q (w 0x1ae431286471196 0x136421388e311d6 0x167c28c88df0966 0x1d845118c8111c2) (w 0x27c43bd875f0fc6 0x41463188d31442 0x6c00c877698c7 0x318c4424c818022))) (q (q (w 0x18cc3d04c6391ba 0x3fc1e488a6996b 0x1f8c6598406998b 0x32ce3da87b10f06) (w 0xc942a88c7106d1 0xf1c1e488cb114e 0x237444281e5094a 0x238c531897e86d3)) (q (w 0xc9465984d9084e 0x1ae41e386251196 0x146446f84b311d6 0x3314422836911c2) (w 0x1a6434b888511ba 0x229c0eb8c63119a 0x2334442898d0792 0x30221b4c8d118c6))))) (q (q (q (q (w 0x236c640497f84ee 0x239c1b488ce91b7 0x1e12180c30111d2 0xda665c85cb085a) (w 0x8cc2d684d10e2d 0x105420b8716931b 0x318e381813e9813 0x31c625a853109ad)) (q (w 0x32060e881bf02c5 0x32ce18c83d70805 0x33160e883d90809 0x332e20a841109b1) (w 0x6142a48c710a71 0x1f242b04539896a 0x11cc26c4ccf860e 0x124c2cc447389ae))) (q (q (w 0x107c3474cd1891e 0xf244544cd3883a 0x12543374cd5878e 0xf244584cd7891e) (w 0x59a66dc3bd19b3 0x1e8266ec049008e 0x1b2436686f10cae 0xa7401282a299bf)) (q (w 0x338e2398cce99c3 0x166a672c1df0809 0x7840b441dd83ba 0x8cc2e24ce780c2) (w 0x33ae41087a099d3 0xf043db823911e1 0xc8c19588f299db 0x324e3f18c9299df)))) (q (q (q (w 0xa92678c1371745 0x29a461943218642 0x20664cc881899e7 0x24d24ccc1e50809) (w 0x6440a4cf59476 0x26a64d4801b0022 0x1b5425b80f309b1 0x18cc31385c10f4a)) (q (w 0x33e61f3838899ef 0x33ee4a0813706a2 0x27e267ec3e7070d 0x18cc3c24cff81e6) (w 0x19a21b4ccb906d2 0xa0415146578cae 0xa9410982a29a03 0x33ee67d89e49a07))) (q (q (w 0x1b4a682c5b70bc1 0x16c3d14d0783c2 0x3426262868e8f47 0x233a685c3251195) (w 0x21c453a4d0d9476 0x29d2687c99f130a 0x33a2665cca31996 0x12543334ce98b5a)) (q (w 0x6ec1ce4d11891e 0x124c2c9439d837a 0x18dc3564d13891e 0x157a68bc5591a2b) (w 0xf1448046d18da2 0x7842054d19917e 0x1b2268ec3291a37 0x34863788d1f8462)))))) (q (q (q (q (q (w 0x27f4217824316b1 0xbf453a4d23953a 0x1a84351855903a2 0x1abc35a840b0806) (w 0x22cc53a4d259a3a 0x16b43664d27907e 0x9dc1c34d298f42 0x195e18d86569a57)) (q (w 0x34b61ab83551011 0x170a697c6810be5 0x28644f94d318b56 0x6d60da83969a67) (w 0x34d617d82f30539 0x34de09481170fed 0x6d61ec81b50809 0x19a269cc4b709b1))) (q (q (w 0x2ca2692c32b1a4a 0x1ebc26a4d3b863e 0x1ebc26e4d3d9062 0xd5c3474d3f9062) (w 0x29843584d418992 0x350e35281e50656 0x33fa50ec54f1439 0x1a0426a84d90a8e)) (q (w 0x13420984a10486 0x172c69885c31a22 0x1f8c22b845b19d2 0x20cc3ca87af0fd6) (w 0x18c421386af1062 0x1e544184cff80ce 0x34c62a78d429a23 0x291a30fc61f0e2d)))) (q (q (q (w 0x1eb45a44a478656 0x104c20a84111226 0x335c63484588f5b 0xdea634c48f0922) (w 0x34fc3564d4386a2 0x4a44044d3f8a9e 0xefc45f4d45915a 0xc8c5c94d479202)) (q (w 0x352e6378d498c72 0x12d42a38d3d0d61 0x3fc0eb8b4e9a9b 0x170c34084d49a9f) (w 0x1a526a9c4271aa3 0xc3c1494d558a32 0x3272149c6070c06 0x28945614d578c7e))) (q (q (w 0x263412186d49ab3 0x19dc25b84d10f4a 0x135431e862d0d0a 0x109c5aa8d531a9a) (w 0x20c43f587af1056 0x29d2268c54f0d62 0x263626e8caf0846 0x350c13b822d0535)) (q (w 0x5a409b80ed0716 0xdaa6a9c35102ce 0x9046adc6af144a 0x294c3334d5d8c62) (w 0x20cc3574d5f8d5e 0x194c2f74d61940a 0x359661a894e9ac7 0x1e0c41988051a49))))) (q (q (q (q (w 0x170c3f88a05153a 0x18c467f84270cf6 0x33fe4a5894710a6 0x23c42ad83c5115d) (w 0x260c41b8d4b0d62 0x352e195892b00ce 0x4e409d827b19bd 0x17bc21484230952)) (q (w 0x115c22c8bef0be6 0x19c3cd87c10ff6 0x1d145d04d678886 0x31644a88d670f06) (w 0x352c339867b0d46 0x2554306895700ce 0x252c4a3885319fe 0x20c46924ba18656))) (q (q (w 0x27c44fa87e30ef6 0x18c412087b70ebe 0x352e6378b9299ff 0x59411f81390da9) (w 0x1d143708c611a06 0x4ec2c64d6980ce 0x35a43e08bef09fa 0x4143c287a50f9a)) (q (w 0x2bfc6014d698966 0x35a42a38d6b8d62 0x110c6a586370c52 0x214c62c89510d22) (w 0x4144a9894b128e 0x35b652986689a97 0x25426a5c32b1a95 0x311c3b18c591ace)))) (q (q (q (w 0x19fc339867b0d46 0x255430689571a96 0x254c5d0890f19fe 0x252c4a388531aca) (w 0x20cc35a4ba1929e 0x1d8c6234cff940a 0xeec4574d4b8f6a 0x298653086b49acb)) (q (w 0x35be09d81391415 0x162e3d0858b0da5 0x35c61ad835d0831 0x140c25d86cd0b15) (w 0x12ec4fc458b8a02 0xd441c54d738972 0xe241488b1c9aeb 0x167a58ecbfd070e))) (q (q (w 0xfc21e4d778aca 0x2a265448b549af3 0x35ee30989d7094a 0x2dc43f086e1169d) (w 0x322c5254d7d91d2 0x3fc6bd8d7c9917 0x35ee4e7855103b2 0x17cc2f7827b1755)) (q (w 0x31361208c4c9afb 0x35fe2e1823319ed 0x167a6c0c76306e5 0x179430b4d83839a) (w 0x2b86570836e9b0b 0x90462686830d02 0x361e5ca89c4989b 0x362607f8a23152a))))))))) (q (q (q (q (q (q (q (q (w 0x152434082431afd 0x3fc26e84d918ca 0x326c4a04d7f884e 0x25cc664c0671992) (w 0x35fc3da86e11a9e 0x249c6c487430fde 0x263c43d8427189a 0x35fe6bd80ff134e)) (q (w 0x16826becba91af9 0x33226c4cc030a7e 0x33ec5f74cc98e86 0x110c664870904ea) (w 0x35ec5ca89c50d22 0x35fc4eb860d13ba 0xd4459e4cc9924e 0xcac15182771282))) (q (q (w 0x249c664897303ae 0x33263a1806701fe 0x75c1958cc70801 0x4e45d48d66998f) (w 0x11cc5f785490852 0x12cc2218c03152a 0x9d437080ff0d22 0x33ee38589fd0e12)) (q (w 0x361a690c23f1a41 0x269c4c7887b19f6 0x362e28c850e9acf 0x33044ad835907bd) (w 0x359c0b281371282 0x1d846648cc712e6 0x27746bd80ff0f02 0x35fc4eb80670c1a)))) (q (q (q (w 0x116429f8c6e87bf 0x2712663c4431806 0x73409b8cc71b16 0x19c07f8b4f02ca) (w 0xf7c59f87991446 0x275c30689dd0892 0xf7e6bd887d1afe 0x33264f889fd1611)) (q (w 0x1e5c2f7866308a5 0x2a543d587b11426 0x16a43488443175e 0x275c6c38d67884e) (w 0x23a4308861313ba 0xf7e07f8d7b07be 0x2b826bdc5151485 0xdba570c025004e))) (q (q (w 0xc45a44d7f8492 0x362e38681689b0f 0x1d6c205802510b5 0x2ad42e5485b8202) (w 0x1af26c6c42716aa 0x2a1c6604d8f861e 0x286c3574d91880a 0x156c5cb8ac49b27)) (q (w 0x1f8c3bf4b9781fe 0x365e20386711b2b 0x2f2a6ccc3250c72 0x7340be4d9b83ca) (w 0x2e9c51c836c9b3b 0x36860ea84049b3f 0x368e49586a51281 0x13aa6d2c4370831))))) (q (q (q (q (w 0x28342054da78d1a 0x36a62da8606941b 0x36926d5ca130be5 0xdec5da835706aa) (w 0x36964a68aec976b 0x358e5098d630d75 0x19c46d6cd950815 0x36c61958c609b5f)) (q (w 0x32262cd8c890ce1 0x36ce12f824f1291 0x19c1528b6902cd 0x36d63be840096d3) (w 0x1fe26dbc6130d2d 0x32342804db98f7e 0x36f61aa8b8e9b77 0x36fe27f8c8d02c5))) (q (q (w 0x362e3be80671b15 0x154425281df1911 0x37066ca86689913 0x25226e1c51f0d31) (w 0x25226e2c11b025e 0x1eda6e3c1230226 0x353c44648f791ee 0x184434c88d10a4a)) (q (w 0x372e2d48c7e9b93 0x1b845028dc912ae 0x13626e4c7b50f62 0x25442598dc901fe) (w 0x91c47b4dc9972a 0xf241e5890f11e2 0x373638b875891ef 0x31326e7ca3f02c5)))) (q (q (q (w 0x159c5764c4d820a 0x25364a686b90aee 0x2bb63f8874518c1 0x353a3b6c76d0ebd) (w 0x14944464cfb99f6 0x115c24e81590b3a 0x9d43cc850108a6 0x2ebc2e187e70fde)) (q (w 0x1a4425985a9084e 0x8e46544dd18886 0x22bc1e4890f1953 0x214c4a3894b19f6) (w 0x2d344464cfb864a 0x23c44688cfb1ba7 0x37444aa86470c26 0x2e544a88625128a))) (q (q (w 0x253435b8dc3129e 0x23c411e8dc8929b 0x243c47b83c7115e 0x1494213888d189a) (w 0x184434c895511a2 0x25144a689570c1a 0x25446e1894f0966 0x2ad426a48f7972a)) (q (w 0x109c29f85c3129b 0x33ee2d484b31ba2 0x197a6e4c9f1188d 0x374635f86bb0622) (w 0x109c6264dd592ba 0x23de47b86969baf 0x35526ecc51f0d29 0x32946764ddb8c1a)))))) (q (q (q (q (q (w 0xf04478823900ce 0xc8c6e983bd121e 0x23c434b861311a2 0x370c4a788f70782) (w 0xf0431a88f099db 0x374e676895511ee 0x234462683bd121d 0x374c67d89570c22)) (q (w 0x1a64292888d084e 0x2e544a88dc3129e 0x1a5c47b8ced12aa 0x13f44fe87b891ef) (w 0x2572626c4b309ae 0x374e4958ced9476 0x3fc0ec85511511 0x1aec1f4865e9513))) (q (q (w 0x2b6c2e24ddd8d7e 0x17ba6efc6350b52 0x285c44647f38fe6 0x8f45b0894f1b62) (w 0x378e1fa865e9bc3 0x25746f2c6bb0d7e 0x2a746f089550c1a 0x19c440788050e8a)) (q (w 0xcac47b8953094a 0x102a6f0cdd3128a 0x12946d74de78f06 0x254c6d7c1e50656) (w 0x37a66e9894511ee 0x253c64483cb115d 0x23c46f4888d142e 0xcac47b89531bc2)))) (q (q (q (w 0x378634b8dd3128a 0x22bc12080fd06e5 0x23c41e383cb121e 0x17ac5994de98c6a) (w 0x1294033866f0546 0x1a5c2f5c60d12ae 0x1cfc3ca8de912aa 0x102c3bd877d13e2)) (q (w 0x254c0f28de10656 0x36b46e9894511ee 0xcac47b895303ca 0x34aa6f4cdd3128a) (w 0x8e4517829d068a 0xf2c1e488f1121e 0x100c0ef83d5115e 0x1e0c3b187450816))) (q (q (w 0x251447b8953101e 0xbf43b84d2b9ba6 0x100c0ea81e71bd7 0x214c4a58ded8816) (w 0x374c4a2832b0cde 0x282a6f7c8f712a6 0x34d41a58349021a 0x243c11c8a2f06e6)) (q (w 0x22bc1e583c911e2 0x252c0ea81df03ce 0x23dc4a98853128e 0x1dec4f88dd3128a) (w 0x166a6f8c77d0e7e 0x19bc6f78df1159e 0x254c6e989450656 0x1e0c6f64def91ee))))) (q (q (q (q (w 0x214c4a58def0fc2 0x374c4a2832b0cde 0xcac69588f712a6 0x37843128dd3128a) (w 0x253c47b8953094a 0x23de6f4888d142e 0xdb2695c6350cd1 0x42c2058dd3950e)) (q (w 0x12943374de183be 0x23de47b892a9bd3 0x17ba6f6c7f30cdd 0x2f5c6ea4def8886) (w 0x1c4638881629bab 0x37c630884491af5 0x23de47b8dd511a1 0x1d8c27e868506d9))) (q (q (w 0x16643ea87e104ea 0x15042a68c849bab 0x37ce1208b16990b 0x17ba6fac0fd16a1) (w 0xbdc3b84df79426 0x30ee2558c3a9bf3 0x17ba6fdc56b09d5 0x10942e14dfd8d02)) (q (w 0x380625f84e89bff 0x32d26ffc6331bfd 0x284c3c84cb58c4e 0x381622985ef1c07) (w 0x2e8a703c4b309f9 0x295c26a4ba3868a 0x1bbc373808294af 0x382652f85988ddf)))) (q (q (q (w 0x16626f3cde70fc1 0x35f44684e0b894a 0x184c0688423005e 0x2f944f68ba709aa) (w 0x9d450989fd17de 0x251c4a587910f26 0x12cc221869110a6 0x23dc4ad894f0a9e)) (q (w 0x383633d86b09afb 0x184c468832b0bd5 0x1f8c3be87950e7e 0x371c6a145eb8efe) (w 0x79c0db87709b8f 0x1dc2707c40b0806 0x19fc3564e118b12 0x8b467f85c49c27))) (q (q (w 0x1eec27e4cff9a86 0x385e22184589c2b 0x37b270cc0d10279 0x36c270dc4430cb2) (w 0x18c45c94aa7954e 0x18e41dc88f09c3b 0x116270fc8f712b6 0x9d43ca850302b2)) (q (w 0x382c6ea87d50fb2 0x19647084dd5894a 0x17bc2028b131c23 0x1f6c50987830fc6) (w 0x2c4e34887d50fc2 0x1e0c2f78e110809 0x1a44401880f1426 0x199c18e8a769c23))))))) (q (q (q (q (q (q (w 0x166c2a98e110ce2 0x29de2c485851626 0x2c4e019803d0575 0x1ac252cca590d61) (w 0x153c5dd4a5b94b6 0x30ac1b64bbb8966 0x1a843574c2b86e6 0xc744148a751c23)) (q (w 0x38463148e109c43 0x243a711c6590cdd 0xcac03389831792 0x90414e4e258e8a) (w 0x33ee67d89569c4f 0x1dc2714c6310b89 0x102c20182f903a2 0x1b743be82a31a3a))) (q (q (w 0x38ae195870f0e1a 0x25442a7851912a5 0x23dc4ad8a9509ba 0x311c33e8bd29c5b) (w 0x2f4e0828afd0d62 0x20c43b187af173d 0x2f4e0828bd3106e 0x20c42e1867b0d59)) (q (w 0x27b43d887af140a 0x18c42de84cd0a9e 0x2f5c67d49ed884e 0x14944468dd711a2) (w 0x254425989ed12a6 0x23dc4ad86310d32 0x27b433e8d3e99f7 0x14644468953020a)))) (q (q (q (w 0x1a642138cfb0a3a 0x33ee47b895b0c62 0x254c69fc54f17a5 0x2e4435a4e2f911a) (w 0x1f8c7118e0e9723 0xcac41b88330f06 0x38c66488dec9c1f 0xcac70786b10cf6)) (q (w 0x23444ae8ced128a 0x255c30986910886 0x153c2528a630d2e 0x256c429894b12a6) (w 0x254467d895511ee 0x8c411f8ca09c1f 0x19c5538e2b02ca 0x294c32b4ca1820a))) (q (q (w 0x339c6b786291c22 0x594118823f0f42 0x15645538ca11c56 0x19c0828bd30a8e) (w 0x1e640fe8cc68caf 0x1fd43fc88af13fa 0x16bc5cc85ef0ab6 0x12cc31486a10caa)) (q (w 0x2c52650c4430d22 0x7f44ae8d690626 0x1a442c8855b115e 0x298c4ab8ca10886) (w 0x251c4298657128a 0x223408280671296 0x23444a88e0f0a4a 0x1a6467d89551b6e))))) (q (q (q (q (w 0x2fba663c8f712b6 0x1eac2c682750276 0x1f346638c03189a 0x110c34885910f0a) (w 0x251453189571942 0x252c4a388530cae 0x1494446810500ce 0x36dc46889511c1e)) (q (w 0x256c34c8cfb12aa 0x1e5c70b465791ee 0x151c5e94ca18f62 0x12846508472998f) (w 0x298c4ab8cc70cae 0x254425988f712b6 0x36dc4688067020a 0x14944468cfb12aa))) (q (q (w 0x38ba32bc6991c1e 0x1a6432b851d0a32 0x19c232bc8f712b6 0x17ac3f189550c62) (w 0x23dc4ad840b0efe 0x29dc6ea45eb83ca 0x18c42d486910886 0x184c5eb895512ae)) (q (w 0x17ac195832f11a2 0x22344a981e5094a 0x1a5c50b851f12a2 0x251c4a5869914f6) (w 0x256c32b894f10a6 0x17ae676894511ee 0x2a7432bca3106d5 0x9045e4873d13e2)))) (q (q (q (w 0x3c41b64a778c62 0x1bc436986c91042 0x331e08088209943 0xdca67dc37306d6) (w 0x46c6de4b7d96fa 0x366242ac8551b8a 0xf9c4a24d6983ca 0xe1c47883d51ad2)) (q (w 0x21546a182ab04b2 0x22344a984a512ba 0x256c50b8a7b0a3e 0x1a5c34c835111ee) (w 0x140242ac5eb121e 0x19cc33e89510886 0xe2c35781370296 0x3b46a182ab1b66))) (q (q (w 0x109c34c83511c5a 0x1fbc51187e704ea 0x253c5b287eb1062 0x23dc4ad863110aa) (w 0x255c34b8db712aa 0x21562f5890f17ae 0x23c46b4c3231721 0x21544688d4304ce)) (q (w 0x27b44aa84a50a9e 0x253c28e89510966 0x1a642928953142e 0x23dc4ad85eb121e) (w 0x25141958c889b33 0x366408f8ced115e 0x285c4a7885511a2 0x243c34c852512a6)))))) (q (q (q (q (q (w 0x34146e34ced8bd6 0x189431c88f104ce 0x35f4229842119da 0x255453189570886) (w 0x254c25984a513da 0x1474292894f12a2 0x1a5c47b895b142e 0x255e2f5890f0d32)) (q (w 0x291c0eb80ed1b15 0xf1413388af1a86 0x387c4788955128a 0x23dc4ad86390c62) (w 0x215446885eb121e 0x21724f6c957111a 0x22bc4a281d70656 0x215446883c50772))) (q (q (w 0x350c0768957111a 0x2e8242ec5eb121e 0xf4409681b10356 0x1a5c47b895b07fa) (w 0x215446885eb121e 0x25425d0c957111a 0x1ebc4a98c03172a 0x1ad45c88831094a)) (q (w 0x27b447b895b0ab6 0x12942ab8b9099db 0x253c28f89531afb 0x1a6447b895b19da) (w 0x25141dd88af13da 0x217447883231742 0x22340338d4301da 0x243c42a88d112ae)))) (q (q (q (w 0x321c525485d8bd6 0x243c1a8895d07ce 0x34944a74ba18bd6 0x147c40788370efa) (w 0x36c44a989830e7e 0xc8c5d089451b5e 0x9ac2e7894911e2 0x2174116825704ce)) (q (w 0x256c42989471296 0x243c34c869711ee 0x223403389ed0bd6 0x214e42a88d112ae) (w 0x1abc213867b0b85 0x147c3f88837129e 0x256c6d789531c4a 0x2154468869911ee))) (q (q (w 0x21764f68957111a 0xf9c55c85ff070d 0x185c42e894512ba 0x1a5c1a8885312aa) (w 0x17ae42a85eb121e 0x29d2429c7c50f61 0x164a42ac5890b0a 0x28643dc485d9c2a)) (q (w 0x23de0e6817491a3 0x2f624a3ca970a05 0x79c2054949884e 0x18c42e5494b8652) (w 0x109c58384d092af 0xcac14e49ed8482 0x2c1e4fe84d4952f 0x1e822f5c5eb1255))))) (q (q (q (q (w 0x1ac435784770a86 0x2f6635186b09743 0x18c45b24c878a86 0x3496308869c99db) (w 0x2e1635a86811709 0x1a8c5f288d10d61 0x170c38384529b17 0x36662a186b48e0f)) (q (w 0x1aba6d7c12109e1 0xf542014db38cfe 0x1b22360c6530d82 0x5946e2c0f30206) (w 0x53c0e586be9b8f 0x53e284850f098e 0x1e126eaca190d5d 0x1632707c5430aa6))) (q (q (w 0x387e3c28e158f9a 0x20a619786371051 0x2e9a712c23706d5 0x28644fe854f1582) (w 0x38ae0e6840c9583 0x1aba716c1e50815 0x13aa717c6a10c5e 0x3282719c4bf0a2a)) (q (w 0x9dc15d4e35846a 0x38e628a869a9c6f 0x5640ad8b6f06d9 0x20b641686b496df) (w 0x10c24acc5eb12b1 0xd741c34e3b804e 0x38fe12085ca9c7b 0x171a720c2370d99)))) (q (q (q (w 0xdb2721c36b0d06 0x109c26c4e4581ea 0xbcc17785f09c8f 0x392e39b86d29c93) (w 0x165405d81c10da5 0x5ea726c2f10b36 0xcbc2054e4f828a 0x2ae2729c1db1ca3)) (q (w 0x16142254ab98ca6 0x395631289f68897 0x91c31f8db306d5 0x2f662a58bd89b67) (w 0x143a5fdc24717f5 0xe3272bc1470a2e 0x2ff40558e59828a 0x34a25fec33b066a))) (q (q (w 0x1a042e14d298b56 0x1aba72ec4d91cb7 0x4c272fc6a10c5a 0x2dda730c0190022) (w 0xc341154b778916 0x19144bd4e638612 0x22e44ca4e65934a 0x2864709836a9173)) (q (w 0x2d74494499593e2 0x2d62709c9d91376 0x181a5acc9fd153a 0x16d413182510836) (w 0x2db61ae8b6c9ccf 0x225a734c55714b5 0xaea735c10b01fa 0x106a063c2b9018e)))))))) (q (q (q (q (q (q (q (w 0x156c6014e6d86b6 0x288c4188c2c9cdf 0x5ea738c76113ea 0x5ea019c1770066) (w 0xa3c1c54e7380ea 0x144c5334e7586b6 0x1e8416486d294cf 0x40402e81688593)) (q (w 0x71e0e381509cef 0x6ca73cc1e5169d 0xe5a049c11d0126 0x1c6453a81890d4e) (w 0xbb45054e7b8dea 0x79c1ff8395042a 0x105420884da85db 0x39f63188b1687ff))) (q (q (w 0x232273fca3b1281 0x46c20c4e819476 0x240a741c4eb09d2 0x2412742c96d064a) (w 0x23f2743c96f064a 0x23fa744c967064a 0x208a745c969064a 0x1fac2e4430b8616)) (q (w 0x194c3364e8d9062 0x93c12f879e9d1f 0x3a4e35285ea9d23 0x1b32072c0e5038d) (w 0xa2c1c541c7846a 0x3a5e51d896a9d2b 0x13ba697cd2f0a01 0x3a6658f812b0d12)))) (q (q (q (w 0xafa5a2c35b1689 0xce40368e9b84b6 0x2e3e1ad8b8e9d3b 0x3a7e15c80350579) (w 0x3a863188d611cf9 0x1402751c0571c2d 0x28643df86af0cfa 0x16a42f987f50ff2)) (q (w 0x1402752c6910c62 0x19ec33e85f31b72 0x1e2471d4ea78d22 0x2e8470b84530c6e) (w 0x28643cc86af1c22 0x110c25287f50ff2 0xa1c1fa83869d53 0xae406383409d57))) (q (q (w 0x7642ab882c8683 0xd5c08b837a9d5b 0x144029838a9d5f 0x13ac241843c9d63) (w 0x10d4021448389da 0x3a4e74986ae886b 0x3a642bf856d0021 0x28645f84e99886e)) (q (w 0x77c4164bf193fa 0x97c20e482d8aae 0x1a341bd4eb3849e 0x1eaa75ac4c31d66) (w 0x1fcc3334eb79ac6 0x1afa75ccc910fe7 0x15a429e4ebb97ea 0x3afe12383709d7b))))) (q (q (q (q (w 0x20c43d787eb1aa1 0x2f9c2f54d518d66 0x3ab2761c6a51d83 0x14c1c64ec5894a) (w 0x197c35e4ec780a2 0x3b2e07f8d669d93 0x18d41238abb162d 0x3b3632f86ba9577)) (q (w 0x365e0f284a51b2d 0x1aea767c7bf0fdd 0x3fc5cc4de39bc6 0x188a5ccc4b30ab6) (w 0x1a1a311c655058e 0x3a4a343c5010f7e 0x129475c4e93875e 0x23443574eb98886))) (q (q (w 0x3b4e2138d509da3 0x3b561c581cb070d 0x3b5e212842b13f1 0x2e2276cce5f1741) (w 0x1eec2814b898b52 0x129c0f3859a9db7 0x131c0a585109dbb 0x7260e483fa9dbf)) (q (w 0x38e25c7c017171d 0x91c5ad4df19be2 0xa7e3a2829e96b7 0xd6414383ed070d) (w 0x31c03982ba87db 0x111e02a844680e7 0x29c2635c5b518d5 0xe042884a719d62)))) (q (q (q (w 0x28ac2ef4ee18d1a 0x275a515c5a70d02 0xeac1804ee38c72 0x183c6d44ee58d56) (w 0x30a612d8c289b53 0x202a773c247120d 0x3b7c4054ee98256 0x3bb61458da89dd7)) (q (w 0x1402777c35d1015 0x37f613a8a131bfa 0x3bc64db84bf1385 0x171a779c27700e5) (w 0x5ea77ac42b0492 0x54e050807102a6 0x319a77bc4a508a5 0x30f40b34ef99426))) (q (q (w 0x129e25381e308b2 0xdea583cb070f25 0xa7a77dc12304be 0x9dc633429f80ae) (w 0x15c07681789dfb 0x140422b84d9026e 0x1fbc13a87991446 0x16a421385c70fce)) (q (w 0x367277fc4430966 0x214c26c4d9d80ae 0x12cc22184270be6 0x1d041b548538b52) (w 0xf5c0f386d29e03 0x1122781c4030816 0x26944bd444980aa 0x23ee47d8c3692f7)))))) (q (q (q (q (q (w 0x1e3a4d2c12d1a6d 0xce4614478f809a 0x8761a6821c9853 0x388a61bc6a31a99) (w 0x545c74d378636 0x35363078e66971f 0x20e2555ceb11555 0xa5c18048399086)) (q (w 0x349e45b8d269c47 0x36f26b9c4151ae5 0x1a446fe4dbd802e 0x14e635485389bfb) (w 0x35ba570c10d15c1 0x1a4470d4d6f8092 0x215624988549c37 0x3b5a61dc48f1875))) (q (q (w 0x1a4477f4e678822 0x39366688e4c9daf 0x337a225c4b90895 0xffc4c64cdf892a) (w 0x26361978e2087ff 0xcf619e80a30685 0x20921a1c4bf14cd 0x546de4825802a)) (q (w 0x506009814094cf 0x2a8a253c063094d 0x28c32f4aa3847a 0x38862b586b89b7b) (w 0x2f520c7c18f0a79 0x15440858eff8966 0x2d9e5b38b609e0b 0x3c1e12982651029)))) (q (q (q (w 0x167a392c72503d1 0x8c43664f098a36 0xc241fd4f0b847e 0xc2676a83870456) (w 0x3b62786c55b1ad5 0x28641b9836b198e 0x150c53a4cc793e2 0x3c462a986b49e1f)) (q (w 0x1c1409f4f138c7a 0x9043984f158dea 0x3b4e31f8ed29e2f 0x78e0f1806102cd) (w 0x207278cc3471d7d 0x109c5514f1b886e 0x35262528d489547 0xdca78ec10509ad))) (q (q (w 0x290607e8b511482 0xdb278fc1071041 0x3c864f88a1915fa 0x3c8e35c86470799) (w 0x1aba792c065177d 0x14742234f278ce6 0x3f40eb875a9e53 0x3cb6324801a9e57)) (q (w 0x2fb2305c4470c15 0x1a5a797c77f0fc6 0x12944984f318c2e 0xcac470493198c2) (w 0x9543248b429e67 0x3cd619588cc9687 0x278279bcd950805 0x386279cc9d50c62))))) (q (q (q (q (w 0x1c0e08680f90e06 0xe1a182c3050cc1 0x20c45954f3b851e 0x3cf63af89f5140a) (w 0x397279fc7450545 0x7a27a0c9fd153a 0x73420447278e4e 0x26cc082889c8813)) (q (w 0x3d160de81629e87 0x27927a3ce39088d 0x9445274f4987de 0x2d6c1238b02949f) (w 0x126c35d89ac9e97 0x26b62528afa8937 0x2bee128824d0c9d 0x37ca527c5b7149d))) (q (q (w 0x280a7a6c2411606 0x8e416c4f4f940e 0x84c7334f51863e 0x3d5609b83889ea7) (w 0x2d927abc05702ce 0x2b1e2d48443158e 0x1be2288c1470a21 0xc7c7164f5983ce)) (q (w 0x389671286cc9eb7 0xe2a7aec23906e5 0x7645d94f5f8286 0x18dc29a89f89ec3) (w 0x384410a823f01a6 0x280c1b686af0d62 0x27c450c8397072a 0x31143bc877b0eca)))) (q (q (q (w 0x2e840788f0a9ec7 0x135457f86ac9ecb 0x283257fc4270c62 0x3b46a14f67845a) (w 0x3dae261841c9ed3 0xcac7b6cde71c15 0x392c1404f6f83ca 0x3c7e78f83729c97)) (q (w 0x1ad27b8c6390d5d 0x8aa7b9c6370aba 0x18dc35a4f75851e 0x3c4631b8f109eef) (w 0x20a27bcc31d1941 0x110c27e4f7b8a6a 0x77625581dc9efb 0x3282255c1e71ca1))) (q (q (w 0x110c77b4f7f846e 0x3e0e21184d49f03 0xe2a7c2c4271691 0x15f445c4f8786b2) (w 0x26a27c4c5810ad6 0x26e4463857f0ada 0x23142c089e09f17 0x191c47f4f8d936e)) (q (w 0x19e46ae4f8f937e 0x32dc2054f918ce6 0x16044564cb78cf2 0x291a7c9c941126a) (w 0x19e46e9c0fd1ba6 0x19e478082a49f2b 0x273c28c89c49e03 0x75c5d94f9793c2))))))) (q (q (q (q (q (q (w 0x624547813e9767 0x159c4bd413f81ae 0x18d464e4a8f8aee 0x28241b74f998cea) (w 0x19d433c82410c62 0x3e761918f009f37 0x18344714f9f8472 0xd7c4044fa18c22)) (q (w 0x109c5d6435f81c2 0x23a447181911f0a 0x2eb633b867511ba 0xc9436cc6d9188d) (w 0x353451980729f47 0x18c46af4fa58b6a 0x3ea650285c29f4f 0x13a42758acb1af1))) (q (q (w 0x15ac2be897a9af3 0x13a401f84ea9f57 0x3ebe51c8f849f5b 0x10f27d2c60f1f49) (w 0x29ac4624fb1806e 0x2d7a7d9c0ed01fa 0x3ebc6234b5f820a 0x3ede2b388b89f6b)) (q (w 0x24d47dcc1051f35 0x38a27ddc8cf1276 0x153c57f4e298482 0x3efe33b86731f7b) (w 0x28f27e0ca0906d5 0x126c4f74a3d9062 0x2ae24d80aa93df 0x2aaa0f9c49b03e5)))) (q (q (q (w 0x126c5714aab8936 0x2bd624d8af495c7 0x2ab25fac49b17e9 0x126c00d4aad8936) (w 0x209624d88248037 0x620a0c49b0281 0x126c00840198936 0x2c7624d8b1c8023)) (q (w 0x3aea74cc49b1d31 0x126c7304ebb8936 0x2ff624d8bfc9cc3 0x2a92796c49b1e59) (w 0x1124521449b8936 0x2a967c889d89487 0x275c1958241196d 0x3f160e08e0a9f87))) (q (q (w 0x1b664dc832b0db1 0x27c450c8f6506d9 0x38b465b86290ef6 0x265c43289791652) (w 0x79436c8d3f0656 0x237236cc6730cf2 0x1b6636c88e91a7e 0x3d964708f911391)) (q (w 0x18c449d4fc7939e 0x29a42024fc98d5e 0x3f2e0f289f50efa 0x3f365fc8c051195) (w 0x3f341e58fc311d1 0x1a444ee4fc39036 0x3f4628f89389f9f 0x24127e9c691126d))))) (q (q (q (q (w 0x27127eac8ff0d22 0x38242024fd79f9e 0x19c5e24e0983ca 0x1a444e94fd98cf2) (w 0x1a444de4fdb937e 0x237a7efc9cb1fbb 0x19ba7f0c8e50d22 0x27d43f1877d0d82)) (q (w 0x245415146c18ebe 0x18dc3c584309fc7 0x13ec35786d508ae 0x2f1c50c879501e2) (w 0x1df411f82311fb2 0x102c65b80670ef6 0xcac4388985137e 0x3f6a7ecc6731f22))) (q (q (w 0x1a3a7f2cfe11f22 0x63429e4fe794de 0x22f434888c29fd3 0x206c1e589d69fd7) (w 0x1e3a40dc2411f9a 0x264470584fb037e 0x2cfc3cc87dd02ce 0x3c043b0832d0636)) (q (w 0x2f1407e881b06d6 0x35e27f6c0670cf2 0x1a444b74fef8ae6 0x3f4c49e4ff192d2) (w 0x89c10f8fe69fa7 0x3f9e1e588c0844f 0x275c7a18bc503ae 0x55433c82411f9a)))) (q (q (q (w 0x3d0c1958f009e87 0x29a42004ff380ce 0x2b3e5678bd49feb 0x26d44ee81050c8e) (w 0x2b3a7fbc6770cf2 0x26bc4e281051f1e 0x19e47ea8ff70d22 0x2eca567c5bd0cee)) (q (w 0xf2c45d4bb38cf2 0x3fde4dc8f8f91fa 0xa8a7fccc4f1201 0x41466582f900ce) (w 0x1aec6de8bf49ff7 0x3f6a7fec0550d7e 0x35744d94fff9bae 0x3fda800c6730cf2))) (q (q (w 0xcac7ca8cb70472 0xc7c780500383ca 0x31b437550058472 0x401e34889ae98db) (w 0x38447fd5009936a 0x1b743be88310806 0x7840e88b3f1446 0x27d42ac85472017)) (q (w 0x40365e287610ebe 0x1b7422c85ed0541 0xdac3b0875f0f32 0xbd41ca45ed8cf2) (w 0xc9471642f59cf6 0x38440e88ffa9cf7 0x267c7fdc40b0806 0x1d7c36e8f9b0656)))))) (q (q (q (q (q (w 0x11cc4fa88310efa 0x1d8459f8ce71446 0x4145ea8547188e 0x24e27cdc6770cf2) (w 0xf0c456500f8a9e 0x184449e50119282 0x1a4c36950138d2a 0x3344202831d037a)) (q (w 0x40560f28e2d0956 0x13d40b38c3d1321 0x271a61ec06709f2 0xf541c650178d22) (w 0x232280cc13704ee 0x209a544ca890796 0x38b40df858f063a 0x1f743be8b5f1c16))) (q (q (w 0x1d844fa8541167e 0x366c1b68bd500c6 0x79408286770cf2 0x407680b89dea037) (w 0x37c64408bd71be2 0x38442a9831d10a9 0x166c7058e2d0956 0x27d43ee877d1062)) (q (w 0x407e25281e50ec2 0x1f742028fc51941 0x20dc41a87830ec6 0x92411b832f063a) (w 0x18c47508e1d1e4e 0x21a44cd897d2043 0x1a440f286731fb6 0x3ef44ec5023894a)))) (q (q (q (w 0x3ef633b86731376 0xcac7ca881b196d 0x58c27c8e0a9037 0xdb43b08b3f0fba) (w 0xf2c68544f98cf2 0x3f47e188a7196e 0x206c46f88e909f2 0x1a5c3088a6303ca)) (q (w 0x101240dc6990a2a 0x1e0c3ee88391f8a 0x20d4197831d046e 0xdac08080f1106e) (w 0x407c27c8f271652 0x210c7d088df0322 0x19e440d8fd911aa 0x298c30881e50ce6))) (q (q (w 0x1a6428a84cd0d2e 0x20e680d88dc9037 0xcac0338f43196d 0x236442188389a17) (w 0x1b643558d0b1073 0x13cc3088a6303ca 0x1a5c0aa881b0a52 0x318a40dc6990b22)) (q (w 0x2f1c11880f1037e 0x25f42f6885b178a 0x3dbc61e88691382 0x3f841958067094a) (w 0x400a2f6c1e50cf2 0x1b643558839186a 0x206c2f684f314f6 0x2794544890a8bdb))))) (q (q (q (q (w 0x37c44dd8fbd1f46 0x79433c89d9094a 0x3f5236cc5ed1b6e 0x2a267f588398796) (w 0xdb41b580fd048e 0x3282685c6791f96 0xdac70582370b12 0x13e480f87dd0202)) (q (w 0x2704197831d106a 0x3c9c43a89891342 0x3f5c31890231c3a 0x14547ed84a51a16) (w 0x79434c86730cf2 0x1b642f68db71036 0x37c61e588fc9a17 0x26cc07e82471f1d))) (q (q (w 0x19e4623836d06d6 0x1b646db8fcb1e87 0x406a36cc5ed1a16 0x3e3e4dc89a710f6) (w 0x21944d990211369 0x3e3c69f899712f2 0x1b640f28673094a 0x36dc685852909e6)) (q (w 0x5542c8881b0bda 0x90478045ed8d32 0x238479989c900ce 0x206e7f988dc8db3) (w 0x206c7c28ff311c5 0x370c7a187611446 0x19dc3088a630db2 0x206e35585ed0d2e)))) (q (q (q (w 0x27444ef8519202d 0x14546e18fde9a17 0x14fc8028ff89f1f 0x23840828bd500ce) (w 0x3ef633b86791362 0x2b3c7f080672009 0x3e3c3558fbd0a32 0x2b3e34c85ed1036)) (q (w 0x3ef64d88f851391 0x14648048fff1fc1 0x3d0c3b08a231f7a 0x206c7c78677159e) (w 0x3f6a567c6990bda 0x3ef428c90091f0a 0x36dc7a187611446 0x19dc40d8f8f159e))) (q (q (w 0x23a240dc5ed0d32 0x3e6c8004acf9fe6 0x298c36c8dc3159e 0x1a5c2f6881b0c22) (w 0x298c36c8dc3175a 0x206c2f686970c22 0x2b3e7e78f968db3 0x2f4c62380672019)) (q (w 0x26c44708f33020a 0x402a7cbc679133a 0x27d42ac854718d2 0xcac5e287610ebe) (w 0x4146238bd500ce 0x3e5c28c90091fc2 0x3e3c33b86791b6e 0x17b440d86d9159e)))))))))) (q (q (q (q (q (w 0x352c7de481b8d32 0x2b3e33b86791362 0x14648048fb51fb5 0x1b647c7881b159e) (w 0x1a6433b86790bda 0x279455288ea8bdb 0x1b6653186970c22 0x23ac4ec8dd71375)) (q (w 0x9047ce890a9037 0x23ac4ec83c100ce 0x28ec49d4aa592ea 0x21543c74acf92da) (w 0x32e47f6859303a6 0x1e64252832d1322 0xbbc02587610fba 0x19c78086dd0542))) (q (q (w 0x28142e384250822 0x90433c836b0ebe 0x189435c853f0cea 0xdac3af8a050b8a) (w 0x1aac33a86790482 0x31a468688d298d3 0x2a962f28aa5159e 0x25041f38e2b1fd9)) (q (w 0x904780831312e6 0x28142e2863100ce 0x19e4120836b0ebe 0x3f341b54c698cea) (w 0x3c9c41b8763077e 0x6444698ec5114e 0x1b645678c6911d2 0x298c55285e50cf2)))) (q (q (q (w 0x1b6634b85ed0c22 0x2a965b28ab51f09 0x36dc4ef89d91376 0x3b92634c67711d6) (w 0x2fa45e5853f039a 0x55433c88eb00ce 0x2d1a686c9bb020a 0x36dc63489d90c6a)) (q (w 0x271c53d8d0d052e 0x17b44ba89df0d22 0xedc7114b478db2 0x15445e588b1039a) (w 0x4145f480670a7e 0x234c7f88a7b12ce 0x1b642f681550cf2 0x19e47b04bcb8d56))) (q (q (w 0x31a41e18fea98d3 0x1a6428a8fe100ce 0x2fa2686cbcb0db2 0x24d445681050aa2) (w 0x2d1c68683c31476 0x3ebc7a14bcb9796 0x3fc44b68a7b12ce 0x36dc36c85ed0cee)) (q (w 0x91c7e04d0d9796 0x3f6c1e08fd50c6a 0x24ea6a5c6750cf2 0x288c51d89351f0a) (w 0x352c53d8f430ec2 0x2d1c5e58db71a1a 0x2fa25a3c6d90cee 0x3f525e5c1050a9e))))) (w 0x31a47f583bf1f3e 0x1b642f68ff100ce 0x1a1b 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14942159955973048942596),(8,14631403653),(12,14631403667),(13,14631403683),(14,1008895386771816544),(25,972865490711134341),(34,89070240825351),(52,9740061028098951421956),(57,8560050449808729768068),(58,92368641532036),(59,92369178402948),(60,92369178460297),(66,263423613822098648064228874757448870350895880211578884),(73,66498483964537087903080581),(78,14942214005766452543494),(85,95668115996806),(94,128451320029296518781566984),(99,1044928033423917201),(109,130869245464505973024653331),(114,117658147291287),(135,1703885825068828578298268649308164),(158,1252017190694215698),(159,3320801259330226839575),(160,64382199801014222205427859),(167,9408812373322172383384),(168,963857191877664914),(169,534854781218009700555769921681),(183,53198971810228306418278551),(199,990912328639144093),(200,1026913082406707240),(218,96725650673923516201844767),(227,982944340424173133789904551940),(228,9371810785588751483035),(238,1585320401322614801),(241,10330613552982870114321),(249,1013405584475758726),(260,1008911880453062808),(263,860289793879400594),(268,94905178111042243768115226),(270,124825391170226766032961571),(274,12483649703),(275,70126147164367078200500387),(310,1026919682631073957),(314,3383639),(319,1324083581899038754),(320,1324114368627269666),(329,70126220951332925597876386),(330,1035923583082487970),(335,15975497387372452298788),(356,65798611401359282513404559324264660998),(358,6085460710890110692861538700902412),(374,1924905699427054138844654218362020541764606029068599607300),(378,1924905698787647186123845082854432114437705965966068940806),(383,102266461061291),(384,66498742336053757865033852),(386,17047609521),(387,14794766178158820032578),(388,5152291646260583634121076054982819),(389,77077839386373590229467290),(400,10920675176161690656776),(408,1582186420220897410657437207363590),(414,105564995944616),(415,797232803100295327),(416,70124781871093701105991844),(417,1139534415213011092),(431,842273197890117764),(432,62870636635070970534658181),(436,973128469002902271657532473380),(450,104465887019143),(462,94905178111042243969409047),(495,76171514163677233965932569),(502,102816619552937),(511,462801633251041998659497548712663824072710),(516,1441240395807178800),(519,89070240825411),(524,887298196832829572),(525,109412279795844),(526,950348591616016516),(527,1022406185653944452),(536,11953940565911115702276),(538,64382863798220936614838405),(540,125358554316997),(541,116561924366468),(542,125358017388676),(543,125358554259588),(546,179227241136199),(547,1753287),(548,1884359),(549,871613155168353265466372448325),(563,10884056434532395089986),(564,923326993851793540),(566,986377388634980484),(567,89070240825423),(569,1531270608053706772),(573,1261083214357930004),(574,128452353245149422426816524),(577,8412688192243149996164),(580,1067470223769706644),(587,14027423888),(588,774708206148550700),(589,869292046204256390),(595,436887648439812113),(597,175928370536465),(599,140203705983159),(606,14647120165776485146642),(613,981902380739747986),(616,2535603288355000432249021820903430),(636,35969122193727824387579924),(648,968389381894627481),(668,124834135071054884078067732),(709,255925562459823666745485889574633388269659750064504836),(710,1576312652513886238),(711,1576312102422495262),(729,14905446649199623692322),(733,126459139874978),(757,16711630906),(758,1121461732519616537),(773,1071983720075542694),(783,124826092412250233525387314),(785,1039906509222196338817910661165),(811,13135468948546837192740),(813,1648378493627318318),(815,16040902830),(816,17047609518),(835,302093036513265115335368261654),(841,218261044904022),(847,136904567357609),(864,1391752477959266352),(866,2028404381750012634529708617285636),(867,49183383155929166574764193563919220742),(868,14499438098204019703812),(869,1825580282690812405835944039596036),(870,14647012050793696116740),(871,14794586003383372529668),(872,2150173130585465956269840052797468),(873,14610172612439680614406),(874,15089733908562725355524),(875,3547451),(876,9187518945648731136025),(877,11400650846886330859556),(878,3481897),(879,3136315825087020564500),(880,3547417),(882,3252489),(884,3219725),(886,3350797),(887,1582216129874555527191914881269764),(888,14462598659850004201478),(889,124824616366432827151122451),(890,14794640053176776130566),(891,128451984121095870547787811),(892,15089787958356128956422),(893,129661795582611912733114394),(894,14647192232167689969698),(895,15385134061506068627506),(896,9187509965941898281093),(897,1724168240415099279843836362399750),(899,3984951637365066612804),(902,3449113),(904,1955580069388444942356),(905,208915598884965),(906,3219739),(907,15237560108916392214578),(909,3350811),(911,3416349),(913,3547421),(914,1947304454500553425822304321011718),(915,119687198065345722786709520),(917,3350817),(918,15532708014095745040434),(919,15938536383717355175986),(920,11419197076555677939049360733958707010131013451780),(921,3252517),(923,3252519),(924,3350823),(927,3449129),(928,2531625),(930,3547433),(931,3219755),(934,3350827),(935,3416365),(937,3481901),(938,3547437),(939,1603350193599430724),(941,2398315446753187594260),(942,4612235504314728464413),(945,3547445),(946,3383611),(947,3416379),(950,1391671665263935524),(952,23576378033472625478598662),(954,3350847),(955,756693807639068712),(961,3547457),(962,14499618272979467206722),(964,3252549),(966,3285319),(967,3763523139640452431888),(970,3449161),(971,3481929),(972,3514697),(974,14352044320389790793794),(975,139648849559684),(976,14610298737421724516418),(977,10920688689159931633669),(978,15053020595190753755202),(979,215512265834582),(980,219910312345686),(982,810694666667368456),(983,3449173),(985,3726683693040166936612),(987,1387155418031357977),(989,2892119),(991,3514711),(993,224308358856790),(994,3481959),(1000,1026909785281298532),(1006,3514721),(1007,729668911339962396),(1009,3481969),(1010,963859390498111574),(1012,1878069771338817572),(1013,3449189),(1014,1715930838434856996),(1017,35667370448773167937355846),(1019,954852191243370580),(1022,810737003167514676),(1023,864780198695960640),(1028,100066430959748),(1029,136350314676356),(1032,37783433399989785114329138),(1033,729666712316706840),(1034,1134996176338190460),(1035,544758000333823975430472908932),(1036,119860996178004),(1037,9371972926718999961625),(1038,990909029164671124),(1039,119697676230353639839383581),(1040,14647012061241271173124),(1041,1148520721598988442),(1042,6899906537418279641241),(1043,12949965645805820968966),(1044,2535571098588731946571302363709446),(1046,4612172460518827106333),(1047,554626153516774707917492453380),(1052,9335088446869609570348),(1056,10920927381589718278152),(1060,1585320401322909725),(1065,35667112162822141646258196),(1066,2150175607069896720337866078683142),(1069,2398315446752919101445),(1070,292183169190877664491053121606),(1071,14631403655),(1072,15532982768304275136537),(1073,202326179184688),(1075,8560320698774942154884),(1097,9187519006129589092484),(1114,1657384041869484077),(1116,119860458913820),(1128,3121495),(1131,3726683694140282404872),(1133,119860459012136),(1147,689133216292995105),(1149,119860459044908),(1162,3023145),(1164,119860459110452),(1176,3984933595476148912153),(1187,12138489076939800231958),(1188,292184378116674760022579347526),(1189,1441205211434917905),(1190,1607835650211070020),(1195,1603350193599184932),(1196,1523770),(1200,1657384041869320233),(1202,119860459208768),(1211,19647000139807061178581012),(1213,16644784332),(1215,1040455772024987687),(1217,130872972296792509442629640),(1219,12752158772),(1222,63140865323836744350787136037151031302),(1224,1477234008789426201),(1226,15385147566806989709348),(1228,1441205211435089945),(1234,815240603533221972),(1236,138553096503420),(1238,196270074110000),(1267,175926223028269),(1268,12986944727088997072925),(1269,1585320400316006429),(1270,2535551293663981873273282519965702),(1271,1013405584475791494),(1272,3416373),(1273,208915598770235),(1274,3449141),(1275,139104060448981),(1276,2150158270771006118228631549427716),(1277,864796144299327633),(1278,3416405),(1279,9408699765738094035100),(1280,1535763211222384672),(1281,169328750534692),(1282,3481957),(1283,2924853),(1284,1391671665264181284),(1285,1582191371073917402547305542893572),(1286,2398292924906760044552),(1287,126459139874981),(1288,1026915284316102803),(1289,3383655),(1290,2941285),(1291,16711852185),(1292,3416445),(1293,3121473),(1294,37783433305407044301864985),(1295,2924865),(1296,169328750534676),(1297,3514709),(1298,3121461),(1299,37783433354950488090910740),(1300,1387164214124494889),(1301,102767254987908162347769876),(1302,1387164214124494893),(1303,1387137825644060713),(1304,1603340847750209572),(1305,8560320698772056490117),(1306,1711436586065502237),(1307,990910679572750483),(1308,2793781),(1309,17114341559),(1310,230913347657850),(1311,2793753),(1312,3578907063622308175897),(1313,126458334470357),(1314,124259512524978),(1315,1441187617638162457),(1316,124259109585043),(1317,104465887043734),(1318,11585253403306211369010),(1319,1121526064956645539),(1320,855784546460967059),(1321,3121521),(1322,88521357598816),(1323,1589821251701588036),(1324,194072191909980),(1325,4612235510914550038560),(1326,136904768659609),(1327,2892097),(1328,4612172457769041264672),(1329,16711999717),(1330,1049464621353025701),(1331,7896030721796641939608),(1332,2089023),(1333,8302007727800892760212),(1334,125908175700131),(1335,8560320693827207323812),(1336,7896030720147173081234),(1337,138554371711148),(1338,2150158270771006118235229424582662),(1339,4612140911130032021512),(1340,12987070831176964505632),(1341,16711868629),(1342,1067481220161093810),(1343,136904701681880),(1344,267425577478455518377904734220),(1345,7859114700806403817619),(1346,954858789118541908),(1347,2629941),(1348,9335088446867058819100),(1349,2531629),(1350,2629933),(1351,139104865755357),(1352,14020088513050138288157),(1353,209463475404832),(1354,1531271707766587412),(1355,1333101226581344292),(1356,990912329042010260),(1357,17114341563),(1358,3416421),(1359,3023205),(1360,1661887642906165284),(1361,454916894382989353),(1362,32644797613784468996661273),(1363,3136239255646212751385),(1364,100616656674966),(1365,824256599149428880),(1366,105015240040582),(1367,855784545857069206),(1368,869295345141883030),(1369,228705666990128),(1370,2924885),(1371,30528992813381748808515604),(1372,140200686051439),(1373,3800484171886946000916),(1374,1607853794636169308),(1375,104465886789779),(1376,1878069770600488980),(1377,208915598639163),(1378,1711436583582261277),(1379,35667296639277774712512550),(1380,8560329682331811217544),(1381,16980222149),(1382,1148518522240098454),(1383,140203034181696),(1384,16979435613),(1385,8560329707622390669481),(1386,176475173322772),(1387,9335097462319832473764),(1388,1062977070912282820),(1389,196266382622740),(1390,8560320667435773747336),(1391,1535756613347213332),(1392,3136315816840481808389),(1393,57430728741759516167766150),(1394,1044931881915932808),(1395,100617260548159),(1396,1711436584656273453),(1397,6899906540167461388438),(1398,1607811458002092057),(1399,1148520721599053974),(1400,2031679),(1401,6494033129601171218568),(1402,1148522920890466438),(1403,1387141124380196884),(1404,1031423832416919700),(1405,1067465273215590563),(1406,208915598639155),(1407,4612235513113439019090),(1408,1117018063993380901),(1409,196266382737444),(1410,3726683693039764258852),(1411,1481734860644696132),(1412,12545173125541533229081),(1413,12618104422856248696854),(1414,837765198806908986),(1415,169882936098924),(1416,1657384043010195473),(1417,1044928033423794309),(1418,1148524020133920928),(1419,1603340847884836900),(1420,7969952822025031721093),(1421,990912329042010308),(1422,69822587350213885338714246),(1423,8560320698775009304709),(1424,124259244089522),(1425,1139531116543770772),(1426,869299193029795985),(1427,9335174021313602289812),(1428,37783433354953237272592409),(1429,14021128846213328445476),(1430,4612235516959917588528),(1431,881488572200419183259267137589),(1432,968374537145335961),(1433,180326417088520),(1434,1387141124380270633),(1435,1603349094557589540),(1436,114861087508179586625798180),(1437,2629913),(1438,453139857702033824449130864660),(1439,3514649),(1440,119859250946199),(1441,8449626716386507464867),(1442,104465886945443),(1443,9335173963031700217881),(1444,12544168821175362166809),(1445,968378385771675801),(1446,16711950489),(1447,1261030437799796756),(1448,10330613552983138574356),(1449,16711868569),(1450,1531279404817883156),(1451,1531279404482338836),(1452,15385039467769938346004),(1453,1603338098971156525),(1454,12544240887016878153757),(1455,84628386424216047893815318),(1456,1603340847750488100),(1457,7969961829224420925593),(1458,1603340847884836949),(1459,1337628469735628836),(1460,1771072098454196133910),(1461,2398261396960320888852),(1462,118209782268051),(1463,19647332203721133792616457),(1464,193520556802080),(1465,2695489),(1466,1337604827618082848),(1467,1031448573240443021),(1468,1040435979809603753),(1469,2398342471100536193044),(1470,1955517018993661739016),(1471,228702781161504),(1472,230903952146464),(1473,12986944727638283100185),(1474,4612172462718655815748),(1475,4612235516962333802564),(1476,13208400238163696214054),(1477,9187509997279993208996),(1478,9372067513856114532461),(1479,963870936913961112),(1480,563009333223882800),(1481,563017030879019056),(1482,16711950551),(1483,4612068869479650795545),(1484,37783433354947741056475161),(1485,2810153),(1486,118211594469399),(1487,12545173129390964776980),(1488,980563363679120083354257047618),(1489,100615380688935),(1490,1531291499445788692),(1491,12544348973407935283220),(1492,255045572327589054522597621764),(1493,18445127752557667787647279751185350660),(1494,623990696393725849826863939609),(1495,3984951637365536497684),(1496,4612172462718655553572),(1497,4390617852657656864776),(1498,69218973125743600217522310),(1499,139652809531549),(1500,139650124775572),(1501,4612235510914080219156),(1502,57430876315714855898464410),(1503,1477234008789229576),(1504,116011228913814),(1505,139102919499930),(1506,1955580069388444925960),(1507,2398292919958219440136),(1508,10920927384338698674184),(1509,4612222000115063627801),(1510,1711436584387567645),(1511,74961665948361059875356820),(1512,626472621544319245612974538900),(1513,563000536660877337),(1514,3394583760614417907732),(1515,16711999657),(1516,208915598630941),(1517,3800452665383399850052),(1518,127007687327907),(1519,12618253054838091432006),(1520,1711436585126076501),(1521,14351864145614343290884),(1522,12618104424505784590406),(1523,17114292407),(1524,535978938896654356),(1525,1040435979809530006),(1526,202317388062768),(1527,12618104419007823659030),(1528,1878069770264944708),(1529,208915598639149),(1530,1148522920622030982),(1531,5756068744873541566485),(1532,1026913077574344741),(1533,4612172462718655569965),(1534,58337423101966889293914246),(1535,7822230225905956069522),(1536,6752228991040648011912),(1537,1531274456680013844),(1538,1026915276597567525),(1539,8707908163811694452905),(1540,1860053724232704050),(1541,10662695505647880470594),(1542,17114316911),(1543,1657464863356223536),(1544,881516070392514679996881862677),(1545,1148524020133838998),(1546,8412471985915394564120),(1547,106115691372688),(1548,972895730301067417),(1549,12751929368),(1550,4612100396326310027293),(1551,4612235508165166907412),(1552,27404360062709763976092039114932252269254893764612),(1553,106115154411564),(1554,8449410519962276364451),(1555,11400637310795862392858),(1556,779215655408902277),(1557,119997251088368065889599494),(1558,14021056788618216644628),(1559,13208400242012121243686),(1560,17114259615),(1561,1441187619047579689),(1562,436895897461530649),(1563,68725584339012),(1564,2150098839976533167854894152990724),(1565,262472608100405034160608231430),(1566,35969122229775313708253209),(1567,1441187619047546912),(1568,176476985524232),(1569,1603336998385721380),(1570,175926223028265),(1571,1387155418031472665),(1572,1445684620799877161),(1573,2398355981899552628777),(1574,35666780080896418228256788),(1575,139103590645933),(1576,2695465),(1577,1391638675888308249),(1578,1139509673381494812),(1579,1531274456545263635),(1580,1121520017039089824),(1581,90673421170501635002310673),(1582,12752093228),(1583,12751962140),(1584,1333091880732491801),(1585,212945635287622766310694371332),(1586,13135613059885548470292),(1587,13208400238163696074790),(1588,4390761967845732720648),(1589,1144041864204951750),(1590,1211524377943007266),(1591,123709823385681),(1592,1531276106215890964),(1593,202326180470832),(1594,49849214274198931265674694322282496021),(1595,1148544360092328098),(1596,7822153659764220010642),(1597,1121526065091354788),(1598,123314344747336099095494722),(1599,1603336999258464292),(1600,10330604558978157584404),(1601,1035932928931324066),(1602,17614238568164229386743450646725435398),(1603,208915598680155),(1604,3984933615818724737053),(1605,69519986951421555606069398),(1606,2810137),(1607,1008892082800304153),(1608,2089071),(1609,233663334547504),(1610,963857191877664917),(1611,7896030720147173081237),(1612,12102077543226641268744),(1613,732945134816641655683791659016),(1614,13134568224772871004201),(1615,10920711208807604494361),(1616,419240837358325359305714266051415610802180),(1617,153933305774087),(1618,1391638675888308232),(1619,13135221312139983339556),(1620,3136185209702173712409),(1621,1391667815899308068),(1622,2398342471100536168473),(1623,1531277205727518740),(1624,17113669695),(1625,1441187618846269481),(1626,14610312254268725903426),(1627,4390617852658932023328),(1628,195720251220004),(1629,3023157),(1630,16644579511),(1631,2031809),(1632,1387155418434150425),(1633,139104865329180),(1634,1441187618846138393),(1635,567611759686263561220191520715571594469382),(1636,1878047778421514265),(1637,3791507817615253956627998588333557120564887568),(1638,100617461162007),(1639,2515281263158786803703400460992540),(1640,193520556695584),(1641,801729803912790148),(1642,139100367978524),(1643,24696709168),(1644,1139516270988230684),(1645,139100368142364),(1646,153933775577095),(1647,18444864046566870888793636277804122116),(1648,1333091880732508165),(1649,3791295481418417005295087090829540971006623764),(1650,1441205211435089949),(1651,10330469437794794242065),(1652,1603340847750127651),(1653,2150158270771006118239079124484100),(1654,1603350193733673045),(1655,105564659392553),(1656,100617259638807),(1657,1441292072853545001),(1658,140201961201748),(1659,3791275063645512537353416850561782706618810372),(1660,1148524020133937302),(1661,119997251088368065554096134),(1662,1148524020133937318),(1663,453140763732585997735090208860),(1664,732949363068038787095003938824),(1665,1333091880732483592),(1666,1062975419295498403),(1667,980472087565787576298069237766),(1668,124259512541362),(1669,9372067512210068267104),(1670,75263528013455899341692953),(1671,564532698138107373520033136656),(1672,3121481),(1673,193520556802127),(1674,1711436586065559629),(1675,1711436586065502285),(1676,1008905828776116252),(1677,1441187618107891729),(1678,1441187617638129681),(1679,973040820109872077192202076164),(1680,12961311729172319095035640455412973574),(1681,15385039467768126275589),(1682,136904701575337),(1683,386269332112014665571836854288),(1684,2048768509300306193827614299308036),(1685,1657385142790258733),(1686,100067706298500),(1687,886468435639804847612737404950),(1688,37782510914149167776735257),(1689,229256563884091),(1690,1333126515751460900),(1691,1657381293090267177),(1692,1531270607113715731),(1693,309521886043776919736875819033),(1694,1715922041267961924),(1695,563003285439946777),(1696,124259512262803),(1697,100617461989524),(1698,6715430083433273114652),(1699,1008912425845882908),(1700,563017030140534825),(1702,8523427179288354660498),(1703,10330559522982555000857),(1704,37783433354955438108090436),(1705,6004286544417928443361621740560392),(1706,136904768757975),(1707,13134644785966536302633),(1708,169882935853115),(1709,4612235516959112183844),(1710,4612235513110821486633),(1711,563017031013466192),(1712,196271215165548),(1713,15238159087667168165958),(1714,869296994811068444),(1715,463926292795531284),(1716,4612172457770047873065),(1717,4612235508165301149716),(1718,209464347951152),(1719,1764762774112797123438590556241924),(1720,887309743919513732),(1721,262469585527588075253608267780),(1722,100617462005910),(1723,1013430327178862752),(1724,9335079442972849905874),(1725,136903627808966),(1726,563009333559164957),(1727,11363649242107861958661),(1728,238047824478228),(1729,123709823844385),(1730,128108406833255),(1731,102761830983060319459549189),(1732,102766996638913338410704916),(1733,37783285731458304661184582),(1734,3984951634066866995220),(1735,140200484659367),(1736,25692072022796068251238425),(1737,176480005865580),(1738,3023169),(1739,3984933604823407132697),(1740,1711436585126076507),(1741,29319587364910404303265800),(1742,972861642083934217),(1743,37782510914158513222991892),(1744,1441205211435089951),(1745,138550948839547),(1746,119860459159610),(1747,990910679572963476),(1748,1040457421292904614),(1749,15237542086271545425958),(1750,202864257794080),(1751,8117540287062857719961),(1752,1333101226581327897),(1753,14020912673430744506413),(1754,1891547581784653856),(1755,16711983273),(1756,2941271),(1757,10367601642015057035286),(1758,16040902801),(1759,292182262238213470250569220116),(1760,176478999117872),(1761,16711950549),(1762,118780098020886115820675078),(1763,7971680246349215079729945590693894),(1764,1878047777414856729),(1765,1603338098971418660),(1766,11400637341584805478450),(1767,1535745066797285396),(1768,2089190),(1769,2398315447853034741785),(1770,229256563998828),(1771,454910295165706265),(1772,136904768757973),(1773,1121523316178034903),(1774,17114644673),(1775,3800484171886610382868),(1776,29319587364910404303454237),(1777,140203169145015),(1778,17114644663),(1779,194068164771872),(1780,202317522280496),(1781,33550569470140122663092230),(1782,35667370426252419813392432),(1783,13208400242012121219159),(1784,1139527264494059564),(1785,13134568225872584024105),(1786,10330613559581013680153),(1787,15237542090120171896902),(1788,23576378033470976211156998),(1789,9335038908376978964628),(1790,15237506057473788264470),(1791,195719848542285),(1792,990910679707459780),(1793,2941257),(1794,35667370426252419813392452),(1795,12618104422856248696902),(1796,3579091732649453535257),(1797,193520556818464),(1798,208915598696540),(1799,118781573940590636859768898),(1800,25502392427),(1801,102768066640170199655653405),(1802,1765463836863447070),(1803,1477237308465479688),(1804,1252017190694215701),(1805,3800470679781774852143),(1806,563017030409257008),(1807,262472306053458110236139733022),(1808,139104060399829),(1810,8052879214241725106761782192553988),(1811,10920927384338698674214),(1812,13134644785966536368169),(1814,1441205211434975257),(1815,208915598762029),(1816,77073374895958648399904816),(1817,1121517267924459668),(1818,3434420939639401343435736071774076892465905668),(1819,1044928033289469991),(1820,136904768676053),(1821,11953940565911115702281),(1822,104465886920851),(1823,13134568224770857803817),(1824,982954919004746136508650536964),(1825,13135468944696331903012),(1826,1387137825643929619),(1827,1531279404348096532),(1828,13208400238163494576175),(1829,252563343764976175208785379334),(1830,980554900165229981190756499462),(1831,7969817686545936883848),(1832,175926222782481),(1833,175926222757905),(1834,139103322153069),(1835,968391031162069145),(1836,855784545655709849),(1837,1603340847750471748),(1838,107606942218116409841975316),(1839,208915598762085),(1840,8043699249427864813717),(1841,8338788606713825362083),(1842,1139547061073256666),(1843,262473817026211139639362863110),(1844,4612235510914549547037),(1845,954846687443263509),(1846,896316943174353028),(1847,12544348967910376710164),(1848,1391681010508931092),(1849,65288193085858804929790084),(1850,127005875265686),(1851,1261037034869563397),(1852,10330613566178083414036),(1853,1441205211434950681),(1854,1603350193733672996),(1855,140204645556348),(1856,106115154280476),(1857,544758907139085341769740632196),(1858,1026926279700283441),(1859,1035933478955040817),(1860,954868685662224433),(1861,963875884916981809),(1862,14056905428458348773412),(1863,1657456061760274480),(1864,1144013822497169554),(1865,14020646991842813911148),(1866,1040432131183288470),(1867,1148541062563496000),(1868,8560320691625230835845),(1869,8560081978854747472005),(1870,1044930232648343685),(1871,1044931881915957381),(1872,563017030543646756),(1873,1477256001236951120),(1874,37782732347147741695361046),(1875,4538362960727622598678),(1876,59651641914137059370634910753285062722),(1877,1148518522240229545),(1878,4612172460518826811417),(1879,99516809453715),(1880,12282380423),(1881,7785341243557791547526),(1882,7859263334438789087366),(1883,12581827941052992733254),(1884,77073374918479396524007511),(1885,140200014643334),(1886,1013430326775750810),(1887,11363649242107862163476),(1888,140204444147770),(1889,1148554806459080827),(1890,563009333559009305),(1891,12752183431),(1892,140203169136814),(1893,3800484190580992352281),(1894,17114644654),(1895,2924887),(1896,188574633771116),(1897,4612235513113439019053),(1898,100617260679327),(1899,65287639426802823352459300),(1900,980563363679120080605477978178),(1901,13023932792477858709526),(1902,1585320401322909713),(1903,118210789040275),(1904,968382783818195111),(1905,1135032457738616877),(1907,1116987272366301221),(1908,9150544416351546679442),(1909,9150553443343755657348),(1910,1040457421293019305),(1911,1116993324915638404),(1912,136353602519124),(1913,8560050448708412669991),(1914,1603336999258202117),(1915,180326417088580),(1916,15237542086271746752550),(1917,815249400431583365),(1918,13208620922791908909126),(1919,3394592769462940090388),(1920,4390563806714154745864),(1921,8032626513990533241755717719015430),(1922,3579060210200035606557),(1923,9297974259800998035580),(1924,1013430876867133593),(1925,119988322805682997972582406),(1926,4612235505416387403796),(1927,170158797699037393845380075860786378047494),(1928,208915598680141),(1929,1711436584656314445),(1930,212949262507803467967247810566),(1931,93546062451159088094922321490890741448934485527674884),(1932,11363649245406598373396),(1933,8449599694786998206597),(1934,12544200348022960726041),(1935,983017480915911201266231123974),(1936,1878069770264682516),(1937,76473007690308537896304796),(1938,1477234008789426193),(1940,136903761911961),(1941,2398315446753187569689),(1942,1067479020399337635),(1943,176478864810032),(1944,136904634564776),(1945,1008898681950707761),(1946,810740296265924657),(1947,202864257908784),(1948,138555109965933),(1949,1040435979809603747),(1950,1391681011582804004),(1951,1950085029682266120),(1952,15385071001764564074516),(1953,93096623189765014744899609),(1954,10330460425648139870228),(1955,136904768659655),(1956,1135012122008674428),(1957,463926290513543213),(1958,3984960646211776692265),(1959,196266785415204),(1960,90673421260580225223573545),(1961,2150185509078721655928410628833286),(1962,104465887019031),(1963,84631817960028649396895769),(1964,1012664271464551554390421651462),(1965,11806353092075116109849),(1966,1387137825308483604),(1967,824256599484997779),(1969,170161455769596328516097280782108167839750),(1970,68917036616052349699096629),(1971,6087718304690961907720),(1972,100617461989397),(1973,959382729979379844),(1974,436900845263912992),(1975,436900845263855641),(1976,208915598884909),(1977,208915598516253),(1978,69823804835322751310135459),(1979,208915598639181),(1980,3434420939639644749683349256953638294986473476),(1981,20771398447066532342024390612902699014),(1982,12618104427804520800338),(1983,3434452247611263752108058764759410025710010372),(1984,1477237309136625732),(1985,1531274456545771597),(1986,12544240880419607060505),(1987,102816619479190),(1988,139103053717532),(1989,1135028610454421532),(1990,1117014211944939548),(1992,563015381141594153),(1993,995395581529194524),(1994,4390617852658462203929),(1996,1603346895064113193),(2000,1121524415822856232),(2001,25692071982258723265708057),(2002,8523427179288354554002),(2003,563017031013408848),(2004,1914089222039158852),(2005,139104865722581),(2006,990910679573217413),(2007,11400542747849614860313),(2008,125358017388681),(2009,614086269532854761256476942357),(2010,3726625153941189836825),(2011,9335065932722917834780),(2012,37783322642956999748558873),(2013,564564737697944496995398230041),(2015,563015381141954645),(2016,3984951637363254509604),(2019,76170739359917933056491573),(2020,1711493214941192314),(2021,1391752479100117017),(2022,1026915284315185189),(2024,1121515618522546272),(2025,126458199982199),(2026,1035945573583085612),(2027,1135033564296872055),(2029,1035953272983052388),(2030,1008923972261961824),(2031,1035951073959796832),(2032,1035945573314650152),(2033,1661854653530554376),(2034,69521647307001476724744245),(2035,1139536061660954652),(2036,990912328638898323),(2037,1035945572509343772),(2039,9335079445721628975314),(2040,1035945574925262912),(2042,1441292072853569568),(2043,954831296360972316),(2045,19084473708990556293768406954273581072046268248467488773447696),(2046,140203169210551),(2050,4390617852658730737672),(2051,963886876476629076),(2052,1035945576267440212),(2055,1008906380478488661),(2056,106115086909468),(2057,1121515066686251110),(2058,58492522480270027479679547846105948166),(2059,139652338999399),(2060,100609542119447),(2062,139653413519479),(2063,765084726789288166804848582662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12943188ab91abd 0x34347f08db71fb6 0x3fc47eb901d1fa6 0x1b645a385ed0ce6) (w 0x27945e589ba8db3 0x25cc5e589669573 0x25045e589349a1b 0x29ec55c8d0d1476)) (q (w 0x1b665a385ed0db2 0x206e4e88dc31035 0x2ae67e88dc31d2d 0x259c7cc83c111f9) (w 0x288c5028f8511ba 0x2ae47a187610ebe 0x17b434c8677159e 0x1a5c3088a631036))) (q (q (w 0x370c7e34ab98db2 0x1b6434b861114c6 0x259c7dc896c959f 0x3eec4a04b4792e6) (w 0x275c6eb89b89797 0x2d1c51d8bca9a1b 0x17b455c8acf175a 0x1a5c3088a631036)) (q (w 0x28ec7e9481b8db2 0x342c2f68ff11573 0x2b3e34c86d91036 0x25ac5a3ca3b1271) (w 0x206c6858acf172a 0x17b634c85ed0db2 0x274236cc6730e25 0x27944ec89bb1f7e)))) (q (q (q (w 0x2b3e6de80aa9037 0x278a5d6cfe51fad 0x13044bd4bcb8bda 0x270c61e8f6e9a17) (w 0x38b261ec5ed03ca 0x19c19584a51882 0x3e3427784211883 0x12fc5e28c6901da)) (q (w 0x1aac2668679187a 0x27342f6806703ca 0x17b447385ed12e2 0x352e11685e0987b) (w 0x32dc2108dbd8c4a 0x19cc1958c411652 0x3bba711c5b503ca 0x3fa420f4e2b86b6))) (q (q (w 0x3ac4347897b0b6e 0x13bc21b84331c56 0x15b42bf897a9d2f 0x1a4449f8ef11d2e) (w 0x23142668e2313b6 0x7945e280ed18d2 0x17b44b880670cf2 0x9dc1c6893e98d3)) (q (w 0x59c15083d5026e 0x1dec385873d080a 0x31a44ea8b01198e 0x27344f081e500ce) (w 0x268c4c5887712e2 0x30f42f683650ce6 0x31a61ac868e987b 0x239a663c13702cd))))) (q (q (q (q (w 0x25ea61ec5ed187a 0x366a2b7c5830ade 0x27344db867900ce 0x30f42f688e712e2) (w 0x28bc61389588b07 0x241c1ea817f0742 0x399432386bf1786 0x309e339867913ee)) (q (w 0x308461ec3b712b1 0x1004015819d118a 0x241c1ea823905ba 0x191c195852f0d7e) (w 0x2d2423986251cca 0x2fa429f86b919ce 0x4144c589a30cee 0x1d4c3b08a23167e))) (q (q (w 0x311c4fa877d0ebe 0x19e42f68c27136e 0x2f2c2f6897111ce 0x18945044d9b8b06) (w 0x19d433c89f706d6 0x14fc33a8ca69413 0x19dc3b08a231e3a 0x4141b7875f140a)) (q (w 0x19e44ea8a09136e 0x160c1b28d9b1602 0x337a653c5ed11ce 0xdb433481b501e2) (w 0x1e0c3b187e312b2 0x14bc260818f0eca 0x20dc41984a10952 0x1abc5c9897b1056)))) (q (q (q (w 0x19cc33c86250c92 0x15d42f688771316 0x13ec17c878e831f 0x59422b82a3188a) (w 0x2cfc3cc86dd0efa 0x1d7c4fa81e103a2 0x19e41b68bc50ec2 0x3eca27dc0670656)) (q (w 0x26dc4e18ef10a26 0x388e1478a709b37 0x1a3c75884c3083a 0x366c279893f1c56) (w 0x1784210843709f6 0x8b40aa85e50b6a 0x26dc19580671e02 0x144c28444fb8bda))) (q (q (w 0x112434889c31de2 0x63c27d89b713b6 0x3c04483823f0462 0x3e544628067200a) (w 0x160c2f689b70656 0x25c465389e111ce 0xcac7fd418f8bda 0x1b745f485470ab2)) (q (w 0x27d4418877d0ebe 0x288c0828b3f19ce 0x63c33c8c470ec2 0x329c4f088e71346) (w 0x27520c7c5ed12e2 0x2784473818f1f22 0x31120c7c5ed194e 0x4c227dc6bf07aa)))))) (q (q (q (q (q (w 0x3eb42cf80dd0356 0x144c2b983430a16 0x3cf41b54343897e 0x2bbe1ac8aee8b07) (w 0x178e21986490bc5 0x1544653c3c31189 0x367c4f04ce797d2 0x19d47144ce799ce)) (q (w 0x38a632286b89b3f 0x6c20c4e978afa 0x10dc219885f0032 0x3bbe20c85de9dcb) (w 0x64008801b0039 0x3c9e2ad8bd49e3b 0x3d0e35f83e7127d 0x3d0a714c5771c51))) (q (q (w 0x63c7a1cbcb0bda 0x39b61ae8e6c831f 0x32da7b0c4c70d1d 0x241a7c7c247064a) (w 0x23147c78f958796 0x13e46d480fd13aa 0x270c49f828b088e 0x25c44f081e5031e)) (q (w 0x1a3a7cbc5ed139a 0x16d458f8f9b9c56 0x3f46614f9d8c1e 0x58a7cfc5ed13c2) (w 0x2cfc3ee877d202a 0x3e7c1b6876113ea 0x21dc33c8f8f120e 0x27542f689cd03ca)))) (q (q (q (w 0x17942f6818f1f3a 0x3e5c49f84bf09e6 0x27827cbc5ed12e2 0x2e740b14fb39f56) (w 0x19e41b68761167e 0x16dc76f8418973b 0x21e421b8d710d1e 0x3e3c7cf89069f73)) (q (w 0x23145e88fb913aa 0x11245ce80ed01fa 0x24fc4e681e502aa 0x276c34889c31de2) (w 0x3e5c2f684cd13c2 0x382a5e8c5ed12e2 0x20d436987dd0b12 0x1b64366831d065e))) (q (q (w 0xdac4ea82371c3a 0x407c6d4810101e2 0x19e422384a509f2 0x21dc4c589a30ce6) (w 0x276c49f828b03ca 0x63c2f689c30d22 0x3e3e7e5836c89f3 0x12fc7ce4f978cf2)) (q (w 0x3ce411b85829f3b 0x3c436a8f9d13aa 0x19e43e18f970202 0x13cc35588771316) (w 0x17b40c784f90bca 0x25c44e68bd1127e 0x2e723e1cbcb0bda 0x625cec4bf0892))))) (q (q (q (q (w 0x2dc27cbc57f0ada 0x2f3a7cfc67314b2 0x2f3e25f81551f72 0x3a8411b8bab1abd) (w 0x150c5e789d51e72 0x12947cf853f0aa6 0x3b408080f10892 0x262c4d18673173a)) (q (w 0x13e435581e510ee 0x24fc4b889cd17a2 0x13e62f687c313b6 0x3e2a3e1c2870155) (w 0x36a25cec4cd1f12 0xe3a5d5c28b1cda 0x3c725e7c3ef06b2 0x281c2e44bd18afa))) (q (q (w 0x2c7c5d5868e940f 0x12ba7c5c60f0b6a 0x3d0c27c4fb98ca6 0x181c74f8e6c89f3) (w 0x276a7ddc68b0516 0x241a7dec9c30d22 0x2d242108ad31f46 0x79462387611446)) (q (w 0x183c2f686770cf2 0x339c4b84ad3831e 0x41433b867915a6 0x19e47da4ad38bda) (w 0x17b456989d50cee 0x17b44e684f9136e 0x14b45e0850c95a7 0x4dc7de81550892)))) (q (q (q (w 0x311c3b08b3f16be 0x26dc33c8ad3127e 0x14362f689cd09f2 0x25641cb81bb027d) (w 0x2d7c28683d507de 0x15442a08765167e 0x311c5f487590ec2 0x4144e686730cf2)) (q (w 0x13cc5e584f9136e 0x17b4569893f1f7a 0x4fc51d8970827f 0x4fe5e585ed127e) (w 0x232227ccf7f06d5 0x464774450d876e 0x193c24085a08a5b 0xada569c3cb13de))) (q (q (w 0x2ecc17182e700ae 0x36a456988c513fe 0x27dc35f83f5088e 0x63c14583650ae6) (w 0xb8e2f68879027e 0x3e14569cda913a9 0x2ece2f68677088e 0x26dc62387611446)) (q (w 0x63c145867905c6 0xb8e2f689711796 0x14d416481810ac1 0x288c1ca839708e6) (w 0x1d643b08be90eca 0x4146238959015a 0xf541f78bf50f8e 0xd0c35f8693136e))))))) (q (q (q (q (q (q (w 0x21dc43c82e309e6 0x19cc33c89a31316 0x17b40aa83650cee 0x2f2c35585e50b22) (w 0x2eac7b042c9827e 0x16d42ef82631a9a 0x2752171c28b0c1e 0x130c53846938db2)) (q (w 0x23142ba84ef103a 0x170c07680fd0842 0x20c43b187eb06da 0x19e479c86d9106e) (w 0x275409f81550cea 0xa2c4f084471b52 0x1a4a36cc5ed031e 0xdb44fa88311f3a))) (q (q (w 0x63c2f686791b36 0x1b6427984cd027e 0x63a09fc5ed13c2 0x311c3b08a231766) (w 0x108417146938cf2 0x1a4c7c28b4913aa 0x63c14585ed0cee 0x19e462387611446)) (q (w 0xb242f6813f136e 0x278a09fc5ed127e 0x17b409f893f1bca 0x18d4383413f9e86) (w 0x2c120c7c4a5084e 0x275c164c241084e 0xb8e33a86791372 0x26ea2f6c13f1149)))) (q (q (q (w 0x19e447589d90592 0x40745318a170cea 0xb2634c85ed0a3a 0x2312349cb532039) (w 0x14fc2ab84eb0242 0x1f1e33a8c7e8db3 0x4072164c2c913c5 0x18442244bab97ae)) (q (w 0x51c287869d1767 0x2eac2f68bc18a3a 0x2ab401e82b68bdb 0x2eae037803302f2) (w 0x5d25e5c60f1465 0xe2c7dd8b13155a 0x31fe037828b071a 0xb2616485ed13c5))) (q (q (w 0x250a2f6c1df196d 0x1df427d42c98592 0x13ee33c836b13ea 0x22144518f911139) (w 0xcac6f44ce7827e 0x3ba66b686ae9b37 0x337a171c2e311d1 0x366c2c982310b0a)) (q (w 0x1d8c3f187dd06d6 0x20cc41a81d503ce 0x3e7c08680f9106e 0x153c5dd86370d62) (w 0x21c44c289b31726 0x19e47c8832b137e 0x23727a1c4a50ce6 0xb8c7a188e31f7e))))) (q (q (q (q (w 0xbb2171c2e31eca 0x1ac0be42ed83aa 0xcac25286c080d7 0x30547a1c36b0d83) (w 0x4fc33c88851136 0x26cc7828fe69ec3 0x3d0c1208fcd137e 0x19e45824f438cf2)) (q (w 0xf2c7e64b058cea 0x19e478288a7160a 0x238c46e842711c6 0x2c127a1cf4311be) (w 0x26c41208f65884e 0x285c7a188e11392 0x1a5c30682c91ec2 0xbf40db8f0e9e87))) (q (q (w 0x3114255840b0d62 0x1df44188f0f9b36 0x19cc3af89f50fc6 0x7347b64f7f8656) (w 0x116c27a805702fa 0x20d27b6c4a508a6 0x2e842c280d30df6 0x1e2429f879d17c6)) (q (w 0x108421884f10f0e 0x3b426686770ce6 0x28644038f0e8df7 0x1e6c3c987950f06) (w 0xb8a37dc6fb1eda 0x18347a18ce7142e 0x3d944b342e38d2e 0x90409f888f142e)))) (q (q (q (w 0x183417188d312da 0x3e468f42e38d2e 0x19e41b6836b005a 0x18345a98f609a3f) (w 0x3c3e17182c90d2e 0x3c3c7a1cb53111d 0x227a171c13f05c6 0x20e2787c8990d22)) (q (w 0x37847f586c1145e 0x285c80486790656 0x20e609f8f0f1fc2 0x3d866cd8cb11889) (w 0x3b927b6c6c11fbd 0x3e7627584f10982 0x36741514fb58a7e 0x1f8c6cd85e90816))) (q (q (w 0x20dc41987830e8a 0xcac4e08fb50d62 0x268437d4fb58ce6 0x18a434888751312) (w 0x19cc1958b930c6e 0x8c47da80ed094a 0xdb41b580ed047e 0x3c3c2de86791eda)) (q (w 0x1e3a37dcfdf027e 0xa8c22c85e909ea 0x366c2c9805705fa 0x1f8c3ee817d188a) (w 0x79c3c187450f2a 0x20cc41a81cd03aa 0x3e7c07688371062 0x40242a78c1f0d62)))))) (q (q (q (q (q (w 0xcac33b86730df6 0x3f7c09f8f0f094a 0x1e0c3f18f6089eb 0x153c35888371066) (w 0x13d429190090df7 0x3f7c09f8f0f0ce6 0x3f7c41c8fd7175a 0x13b227acfe11fe2)) (q (w 0x39ac25f8e211dca 0x221c32383cb1106 0x1b041b68a2f01da 0x221a3c7c13f0cf2) (w 0x28bc41cc8830796 0x19e419586c11bc2 0x1e3c28a8897027e 0x2d4c09f88851136))) (q (q (w 0x17b441c478f89ea 0x3d3409f832b0c6a 0x227c3c7889d182a 0x19e45a988851136) (w 0x1bc23c7c4f5027e 0x7540f387e31a6e 0x347c3588f9f1066 0x3dfc6bd88970a9e)) (q (w 0x12945c986370c52 0x224444a86730892 0x4fc44f832b1076 0x4fc442889b1146) (w 0x13d45a9878f09ea 0x4fc17184f51e86 0x395444b42e38592 0x1d7c50287c70b8a)))) (q (q (q (w 0x4fc33a867906d6 0x4fc531889d182a 0x298c67344f5969a 0x13d61718b4d09ea) (w 0x4fc27a8b4d1e1d 0xb8e1718b9505c6 0x22613180890085 0x2b8a27ac28315b9)) (q (w 0x170a3c7ceb117ea 0x288c50284d515a2 0x19dc33a87610ebe 0x91c0858a88913f) (w 0x227c33c8b0506da 0x40247df8fd7084e 0x3f7c6db8a171fb6 0x2d3409f8bd71e1e))) (q (q (w 0x2a2609f8bd71e1e 0xdb41238e6b1071 0x3efc451889f160a 0x225c5ca84271136) (w 0x36dc09f8679113a 0x2a245e08a8914f6 0x302c0f4483985c6 0x1ac403281b70a8e)) (q (w 0x31142058d171c22 0x1b743be88310546 0x1d7409f875f13ea 0x227e19586730cf2) (w 0x1d7c5028f991f29 0x2c044ea867906d6 0xcac2f688c506ca 0x366a2f6c3651602))))) (q (q (q (q (w 0x1b743f1829d12fe 0xcac33c836b0ebe 0x38ac685868e92ff 0x10ce2da84370866) (w 0x29d43948bd903d1 0xbe40db86370dea 0xa7462286af1c22 0x19436e877d1062)) (q (w 0x3c0465b875f13ea 0x4fc339867906d6 0x159458d47298656 0x2a262f0864912f6) (w 0xbe42a384670501 0x311470886b11a2e 0x27d444f877d1062 0x345c3d044678ce6))) (q (q (w 0xa8a44fc6731c22 0x6d414086f10166 0x1cd433986791966 0x102c3a2882b0eca) (w 0x256256ec8370f06 0x227c56e8b058766 0x241a44fc32b186e 0x10cc11682391512)) (q (w 0x262c4d185210e52 0x16d409f88a110ee 0x1782394c9cd1f7a 0x28bc11689070c8e) (w 0x111c21986c112fe 0x2a267de85b50cf2 0x12944bf8dbd1725 0x278422384330656)))) (q (q (q (w 0x3ef42da86731512 0x13ec11c8f948867 0x270c33c8f05118a 0x13ec37d89e089f7) (w 0x10ce3398433136e 0x2734613872913c1 0x3a3a27dc8e70866 0x1aec31286fb893a)) (q (w 0x25ec2b386b90b42 0x1ca6714875f0fc6 0x2884483810b1985 0x25640f98729166a) (w 0xcac35f83ef07ea 0x273409f88a110f2 0x2cc78047298866 0x151c3d2872b03d2))) (q (q (w 0x1ac468b8e11036e 0x27d43be8831188a 0x262c4d1836b196e 0x19e43ae832b027e) (w 0x2f9c4ac41e98ce6 0x134c3588add0e57 0x347c07c86cd113e 0x8c4483846706da)) (q (w 0x23140f48239047e 0x19cc33c832b0eba 0x179443b898b1346 0x13ec4db872913c2) (w 0x7a67de88e70866 0x26da219c8e70bda 0x10cc4e68a091eca 0x239c0f48b0113aa)))))))) (q (q (q (q (q (q (q (w 0x3e444f0443386ca 0xb240f489d50866 0x7a641c897111ce 0x26dc77884371f35) (w 0x3bc428b86d88867 0x119e279854f136e 0x1a3c27681251c55 0x26dc77884330a2e)) (q (w 0x1b0468f443389e6 0x21dc4c585b50866 0x228427985e50f4e 0x3c22219c5ed027e) (w 0x13140f9897b0aee 0x146c35f850b07ea 0x51c43c8433139a 0x142a219c13f1142))) (q (q (w 0x347c4db8ef10a2e 0x119c35888370ec6 0x51c43b898b0ce6 0x17943d3813f1142) (w 0x12b42d144d389e6 0xfd45fa81f312f6 0x146c28584c50d7e 0x10cc4f084d3139a)) (q (w 0x239c4b888790592 0x20e445081e9028e 0x17a46cd41f3827e 0x1d7c36e87e3152e) (w 0x395a219c67906d6 0x42c5f444d38892 0xf2c35c88c50a7e 0x10cc11c89070c8e)))) (q (q (q (w 0x4fc45084d3136e 0x2c0421944fb93b6 0x10ce4ed836509f6 0x146c27dc4490a1d) (w 0x51c4738433139a 0x1ac2219c13f1142 0xdac4fa883108ce 0x4fc45086730cf2)) (q (w 0x1bc41948f028bd3 0x19cc33c8cb3036a 0x3e44628f0b160a 0x134c4db875d1a3e) (w 0x1d943c1876306da 0x241c358882b106e 0x19e42f4823908ce 0x21dc4c589a30ce6))) (q (q (w 0x278409f88a111ce 0x3ff428744338866 0x10cc4e681470a36 0x228416481e903e6) (w 0x7a641c8971027e 0x202a0f9c5811b5d 0xadc48385b904b6 0x194c18983250c16)) (q (w 0x1fac40386670ce2 0x10ce7de86750b8a 0x30a419c8af31015 0x134e32e860a88cf) (w 0xa2c3c780ab0d16 0x275431a84328a1f 0x3ef422384a51b52 0x11d401586ee8867))))) (q (q (q (q (w 0xb742e483d707b2 0x1d943a98a05072e 0x19cc33c87590ebe 0x10b461045e98cea) (w 0x1dac3f587530b92 0x282a2f6c6750ed2 0xe6c1eb83d9058a 0x43407c85ed072e)) (q (w 0x2d0429785e906e2 0x6cc0bf83b712b2 0x19cc33c819b0ade 0x17a643b898b1346) (w 0xe2c1c68bab1c55 0x2b2c0f945ed90f2 0x13041c3897b13fe 0x1b067d58d790d1a))) (q (q (w 0x30a4219c433120d 0x38ac1ae8bf500de 0xa2c43c838b071a 0x119c21946d99f7a) (w 0x183c12389d48867 0x1c423380c7120e 0x21e40a281430a1e 0x2752063c22d0516)) (q (w 0x2fd45e58c291dce 0xe2c1c6868b1c56 0x31e1458879018e 0x1ca62108e8d0d5d) (w 0x50c28780710865 0xa2c43c86d9028a 0x4fc4508fbd018e 0x3b431a8bae8867)))) (q (q (q (w 0x26dc0ba890713aa 0x1c410084671796 0x1a2c715835d0a42 0x30c41c585ed0a1e) (w 0xa2c4e188790cea 0x310c4db46d99f7a 0x111c6d489d50d82 0x3b41b8875f140a)) (q (w 0x31c1b2867902fa 0x50c23389070402 0x51428780710516 0x4fc4508fbd0db2) (w 0x17a446246c190f2 0x2ebc540810b00f6 0x36a44ea8635084e 0x14840b689b7088e))) (q (q (w 0x119c48383250d82 0x143c05680710402 0x19d436c81450286 0x31c14589c310f2) (w 0x273409f88a11f7a 0x310c56945e98866 0x5f429089b7088e 0x1d8c3f5837101da)) (q (w 0x18e435788371062 0x1c41008467120e 0x1b640a281430a1e 0x10cc4e685e913c2) (w 0x19e47de828b018e 0x4fc45088790ce6 0x10ce2528706818f 0x27344ea818f120d)))))) (q (q (q (q (q (w 0x11145e58c29136e 0x38ac5fa85170a36 0xe342f6878d0d16 0x179414587a90716) (w 0x51c27988790cea 0x31c0a384fb031f 0x202a222c13f1142 0x5d427dc11d0222)) (q (w 0x1ebc5c0450f83ea 0x1544360c4d70bd3 0x231436cc1df0216 0x19dc038850f0ed7) (w 0x1e3a3c6c13f1142 0x11244e6878d1dc2 0x51c28b851b136e 0x4fc45080c7031e))) (q (q (w 0x27320c7c4450506 0x145c28d89b70f1a 0xe342f6835b17ea 0x31c0a3818f0716) (w 0x21e4450897103d2 0x31e164813f1072 0x2f420c7c5ff0d75 0x7a64fb86b91c42)) (q (w 0x4400c801b0fa1 0x17b60fa80aa888b 0x1b4a3c6c31d0805 0x2f5c17147a79c82) (w 0x1ea600c881285c7 0xb8c7e98b531115 0x2b5a171c0c7027e 0x944405483984ba)))) (q (q (q (w 0x1e4c229489f84c6 0x276e648866c92ff 0x31e17180c7127d 0xde27680370905) (w 0x384c171c3c31191 0x9042e387ef1446 0x27644dd88eb084e 0x14944e883650cea)) (q (w 0x285c531869917ae 0x206a504c13f114a 0x282434c852514c6 0x206e09f88a5142e) (w 0x4fc40d8a3b1115 0x136408590109413 0x9043e387ef1446 0x24ec4678935084e))) (q (q (w 0x19dc3558bd71476 0x282440d8a1714c6 0x2a0624e845a8f8f 0x1f1e3e38e7f1035) (w 0x1fbc511900f09a9 0x24d446784271b3e 0x14943e38a3b1276 0x19dc34b86110d32)) (q (w 0x206c5048a1714c6 0x1a4e34988a48cef 0x4fc33b888b1476 0x4fc55c86928f8f) (w 0x1a6433b87c70a3a 0x7c4055413f818e 0x3b40ba467783fe 0x9a42f0469380ae))))) (q (q (q (q (w 0x3cec40547c7886e 0x1fb4357481b9c56 0x4fe09f893e8fdb 0x28261458bfd0579) (w 0x31e0638a3b0591 0xb2631d808105b9 0x2e42063c0c7027d 0xa2c5fe413f8c72)) (q (w 0x2ae60a28acc9513 0x242a569cc6f0cd5 0x2c6256bc8c90796 0x39b41c54add886e) (w 0x2bce1458c7f1b52 0x114a582c54f1585 0x12c7254b19893a 0x2eb613b8bce9703))) (q (q (w 0x1ea6008801b0f51 0x24a25e0cc0d1abd 0x4bc6694bcb818e 0x5c7114be98236) (w 0xdec12f84829817 0x93c12f880a981b 0x309e0fa8aaa982b 0x25da575c29115d5)) (q (w 0x14744f14977863e 0x44408e87e498df 0x32de0b88c2698ff 0x2762635c60d18d5) (w 0x27944f68cc394c6 0x31ac55189d893db 0x27b44dd83cb1216 0x26ac4e888eb1376)))) (q (q (q (w 0x3ca4494887f1326 0x109c36f49ed8a46 0x12cc0858cc30482 0x23ac4e389bb1192) (w 0x278c49489ed0a46 0xc1430446df98de 0x1b7c5eb89e2860b 0x2764551890a8c13)) (q (w 0x31ac4e888eb1376 0x27b605080748dbf 0x148c79483c50dbd 0x109c52b8b708dbf) (w 0x276425981df0aa2 0x14744e389bb1192 0x2744794852318d6 0x27b236fc9750dbe))) (q (q (w 0xebc1bd83fb006a 0x48c40549ed823e 0xd403a4a578226 0x330e05081c502ea) (w 0x1b7e30486df13c5 0x50c0b68c1506f5 0x1b7c1458bd71aea 0x2d52304c60906a2)) (q (w 0x109c54e89fd1822 0x16ac2d68c848dbf 0x9042e386df18ca 0x16ae2138a9d13fa) (w 0x21a22d6cf1f06d5 0x2d56024804d17de 0x1b4a2d6cf0b0b59 0x43a608c1cf03b6))))))) (q (q (q (q (q (q (w 0x4743fe4c6581a2 0x15440858c02990b 0xe244f6817499cf 0xdea4f6c11f06a2) (w 0xec41fd8cc39986 0x102a685c3510712 0x77c7344d17863e 0x34de02084ee9a3f)) (q (w 0x367e024804d0a05 0x1c926d4c4431185 0x148c4d74daf8166 0x27f45cf4de19386) (w 0x148c45d4b9f93e2 0x9dc7c34e13918a 0x1cfc5f7829d026e 0x388e3bc877d04ea))) (q (q (w 0x1ee42f98cf117dd 0x3c145cf86830fea 0xedc46485510216 0x33c64ef844306b2) (w 0x392e1a38f0515ad 0x2fbc14e90191865 0x27d413a86dd0efa 0x2cd411c87590ebe)) (q (w 0x25642218e4b063e 0x148c4e389bb19e2 0x278c47589df0a3a 0x2e6c14e4cf18c12) (w 0xe1c09b827717de 0x388c61983d50712 0x2e6e1ac831f0472 0xd647c38c830711)))) (q (q (q (w 0x3c1433f8bba9c47 0xecc4854e4b8216 0x2e6e4758b9b1cab 0x3e43d78f831751) (w 0x2eec4088831021a 0x256435283471586 0x362c72588c91736 0x26ec25984430a9e)) (q (w 0x277c28e8523138e 0x278c43f89ab13ca 0x2e6e494860919e2 0x2742678cdcd1405) (w 0x27b25cdc9751736 0x27b65258d75061a 0x16a4213894d0b8d 0x35d41868d0a9c97))) (q (q (w 0x35d2685c1431496 0x342c6694c839906 0x392c4ec826b04ae 0x22041a88d43045a) (w 0x242c18f84069a17 0x1ed41e383d50f06 0x3b40b684d71496 0x271c25988eb1a16)) (q (w 0x25d429189bb0a3a 0xf2446481df0aa2 0x342e29189bb12ea 0x4dc35888d117dd) (w 0x32dc4ac89ed0d4a 0x388a4f6c351075e 0x99c3cf83d10286 0x392c4ec825704d6))))) (q (q (q (q (w 0x388e4ef8d43045a 0x19ec3d582771b55 0x5b460f8ba71aea 0x153c4f68e2301da) (w 0x12cc2218d0b13ca 0x147429189c71376 0x2e6c4e889df13c6 0xc0c15e49ed8c12)) (q (w 0xc0e1ac837d07f6 0xfee76387c30719 0xaea3e1c0ed11ed 0x7ac2f648f7845a) (w 0x1c40fa81748bdb 0x205e20e88169737 0x5d4685c1eb0155 0x36ae037811d1736))) (q (q (w 0x9fa711c12306f5 0x342a734c6c90e6a 0x97c00e4d0b9736 0xa1c15b4e7f849e) (w 0x15442f48b5c9d1b 0x7ac18183fa9d1f 0xc0e0ba8b9b184e 0x2aa773cb5b1215)) (q (w 0x93415b83330672 0x3c16554879e9e03 0x3c260b6811d0222 0x1402787c2130be5) (w 0x242a78fc4bb01a2 0xadc383825b0c6a 0x2ab42d48427094a 0xa1c1fd89d90f3e)))) (q (q (q (w 0x342c0f5861306ba 0x22040ba8303184e 0x2e6c55485231376 0x2e2470184568607) (w 0x1a2443389d9084e 0xac4055818b01d6 0xe2c13b82870552 0x15c037879f06ba)) (q (w 0x26ec4408b9b0606 0xac655484430a46 0x3bda181c4b30db1 0x1b6630989d9084e) (w 0x2b8c04484211ded 0x1e7c38083830702 0x2260a1888109ea 0x2e242e3827711ed))) (q (q (w 0x2244ec85a9084e 0x2a743cb87c50db2 0x5cc5f787b90f7a 0x148c4dd82b1026e) (w 0x232478480898886 0x25d429189bb0606 0x2242a888c88563 0x8b413089d91c96)) (q (w 0x148c4dd84b31a86 0x3c12044c2b11252 0x224089812302da 0x271c4f182b11252) (w 0x27b44e889df18de 0x39b45b140898c12 0xca436942b18d1a 0x2ee05d859889eb)))))) (q (q (q (q (q (w 0x2aaa304c2411405 0x1b660bc8177018a 0x3c82380c5a91aad 0xd2c72248f78aae) (w 0x14ec26545ad8b5a 0x27b60de84fe8997 0x2ab633f867b1f81 0x202a613c34719e1)) (q (w 0x35345644cf1824a 0x3a3a564c28b0c1e 0x50c0bc4d0b83be 0xe7c1154d4d8226) (w 0xa0c5a285b70612 0x3acc20c84ec8613 0xdec77d8051049e 0x120a1cfc12702f2))) (q (q (w 0xdec12782611ed6 0x355e037804f024e 0xd446ab8d4d073d 0x34866598d20873f) (w 0x242a6a6c24706e5 0x28844ae83b31eba 0x278c04486989aaf 0x34d669a88548113)) (q (w 0x1bc2701ca1713c5 0x1042764e0f9c1e 0x95c3bb4e458906 0x109c481477784d6) (w 0x3a3e21785c69c97 0x224a05bc0b70175 0xa4c303800f043e 0x19ec7d440bb8b6a)))) (q (q (q (w 0x8b42e348938f62 0x3c2605c87249e0b 0x10f205dc60d0175 0x7547ac4f438076) (w 0x2f462b58bd09e9b 0x3d6612b826b1015 0x2f52747c2431d1d 0x111c05d4f65896e)) (q (w 0xf241e588ec8177 0x315e07c8c569ed7 0x2c1e2138b0708a5 0x1a34261877706f5) (w 0x3db62248d7a8eef 0x3dfe410823506d5 0x310a142c2850c0d 0x26b631a8325135a))) (q (q (w 0x3e469c4f83848e 0x3e1e52f84069a73 0x3e561928f9196e2 0x5e27b2c0f91ec9) (w 0x129445a4f9b80de 0x30327cfc635116b 0x37ea606c37b04c2 0x44c1bd4dfb8982)) (q (w 0x1a2c1bd4fa986ae 0x3ed62ad88be9f57 0x1d8c20585ad09e9 0x16e414244f58f06) (w 0x48c3cf42858c22 0x2244a14fbf8226 0x3f06128879e8113 0x10444bc8b491121))))) (q (q (q (q (w 0x20841b54fc3882a 0x3d961a58f649f8b 0xae6308828b0571 0x3f1e2a684a30b35) (w 0x158623985350ac1 0x3f2e25a84b70311 0x33aa7e7c7c50e1d 0x27c4790836d0a8e)) (q (w 0x16e02d816899d7 0x10127e8c64b12c9 0x843774a5f94be 0x3f664fe8ba49faf) (w 0x726075830d0391 0x2052671cce31749 0x40c02d4fdf8252 0x3c560248f1480b7))) (q (q (w 0x2db426381c91495 0x9ac12b8cd30296 0x7261a88eb106f6 0x1bc27efcfdf118d) (w 0xeb44434fe583c2 0x30544734fe7911a 0x2fbc6dc85f49fd3 0x151c3584db98886)) (q (w 0x3fce2598f7c9fdb 0x3fe648383c51189 0x18c44abcd6112ad 0x3bec6694d61884e) (w 0x94c4054ffb8b72 0x23442804ffd84ca 0x32160888c8491a3 0x16a46338ba30e2d)))) (q (q (q (w 0xc946954ba39426 0x3ffe038817c98cf 0x136a800c53913f1 0x67c26a4e5b9cb6) (w 0x1fac0768e5ca007 0x8b44188d430f5e 0x6442138d610d5e 0x359c4eb500591c6)) (q (w 0x1ebc3f58e5ca017 0x18c421386af1062 0x2c4e5898072a01b 0x403e1bd80ed2019) (w 0x3ae0a4818b01d5 0x33aa0a4ca1b1469 0x2f1a0c5ca191c22 0x62a675c1e100c6))) (q (q (w 0x15640828cc90852 0xf14465501197a6 0x40660188820a02b 0x406e49083af1181) (w 0x18125b3cb671b61 0x326a302cc7b18e6 0x3f7a639c70d0e7e 0x1cf208bc8c7022e)) (q (w 0x2d662138db116b2 0x1eda64dcd031a01 0x341a680cc45150e 0x35bc6e34d0783a2) (w 0x1d1468e8d030de2 0xc7c3d187830dc2 0x376c05d4dc78e8a 0x376e16a864e8177))))))))) (q (q (q (q (q (q (q (q (w 0x3f7e807822d1ac1 0x20846508d071ca1 0x3f960e88fe49ca3 0x170c07981031a51) (w 0x2e8a081c4271cba 0x2e8e221827517be 0x403e2598b570f56 0x3b43f38f051a85)) (q (w 0x109c2d4900f1746 0x373c5ab4f058966 0x28ca6e7c1d701fe 0x9840398b131f56) (w 0x18f43564a338c26 0x11c6d74b138ab2 0x338e33e8ce29b5f 0x2c22728c3491ca1))) (q (q (w 0x311c3db8e510062 0x20c43c187630f5e 0x268c43b898b106e 0x75c07f81629613) (w 0x76e0ed840a82c7 0xdb2728c32b0545 0x403e07c8fab8696 0x249280fc53f09b5)) (q (w 0x136a810c907078e 0x1c415b50238d02 0x20e62da8838a04b 0x3d0a696c3511a59) (w 0xd641af4487890e 0x2bae1ac8aea86bf 0x32125e8c57317a1 0x16dc5a14c85823e)))) (q (q (q (w 0x3cee1ad8f3a9687 0x3fca5c4c6911711 0xd740754f438d22 0x214e348885281d7) (w 0x3c02605c35b1815 0x2c6d54f01802a 0x188e35386229b57 0x2eaa579c60f15e5)) (q (w 0x105c6944bab8016 0x34a60578fd6882f 0x3c226dcc6911b71 0x31c6134f09891e) (w 0x362e2a18d8a984f 0xc220e5c1cb1985 0x18ac311430986b6 0x2b1e3488ac68c47))) (q (q (w 0xc22661c0471a51 0xed4454430984a2 0x183c41c4d29876e 0x23141e489248c1f) (w 0x10b43198e5a9073 0x396e7848670885b 0x3e462a881df1f21 0x3f5e008801b19a5)) (q (w 0x33da074c0e90995 0x2a7426c8e5d096a 0x1c2c119824313fa 0x3fc2138d4f16b2) (w 0x90e11e8b668467 0x3c52265c5510bd1 0xe3a06bc1bb01ae 0x51c45141bb8516))))) (q (q (q (q (w 0xeb448345e9938a 0x2d9e31e85c296b3 0xdea67bc7391001 0x204a78ac12304d6) (w 0x19c27f9c12f0236 0x1f8c2e582a508a2 0x1df43bf8a9d0e7e 0x114631a823d0ef6)) (q (w 0x2f2e2928bcb0111 0x236a035c12500d5 0x409e6fd8b271596 0x49420e8b430035) (w 0x40a62608ee509e2 0x76a815c0410831 0x454678502d8652 0x34ee31f8d3a99e3))) (q (q (w 0x13f2817c2771711 0x3a0a818c5310972 0xc7c5064e839f5a 0x3f456a84049f5b) (w 0x4ac00e4ad583ae 0x12a470e50338232 0x30243ac5035865e 0x40e62618482a06f)) (q (w 0x40ee78580f11855 0x1c3423d503d99f6 0x2f1a23dc77d057e 0x394281fc06703ae) (w 0x9dc3024e5180ce 0x19c6d882a3045a 0x181619585b50c1a 0x72820c5af0bdd)))) (q (q (q (w 0x11ea821c12f0236 0x3f456a8405045a 0x107c2ef447b83ae 0x350c273812f0236) (w 0x139e309869b04c2 0x18f422b8d110d5d 0x12d460f4ad5884a 0x7ec5554d118a8e)) (q (w 0x190c31787a483f7 0x16c07986d48c5f 0x91c795405b969e 0x1eec7054b4f864a) (w 0x411607e8b7c8f77 0x2dd618f8b751081 0x32961208ca50c11 0x3822823c23916f9))) (q (q (w 0x3ebc6604e09894a 0x19c5ba4faf8966 0x412680a88a696eb 0x1c4a825c3490d91) (w 0x2a1c68b504d9432 0xc3464a8a4a950f 0xc361a88c970152 0x413e34485b91d05)) (q (w 0x2a367168a8d05b1 0x307c408834d1b89 0x414e141880aa0a3 0x415619283c7120d) (w 0x204a2e4c6830b91 0xdca82bc0130016 0x3dfc36650598216 0x43412283729eff)))))) (q (q (q (q (q (w 0x288282ecf7f20b7 0x1eda6e6c3471b9a 0x1a8c7f65019a032 0x23bc5bc89049fdb) (w 0x3dde2ac8f76a0bf 0x29d2830cfed131a 0x2caa831cd1108e6 0xeb462e50658c62)) (q (w 0x419e1928c5d87aa 0x317a321c6430d69 0x298262fc3d5075e 0x156c62e90670c72) (w 0xbf43344c5d98be 0xb640148082a0cf 0x2014833402985b6 0x1e7437380290e9e))) (q (q (w 0xbf431c8d6c8dcf 0x1b9e17b86e69adb 0x419e2ac847509a9 0x317662e81d718bd) (w 0x29d2321c5590c85 0x334a62fc97d10d2 0x4a60948d45070a 0xb1c1628dc520c5)) (q (w 0x419c0144d458d4a 0x3f943748d4505b6 0x1ebc41b875503c2 0x371635286af1062) (w 0x4a4831c25f1a85 0xd441c28b4519a6 0x9842dd41298336 0x4a40738eaf0d1e)))) (q (q (q (w 0x292c1a88b79168a 0x1e5e3cb8458870b 0x9844ec863f158d 0x2de409489df1d5e) (w 0x250c1a8838704ee 0x20dc7f6862e8253 0x2f1c6e386f91b8a 0x26ac43f806719d6)) (q (w 0xc7c2598b971326 0xf14485812911d6 0x271c2598b971192 0x292c09b8959172a) (w 0x2762094c94313c6 0x30dc07684270392 0x1be43e9858f195e 0x21fc1fe84f31dba))) (q (q (w 0x7264e8854f1356 0x23ac15585290d35 0x350c1e2890b1eb6 0x2eec5cb80ed1192) (w 0x1f740e489c70966 0x20c441a87830f5e 0x153c3588a5b106e 0x55409489d103ca)) (q (w 0xe1c4ac86a5099a 0x29a44a1835113c6 0xf544ac83d707b2 0x263468d412998ba) (w 0x7267088f7714ea 0x14a62488e071335 0x405428086391da1 0x3f8447288a70886))))) (q (q (q (q (w 0x40142598a63172e 0x14640a7462f91be 0x28fe51f8c02829f 0x1dea52dc99b18bd) (w 0xcbc42d840b0316 0x2f4c2ac810503c2 0x6dc0de8dbe9777 0x311c80c8a94986f)) (q (w 0x20dc41887630f5e 0x34fc4e64c5d820a 0x34fc49c4c5f924a 0x6dc7a24d1b921a) (w 0x3716418898c9b7f 0x7263be88310391 0x3c843bd4dc79fda 0x2a9433e900c9d5f))) (q (q (w 0x36dc4df8631154b 0x27d46604ed1820a 0x30da0e4c7710392 0x38443734c378382) (w 0x722373c6391ada 0x7265e985471776 0x13cc5aa8c8d1945 0x14a6249852896ab)) (q (w 0x8e47a88a8b0f6d 0x7440f08df8991b 0x18e40828977191a 0x28647bb818a991b) (w 0x371a6b6c77b047e 0x37e64fa8dc79062 0x37aa7a2ca691285 0x1fd438585f11b7e)))) (q (q (q (w 0x16a43cf801f0316 0x27644ef814b04ee 0x2d145bc8389070e 0x26ac43f83d50d3e) (w 0xd6408280c71326 0x37ae5e9855912ba 0x37ac4758c8d1ca9 0x2eec5e9855b1192)) (q (w 0x264c4d5887f1e8a 0x27444ae89e30a32 0x29a409489291a7e 0x214a646ca69138e) (w 0xbc43734deb84ee 0x15642ad88c91caa 0x2eec5e981c90a8e 0x21fc64684b3186e))) (q (q (w 0x41406389931356 0x29a4094892912ba 0xf646fc8cc08393 0x24a44c981c907ae) (w 0x4a4534887f1356 0x32bc2c78e0a8253 0x273a0e4c6f50f9e 0xa72373c8c70af2)) (q (w 0x647eb4c37847a 0x37e625a84d6991b 0x27144f08b95139d 0x98408b837a9cab) (w 0x3f861a888e914ce 0x19aa646c85f1919 0x4140e45005900e 0x7943b087dd1446))))))) (q (q (q (q (q (q (w 0x37264108dc88393 0x2f5c6db900b13b9 0x1dbc6e4877aa017 0x1dc41ee84ab00b2) (w 0x2dec05a81c880b3 0x5a46df80591982 0x3a44114059820a 0x27246db88e0816b)) (q (w 0x1652074c2470472 0x192c35c41c98fae 0x2bc06b43dd8aee 0x1c8c0b181a1034a) (w 0x35e07f81d70dc2 0x271c3b7cb9513c5 0x35c0b44dbf94d2 0x2dc206bc0ff0dc2))) (q (q (w 0x14fc46480d70fc2 0x7944d586b90792 0xec44ae83d713a2 0x29a409489e51b7e) (w 0x35c2e685ba81af 0xe1c34785fb0452 0x1a6434b8a4b0a0e 0x3d141a889c713c6)) (q (w 0x274206bca6907aa 0x29a44e38af1172a 0x38b417880588bf7 0x26ac43f877b0e16) (w 0x1660f28a691326 0x33042a8850d12b9 0x17ec02c89f1173e 0x279406b8929020a)))) (q (q (q (w 0x2f5202cca690252 0x257408280d7868e 0xf241db853f1252 0x4a453489e50d72) (w 0x2762178c0590966 0xc046db850d9f5e 0x13340aa8fa3039a 0x25741a380590252)) (q (w 0xf2c35b890b14d2 0x27941e48929076e 0x23241788af10252 0x28fc0b142f194d2) (w 0xf544a18a4b026e 0xbc407f805914d2 0xd147aa81628bf7 0x2e7c5ea89430e16))) (q (q (w 0x1ae429f85fb1252 0x4a453489e507aa 0xbc407f80590966 0x36dc72888ea8bf7) (w 0x1c3c6e786dd13b2 0xe1c09b827702c6 0xf544a183511496 0xbc4578805914d2)) (q (w 0x36dc5a789d8947f 0x242c0eb897711d6 0x4a44f2895d076a 0x28fc49480ff15e2) (w 0x1432578ca6905e2 0x2bc41c883cd0c8e 0xff42fd8a3f1252 0x1640948a6913ca))))) (q (q (q (q (w 0x273202cc2f10336 0x4182094c9e11582 0xbc6202840303a2 0x3ac2286c4c51d79) (w 0x18e459645fb86a2 0x151c8284a3f864a 0xe6433c86830312 0x3f9438a8d45072a)) (q (w 0x100c66281e1062a 0x1d943c187af080a 0x1abc41588371062 0x241a18ac6a500b2) (w 0x256435283c5147e 0x19e602c88c5075e 0x278251fc2d10455 0x17f456746798cf2))) (q (q (w 0xfcc1f886bb00aa 0xfc635f8d55029e 0x24e449b8b950cf1 0xebc4ac86a5143a) (w 0x3cc18a43f380b2 0x23bc49d8639201a 0x36dc497884f1266 0x256446786a50966)) (q (w 0x19e41f983af078a 0x36dc7ef89be81e7 0xfce1a88b9511be 0x18e42018a1b1d25) (w 0xfcc68c85fd864a 0xebc4ac86a5143a 0x3f5478243f380b2 0x36dc2fe89051206)))) (q (q (q (w 0x1a941e284f317ae 0xc52560c3af12b2 0x412431c862f0272 0x2b0442188d511b2) (w 0x256435280590966 0x3cc1f984f3075e 0xc5645680f38cf2 0x153c1f9ca5f16e1)) (q (w 0x22f45ca88bf191e 0xfbc1c3462f80b2 0x2b1c2f5827714bf 0x230478286310d4a) (w 0x230c34883511b6e 0x229c18a862f17ae 0x1122079c67901e6 0x28647e443158176))) (q (q (w 0x16419584030ef6 0x5540a783150d4a 0xfc44ac84cd052e 0x24dc33c80f302aa) (w 0x34c41d785ea829f 0x19e40a783159272 0x16320a7c8ad01e6 0x110c7a18501037e)) (q (w 0x12cc2798fd3127a 0x384418387cf0b22 0x3ddc7f68933125e 0x1c4c05d893a87e3) (w 0x28641f883af1b46 0x31143bc877b04ea 0xa5c33c8059099a 0x19e418a814f01e6)))))) (q (q (q (q (q (w 0xa520a7c8ad01e6 0x12746c4430d861a 0x110c280845902ae 0xc560e684b30d22) (w 0x21821f8c0591889 0xfc61f8877d0656 0x53a317c7f10b95 0x2504079c0f307e2)) (q (w 0x2d9450f8402829f 0x27744eb83f18c6a 0x5545ca8bd71fc2 0x2424474832500b2) (w 0x231c0a78679078a 0xa0c08b4ac181e6 0x275c1308a331a86 0x39ec3bf87e31f3e))) (q (q (w 0x5544748ac1139e 0x53c33c83c51212 0x277208bc0f3118e 0x18d41214ac1862a) (w 0x2b0430689d70487 0x1e6c3da87c10802 0x19c63989830efa 0x1642c88e550d2e)) (q (w 0x19c6a94ac1863e 0x10043be870d0e7e 0x2b044e781e5159f 0xf144848117063e) (w 0x19e407988c7029e 0x392441340f380b2 0x4e40318ba90b1a 0x39dc0b4847318e2)))) (q (q (q (w 0x2cfc5118f4317de 0x1d643b082751426 0x45e22184b3020a 0xc748308c5d0da5) (w 0x1dec202840303a2 0x24cc49b90111776 0x2e54486892f109e 0x3cc49f8d1b00b2)) (q (w 0x19e662e8d06829f 0x328c01889a30315 0x1edc3be870d1992 0x1dec790855913e2) (w 0x2c244c64ac1820a 0x151c2ac81d1063a 0x2b045e984050806 0x1644d1898b10ee))) (q (q (w 0x19c3d64ac1924a 0x1fac67647ad91aa 0x41846db88311242 0x101420181d11e6a) (w 0x244c425891700b2 0x36dc676892095e3 0x16c13e8fe49613 0x3cd40338d030546)) (q (w 0x1e143d28b09119a 0x1cfc7f68f771c22 0x1df454e8a190e1a 0x212c48b8af10ef6) (w 0x18c4081405b9226 0x212c48b86051242 0x1f8c7f68f771226 0x27f454e8a190e7e))))) (q (q (q (q (w 0x31143bd877d0efe 0x16c4918bd7119a 0x56c64c405b80b2 0x7343dc87930a02) (w 0x62a081c4430966 0x3f0c5ab8429133e 0x2d5408189fd1992 0x31c26681551da2)) (q (w 0x156429f8db7020a 0x19e44c6460597a6 0x21d44e0831d0cf3 0x26260e889891342) (w 0x2f4c2a385590c0a 0x2e5402c84050806 0x268662288de8c0b 0x311446c90110205))) (q (q (w 0x15644c489a116aa 0x2f4c5ca853f0a8e 0x181408280c70f5a 0x164201840500b6) (w 0x3b02081c0f31582 0x18163bd89f11982 0x53c560805b0206 0x235433c410381e6)) (q (w 0x2d54622831d11b2 0x151c2ac8c591342 0x4140638bd30a7e 0x7440e6840317ae) (w 0x2b0402d8059080a 0x2b0402d81030c0a 0x287202dc14f01e6 0x317c02c891f1d86)))) (q (q (q (w 0x18163528dcc8207 0x311c34290191691 0x371c68389f50f5e 0x101420181d1063a) (w 0x21b44ce898100b2 0x361c0c546799a7e 0x1edc6238f770d0a 0x1dec4f889fd1432)) (q (w 0x26044ce886d0cf2 0x16c0818d3f020a 0x271202dc0f3029e 0x2eb2081cb952016) (w 0x59415185eb026e 0x27c4386873f1982 0x53e082877b0efa 0xbac0c5c3ef1d91))) (q (q (w 0xbae6608ca10bd6 0x9d43cc8a230629 0x271417587590ec2 0x269c43d89dd172a) (w 0x2a9c11f8231131e 0x53c20081e103a2 0x40c474832b00ce 0x298c02c810513c2)) (q (w 0x40c47484cd1a1a 0x249c4a0810513c2 0x2d7c09b8aee8207 0x36443be85eb0e1a) (w 0x7944a089e1080a 0x16c4938103139e 0x22b202dc05901e6 0xfc446140f38792)))))))) (q (q (q (q (q (q (w 0xc946db8bd71182 0x100418a88c28207 0x1ed43e0877d14c6 0x260c63988c10f36) (w 0x40c45380670486 0x3cc1928b95117a 0x1641e488c519aa 0x2f5c6e840f380b6)) (q (w 0x38b4649877e8207 0x90e1e4805a829f 0x20a175c1c507f1 0x3e7c460408398da) (w 0x229a18ac8bf1b6e 0x1f8c66a8315186a 0x231402d84050efe 0x90c02c88bf191e))) (q (q (w 0x120424b40f381e6 0x2432121c5a113f6 0x27bc569431581e6 0x1afc35d83f50ca6) (w 0x21343bf87e30af6 0xc942bd86b90c4a 0xc9402c84031ed6 0x22ac02d83151ed6)) (q (w 0x30d4466431581e6 0x3dac7cf89211b6e 0x1dfc3f188ab00b6 0x1640f28405124a) (w 0x3ce0798315123e 0xc5602c8d9112b1 0x24aa121c2430d7d 0xc441fc43f1868e)))) (q (q (q (w 0x1afc12181c50d76 0xfe61238b608487 0x15ec1db82430d71 0x266449c424387fa) (w 0xfc462389f50efa 0x22b41218059076e 0x338a121c0f300b6 0x333a24bc6a70d52)) (q (w 0xe541cb86210a6a 0x188629484970e2e 0x25ec24b8a4d0a19 0x1afc5fa85a1095a) (w 0x21e42bd85910d56 0x332a286c98b1346 0xe5c16382c30a6a 0x300c2398497072a))) (q (q (w 0x78428689c30966 0xc9420081cd03a2 0x16448389a31316 0x2f52286c5910d56) (w 0x1c643e48fcb0ac2 0xe541cb82c30dea 0x7440f08347092e 0x23fc74584978802)) (q (w 0xff4434899b12fa 0x41402d86ab00b2 0x288c3ac87650b22 0x33044fa877d0ec2) (w 0x3f0c310456181e6 0x15842598c0308e6 0x288c3be850d172a 0x27d43b28275167e))))) (q (q (q (q (w 0x33041a387590ec2 0x5541db83cb12b2 0x16c3558059099a 0x90c0798105018e) (w 0x32c2ce450d8b22 0x288c5ab456197ea 0x330432387611182 0x22f45f388af079a)) (q (w 0xd941fe86b9172a 0x15dc7db4621820a 0x16c28688c50c42 0xc52286c24301e6) (w 0x2732310c95303ca 0x33044fa877d1332 0x125a310c0590c42 0x1d643b28105064a))) (q (q (w 0x26744c087611446 0x27d43be899910da 0x240224bc0591982 0x266424b86798796) (w 0x17ac66089f50efa 0x1aac02c8be70c42 0x143412180f300b6 0x323c5f3831480b7)) (q (w 0x3cc121850d00b6 0x3ce0a4840480b7 0x5262008b3b1a9d 0xd7476f86011a11) (w 0x64e262853d0326 0x6ec5e783510799 0xd4474a41bb8516 0x1caa0ddc1bb13fe)))) (q (q (q (w 0x1644f080f30d4a 0x379449f424383ae 0x1dec2138f40862b 0x275448383250802) (w 0x1ae43128e2907ba 0x125c0c9897a892f 0x1aec35f83ef07ee 0x3ebc4ea4193951e)) (q (w 0x24941e688e70c1e 0x66c1fe90550656 0x353c473449792b2 0x249409b83c70376) (w 0x27c43868cc102c6 0x125c200877b0efa 0xff435f83ef12b2 0x90c18a81931386))) (q (q (w 0x66c0eb80ff127e 0x33920c9c05900b6 0x3fc02c81290ef6 0xf1c19e4129939a) (w 0x2fd46e880cd1d2a 0x1afc09b8057093a 0x5a42cd807b06a2 0x1f740d2892502c6)) (q (w 0x1e0438f8b9f0e1a 0x24fc202877b0efa 0x21e44e685510252 0x82407f81d700b2) (w 0x16c0cd81550326 0x141c2ce412987fa 0x193c2fc84ad0d1e 0x1aec7f48fa50682)))))) (q (q (q (q (q (w 0x2fd474a8eab16da 0x1ae41e3887916f2 0x239c1a8828b151e 0x3cc7ec877a82c7) (w 0x23a4079c55b080a 0x75c07f80f28327 0x5220d2c05900b6 0x8cc4df41498656)) (q (w 0x21a44cd897d11be 0x233c119893a8377 0x2ec497884f1266 0x16c2668dd117ae) (w 0x4cc6a140bb8252 0xa5400b800f043e 0xd44525838b07ea 0x100450f8b648467))) (q (q (w 0x26fc47f8e8b0c6a 0x90e1fe8db7078e 0x237c1c1832b1679 0xf7c35f82430466) (w 0x13340aa89c101e6 0x3fc0eb819b00b2 0x2e541a8869700b6 0x4002079c1290176)) (q (w 0x16bc09c805d08e6 0x17cc5f781690b62 0x9d450989fd0e1a 0x1de43bd877d04ee) (w 0x267c2008b3d0886 0x26147428fdb13a6 0x75c02c83fd10e2 0x2802121c4b301fe)))) (q (q (q (w 0x90c6b38b571d0e 0x3fc0eb805907fa 0x90e1a88db7078e 0x5446a180e714c9) (w 0x90c30b8233192a 0x1afc5f383f712b2 0x55407981a507be 0x2e5402d819b099a)) (q (w 0x2ec09483510d2e 0x75c02c814881cf 0x4dc0c7838a81e7 0xd4407988e31b9e) (w 0x1a5c3068b950376 0x4a405d80e717ae 0x33245bf40e780b6 0x2e544df891d084e))) (q (q (w 0x16c0eb80591b6e 0x237a0a4c0e70252 0x4a402d8b9501e6 0x3fc73741498292) (w 0x23347d788e2834b 0x33045ab89208377 0x353c38589f113fa 0x24820ddc0ff0376)) (q (w 0x45a121c9231ace 0x1df47a184011902 0x274c4cf8275167e 0x2d543ac876113ea) (w 0x90c0638cc11f5e 0x256407f81d700b2 0x164402d8db717ce 0x52407380bb0252))))) (w 0x22f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14942159955973048942596),(8,14631403653),(12,14631403667),(13,14631403683),(14,1008895386771816544),(20,6085386449600359341903236829511696),(25,972865490711134341),(27,8412688192243149996169),(34,89070240825351),(44,46733606772761),(45,1148464638585962521),(52,9740061028098951421956),(53,7969952794534355280005),(57,8560050449808729768068),(58,92368641532036),(59,92369178402948),(60,92369178460297),(65,2068993960362527685788170719436804),(66,263423613822098648064228874757448870350895880211578884),(68,1144037463540572278),(73,66498483964537087903080581),(78,14942214005766452543494),(85,95668115996806),(90,77076917161775289605742762),(91,1585320401456996369),(93,9408852887569292599321),(94,128451320029296518781566984),(99,974901),(107,3394583760614820585492),(109,130869245464505973024653331),(114,117658147291287),(115,9408852887019536785433),(116,9187487407804002967589),(117,7748456757111532191891),(121,382841705206095897),(129,17114800297),(135,1703885825068828578298268649308164),(139,77077507516109346876956697),(148,1148554250126106649),(158,1252017190694215698),(159,563000536325292077),(160,64382199801014222205427859),(164,9408852834792734466073),(167,9408325919682303754265),(168,963857191877664914),(169,534854781218009700555769921681),(177,347130056125333508710897111370938757349416),(183,53198971810228306418278551),(197,1148544361367527598),(199,140203370799271),(200,1026913082406707240),(201,5111583193665492857392694911279124),(210,12544348967910376710169),(218,96725650673923516201844767),(221,4624835098824818133683894191628313),(227,982944340424173133789904551940),(228,1873550777609060384),(229,57732886409686329270149268),(237,1441187618107924497),(238,1585320401322614801),(241,10330613552982870114321),(244,139104060350560),(249,9335025395927688126617),(253,8301859089768447713430),(260,1008911880453062808),(263,860289793879400594),(268,94905178111042243768115226),(270,124825391170226766032961571),(274,12483649703),(275,70126147164367078200500387),(281,5172583965429067996183228631416982),(310,1026919682631073957),(314,3383639),(319,1324083581899038754),(320,1324114368627269666),(322,1121523314097201315),(329,70126220951332925597876386),(330,1035923583082487970),(335,15975497387372452298788),(344,7969961814379738636420),(348,9187518980838405775524),(356,11068393247788337758237),(358,6085460710890110692861538700902412),(369,139654956851228),(373,7084410014100092207265),(374,234973840262091569683185329389895085664624758602383364),(376,63144820480367374870467726890856816646),(378,1924905698787647186123845082854432114437705965966068940806),(383,102266461061291),(384,66498742336053757865033852),(385,3579060210200840937501),(386,9371990951564884189350),(387,14794766178158820032578),(388,9371977419324518637731),(389,77077839386373590229467290),(390,4665484102491733065686049713488021),(400,10920675176161690656776),(408,1582186420220897410657437207363590),(415,797232803100295327),(416,70124781871093701105991844),(417,9335065929424987127960),(431,102816350904452),(432,62870636635070970534658181),(436,973128469002902271657532473380),(450,855784546662424733),(462,94905178111042243969409047),(463,7969952807180618244249),(494,139103322087597),(495,76171514163677233965932569),(502,102816619552937),(504,102266795630643),(505,436899745752399904),(508,13134568224771998654509),(509,7010586999660775391376),(511,462801633251041998659497548712663824072710),(516,1441240395807178800),(519,89070240825411),(523,250093812170447533423001124868),(524,887298196832829572),(525,109412279795844),(526,950348591616016516),(527,1022406185653944452),(534,107606942186586264648130580),(536,11953940565911115702276),(537,3984951637366207463492),(538,64382863798220936614838405),(540,125358554316997),(541,116561924366468),(542,125358017388676),(543,125358554259588),(546,125358956970084),(547,1753287),(548,1884359),(549,871613155168353265466372448325),(552,1445711008944726057),(563,74959784150756118626443400),(564,923326993851793540),(566,986377388634980484),(567,89070240825423),(569,1531270608053706772),(573,574457377199771756214905708569),(574,128452353245149422426816524),(577,8412688192243149996164),(579,15302434957),(580,1067470223769706644),(588,774708206148550700),(589,869292046204256390),(595,436887648439812113),(597,175928370536465),(599,140203705983159),(606,14647120165776485146642),(613,1535780804951801885),(616,2535603288355000432249021820903430),(617,9408879933364970578086),(627,616563358426429548069238620294),(634,589382020818824303714407374620712511971334),(636,3434452247611263752109268022620417981656645636),(637,1116981778567078037),(647,74959378268336154930716808),(648,968389381894627481),(660,1540348728224424015),(662,1117009816449163413),(668,124834135071054884078067732),(688,631417430230437538056988008582),(695,139104865722525),(705,4612172462716038299684),(709,255925562459823666745485889574633388269659750064504836),(710,1576312652513886238),(711,1576312102422495262),(725,8458014897930269637065879895482374),(726,119997251088368065889673222),(729,14905446649199623692322),(733,126459139874978),(740,13134568224770857787428),(753,8560320691627646886052),(756,9297983254902872915992),(757,16711630906),(758,783714856385847430),(765,12282404999),(766,75262310699499214319632429),(770,37783285735956404582653972),(772,1387164214527172649),(773,1071983720075542694),(783,124826092412250233525387314),(785,15495746963707577983021),(791,1945614419430506532),(801,1711436583582408749),(811,13135468948546837192740),(813,1648378493627318318),(815,16040902830),(816,17047609518),(827,869290396399902854),(828,1139533861563924524),(835,302093036513265115335368261654),(841,720660063085305865),(847,136904567357609),(864,3579082728200118468628),(866,2028404381750012634529708617285636),(867,49183383155929166574764193563919220742),(868,14499438098204019703812),(869,1825580282690812405835944039596036),(870,14647012050793696116740),(871,14794586003383372529668),(872,2150173130585465956269840052797468),(873,14610172612439680614406),(874,15089733908562725355524),(875,3547451),(876,7969817696441138856084),(877,11400650846886330859556),(878,3481897),(879,1878056576125411364),(880,3547417),(882,3252489),(883,9298154421375527026716),(884,3219725),(886,3350797),(887,1582216129874555527191914881269764),(888,14462598659850004201478),(889,124824616366432827151122451),(890,14794640053176776130566),(891,128451984121095870547787811),(892,15089787958356128956422),(893,1657456068538499120),(894,14647192232167689969698),(895,15385134061506068627506),(896,13134644787066249257001),(897,1724168240415099279843836362399750),(899,3984951637365066612804),(902,3449113),(904,1955580069388444942356),(905,208915598884965),(906,3219739),(907,15237560108916392214578),(909,3350811),(911,3416349),(913,3547421),(914,1947304454500553425822304321011718),(915,119687198065345722786709520),(916,59544208851537449188081700),(917,17114259514),(918,15532708014095745040434),(919,15938536383717355175986),(920,11419197076555677939049360733958707010131013451780),(921,3252517),(923,3252519),(924,3350823),(927,3449129),(928,2531625),(930,3547433),(931,3219755),(934,3350827),(935,3416365),(937,3481901),(938,3547437),(939,1603350193599430724),(941,2398315446753187594260),(942,4612235504314728464413),(945,3547445),(946,3383611),(947,3416379),(949,74959156637153904814465077),(950,1391671665263935524),(951,17047494871),(952,23576378033472625478598662),(954,3350847),(955,69218862436271958973906984),(961,3547457),(962,14499618272979467206722),(964,3252549),(966,175926223028271),(967,9408663734191557648528),(970,3449161),(971,233651590184968),(972,3514697),(974,14352044320389790793794),(975,139648849559684),(976,14610298737421724516418),(977,10920688689159931633669),(978,15053020595190753755202),(979,137487037547788311558150771558505498329092),(980,119860458881048),(983,3449173),(985,3726683693040166936612),(987,1387155418031357977),(989,188572754493472),(991,3514711),(993,689133215486844949),(994,3481959),(995,8707894651364685750405),(1000,1026909785281298532),(1006,3514721),(1007,729668911339962396),(1009,3481969),(1010,963859390498111574),(1012,1878069771338817572),(1013,3449189),(1014,4612235516962333802532),(1017,35667370448773167937355846),(1019,954852191243370580),(1022,810737003167514676),(1023,864780198695960640),(1028,100066430959748),(1029,136350314676356),(1032,37783433399989785114329138),(1033,729666712316706840),(1034,1134996176338190460),(1035,66498779121444518171295876),(1036,119860996178004),(1037,9150625496539746943108),(1038,990909029164671124),(1039,119697676230353639839383581),(1040,14647012061241271173124),(1041,1148520721598988442),(1042,6899906537418279641241),(1043,12949965645805820968966),(1044,2535571098588731946571302363709446),(1046,4612172460518827106333),(1047,554626153516774707917492453380),(1052,139104864337948),(1056,10920927381589718278152),(1060,1585320401322909725),(1065,3800484190580992426004),(1066,2150175607069896720337866078683142),(1069,2398315446752919101445),(1070,292183169190877664491053121606),(1071,14631403655),(1072,15532982768304275136537),(1073,202326179184688),(1075,8560320698774942154884),(1097,1535795100147032132),(1103,1117018613012013202),(1114,1657384043010334765),(1116,119860458913820),(1128,14056950456756967358486),(1131,3726683694140282404872),(1133,119860459012136),(1147,15385147560757058314260),(1149,119860459044908),(1162,3023145),(1164,119860459110452),(1176,3984933595476148912153),(1187,12138489076939800231958),(1188,292184378116674760022579347526),(1189,1441205211434917905),(1190,1607835650211070020),(1195,4612235516962333556772),(1196,1523770),(1200,1657384041869320233),(1202,119860459208768),(1211,2398315445104255696916),(1213,16644784332),(1215,228703787860036),(1217,130872972296792509442629640),(1219,12752158772),(1222,63140865323836744350787136037151031302),(1224,1477234008789426201),(1226,15385147566806989709348),(1228,1441205211435089945),(1234,815240603533221972),(1236,138553096503420),(1238,3726679198786790989860),(1261,1657464857853296688),(1267,175926223028269),(1268,12986944727088997072925),(1269,1585320400316006429),(1270,103367511432038389123637279),(1271,1013405584475791494),(1272,3416373),(1273,208915598770235),(1274,3449141),(1275,139104060448981),(1276,2150158270771006118228631549427716),(1278,3416405),(1279,9408699765738094035100),(1281,169328750534692),(1282,3481957),(1283,11400574281844173340708),(1284,574474000815766656490729963654),(1285,1582191371073917402547305542893572),(1286,2398292924906760044552),(1287,126459139874981),(1288,1026915284316102803),(1289,3383655),(1290,2941285),(1291,16711852185),(1292,3416445),(1293,3121473),(1296,169328750534676),(1297,3514709),(1298,3121461),(1299,37783433354950488090910740),(1300,1387164214124494889),(1301,102767254987908162347769876),(1302,1387164214124494893),(1303,1387137825644060713),(1304,1603340847750209572),(1305,9187509972539169620120),(1306,1711436586065502237),(1307,990910679572750483),(1308,2793781),(1309,17114341559),(1310,230913347657850),(1311,559605119375428575655932231843),(1312,3578907063622308175897),(1313,126458334470357),(1314,124259512524978),(1315,1441187617638162457),(1316,124259109585043),(1317,104465887043734),(1319,1121526064956645539),(1320,855784546460967059),(1321,3121521),(1322,88521357598816),(1323,1116992224263086229),(1324,194072191909980),(1325,529870376669163829950157144080),(1326,136904768659609),(1327,1148520721599053990),(1328,4612172457769041264672),(1329,16711999717),(1331,7896030721796641939608),(1332,2089023),(1333,8302007727800892760212),(1334,125908175700131),(1335,8560320693827207323812),(1336,7896030720147173081234),(1337,138554371711148),(1338,2150158270771006118235229424582662),(1339,4612140911130032021512),(1340,12987070831176964505632),(1341,16711868629),(1342,1067481220161093810),(1343,136904701681880),(1344,180333933264904),(1345,7859114700806403817619),(1346,954858789118541908),(1347,1391648022005620768),(1348,69822587350213336656715910),(1349,2531629),(1350,267424367335060721241883443225),(1352,14020088513050138288157),(1353,209463475404832),(1354,1531271707766587412),(1355,1333101226581344292),(1356,990912329042010260),(1357,17114341563),(1358,3416421),(1359,3023205),(1360,1661887642906165284),(1361,454916894382989353),(1362,309517654618958853191831330836),(1363,3136239255646212751385),(1364,100616656674966),(1365,824256599149428880),(1366,554002134572900388),(1367,855784545857069206),(1368,869295345141883030),(1369,228705666990128),(1370,2924885),(1371,30528992813381748808515604),(1372,1148518522240098457),(1373,3800484171886946000916),(1374,1607853794636169308),(1375,104465886789779),(1377,208915598639163),(1378,1711436583582261277),(1379,3984960646214058680358),(1380,8523427186985137225864),(1381,16980222149),(1382,1148518522240098454),(1383,453140760670142721733404393497),(1384,16979435613),(1386,4612235513112432263176),(1387,139654955630620),(1388,1062977070912282820),(1389,196266382622740),(1390,8449581680390569140357),(1391,1535756613347213332),(1392,3136315816840481808389),(1393,57430728741759516167766150),(1394,1044931881915932808),(1395,100617260548159),(1396,1711436584656273453),(1397,1040434330542137494),(1398,1607811458002092057),(1399,140200283398294),(1401,69823915515782244624154758),(1402,1148522920890466438),(1403,1387141124380196884),(1404,1031423832416919700),(1405,1067465273215590563),(1406,208915598639155),(1407,4612235513113439019090),(1408,1117018063993380901),(1409,196266382737444),(1410,1711436584387780667),(1411,3726656680789795274822),(1413,12618104422856248696854),(1414,837765198806908986),(1415,169882936098924),(1416,1657384043010195473),(1417,14020088513049668526157),(1418,1148524020133920928),(1419,1603340847884836900),(1420,180333933281348),(1421,990912329042010308),(1422,69822587350213885338714246),(1423,8560320698775009304709),(1424,124259244089522),(1425,1139531116543770772),(1426,869299193029795985),(1427,9335174021313602289812),(1428,37783433354953237272592409),(1429,14021128846213328445476),(1431,881488572200419183259267137589),(1432,968374537145335961),(1433,180326417088520),(1434,1387141124380270633),(1435,1603349094557589540),(1436,114861087508179586625798180),(1437,2629913),(1439,3514649),(1440,119859250946199),(1441,1031441426414936227),(1442,104465886945443),(1443,140202766508128),(1444,12544168821175362166809),(1445,968378385771675801),(1446,16711950489),(1448,10330613552983138574356),(1449,16711868569),(1451,1531279404482338836),(1452,136351992684588),(1453,1603338098971156525),(1454,12544240887016878153757),(1455,84628386424216047893815318),(1456,1603340847750488100),(1457,7969961829224420925593),(1458,1603340847884836949),(1459,13134644785966536564804),(1460,1771072098454196133910),(1461,2398261396960320888852),(1462,118209782268051),(1463,19647332203721133792616457),(1464,193520556802080),(1465,2695489),(1466,30527775301246887563362329),(1467,1031448573240443021),(1468,1040435979809603753),(1469,2398342471100536193044),(1470,1955517018993661739016),(1472,30830486299435568262791184),(1473,12986944727638283100185),(1474,4612172462718655815748),(1475,4612235516962333802564),(1476,1612345298226176038),(1477,9187509997279993208996),(1478,9372067513856114532461),(1479,963870936913961112),(1480,563009333223882800),(1481,563017030879019056),(1482,16711950551),(1483,4612068869479650795545),(1484,37783433354947741056475161),(1485,6235706646178032681105),(1486,121510330073116),(1488,980563363679120083354257047618),(1489,1022593785307508511724207267922),(1490,1531291499445788692),(1491,12544348973407935283220),(1492,255045572327589054522597621764),(1493,65289041676625739242455173),(1495,3984951637365536497684),(1496,4612172462718655553572),(1497,136904835653801),(1498,69218973125743600217522310),(1499,139652809531549),(1500,139650124775572),(1502,57430876315714855898464410),(1503,1477234008789229576),(1504,9408695230248736620624),(1505,139102919499930),(1506,1955580069388444925960),(1507,2398292919958219440136),(1508,10920927384338698674184),(1509,9372067505061565464729),(1510,1711436584387567645),(1511,1148520721598955670),(1512,139103053717600),(1515,16711999657),(1516,208915598630941),(1517,3800452665383399850052),(1518,127007687327907),(1519,12618253054838091432006),(1520,1711436585126076501),(1521,14351864145614343290884),(1522,12618104424505784590406),(1523,17114292407),(1524,7859128224800230776966),(1525,1040435979809530006),(1526,202317388062768),(1527,12618104419007823659030),(1528,1878069770264944708),(1529,208915598639149),(1530,1148522920622030982),(1531,5756068744873541566485),(1532,1026913077574344741),(1533,4612172462718655569965),(1534,58337423101966889293914246),(1535,7822230225905956069522),(1536,6752228991040648011912),(1537,1531274456680013844),(1538,1026915276597567525),(1539,8707908163811694452905),(1540,1860053724232704050),(1541,1040449173949014168),(1542,65289853518020815200002196),(1543,1657464863356223536),(1544,119686534126683053747314694),(1545,1148524020133838998),(1546,1116992224732946578),(1547,106115691372688),(1548,972895730301067417),(1549,12751929368),(1550,4612100396326310027293),(1551,4612235508165166907412),(1552,27404360062709763976092039114932252269254893764612),(1553,106115154411564),(1554,8449410519962276364451),(1555,4501446951832549498916),(1556,779215655408902277),(1557,119997251088368065889599494),(1558,14021056788618216644628),(1559,13208400242012121243686),(1560,17114259615),(1561,1441187619047579689),(1562,436895897461530649),(1563,10920927381589718278182),(1564,2150098839976533167854894152990724),(1565,262472608100405034160608231430),(1566,16979828794),(1567,1441187619047546912),(1568,436886551612694553),(1569,1603336998385721380),(1570,175926223028265),(1571,1387155418031472665),(1572,1445684620799877161),(1573,2398355981899552628777),(1574,35666780080896418228256788),(1575,139103590645933),(1576,2695465),(1577,1391638675888308249),(1578,1139509673381494812),(1579,1531274456545533971),(1581,90673421170501635002310673),(1584,1333091880732491801),(1585,212945635287622766310694371332),(1586,1703885825068828578299368362262532),(1587,1657385142790397997),(1588,124258908332215),(1589,1144051210053787846),(1591,139652541112473),(1593,127246194837948621918511112),(1594,49849214274198931265674694322282496021),(1595,1148544360092328098),(1596,7822153659764220010642),(1597,1121526065091354788),(1598,123314344747336099095494722),(1599,7895936133009253769302),(1601,69520282108335583481053334),(1602,729669461565677620),(1603,208915598680155),(1604,3984933615818724737053),(1605,69519986951421555606069398),(1606,14631403698),(1607,1008892082800304153),(1608,2089071),(1611,7896030720147173081237),(1613,89471357796391453502808072),(1614,13134568224772871004201),(1615,10920711208807604494361),(1616,419240837358325359305714266051415610802180),(1618,3726508044407623983112),(1619,139104865493020),(1620,3136185209702173712409),(1621,1391667815899308068),(1622,2398342471100536168473),(1623,1531277205727518740),(1624,17113669695),(1625,1441187618846269481),(1626,14610312254268725903426),(1627,8006711184589094887577),(1628,195720251220004),(1629,3023157),(1630,16644579511),(1631,2031809),(1633,23576857594766550171230217),(1634,1441187618846138393),(1635,1261090910939324424),(1638,100617461162007),(1639,2515281263158786803703400460992540),(1640,193520556695584),(1641,801729803912790148),(1642,139100367978524),(1643,24696709168),(1644,1139516270988230684),(1645,139100368142364),(1646,153933775577095),(1647,18444864046566870888793636277804122116),(1648,1333091880732508165),(1650,1441205211435089949),(1651,12544222867120810532893),(1652,1603340847750127651),(1653,292760365736050705),(1654,1603350193733673045),(1655,105564659392553),(1656,1117009816449130645),(1657,1441292072853545001),(1658,140201961201748),(1659,3006759),(1660,1148524020133937302),(1661,119997251088368065554096134),(1662,1148524020133937318),(1663,453140763732585997735090208860),(1664,25692072022792768911081497),(1665,1333091880732483592),(1666,1062975419295498403),(1667,119686534126683053747281926),(1668,124259512541362),(1669,3726679198786791055389),(1671,564532698138107373520033136656),(1672,563017029738209300),(1673,193520556802127),(1674,1711436586065559629),(1675,1441187617906696224),(1678,1441187617638129681),(1679,4612235510914549817373),(1680,3568225410830828503389053222119651370225238022),(1681,15385039467768126275589),(1682,136904701575337),(1683,386269332112014665571836854288),(1684,139100770631708),(1685,1657385142790258733),(1686,12148170884),(1687,886468435639804847612737404950),(1689,229256563884091),(1690,3300661392367683694741657975685453377106477062),(1691,8117526774612627718277),(1692,1531270607113986067),(1693,309521885785522502704942096409),(1694,1715922041267961924),(1695,563003285439946777),(1696,124259512262803),(1697,100617461989524),(1699,1008912425845882908),(1700,563017030140534825),(1701,1062975421309026341),(1702,1387164214124453908),(1704,37783433354955438108090436),(1707,11364338350025655787540),(1708,169882935853115),(1709,4612235516959112183844),(1710,4612235513110821486633),(1711,563017031013466192),(1712,563017030409297956),(1713,15238159087667168165958),(1714,869296994811068444),(1715,463926292795531284),(1716,4612172457770047873065),(1717,4612235508165301149716),(1718,53337808842543589026274314754300477446),(1719,1764762774112797123438590556241924),(1720,887309743919513732),(1721,262469585527588075253608267780),(1722,100617462005910),(1723,1013430327178862752),(1724,9335079442972849905874),(1725,136903627808966),(1726,563009333559164957),(1727,11363649242107861958661),(1728,238047824478228),(1729,123709823844385),(1730,128108406833255),(1733,4612217496515839189062),(1734,3984951634066866995220),(1735,140200484659367),(1737,176480005865580),(1738,3023169),(1739,3984933604823407132697),(1740,1711436585126076507),(1741,1657385142521962537),(1742,972861642083934217),(1743,1540295950055694343),(1744,1441205211435089951),(1745,138550948839547),(1746,119860459159610),(1747,990910679572963476),(1748,1035913682041233436),(1749,6420228132309881241733),(1750,202864257794080),(1751,237708063293524588113074257929),(1752,1333101226581327897),(1753,14020912673430744506413),(1754,1891547581784653856),(1755,16711983273),(1756,4058747614812180889622),(1757,10367601642015057035286),(1758,1031448572636012581),(1760,176478999117872),(1761,16711950549),(1762,69787005302761323715306171338552754182),(1765,1603338098971418660),(1768,2089190),(1769,2398315447853034741785),(1770,229256563998828),(1771,454910295165706265),(1772,136904768757973),(1773,130307430383661),(1774,17114644673),(1775,3800484171886610382868),(1776,977398777151930452),(1777,140203169145015),(1779,194068164771872),(1780,202317522280496),(1781,6161676446911785771028),(1782,35667370426252419813392432),(1783,13208400242012121219159),(1784,1139527264494059564),(1785,13134568225872584024105),(1786,10330613559581013680153),(1787,15237542090120171896902),(1788,1531274456948449300),(1789,1139531116745236628),(1790,15237506057473788264470),(1791,195719848542285),(1792,990910679707459780),(1793,17047396505),(1794,35667370426252419813392452),(1795,12618104422856248696902),(1796,436900845264027673),(1797,193520556818464),(1798,208915598696540),(1799,20771337609745775615846075549136060422),(1800,25502392427),(1801,977366891314708508),(1802,1765463836863447070),(1803,1477237308465479688),(1804,1252017190694215701),(1805,3800470679781774852143),(1806,563017030409257008),(1807,262472306053458110236139733022),(1808,139104060399829),(1809,815249400096039045),(1810,8052879214241725106761782192553988),(1811,10920927384338698674214),(1813,136351724232836),(1814,1441205211434975257),(1815,208915598762029),(1816,77073374895958648399904816),(1817,1121517267924459668),(1818,3434420939639401343435736071774076892465905668),(1819,1044928033289469991),(1820,136904768676053),(1821,11953940565911115702281),(1822,104465886920851),(1823,13134568224770857803817),(1824,982954919004746136508650536964),(1825,13135468944696331903012),(1826,8412688192243150135444),(1827,1531279404348096532),(1828,13208400238163494576175),(1829,1026915278745280556),(1830,980554900165229981190756499462),(1831,7969817686545936883848),(1833,175926222757905),(1835,968391031162069145),(1836,855784545655709849),(1837,61146678544042320883858389470298701830),(1838,107606942218116409841975316),(1839,208915598762085),(1840,8043699249427864813717),(1841,8338788606713825362083),(1842,1139547061073256666),(1843,262473817026211139639362863110),(1844,163421989308510949497330778116),(1845,954846687443263509),(1846,109413689352324),(1848,1391681010508931092),(1849,65288193085858804929790084),(1850,127005875265686),(1851,1261037034869563397),(1852,10330613566178083414036),(1853,1441205211434950681),(1854,1603350193733672996),(1855,8264956589474239889504),(1856,106115154280476),(1857,66498890031626628634001542),(1858,1026926279700283441),(1860,954868685662224433),(1861,963875884916981809),(1862,6752301060730723270792),(1863,13134536697925339521029),(1864,1144013822497169554),(1865,14020646991842813911148),(1867,139103590588621),(1868,8560320691625230835845),(1869,8560081978854747472005),(1870,1044930232648343685),(1871,1044931881915957381),(1872,563017030543646756),(1873,1477256001236951120),(1874,37782732347147741695361046),(1875,4538362960727622598678),(1876,59651641914137059370634910753285062722),(1877,1148518522240229545),(1878,4612172460518826811417),(1879,1445724206037114900),(1880,12282380423),(1881,7785341243557791547526),(1882,7859263334438789087366),(1883,12581827941052992733254),(1884,77073374918479396524007511),(1885,140200014643334),(1887,11363649242107862163476),(1890,563009333559009305),(1891,12752183431),(1893,3800484190580992352281),(1894,17114644654),(1895,2924887),(1897,4612235513113439019053),(1898,100617260679327),(1899,65287639426802823352459300),(1900,980563363679120080605477978178),(1901,13023932792477858709526),(1902,1585320401322909713),(1904,968382783818195111),(1905,1135032457738616877),(1906,125908712857797),(1907,13135225789351465885749),(1908,563017031013466160),(1909,9150553443343755657348),(1910,1040457421293019305),(1911,574473397570256385799292502148),(1912,136353602519124),(1913,8560050448708412669991),(1914,1603336999258202117),(1915,180326417088580),(1916,15237542086271746752550),(1917,815249400431583365),(1918,13208620922791908909126),(1919,3394592769462940090388),(1920,6383334649110935617672),(1921,8032626513990533241755717719015430),(1923,9297974259800998035580),(1924,237708969987889299084955287558),(1925,119988322805682997972582406),(1926,4612235505416387403796),(1927,108203214751035348977229859),(1928,208915598680141),(1929,1711436584656314445),(1930,1031423832416788613),(1931,93546062451159088094922321490890741448934485527674884),(1932,11363649245406598373396),(1933,8449599694786998206597),(1934,123159933714528),(1935,12618104419006816624659),(1936,1878069770264682516),(1937,76473007690308537896304796),(1938,1477234008789426193),(1939,37782068178774002191540244),(1940,136903761911961),(1941,2398315446753187569689),(1942,1067479020399337635),(1943,176478864810032),(1944,136904634564776),(1945,1008898681950707761),(1946,810740296265924657),(1947,202864257908784),(1948,138555109965933),(1949,127006345191587),(1950,1391681011582804004),(1951,1950085029682266120),(1953,1540287703718486101),(1955,136904768659655),(1956,1135012122008674428),(1957,463926290513543213),(1958,123616244075262640916799494),(1959,196266785415204),(1960,90673421260580225223573545),(1961,2150185509078721655928410628833286),(1963,84631817960028649396895769),(1964,1117018613817319570),(1965,11806353092075116109849),(1966,1387137825308483604),(1967,824256599484997779),(1968,13578244930325231181865),(1969,170161455769596328516097280782108167839750),(1970,50583239565331),(1971,6087718304690961907720),(1972,100617461989397),(1973,139098757431340),(1974,136904634458325),(1975,436900845263855641),(1976,208915598884909),(1977,208915598516253),(1978,69823804835322751310135459),(1979,208915598581837),(1980,3434420939639644749683349256953638294986473476),(1981,20771398447066532342024390612902699014),(1982,12618104427804520800338),(1983,983017480915911197966488092676),(1984,1477237309136625732),(1985,3726679198786791055405),(1986,12544240880419607060505),(1987,1589806406750830624),(1988,139103053717532),(1989,8523427203480563409065),(1990,1117014211944939548),(1991,77072599961546025733398548),(1992,3579051192006268551197),(1993,995395581529194524),(1994,3579082717203660120096),(1995,121510330343571),(1996,1603346895064113193),(1997,7969754632302258978949),(1998,1031445275444158612),(1999,1657380194719637549),(2000,1121524415822856232),(2003,563017031013408848),(2004,99516809420947),(2005,169328347611155),(2006,2398279414107877933064),(2008,125358017388681),(2009,136354274648188),(2010,8264843975289668870229),(2012,140200283398255),(2013,8560329682332482404521),(2014,136354878636151),(2015,1144013822027309205),(2016,9371977406678926770308),(2018,119997251088368065553940484),(2019,1585320400853245984),(2022,1026915284315185189),(2023,2941209),(2024,9335119974268373672000),(2025,126458199982199),(2026,1035945573583085612),(2027,981896880899375238),(2030,1008923972261961824),(2033,1661854653530554376),(2034,118477608307068424572575750),(2035,815235099330445336),(2036,1116992224464355368),(2037,1035945572509343772),(2038,208915598630997),(2039,9335079445721628975314),(2040,1035945574925262912),(2041,7859128216003466666008),(2042,1441292072853569568),(2043,954831296360972316),(2044,136351588909084),(2045,571996911368631905544590999686),(2046,1116992225001382034),(2047,7969754636150751002769),(2049,102761830983068565259853837),(2050,1891572323883548720),(2051,963886876476629076),(2052,1035945576267440212),(2054,563017030409297940),(2055,169330495365139),(2057,1121515066686251110),(2058,815243902067245096),(2059,139652338999399),(2061,1026923526088982556),(2062,139653413519479),(2063,12544781312374891642900),(2064,139104864337964),(2065,12544231877068844466196),(2066,6494015113553259995281),(2067,626472923812681157563156430888),(2068,4645216558143371616924891262107782),(2069,887299847174111366),(2070,1441187617638162449),(2071,1612380482732597335),(2072,12618104422306761334854),(2073,8265100700813488201824),(2074,563017030409134097),(2075,1391679362986172466),(2076,8412688192238989238404),(2077,983017480915911195768740061190),(2078,119997251088368065889640454),(2079,2398292924906290225174),(2080,13208400242012389695558),(2081,8265100711259184210016),(2082,1955517018993930215432),(2083,16019927501525649010622472),(2085,118779396986073865080848388),(2086,229256563998821),(2087,69823841895464978548695174),(2089,9150409312211687325828),(2091,89070643503128),(2092,1387155418031357981),(2093,1387155418031431685),(2094,983017481616946023962465419270),(2095,7010564483312643784748),(2097,824258248953725061),(2098,1711563579859968036)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75c02c80f30325 0x14fc791419381fe 0x256407988cd01ae 0x66c1fe819317ce) (w 0x39c05d805b01fe 0x64e08b81490966 0x64c5f381bb12b1 0x2ec02d8149022e)) (q (w 0x298c0dd411781ce 0x2f5c0a48be712b2 0x16c05d80e7022e 0x3abc20240bb8252) (w 0x45e07988e081cf 0x45a0a4cb3b0809 0x2ec094805b17ae 0x1641f940bb9ba2))) (q (q (w 0x2ec08bc55103ae 0x18c4530405b80b6 0x1e0c41882f08177 0x4a602c87f10fd6) (w 0x35ba0c9ca1b0d69 0x6ee68182a304fa 0x18c45d7867b2019 0xbc62f2865e8487)) (q (w 0x340218ac05b0edd 0x21fc02c8c451ada 0x41402d89931356 0x3cc11c8ad6867b) (w 0x3ce02d88eb154e 0xc9446483c51215 0x164202840303ae 0x28ac2f943f380b6)))) (q (q (q (w 0x1de43bd8a1313fa 0x9dc6a180ed07e6 0x55451982610c26 0x27621f9c05b13c6) (w 0x407422183f319da 0x4a44a18bd713be 0x271c4c989ab10fe 0x4a602d89e3062a)) (q (w 0x23244ec8ecb13bd 0x27941e48db717ae 0xc544e389e30252 0x21844a1412980b6) (w 0xcac02c8c450efa 0x4a602d812911d6 0x359c1f9cdb713b1 0x4144f18bd713be))) (q (q (w 0xc544e381291252 0x3cc4f2431580b6 0x24a418a88eb067a 0x1a5a079c05b0252) (w 0x27442a786b5171a 0x15445b8412980b6 0x195422685f6862b 0xe2c13b828b13be)) (q (w 0x250c09b8b4913f2 0x1a0c3428349004a 0x2d7c0b48caf068a 0x41462387b7201e) (w 0x23241e48929018e 0x21fc09489e5022e 0x284c4f189931356 0x28644fe89f10ef2))))) (q (q (q (q (w 0x3f1c3be870d0ef6 0x16420287810fba 0x16c07989d103ca 0x9461a88ea804b) (w 0x9602d80f313a2 0x166036825b0085 0x2ce202dc6df0fad 0xe3a036ca9d1432)) (q (w 0x3902079c28707ea 0x3b8c33441178492 0x2382094c32518ce 0x9449a433d9b86) (w 0xe3c6e18938871f 0x91c58b4497927e 0x141e3528f70898b 0x14364fa877d1cf5))) (q (q (w 0x17de2bf856d11f5 0x18e41928da31651 0x3dfa300c941075e 0x1e84307c36d01e2) (w 0x154c2a1867f0d42 0x2984594885b13e2 0x39ec31c83250ef6 0x213c497861783ca)) (q (w 0x24344a088ef1266 0x125e24b88ef0c02 0x1dfc25287e313b5 0xc940a789388c03) (w 0x9449a86131bb2 0x404a0a7c6b90c4a 0x24d449c851f16b6 0x27d4502877d1cf6)))) (q (q (q (w 0x24ec1238a030ebe 0x24341db8959029e 0x1aac0cd88cf1f26 0x9424b893f0792) (w 0x2c9c2108b2e829f 0x53c47744979bb2 0x8b439484ee829f 0x1a3c2d38f9713aa)) (q (w 0x275431f8025136e 0x3ad43528c1504c2 0xd44096895906f6 0x944db8879075e) (w 0x144c7c58a428c43 0x40471a465f897e 0x288450181e107ae 0x1d8c0da840b13ce))) (q (q (w 0x20ac41b87650f06 0xd1c31c83250d5e 0x21dc5f389590d4a 0x1884492898b1346) (w 0x183a310c90713c2 0x1a8c5d0460f9042 0x188447346a78f42 0xbdc6834621829e)) (q (w 0x1d54205840305b2 0x36cc67d88370f06 0x378a36fc2470c7e 0x197c22386bf1dda) (w 0x1dfc3f188b48cbf 0x1ca64e687199cf6 0x14c418387c90ac5 0x7940128e0b16e2)))))) (q (q (q (q (q (w 0x1ca4315863b0edf 0x273473d87810fba 0x262c4d1819b0cbe 0x197e01289b70d56) (w 0x19ac238842b0ddd 0x1be4400865b0b96 0xb0c7fa81d103c2 0x2c5c16e82d9058e)) (q (w 0x28143f1877d064a 0x280c3af89f50ea6 0x27dc5f3862512b2 0x26dc4d188770336) (w 0x280a394c247004a 0x91c1db89590a1a 0x197c4ea8729139a 0x241c31083c9124a))) (q (q (w 0x2692286c14f11ce 0x3aac6a183410506 0xd06309835104c2 0x188648d8a690bf9) (w 0x18841238aad1d41 0x944d98bd7136a 0x944dc850d1b6e 0x63441183ce8c43)) (q (w 0x197e26184ef1dca 0xe162fe83d50709 0x91c2fecf3d0dbd 0x21b41928385123e) (w 0x273c4e48981133a 0x14343108db71b86 0x36547cf4385829e 0xe1236fce7b0c43)))) (q (q (q (w 0x18d44eb43858e32 0x14341c28db70c72 0x946e188dc870b 0x1a3c2ea84ee8e53) (w 0xd44096837b0eee 0x1ad429f8617119a 0x238473d877b1432 0x210c46a88d90e52)) (q (w 0x185e31c802511ba 0x1a9447083251651 0x23741d789591b86 0x185c471863f004a) (w 0x236419285fc8e53 0x238c31f884311aa 0x3f3439488cd0c2e 0x23a430b8729119a))) (q (q (w 0xe16286814f070a 0x46416785f70cbd 0x2e3c24c835d1d56 0x184c1a08e991c72) (w 0xf5482f434191fa 0x1a943c18ea1080a 0x3a4c4ac822d106e 0xebc1a8812d06f6)) (q (w 0x4e475245f79196 0x160c11b89f904fe 0x1e943d087391042 0x196432a842b084a) (w 0x110c6c587f30e0e 0x24142d48a7b11fe 0x23e447a88470c22 0x232c6e18901094a))))) (q (q (q (q (w 0x110c75245fd818e 0xe1c09b890504ee 0x1dea30bc38916f2 0xfbc20289591a66) (w 0x40bc482465f87aa 0x20ac7dd8e9f1426 0x1a9459486af0626 0xd641ae89590932)) (q (w 0x23fc5c7865f0c2e 0x17dc47685fd1c72 0x23f46e1890103ca 0x143446583411206) (w 0x5541fe8025029e 0x240c31883851212 0xe1448488cb0682 0x53c01283fd02aa))) (q (q (w 0x3d3c5ad43418a1a 0x246c4da8385848e 0xe144e545f79366 0x189438c89c9123e) (w 0x17dc2c08dc30d72 0x3ae22fbcbd7004a 0x1ae448088ff0c4a 0x370c53d80c70b52)) (q (w 0x23b448189050b02 0x36dc5eb85f711fa 0x17de5f38959004a 0x147c6ec85d709d1) (w 0x23843008e7a8bfb 0x236c19284c10bfa 0x189401288dd1d2e 0x3dd420e45fd8d72)))) (q (q (q (w 0x46409586890d1a 0xb0428f84971fde 0x39ec16c88e511c2 0x28143be832516b6) (w 0xdac3af89f50ea6 0x17f4471826d1f9a 0x16041a386b90c4a 0x237442288cb119a)) (q (w 0x2f9c1e489590bee 0x940a7850d0682 0x26c428a89bc8257 0x18e40c98e7a829f) (w 0x1a545d98d7a8327 0x1b7c4d843418a2a 0x946db8b951366 0x941a08934892f))) (q (q (w 0x110c2528e308a1b 0x24e449d83250b52 0x3f4c4778937127a 0xe3c5eb8dc31b6e) (w 0x1aea286c93f0a1a 0x233a2fbc4a510c6 0x32c103450d8a1a 0x1674285859f029a)) (q (w 0x14fc2ab89cd0a26 0x102c3bd8a190d6a 0xff40aa83250c72 0x12fc46281d7120e) (w 0x5364f08025136e 0x81e5618a251441 0x239c75581631d99 0x1f8c2fb416386a2))))))) (q (q (q (q (q (q (w 0x185e73d86018efe 0x5540b18729939a 0x14340a6832507fa 0x1ca20b1c9070256) (w 0x55419281630686 0x53401289b7120e 0xc2a0a6c12b0a1a 0xfbc57786bd01ca)) (q (w 0x207a0b1ca6707a2 0x9144f88a190c1e 0x18e42058f2b0ef6 0x5540b18925064a) (w 0x268c43b850d07fa 0x75c48388e71316 0x27840a6812b118a 0x13bc244843c82c7))) (q (q (w 0x27e2122c57313ee 0xb744f489eb00fe 0xb14163874f0fba 0x39ec546877b0f02) (w 0xc9431a8245139a 0x98412f80cf13aa 0x3ad41bd822d182a 0xec4533895917d2)) (q (w 0x21e443b815506a2 0x270c0eb898b1346 0x1afa122c025136e 0x2314483824513fe) (w 0x4ac473814d02c6 0x155c0c9414d8a1a 0x53424b88dc82c7 0x1afa0c9c02511fa)))) (q (q (q (w 0x358c3bc42458cbe 0x110c35f83d50802 0x36dc4d985a9064a 0x26d445d81d711fa) (w 0x2f5c0c99009135e 0x94095814d11ba 0xc2e0a68a7b0327 0x1a3a1a1c6311d89)) (q (w 0x2fa46a18eb5141e 0x10066db83510bf6 0x122646086df117d 0x247c07e80e91bbd) (w 0x122430b89cb1392 0x36043fd4489864a 0x1fcc70285ef0b82 0x129407e86bb0ca6))) (q (q (w 0x240447685a90886 0x23fc7ea89051206 0x2e3c20084891152 0x5545eb8db71b86) (w 0x5340c9850d0256 0x58c19e44018616 0x4ac453814d0326 0x29c20b1c4011196)) (q (w 0x350c137800d18ee 0x1a3a19ec35117d2 0x87c1148d4309c2 0x8a61a8801714e2) (w 0x12262e787770d1d 0x9bc006818f14e1 0x2fa46a18489067a 0xd4434b86990452))))) (q (q (q (q (w 0x236a0c7c84502aa 0x232c2fe8e970ad6 0x1df41928ff48453 0x8a47e6837313ea) (w 0x23a40c788cd01fa 0x229c46581d702c6 0x1434095830b0802 0x33fa095c14d0326)) (q (w 0x1f5a0a6c5570b52 0x17820b1cb711e42 0x1804716418f9dca 0x15c0a4815e8327) (w 0x3b5409b83d51e02 0x202c1418aa9168a 0x3b4097811b03ae 0x9641e2837b118a))) (q (q (w 0x52601289b706a2 0x34c29a81010e61 0x2b0c35782150c3a 0xe541cb8a211406) (w 0x1dec3b289f11432 0xd1c35284050ef2 0x154c2a18dc481a7 0x28841038b7b13ea)) (q (w 0xe6c10d82ca8453 0x20a425c85350c0a 0x27470886af0e96 0x27d419787651062) (w 0x28841038b7b0eb2 0xc2e1a386a5018e 0x3f42ab8f210391 0xf5c1ec830a8393)))) (q (q (q (w 0xcf6289859e8617 0x21dc16a80d30e55 0x524492898b1346 0x239c49f8a6913c2) (w 0x3dec35744018256 0x1df441883970806 0x81c3ac89f50eca 0x12261a386a51442)) (q (w 0x328425c82170e59 0x100c357831d1052 0x27d43bc882b1406 0x1a9406387690eca) (w 0x125e2448101068e 0x5fc0d9808d1d75 0x12240768497072e 0x25644e186a5068e))) (q (q (w 0x27342ba83b3067a 0x7440f081e5118a 0x29a420081cd03ae 0x4ac4f08149124a) (w 0x262c4d1887910ee 0x24fc01289b711ce 0x37c21e8b228293 0x1afc5e1820f001a)) (q (w 0xf744fb864712f6 0x288206fc3b50796 0x29a44cc877b13e2 0x3f44ac80df139a) (w 0xf2c49288c5076a 0x26dc0958149078e 0x12e40c440df804a 0x85c10a87170736)))))) (q (q (q (q (q (w 0xcbc3788ca10e2a 0x1e0c3b1840b06d6 0x31c41588370eca 0x152c6e24149868e) (w 0x81c5bd89f50aba 0x1dc20bfca2107b2 0x26ca107c31d065e 0x36dc122833d8c62)) (q (w 0x24d41e288bb03ae 0x8a2122c0251236 0x2f9c4ac80d307b2 0x25e4432899705aa) (w 0x26c40f2812b048a 0x9406f88dd172a 0xc2e18580d28803 0x265c16a8be712b2))) (q (q (w 0x4ac122897910ca 0x10044d780df11ba 0x62410c4489804a 0xbec37887150d92) (w 0x28145c485ef1dea 0x12ec25c87651426 0x288430287590ebe 0xecc4ac86a5068e)) (q (w 0x75c0e881e11176 0x26cc22185a90912 0x265c5eb8db7136a 0x914063897910ca) (w 0x26bc06f88dd0256 0x26e41c780250802 0x9646a14219804a 0xcbc3b184f8848b)))) (q (q (q (w 0x18c43898b29106e 0x21944cb8db71366 0x945ca89b112f2 0x79406983d707b2) (w 0x4ac16a8b951362 0x23744bc8865132e 0xd1c35280df004a 0x125c17a8ea48803)) (q (w 0x110c3438ad50972 0x36dc4da89b30b52 0x7440ab815d17ae 0x21944cb82d501a6) (w 0xd1c35280c712f2 0xecc4ac8401135e 0x2a1405683d51176 0x3c435f83f707ea))) (q (q (w 0x91448d8e6b0202 0x55409580df11ba 0x8641c7802501da 0x24820abc0251372) (w 0xd0c49d42198686 0xbd66db8939115a 0xbd21c7c55716e1 0x25046e1890d078a)) (q (w 0xbd606f81570256 0x256210cc6130431 0x1b847ab43f78d4a 0x8645b882bf0fc2) (w 0x208c2ab82e105be 0x247c07288ab191e 0xfbc57783b3124e 0x8660aa83ad06b2))))) (q (q (q (q (w 0x743ef83430fa1 0x139c097811b102a 0xb7e2fd8245078a 0x36dc49086311781) (w 0x1a946e1891f094a 0x1c4c6db892085c3 0xf54202877b1432 0x247c35281e505c2)) (q (w 0x8644ac82df124e 0xbd46e18a7b171e 0x37c0ab812b02aa 0x3a6420f8eee8433) (w 0x28f452742df84ba 0x46451082df13ea 0xb86352861301da 0x24bc49982291281))) (q (q (w 0x27d43be884f198a 0x5fa114c1e506da 0x55a0bfc0d301fa 0x33aa17ac0df0682) (w 0xecc0954401865e 0x29842c4820e8913 0x155c31881c901ce 0x22b44a0893b126e)) (q (w 0x22b2073c84f1266 0x1a7c49c80e701fa 0x37c0ab8dc3191e 0x864244839105ea) (w 0x3f42ab816281cf 0x323c45689411272 0x37c24480e70a3e 0x282a073c21902ae)))) (q (q (q (w 0x17bc25d8cc50cb2 0x20dc50987170f06 0x16a412482371056 0x160c81a87130886) (w 0x368c49b893d0c62 0x213c49989411276 0x184c1f880c7125e 0x55c28f86951a4a)) (q (w 0x39c4ac82f501be 0x18c05e41638432 0x1bb420580870efe 0x1e9461d882914ea) (w 0x384435785530a86 0xf5c1ec81491586 0x3f4043c10101e2 0x24dc0f2822901a6))) (q (q (w 0x24cc4a089391b46 0xfc40b1892f109e 0xb5417a80e712b2 0x62a05ec2190256) (w 0xd641f783ed16f2 0x5fa0b1c0bd01cf 0x22fc4c0899d10da 0x1744174418b991e)) (q (w 0x2ac2778339011a 0x894143868f0ada 0x29bc1ae80eb0032 0x3a6434f82df00e6) (w 0x23612e86130bc6 0x331465083d70f19 0x92411b87830ec6 0x40d43898583106e)))))))) (q (q (q (q (q (q (q (w 0x40cc04689c90c62 0x26044ce886d0316 0x4ac16a815510de 0x370c4ac86a5068e) (w 0xb8404640eb81be 0x184c74c807300a6 0x33144c6407384ba 0x1f743be883119a2)) (q (w 0x154c2a180471812 0x2f143ac876113ea 0x31c5bd8a21040e 0x62e0f286a5068e) (w 0x26fc75090350f4d 0x21a44cd897d1382 0x2de434586068393 0x8a6308820f8516))) (q (q (w 0x18c3be879508b1 0x343c61d840b0886 0x154c2a1882913a6 0x2b0c35787131c22) (w 0xb860f286a50292 0x2614604882b0e25 0x21d475288708913 0x136024804d0096)) (q (w 0x33444cf904d0fad 0x72402682e0892f 0xf541eb83d90452 0x31c1a38489088e) (w 0x13635281e5092e 0x34c3be870d19b9 0x122424b804d1332 0xd1c063819b00e6)))) (q (q (q (w 0x3c408081e50d4a 0x5545c780eb0316 0x4ac16a895901be 0x10dc77985f280e7) (w 0x14fc2a984ef1752 0x1a7c5618ea914de 0x5242de825d0c26 0xf5c1ec804d1b16)) (q (w 0x22f446180d31b52 0x2f5c459883f116e 0x404078807301fa 0x3ac0f2818b01da) (w 0x4ac16a80250d4a 0x5545c78959018e 0x46416f404d81be 0xe32039c613011a))) (q (q (w 0x1d6409b8a13205e 0x2361a38a210e22 0x385c13b8ef90f21 0x110c09b8159071a) (w 0x3bdc212876e81d7 0x37f43cc87dd0caa 0x52622187590ec2 0x1b4c0a481011c49)) (q (w 0x23407880eb0802 0xf5c1ec822913ba 0x269c1a380c707aa 0x12940f2887b131e) (w 0x158c33d8dfe81d7 0x1b3c36587c9072e 0x39dc5b8823701e2 0x1c343ee836b1442))))) (q (q (q (q (w 0x16243b289f1153a 0x1dec3be87810b0a 0x3ac4cc8e090ef2 0x5540cd807313ae) (w 0x21f44c78347004a 0x370c4e781e510f6 0xd7458f846c80e7 0xce423d40eb8d16)) (q (w 0x3ac1c483d517ea 0x97430985e31352 0xf545b740eb90fa 0x3ac4eb8bc5011a) (w 0x277407e8711026e 0x7940398bd7118e 0x111c02689cf138a 0x25641a382f5171e))) (q (q (w 0x86405e8dc302c6 0x37c0ab812b02aa 0x1ce5f388cf009b 0x37c28a8a7f1ed9) (w 0x12ac7bc408d82ae 0x29ac36688e11e06 0x3b408080f1046e 0x23341a38a2106d6)) (q (w 0x210c46a88d9202a 0x20dc3c18cc50ec6 0x238205ec6a50e26 0x2f44538b951d8a) (w 0x12fc04688e30322 0x55c09582d50a2a 0x23a4039895901be 0x2a4c5e6408d809a)))) (q (q (q (w 0x238464780bd8aae 0xb5480a8dc3114e 0x25640ab80df0256 0x3ae02688e900e6) (w 0xb545348d8301a5 0x210c46a88d90256 0x2334039895911d2 0x37c28f804d01d6)) (q (w 0x34a0a4c1570aea 0x23840f2830b010e 0x4ac16a819b0292 0x1a9442188d511b2) (w 0x23446f807312b2 0x13447480eb119a 0x229c0eb817e810f 0x256407588cd010e))) (q (q (w 0x235442188e900e6 0x4ac16a804d11b2 0x1afc1f78934809b 0x21e08180de80e7) (w 0x398435f85611aed 0x15cc28f83dd204e 0x2361e383cb108a 0xd1c0468f8f11c1)) (q (w 0x23344ac80fd119e 0xf2c45383c7076a 0x37c026808711ba 0x21e01281550256) (w 0x1402046c58d09fd 0xe1a069c413082a 0x19dc04440df86a2 0x298c63b40eb8402)))))) (q (q (q (q (q (w 0x87c11083868293 0x130c260819882af 0xa9c15480cc82c7 0x3ac45fa821f04de) (w 0x2d041e283890716 0x11a20bfc3510366 0x3ac4541838b043e 0x1a9431c89568317)) (q (w 0x6464b988f312da 0x1a9425283251c39 0x228c44d8887113a 0xa5c2f581910256) (w 0x6440a5852a8323 0x13bc40b84211506 0x8b412f824f09d6 0x6bc2f689ef1d6a))) (q (q (w 0xdec1e483c5034e 0xd441d78eab0bf6 0x9ba0a5c12d0776 0xdec1e281af1a6e) (w 0x15fc6464191825a 0xd440a581908393 0x19342468c8c8323 0x70c55542198196)) (q (w 0x10740208219041a 0xf241e281af035a 0xeec1a88d431d62 0x64426084c3025a) (w 0x27843528d3a8323 0x27344ea8959120e 0x6b64b88fe91142 0x7220d7c1c302a1)))) (q (q (q (w 0x334a0e4c56d06a2 0x6ca106c3511d62 0x95c20e42199682 0xa9e6ea873c8453) (w 0xfd44f785ed0359 0x52c137801702ae 0x10f4235847f02fe 0x3ac40e483bb090e)) (q (w 0x1041e283c9075e 0x6b6096835106f6 0x70c0a883f50bd9 0x9bc0c5801702ae) (w 0x11fc0bf814b034e 0x38cc243843d08d6 0xebc75881c9035a 0xd441bd8041078a))) (q (q (w 0x29248154041825a 0xdec02082570baa 0x1061a88eb1025a 0x6620a5c26b0451) (w 0x6440d980e5159a 0x13c41d78dc30a46 0x9bc01c84c1097e 0x130c0a58eb5078a)) (q (w 0x3ac40e4804109de 0x5fe096835106f6 0x7bc56680e50365 0x5440fd81b28317) (w 0x12fc295818b02c6 0x8640ba418b8986 0x5fc0c54191996e 0x9bc01a80390322))))) (q (q (q (q (w 0x130c0a58eb5078a 0x13bc260837b1d62 0x7241d7804109e2 0x32320bfc12d06a2) (w 0x29c40b98191011e 0x55c10f8bf50716 0x12fc26184c102fe 0xebc02084ef09e2)) (q (w 0xd440e4837b1d62 0xa242694041825a 0x23cc11e88d2811f 0x18fc595417f92da) (w 0x64629184828317 0x77c2a8805b16e1 0x6b61418f0080b7 0x2d5a0e4c323186d))) (q (q (w 0x145470041ef956a 0x866235864e83f7 0x8a64b986311e79 0x1ffc630825519dd) (w 0x8b40908119111e 0x139434a4289807a 0x1ae42e9868e85bf 0x184c16f80e101c6)) (q (w 0xde401e87ff04e6 0x325c49640e392e2 0x38415586990a2a 0xb7c35c40e1822a) (w 0x1ffc07182e701c2 0x25b2070c971007a 0x25cc1e9825d20ca 0x27d4502883101c2)))) (q (q (q (w 0x3b411683730ebe 0x1ffc08c83791222 0x2d6c4b740e1807a 0x25b47a3828501c7) (w 0x1d7c50288f304a2 0x934076822d06e6 0x25c41bc891101c2 0x25c430880e28233)) (q (w 0x8b41b9875f140a 0x25b412688f301da 0xde448880e104a2 0x138c35c40e18232) (w 0x8a41b940e38d1e 0x38c48880ed045a 0xf413882230442 0x3842de826d05ce))) (q (q (w 0x38c1e9411986f2 0x16dc12a82210bb2 0x48429187ff0d2a 0x25b41bc803d022a) (w 0x370c4b540e38232 0x1b7414488b116a2 0xdcc3b0875f167e 0x4644b680e3111e)) (q (w 0xde448880ed045a 0x3864b880e111a6 0x2292071c51d0d3d 0x310a08cc9bb004a) (w 0x25b40bf8427129a 0x8864798bd714c6 0x8a61a8830d192d 0x327a126ca631ba1))))))) (q (q (q (q (q (q (w 0x2df2138c8f319de 0x184c603428580ce 0xb7e1f7892c8513 0x102a170c35115f1) (w 0xd1c51642e783be 0xc2e32a904085eb 0x12fc34783551d05 0xf4e2f28dd0861b)) (q (w 0xf764fe8a191859 0x7643eb855b16e1 0x100607f855b07ba 0x2514209c3af1161) (w 0x1abc35a86a50aae 0x10563188b4d12d6 0x374223dc55119b1 0x12cc1e3847b0442))) (q (q (w 0x25ac34c851d12d2 0x20c420a422192ea 0x25a425984d50f5e 0x25cc2a786990a3a) (w 0x2d34213896b0442 0xc6c53a422192da 0x2fc44bf4415865a 0x25d4126822088f7)) (q (w 0x88450b89668443 0x100620088b08443 0x2e22142c2390509 0xd4464544839f9e) (w 0x123611c829c8913 0x259224bc14715dd 0x134e2eb86b71636 0x3a5c2698e2112c9)))) (q (q (q (w 0xcb415144d38d2a 0x9f42fa44e380ca 0x1a345b144e58cb2 0xe2a27cc51d1662) (w 0x143634684b117be 0x160c55686830fd9 0x25141db88b08a57 0xdac1b9834701fa)) (q (w 0x15760338ca48a97 0x271c4f1834111d5 0x158601280871376 0x190416e84750b95) (w 0x106420e84e888eb 0x217c00d80110032 0x15ce7e888f28ac7 0x3dcc53a898d03b5))) (q (q (w 0x14aa0edce1117b2 0x30322e0c6310482 0x2c5a2e8c3570236 0x2d9a2e9cb89142a) (w 0x12ec25c8d731cce 0x178e31f8abc8bab 0x1c022fdc0331ce5 0xf9c52845e38bc6)) (q (w 0x183e2ab8bf28bfb 0xc8c1b88a8b05b9 0x8ec4fc46178472 0x3fb43d0422f845e) (w 0x3eaa11dce2f0c86 0xb7c35f464381e2 0x411216fc94512ea 0x8e42a5464d83b2))))) (q (q (q (q (w 0x223c11c8c53111e 0x160c4b9464f8646 0x18d411c86830c9e 0x1d8c59a82de8b07) (w 0x18d42c18c9d0fe2 0x45e08b8cfa8b07 0x286454e823d0315 0x193e7968d048317)) (q (w 0x50c1ae8b9b0f1d 0xa0c812878e8cbf 0x37444ef46cb86b6 0x50c64183888dbf) (w 0x3002376c351002e 0x5c63b47158226 0x7be0f78c428e53 0x2582396c3230f45))) (q (q (w 0x252c69047318c72 0x1dde1a3839a8edf 0x1e367168b3b1cf1 0xcac71647a38656) (w 0x1eb631c8d688f4f 0xb9a3e4c6a31a21 0x5c455847df8656 0x383c56147ed8cee)) (q (w 0xe3a400c3d907ae 0xc41b8438f83be 0x2dc240fc431005e 0x1f5c5b848299bce) (w 0x91c31a8a309087 0x32446cd4847945a 0x216e2d687a0909f 0x1d8c42fca9d108d)))) (q (q (q (w 0x3dcc4f8885a90c3 0x196a42dcbd91c22 0x91c0f7465b99ee 0x2c345e7888090c7) (w 0x29404f805300a2 0x2882434c851014e 0x1e0c3b184050f86 0x2162027c04f00a2)) (q (w 0x2d3482b80251826 0x1f0e029801500a2 0x1dfc427c7e3109d 0xe341ea8c4510b3) (w 0x21d6428805100a6 0x21ac3cd84271f01 0x285c27c804f0fee 0x2c0098087107a))) (q (q (w 0xe341ea8869002a 0x2f5c36f805100a6 0x21146db887300aa 0x1ffc43a887910a2) (w 0x4c428820d109a 0x2a12027c00b002a 0x13c43787c31b86 0x214405380a5013e)) (q (w 0x2c009879f10f2 0xf9c763404f802a 0x2c009804f0f3e 0x199a005c851002a) (w 0x4046bf40138c62 0x13e2a38df8802b 0x1352028c7e3181d 0x153c57f80539126)))))) (q (q (q (q (q (w 0x298c36f4055884e 0x2962f28618813f 0x1852053c5e50891 0x16d436f420d8bca) (w 0x13e62f285ba8893 0x1b7a2dac5f90dbd 0x181c36f45bb8c06 0xa562f282948bf3)) (q (w 0x1b7a301c6110dbd 0xa2c36f46078c1a 0x16e62dc86de8517 0x1b7a306c65d0dbd) (w 0xa3c36f45ff8bfe 0xa4614886de851f 0x1b7a308ca7f0dbd 0x31ec36f461597ba))) (q (q (w 0x197658e86de8c33 0x1b7a149c2930dbd 0x2b6436f47c397ae 0x21162f28ddc907b) (w 0x1b7a426cfa10dbd 0x182c36f48519e76 0x21a657986de8c17 0x1b7a435ca090dbd)) (q (w 0x2fac36f481b9036 0x21ce2f28fea90df 0x3ef243acfbb0dbd 0x17947f848798bca) (w 0x220660586de90fb 0x1b7a449ca890dbd 0x2bac36f48af9cea 0x230e63586de916f)))) (q (q (q (w 0x1b7a46acac90dbd 0xae436f4305860a 0x236e77686de8573 0x1b7a472cd250dbd) (w 0x3fec36f48f996f2 0x241682786de91f7 0x8ca107c20f0dbd 0x179411442338bca)) (q (w 0x12262f284888453 0x1bb2047c08f0dbd 0x179439446df8bca 0x17962f28f308ddb) (w 0x109c3188b8500a9 0x2e7440b40558a9e 0x1ca600580ed01fa 0x1262491cc691011))) (q (q (w 0xf2c03381e5208e 0x205c28f8131003a 0x21c3fb87290ac6 0xd8c51d87ff004a) (w 0x11b43fe880b0d1e 0x1aac20e841f08d2 0x3f5a098c00b02aa 0x943fb881706ee)) (q (w 0x11b409883bd0ffe 0x334a098c00b08d2 0x8dc78b43639a5a 0x1ad41b580150d46) (w 0x190c6d98afd0d62 0x31a46d240159cbe 0x81c4918da486ef 0x13b42b180ed0a7e))))) (q (q (q (q (w 0x107c234841908da 0x2c01287f7083a 0x1ca60f288428933 0x1ad43e88dbd06d5) (w 0x27c450c801515fa 0x11420784190e52 0x147c00e841f08de 0x202c01287f70932)) (q (w 0xd1c1bb40158016 0x205c0768bc51012 0x79403380150a7e 0x13424c851f003a) (w 0x11a4236880b0f3e 0x943fb841d083e 0x1ff200ac00b0d56 0x56005801506c6))) (q (q (w 0x366a022c00b06c5 0x37d4329870f0fc6 0x4c45e88f890d76 0x1143fe880918d2) (w 0x107420f879f010e 0x943fb8015102a 0x12463140158016 0x1262918176808b)) (q (w 0x4c622486070bbd 0xd8e085855b1dfd 0x2b8a055c00b0155 0x2c57a43778016) (w 0x11be0058bf4881f 0x1072234c00b08d1 0x2c236441d8016 0x107e005841e88db)))) (q (q (q (w 0x334a20cc00b0831 0x2c5da44998016 0x1976005865c8e53 0x3aca404c00b1ae1) (w 0x2c5fe48178016 0x126e005849a9247 0x21a2495c00b17d1 0x2c43548698016)) (q (w 0x19de005867690d7 0x3ad2449c00b1125 0x2c47d492f8016 0x24ce0058e8291f7) (w 0x241249ec00b2051 0x2c27349058016 0x2536005902a89cf 0xc322f6c00b0bd9))) (q (q (w 0x2c0a5430d8016 0x3ae00580ea8297 0x34ba005c00b0fd9 0x1c243f6c2751426) (w 0xe1c09b827702ce 0x2efa4abc3511496 0x1d8c17a496f80c6 0x2fbc7678b6492fb)) (q (w 0x105a4bfc4430d22 0x274220bcd39021a 0x944c4c96b168e 0x13d42d68c109343) (w 0x191c0f444f58ec6 0x26d636e8db0934b 0x8e47ae89c18ebe 0x226c4b5812b01fa))))))))) (q (q (q (q (q (q (q (q (w 0x24041db88bf142e 0x274454d89d1076a 0x2724178809e9397 0x1aec35f83110aba) (w 0x2d1c4b5812b063e 0x226c4e585eb1202 0x4ae4e889cf142e 0x157614b8f330ab9)) (q (w 0x21c2ae89a51391 0x17ac09583c112d6 0x274450b889b1396 0x211404f412b939e) (w 0x163403288268abb 0x140427282a5037e 0x9d450986dd09fa 0x21b44ce87590ebe))) (q (q (w 0x280c39548278886 0x26f425988270e57 0x274411c893916a6 0x14bc012889b018e) (w 0x269619286451e3a 0x43413d8065105d 0x37e454b82a5037e 0x1b7427e850109ca)) (q (w 0x209c13a8a131446 0x1cac3ac87610ebe 0x3d9425984431272 0xc7c11c8b53137a) (w 0x23844d286b90a7e 0x2744012889b1b6e 0x9ee4d8809f018e 0x24e2413c2471955)))) (q (q (q (w 0x91c4e888270e56 0x26244e7827b1392 0x2d5a13dc12b1362 0x26f42d484431d6e) (w 0x36dc5a987c31392 0x1a0480f86b88e57 0x109c2e585c70c4a 0x1d843af8a23140a)) (q (w 0x20be085824120b2 0x35c5a984b31379 0xed435c85eb0a7e 0x238441789c90c8e) (w 0x19e445f810b0e56 0x274444d827b1202 0x273c0638989004a 0x2aa095c12b1362))) (q (q (w 0x19e66d5827b828a 0x1032246c3230919 0x4ac4e6472b982e 0x24e45f389d08257) (w 0x26746508724905f 0x1012392c86d1302 0x1a3a0e7c3d9039e 0xdda202c5b906b6)) (q (w 0x1a3433b81ff07c6 0x262660b837687c7 0x3c524d2c3511271 0x112434749cb86a2) (w 0x276e5768b6093a7 0x310a4eec6971399 0xef448f49df847a 0x247a4f7c9cf0256))))) (q (q (q (q (w 0x27de4e7812b078e 0xf2416e819f117d 0x1fbc3aa8a2309aa 0x8f44ef81ef0fe2) (w 0x27dc48083250c6a 0x273c5a989bd0966 0x226c095891f084e 0x27344f7896b004a)) (q (w 0x27ec08188e093f7 0x27244e689d11362 0x27ee14b80868207 0x24e45ba8ccd16d1) (w 0x238411e83c9191e 0x40c50b889b13f6 0x247c4fb8901064a 0x25ac4e889cf0256))) (q (q (w 0x40e4e489cd13de 0x40c4e6824d13a1 0x54419f840c8207 0x5241468017035e) (w 0x27441f38a4b01be 0x31cc6da412b8772 0x255c1ea8f330293 0x25ac4e88041191e)) (q (w 0x238449c80670256 0x110c28a8fdd02aa 0x4ae2668699029e 0x4aa0d7c9fb13a1) (w 0x52c537412b9b6e 0x4ac04f433f8986 0x36c40c5873c8257 0x27be0338840939f)))) (q (q (q (w 0x6741618d6f02c1 0xb6416e8ce9033e 0x2a740368b3f18b6 0x27bc39e87430e9e) (w 0xe941dd85eb117e 0x240419189cf12d6 0x26044ce801f04ca 0x8b403381030c62)) (q (w 0x3ccc506406d86f6 0xee41e2896b191e 0xdec116806d04de 0x19c09589c92086) (w 0x220449c406d91c2 0x53c0aa860300da 0x1a5c4d28515099a 0x325c277406d8d32))) (q (q (w 0x9dc21082750a1a 0x174c46b87e70a7e 0x18fc11e87010bc6 0xee42f589010d4a) (w 0x3f742d48103074a 0x1e5a0b0c3510886 0x59c066870f093a 0xb94132813700ee)) (q (w 0x120a03bc1550912 0x3b464b816904ee 0xf44189807706f6 0xf5423783ef0292) (w 0x1041048c8f12ae 0xd440b0896b13a2 0x1aac14b893900ce 0x14547ee81550206)))))) (q (q (q (q (q (w 0x1b4221812b1392 0x1de2668699029e 0x5548218a671271 0x1a6403b88e10a2a) (w 0x274413b8cfc8293 0xd446a1822d0ba6 0x240431f81491272 0x23840d7896b0772)) (q (w 0x1b434c814f00ee 0x40c266812b1392 0x1de2ad8ed280db 0x4ae35283a512b1) (w 0x1b603689a11361 0x24e40a4c1430911 0x98404f806d1136 0xf420b0c26b003a))) (q (q (w 0x50c2fe865f15de 0x40c35582591cfe 0xdd41bc806d1136 0x5844e889390bca) (w 0x26c403b88be833b 0x82650b83bb0256 0x26c429184c31c89 0xeb42f586a51ac2)) (q (w 0x8b4081826f003a 0x226c0b089c906f2 0x824081426b80da 0x4a2104c06d1136) (w 0x114440284031962 0x2744104896b0316 0x9ac13289010646 0x272408186ab11c2)))) (q (q (q (w 0x3a4c7da416182c2 0x6743e181608413 0x48c6a1893882c3 0x1b444d8fa9003a) (w 0x82435a401d82c2 0x67614b85e482c3 0x26f20b0c1610205 0x3b4786820996a6)) (q (w 0x95c1bd811f117e 0x1b444d8355033a 0x2e92135c01d0206 0x24045f988310f5e) (w 0x9ac3528959075a 0x3b408f88bf0ab6 0x40c0ce825706f6 0x741aa806d1136))) (q (q (w 0x9ae50b89b0833b 0x676036889b033a 0x18c42d48baf0411 0x1b444d81031392) (w 0x184c43342099362 0x3b400782090b6e 0x238473f837b024e 0x741aa8017033a)) (q (w 0x2d820cec06d1136 0x3b43f5837b045a 0x18c40b082431062 0x27c4de89b11392) (w 0xd540818b53142e 0x674036889b003a 0x1b636d8370803b 0x17ea0b0c67b0be5))))) (q (q (q (q (w 0x3ca4461419d828a 0xc8c63042098c22 0xb960858f268487 0x13143e1824311c1) (w 0x226c3af86dd140a 0x90e12381030c72 0x91c08186390a55 0x2e8c2ff84ae86eb)) (q (w 0xd14342895314be 0xdac55682f5029e 0x31c3f389d10f6e 0x3a408186391136) (w 0x3920a7c243108e 0x26c44118aef0a2a 0x2cd43db82c112a6 0x1cf43a789f105b2))) (q (q (w 0x23841918c6113a2 0x226c0a789c90c26 0x277407481030c72 0x3a648089cd1272) (w 0x14aa0a7c6991399 0x3a40a74243848e 0x53e1ba890081d3 0x3a9a1bac35914bd)) (q (w 0xb3c05a44838886 0x1124148828f18d2 0x297c09b82770906 0x1a944a9835915de) (w 0x387a05ac9bd0206 0x16c4381804f08e6 0x2bbc4a983470e2e 0xc2c2808137037e)))) (q (q (q (w 0x1ebc04f84431e86 0x20ac41882751426 0x26f425980b50d5e 0x31c4ce898110da) (w 0x18e4074893902aa 0x53c4e481031202 0x2d4c13584cd13a2 0x18fc121404f81d2)) (q (w 0x13e02789cc816b 0x2732020c04113a1 0x53e48f80e9803a 0x1c4c081404f809e) (w 0x9ae1ae8f5e8487 0x1e3a241c22505d1 0xe7470c448980e2 0x309c38282150dae))) (q (q (w 0xc1c4fc872f0d0e 0x38447f68f771752 0x3e41a380c70d4a 0x1c0a1cec4b3021a) (w 0x1e0c5f785b1036a 0x20dc3b282750e2e 0x110c259839d1056 0x1a6c4d8851d137a)) (q (w 0x26744c0886d14ba 0x40c06386a51136 0xe7600e891f068e 0x1c5c3f5830b0ba9) (w 0xb411b84431426 0x16a44de882b1062 0x27245a982431d42 0x2674436839d0c26))))))) (q (q (q (q (q (q (w 0xd1c08180c70d4a 0x1f0c4a9801d123e 0xe764e681af1136 0x148c2108a951361) (w 0x2d4c34f8289137a 0x1abc12186251392 0x1d844fa8a231062 0x247c4a986a51442)) (q (w 0x226c4e68103003a 0x90e1ce804f035e 0x3c321cec14315dd 0x12cc08582e50cfe) (w 0x12be6bd89bc85cb 0x22412180e71271 0x31c1fe81af1136 0x25aa044c0e9123e))) (q (q (w 0x13c04480e7877e 0x90e1d3804e835f 0x1d5a044c08912d6 0x2e241858e7d1ea6) (w 0x12e425d8a13140a 0x288430287590ebe 0x1f0c07e85a90886 0xd8c4d88a171136)) (q (w 0x6bc45f899d10da 0x31c0818db71392 0x273400e891f068e 0x28821b1c08912a6) (w 0x42c21384dd1472 0x26f453d89b10ab6 0x6bc45f810306c6 0x7448f808912a6)))) (q (q (q (w 0x2264e68db71392 0x109c26d86810ead 0x19ec5028756835f 0x5bc55843638f62) (w 0x1caa0b7c677050e 0xccc055452b80e2 0x2ec403645e38672 0x13c01280e680db)) (q (w 0xd1c352875d117e 0x40c4d880e9123e 0xb546a3896a81cf 0x403c78545fb809e) (w 0x3d0c64d45fd9406 0x102c37c858d0166 0x1b743be81b51966 0x1d7c4fa876504ea))) (q (q (w 0x1cdc3e685fd0eb2 0x1a943d087a50f0a 0x187c77440b3868e 0x2cc70886291056) (w 0x21b45a989bd0966 0x2384063899d1302 0x39c44d85fb0112 0x247c1a386a50eba)) (q (w 0x2ce08189b101d2 0x2d4c29b8f431379 0x2461c85b30736 0x1d8c6598a030462) (w 0x3e43b282750f06 0x20444158837021a 0x151c7f684b5040e 0xb544c0886d08ca))))) (q (q (q (q (w 0x23846ae80c7009e 0x39c44d85fb0112 0x247c1a386a50eba 0x2608189b101d2) (w 0x6d46598f091725 0x20ac41b87650f06 0x18dc7bb855914c2 0x21b42fd80090166)) (q (w 0x22447089b10eba 0x1a94074891f068e 0x17ec79980e70206 0x26c4044875d139a) (w 0x247c1a381030d4a 0x90c4a9400981d2 0x1c9a073c0090167 0x138c14e82e51e16))) (q (q (w 0x3114205900f036e 0x21b43c187630e8a 0x22479988e11302 0x26f4081801d123e) (w 0x226c1c38277092e 0x26c4073896b004a 0x244a9835907de 0x232074c9d1139a)) (q (w 0xa72046c4b3036e 0x27c439f900f1e16 0x21b4622877b0efa 0x9dc0448f3311c2) (w 0x254c1ac83ef070e 0x38443d089d10012 0x3a441b8fed1eee 0x40c4e6801d123e)))) (q (q (q (w 0x26744d880e712d6 0x4347e241b59302 0x403c121cc2b1e16 0x234205877b13e2) (w 0x1e8418387cf036a 0x20dc7f68f771c22 0x26f409b80e90f82 0x21b449c849715de)) (q (w 0x254c470899d1302 0x22479989d10012 0x31c4d880251136 0x40c4e6801d123e) (w 0x216a004c0e712d6 0x20dc0ed401d9432 0x1dec65981cf09ea 0x22fc0a7801d803a))) (q (q (w 0x23844ce898110da 0x40c41789530112 0x1060208008811b 0x39e1a386a51ec5) (w 0x1ddc28280d11871 0x14d429985310886 0x38cc30c86d1137a 0x14fc3128637139a)) (q (w 0x3b4016822d0462 0x280c70886b10d5e 0x9d44f88a191442 0xb543bc877b0eca) (w 0x66c00484cd009e 0xd1c6ae89c9018e 0x247c07383d70d4a 0x238449c808d0082)))))) (q (q (q (q (q (w 0x26044ce81030112 0x346417895310da 0x1d4074c52302f9 0x177437e8437014a) (w 0xb2c2d387490bc2 0x14cc44d87770dfe 0x1b440568d1d0a6a 0x8c431286370e4a)) (q (w 0x1abc076802d045a 0x28845018e110d62 0xb544f887671432 0x31c0cd84cd009e) (w 0x1a941a38d5d1392 0x39c1ec83d70012 0x24e40468041123e 0x21b44c0899d11c2))) (q (q (w 0x3ccc068840b039a 0x40c41789530112 0x34746328504829f 0x186439289bd0886) (w 0xb411682311c66 0x21b45108a0301da 0x133404488e11302 0x19ba0dac009018e)) (q (w 0x27405c84e30bce 0xb2c3a4874b0dfa 0x1d9438b87770436 0x14cc29881b50eb2) (w 0x189431b86d10a6a 0x384435886af0a7e 0x24266804f05aa 0x35744e480c70336)))) (q (q (q (w 0xf641eb86a5068e 0x21b44c0899d01ce 0x1ee479980d10816 0x53c4e688050e7a) (w 0x254c0468041123e 0x2244708939105e 0x179c38b41b58206 0x148c06a866f0c22)) (q (w 0x2e444d810f09c6 0xb411887251a3a 0x20dc3b18a211406 0x20144e681b51056) (w 0x344205814f0e7a 0x272407383d707b2 0x247c06383471aba 0x1a94046819b0082))) (q (q (w 0x3ccc49c882f12a6 0x40c4ce898110da 0x24266808911c2 0x25ac1df804e8083) (w 0x2732046c8bf0082 0x23407e889b142e 0x17e2046ca210012 0x199413b84550882)) (q (w 0x226c0338c610542 0x8b441e8a5d0842 0x2422486190c0e 0x2e604488e10c4a) (w 0x199470b8a7b1379 0x19c05c800918c2 0x22068c08911c2 0x12a40dd40d5895e))))) (q (q (q (q (w 0x35cc70b85010cca 0x8fc11880d50886 0x2604436806701a2 0x40c31b80c7133a) (w 0x2e4053808911c2 0x2e450b889a8173 0x20c470886af139a 0x27d413a87990dba)) (q (w 0x2343ac87610ebe 0x1a941a38d5d1392 0x40c004808911c2 0x26020896b0166) (w 0x247a044ca9d166d 0x1044b580090772 0x17044f24009809e 0x13e11c8fac8083))) (q (q (w 0x23624f85530b35 0x181c47585c113b1 0x182447440b38c06 0x17ba05cc9d712b6) (w 0x26aa068c491092a 0x1a0406840d587a6 0x1e4413a8a1309fa 0x1244247806708b2)) (q (w 0x109c70240d18926 0x1254248848f0b52 0x18c42d487f281cf 0x123c309899f0207) (w 0x335a0a7c4950922 0x21720dac32b1b5a 0x266c004854f0966 0x39e073899e839f)))) (q (q (q (w 0x123c28e8525039d 0x1f0a0e7c4930922 0x12cc4a441db81aa 0xb962ff83868437) (w 0x2d4c4cb821b1335 0x1a5c303899f142e 0x124c248848f018e 0x1a141b5430781aa)) (q (w 0x1e6c13a876309fa 0x244cd89910f22 0x375c4cb8dc314f6 0x22542498491018e) (w 0x27c4cf8241060e 0x268c0ed88d901aa 0x7f60fe800883b7 0x22183c51f0011))) (q (q (w 0x149400444418a32 0x1196290800888ab 0x22257c57b0011 0x15d400441f783ee) (w 0x13d62bb800889c7 0x2227ec5790011 0x12b400445058ae2 0x146628d8008895b)) (q (w 0x22289c5130011 0x159400442038406 0x147e2b380088a37 0x22290c5690011) (w 0x8040044205840a 0x14962d280088403 0x22299c59d0011 0x168400445378b3e)))))))) (q (q (q (q (q (q (w 0x262d180088ab3 0x149a105c5910415 0x28c07545278b22 0xfe631a83f881d7) (w 0x180a2b2c6911ef9 0x31c302414f829e 0x15a60258e688acf 0x35722b8c1db0b55)) (q (w 0x27c68745758d4a 0x27ec0da88d88aef 0xf2469381d71356 0x26c04c845d08c2) (w 0xef44b18463012e 0x2c1a0dac1db122e 0x267c4cd85510966 0x27c5a9899708aa))) (q (q (w 0x123c4d18a170d32 0x11841e48d270922 0x25c04d809908ba 0x22540ed891708c6) (w 0x123c10d41b5836a 0x6d20edc4930922 0x115434c40d581aa 0x86e2208698836b)) (q (w 0x14ca249c31105e1 0x1a62065c5370196 0x123c7d34579860e 0x19cc06a89a7092a) (w 0x1a4453d8a5a8af7 0x117404d8099012e 0x27c4d1846308c2 0x26404b857b1a1e)))) (q (q (q (w 0x118c230845d0136 0x29ec4d1457b9346 0x164650b89a28b1b 0x1e544cf88070025) (w 0x19c06884590c0e 0x1244247814f11b2 0x268c06a89a7092a 0x22542c6899b0af6)) (q (w 0x4e4d186970b22 0x34444a81cf0d31 0x4c4cb80d5134e 0x1f0c6db80e681a3) (w 0x1c1a073c013132e 0x76c21386750c62 0x4c4cb8491091e 0x344a0a7c0d5134e))) (q (q (w 0x4c4cb854f14b2 0x73e33980d5134e 0x266c348814f0aed 0x25c0e786990882) (w 0x118422e809b0132 0x86c52d41cf88c6 0x26c04c8097029e 0x53e231846108ba)) (q (w 0x1a64068844114b5 0x117404d8099012e 0x15dc0e7846308c2 0x26c04c8097029e) (w 0x2364231846108ba 0x225204bc1cf01ce 0x14a422c8b5300ce 0x1f543ec82750f2a))))) (q (q (q (q (w 0x236404b854f1a26 0x269c248848f01ce 0x73c009899701aa 0x25e1308fa88027) (w 0x3062009c0131345 0xc5c33740998a32 0x94479409b8cb2 0x9444540d1910e)) (q (w 0x47c1e280d081ab 0x53e29d868e81cf 0xc8c11c8c531eb9 0xe240a1881a839f) (w 0x87e10f829483b7 0x2ea218bc0130ee1 0x4c369445d8026 0x118e00987a088c3))) (q (q (w 0x1bc204ec0130139 0x4c37a448f8026 0x125600986f88923 0x1e12294c0130f49) (w 0x4c3ce453b8026 0x15ee0098c208aef 0x1b421b4c01306d1 0x4c53a458d8026)) (q (w 0x134600984d08b23 0xffa2cec0131add 0x4c2c543ff8026 0x167e0098d728b17) (w 0x32822d0c0130ddd 0x4c4c645a38026 0x16ae0098c7c8b4b 0x3b62176c01305d9)))) (q (q (q (w 0x4c78145b38026 0xcc600983308bcf 0x3d322fdc0131821 0x4c66145fd8026) (w 0x18660098dae8c0b 0x27e230fc0131fc9 0x4c0dd46738026 0x19d60098cce8377)) (q (w 0x1052117c013045d 0x4c65a44158026 0x8ee009823a8cf7 0x1752343c0131701) (w 0x4c3b745d58026 0x1b4e00988008da3 0x7220bc013082d 0x4c353401d8026))) (q (q (w 0x1a9e0a18d748027 0x12ec2c486cd08c1 0x385c280850300ba 0x110c25287990f7e) (w 0x1b6e0da89b68daf 0x118a186c9050619 0xd4434746ef8f12 0x1a3c2648c8c8de3)) (q (w 0x318462889908993 0xc941ea8f908deb 0x26ec1bd816d1496 0xf2446481b5142e) (w 0x1be61a883c71216 0x95c13081490f3d 0x284c0b041499396 0xe2c3d582771e1a)))))) (q (q (w 0x5b44f28ba71192 0xdec37c80ed023e 0x405c25984430292 0x6d434c851d138e) (w 0x8241a88a171376 0x58607e81ce8293 0x73e11c83230de9 0x22ea0cec0a10339)) (q (w 0x61c1cb42098792 0x181405783d90af6 0x38fc23a80270586 0x28145e482d905ba) (w 0x1d7c3b286dd0ea6 0x2ab430483470eb2 0xaf8482 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(4,118761215754336),(5,8006756223334684565657),(8,14631403653),(9,119697676230352541602906178),(10,729663412841750553),(12,14631403667),(13,14631403683),(14,309504959495711181206230114310),(18,5704785945),(20,6085386449600359341903236829511696),(25,972865490711134341),(27,8412688192243149996169),(32,1144052850595635241),(34,25994340245071138465660932),(36,9187437903399185727636),(38,1148556447806980121),(39,2398315445104255696904),(40,1914170042116341808),(41,37178453904783913989587012),(42,68726255525973),(44,59243748495756043683463301),(45,3726679198786790916125),(52,9740061028098951421956),(53,7969952794534355280005),(54,37782916814591226429079572),(57,140201961152596),(58,92368641532036),(59,4612235513112968929309),(60,92369178460297),(65,2068993960362527685788170719436804),(66,263423613822098648064228874757448870350895880211578884),(67,140192094945305),(68,1878068671827189796),(70,1585335794821341216),(71,9408857408767146664038),(73,66498483964537087903080581),(75,1031423831812808851),(76,968382783817982048),(77,1657381293090267181),(78,1823983139865886726),(79,16711983206),(82,136355079585895),(83,1630311),(85,11678236816),(87,17946626629894065510107665866214940700),(89,9372067513853161553973),(90,68726255165485),(91,1585320401456996369),(92,93096586296262576963551285),(93,4612140932571649671200),(94,563003283694944285),(99,974901),(101,120960775757920),(104,864785696656367660),(105,1540295949585768470),(106,100065759371329),(107,3394583760614820585492),(109,130869245464505973024653331),(111,104465887043750),(112,959372284820365376),(113,1121522215726424217),(114,117658147291287),(115,7084364962158684577836),(116,9187437903399185711240),(117,1144002826306986102),(121,9408663734191960432790),(129,37783285790011147801985094),(135,1703885825068828578298268649308164),(139,983017482207241834319828893702),(140,139652205051969),(148,13577938670708035428397),(149,106115019808891),(152,1121522214451314790),(158,1252017190694215698),(159,563000536325292077),(160,64382199801014222205427859),(164,76775977055502592080289857),(165,1031440325292630162),(166,3712129136497344493446958703976477),(167,124259512238235),(168,963857191877664914),(169,534854781218009700555769921681),(171,104465886912675),(176,238715522013962265),(177,959382731590189211),(183,58337423097463289532391577),(191,8412580083309285474341),(197,1878069770868596777),(199,8707894651365021622436),(200,75264044945690457300697220),(201,1148471235655893017),(206,7969817690944050552985),(210,12544348967910376710169),(214,6752287546632903573640),(215,107606942294677603977175060),(218,16711360608),(221,402911438009569929644002749787042639577092),(227,982944340424173133789904551940),(228,1333121018059104294),(229,57732886409686329270149268),(231,3578983631413647319065),(237,74960411403111617073807462),(238,1585320401322614801),(241,10330613552982870114321),(244,139104060350560),(247,3726634162789175033876),(249,9335025395927688126617),(251,88521223381088),(253,1121517267924459716),(254,106113677893728),(256,88520954880096),(257,106113677860960),(258,106113677795424),(259,563000534916046868),(260,1139527266104672284),(261,7084274890716363227233),(262,136355080077415),(263,8560181067393338253414),(268,130307430506668),(269,16711868512),(270,124825391170226766032961571),(271,783718705347731559),(272,1121501872479477824),(274,12483649703),(275,70126147164367078200500387),(276,529893651848868175432467521639),(279,2150158270166174178968100162125830),(281,5172539390822867684757583414083687),(285,14611532742961547198509),(289,983017481616946023962196983814),(290,824258249222332564),(294,17114800357),(309,100616455266451),(310,1026919682631073957),(312,89467594975861187232997401),(314,3383639),(317,824254399589310608),(319,1324083581899038754),(320,1324114368627269666),(322,1955557556338580201492),(324,9187541524126652276905),(325,100616656707686),(327,100616522457190),(328,100617059360870),(329,70126036357782601903390822),(330,783718705347706983),(335,15975497387372452298788),(339,163285866332268),(344,7969961814379738636420),(348,9187302804207531491430),(356,11068393247788337758237),(358,6085460710890110692861538700902412),(367,12885426234),(368,1031424932129874068),(369,139654956851228),(370,8818593110412230017126),(371,1441205211434975261),(373,7084410014100092207265),(374,28683330110116605952551014175987435084999932559364),(376,16040444007),(378,1387164214527172653),(383,102266461061291),(384,66498742336053757865033852),(385,3579060210200840937501),(386,9371990933421532954726),(387,136903762026592),(388,9371977419324518637731),(389,1612353544966168646),(390,8117540288163510394982),(394,1585320400852877341),(395,2324550987356571828230),(400,10920675176161690656776),(408,158471136067117589551607054342),(414,1026937271662518356),(415,8560320693827207323829),(416,136903627808937),(417,563005485268312089),(431,102816350904452),(432,62870636635070970534658181),(433,1535796200665292868),(436,118790096313830843708096548),(442,140200283398310),(443,7010587004609315938448),(450,463926290916220973),(455,1585335794821242909),(462,1148520721598849171),(463,7969952807180618244249),(489,2089063),(494,1878069770264944660),(495,76171514163677233965932569),(497,7785395294450169946265),(502,102816619552937),(504,102266795630643),(505,139654688219236),(507,12483272827),(508,1603336998385786925),(509,7010586999660775391376),(511,56494339996465087726845322879498846214),(512,58034195288656483206037529),(514,115461003173990),(516,1441240395807178800),(519,140200551866512),(521,864793944939560988),(522,262470491963644311155090112518),(523,56494238589368225162860045810008236038),(524,108312768168068),(525,109412279795844),(526,116009349562500),(527,124805442584708),(534,107606942186586264648130580),(536,11953940565911115702276),(537,3984951637366207463492),(538,64382863798220936614838405),(540,125358554316997),(541,116561924366468),(542,125358017388676),(543,125358554259588),(544,136903762042976),(546,125358956970084),(547,1753287),(548,15369789542),(549,871613155168353265466372448325),(552,1445711008944726057),(554,136903761535072),(558,31133492715769044853112836),(560,1783450743219552262),(561,1783483732595408962),(562,119311307055200),(563,74959784150756118626443400),(564,112710814679172),(566,120407396073604),(567,140200551833744),(569,1531270608053706772),(570,107605466447052119063502884),(573,4612100396327719452740),(574,128452353245149422426816524),(577,71333486338787194642399372),(579,15302434957),(580,9408663734191557648521),(582,1333094629780037670),(583,1765436344710070278),(584,1805968741356404742),(585,16040583271),(586,1841997538375368710),(587,1148536115030319257),(588,97867407704196),(589,106114751733918),(595,436887648439812113),(597,175928370536465),(598,114912723607648),(599,139103053258848),(606,14647120165776485146642),(610,13134568225872584024109),(612,124258505605267),(613,1535780804951801885),(616,309521885785522513701467660294),(617,76473745600617078876274752),(625,121510330343520),(626,13208400238161615511593),(627,75264081839163763192045730),(634,139103053652064),(636,125359560605799),(637,1116981778567078037),(638,121509793472608),(642,121510330736736),(643,208915598368813),(646,103370942927299899061624902),(647,74959378268336154930716808),(648,968389381894627481),(649,119311441764448),(652,119311441272928),(653,121510733455456),(655,139103053766752),(656,121510732996704),(658,990910679237263456),(659,1117012018962530401),(660,1837526928123854914),(661,58337423097463289263890569),(662,1117009816449163413),(665,120960776274016),(667,120960775880800),(668,124834135071054884078067732),(669,1769972933713297474),(677,93096623027554059869782041),(684,120960239009888),(686,140204444524737),(688,47283362398233),(689,990911779286196428),(690,1540287703718486098),(691,4612127416274806808596),(692,19948973304261590514810884),(695,139104865722525),(696,1032472521720003611207951261702),(697,9335119974268372779052),(698,4612140914428902522921),(699,1751958535203815490),(700,16711852128),(701,3345258796717459895782673628447339088464445444),(705,58034047606599358383235113),(709,31240913386208943653937644807277480940447350177796),(710,262472305979671137239836409884),(711,1576312102422495262),(712,262470491963644309505084358662),(718,215421515808933400127878594564),(719,32039744327097051387052036),(720,188180789725234124029280960516),(721,51176616607988650182734148460234194948),(722,7707625161601091249870353375412230),(725,15053020599040051159106),(726,119997251088368065889673222),(729,119697676230361337964535874),(730,131407277744230),(732,15235047526),(733,1071984269831225446),(736,68726255165481),(740,13134568224770857787428),(744,7969952822024025219219),(745,3984960646214058295332),(746,59153181376103030124421992500829405188),(753,97318390276254),(754,136904499855463),(755,980545228758551464768329465862),(756,9297983254902872915992),(757,16711630906),(758,95668317429913),(763,202327253065776),(764,1044959371652808806),(765,14610114065644726231046),(766,15089873537195483340806),(767,131407277252710),(768,176488729813040),(769,136904835407974),(770,2804112281281264459785),(771,136904835899494),(772,1387164214527172649),(773,1071980970490773606),(774,140203772993638),(775,1711436584387452957),(776,136904567357542),(778,115460667629670),(779,32642952709671524061315084),(780,29015916919841163728584713),(783,14462540113055049785350),(784,1445711012233224237),(785,15495746963707577983021),(791,1945614419430506532),(801,169328347652115),(806,3578907060873059311624),(807,8449590678241492107427),(811,13135468948546837192740),(813,1328622920084013102),(814,7121267469050499432550),(815,77075773269958246540673171),(816,17047609518),(825,262470491963644302907209203716),(826,307041169819187842248815951900),(827,106114550341785),(828,55314776475501594624000133),(829,1783485382601162818),(835,3763342978062366261264),(841,720660063085305865),(847,136904567357609),(851,824258248752439443),(864,3579082728200118468628),(866,2028404381750012634529708617285636),(867,49183383155929166574764193563919220742),(868,14499438098204019703812),(869,77075773301490041740353689),(870,14647012050793696116740),(871,14794586003383372529668),(872,435577547887050109217807182445045920972806),(873,63140865363456567636623088149843804166),(874,15089733908562725355524),(875,4783670475477783401698028166898820249924272134),(876,7969817696441138856084),(877,116558500986964),(878,3481897),(879,6752323574879495544935),(880,3547417),(882,3252489),(883,9298154421375527026716),(884,3219725),(886,1148510275164594279),(887,1463728159052103746),(888,124258908299445),(889,124824616366432827151122451),(891,128451984121095870547787811),(893,1657456068538499120),(896,13134644787066249257001),(897,1724168240415099279843836362399750),(899,3984951637365066612804),(902,3449113),(904,1955580069388444942356),(905,208915598884965),(906,6752323570481449033864),(907,15237560108916392214578),(908,486442090432405529),(909,3350811),(911,3416349),(913,3547421),(916,8449581680388623073428),(918,1333090231464960005),(920,1657393387718156329),(921,3252517),(924,3350823),(927,3449129),(928,2531625),(930,3547433),(931,3219755),(934,3350827),(935,3416365),(937,3481901),(938,3547437),(939,1603350193599430724),(941,2398315446753187594260),(945,3547445),(946,3383611),(949,74959156637153904814465077),(950,1391671665263935524),(954,3350847),(955,11585104749883287748634),(961,3547457),(964,3252549),(966,3578961110666462830612),(967,9408663734191557648528),(970,3449161),(972,3514697),(975,139648849559684),(977,436884900734509076),(979,1441205211434917913),(980,119860458881048),(982,563000536325267497),(983,3449173),(985,3726683693040166936612),(989,188572754493472),(991,3514711),(993,16711491686),(994,3481959),(995,8707894651364685750405),(996,68725584338964),(1000,1026909785281298532),(1006,3514721),(1007,1441205211434917917),(1009,3481969),(1010,963859390498111574),(1012,1878069771338817572),(1013,3449189),(1014,124825944770730452815495190),(1017,35667370448773167937355846),(1019,954852191243370580),(1022,810737003167514676),(1023,864780198695960640),(1028,108314177724548),(1029,136350314676356),(1032,37783433399989785114329138),(1033,729666712316706840),(1034,1134996176338190460),(1035,950359038520238226),(1036,119860996178004),(1037,9150440845104250912870),(1038,990909029164671124),(1039,802278236434763903477767118898),(1040,14647012061241271173124),(1042,6899906537418279641241),(1043,1391667815899373613),(1044,436899745752285216),(1046,4612172460518827106333),(1052,139104864337948),(1054,1062977070777794662),(1056,10920927381589718278152),(1057,228704928890912),(1058,17114341479),(1060,1585320401322909725),(1062,1121524407165812776),(1063,1914170035875094569),(1064,104465886896230),(1065,3800484190580992426004),(1066,2150175607069896720337866078683142),(1068,1445795674628562985),(1070,292183169190877664491053121606),(1071,1878170376182603821),(1072,1950287893604245549),(1073,3726634162789711978516),(1075,8560320698774942154884),(1076,8449433037409784873062),(1077,70124818805112594830000230),(1079,855784545856962662),(1081,963856090151051292),(1082,8560113507351143981158),(1084,136353804116071),(1086,963875881360351296),(1088,963870936511217766),(1097,7121267468501817434214),(1103,1117018613012013202),(1111,100616253915238),(1114,1657384043010334765),(1115,842273747377504358),(1116,119860458913820),(1128,14056950456756967358486),(1130,8449433037409314996326),(1133,1031433178601300070),(1138,136903694557286),(1147,15385147560757058314260),(1148,855784546461098086),(1149,68613218786218541195608166),(1162,3023145),(1164,119860459110452),(1169,7121267468501817540761),(1173,959366238378934421),(1175,959382731254734996),(1176,3984933595476148912153),(1177,8117540287063797440674),(1182,567043036882735793081651765394),(1187,12138489076939800231958),(1189,1441205211434917905),(1190,108312969625746),(1196,1523770),(1200,1657384041869320233),(1202,119860459208768),(1207,1477234008789295121),(1211,2398315445104255696916),(1213,16644784332),(1214,1950114167948484653),(1215,3984960646214058680342),(1217,130872972296792509442629640),(1219,12752158772),(1220,7121267469051573248144),(1224,1477234008789426201),(1226,15385147566806989709348),(1228,1441205211435089945),(1236,138553096503420),(1238,3726679198786790989860),(1242,1914065578512121881),(1248,1391648021737144345),(1253,1031424932129742981),(1257,125908175700070),(1261,32644723754730236403810329),(1263,1603336998385721385),(1267,175926223028269),(1268,12986944727088997072925),(1269,1585320400316006429),(1270,103367511432038389123637279),(1272,3416373),(1273,208915598770235),(1274,3449141),(1277,140199074471961),(1278,3416405),(1281,169328750534692),(1282,3481957),(1283,11400574281844173340708),(1286,2398292924906760044552),(1288,1026915284316102803),(1289,3383655),(1291,16711852185),(1292,3416445),(1293,3121473),(1296,169328750534676),(1297,3514709),(1299,37783433354950488090910740),(1300,1387164214124494889),(1303,1387137825644060713),(1306,1711436586065502237),(1307,990910679572750483),(1309,17114341559),(1311,559605119375428575655932231843),(1312,3578907063622308175897),(1314,124259512524978),(1315,1441187617638162457),(1317,104465887043734),(1321,3121521),(1322,88521357598816),(1323,1116992224263086229),(1324,194072191909980),(1326,136904768659609),(1327,1148520721599053990),(1328,4612172457769041264672),(1331,7896030721796641939608),(1332,2089023),(1334,125908175700131),(1336,7896030720147173081234),(1337,138554371711148),(1339,4612140911130032021512),(1340,12987070831176964505632),(1341,16711868629),(1342,1067481220161093810),(1344,180333933264904),(1345,7859114700806403817619),(1347,1391648022005620768),(1352,14020088513050138288157),(1353,209463475404832),(1356,990912329042010260),(1357,17114341563),(1358,3416421),(1359,3023205),(1360,1661887642906165284),(1361,454916894382989353),(1362,309517654618958853191831330836),(1364,100616656674966),(1365,824256599149428880),(1366,554002134572900388),(1367,855784545857069206),(1368,869295345141883030),(1369,228705666990128),(1371,30528992813381748808515604),(1372,1148518522240098457),(1373,3800484171886946000916),(1375,104465886789779),(1377,208915598639163),(1378,1711436583582261277),(1379,3984960646214058680358),(1381,16980222149),(1382,1148518522240098454),(1383,453140760670142721733404393497),(1384,16979435613),(1389,196266382622740),(1390,8449581680390569140357),(1391,1535756613347213332),(1392,3136315816840481808389),(1394,1044931881915932808),(1395,100617260548159),(1396,1711436584656273453),(1399,140200283398294),(1403,1387141124380196884),(1405,1067465273215590563),(1406,208915598639155),(1407,4612235513113439019090),(1408,1117018063993380901),(1409,196266382737444),(1410,1711436584387780667),(1411,3726656680789795274822),(1413,12618104422856248696854),(1415,169882936098924),(1416,1657384043010195473),(1417,14020088513049668526157),(1418,1148524020133920928),(1419,1603340847884836900),(1420,180333933281348),(1421,990912329042010308),(1424,124259244089522),(1425,1139531116543770772),(1426,869299193029795985),(1428,37783433354953237272592409),(1431,881488572200419183259267137589),(1432,968374537145335961),(1433,180326417088520),(1434,1387141124380270633),(1439,3514649),(1440,119859250946199),(1441,1031441426414936227),(1442,104465886945443),(1445,968378385771675801),(1448,10330613552983138574356),(1449,16711868569),(1451,1531279404482338836),(1452,136351992684588),(1453,1603338098971156525),(1454,12544240887016878153757),(1456,1603340847750488100),(1458,1603340847884836949),(1460,1771072098454196133910),(1461,2398261396960320888852),(1462,118209782268051),(1464,193520556802080),(1465,2695489),(1466,30527775301246887563362329),(1467,1031448573240443021),(1469,2398342471100536193044),(1473,12986944727638283100185),(1475,4612235516962333802564),(1476,1612345298226176038),(1477,9187509997279993208996),(1478,9372067513856114532461),(1479,963870936913961112),(1480,563009333223882800),(1481,563017030879019056),(1483,4612068869479650795545),(1484,37783433354947741056475161),(1485,6235706646178032681105),(1490,1531291499445788692),(1493,65289041676625739242455173),(1495,3984951637365536497684),(1499,139652809531549),(1500,139650124775572),(1502,57430876315714855898464410),(1505,139102919499930),(1507,2398292919958219440136),(1508,10920927384338698674184),(1509,9372067505061565464729),(1510,1711436584387567645),(1512,139103053717600),(1516,208915598630941),(1517,3800452665383399850052),(1520,1711436585126076501),(1521,14351864145614343290884),(1522,12618104424505784590406),(1523,17114292407),(1526,202317388062768),(1527,12618104419007823659030),(1529,208915598639149),(1531,5756068744873541566485),(1532,1026913077574344741),(1533,4612172462718655569965),(1535,7822230225905956069522),(1537,1531274456680013844),(1538,1026915276597567525),(1540,1860053724232704050),(1542,65289853518020815200002196),(1547,106115691372688),(1548,972895730301067417),(1549,12751929368),(1550,4612100396326310027293),(1551,4612235508165166907412),(1553,106115154411564),(1554,8449410519962276364451),(1556,779215655408902277),(1557,119997251088368065889599494),(1559,13208400242012121243686),(1560,17114259615),(1561,1441187619047579689),(1566,16979828794),(1567,1441187619047546912),(1568,436886551612694553),(1569,1603336998385721380),(1570,175926223028265),(1572,1445684620799877161),(1573,2398355981899552628777),(1574,35666780080896418228256788),(1575,139103590645933),(1578,1139509673381494812),(1579,1531274456545533971),(1581,90673421170501635002310673),(1584,1333091880732491801),(1587,1657385142790397997),(1588,124258908332215),(1591,139652541112473),(1593,127246194837948621918511112),(1594,49849214274198931265674694322282496021),(1596,7822153659764220010642),(1599,7895936133009253769302),(1602,729669461565677620),(1603,208915598680155),(1604,3984933615818724737053),(1606,14631403698),(1608,2089071),(1611,7896030720147173081237),(1613,89471357796391453502808072),(1619,139104865493020),(1620,3136185209702173712409),(1622,2398342471100536168473),(1624,17113669695),(1625,1441187618846269481),(1628,195720251220004),(1629,3023157),(1630,16644579511),(1631,2031809),(1634,1441187618846138393),(1635,1261090910939324424),(1642,139100367978524),(1645,139100368142364),(1646,153933775577095),(1647,18444864046566870888793636277804122116),(1648,1333091880732508165),(1650,1441205211435089949),(1651,12544222867120810532893),(1652,1603340847750127651),(1655,105564659392553),(1656,1117009816449130645),(1657,1441292072853545001),(1658,140201961201748),(1660,1148524020133937302),(1665,1333091880732483592),(1668,124259512541362),(1669,3726679198786791055389),(1674,1711436586065559629),(1675,1441187617906696224),(1678,1441187617638129681),(1679,4612235510914549817373),(1681,15385039467768126275589),(1684,139100770631708),(1685,1657385142790258733),(1690,3300661392367683694741657975685453377106477062),(1694,1715922041267961924),(1695,563003285439946777),(1696,124259512262803),(1697,100617461989524),(1700,563017030140534825),(1701,1062975421309026341),(1702,1387164214124453908),(1704,37783433354955438108090436),(1707,11364338350025655787540),(1708,169882935853115),(1709,4612235516959112183844),(1711,563017031013466192),(1713,15238159087667168165958),(1714,869296994811068444),(1715,463926292795531284),(1717,4612235508165301149716),(1722,100617462005910),(1724,9335079442972849905874),(1725,136903627808966),(1726,563009333559164957),(1730,128108406833255),(1733,4612217496515839189062),(1734,3984951634066866995220),(1735,140200484659367),(1737,176480005865580),(1739,3984933604823407132697),(1740,1711436585126076507),(1741,1657385142521962537),(1742,972861642083934217),(1743,1540295950055694343),(1744,1441205211435089951),(1745,138550948839547),(1747,990910679572963476),(1749,6420228132309881241733),(1750,202864257794080),(1752,1333101226581327897),(1755,16711983273),(1756,4058747614812180889622),(1757,10367601642015057035286),(1760,176478999117872),(1765,1603338098971418660),(1769,2398315447853034741785),(1771,454910295165706265),(1773,130307430383661),(1776,977398777151930452),(1780,202317522280496),(1781,6161676446911785771028),(1782,35667370426252419813392432),(1783,13208400242012121219159),(1784,1139527264494059564),(1785,13134568225872584024105),(1786,10330613559581013680153),(1787,15237542090120171896902),(1789,1139531116745236628),(1790,15237506057473788264470),(1793,17047396505),(1795,12618104422856248696902),(1797,193520556818464),(1798,208915598696540),(1800,25502392427),(1801,977366891314708508),(1802,1765463836863447070),(1803,1477237308465479688),(1805,3800470679781774852143),(1806,563017030409257008),(1808,139104060399829),(1809,815249400096039045),(1811,10920927384338698674214),(1813,136351724232836),(1814,1441205211434975257),(1815,208915598762029),(1819,1044928033289469991),(1820,136904768676053),(1821,11953940565911115702281),(1822,104465886920851),(1823,13134568224770857803817),(1825,13135468944696331903012),(1827,1531279404348096532),(1828,13208400238163494576175),(1829,1026915278745280556),(1830,980554900165229981190756499462),(1831,7969817686545936883848),(1833,175926222757905),(1835,968391031162069145),(1836,855784545655709849),(1837,61146678544042320883858389470298701830),(1838,107606942218116409841975316),(1841,8338788606713825362083),(1842,1139547061073256666),(1845,954846687443263509),(1846,109413689352324),(1848,1391681010508931092),(1851,1261037034869563397),(1852,10330613566178083414036),(1853,1441205211434950681),(1854,1603350193733672996),(1856,106115154280476),(1858,1026926279700283441),(1860,954868685662224433),(1861,963875884916981809),(1862,6752301060730723270792),(1863,13134536697925339521029),(1864,1144013822497169554),(1865,14020646991842813911148),(1867,139103590588621),(1869,8560081978854747472005),(1870,1044930232648343685),(1871,1044931881915957381),(1872,563017030543646756),(1873,1477256001236951120),(1875,4538362960727622598678),(1877,1148518522240229545),(1878,4612172460518826811417),(1887,11363649242107862163476),(1890,563009333559009305),(1895,2924887),(1897,4612235513113439019053),(1898,100617260679327),(1899,65287639426802823352459300),(1901,13023932792477858709526),(1902,1585320401322909713),(1904,968382783818195111),(1906,125908712857797),(1907,13135225789351465885749),(1908,563017031013466160),(1909,9150553443343755657348),(1912,136353602519124),(1917,815249400431583365),(1918,13208620922791908909126),(1923,9297974259800998035580),(1924,237708969987889299084955287558),(1925,119988322805682997972582406),(1926,4612235505416387403796),(1927,108203214751035348977229859),(1928,208915598680141),(1929,1711436584656314445),(1932,11363649245406598373396),(1933,8449599694786998206597),(1935,12618104419006816624659),(1936,1878069770264682516),(1938,1477234008789426193),(1940,136903761911961),(1941,2398315446753187569689),(1942,1067479020399337635),(1943,176478864810032),(1946,810740296265924657),(1947,202864257908784),(1948,138555109965933),(1951,1950085029682266120),(1953,1540287703718486101),(1955,136904768659655),(1956,1135012122008674428),(1957,463926290513543213),(1960,90673421260580225223573545),(1964,1117018613817319570),(1965,11806353092075116109849),(1966,1387137825308483604),(1968,13578244930325231181865),(1970,50583239565331),(1971,6087718304690961907720),(1972,100617461989397),(1973,139098757431340),(1975,436900845263855641),(1977,208915598516253),(1979,208915598581837),(1983,983017480915911197966488092676),(1984,1477237309136625732),(1985,3726679198786791055405),(1986,12544240880419607060505),(1987,1589806406750830624),(1990,1117014211944939548),(1992,3579051192006268551197),(1994,3579082717203660120096),(1996,1603346895064113193),(1997,7969754632302258978949),(1998,1031445275444158612),(1999,1657380194719637549),(2004,99516809420947),(2008,125358017388681),(2009,136354274648188),(2012,140200283398255),(2015,1144013822027309205),(2016,9371977406678926770308),(2022,1026915284315185189),(2033,1661854653530554376),(2035,815235099330445336),(2036,1116992224464355368),(2038,208915598630997),(2041,7859128216003466666008),(2042,1441292072853569568),(2043,954831296360972316),(2044,136351588909084),(2046,1116992225001382034),(2047,7969754636150751002769),(2049,102761830983068565259853837),(2050,1891572323883548720),(2051,963886876476629076),(2055,169330495365139),(2059,139652338999399),(2061,1026923526088982556),(2064,139104864337964),(2065,12544231877068844466196),(2070,1441187617638162449),(2072,12618104422306761334854),(2075,1391679362986172466),(2076,8412688192238989238404),(2077,983017480915911195768740061190),(2078,119997251088368065889640454),(2079,2398292924906290225174),(2085,118779396986073865080848388),(2089,9150409312211687325828),(2092,1387155418031357981),(2093,1387155418031431685),(2094,983017481616946023962465419270),(2097,824258248953725061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x289a0c3c4550d39 0x18c46e046f58d4a 0x26ea37cc32b188a 0xbc435d407380e6) (w 0x27ec52388dc8dfb 0x22ec1c786db112e 0x1f7441b8783078a 0x253c35286af106a)) (q (w 0x259a37fc9bb00e6 0x26ec37f870f99ea 0x1aec1fa82f08dff 0x1bfc1e389b885e3) (w 0x1c960eb8ace8dff 0x1b6c0ef8f87071d 0xcac4dc8725112e 0x5b481f8896871f))) (q (q (w 0xe3c1ea8a4b026e 0xcac49a86991a86 0xf1445d8db711ba 0xcf413383b912ce) (w 0xe3e37f83c71372 0x1afa36dc3d91b41 0xe3c4db46ff88de 0x1c961638590871f)) (q (w 0x1c9e0c181850ce5 0xc5a004c49d0011 0x77c7fa472b85fa 0x23f44dd83250412) (w 0x286428389b9071e 0x3e7c40788050f06 0xe3c47e869908aa 0x26cc039894f136e)))) (q (q (q (w 0xc942288e2c8413 0x1a5c6c282e488a3 0xf5435e893506a2 0x26ec104889713f6) (w 0x7442d042e5936e 0xb945ba81e103ae 0x11d42e582c30856 0x1d3c54e82d905ba)) (q (w 0x18d44328db10e7a 0x8f4039894f064a 0x23744d9838f11fa 0x82444b89bb13f6) (w 0x1ae2039c9bb0e1e 0xd4455c420989ea 0x147c27a881885cb 0x5b41788a4a8e1f))) (q (q (w 0x1b7c3fb82571a86 0x181c34c8db71396 0xc02397c0730d2e 0x6c40d586631d26) (w 0x9dc09985f5075e 0x110c70b8017001e 0x26bc8038229192e 0xd446a18e7b0882)) (q (w 0x19c4c187fb0f36 0x4ce46e8323112e 0x22ec11981d7198d 0x40c439241ab912e) (w 0x331465984a10886 0x401c35a82d91a3a 0x110431c8731135e 0x253c1e48e7b1372))))) (q (q (q (q (w 0x1d0c59f81ab075e 0x1f04099822d054a 0x1df441888070ea2 0x225c0338c731306) (w 0x21944bc89bb0e5e 0x237419186990c0e 0x1a5c1c788fd1b6e 0x363a099c9b700e6)) (q (w 0x1bb463c41ab87ce 0x6ac10f82951a86 0x181c4dd83e701be 0x1cc1dd86971b6e) (w 0x350c0b68cf88357 0x1b7c3fb82571376 0x4cc4b381ab1396 0x36dc34b86990c0e))) (q (q (w 0x1ce4db807306a2 0x12943078a530e61 0x1ce03989348267 0x6ae434814311a9) (w 0x1e7a0d8c4410a11 0x1e7a10fc35b06ba 0x4172088c11d0222 0xbc1b9411da01e)) (q (w 0x115434f402f8062 0x300c09b8692852b 0x1e543d78bef1c2e 0x110c415883104ea) (w 0x87e10f89888603 0x219a1c7c61313c5 0x250c4e5879f0b6e 0x25c13084cd071e)))) (q (q (q (w 0x1ca429189e2812f 0x98404b89bb024e 0xe3e0938bb8812f 0xe3c12f819113c5) (w 0x64604b8127125e 0x97e4f280550369 0x16a422186350865 0x1a643e189c708aa)) (q (w 0x6444dd842716a6 0x97a1c7c09713b2 0x27641c7890b078e 0x278c0c889bb012e) (w 0x25c1a188a4812f 0x36dc4ec8699060e 0x27920c8c3bb1192 0x6460c8825f877a))) (q (q (w 0x22941c7c6391d89 0xee44854433812e 0x2e345cc44338866 0x1a5c0c88073138e) (w 0x1a9421989e30436 0x23244ba8097114a 0xef44ba419192ba 0x27941d281908867)) (q (w 0x25d41dd89750866 0x278c53d8a668323 0x10ce097811b002a 0x229401289bb1a86) (w 0x12864a18191012e 0xde4464814d0f85 0x276412c890b0c7e 0x130c2e8830704c2)))))) (q (q (q (q (q (w 0x944dd84a11d22 0x278c4a18097114a 0x2c5c3e1414d8322 0x53474988310fd6) (w 0x242c4ec863f13c6 0x1284116825904c2 0xde63e189e2829b 0x64401284331375)) (q (w 0x10ce4a18097114a 0x110c5098efd070d 0x271c80b880307aa 0x14541838bed1b2e) (w 0xd442e883250c6a 0x5344f283c71216 0x350c748892f06f2 0x944dd89430866))) (q (q (w 0x278c04b88a50322 0x46c1848014829b 0x5344ec82e1025e 0x6441fe80251376) (w 0x25e04b88a51286 0x42421790231d1d 0x5361958dac8213 0x6462598443160d)) (q (w 0x1b8a184c31d1c35 0xeec45643798aee 0xca45e4442f921a 0xcd433b432980ca) (w 0x10ce6b28944866b 0x104e21983a50825 0x10ce2328bd1146d 0xbaa0e2c1c50155)))) (q (q (q (w 0x1afc237840f0622 0xbae06585370d76 0x8ea207c2d50799 0x107208eca19023a) (w 0x2954055423b8986 0xd74347441d8402 0x14260b7852a8943 0x180c4f1452b856e)) (q (w 0x11944db457790d6 0x2ac04785768ba3 0x1a2c4378145028e 0x2c94331c65d182e) (w 0x1a4c1f386608d27 0x198c051828b0c16 0x39b428846618d16 0x19840a38175007a))) (q (q (w 0x198633181ff0d1a 0x241c462810b03dd 0x24944ea89c3136e 0x23e41f385768cc7) (w 0x21d432e45778cc2 0x224c2bb8071056a 0x15de14588930a56 0xab628482ad1245)) (q (w 0x242a10fc33b043d 0x177c49489d91576 0x1a2c2bb821f007e 0xabc19b8351068a) (w 0x5140ba80ed1246 0x7c624d81f1055a 0x7c210fc03f1011 0x7c624d83e50d7e))))) (q (q (q (q (w 0x26da19bc55b07b9 0xdf4206433b99e2 0xab40f882b702de 0x18c42ab86b483e3) (w 0xf764d988bb1372 0x2c921f2ce4f0935 0x7c60f8878f07ce 0xf94206450993c6)) (q (w 0x5be19a816e87cb 0x6444f2855105c5 0x26ec4ec84a500aa 0x15dc2848a171b6e) (w 0x2c9405542e383e2 0x14aa19ac1450706 0xa1c19a45099246 0x11544f143358a12))) (q (q (w 0x7c419a817b05c6 0x1f92171c2ad02de 0x31ba284c115024a 0x5bc156817b03e2) (w 0x7c417189c7066a 0x271c42983f282df 0x1a5a0f8c0ed0aee 0x4d2156cb150566)) (q (w 0x4d61c58d7506ba 0x4d413b81f11375 0x19dc1568aa90222 0x5d40b7803d1562) (w 0xe32088cab10cee 0x5bc1548071182e 0x4d42918110826b 0x38ac67c89e28223)))) (q (q (q (w 0x4d40ba803d0222 0x5ec0b78ab10cee 0x4465588677026a 0x1a6440582510419) (w 0xf408881430aee 0xf941c182bd02de 0x5f408881450936 0x94676b89b683e3)) (q (w 0x305c34d8e2b06ed 0x5bc01a8071056a 0x13b412889d4855b 0x2d14715894d04c6) (w 0x8b42bb89c306ee 0x5ac1f1814302de 0x7c40ff8c170222 0x271a0b5c699055a))) (q (q (w 0x4440a2849b162a 0x372a0f8c16b0016 0x26ec2218bef1d9e 0x5bc11681f113b2) (w 0x2c5480b8523026e 0x5ac00585770936 0x3f020f8c111028a 0x5bc58a81f104c6)) (q (w 0x2c0a2849b0286 0x174a005c11102d6 0x83431a8e9f04ee 0x8b42bb825b120e) (w 0x27544e181450936 0x4440a1816f113e 0x83457241f18016 0x2c44f81f11016))))))) (q (q (q (q (q (q (w 0x51424d816b02e6 0x5bc2bb81110286 0x147401e8eea8017 0x2aa433b817b02ea) (w 0x2c0a38ab1026a 0x2e0b78577014e 0x5f2088c7ab19cd 0x26ea09ac20308ca)) (q (w 0xd1c55d416b9476 0x26fc47f810b02df 0x5ce48e8951117a 0x7c64ec8ee71251) (w 0xaea0ffc06f1d35 0x2aa128c283049e 0xd6c3c742ad9862 0xcce1998e8c85c7))) (q (q (w 0x309219ac12320c5 0xe0e10682ff85fe 0x1bc03882e30fc9 0x1f942848f9a85c7) (w 0xf966db89c287c7 0x270a1f9cc7f0cbd 0xfcc4e3449b8d2e 0x14ae68581b487e7)) (q (w 0x26bc6f085092071 0x3ea448e45778fca 0xfcc45e85770a56 0x25a43f2826b0556) (w 0x15de4e189bf0016 0x24744d7852b1179 0x10c091850918fe 0x6b42bb825b0116)))) (q (q (q (w 0x270c4df800b12d2 0x26ba284c0710142 0x25a40da8c89142e 0x26fc47f86351d16) (w 0x26bc6f0839e8a57 0xe7e2628b65123a 0x1fac4038f9f0369 0x142447f8635073e)) (q (w 0xf944df800b12d2 0xe7e24d89c30c06 0x13167cf8a9f16b5 0x342c4d78de107c5) (w 0x2ac33c8145117a 0x131447f825b0666 0x6d448e82e30fca 0x1e3c1a8835d06b6))) (q (q (w 0x25a44e18603073e 0xf944df89c70016 0x6b43f2439f8936 0xb8c3c78ed51852) (w 0x319a1f1c9c704d6 0x254432982f51976 0xd441ac860b123a 0x319a284c28b0d16)) (q (w 0xf5430586531e6e 0x270c50b84388aef 0x2e1a32ec3e5073e 0x19862d486310d4a) (w 0x89417482af0935 0xe7c01d865d090a 0x284c7dc8c2e8077 0x31c31885c30fce))))) (q (q (q (q (w 0xeb41da891d138a 0x9dc1cf84210076 0x23fc4e3828b0b52 0x396201dc3e5137e) (w 0xadc61485e308de 0xb8c4a684190076 0xee47f839f138e 0x24624280910905)) (q (w 0x2472112c00d0879 0x24411682590f66 0xa2c19c85a9044a 0xe74135878f12a2) (w 0x271c47f803b06ba 0xe7c21083e5137e 0x246155849a8077 0x5ca12cc1151505))) (q (q (w 0x24412c89af1f52 0x2b34112846b032e 0xd740a1839d07e6 0xb541cf83e5138e) (w 0x5f2048c28b0076 0x22f426285ed08aa 0x8346a1852b123a 0x126c16a89bf12d2)) (q (w 0xa1c01d83e50016 0x25344e382e30516 0xe7c0488419007e 0x5ce12387b28123) (w 0x350c48e84c50369 0x26fc0058969041a 0xfc15d803b07ca 0xb8c1cf894d0832)))) (q (q (q (w 0xfe4e3809104d6 0x169c47d81731239 0x297c1c389510aee 0xadc189803f0a12) (w 0x24413582e3129a 0x271c00589690076 0xe7c21083e5137e 0x16e419285768077)) (q (w 0xf944df800b12d2 0xa0c1f188ff168a 0x10fa01fc03b06b6 0x8341284091942e) (w 0xf8c47f8385123a 0xd6c52f89510122 0x3c141801705c6 0xfc4e3839f0076))) (q (q (w 0x2e6a01dc3e5137e 0x25c201fc8ab190a 0x1a644b840918a3a 0xec00580910016) (w 0x2d2c0538ee08123 0xec0a3886f071a 0x8041be8aaa82e7 0x5cc0a380331756)) (q (w 0x5ea019c03b0a32 0x3062112c0710402 0x946598828b014e 0xec28c80330562) (w 0xdf45d582b08067 0x9440b9803b028e 0x1dac49242518076 0xa1c77d8dab1de2)))))) (q (q (q (q (q (w 0x12c42638b310932 0x2440a38aa90d1a 0xec128851d0066 0x964288803a84b3) (w 0x3e0c614890684b3 0x278c49289d508de 0x15447ca42af936e 0xabc20d42b183be)) (q (w 0xa2c4348b6d1aea 0x147428b8259014e 0x2440b9803304a2 0xee01d81471552) (w 0x249429182b11235 0x11bc614803f11da 0x2eac00783d51252 0x9ac55487fc807f))) (q (q (w 0x19fc1cc403f807e 0xa1c37e40918726 0xfe01f89290516 0x10e20b9cd3d1609) (w 0x5cc4938acb1b6e 0x5ce492891b0842 0x1642128c1911241 0x10a12cc1850302)) (q (w 0x2492157c43704c6 0x1bc09281790a46 0x1c407581748563 0xb8e55f87fc81d7) (w 0xac601f8aaf0562 0x2abc0ba806f05c5 0xfec618892885c7 0x2e2c490437d807e)))) (q (q (q (w 0xd7410f885317fe 0x3b449283890d16 0xfc437838d04ee 0xac448d819b0076) (w 0x12941318250843f 0xd743fe81730086 0x3045778389121e 0x1c410f82e301d6)) (q (w 0x246c259855106fa 0x21bc3488aaf0562 0xb8a075c03b007e 0x3ac45585ed190a) (w 0xfc557838d050e 0x18cc1848854807f 0x25fc2d48bdb0c4e 0xec25984270f86))) (q (q (w 0x36dc49240eb894a 0x11bc05680ea82e7 0x24a40b98921130e 0x212c489891b124a) (w 0xfe50b803f026e 0x2492075c46f0d85 0x14ec70a403f807e 0x87e346837682e7)) (q (w 0x94613f87390a51 0xfe01f81b51249 0x202c131c20d1d39 0x50c05081ad0d32) (w 0x180c4bd42b1844a 0x30a415e846908da 0x6b419c82b10516 0xac611281430142))))) (q (q (q (q (w 0x11cc034854906f1 0x1e443d584591806 0x195406687ed093a 0x7c04588c50886) (w 0x202c27d84b31b72 0x184c4c58cf1136e 0x6ac15b82bf04ee 0x50c07682b104ba)) (q (w 0xa5c112817d026e 0xfc063803b02aa 0x2840d68339015a 0x3342108b188357) (w 0x5b4405808b00b2 0x2840d683390286 0x117439380da80b3 0x300c23984290a92))) (q (q (w 0x3b44ac88c509b2 0x1640ba8aef0a1e 0x1f142f986830b62 0x1ef432a87910f56) (w 0x2fbc6dc87ed0f82 0x21dc4c580a1035a 0x9dc01d84430966 0x33619c825d056e)) (q (w 0x14fc2ad8c4f13c1 0x4f4000824a844b 0x124423087050e66 0x17d457b85b10cb2) (w 0x1ed450987630be6 0x313460181bf0f56 0x3b44ac88c5044a 0x4dc0ba8aef0a1e)))) (q (q (q (w 0x97415b8277019a 0x31c0aa82970b7a 0x6b419c80ad05aa 0x11944db88770142) (w 0x115401d844313c6 0x9dc07688528003 0x202c0a1826b02ea 0xec000826313aa)) (q (w 0x11944db80a1035a 0x9ac233400188aa 0x6ac22a80010516 0x23c13d4001807e) (w 0x1e3c237868b071a 0x23e145803b09e6 0xccc12d81b51015 0x50c0a280ab035a))) (q (q (w 0x6ae37f89e2819b 0x4066817b08aa 0x11bc135879e8003 0xa1c0d680cd07f6) (w 0x2954055833304b6 0x22ba000c0010402 0x3b47df89c710a6 0x292c0ce81cb0a3a)) (q (w 0x9dc05081451556 0x5244ec83511daa 0x122066c2e513c6 0x2aac06689bb024e) (w 0x2840a282e513c6 0xd4436c404986a2 0xe2c6f588ae819b 0xdec3cf80ed02da)))))))) (q (q (q (q (q (q (q (w 0x6761a88fa91c46 0x16c02a8cd513c9 0x271c0ce822d135a 0x26ec34c8b5308aa) (w 0x16e0a489d9142e 0x231a0a4c4490de1 0xf1c783419d99aa 0x72e28f8558835b)) (q (w 0x1e3a112c6450031 0x5c1ad828308ce 0x5d409285268497 0xd440a28e4f0002) (w 0xec279878f0156 0x98e037825b0666 0x4dc02c87ed0f21 0x1bc0358cf102ea))) (q (q (w 0xec22184f310f2 0x1fb408888c480b3 0x5ec0be813709f6 0x402c89b70a4e) (w 0x278c131806f007e 0x13cc43c800b12e2 0x418a02cc03b0886 0x9dc145805914ae)) (q (w 0x25c44f1826308ce 0x166405806f0016 0x278c1ad84890495 0x45429380008223) (w 0x1c40ba817b0226 0x1641ae81430f1e 0x25c44f1803b09e6 0x1b0202cc1110016)))) (q (q (q (w 0x12cc2a8817901da 0x1c40e689b70a4e 0x50c07985ed118a 0x1641ae878f0402) (w 0x45601d84f313c6 0x97415f8a7d05d1 0x278450c8bcc8497 0x10f45c48b230fea)) (q (w 0x11ac169824b13aa 0x33c42618a83032e 0x80406088c5022a 0xa2c2f680710672) (w 0x1e3c566895904ee 0x50c1ce826b01e6 0x278c01d800d06ba 0x30647380590222))) (q (q (w 0xadc0ff820d0515 0x37b2079c06f04b6 0x129432984430b52 0xc4c19c80eb011e) (w 0xfc00080c701e6 0x278c01d8cf120c6 0x1bc088800b12e2 0x342c01f40eb8b7a)) (q (w 0x278c2f182e514aa 0x3ce02c800b12e2 0x13541e3855b13c1 0x1fd408589fd124a) (w 0x9dc1458b8910a6 0x12cc21380f3056e 0x17b4462803b136e 0x1bc07580590666))))) (q (q (q (q (w 0x22c15640eb84b6 0x4444f18cf1055e 0x22e037825b0666 0x22c4db84cb19cd) (w 0x275419a803f0002 0x2c4b8803b01d6 0xccc2f688c5039a 0x202c02c806f04b6)) (q (w 0x647381110182 0x278a02cc53f0a6d 0x2782045c0a30dfa 0x3e0c02a8c891072) (w 0x239c0058971064a 0x30600089070c6a 0x91c33184fd0125 0x13340608335007e))) (q (q (w 0x275403782b70192 0x111c008890711b6 0x66401d84f30002 0x278c045828b06ea) (w 0x284473800b12e2 0xcec21a4093801a 0x3c0088093136e 0x22c14582b70186)) (q (w 0x3e7a049c8e700de 0x119421082471542 0x418c0358043007e 0x2c4b889b70676) (w 0x3e31a806f001e 0x10c01f80ed10c5 0x3c2668439066a 0x324061809308d6)))) (q (q (q (w 0xa2c46d82b713aa 0x241c00589710116 0x13cc000844700de 0x2b1a007c8e70076) (w 0x275410686351c6e 0x3e00781aa80d7 0xe7432f8d430799 0x278c141880b0676)) (q (w 0x16e451f408b8016 0x24c1c182b68127 0xdd43c780710576 0x9ac40589e31d56) (w 0x297a045ce2b0116 0x38ac4f1839d20a6 0x30e7d4880a8183 0x1e3c03885bd00d5))) (q (q (w 0x241c04589e31c56 0xbfc365406b8076 0x30471589e30506 0xf32035c06b13aa) (w 0x202c06181430a1e 0x38ac3c7807100d6 0x1ae00580c113c6 0xa2c13580931015)) (q (w 0x38ac75580c100d6 0x447389e3001e 0x1ae42568afa801f 0x1ae1e684af0ab2) (w 0x1aa045c6a51dd1 0x1ec0d9406b8402 0x1d5430a82dd02c6 0x3e7c4db880f0242)))))) (q (q (q (q (q (w 0x1ac0fa856f1f06 0xc9404589e1079a 0x2844b88959045a 0x194c48389d50c6a) (w 0x1e3c01d84f30c16 0x88c141889f007e 0x1ae005897113c6 0x18d44bf84c50ba1)) (q (w 0x22c204817c8117 0x5bc3f880ed0f06 0xf5409b806b162e 0xc9401d8b451552) (w 0x1e3c0388959045a 0x2c4b8803f13c6 0x241c44f89d50c6a 0x24e262820080d7))) (q (q (w 0x23e41ea8621080d 0xc940e682010126 0x2c4b889e30f1e 0x75416185a08127) (w 0x11d416c82dd03be 0x1e0c3aa8a9d080e 0xc947cf880f100a 0x1e3c05688770c6a)) (q (w 0xf54005897113c6 0x11e433a40c191f2 0xb7426a8531058e 0x288c3558b0b05b2) (w 0x1fbc1e782750eaa 0x109c0cd87e70fe2 0x26dc33184b316c2 0x4dc04580c108ca)))) (q (q (q (w 0xf4049817502fa 0x18d4035880b003e 0x227c01f89d5018e 0xec279898b1fd2) (w 0x2564007822d064a 0x1e3c0388001120e 0x239c005897113c6 0x195403f867280d7)) (q (w 0x30bc16e847513d2 0x8743a78a9d0fba 0x1de43bd87811426 0x5d40e68201080e) (w 0x16f431a827314ae 0x8b419288771316 0x9dc067800d120e 0x50c28788c504d6))) (q (q (w 0x24e2798879002e 0x24c4ea82610799 0xe24287828b07aa 0x1ac00b814304d6) (w 0x278c01d878f00e2 0x2c4b88959001e 0x4012035c00111ce 0x194c1b087eb093a)) (q (w 0x26dc30582b307f2 0xdfc232808b041e 0x5f422381370702 0xec279820102ea) (w 0xd4401f868b064a 0xe4037800b12e2 0x275431a8e2b007a 0x25c201cc35d113e))))) (q (q (q (q (w 0x3eca045c00b1f06 0x207429f84a51722 0x18d4192808b136e 0x2c4b88351007e) (w 0xf41ad894d0072 0xd7444f89d51c56 0x110c78f85688073 0xb6416182c50ba6)) (q (w 0x1f9c3f882750eaa 0xe40478b5b02de 0x7c06389d50c6a 0xd74715803f113e) (w 0x262c4ac806b06a2 0x25c419289e30076 0x448388e70016 0x174a00fc00f045a))) (q (q (w 0x9dc14589d50c6a 0xd641ce8a5f113e 0xec007822d003e 0x448388e713c6) (w 0x339c0858ade8003 0x7e04389e2801f 0x397201cc14f0a79 0x1d843af8a23140a)) (q (w 0xfe289830c807b 0x228465e801f12e1 0x13e4347401f8002 0x22e31f8b9880d7) (w 0x23e28f84f512f5 0x23f2049c4e30a6d 0x221a060ca171c96 0xdcc47e80fd142e)))) (q (q (q (w 0x30e602890720b2 0x3264798db1110d 0x392c47e852303e5 0x28140648e3f0842) (w 0xf0c304875f0dba 0x189469488a911e2 0x3266028903120e 0x240c0608b2f0d2d)) (q (w 0x1d7c5028e3e8183 0x23fc2ce8164819f 0xa840fd82ef065a 0x19c21588fd18c2) (w 0x33c2108ce91c96 0x2814060888701fa 0x1d843af8b3f0dba 0x23d460280c90186))) (q (q (w 0x240c48386b70c4a 0x30e4fd890a8183 0x2c1c064cad10e0d 0x110c25984a51212) (w 0x1a6447f845500aa 0x285c47e8e4b16a6 0x1f0c6db89030b52 0x17f441440cf920e)) (q (w 0x2c6a075c4a50612 0x285c48340f38ad6 0x13046bc4111910e 0x15447e41158ad6) (w 0x241a0a7c9090222 0x383407541758d2e 0x18a40e685290602 0x11ec5c888290846))))))) (q (q (q (q (q (q (w 0x12cc221885d0b0a 0xe1a075c4a50a9e 0xf4c4854197861e 0x240c0ba86070357) (w 0x221c0da8907029e 0x6d4483414f920e 0x3047b54175910e 0x14fc2a886b91152)) (q (w 0x5d444380cf1196 0x3060a7811111fa 0x22a44248a3b11e5 0x3f3472141ff8792) (w 0x28143ec81ff11da 0x1ed43d887af0ec6 0x12cc48580c109aa 0x240c7258b5311fe))) (q (q (w 0x53c0ba81ab013e 0x23f44438907019e 0x6c2060c8ef0222 0x15e447e40cf897e) (w 0x241c060815501a2 0x44661188ee81a3 0x33bc0c940d181a2 0x30c465890b01a2)) (q (w 0x30608888f30182 0x24aa061c6071079 0x205c1bd8127171e 0x34625f84c306a2) (w 0x54407280a91779 0x17cc17d827e8153 0xbe418b40e58bde 0x53e68e85a28223)))) (q (q (q (w 0x2f642d68e1108c5 0xd6c53641759ee6 0x6c681d8a028357 0x118a0e1c1c30155) (w 0x17820ffc6a10d46 0x13c2100c4490ca2 0x144c275420d824e 0x155c5c1420f897e)) (q (w 0x12fc289850a843b 0x92e25486708447 0x24fa12dc2470b95 0x1db417a425d803e) (w 0x10844b682470c6a 0x25c429181f309a6 0x160c3e188d283e7 0x234a130c3471e96))) (q (q (w 0x25a422181cf1b6e 0x25b42698515013e 0x25c4447891104c2 0x24441db894503e6) (w 0x25c20f9c3c30792 0x1b7413842618786 0xbd4472875f11a6 0xc1c269896d1e96)) (q (w 0xedc4a2834704c2 0x7cc1e183c91222 0x18d412d42618182 0x25b4269897084b7) (w 0x96e3af8a0504b6 0x96c17a8ee512d9 0x48427884211bf6 0x98444784650b02))))) (q (q (q (q (w 0xf0c4a2891103e6 0x7ce06083b70792 0x259a0b5c16b1269 0x2c420f9c1f30786) (w 0x25f43f8425b864e 0x13040a5818e84c3 0x19ca0c7c6890986 0x1352131c4b7096a)) (q (w 0x79c24742738a82 0x14c42cc41e783aa 0x4ec2c8427f8b36 0x110c2b285030972) (w 0x104437784308507 0xab674088ac8543 0x642157c5791175 0x110c2d484270192))) (q (q (w 0x6461e080c08193 0xac63e188451191 0x19542ea8d7b138d 0x26ec05384a51abe) (w 0x170c7508031084e 0x1c4c41887eb0b52 0x26ec2bc887f0c62 0xd1c11b8717084e)) (q (w 0x170c4158929018e 0x16a438988310fd6 0xc63528ea10c62 0x2982159c42103f5) (w 0x11bc1c342b783be 0xade2ab82b68577 0x18d415ec3b50181 0x194c1ea86f885a7)))) (q (q (q (w 0x12f2171c6bb0d7e 0xd8c57f40d981b2 0xb96259842709aa 0x22aa174c3a70181) (w 0xc2607f82ff8786 0x2334186c9df0321 0x359c3d887c3140a 0x222449383091c8e)) (q (w 0x110448e84b308aa 0xc2634c83071236 0x3b40e6823d16d5 0x192c27885250182) (w 0x7a448c8acb0902 0x2334183811517a2 0x222401289fb1236 0xc244888929036a))) (q (q (w 0x17da184c5bd124e 0x23340f28f35029a 0x246c0128888829b 0x6ea187c5150a3a) (w 0x1b3409d84610632 0x32446fe41bb8272 0x23320b3c1670e12 0x27ec490830905c6)) (q (w 0x24444fd814d1222 0xb425481ba85c7 0x1e540b48d031c2e 0x102c3be870d0e7e) (w 0x110c0338167141a 0x75c04988aa805b 0x244c425802d039a 0x24740c980251236)))))) (q (q (q (q (q (w 0x181c0538193019e 0x9448d869505c6 0x24444fd8f35119a 0x9dc7f18d9a8127) (w 0x181c2dd85f90ca6 0x53418340cf8892 0x944fd891b0126 0x28ec48640939222)) (q (w 0x59e3188bec829b 0xc2c72488550505 0x382a0b4c6910886 0x53404941939db6) (w 0x5362a882fe8127 0x13543d88a050619 0x3243e188cd029a 0x109c25284b3124e))) (q (q (w 0x6d428e891d00aa 0x285c48d89210d32 0x358a0a6c0931112 0x5320ddc6910886) (w 0x154462a414d8aba 0x135442787b085c7 0x233455180c105c6 0x15421389270f86)) (q (w 0x246c259809f1242 0xc3c2918455123a 0x53448883d30d32 0x164a049c0931112) (w 0x24c494414d94b2 0xb8e2a786ac8127 0x18e417fc3bf0181 0xc362a98d148613)))) (q (q (q (w 0x27b2187cbed1cb5 0x6dc2cc43198b12 0x16bc31143278b12 0xcd65e885368667) (w 0xce64d484af1171 0xce619c84f50dcd 0x223a19dc32b1051 0x21c442435b8442)) (q (w 0xd8e0f2833a86c3 0xde644c8025135d 0x20c41668e2f0da5 0xdcc3af89f50ea6) (w 0x1400180230042 0x40dc3694003808e 0x31c50186a5068e 0x117c2d082cc800b))) (q (q (w 0x1e2478747000e 0x11c7178005062d 0x16201840b03aa 0x100c3af8a03062d) (w 0x102c0ea80470472 0x12010c94b063e 0xdac002c9f51062 0x1d1c00180071042)) (q (w 0x8424784610ea6 0x252c20182e70472 0x11c18f840b03aa 0x1e3f18de88007) (w 0x25e44c580e91121 0x150c2a9854f0ce6 0x8c1a5834915fa 0x38bc7ae836b01da))))) (q (q (q (q (w 0xbf400388330ebe 0x73471684030472 0x15c023831f0816 0xc0028a02800f) (w 0x252c11c831f000e 0xa6c02583168007 0x1d8c59a82390006 0x7544a584030e8a)) (q (w 0x1618f87830816 0x2272003c5b9083d 0x35645014021804a 0x95612a80c081d3) (w 0xce214dc6391ab5 0x38ec22942cd8a42 0x24c492437d88b2 0x19c4179866686ff))) (q (q (w 0x85610a82ca85e7 0x1d944fa877706e6 0x1aa40d0871d0e42 0x16443a58545030a) (w 0x39346724381813a 0x30ac3bd87d70816 0x15921c1cf211ce2 0x165433e87d504ea)) (q (w 0x18c45c8438b9a3e 0xe2a1c9c32b094a 0x20b21c5c55703be 0x3021ccc4a50c62) (w 0x13d43d4439d84ce 0x6ec3f3439f8a3e 0x39ac0f743a796ca 0x22241e182471106)))) (q (q (q (w 0x110444c8897077a 0xed60c88699060e 0xccc28081bf02e5 0x224404f84431e86) (w 0x1d644fa82750966 0x8e430b83710102 0x1ea42978db7110a 0x110444c86250c8a)) (q (w 0x220c73583c10182 0xc1c44b80c70786 0xef444483470d32 0xed444e83ab111a) (w 0xcce1cf86b882e7 0x2f9c445417382e6 0xb540b988a5079a 0xfe21dac19b06ca))) (q (q (w 0x93444e426184c2 0x220c1db888d04c2 0xe9a126c8a5076a 0xf2463a43a78b52) (w 0x1fbc3aa8a2309aa 0x8f44ef81ef0fe2 0x12cc1d387c3110a 0x109c31a821b1132)) (q (w 0x223c19288a5113a 0x5ce126888902e6 0xdec2648c790451 0xd442ec85cd0c8a) (w 0x1a5c34c84410666 0x36dc445809f0792 0x1334126888902e6 0x1ea4240853282e7))))))))) (q (q (q (q (q (q (q (q (w 0xc1c5e882d50432 0x8a60b9889703d2 0x3a5c2eb80f30f51 0xc1c0f486950452) (w 0xcca0b9c173112e 0x8a60b980c10c8e 0x35a126c1730579 0x35e29f84af17ee)) (q (w 0x220c735803d1441 0x35c35c86250796 0x93444681730182 0x110444c84b3084e) (w 0x8a444e8307112e 0x35e1e380c0807b 0xc440e2417382e6 0x1afc35d85370196))) (q (q (w 0x5cc444803d073e 0x229201ec8a1114a 0x16d435d40cb9476 0x179c18e846082e7) (w 0x25820e2c4ab0db6 0x43469142298c6a 0xcce1918d2a849b 0x22943e182f11835)) (q (w 0x180462242f19142 0xf419586bf07aa 0x223c45282f1110a 0x18d405740cb8196) (w 0xe7e42c87de85e3 0x5d21d3c0cb1115 0x193c06041759432 0xefe039891a876b)))) (q (q (q (w 0x3760bd80dd02f9 0x1c5c316863d04c5 0x31c35283471522 0x20c43d582370492) (w 0x16fc548417b8f5e 0xeb4060417b82f6 0x36c3e0850084c7 0xd3c0c180ef0976)) (q (w 0x20c40bd8af681b7 0x13743da87af0ec6 0x1eaa0bdc6a50ab6 0xc820c1c4d50376) (w 0x99c7b4406180c2 0xe4435283d11e1a 0x99e1dc80c08377 0x302190c3c50181))) (q (q (w 0x9a406043918766 0x99613280c084d3 0x302129c2530181 0xb541e843ad8c8e) (w 0x9b616a826c8767 0x3021dcc64b0181 0xb5416843c18c92 0xb3e16a82ce85a3)) (q (w 0x302137c2d504dd 0x209406043c58796 0xf2e16a8cee878f 0x3021e6c2d51d09) (w 0x3cb406043cf9686 0xf8e7fe80c087a3 0x3021f2c93d0181 0xb540bf4245848a))))) (q (q (q (q (w 0x9c616a827082ff 0x3021f9c2d51421 0xb5453942898512 0x106616a8e888813) (w 0x7c220dc7c70181 0xb5410041f185aa 0x7ce16a81f28403 0x30210cc2d50431)) (q (w 0xb5405440c1835a 0x6b61f98fa88153 0x46216ac3d10bb9 0xf462bc869908aa) (w 0x107e1e8826712e9 0x291a010c02112d9 0x22b449d87131436 0xb9401044239116))) (q (q (w 0x1cc01288a3013e 0x16a42138182886b 0x6ec44541838966 0x226421a8183113a) (w 0x220c2ad86990882 0x99c03980251146 0x98c4ac832101ae 0x25a20c1c41f036a)) (q (w 0x25cc35284411e1a 0x3fc131895901ae 0xd6c03983211162 0x60e34c82670306) (w 0x60a0ddc3211159 0x35c4a041838af2 0x10d61318958883f 0x108a21cc12706f5)))) (q (q (q (w 0x1aac02686a50336 0x4c45228ee48847 0x10fe211888a887b 0x94c2dc8439087a) (w 0x114e0dd841f06aa 0x10f621f84490879 0x6ec21e839d087d 0x204a21eca17083e)) (q (w 0xe6444e443f802a 0x4bc40e84370846 0xd5c4998523087e 0x60c229843d0d1a) (w 0x6ee21a81bb083e 0xd8a05dc32b0175 0x285c445804d0a7e 0x107c35581830376))) (q (q (w 0x10fc5908880809b 0x350c097811b000e 0x1a5a0ddc3510872 0x94c11d86f102e6) (w 0xf4c02681bb04ca 0x64008843e809b 0x16c1b188a48033 0xc8446485571286)) (q (w 0x25c47580d713ca 0x2f2026c183009a 0x25cc1ad88b103b2 0x35c133832112b2) (w 0x1360c1804d04c6 0x35c190840112e5 0x1340c1835b12ce 0x5ce1958f90817b)))))) (q (q (q (q (q (w 0x60c12280551281 0x15447441bb81ae 0x6ee06b81830376 0x228c7f386a509a1) (w 0x20ec448888b0196 0xe4a122c0250306 0x2b9c0b942658a9e 0x9940ce80c10286)) (q (w 0x60c1a88d430642 0x676122841f0183 0x18c47748cb1080d 0x77c41b87830656) (w 0x25646d188ad160a 0x3044a182630642 0x9140ce81830d56 0x1dea060c0bd0376))) (q (q (w 0xcac3d38b290112 0x13406080728113 0x77c5498ac48183 0x8601089b2833b) (w 0x28d42a881df1525 0x24d46d188ad1282 0x98c1908d4301ae 0x2f40268183073a)) (q (w 0x25640ce88c08377 0x60c2a782630642 0x6ec4eb804d1366 0x99c06b80bd0182) (w 0x16e02d89428183 0x77c2a783371085 0x13403980c101da 0xfdc60f419d8306)))) (q (q (q (w 0x2d4c45e84b304c6 0x9406080ed1106 0x13403981830a9e 0x1cc06080e7033a) (w 0x35c451419d809a 0x6740268073004a 0x23a41ea81728377 0x231c4a08aa90712)) (q (w 0x5b406b881506aa 0x6ec09181130d32 0x3040738183033a 0x99c05e804d00e6) (w 0x12dc07b84d6809b 0x6600d8018817b 0x5ea060c6e11be9 0x944dc40e78216))) (q (q (w 0x3f447b40f79146 0x1d8c3688a028227 0x81c41b80f90f06 0xa92091c54f160a) (w 0x3641cd40038006 0x16bc30e8def0e2e 0x154c2a185290c36 0x2b0c4f98461092a)) (q (w 0x20c436d8cb31296 0x27d43b28a130efa 0x1a941a380c70eb2 0x20420b6ca0301b3) (w 0xd1c06386a50a9e 0x5ee17b8f5082e7 0x60e2d98f1303fd 0x3afa0cec2391481))))) (q (q (q (q (w 0x1ec43b18a050b92 0x6ee123863f0f6a 0x1a143408a071d7d 0x41412381bb1f0a) (w 0xce20ddc63f084e 0x45c0c142458a3e 0x27c432189f11432 0x8e4174895c8307)) (q (w 0x8ba132c3731442 0x108454040ef81de 0x4b46ab8928845f 0x9541da433781da) (w 0x4fe192813e84ab 0x23244fd81b51105 0x22f219cc2b11162 0x1544638b530192))) (q (q (w 0x27ec44188bb094a 0xac445883391192 0x220a064cdb71182 0x32446489fb142e) (w 0x3263e182b11162 0x226318823d0111 0x32445385c1118d 0xcac0338a0c8563)) (q (w 0x11219cc24103ca 0x3c40df804589ee 0x2ccc5e38d031cee 0x22cc0338f6f1cf2) (w 0x1cfc38681e50656 0x229c3d3877d0f2a 0x220c45880930192 0x9f479f87fa86ab)))) (q (q (q (w 0xbc218435789ca 0x1e6470b845708e2 0xbe39e874313e2 0x3c425d8dbb02c9) (w 0x340c11f8f0b0b3a 0x11843c4802f1b62 0xd5c01281e103a2 0xbe19580c700ce)) (q (w 0x10720b2c9f110bd 0x28ec45641d18622 0x15e41b2835483c3 0xab445880251176) (w 0xcac07542ad9106 0x31c459883f1162 0x6d406488a7013e 0x1a647098b53117a))) (q (q (w 0x17aa075c1e1055a 0x2bbc0ea81e196f6 0xdf209ec137027a 0x3a9c3c8882b061a) (w 0xab625280c70fda 0x9f41ba81e703c1 0x1c1409e82ad04ee 0x2f8c36786c90f0e)) (q (w 0x8fc118832b021e 0x1b4c1938316821f 0x31144a58e1109ca 0x1e0c50c87c50faa) (w 0x1f043dc87bd04ea 0x3642f5413d818e 0x3c7c09b836d15de 0x31c1a584bb0a02))))))) (q (q (q (q (q (q (w 0x3ae07588c881b3 0x1aac07582b11181 0x6d402a8e1281d7 0x59c15741e18d32) (w 0x1cfc54e880713be 0x24c02683230e7a 0x210406488a701d6 0xc8c0f0888300ce)) (q (w 0x229c0758093009a 0x234428341e18192 0x2f9c11985eb026e 0x22f443984b30886) (w 0x15e422088bb115a 0x32446481b50d32 0x8ce0758093009a 0x4ac53d82e31175))) (q (q (w 0x3d6c70b88b1117a 0x203c3c184a500ce 0x201c3ca88051432 0xc8c31c823317da) (w 0x229c0758093009a 0x4fc209412b8192 0x220c709854f13e6 0x12944028a190256)) (q (w 0xc8c119869917da 0x3ac049804d0c72 0x230404f80c9114e 0x114466d40eb83c2) (w 0x229c0268a171106 0x230407588c70192 0xd52095c579013e 0x285c45685791476)))) (q (q (q (w 0x220a095c8c90256 0x1fc43a2832318c2 0x8f409588bb1886 0x229c04f88c1009a) (w 0x26b466d413f8192 0x13411e813f036a 0x27c46080c9114e 0x3ac463812b1176)) (q (w 0x64413085ea827f 0x230409f80930756 0x231c09588bb013e 0x3d8445840eb81d6) (w 0x15c43bd880501d6 0x24c6eb888308aa 0x4ac45d88c9027e 0x20fc04f86991182))) (q (q (w 0xf4c06488a71166 0x1aac12240c99192 0x4ae16985c481d7 0x3ddc708824308c5) (w 0x231209fd00f1fda 0x547f940c98192 0x56093811b025e 0x53a0f0c2130ce5)) (q (w 0x8fc1188cb3198a 0x12543e9414f9406 0x2dc0228f248427 0x2562022c46103c6) (w 0x4cc47540b78c12 0x78e12f804d012e 0x78c119c3bb0191 0xe3c4f241e3836a))))) (q (q (q (q (w 0x8cc4f1804d077a 0xc8c31082e68487 0x155431580ee848b 0x2fb45a88db104fe) (w 0x1f8c3ee84a506c6 0x1dfc3c0870d0e7e 0x264c43f82e70efa 0x23ac4f1804d0646)) (q (w 0x90c4ba81e5012e 0x18e47978f5a81df 0x23ac19183c913ca 0x3bc064804d012e) (w 0x25e4f1824312ea 0x322077c5790231 0x17ac4f283bb172e 0x26ec25983a5077a))) (q (q (w 0x25d410d8579138e 0x278c0aa809701de 0x78c02d8220812f 0x16e4f18097114a) (w 0xb2204bc1fd0191 0x2292077c3230472 0x2f2c34c41e3942e 0x8860ef897683fb)) (q (w 0x1b20bac9f102e9 0x24a2036c55b0216 0x26ea121c05b0b82 0x24a408580fd03c6) (w 0x17ea0f1c9e300b6 0x102c2d6866905fa 0x17aa12fc32b188a 0x25d41038f5d05d2)))) (q (q (q (w 0x1d8c3f181e304be 0x1ad441b88330f06 0x16c494899310fe 0x2743b9425f93c6) (w 0xbdc0db80b107b6 0x1ddc1cb81a10346 0x2bdc11f82310e4e 0x78c3b287630e46)) (q (w 0x1a94561882b106e 0x25d417485eb068e 0x16c494899310fe 0x278c31486370c72) (w 0x19bc22785f4813b 0xbe417e86110546 0x6dc45283171796 0x40b4622840b148e))) (q (q (w 0x1dec3fa873d100a 0xff4195801d02ea 0x264c43f825f013a 0x276402d8929018e) (w 0x26ea04ec9e30486 0x2742ab855b0af2 0x1a644f1409d93c6 0xeb411c8f2a8163)) (q (w 0x2c45e586b9114a 0xcac1fe805b1252 0x22920d0c53f13c6 0x27641208f2b03fa) (w 0x24a41fe89e50342 0x6864f1832b00b6 0x4640eb8829060d 0x6840588bcb114a)))))) (q (q (q (q (q (w 0x278c02d83fd0656 0x16c0b089288163 0x26ec00789c68343 0x229422a852316a6) (w 0x17ac11c83470342 0x25d41d581910d32 0x278c04e89e50162 0x25d2007c05b1252)) (q (w 0x12943d6409d8786 0x11544dd80b18a9e 0x2fb20d0c699142e 0x27920d1c3230c72) (w 0x25d417f809d0342 0x207c22d41a18192 0x1e2c252806703c7 0x1e5450182310daa))) (q (q (w 0x20c408080f10ec6 0x21fc5618207106e 0xd1c69f85c11326 0x78a078c05b1252) (w 0x20dc41887630f2a 0x116c15989c683c7 0x6c43b087991c2e 0x150c23184a500ce)) (q (w 0xba42f580f10a7e 0x21fc31c86370c52 0x24a469f89bb1326 0x74c04640f180b6) (w 0x19c18d804503c6 0x1b543c58bed094a 0x280c0d881010462 0x1f8c3ee864304ca)))) (q (q (q (w 0x20d43b186e10f2a 0x27cc41b88311066 0x3c44c9887f068e 0x17044ec8d3f013e) (w 0x17aa022c05b1252 0x3c06480450752 0xc8c6544045914a 0x1a6418382ff1376)) (q (w 0x27940d088a5008a 0x32402d8929013a 0x1164f18975001e 0xa7417c904b03cd) (w 0x102c517900f20b6 0x1e0c3b18745188a 0x278a04ec31f0472 0x11402d83fd03fa))) (q (q (w 0x1061e2804081e3 0x4fa080cbcb02f9 0x2edc4dd413f9432 0x3c4400941a1804a) (w 0x27c450c903d1c22 0x4e1958e2d0ef6 0x53c0d8c39112b9 0x20dc3c1876303c7)) (q (w 0x27944c9887f0d6a 0x7f602d8929078a 0x1ac441b878303c5 0x264c43f903d03fe) (w 0x7f431b805b1252 0x6c20f1c3c513ca 0x78c4fa88311586 0x36c20d8c3c513ca))))) (q (q (q (q (w 0x1d1c29a8777042a 0x32cc31b861f0b22 0xe444ae86a513e6 0x31142058e11036e) (w 0x1b743be88311a3a 0x1d643af89f50eca 0x24a41e289e50656 0x6c443f899300b6)) (q (w 0x278c1838f9c8363 0x279400981a1066e 0x24a401289bb078a 0x68643f899300b6) (w 0x3240d081b10191 0x68402089d88343 0x10602d89290192 0x19c02781e50af1))) (q (q (w 0x16c49480251376 0xa6a0d0c8a513c6 0x16320d8c3470d4a 0x20c416e86b508f2) (w 0x27d435186a10ea6 0x18e41b5829b0ebe 0x22940d0804083c7 0x3e007804501e2)) (q (w 0x1f0c31881051549 0x36dc2bc89d91376 0x3c475805b1252 0x19f4587836c8083) (w 0x1044f240458d0a 0x1bc09281008083 0xf1c20e81410f3e 0x2ebc4ae89bb07da)))) (q (q (q (w 0x180c05a85a90ace 0x18c402280330016 0x23ac4a1829513b2 0x1a7402d8929001e) (w 0x1154472404588aa 0x1c5c185859e816b 0x198441584251426 0x16a431889f30d4a)) (q (w 0x1c413d40f18886 0x40620e817d02ee 0x92411b836701e1 0x16c49480c710fe) (w 0xfb44ae86a51d42 0x2d402280ed0202 0x1154019829513b2 0x23ac4a18041114a))) (q (q (w 0x322019c9e5001e 0xcc4f1404189c6 0x1160c889748067 0x257205ac03307a2) (w 0xbd4078c9750756 0x16c49480b507a2 0xce4ec89e30066 0x7c05a81f10f85)) (q (w 0x16c019875f140a 0xce00788eb1286 0x2d64758db713c5 0x2d2019c00f0066) (w 0x13141e240b5801e 0xcc49483c312ea 0x16c00f88eb0f86 0x2d44ec8943001e)))))))) (q (q (q (q (q (q (w 0x1f744f581688283 0x1d8419782751426 0x25745108cad0eb2 0x21fc0c882bd12ea) (w 0x7643e185a91326 0x50406480fd0066 0x276453d89c71252 0x250c02d801f016a)) (q (w 0x3c20d0c00f11d6 0xcc49484c502de 0x16c00f88eb0f86 0x2d44ec8943001e) (w 0x68408c8044816b 0x50406480fd016a 0x11602d892902aa 0x114452800b1795))) (q (q (w 0x250c02d801f0d32 0x322022c00f11d6 0x183c4ae80b58752 0x1144f280330a0e) (w 0x44c3eb40f185fe 0x3d1c1824119843a 0x278c14580b30572 0x16c4948d3f1376)) (q (w 0x250c475800b114a 0x1144f28033001e 0x271c75182be8167 0x184c3388e390626) (w 0x2cc01889d90612 0x280c3ca87e3045a 0x3c44ae88311066 0x26ec08c80c90752)))) (q (q (q (w 0x279402d89291a7e 0x229425289e3008a 0x3c4a188eb0016 0x87406440318066) (w 0x27d43ee883101e2 0x229425280310ec2 0x3c47589430016 0xc602289e50066)) (q (w 0x12942b083270b49 0x7944cc8e2d011a 0x1f74007899310fe 0x20c4643877d0ec2) (w 0x2794018897513ea 0x2292059c033008a 0x118a059c0b31c06 0x1f5c6c5830b011a))) (q (q (w 0x60c22181170fea 0x27644e381e50c86 0x36dc3e18341114a 0x21fc059801f142e) (w 0x23ac4a180c71326 0x25d402d8929001e 0x1144f280330062 0x1a7c02a89d88167)) (q (w 0x2794019805b1796 0x26ec01288a5008a 0x23ac01889750166 0x322007c9e3001e) (w 0xf1406440318722 0x11617f80c88067 0x54a02dc1210191 0x322059c07101ba))))) (q (q (q (q (w 0x288c72340dd83ee 0xdc455b87610d02 0xa3415d40f1884e 0x1443ed41178156) (w 0x12947c88b7107aa 0x22140da81df0aa2 0x3240128325001e 0x1341de83c911a6)) (q (w 0x18e445a405191ce 0xc0208cc8e7009a 0x147442688df0d22 0x3ab444286990d2e) (w 0x46446983bb0192 0x1542528a79039a 0x20d43ee88330fc6 0x13431c854f0d6a))) (q (q (w 0x466473805111d2 0x94090c1b51109 0x694090414191ce 0x1a9435988310f5e) (w 0x3244ac88df0ab6 0x234c1dd83a50436 0x23a431c81190282 0x146473804d00a2)) (q (w 0x221208cc4430fd9 0x237450b85791d8a 0x18e41dd80c900a2 0x239c02683bd11d2) (w 0x54e1b0800e8283 0x237450b814111a6 0x376a028c8e700a2 0x4b406441418902)))) (q (q (q (w 0x238c02a88dc825b 0x2a1c517418391d2 0x69635e800e8343 0x25ca0f8c6bf001d) (w 0x66c16641f78346 0x140bd840283fb 0x265441b877b0eaa 0x18e4192854f0d6a)) (q (w 0x19fc6c940058472 0x4720bdc1a10816 0x128c336411d93e2 0x118417b82fd0052) (w 0x2f4423285628343 0xe5c161825883ff 0x2f443874215872a 0x9661c4893e8487))) (q (q (w 0xe1c1c482910385 0xb1416386728387 0x3fc07e891a84bf 0x9ee28d82ea84cb) (w 0x3c3a13fc0f712e5 0x29a4007428b8b62 0xa46306800e851b 0xa560f4864503fd)) (q (w 0x32214dc56d0191 0x130437841fd83fa 0x27541ce8d428547 0x156c79c8d50855b) (w 0x16f423289b7084e 0x25643528ff9055a 0xd9481089e104c6 0x350c1f18143019a)))))) (q (w 0x20dc3c18c3e855b 0xf5415681df179a 0x25c44ac81430712 0x350c133826307c6) (w 0x40844f080011ff2 0x2782131c36506a2 0x26dc1b2902100aa 0x156c263024e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,136351724019752),(1,53175123734153644481383941033653772324),(2,37782510914149167374114857),(3,124804368728166),(4,118757994004561),(5,106115154387097),(7,254),(8,14631403653),(9,309514328707733704327517380614),(10,959366237305086017),(12,119860458881089),(13,14631403683),(14,309504959495711181206230114310),(15,16644497448),(16,1026937276159164516),(18,5704785945),(20,6085386449600359341903236829511696),(22,42371231669254886080835250733640261638),(23,140212952286116925468191255056324824866822),(24,12549718044),(25,16978903068),(27,8412688192243149996169),(28,1017934476763349170),(29,100616656592982),(30,139098422247448),(31,8117535783462223265888),(32,121510329843740),(34,12952371228),(36,6752323574879898247233),(38,16711589932),(39,2398315445104255696904),(40,12148080680),(41,37178453904783913989587012),(42,68726255525973),(44,118757994004573),(45,117108257234972),(48,10920675176161690722321),(52,9740061028098951421956),(53,1026936175708094567),(54,37782916814587378138382365),(57,14228562004),(58,92368641532036),(59,4612235513112968929309),(60,92369178460297),(65,2068993960362527685788170719436804),(66,263423613822098648064228874757448870350895880211578884),(67,140192094945305),(68,37782658542144952042070041),(69,309521885785477477703784570905),(70,1585335794821341216),(71,139104865722464),(72,1414164371814563866),(73,16711581748),(75,106113677393948),(76,968382783817982048),(77,1657381293090267181),(78,8782523544440903587134205717716998),(79,16711983206),(82,136355079585895),(83,1630311),(84,4340906128920235752770040612667437),(85,11678236816),(87,17946626629894065510107665866214940700),(88,563003285439881257),(89,65289890285401574774874257),(90,12953542684),(91,1387210946589925417),(92,93096586296262576963551285),(93,4612140932571649613856),(94,1531274456545337363),(96,15975317246136136474649),(97,1121526064956866662),(99,974901),(100,1277980),(101,139100503080984),(102,7969817698090406297748),(103,5050887027692850283328851470000136),(104,959382731389051049),(105,1540295949585768470),(106,100065759371329),(107,16980025388),(108,17175713679810279835446156175931794744068211421342606716723206),(109,292180145990736261702691766291),(110,88520954478620),(111,104465887043750),(112,959372284820365376),(113,1121522215726424217),(114,886453928529969478109954900002),(115,2535551290036577171083845051850758),(116,563000534916046884),(117,139103052759068),(119,11068393250537116868637),(120,3726625137998069792788),(121,1139531116745236676),(123,1135023664531472449),(128,65288746551240207293907040),(129,37783285790011147801985094),(132,881516070392514679995069865989),(135,7040620477354501357490623681622250293220238141392576977651285885079142406),(136,2324550983508281131014),(137,15385147560757058314265),(138,1139536064748912853),(139,9408663734191155036304),(140,15237542086270806966294),(142,126035128763685774618370054),(144,1121488672634765336),(145,20771155038340621079033867414555312134),(148,13577938670708035428397),(149,13135221293998041481252),(150,117110136283164),(152,1121522214451314790),(153,563003282755493917),(154,7859182254250924245088),(158,3824747959847240392893201381620452715235975174),(159,1032535084664186336395477196806),(160,130307430424621),(164,1031439775671165030),(165,1031440325292630162),(166,4612235510914550038608),(167,6491133664182408696024939721072646),(168,963857191877664914),(169,92369177813032),(171,104465886912675),(176,238715522013962265),(177,959382731590189211),(178,229254952820781),(179,1657393389127868464),(180,3992298913930727748211525756747841334170222598),(181,14228660308),(182,170158299238516687954037281353333091893254),(183,3800484175185682210836),(185,37782547861691507384213557),(186,126035128678110234067312646),(189,309517653216790110466289770528),(191,8412580081103282741285),(193,9298185950424162115624),(195,136904768168032),(197,1878069770868596777),(199,1062975420436734133),(200,16980123692),(201,35666890770368058733363222),(203,1076464776828567727),(206,3578907065821666975769),(208,36176269269439748493924609624036497089239648960518),(209,1657393388859007017),(210,1949886),(213,125908175741091),(214,8412530541513355190317),(215,107606942294677603977175060),(216,562982392571469860),(218,16711360608),(221,4612140928722553643033),(225,7010587004608778993766),(226,14611262511589399945222),(227,982944340424173133789904551940),(228,1333121018059104294),(229,1139531116207931488),(231,3578983631413647319065),(232,1076465325107781728),(237,74960411403111617073807462),(238,1585320401322614801),(240,2150158270166174151944302099480580),(241,20771134753455136906030290003319619612),(243,14462684238689358585862),(244,139104060350560),(247,3726634162789175033876),(248,190),(249,1139497023025184813),(251,111230473428303492751401001),(253,1121517267924459716),(254,121504357154844),(255,9335034403127479705696),(256,76170776163349484110921773),(257,106113677860960),(258,106113677795424),(259,563000534916046868),(260,139104060285024),(261,7084274890716363227233),(262,8117540287062857916569),(263,990910129816895584),(265,1580788759987879942),(266,3501383071578177821898116451357111458084290566),(268,130307430506541),(269,16711868512),(270,12987070831176628543513),(271,7785381783651287769232),(272,29318849441099861742297108),(273,118211795402848),(274,1139541013222342803),(275,70126147164367078200500387),(276,1657380193578623017),(279,180333934321672),(281,12953493532),(285,117112149655684),(289,139103052759124),(290,3726679187790332502045),(293,202317387661329),(294,15385039467768931753989),(296,262470491963644309505755635746),(297,99516876611628),(298,1031444174589943852),(300,136352193986710),(301,1657384043010170897),(302,2031656),(303,1825605051164074658084740332044292),(304,454910295568457773),(305,9150409318807817584684),(306,954862078995406869),(307,12953493548),(308,125905155432492),(309,100616455266451),(310,1026919682362613805),(311,8412471993069535789101),(312,89467594489466379626160153),(313,12544222869319834026052),(314,3383639),(317,9408825884671817023584),(319,1135023667216056444),(320,1324114368627269666),(321,3813588059840283505255698301897159663004286982),(322,1955557556338580201492),(324,9187541524126652244012),(325,13208400238161615429667),(326,63),(327,100616522457190),(328,16040452198),(329,70126036357782601903390822),(330,9335083945472763830368),(333,121510733455388),(335,15975497387372452298788),(336,32040223973972566092587012),(337,1017933926604660917),(339,163285866332268),(342,74960153139673638500048940),(347,4612172460517820334109),(350,16980074540),(359,95668988559405),(360,102266259726381),(362,70126147164367624667947052),(367,12885426234),(368,1031424932129874068),(370,563005484933242965),(371,1441205211434975261),(372,12953542700),(374,28683330110116605952551014175987435084999932559364),(376,2048686797701225906270552430288924),(377,202317387923503),(378,1387164214527172653),(385,3579060210200840937501),(387,136903762026592),(389,1612353544966168646),(390,1711436586065600589),(391,7464194143701107442617580316196870),(394,1585320400852877341),(395,2324550987356571828230),(396,103367511445549188005748767),(400,12147990572),(404,10920927390936103985169),(408,158471136067117589551607054342),(409,1657385142790234153),(410,1139529467276034144),(412,3726679187790869372953),(413,436899745752227872),(414,1026937271662518356),(415,8560320693827207323829),(416,136903627808937),(417,563005485268312089),(429,1121501872478748696),(431,102816350904452),(432,1148510274157289512),(433,436899745752227865),(436,118790096313830843708096548),(442,140200283398310),(443,7010587004609315938448),(444,963886878691082305),(446,99143871148965503710101574),(447,1474612),(448,79327478062417243668854350739719159961110295118741510),(449,1393928619754375390240381297546493832613494790),(450,463926290916220973),(453,37782732329137192617648157),(456,12550643756),(462,125906229436460),(463,1148471235655835677),(467,16979787800),(470,139104127590444),(473,1135012671697158189),(476,139104127393836),(479,14227767348),(480,130307497500716),(482,16979828780),(485,105556404969513),(486,1026926274868027437),(487,1031441426414854188),(494,114857251049340194953896020),(495,76171514163677233965932569),(498,567043036882735793080309530668),(504,102266795630643),(505,1026913085091373101),(508,1603336998385786925),(509,7010586999660775391376),(511,56494339996465087726845322879498846214),(514,115461003173990),(516,138554371711021),(519,864793395117391917),(522,262470491963644311155090112518),(523,56494238589368225162860045810008236038),(524,954868679756357677),(525,8707894651364685422636),(526,95668317397088),(534,107606942186586264648130580),(535,106115086319644),(537,1139527813981954144),(541,116561924366468),(546,125358956970084),(547,1753287),(548,15369789542),(549,871613155168353265466372448325),(552,3726679187790332502041),(554,136903761535072),(560,1783450743219552262),(562,119311307055200),(566,120407396073604),(570,107605466447052119063502884),(574,128452353245149422426816524),(579,15302434957),(582,1333094629780037670),(583,1765436344710070278),(585,16040583271),(586,1841997538375368710),(587,1148536115030319257),(588,97867407704196),(592,124258908299411),(595,436887648439812113),(597,175928370536465),(610,3800484196077208510509),(617,76473745600617078876274752),(625,121510330343520),(627,75264081839163763192045730),(642,121510330736736),(643,208915598368813),(646,103370942927299899061624902),(649,119311441764448),(652,119311441272928),(653,121510733455456),(658,990910679237263456),(660,1837526928123854914),(662,1117009816449163413),(667,120960775880800),(668,124834135071054884078067732),(677,93096623027554059869782041),(684,120960239009888),(696,1032472521720003611207951261702),(697,9335119974268372779052),(698,4612140914428902522921),(700,16711852128),(701,3345258796717459895782673628447339088464445444),(709,31240913386208943653937644807277480940447350177796),(710,262472305979671137239836409884),(711,1576312102422495262),(712,262470491963644309505084358662),(718,215421515808933400127878594564),(720,188180789725234124029280960516),(725,15053020599040051159106),(732,15235047526),(736,68726255165481),(754,136904499855463),(755,980545228758551464768329465862),(756,9297983254902872915992),(757,16711630906),(764,1044959371652808806),(767,131407277252710),(769,136904835407974),(770,2804112281281264459785),(771,136904835899494),(772,1387164214527172649),(773,1071980970490773606),(775,1711436584387452957),(776,136904567357542),(780,29015916919841163728584713),(791,1945614419430506532),(806,3578907060873059311624),(811,13135468948546837192740),(813,1328622920084013102),(816,563006585048694843),(825,262470491963644302907209203716),(829,1783485382601162818),(835,3763342978062366261264),(847,136904567357609),(851,824258248752439443),(866,2028404381750012634529708617285636),(867,49183383155929166574764193563919220742),(868,14499438098204019703812),(870,14647012050793696116740),(875,4783670475477783401698028166898820249924272134),(877,1441205211435065375),(878,3481897),(882,3252489),(884,3219725),(888,124258908299445),(889,124824616366432827151122451),(890,4612172457768638652436),(891,128451984121095870547787811),(893,1657456068538499120),(896,13134644787066249257001),(897,1724168240415099279843836362399750),(899,3984951637365066612804),(902,3449113),(904,1955580069388444942356),(905,208915598884965),(906,6752323570481449033864),(907,15237560108916392214578),(908,486442090432405529),(909,3350811),(911,3416349),(915,2150123604822501335320604474130436),(917,4095460943027895402502),(918,1333090231464960005),(920,1657393387718156329),(927,3449129),(928,2531625),(930,3547433),(934,3350827),(935,3416365),(937,3481901),(938,3547437),(939,1603350193599430724),(941,2398315446753187594260),(945,3547445),(946,3383611),(954,3350847),(961,3547457),(966,3578961110666462830612),(970,3449161),(972,3514697),(977,436884900734509076),(979,1441205211434917913),(982,563000536325267497),(983,3449173),(989,188572754493472),(991,3514711),(993,16711491686),(996,68725584338964),(1000,1026909785281298532),(1006,3514721),(1007,1441205211434917917),(1009,3481969),(1012,1878069771338817572),(1013,3449189),(1017,35667370448773167937355846),(1023,864780198695960640),(1034,1134996176338190460),(1037,9150440845104250912870),(1038,990909029164671124),(1040,14647012061241271173124),(1043,1391667815899373613),(1044,436899745752285216),(1046,4612172460518827106333),(1052,139104864337948),(1062,1121524407165812776),(1064,104465886896230),(1066,2150175607069896720337866078683142),(1072,1950287893604245549),(1086,963875881360351296),(1088,963870936511217766),(1111,100616253915238),(1115,842273747377504358),(1133,1031433178601300070),(1162,3023145),(1173,959366238378934421),(1175,959382731254734996),(1176,3984933595476148912153),(1187,12138489076939800231958),(1189,1441205211434917905),(1190,108312969625746),(1196,1523770),(1202,119860459208768),(1207,1477234008789295121),(1211,2398315445104255696916),(1224,1477234008789426201),(1236,138553096503420),(1242,1914065578512121881),(1248,1391648021737144345),(1253,1031424932129742981),(1257,125908175700070),(1261,32644723754730236403810329),(1263,1603336998385721385),(1267,175926223028269),(1272,3416373),(1273,208915598770235),(1274,3449141),(1277,140199074471961),(1281,169328750534692),(1282,3481957),(1286,2398292924906760044552),(1289,3383655),(1291,16711852185),(1292,3416445),(1296,169328750534676),(1297,3514709),(1300,1387164214124494889),(1303,1387137825644060713),(1309,17114341559),(1312,3578907063622308175897),(1315,1441187617638162457),(1317,104465887043734),(1323,1116992224263086229),(1326,136904768659609),(1336,7896030720147173081234),(1339,4612140911130032021512),(1341,16711868629),(1356,990912329042010260),(1357,17114341563),(1358,3416421),(1361,454916894382989353),(1365,824256599149428880),(1366,554002134572900388),(1369,228705666990128),(1371,30528992813381748808515604),(1377,208915598639163),(1378,1711436583582261277),(1381,16980222149),(1384,16979435613),(1389,196266382622740),(1390,8449581680390569140357),(1392,3136315816840481808389),(1396,1711436584656273453),(1399,140200283398294),(1403,1387141124380196884),(1408,1117018063993380901),(1409,196266382737444),(1410,1711436584387780667),(1413,12618104422856248696854),(1417,14020088513049668526157),(1424,124259244089522),(1428,37783433354953237272592409),(1434,1387141124380270633),(1440,119859250946199),(1442,104465886945443),(1449,16711868569),(1451,1531279404482338836),(1452,136351992684588),(1453,1603338098971156525),(1454,12544240887016878153757),(1456,1603340847750488100),(1458,1603340847884836949),(1460,1771072098454196133910),(1461,2398261396960320888852),(1464,193520556802080),(1465,2695489),(1466,30527775301246887563362329),(1467,1031448573240443021),(1479,963870936913961112),(1480,563009333223882800),(1481,563017030879019056),(1484,37783433354947741056475161),(1490,1531291499445788692),(1505,139102919499930),(1508,10920927384338698674184),(1512,139103053717600),(1520,1711436585126076501),(1522,12618104424505784590406),(1523,17114292407),(1526,202317388062768),(1527,12618104419007823659030),(1529,208915598639149),(1532,1026913077574344741),(1533,4612172462718655569965),(1537,1531274456680013844),(1540,1860053724232704050),(1542,65289853518020815200002196),(1550,4612100396326310027293),(1561,1441187619047579689),(1566,16979828794),(1568,436886551612694553),(1570,175926223028265),(1572,1445684620799877161),(1573,2398355981899552628777),(1579,1531274456545533971),(1581,90673421170501635002310673),(1584,1333091880732491801),(1588,124258908332215),(1593,127246194837948621918511112),(1606,14631403698),(1611,7896030720147173081237),(1613,89471357796391453502808072),(1619,139104865493020),(1625,1441187618846269481),(1628,195720251220004),(1631,2031809),(1634,1441187618846138393),(1646,153933775577095),(1647,18444864046566870888793636277804122116),(1648,1333091880732508165),(1652,1603340847750127651),(1657,1441292072853545001),(1668,124259512541362),(1669,3726679198786791055389),(1675,1441187617906696224),(1678,1441187617638129681),(1690,3300661392367683694741657975685453377106477062),(1695,563003285439946777),(1696,124259512262803),(1697,100617461989524),(1700,563017030140534825),(1701,1062975421309026341),(1702,1387164214124453908),(1711,563017031013466192),(1717,4612235508165301149716),(1726,563009333559164957),(1730,128108406833255),(1734,3984951634066866995220),(1740,1711436585126076507),(1741,1657385142521962537),(1742,972861642083934217),(1743,1540295950055694343),(1747,990910679572963476),(1750,202864257794080),(1752,1333101226581327897),(1755,16711983273),(1769,2398315447853034741785),(1771,454910295165706265),(1776,977398777151930452),(1780,202317522280496),(1784,1139527264494059564),(1785,13134568225872584024105),(1786,10330613559581013680153),(1787,15237542090120171896902),(1790,15237506057473788264470),(1795,12618104422856248696902),(1797,193520556818464),(1800,25502392427),(1803,1477237308465479688),(1806,563017030409257008),(1808,139104060399829),(1811,10920927384338698674214),(1813,136351724232836),(1822,104465886920851),(1823,13134568224770857803817),(1825,13135468944696331903012),(1833,175926222757905),(1835,968391031162069145),(1841,8338788606713825362083),(1842,1139547061073256666),(1846,109413689352324),(1854,1603350193733672996),(1867,139103590588621),(1875,4538362960727622598678),(1897,4612235513113439019053),(1902,1585320401322909713),(1906,125908712857797),(1908,563017031013466160),(1917,815249400431583365),(1924,237708969987889299084955287558),(1926,4612235505416387403796),(1928,208915598680141),(1932,11363649245406598373396),(1933,8449599694786998206597),(1940,136903761911961),(1941,2398315446753187569689),(1948,138555109965933),(1953,1540287703718486101),(1956,1135012122008674428),(1960,90673421260580225223573545),(1964,1117018613817319570),(1966,1387137825308483604),(1970,50583239565331),(1971,6087718304690961907720),(1983,983017480915911197966488092676),(1984,1477237309136625732),(1990,1117014211944939548),(1992,3579051192006268551197),(1996,1603346895064113193),(1999,1657380194719637549),(2008,125358017388681),(2042,1441292072853569568),(2043,954831296360972316),(2047,7969754636150751002769),(2049,102761830983068565259853837),(2055,169330495365139),(2061,1026923526088982556),(2064,139104864337964),(2076,8412688192238989238404),(2092,1387155418031357981),(2093,1387155418031431685),(2097,824258248953725061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x337a157c3ef001d 0x10b41a781850302 0x1fac1ca80910212 0x20ac41887650f5e) (w 0xb0419587131dd2 0x214411583d51e72 0x21dc4c585b9051e 0x156c10880ed0002)) (q (w 0x4262de89e10d4a 0x29c60180991385 0x26dc07688310f5e 0x2b40848ac5024e) (w 0x25c40078049022e 0x26dc2ad8001052e 0x295c12980c9024e 0x2d644ac8263023e))) (q (q (w 0xd941a8902113c2 0x270a04cc267055a 0x3b445781471e1a 0x47c0648127136e) (w 0x27845ac89590d4a 0x98c52b83652042 0x4266b589c2814f 0x42468480a505a9)) (q (w 0x49c4db855b01da 0x2564352811f0192 0xd9481089e116b2 0x2644ea82530b6e) (w 0x98c52b8001052e 0x13aa000c0a706a2 0x26626084650a36 0x100a000c001127d)))) (q (q (q (w 0x29618f818b0ef6 0x3a053c32b05e1 0x7cc06441099536 0x1632082c0fd020a) (w 0x302208bc9f308ee 0x51e06386a5068e 0x6161b2826506e5 0x6144fa877d1fe9)) (q (w 0x26e46f880c903ae 0xd8419582410b82 0x26dc4fd804d0126 0x6164d9800f02aa) (w 0x28644ac839107b9 0x199c6af88050d4a 0x7ce4dc833d094a 0x6d2129c6bb001d))) (q (q (w 0x61444b86ab03e6 0x7ce1298653136e 0x16a43f984431bc1 0x23743e1869916a6) (w 0x26cc0da84a5073e 0x3c32980c7136e 0x110c6fb87d484c7 0x2d4c2d48de10b36)) (q (w 0xe7c46e87c30d32 0x31c4db84a503be 0x1ae429f8243001e 0x37c406482630c4a) (w 0x94c32981f31372 0x24c0c288971366 0x20120c2c9b7009a 0x7ce31a8f9f0fd2))))) (q (q (q (q (w 0x27ec3018897030e 0xefc12385c111ba 0x26cc4db800f1372 0x21844024243830a) (w 0x26cc131cf9f101e 0x26dc0da83bf030a 0x3240578c3c855b 0x225c04380af82c2)) (q (w 0x25e412183bf055a 0x18d41fe8419001e 0x21a121c1851366 0x6d400788971b62) (w 0x2d6c3f88745048e 0x6144db82431366 0x26cc1218185098a 0x4dc7534185877e))) (q (q (w 0xdd4577844304ee 0x1abc4ac893511b6 0x38c4d78a1913e6 0x225c34f86391e52) (w 0x2acc0c2800f13f6 0x18e41fe8419094a 0x237440281a281c7 0xb1c014424381c6)) (q (w 0x32cc0f385910dd2 0xa620581d51296 0xebc48d82390005 0x25e4432802912b2) (w 0x3c443a783fd0832 0x32431c86b50a86 0x1d141218a190c1e 0x23740d1880f0f06)))) (q (q (q (w 0x33cc007400381c6 0xedc4ac83471892 0xc1df89b90192 0x2372001c00f073e) (w 0xe0c280031b6e 0x2562071cdb70309 0x43c0b681e78722 0x26bc221813d01b2)) (q (w 0x23741cf800e81b3 0x2d4c06c410f81c6 0x16f44bc8865126a 0x246c07188dd001e) (w 0x3242528155009a 0x614001810f1fee 0x43e0ba877a81b3 0x8c429f8edd0109))) (q (q (w 0x1f7435c8959047e 0xaf479580fd0e3e 0x3fdc3bd8781075a 0x79400987a71372) (w 0x246c0c2897910ca 0x23741958003009a 0x36404f400381c6 0xe0c28003112e)) (q (w 0xcac0164085836a 0x16f44328443005e 0x3c1df8087030a 0x25e44d78085112e) (w 0x61404f80030436 0xebc0644003936e 0x2165f3800e805b 0x16ac014c62b0051)))))) (q (q (q (q (q (w 0x125417385410a9a 0x12ac192840307ae 0xa42c840d98db6 0xf5c17384ab0db6) (w 0x84a014c3250806 0x12cc267858f1dba 0x71c1b540e3896a 0x168209ed05b201e)) (q (w 0x5b616c82d70c76 0xe8a0bac40909dd 0x28ec0074185859e 0x66c1b2840f038f) (w 0xee42be86b88427 0x9044e0423f8032 0x90e00780870c12 0x1df43868df50af1))) (q (q (w 0x27541e280c9148e 0xe9c00780870486 0xaf44ac4243875a 0x8fe11f8e210486) (w 0x62121c3c10031 0x146c4d442ad8a0a 0xc0aa823e8563 0x137c2f0423f804a)) (q (w 0x45c56142b38d12 0xae632981a4822f 0x33c3d38b731c2d 0x111c18384a500ce) (w 0x7ec4e2832b09e2 0x352a067c0250006 0x5541428b6b0486 0x1304344800f010e)))) (q (q (q (w 0xba121c0250006 0x21c12186110886 0x21ec27085bd001e 0xc0fd89c5131e) (w 0x278406780ed004a 0xc1a017c00f010e 0x3b401784e90f46 0xc0078087019e)) (q (w 0xac2017c9e1004a 0x3c04383630a0a 0xbc01280030a7e 0xc1c13d8ee4805f) (w 0xbc2108c41001e 0xc007808707fa 0x15e2017c9e1004a 0x278401789d70672))) (q (q (w 0x3c04380250006 0x1a643c68306805f 0xcac07680250006 0x291a067c00f010e) (w 0x43e0078087021e 0x21c5108f5d03cd 0x8e436341e7801e 0x14bc08b41fb8e62)) (q (w 0x7ec1c8825512b2 0x20c4622840b1c22 0x27d436e87e30efa 0x32429681e70ebe) (w 0x21dc4ea8013021e 0x170419580cf1316 0x3c04380250006 0x44c01840cf81da))))) (q (q (q (q (w 0x21c4bb87a70ef6 0x44e4ac81e5001e 0xc1c278827b0559 0xe4208bc00f07fa) (w 0x19c36e82a50472 0xcac06481e70ebe 0x45c4c58877021e 0x9400181550226)) (q (w 0x2564067800f010e 0x36c433f82a68227 0xe4431c823903c6 0x55408b898b0656) (w 0x3c04380250006 0x3f40648959019e 0x18e40bd41178226 0x7940078087063e))) (q (q (w 0x256407e803082f7 0x44e089811702f6 0x45e00787a7010d 0x51c3868cdd0025) (w 0x3c04387790efa 0x4e089811703ca 0xe5c09b83d504b1 0x12e4298853509fe)) (q (w 0x2b0c4f984770abe 0x1f2c3b282751062 0x53c24a875913ea 0x144c4c588771386) (w 0x138c278881d060e 0x9400180c70192 0x4c3528347019e 0x21c6598cc51a3a)))) (q (q (q (w 0x21a08bc113001e 0x44c1a3800f1ba6 0x189415984ee829f 0x280c4f9822d1602) (w 0x13c44f88a19060e 0x32408b84e30ef6 0x940018365029e 0x44c067800f010e)) (q (w 0x6ac49f40138026 0x130429e818d08da 0x32421b84e31dca 0x21dc2e0810f13aa) (w 0x21c01280031316 0xc2bc8013001e 0x21a067c02f004a 0x4c210800f1882))) (q (q (w 0x882009c02f019e 0x4c11f80c901fa 0x2562017c00f010e 0x8e401783b71406) (w 0x21c68b877b13e2 0x7940078013047e 0x942bc8002805f 0x2bc4ea40cf805e)) (q (w 0x8fc18f80cf1316 0xbc0f48625010e 0x3c00980250006 0x72c11784ee815f) (w 0x1d0c0d381a90f32 0x19c0b08c610192 0x2f0c2608bd10472 0xbc0578e970032))))))) (q (q (q (q (q (q (w 0x21c009823f063e 0x5540128003001e 0xbe4f8813e8027 0x48c41b87830db5) (w 0x38c0b94087960a 0x1b14201821707ae 0x3a4091810d05da 0x1d943528347040e)) (q (w 0x20dc3c1882b028e 0x1ebc62b84a50b26 0x1f745b881d51062 0x2be2a78b05106a) (w 0xdac2c482350e05 0x27c47a18bef1442 0x31c3bc877b04ea 0x33e22183470026))) (q (q (w 0x1e6470b8ae100d1 0x714372813d0ec2 0xd1c00980cf0956 0x832034c4b3094a) (w 0x112430540cf88ca 0x43e001896681c7 0x3a000c04d0001 0x4bc8314113892e)) (q (w 0x48e25a8272822f 0xf9209ec92f1819 0xd1c2ba413f8986 0x5860098270829f) (w 0x46206dc13901b5 0x4c2a541198d22 0x5ee36d85e682e7 0xa0a069c0d30b15)))) (q (q (q (w 0xf9c007418d9b3e 0x6a61f0800e834f 0x3a0d5c3f5001d 0xfac00741c587d2) (w 0x72e2bf80c8801f 0x32208fc11f0191 0xf2406441e38786 0x7ee1db80c883cf)) (q (w 0x3220fac1f50191 0x7b406441f983f2 0x7ae0f580c883db 0x322106c3210191) (w 0x66c0ca40c98366 0x6ce0cd820a832b 0x103a105c19b0765 0x194c129419b8336))) (q (q (w 0x94c24981f0842f 0x8d604f896c845f 0x234c0bf83cb13b5 0x18d4117835b0f86) (w 0x8bc04f804d12da 0x8fe11787c282ff 0x234c0bf8dd71221 0x6d44474243847e)) (q (w 0x170448842558486 0x96611f88d302fe 0x1a0c078810b0065 0x109c12089df0b8e) (w 0xf2c2bd894481e3 0xcc0fd854d0c6a 0x14744b484b309aa 0x288c5ae81230d32))))) (q (q (q (q (w 0x3c43f887ef0eaa 0x1e4c22d805f00ca 0x25cc2138571094a 0x90c447825504b2) (w 0x24444af88570482 0x8d411f88d302fe 0x1d040b9405f845e 0x2da078c23902c2)) (q (w 0x37cc3f88763057a 0xe02091c8050666 0x25140af8597037e 0x1ae415e81d90a7e) (w 0x43c4af885703d2 0x3f43eb870b00be 0xccc332832d0532 0x189c312827d100a))) (q (q (w 0x31c2f881230c66 0x1fd450b888f0b52 0x223c630805f021e 0x90402f810f142e) (w 0xca091c2170e7a 0xbd44a2417f8c6a 0x1fc43b1803303f6 0x2da0bfc17f1be6)) (q (w 0x48c4f88a9d0256 0x48e12085a902fe 0x4165ad810515b5 0x109409d86590701) (w 0x2adc38885ef0616 0x1d6403183471426 0x3f40ec864d128a 0x41401982bd02e6)))) (q (q (q (w 0x21f42d4895f10ae 0x14544b48443060e 0x392031c05f021e 0x1b243ac87351426) (w 0x25141a380db06da 0x8dc01982bd01fa 0x215c03182470492 0x223c14b85a912be)) (q (w 0x25a4221887d142e 0x1a6402f810f0a2a 0x1aa031c12311a6 0x18c1bf80d106a2) (w 0x184c4b6892d171e 0x43c50b83410c06 0x15ca031c69700be 0x29040f48307022a))) (q (q (w 0x25b412080f10066 0x18c50b888f11a6 0xca035c05f021e 0x385c0e7879b0182) (w 0x27c4b484a50886 0x1ac2698515060e 0x285c44780671222 0x18c469805f021e)) (q (w 0x1a3c2e78d4280d7 0x3061a8850d192e 0x30413b82170be9 0x385c3c882751426) (w 0x19c04f844310fa 0x25a42528697111e 0x30602f810f14f6 0x29c4068c5ff04a5)))))) (q (q (q (q (q (w 0x22044958d4307e6 0x15e453d80c11b0a 0x1ac026869706a2 0x18c469892d142e) (w 0x382a031c05f021e 0x164413a81d30faa 0x3664212816910aa 0x16a431881670eae)) (q (w 0x16442a1814c80d7 0x3063528f1110aa 0x36e1be8855128d 0x36c31b82b90ccd) (w 0x1ac0608945055e 0x20d440687ef0616 0x148c447895f0ff2 0x21f4252806312e6))) (q (q (w 0xc1c28a89690886 0x1e2c496805f021e 0x2442035c857092a 0x20dc273876306de) (w 0x234186896d02ba 0xc2c1458855084a 0x148c447895f10ae 0x21f40318973060e)) (q (w 0x43c28a89690886 0x306108892d00be 0x215431886550ccd 0x2864401830d06fa) (w 0x19f406087f51426 0x140428188d30d0a 0x1b5c7c08e171322 0x1ac3cc87bf0fba)))) (q (q (q (w 0x257c42b84950f16 0x21f4252806312e6 0x14544b48443094e 0x43c1838523111e) (w 0x16240c9406b80be 0xa244b640c183a6 0x108446986250c62 0x3e044c8809b05e6)) (q (w 0x19646fe87911006 0x148c44780c100d6 0xc1c252806312e6 0x14544b4844310fa) (w 0xa22035c05f021e 0x26e04d82f30c4a 0x2f94185808d0541 0x203413a8a130fba))) (q (q (w 0x56c469809b1006 0x385c4c88421004e 0x25cc291888f1f02 0x21f418384a500c6) (w 0x43c28a89690886 0x19ba013c96d00be 0x284c40385f505de 0x26e32c87910f2a)) (q (w 0x196404d8103004d 0xc1c252806312e6 0x14544b4844310fa 0x632013c05f021e) (w 0x385c42a815b0f76 0x26e22184a512de 0x2f942f981e11cf9 0x1e4c13a8a13153a))))) (q (q (q (q (w 0x10ac32a809b0f22 0x18c438387f3084a 0x4e422184a50b52 0x30615781a48137) (w 0x36e3c98a191e21 0xe5c1a685070595 0x3044a286a50122 0x1d343ba818907b6)) (q (w 0x257c06d85290e36 0x9c09c813b125a 0x2f943c98a190eca 0x1e44509830b04ea) (w 0x145443e89690886 0x25cc3ca87d9043a 0x1294291888f00c6 0x24602f810f060e))) (q (q (w 0x16c431b841504a1 0x17bc33385f50cde 0x2f9418580910ca6 0x1e5413a8a13100e) (w 0x25cc4af88570f22 0x21f418384a500c6 0x14544b4813b0886 0x17c0878523111e)) (q (w 0xa2c1b74091804e 0x244450987630692 0x23427387d50fc2 0x1e2c366837d0422) (w 0x1740ad815911a6 0x385c4c8849508c2 0x26c4b6809112de 0x1ac09d8139004e)))) (q (q (q (w 0x148c447895f10ae 0xc1c252806312e6 0x14544b4844310fa 0x9e496805f021e) (w 0x181c19f81750185 0x1284149405d809a 0x111c22480170986 0x181c02f810f0a2a)) (q (w 0x24540b04017804e 0x174134891103ee 0xc1c03184370262 0x17c0878523111e) (w 0x89c2fc405d804e 0x111c01386070892 0x1ae02f810f0a2a 0x10dc02e80e10261))) (q (q (w 0x176013805f021e 0x1ac02e80170ffd 0x17632980c0802f 0xb7c0a7801712d9) (w 0x9c3e188d312e6 0x31cc403401780c6 0xdfc02681f70796 0x1f0c4698067002e)) (q (w 0xc1c4478027125a 0x18c02f810f0a46 0x10427840178d32 0xa6c54c402780b6) (w 0x9045818e3e80bf 0x5e00b897080c7 0x119402d804109d5 0x2361de837e80d7)))))))) (q (q (q (q (q (q (q (w 0x1554040842508f9 0x644b240818c82 0x3c0e280aa8033 0x24621380e6801f) (w 0x1d8c04dc7eb0cad 0x26a060c8371062 0x3481c409b93ea 0xe8c0508194801b)) (q (w 0x36e50b89b88187 0xdfa070c1370445 0x127c04040e58026 0x39e2c28b0a8103) (w 0x3c60b881f51555 0x82081c1a70349 0x2752082c11f025a 0xd4449d4115809a))) (q (q (w 0x4546a488e28247 0x79c4eb86a5036a 0x4ae1b2901b12b2 0x7d405581ab0385) (w 0x4ae09589d48263 0x1c5209cc1e713ad 0x9ac06682a901e2 0x3bec12787d10286)) (q (w 0x48c095893b06f6 0x2e4a078c3fd020a 0x4f4183812b894a 0x1a944ea8639064a) (w 0x45409c802d12aa 0x3c40108123020a 0x2ca444e410587fa 0x414471831f01e2)))) (q (q (q (w 0x15e435281150c72 0x27541fe80f10042 0x416016895881e3 0x1112078c13901e2) (w 0xabc1c441238396 0x3bec5a287d08273 0x4ee525814306a2 0x1a5c0d285e50bfd)) (q (w 0xf5409d8351070e 0x3c40da81df080e 0x4ee4ea8115064a 0x1f7450b83150005) (w 0x6d409d81df0f02 0x20a209dc9d501e2 0x183c4eb8bed15a2 0x3c40eb8115064a))) (q (q (w 0x1dfc50c87e30af2 0x840eb840b0ef6 0x3c41fe813b113a 0x24ec4ea8115064a) (w 0x4560e3893a81e3 0x24ec07881c712d9 0x4ee084895881e3 0x40e33586530205)) (q (w 0x248400981b51139 0x45409ec96d01e2 0xc0c4df414d93aa 0x2484009889d16a6) (w 0x56608a896d01e2 0x5340ac8a171365 0x2484009889d13aa 0xcc08a896d01e2))))) (q (q (q (q (w 0xc0ac81fa82b7 0x2484009889d142e 0x53408a896d01e2 0xae4337415993aa) (w 0x274625880f07aa 0x1a4426409d864a 0x5644aa8347013a 0x1a5c00189bf094a)) (q (w 0x21c434c8a170a3a 0x2484009889d130a 0x5344ea815b01e2 0x14da034c11512da) (w 0x1dea04ec3070082 0x4f20accc45005e 0xdda09ec9d5008a 0x1144b6415b9ffe))) (q (q (w 0xc4057895482bb 0x1a44eb88710006 0x3c4490815d027a 0x13c424380c88007) (w 0xc40bb8b410246 0xc02d852300be 0x24840ae8013113a 0x21c4057400381e2)) (q (w 0x3c4490815d027a 0x1a44eb803112aa 0x6ac0cb81a4815f 0x17c0918da71276) (w 0x2bc4d9805b0a46 0xc0fa81eb0156 0x24840ae8013113a 0x1f42001c9d501e2)))) (q (q (q (w 0x1a24346821f1cc6 0x1c403782b50156 0x5dc0be8145006e 0x174094400d801a) (w 0x6c40178955100a 0x1a44eb898510e2 0xc5fc88e31276 0x275201bc0f11242)) (q (w 0x227401b89b3142e 0x3c4490896d0026 0x25c22a8536806f 0x1bc630889c80df) (w 0x1b7441886b30a7e 0x1a9459a875f13ea 0x18e405a832312aa 0x2fe4471806913ae))) (q (q (w 0xdc00180f11242 0x704187403793aa 0x381c4f3840b0cb2 0x1dec3dc88050252) (w 0xc943e1811d0886 0x31c4c288710c72 0x4c03489d70006 0xdc01d80f11242)) (q (w 0x25b401089d51276 0x6ac0ad40219366 0x16c2328da70202 0x4c020889d01ba) (w 0xdc0e3896d0042 0x8649d80f11242 0x255400280b5002d 0x1a44eb854f01d2)))))) (q (q (q (q (q (w 0x24845fc88e30042 0x24c2002c00301e2 0x285c31c889d0646 0x238c010806913ae) (w 0xc078892117f2 0x164ea80051366 0x416c7bf86eb0341 0x20dc18c87630eaa)) (q (w 0x1ad44f384ab1eca 0x25b42598639079a 0x201444e800b0076 0x47469f877b0f72) (w 0x31c4c288710a9e 0x248403489d70006 0x14010893b01e2 0x2fb40e68dac806f))) (q (q (w 0x297431c83cd001a 0x1a44eb80030a46 0x16c49d80050042 0x24844b68013113a) (w 0x275401b89b301e2 0x4dc13b8118801b 0xd641578139070e 0x25543528b9280df)) (q (w 0x275c20680b50626 0xa1c71e407180d2 0x7b41fd80ab02a2 0x18e4252807103f2) (w 0xc03489d714f6 0x275449d800b034e 0x1401b89b3001a 0xa340ac40038042)))) (q (q (q (w 0x26144388a171366 0x4c44e806913ae 0x25b44ea80f11242 0x1649d81c711c6) (w 0xcbc18e88550715 0x20a43e186370c52 0x21c449d803b105a 0x1a44eb8557130a)) (q (w 0x4c44e800303be 0x1294078892112da 0x4544ea814d000a 0x6d42e088e68007) (w 0xbec30c40058006 0x7241528669036e 0x1dec39e88050816 0x8f431f818b014a))) (q (q (w 0x25c4473800d863e 0x141bf8001036a 0x14da002c1550006 0xcc4f0845503fa) (w 0x2502010c00501ba 0x3240fd83a1070e 0xd14076895904ee 0x28bc1b98a030392)) (q (w 0xde11e87630e8a 0x1ec01b87f107f1 0x18d404d875105ba 0x3740fe831f047a) (w 0x6d40f389e0806f 0x15c0be406986fe 0x1d141b982a501da 0x1c618f823d0ec6))))) (q (q (q (q (w 0xde001803700d1 0x8f403886350c5d 0x43c23280270842 0xc01080dd006e) (w 0xde00b800500d2 0x115429281410d71 0xdc47488e701d6 0x1600280dd0042)) (q (w 0x134010c5c106fd 0x1334012827f1142 0x17044514037802e 0xc106837f0026) (w 0x79c0724069802e 0x1a403dc03d00e3 0x228a034c005002e 0x3400140ab807a))) (q (q (w 0x27cc4da8832801b 0xc082863f047a 0x17041bf8069001a 0x2782006c003002e) (w 0x1ec00680f70af2 0x2332006c005002e 0x54a034c01300a2 0x1600688d3000a)) (q (w 0x94c29b81d103e1 0x109c0298ed2801b 0x6d44e140538c7e 0x288c0858b5700f7) (w 0xc12090590ec2 0x4162057c00506fe 0x2bc08740e98482 0x3c60108002815f)))) (q (q (q (w 0x1a0426d853f0019 0x42c28c84270b8e 0x281412087611446 0xc1bf80e90ebe) (w 0x3608780af000a 0x2fcc41887eb13bd 0x400c0f740af8ab6 0x22074c4270966)) (q (w 0x194c188866b083a 0x270c28c825303e2 0x288c40382dd01d2 0x1fc43f787eb0eaa) (w 0xc7c31a823d13be 0x43c00b80050002 0x2600681b50006 0x2ac01e80af006d))) (q (q (w 0xc0878009004a 0xa92004c017000a 0x1cf4006c40b1b3a 0x411e818b0ef6) (w 0xcac2e0837f024e 0x2400b800308ca 0x2be07a86f2806f 0x18a074ca1713c1)) (q (w 0x7fc1a380f30842 0x119415e83b912b2 0x7fa031c1e90c4a 0x119427880f39596) (w 0x8ac24c40f797a2 0xa745ad8277000e 0x35343af86dd140a 0x3dc076812506be))))))) (q (q (q (q (q (q (w 0x8647a8826d0582 0x26c3a880630336 0x3a421981e90c4a 0xdc002837f0482) (w 0x5c19580030012 0x2f4407980ce800f 0x6d409389e10132 0x1e0048037000e)) (q (w 0x8601080e50155 0x27cc334805d12b1 0x1dec3bf8a190fc6 0xcac450893f148e) (w 0xc00386310af2 0xde00280170012 0x17602680d713c1 0x316c16c82c50b39))) (q (q (w 0xf5c5b5874f01f6 0x36c45ba8b690e7a 0x18d418f823d03ae 0x262c001803f1386) (w 0xec44ac8bd10af2 0x2ac2bc89e1045e 0x24001802100ba 0x1400b8007006e)) (q (w 0x24c0098120800b 0x1e00288d300a2 0x239a004ca17021d 0x14a002c005000e) (w 0x1e2ad80770cfa 0x24fc22a805905c9 0x864a080dd00f6 0x1ad441887eb16c9)))) (q (q (q (w 0x844a0855b0c62 0x8649f81870c06 0xa5c01bc1b5003d 0x43a010c10f0042) (w 0x1bc4ac403f81aa 0x109c5b286610fce 0xa5c00f86310f86 0xde401f80250156)) (q (w 0x24fa010c10f0042 0x13cc01d803f836a 0xc00280170042 0x9410d88a08077) (w 0xc0028021021e 0xfa010c03b002e 0x9401e8297006e 0x140108017021e))) (q (q (w 0xa5c2bc825c8043 0x2282002c021000a 0x233a000c04d0002 0x11400240219bae) (w 0x98405a8958806f 0x1c5c04a84168077 0x43426785470af6 0x20c478c8b130d66)) (q (w 0x51c3b187551446 0x1f9c3f887ef0fd6 0x91c063842713be 0x1a941a383230c7e) (w 0xec0da8896807f 0xdfc01b80050006 0xec6eb80028077 0x19c53b405386fe))))) (q (q (q (q (w 0x14c4dc80598646 0xec1bf80370006 0x23a40dd88dc80a7 0xdc001803b00a6) (w 0xfc001403b86fe 0x239c00280b512b2 0xdfc01d89e1136e 0xee0028233006e)) (q (w 0xfe0028097013a 0x149409a847f1f61 0x25c232805b004e 0x16445040278082) (w 0xfc47389e1004e 0xdc002800306fe 0x15e449f40278076 0x141198026806f))) (q (q (w 0x904318806c804f 0xfe1bf816b0077 0xfc029c1c7119d 0x250201fc0050006) (w 0x1401f8059838e 0xf7c055403f804e 0x1cc0da8697000e 0x9c001803f009a)) (q (w 0xc01d837e800f 0x1fac5b0403b91ce 0x256435286b31062 0x411e863f074a) (w 0xfe2ad80050006 0x20c43d787eb035d 0x26dc07f855b0d66 0x4244ac8f390d4a)))) (q (q (q (w 0xec01f80050006 0x1c47389e1136e 0x12003c579004e 0x852003c007197e) (w 0x1d441ca80ef058e 0x8f404d8aad0ed2 0x21dc04840278c6a 0x119422a89b71316)) (q (w 0x2e6449a403b8166 0x1a942bc8631008a 0x10ba01fc1a912b2 0x24d4352808b04c2) (w 0x1760d489590af2 0x180c0c38261112d 0x114119837f070a 0xee01d888a80c7))) (q (q (w 0xdfc1df80770099 0x86c2bc80630076 0x2564352800f040a 0x6ec4d7403b8352) (w 0x114119805d06fe 0x18e01d821b0af2 0xec10d803f126d 0x17403b89ae807f)) (q (w 0x15e401d8063007e 0x6a44ac86a50436 0x1412e81c703e2 0x16400382970006) (w 0x84c1bf4007800a 0xdfc1f880268077 0x2564473898b10ee 0x8449a403f8006)))))) (q (q (q (q (q (w 0xc2bc81b5007a 0xfc00281a7000e 0x78c0c883bd06fe 0x69c1ea80070756) (w 0x7c4002800f015a 0x42c4138af68043 0x119419a403f848e 0x6d4046803f136e)) (q (w 0x78c4ac82030322 0xc002803d0756 0x1f0c49f403d800e 0x25640c8837f02de) (w 0xef40f182650756 0x840e3803d0006 0xda003c005000e 0x160028007038e))) (q (q (w 0xc46785c11281 0xb72003c93f0126 0xa943aa82f90c0a 0x20dc0ea84a30392) (w 0x2ec15b87ad0e7a 0x153c0c580a515d2 0x132010c23d0c6a 0xde08780511546)) (q (w 0x278419580210001 0x233c4968037021e 0x1e0018005000e 0x195c41085850cf5) (w 0x2a741268b0b06d6 0x1cec39e827513e2 0x271409b82771c4e 0xd640898139070e)))) (q (q (q (w 0x21ec12080c71e92 0x39c2f44021931e 0x123c1c68369026e 0x32cc36d827707aa) (w 0x1df414e8c450956 0x27d413a86dd140a 0x17ac05c87590ebe 0x263c4f0832b0042)) (q (w 0x9042e0827f10f6 0x43c0028003018e 0x2003c007002e 0xc003837f1546) (w 0x12003c10f000a 0x7ca003c0070306 0x140018001047a 0x15ea010c0f1002e))) (q (q (w 0x32201bc44b1dba 0x3201ec4ef02c6 0x1d7c4fa86dd0efa 0x90402d80310172) (w 0x278419580030a46 0x37a417d80d2801b 0x17a41a4844d0652 0x32e47138633026e)) (q (w 0x1f8c0bc8a291c86 0x27c454e873f0136 0x3b4011805704ea 0x1de43bd877d0efe) (w 0x77c173875b141a 0x90406388a310f6 0x75439540238656 0x252c622840b0666))))) (q (q (q (q (w 0x29c04d877d100e 0xcac011800d0c6a 0x263c43d89e10a46 0x250449382411146) (w 0xda006c003000a 0x11d4064802b0a7e 0x2fc16e8f990b96 0x2a743ee803500ea)) (q (w 0x20340be82750eaa 0x4c4401880f100a 0x25640cc8d851f3e 0xc7c4c7805f005a) (w 0x29740d68523047a 0x1241a889e10c6a 0xc00289411a86 0x28c0c24023824e))) (q (q (w 0x5f426081b3032a 0x9bc4a6803509da 0x8c1058f4902ae 0x1246a180cd0bd2) (w 0x148c0d6894106a2 0x49c002800113c2 0x228c0038017001a 0x285c473400d8042)) (q (w 0x1e0068885000e 0x224009820d06fd 0x1c00b80050006 0x79405d8002801b) (w 0x5c00680050aae 0x834493400d800e 0xc22889730026 0x340038973000a)))) (q (q (q (w 0x249c02689e08043 0x3400389730026 0x344b98021048a 0x234a006c0050006) (w 0x1c006802180d2 0xbec2c38460800f 0x19cc1948d9b1c16 0x18cc20883491042)) (q (w 0x390c5148cb91c4e 0x1cfc04d87e30fba 0x41c02389f1153a 0x1df43bf878101ea) (w 0x1f7c3ad8a0d0ef6 0xdfc12081df0656 0xcc006c0050006 0x8e0008007002e))) (q (q (w 0x18145e481650e79 0xb740ea84a305fa 0x30cc20582290666 0x26c3be88070ea2) (w 0xdfc11e831f0c6a 0x5c0018023000a 0xd608582208057 0x79c00b800d0055)) (q (w 0xc00b8245000e 0xdfa006c0050046 0x1c00b801301ae 0x1c400b4023801a) (w 0x1c0018023048a 0x360068017000a 0xcc0288d0b0125 0x1c44280030012))))))))) (q (q (q (q (q (q (q (w 0x3447388d3000a 0x239c028809304c6 0x3446980050006 0x972003c00d0042) (w 0x1e0038297047e 0x2f8446e4009877a 0x3647388e9142e 0x239a010ca171269)) (q (w 0x78c00340238bca 0x285c02a89348057 0xde005825d1282 0x1c002802b001a) (w 0x2d6c3f588310c6a 0x8412e400d8006 0xeac4ac816f0216 0xdfc00680030016))) (q (q (w 0x36a005c023000e 0x183c00589e116ba 0x1fac5118831001a 0x140018b5b0fde) (w 0x201c081400b86fe 0xc8c25287eb127e 0x142f2863516b6 0x2c14b837f000e)) (q (w 0x1c1de800b8006 0x140038037001b 0x2e00580510006 0x1c043f588070345) (w 0x8614b85e513c2 0xc002800d0016 0x4241c289588017 0x36001800706fe)))) (q (q (q (w 0x2262011c007077a 0x1cc32a88550682 0x96c33382f30b26 0x1f7425280550102) (w 0x155c41988350fc6 0x224441d88a30c1e 0x350a01bc6351142 0x37c40a82ab0236)) (q (w 0x26e40d38117168a 0x1a5c1a1894107be 0x8cc028803704ba 0x2c00680230042) (w 0x2e0018005000e 0x1c12e87c300a5 0xc0a7800d8016 0x4ec1bf802b13c2))) (q (q (w 0x9844dc4021800e 0x8c352812a8047 0x4244ac86350646 0x1c0028021142e) (w 0xac006800306fe 0x18416180828043 0xb6423a81c90e5a 0x1b745028ce905ba)) (q (w 0xbd404d875f0ea2 0xc8c31a82471146 0x340158021029e 0x4ec001800b06fe) (w 0xeac0034021800e 0x194c252866a8047 0xd1c01383d5034a 0x1d4462d802312b2))))) (q (q (q (q (w 0x91c002809b100e 0x21dc4c5837f0042 0x3400183230c6a 0xc31f8bfa8057) (w 0xac4f080050aae 0x1b22015c02106fe 0xa040de8735015e 0x1a0401387270d0e)) (q (w 0x28140e485c50096 0x1d643af8c090dba 0xd1c16282c70586 0x1fc0118959016e) (w 0x3bc62d82dd05b2 0xc8c04d8aad0ea2 0x91c063800b0c6a 0xdfc010800d0006))) (q (q (w 0x9e09989b88047 0x9c2a8810b1b19 0x91c0028a170c6a 0x67445140278006) (w 0x18d412380c10c1e 0x840158023004e 0x14001837f001a 0x692004c0090043)) (q (w 0x25040d380df0bfe 0x1c00489e10d2e 0x1a004c0210016 0x246be80210466) (w 0xc8c0018635000a 0x1140034009801a 0x644003400b8012 0x3600380590012)))) (q (q (q (w 0x3400280550005 0x8e17489588043 0xe5c05681810661 0x6941fe83d5001e) (w 0x387417986670ca6 0x97450b8865094a 0x20cc3f1882b0eca 0x155c00186310d6a)) (q (w 0x1a940038009000a 0x1c0118347001a 0xcc2007c0210012 0xbcc5c8859b0372) (w 0x1f8c3ee81dd0b26 0x1ad44198835094a 0xdfc007883b0c62 0xc004800707fa))) (q (q (w 0x34002800b0aae 0x1c0a7813a801f 0xdfc0078003001a 0x18c437a8022801f) (w 0xc00580fd0aae 0x340048007000a 0x24133837f001e 0x543ff4003800e)) (q (w 0x1e196824a800b 0xc22483531641 0x2e14882d08013 0x3628d84c10071) (w 0x1e0c3aa80290209 0x203c2ab85530a86 0x3e25281a30f5a 0xa00ac4c118d1)))))) (q (q (q (q (q (w 0x176c00140218bc2 0x9e21b80028047 0xa014c6450005 0x95c001402b8782) (w 0xe62ef8002806f 0xa01fce650005 0xf3c001404796ee 0x12e77280028093)) (q (w 0xa026cadd0005 0x4fc00140519eb2 0x156170800280a7 0xa02bc14b0005) (w 0x112400140598c0e 0x17604f800280b7 0xa02fc9cb0005 0x274c0014061831e))) (q (q (w 0x1a6100800280c7 0xa036c2250005 0xe74001406f8836 0x1ce1d6800280e3) (w 0xa03ac0e30005 0xa5400140779e36 0xe0a4800280f7 0x46c002407f8476)) (q (w 0x640158020800b 0x12e00680218096 0x1e406280a10079 0x1a201ec0270086) (w 0x10402a803d008e 0x15c013805b025a 0xb400184c30476 0xb3c0618078807b)))) (q (q (q (w 0x2a424588b70086 0x18411d80270032 0x2415786f10986 0xd4400680550416) (w 0x12004c03d00b6 0x155c1b14005825e 0x16c038820d0096 0x75c7b3400d86a2)) (q (w 0x34007803d0012 0x974450832b00ce 0x16002887712e2 0x1d2004c05b0545) (w 0x104107802d0016 0x38403a400b825a 0x19a40cf865302be 0x1c343f182db0d6a))) (q (q (w 0x1df43bf874f1432 0x2c0eb8a470ef6 0xcac31c80670e32 0x844b8825d1142) (w 0xdc147822b0582 0x241a8805b000a 0x350c01b807e800b 0x2784002812700be)) (q (w 0x17449f837f197e 0x1ac0208052800b 0x4c4b8400988ca 0x184001400b9142) (w 0x8ec024801a801b 0x38ac347800f8982 0x71c005401980de 0x6e4c58005127e))))) (q (q (q (q (w 0x32010c0291919 0x16c1bf82a3007e 0x5a013c93f0036 0x32c0138013038e) (w 0x4e02e893f0036 0x6e09380711a85 0x42013c9130009 0x1a3c007806f0056)) (q (w 0x4602d8359002a 0x12945c986250031 0x7c4ac832b0d4a 0x4400b805b13c2) (w 0x4a00ac93f197e 0x744ac40098012 0x21dc4c589e1003e 0x4400b80150012))) (q (q (w 0x24fc009801b004e 0x262c0024009997e 0x46042893e800b 0x7c4ac82390361) (w 0x24002801113c2 0x3c0314005927e 0x1cc037893f1c56 0x1da004c00500b6)) (q (w 0x18c1ae846d024a 0x4c260856b080a 0x2c840268e6c801f 0x16c72b8517097e) (w 0x8400640118026 0x36002800f06a2 0x366c2cc862b1a69 0x1f742aa806517da)))) (q (q (q (w 0x20a4027873f0fc6 0x77c3be877f0f02 0x129419182390fbe 0x3c01f86b8802b) (w 0x547c6893f000a 0x21dc35581c712e2 0xdfc00f89c31316 0x240028011099a)) (q (w 0x3c03d893f001a 0x160098005127e 0x4c002805914b9 0x1405889b6800b) (w 0x3601482088013 0x8aa007cd4100d9 0x82a008c28f05a2 0x4e1a881430272))) (q (q (w 0x8c01c800f00ad 0x15c06886a6801f 0x307402240038006 0x153c1bf82e912b2) (w 0x5600289b713c2 0x153c08581df0705 0x25c404389590062 0x26dc4c58877002a)) (q (w 0x141bf893f003e 0x18a432d401593c2 0x3c241878c9b0cde 0xc44ac8cb30c32) (w 0x144db802510ee 0x24fc00f832b0816 0x1f247b28672802f 0xa7431486370462))))))) (q (q (q (q (q (w 0xbf417c866919c2 0x156c7298207062e 0x31140db80170216 0x1dec39e88050816) (w 0x32fc4b8832b005e 0x26dc4c58877002a 0xdfc49f801f000a 0x6dc088401593c2)) (q (w 0x345c619848d000e 0x4743bd873d100a 0x32fc4b886390362 0x21dc4f080150472) (w 0x7c00289b71316 0x644003c37f127e 0x5e0198006802b 0x5c0ef85510675))) (q (q (w 0x144db801512e2 0x1ae200ac93f003e 0x1c0398015011e 0x5e6538006802b) (w 0x1c9c1ff82790ded 0xe6c315807d0302 0x10a412f82d905ae 0x135c26e80ef0d02)) (q (w 0x1d4c29c8ba5017a 0x1d843af87651446 0x42c2a88af70eb2 0xeac4ac8347002e) (w 0x26dc4c588770646 0x5411c8007000a 0x5e1bf893f003e 0x43436682c502d9)))) (q (q (q (w 0x7ec003401981f2 0x18ac00c83fe8037 0x2fb425580d902f6 0x288c3a987e30efa) (w 0x1d7c4fa83d707b2 0xd1c59a8c4b0ec2 0x262c43b801b12b2 0xdfc11c8005136e)) (q (w 0x7c00b8971063e 0x25c401a8015127e 0x7c00289b7002e 0x5e00a837f127e) (w 0x94c2ac87e30df5 0x25643128b350ebe 0x2c06e81fb0d72 0xc8c1bf81e301d6))) (q (q (w 0x2c042803a8017 0x7c0038015002e 0x4cc1334007927e 0x24fc003801f0466) (w 0x9400480008017 0x1c00f800b12e2 0x144db89e1127e 0x20dc13b829e8013)) (q (w 0x14428386a70e2a 0xb46a18959045a 0xc8c4f0811f01ba 0x228400f80090002) (w 0x26dc65f8971004a 0x2649f8007000a 0x4c10582af1035 0x2284000805f0012))))) (q (q (q (w 0x26dc65f8971004a 0x2649f8007000a 0x228402f835103b5 0x241de8971004a) (w 0x24fc0038005136e 0x7c18f8f908017 0x9400083651072 0x24fc00483bd12e2)) (q (w 0xf540038005136e 0x4452b40138016 0x10ec00780031a86 0x2c0d58013001a) (w 0x2284000805f0762 0xef40318971004a 0x26dc00383510012 0x174002805b127e))) (w 0x45e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h30 h36 h44 h52 h56 h58 h60 h63 h64 h92 h94 h100 h111 h117 h120 h122 h123 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R u1 Z5 1),(R u1 Z5 1)⟩,Z802,(R (R Z1627 u28 28) u30 30),Z2632⟩,⟨⟨Z267,(R Z3938 u63 63),Z267,Z267⟩,(R Z943 u27 27),(R u101 Z1934 101),(R u57 Z2926 57)⟩,⟨⟨Z454,Z4010,Z454,Z454⟩,(R u71 Z1161 71),(R Z2194 u44 44),Z3412⟩,⟨⟨Z602,Z4089,Z602,Z602⟩,Z1381,Z2374,Z3618⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3855,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z845 65),Z1712,(R u37 Z2719 37)⟩,⟨⟨(R u71 Z320 71),(R Z3957 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z994 u28 28) u52 52),(R u56 (R u36 Z2023 36) 56),(R u57 Z3110 57)⟩,⟨⟨Z479,Z4028,Z479,Z479⟩,Z1194,Z2262,Z3454⟩,⟨⟨(R Z675 u30 30),Z4122,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u94 Z1476 94),(R (R Z2485 u111 111) u128 128),Z3665⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3898,(R u65 Z71 65),(R u65 Z71 65)⟩,Z879,Z1765,Z2772⟩,⟨⟨(R u71 Z362 71),Z3974,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1023,(R u121 Z2096 121),(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z520,(R Z4048 u27 27),Z520,Z520⟩,(R Z1232 u120 120),Z2330,Z3512⟩,⟨⟨(R u7 Z725 7),Z4142,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u94 Z1541 94),Z2560,Z3724⟩⟩,⟨⟨⟨Z158,Z3919,Z158,Z158⟩,Z905,(R u37 Z1879 37),(R (R Z2856 u117 117) u120 120)⟩,⟨⟨(R u65 Z421 65),Z3992,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u94 Z1107 94),Z2147,Z3339⟩,⟨⟨(R Z568 u44 44),Z4066,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u121 Z1280 121),Z2353,Z3569⟩,⟨⟨Z775,(R Z4165 u60 60),Z775,Z775⟩,Z1583,(R Z2592 u122 122),Z3764⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3829,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z807,(R (R Z1631 u28 28) u64 64),(R Z2645 u123 123)⟩,⟨⟨Z284,Z3942,Z284,Z284⟩,Z950,(R u101 Z1939 101),(R u121 Z2942 121)⟩,⟨⟨Z458,Z4015,Z458,Z458⟩,(R u71 Z1169 71),(R (R Z2217 u111 111) u123 123),Z3432⟩,⟨⟨(R Z621 u5 5),Z4093,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1390 u92 92) u123 123),Z2389,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z853 65),(R u36 Z1727 36),(R u56 Z2755 56)⟩,⟨⟨(R u71 Z330 71),Z3961,(R u71 Z330 71),(R u71 Z330 71)⟩,Z999,(R u56 (R u36 Z2030 36) 56),(R u57 Z3124 57)⟩,⟨⟨Z483,(R Z4033 u63 63),Z483,Z483⟩,Z1199,(R Z2271 u100 100),Z3472⟩,⟨⟨(R u94 Z684 94),Z4129,(R u94 Z684 94),(R u94 Z684 94)⟩,(R u94 Z1529 94),(R u57 Z2490 57),Z3701⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3902,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z884,(R Z1814 u100 100),Z2798⟩,⟨⟨(R u71 Z368 71),(R Z3979 u63 63),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1038,(R u121 Z2109 121),Z3319⟩,⟨⟨Z531,Z4052,Z531,Z531⟩,(R u57 Z1244 57),Z2336,Z3521⟩,⟨⟨(R u71 Z745 71),Z4147,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u94 Z1545 94),(R Z2566 u58 58),Z3746⟩⟩,⟨⟨⟨Z162,Z3923,Z162,Z162⟩,Z909,(R u101 Z1890 101),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z431 65),Z3997,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1125,(R Z2164 u122 122),Z3373⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4071,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R (R Z1309 u28 28) u30 30),Z2359,Z3593⟩,⟨Z780,Z1588,Z2612,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3833,(R u65 Z23 65),(R u65 Z23 65)⟩,Z811,(R u37 (R u1 Z1666 1) 37),Z2682⟩,⟨⟨Z289,Z3946,Z289,Z289⟩,Z961,(R u37 (R u7 Z1971 7) 37),(R u57 Z3013 57)⟩,⟨⟨Z467,Z4019,Z467,Z467⟩,(R u71 Z1175 71),(R (R Z2222 u111 111) u123 123),Z3437⟩,⟨⟨Z637,Z4100,Z637,Z637⟩,Z1447,Z2435,Z3652⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R u1 Z45 1),(R u1 Z45 1)⟩,Z866,Z1737,(R u56 Z2764 56)⟩,⟨⟨(R u7 Z336 7),Z3965,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1006,Z2064,(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨Z487,(R Z4037 u27 27),Z487,Z487⟩,Z1203,(R u37 Z2278 37),Z3488⟩,⟨⟨(R u94 Z697 94),Z4133,(R u94 Z697 94),(R u94 Z697 94)⟩,(R u94 Z1533 94),(R u57 Z2503 57),Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3906 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z894,(R u36 Z1831 36),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u1 Z389 1),Z3983,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1073 u69 69) u117 117),Z2126,Z3324⟩,⟨⟨Z541,Z4057,Z541,Z541⟩,(R u121 Z1265 121),Z2342,Z3530⟩,⟨⟨Z764,(R Z4152 u63 63),Z764,Z764⟩,(R u94 Z1550 94),Z2573,Z3756⟩⟩,⟨⟨⟨Z184,Z3927,Z184,Z184⟩,Z914,(R u37 Z1906 37),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z443,Z4001,Z443,Z443⟩,(R u7 Z1137 7),(R Z2169 u122 122),Z3384⟩,⟨⟨Z579,(R Z4076 u60 60),Z579,Z579⟩,(R (R Z1313 u30 30) u58 58),Z2366,Z3610⟩,⟨Z790,Z1594,(R Z2616 u52 52),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3841,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u1 Z823 1),(R u101 (R u65 Z1692 65) 101),(R (R Z2698 u100 100) u120 120)⟩,⟨⟨(R u7 Z315 7),Z3952,(R u7 Z315 7),(R u7 Z315 7)⟩,Z976,(R u101 (R u71 Z1997 71) 101),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z473,Z4024,Z473,Z473⟩,Z1187,Z2255,Z3446⟩,⟨⟨(R Z651 u69 69),Z4115,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1471 u30 30),(R (R Z2460 u44 44) u64 64),Z3658⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3881,(R u65 Z67 65),(R u65 Z67 65)⟩,Z875,(R Z1759 u100 100),(R u56 Z2768 56)⟩,⟨⟨(R u7 Z343 7),Z3970,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1018 u92 92),(R u57 Z2076 57),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z497,(R Z4043 u27 27),Z497,Z497⟩,Z1220,Z2299,Z3506⟩,⟨⟨(R u7 Z714 7),Z4138,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u94 Z1537 94),(R u121 Z2529 121),Z3718⟩⟩,⟨⟨⟨Z152,Z3910,Z152,Z152⟩,Z901,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u56 Z2813 56)⟩,⟨⟨(R u1 Z405 1),Z3988,(R u1 Z405 1),(R u1 Z405 1)⟩,(R Z1098 u30 30),(R (R Z2141 u44 44) u58 58),Z3331⟩,⟨⟨Z548,(R Z4062 u60 60),Z548,Z548⟩,(R u121 Z1274 121),Z2346,Z3563⟩,⟨⟨Z771,(R Z4157 u63 63),Z771,Z771⟩,Z1556,Z2580,Z3760⟩⟩,⟨⟨⟨(R Z192 u100 100),(R Z3934 u60 60),(R Z192 u100 100),(R Z192 u100 100)⟩,Z918,(R u37 Z1914 37),(R u57 Z2922 57)⟩,⟨⟨Z450,Z4006,Z450,Z450⟩,(R u7 Z1146 7),Z2189,Z3390⟩,⟨⟨(R Z596 u92 92),Z4085,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u94 Z1331 94),Z2370,Z3614⟩,⟨Z798,Z1600,Z2621,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3826,(R u1 Z6 1),(R u1 Z6 1)⟩,Z803,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2641 u123 123)⟩,⟨⟨(R Z269 u5 5),Z3939,(R Z269 u5 5),(R Z269 u5 5)⟩,Z945,(R u101 Z1936 101),(R u57 Z2927 57)⟩,⟨⟨Z455,Z4011,Z455,Z455⟩,(R u71 Z1163 71),(R Z2195 u44 44),Z3424⟩,⟨⟨Z605,Z4090,Z605,Z605⟩,Z1384,Z2375,Z3619⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3857,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z847 65),(R u36 Z1723 36),Z2722⟩,⟨⟨(R u71 Z321 71),Z3958,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z995 u28 28) u52 52),(R u56 Z2025 56),(R u57 Z3111 57)⟩,⟨⟨Z480,Z4029,Z480,Z480⟩,(R u56 Z1195 56),Z2265,Z3458⟩,⟨⟨(R Z677 u30 30),(R Z4126 u60 60),(R Z677 u30 30),(R Z677 u30 30)⟩,(R Z1499 u125 125),(R (R Z2486 u111 111) u128 128),Z3666⟩⟩,⟨⟨⟨Z87,Z3899,Z87,Z87⟩,Z880,(R u36 Z1773 36),Z2773⟩,⟨⟨(R u71 Z363 71),Z3975,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1025,(R u121 Z2100 121),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z522,(R (R Z4049 u27 27) u63 63),Z522,Z522⟩,(R Z1234 u120 120),Z2332,Z3514⟩,⟨⟨(R u71 Z736 71),(R Z4144 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u94 Z1542 94),(R (R Z2562 u52 52) u58 58),Z3733⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3920,(R u36 Z159 36),(R u36 Z159 36)⟩,Z906,(R u37 Z1880 37),(R u56 Z2862 56)⟩,⟨⟨(R u65 Z422 65),Z3993,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u94 Z1117 94),Z2150,Z3351⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4068,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1282,Z2354,Z3570⟩,⟨⟨Z776,(R (R Z4166 u60 60) u63 63),Z776,Z776⟩,Z1584,(R Z2593 u122 122),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,Z808,(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z2646 u123 123)⟩,⟨⟨Z285,(R Z3943 u27 27),Z285,Z285⟩,Z952,(R u101 Z1941 101),(R u121 Z2943 121)⟩,⟨⟨Z459,(R Z4016 u63 63),Z459,Z459⟩,(R u71 Z1171 71),(R (R Z2219 u111 111) u123 123),Z3433⟩,⟨⟨Z626,(R Z4097 u60 60),Z626,Z626⟩,(R (R Z1391 u92 92) u123 123),Z2395,Z3641⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R u1 Z42 1),(R u1 Z42 1)⟩,Z859,(R u36 Z1728 36),(R u56 Z2757 56)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3962,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1000,(R u56 Z2031 56),Z3158⟩,⟨⟨Z484,(R Z4034 u27 27),Z484,Z484⟩,(R u56 Z1200 56),(R Z2274 u100 100),Z3475⟩,⟨⟨(R u94 Z690 94),(R Z4130 u63 63),(R u94 Z690 94),(R u94 Z690 94)⟩,(R u94 Z1530 94),(R u57 Z2493 57),Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3903,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z887,(R u36 Z1819 36),Z2799⟩,⟨⟨(R u71 Z369 71),Z3980,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1046 u5 5),Z2112,Z3321⟩,⟨⟨Z535,Z4054,Z535,Z535⟩,(R u57 Z1245 57),Z2339,Z3524⟩,⟨⟨(R u71 Z748 71),Z4148,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u94 Z1546 94),(R (R Z2567 u52 52) u58 58),Z3749⟩⟩,⟨⟨⟨Z178,Z3924,Z178,Z178⟩,Z910,(R u101 Z1891 101),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z436,(R Z3998 u63 63),Z436,Z436⟩,Z1129,(R Z2166 u122 122),Z3375⟩,⟨⟨Z573,Z4072,Z573,Z573⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2361,Z3594⟩,⟨Z785,Z1589,Z2613,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z814 1),(R u37 (R u1 Z1672 1) 37),Z2688⟩,⟨⟨Z291,Z3947,Z291,Z291⟩,Z964,(R u37 (R u7 Z1973 7) 37),(R (R (R Z3024 u27 27) u60 60) u63 63)⟩,⟨⟨Z469,Z4020,Z469,Z469⟩,Z1182,Z2250,Z3439⟩,⟨⟨(R Z646 u69 69),(R Z4101 u63 63),(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1468 u30 30),(R (R Z2456 u44 44) u64 64),Z3653⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3877,(R u65 Z63 65),(R u65 Z63 65)⟩,Z868,Z1755,(R u56 Z2765 56)⟩,⟨⟨(R u7 Z339 7),Z3966,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1009,(R u57 Z2067 57),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨Z488,(R Z4039 u27 27),Z488,Z488⟩,Z1209,(R u37 Z2281 37),Z3491⟩,⟨⟨Z700,Z4134,Z700,Z700⟩,(R u94 Z1534 94),Z2511,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3907,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z895,(R (R (R u36 Z1839 36) u44 44) u52 52),Z2806⟩,⟨⟨(R u1 Z392 1),Z3984,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1075 u69 69) u117 117),Z2135,Z3325⟩,⟨⟨Z545,Z4058,Z545,Z545⟩,(R u121 Z1268 121),Z2343,Z3531⟩,⟨⟨Z765,Z4153,Z765,Z765⟩,(R u94 Z1552 94),Z2574,Z3757⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3928,(R Z189 u100 100),(R Z189 u100 100)⟩,Z915,(R u37 Z1910 37),(R u57 Z2919 57)⟩,⟨⟨Z444,Z4002,Z444,Z444⟩,(R u7 Z1139 7),Z2170,Z3385⟩,⟨⟨Z581,Z4077,Z581,Z581⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2367,Z3611⟩,⟨Z791,Z1595,(R Z2618 u52 52),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3852,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u1 Z830 1),(R u101 (R u65 Z1698 65) 101),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z316 7),Z3953,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z991 u28 28),(R u101 (R u71 Z2000 71) 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z476,Z4025,Z476,Z476⟩,(R u56 Z1189 56),Z2256,Z3449⟩,⟨⟨Z652,Z4116,Z652,Z652⟩,(R Z1472 u30 30),(R (R Z2461 u44 44) u64 64),Z3660⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,(R u65 Z68 65),(R u65 Z68 65)⟩,Z876,(R Z1760 u100 100),(R u56 Z2769 56)⟩,⟨⟨(R u7 Z344 7),Z3971,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1020 u92 92),(R u57 Z2080 57),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z500,(R Z4044 u27 27),Z500,Z500⟩,Z1225,(R u101 Z2320 101),Z3508⟩,⟨⟨(R u7 Z716 7),(R Z4139 u63 63),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u94 Z1538 94),(R Z2537 u117 117),Z3719⟩⟩,⟨⟨⟨Z155,Z3912,Z155,Z155⟩,Z902,(R (R (R u36 Z1844 36) u44 44) u52 52),(R Z2832 u63 63)⟩,⟨⟨Z410,Z3989,Z410,Z410⟩,(R Z1100 u30 30),(R Z2142 u58 58),Z3333⟩,⟨⟨Z551,Z4063,Z551,Z551⟩,(R u121 Z1276 121),Z2348,Z3564⟩,⟨⟨Z772,(R Z4159 u60 60),Z772,Z772⟩,(R (R Z1578 u27 27) u63 63),(R Z2588 u122 122),Z3761⟩⟩,⟨⟨⟨Z247,Z3935,Z247,Z247⟩,Z921,(R u37 Z1915 37),(R u57 Z2923 57)⟩,⟨⟨Z451,Z4007,Z451,Z451⟩,(R u7 Z1148 7),Z2190,Z3395⟩,⟨⟨(R Z597 u92 92),Z4086,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1338 u92 92) u122 122),Z2371,Z3615⟩,⟨Z799,Z1603,Z2624,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3827,(R u1 Z7 1),(R u1 Z7 1)⟩,Z804,(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z2642 u123 123)⟩,⟨⟨(R Z270 u5 5),Z3940,(R Z270 u5 5),(R Z270 u5 5)⟩,Z947,(R u101 Z1937 101),(R u57 Z2928 57)⟩,⟨⟨Z456,Z4012,Z456,Z456⟩,(R u71 Z1165 71),Z2196,Z3427⟩,⟨⟨Z609,Z4091,Z609,Z609⟩,(R Z1388 u92 92),Z2383,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3861,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z849 65),(R u36 Z1724 36),Z2753⟩,⟨⟨(R u71 Z327 71),(R Z3959 u63 63),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z996 u28 28) u52 52),(R u56 (R u36 Z2028 36) 56),(R u57 Z3112 57)⟩,⟨⟨Z481,(R Z4031 u60 60),Z481,Z481⟩,(R u56 Z1197 56),Z2268,Z3469⟩,⟨⟨(R Z678 u30 30),(R Z4127 u60 60),(R Z678 u30 30),(R Z678 u30 30)⟩,(R u94 Z1527 94),(R Z2487 u128 128),Z3670⟩⟩,⟨⟨⟨Z88,Z3900,Z88,Z88⟩,Z881,Z1791,Z2796⟩,⟨⟨(R u71 Z365 71),(R Z3977 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1028,(R u121 Z2102 121),Z3317⟩,⟨⟨Z525,Z4050,Z525,Z525⟩,Z1235,Z2333,Z3515⟩,⟨⟨(R u71 Z739 71),Z4145,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u94 Z1543 94),(R (R Z2563 u52 52) u58 58),Z3739⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3921,(R u36 Z160 36),(R u36 Z160 36)⟩,Z907,(R u37 Z1885 37),(R u56 Z2875 56)⟩,⟨⟨(R u65 Z424 65),Z3994,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u94 Z1119 94),Z2156,Z3353⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4069,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1288,Z2356,Z3589⟩,⟨⟨Z777,(R Z4167 u63 63),Z777,Z777⟩,Z1585,Z2594,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,Z809,(R (R Z1657 u92 92) u128 128),Z2675⟩,⟨⟨Z287,Z3944,Z287,Z287⟩,Z954,Z1957,(R u121 Z2944 121)⟩,⟨⟨Z460,(R Z4017 u27 27),Z460,Z460⟩,(R u71 Z1172 71),(R Z2220 u123 123),Z3434⟩,⟨⟨Z632,(R Z4098 u60 60),Z632,Z632⟩,(R (R Z1392 u92 92) u123 123),(R Z2406 u63 63),Z3647⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R u1 Z43 1),(R u1 Z43 1)⟩,Z864,Z1729,Z2758⟩,⟨⟨Z334,(R Z3963 u27 27),Z334,Z334⟩,Z1002,Z2052,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z485,(R Z4035 u27 27),Z485,Z485⟩,(R u56 Z1201 56),(R Z2275 u100 100),Z3477⟩,⟨⟨(R u94 Z692 94),(R Z4131 u63 63),(R u94 Z692 94),(R u94 Z692 94)⟩,(R u94 Z1531 94),(R u57 Z2497 57),Z3708⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3904,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z891,(R u36 Z1822 36),(R (R Z2801 u117 117) u120 120)⟩,⟨⟨Z386,Z3981,Z386,Z386⟩,(R Z1049 u5 5),Z2117,Z3322⟩,⟨⟨Z538,Z4055,Z538,Z538⟩,(R u57 Z1253 57),Z2340,Z3525⟩,⟨⟨Z758,(R Z4150 u60 60),Z758,Z758⟩,(R u94 Z1547 94),Z2568,Z3752⟩⟩,⟨⟨⟨Z179,Z3925,Z179,Z179⟩,Z912,(R u101 Z1898 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z440,Z3999,Z440,Z440⟩,(R u7 Z1132 7),(R Z2167 u122 122),Z3380⟩,⟨⟨Z576,Z4073,Z576,Z576⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2362,Z3596⟩,⟨Z787,Z1590,Z2614,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z817 1),(R u37 (R u1 Z1677 1) 37),(R (R Z2694 u100 100) u120 120)⟩,⟨⟨(R u7 Z303 7),Z3949,(R u7 Z303 7),(R u7 Z303 7)⟩,Z966,(R u37 (R u7 Z1974 7) 37),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z470,Z4021,Z470,Z470⟩,Z1184,Z2252,Z3443⟩,⟨⟨(R Z647 u69 69),(R Z4102 u63 63),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1469 u30 30),(R (R Z2458 u44 44) u64 64),Z3654⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3878,(R u65 Z64 65),(R u65 Z64 65)⟩,Z869,Z1756,(R u56 Z2766 56)⟩,⟨⟨(R u7 Z340 7),Z3967,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1012,(R u57 Z2070 57),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z491,(R Z4041 u27 27),Z491,Z491⟩,Z1213,(R u37 Z2285 37),Z3500⟩,⟨⟨(R u7 Z707 7),Z4135,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u94 Z1535 94),(R u121 Z2516 121),Z3715⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3908,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z897,(R (R u36 Z1841 36) u52 52),(R u56 Z2807 56)⟩,⟨⟨(R u1 Z396 1),Z3985,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1076,(R (R Z2138 u44 44) u58 58),Z3327⟩,⟨⟨Z546,Z4059,Z546,Z546⟩,(R u121 Z1270 121),Z2344,Z3534⟩,⟨⟨Z768,(R Z4155 u60 60),Z768,Z768⟩,Z1553,Z2577,Z3758⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3929,(R Z190 u100 100),(R Z190 u100 100)⟩,Z916,(R u37 Z1912 37),(R u57 Z2920 57)⟩,⟨⟨Z446,Z4003,Z446,Z446⟩,(R u7 Z1141 7),Z2187,Z3386⟩,⟨⟨(R Z593 u92 92),(R Z4078 u63 63),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u94 Z1319 94),Z2368,Z3612⟩,⟨Z795,Z1597,(R Z2619 u52 52),Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3853,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z833,(R u101 (R u65 Z1703 65) 101),(R u37 Z2710 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3954,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z992 u28 28) u52 52),Z2011,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z477,Z4026,Z477,Z477⟩,(R u56 Z1191 56),Z2259,Z3451⟩,⟨⟨Z667,Z4118,Z667,Z667⟩,Z1473,(R (R Z2482 u111 111) u128 128),Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3896,(R u65 Z69 65),(R u65 Z69 65)⟩,Z877,(R Z1761 u100 100),Z2770⟩,⟨⟨Z360,Z3972,Z360,Z360⟩,(R Z1021 u92 92),Z2086,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z514 u27 27),(R Z4045 u27 27),(R Z514 u27 27),(R Z514 u27 27)⟩,(R Z1230 u120 120),(R (R Z2325 u111 111) u125 125),Z3509⟩,⟨⟨(R u7 Z722 7),Z4140,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u94 Z1539 94),Z2541,Z3721⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3913,(R u36 Z156 36),(R u36 Z156 36)⟩,Z903,(R u37 Z1873 37),Z2850⟩,⟨⟨(R u65 Z415 65),Z3990,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1102 u30 30),(R (R Z2143 u44 44) u58 58),Z3335⟩,⟨⟨Z557,(R Z4064 u63 63),Z557,Z557⟩,(R u121 Z1277 121),Z2349,Z3566⟩,⟨⟨Z773,Z4160,Z773,Z773⟩,(R (R Z1579 u27 27) u63 63),(R Z2589 u122 122),Z3762⟩⟩,⟨⟨⟨Z261,Z3936,Z261,Z261⟩,Z924,Z1931,(R u57 Z2924 57)⟩,⟨⟨Z452,Z4008,Z452,Z452⟩,(R u7 Z1149 7),(R Z2191 u44 44),Z3401⟩,⟨⟨(R Z598 u92 92),Z4087,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1378,Z2372,Z3616⟩,⟨Z800,Z1606,Z2626,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R u1 Z17 1),(R u1 Z17 1)⟩,Z805,(R (R Z1630 u30 30) u64 64),(R Z2644 u123 123)⟩,⟨⟨(R Z272 u5 5),Z3941,(R Z272 u5 5),(R Z272 u5 5)⟩,Z948,(R u101 Z1938 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z457,(R Z4014 u60 60),Z457,Z457⟩,(R u71 Z1167 71),Z2200,Z3430⟩,⟨⟨Z615,Z4092,Z615,Z615⟩,(R (R Z1389 u92 92) u123 123),Z2386,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z851 65),(R u36 Z1726 36),(R u56 Z2754 56)⟩,⟨⟨(R u71 Z328 71),Z3960,(R u71 Z328 71),(R u71 Z328 71)⟩,Z997,(R u36 Z2029 36),(R u57 Z3123 57)⟩,⟨⟨Z482,Z4032,Z482,Z482⟩,(R u56 Z1198 56),(R Z2270 u100 100),Z3471⟩,⟨⟨(R u94 Z681 94),Z4128,(R u94 Z681 94),(R u94 Z681 94)⟩,(R u94 Z1528 94),Z2488,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3901,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z882,(R Z1813 u100 100),Z2797⟩,⟨⟨(R u71 Z366 71),Z3978,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1032,(R u121 Z2106 121),Z3318⟩,⟨⟨Z529,Z4051,Z529,Z529⟩,(R u57 Z1242 57),Z2335,Z3519⟩,⟨⟨(R u71 Z742 71),(R Z4146 u63 63),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u94 Z1544 94),(R (R Z2565 u52 52) u58 58),Z3745⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3922,(R u36 Z161 36),(R u36 Z161 36)⟩,Z908,(R u37 (R Z1888 u5 5) 37),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z3996 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u94 Z1120 94),Z2158,Z3372⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4070,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1296,Z2358,Z3591⟩,⟨Z778,Z1586,Z2607,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R u65 Z22 65),(R u65 Z22 65)⟩,Z810,Z1659,Z2677⟩,⟨⟨Z288,Z3945,Z288,Z288⟩,Z958,(R u37 (R u7 Z1962 7) 37),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z462,Z4018,Z462,Z462⟩,(R u71 Z1174 71),(R (R Z2221 u111 111) u123 123),Z3436⟩,⟨⟨Z635,Z4099,Z635,Z635⟩,(R Z1393 u123 123),(R Z2408 u63 63),Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R u1 Z44 1),(R u1 Z44 1)⟩,Z865,Z1732,Z2762⟩,⟨⟨(R u7 Z335 7),Z3964,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1003,(R (R Z2060 u100 100) u120 120),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z486,(R Z4036 u27 27),Z486,Z486⟩,(R u56 Z1202 56),Z2276,Z3483⟩,⟨⟨(R u94 Z694 94),Z4132,(R u94 Z694 94),(R u94 Z694 94)⟩,(R u94 Z1532 94),(R u57 Z2499 57),Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3905 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z892,(R u36 Z1825 36),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z387,(R Z3982 u27 27),Z387,Z387⟩,(R (R Z1072 u69 69) u117 117),Z2124,Z3323⟩,⟨⟨Z540,Z4056,Z540,Z540⟩,(R u57 Z1254 57),Z2341,Z3528⟩,⟨⟨Z761,Z4151,Z761,Z761⟩,(R u94 Z1548 94),Z2571,Z3754⟩⟩,⟨⟨⟨Z181,Z3926,Z181,Z181⟩,Z913,(R (R u101 (R Z1904 u69 69) 101) u117 117),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z441,(R Z4000 u27 27),Z441,Z441⟩,(R u7 Z1135 7),(R Z2168 u122 122),Z3382⟩,⟨⟨Z577,Z4074,Z577,Z577⟩,(R (R Z1312 u28 28) u58 58),Z2365,Z3609⟩,⟨Z788,Z1592,(R Z2615 u52 52),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3840,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u1 Z821 1),(R u37 (R u1 Z1678 1) 37),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨(R u7 Z306 7),Z3951,(R u7 Z306 7),(R u7 Z306 7)⟩,Z970,(R u101 (R u71 Z1988 71) 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z472,Z4023,Z472,Z472⟩,(R u56 Z1186 56),Z2253,Z3445⟩,⟨⟨(R Z649 u69 69),Z4114,(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1470 u30 30),(R Z2459 u64 64),Z3656⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R u65 Z65 65),(R u65 Z65 65)⟩,Z873,Z1758,(R u56 Z2767 56)⟩,⟨⟨(R u7 Z342 7),Z3969,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1017 u92 92),(R u57 Z2074 57),(R u94 Z3204 94)⟩,⟨⟨Z493,(R Z4042 u27 27),Z493,Z493⟩,Z1219,(R u37 Z2291 37),Z3501⟩,⟨⟨(R u7 Z713 7),(R Z4137 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u94 Z1536 94),(R u121 Z2523 121),Z3716⟩⟩,⟨⟨⟨Z141,Z3909,Z141,Z141⟩,Z899,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u56 Z2810 56)⟩,⟨⟨(R u1 Z398 1),Z3986,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1097 u30 30),(R (R Z2140 u44 44) u58 58),Z3328⟩,⟨⟨Z547,Z4060,Z547,Z547⟩,(R u121 Z1271 121),Z2345,Z3545⟩,⟨⟨Z770,Z4156,Z770,Z770⟩,Z1555,Z2579,Z3759⟩⟩,⟨⟨⟨(R Z191 u100 100),(R Z3933 u60 60),(R Z191 u100 100),(R Z191 u100 100)⟩,Z917,(R u37 Z1913 37),(R u57 Z2921 57)⟩,⟨⟨Z447,Z4004,Z447,Z447⟩,(R u7 Z1143 7),Z2188,Z3388⟩,⟨⟨(R Z595 u92 92),Z4083,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u94 Z1320 94),Z2369,Z3613⟩,⟨Z797,Z1598,Z2620,Z3789⟩⟩⟩,⟨⟨⟨⟨Z35,Z3854,Z35,Z35⟩,(R u65 Z840 65),(R u101 (R u65 Z1704 65) 101),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z319 71),Z3955,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z993 u52 52),(R u36 Z2022 36),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z478,Z4027,Z478,Z478⟩,Z1193,Z2261,Z3452⟩,⟨⟨Z670,Z4120,Z670,Z670⟩,(R u94 Z1475 94),(R (R Z2484 u111 111) u128 128),Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3897,(R u65 Z70 65),(R u65 Z70 65)⟩,Z878,(R Z1762 u100 100),Z2771⟩,⟨⟨(R u71 Z361 71),Z3973,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1022 u92 92),(R u121 Z2093 121),(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R Z519 u27 27),(R (R Z4047 u27 27) u60 60),(R Z519 u27 27),(R Z519 u27 27)⟩,(R Z1231 u120 120),Z2329,Z3510⟩,⟨⟨(R u7 Z723 7),Z4141,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u94 Z1540 94),Z2548,Z3722⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3914,(R u36 Z157 36),(R u36 Z157 36)⟩,Z904,(R u37 Z1874 37),(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u65 Z418 65),Z3991,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u94 Z1104 94),Z2145,Z3337⟩,⟨⟨(R Z567 u28 28),Z4065,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1279 121),Z2351,Z3568⟩,⟨⟨Z774,(R Z4161 u63 63),Z774,Z774⟩,Z1580,(R Z2591 u122 122),Z3763⟩⟩,⟨⟨⟨Z264,(R Z3937 u63 63),Z264,Z264⟩,(R Z938 u27 27),(R u101 Z1932 101),(R u57 Z2925 57)⟩,⟨⟨Z453,Z4009,Z453,Z453⟩,(R u71 Z1158 71),(R Z2193 u44 44),Z3410⟩,⟨⟨Z599,Z4088,Z599,Z599⟩,Z1379,Z2373,Z3617⟩,⟨Z801,Z1614,Z2627,Z3823⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
